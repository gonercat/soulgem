#!/usr/bin/env python3
"""python3 tools/accepts.py [-j N] [--limit STEPS] FILE...: proves that bin/soulgem can accept a small file.

The theorem about the program speaks of every run that ends with a verdict, and would also hold for a program that has none. For each
FILE this makes a theorem `F_NAME_holds : F_NAME`. F_NAME says that Linux may run these bytes so that they read all of FILE, print the
lines that the program prints here, and end with 0. It does not say that every run ends so. The text of F_NAME is in a Lean file of its
own, which imports nothing of this tool.

Lean's kernel follows the run in steps: a step is one instruction, or any number of rounds of a loop over cells that hold 0.
With 8 processes a file of 114 kilobytes took 12 minutes and 10 GB of memory, two of 0.4 and 1.3 kilobytes together took 3 minutes.

It needs the compiled proof, so run `python3 check.py` first, which neither needs nor runs this. Each call makes everything anew in a
folder of its own in .lake/accepts, which can be deleted at any time.

  -j N           processes at once (4, or the number of processors if that is less)
  --limit STEPS  give up on a file that needs more steps (5000000)

Exit 0 if every FILE has its theorem. No theorem is made for a file that the program does not accept."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
BUILT = HERE / '.lake/build/lib/lean'
IMAGE = HERE / 'bin/soulgem'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = 'Fast FastOk Exec Mem Run Loop Call Whole Drive'.split()
# The kernel keeps what it has evaluated until a theorem ends: instructions of a theorem, theorems of a module.
PART, GROUP = 20000, 5
# Modules that check the table of the code.
SHARES = 8

STATEMENT = '''import Soulgem.Image.ImageFacts
import Soulgem.Machine.OneLinux

/-! What `accepts.py` proves of {path}: the program has a run that accepts it.
`C.Fin.image` are the bytes of `bin/soulgem`, as in `image_claim` of Soulgem/Main.lean, and `Cpu.Leads` says which states of its processes the processor and Linux
may bring about. `k.run` is what the state `k` shows of the run: by `Cpu.Performs` it is one of the runs that `image_claim` speaks of. What the
parts of `k` and of `k.run` mean stands where they are defined, in Soulgem/Machine/OneLinux.lean and Soulgem/Statement/Run.lean.
`X86.bytesOf N n` are the `n` lowest bytes of the number `N`, the lowest first: `N` is what Python's `int.from_bytes(data, 'little')` gives. -/

namespace Soulgem

/-- The {size} bytes of the file, sha256 {sha}. -/
def {name}_file : Bytes := X86.bytesOf {file:#x} {size}

/-- The output:
{shown} -/
def {name}_output : Bytes := X86.bytesOf {output:#x} {length}

def {name} : Prop :=
  ∃ k, Cpu.Leads C.Fin.image (.live k) ∧ k.failed = false ∧ k.run.input = some {name}_file ∧ k.run.exit = .code 0 ∧ k.run.reported = {name}_output

end Soulgem
'''
PROOF = '''run_whole {name} T {parts}
theorem _root_.Soulgem.{name}_holds : Soulgem.{name} :=
  accepts_of (F := {name}.file) (K := {size}) (Q := {output:#x}) (n := {length}) T.text_ok T.code_ok T.calls_ok {name}.all (by decide +kernel)
#print axioms Soulgem.{name}_holds'''


class Failed(Exception):
    pass


def compiled():
    """Lake's record of the proof, with hashes of all that it is compiled from, and the program; None if the Lean files here are others."""
    done = subprocess.run(['lake', 'build', '--no-build', '--no-cache', '+Soulgem.Main'], cwd=HERE, env={**os.environ, 'LAKE_ARTIFACT_CACHE': 'false'},
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
    return None if done.returncode else ((BUILT / 'Soulgem/Main.trace').read_bytes(), IMAGE.read_bytes())


def module(folder, name, text=None):
    """Compiles `text`, or the file of the tool with this name. Lean takes the name of a module from the place below its working directory."""
    root = folder if text else HERE / 'tools'
    source = root / f'{name}.lean'
    if text:
        source.write_text(text, encoding='utf-8', newline='\n')
    done = subprocess.run(['lean', '-DautoImplicit=false', '-DElab.async=false', source, '-o', folder / f'{name}.olean'], cwd=root,
                          env={**os.environ, 'LEAN_PATH': f'{folder}{os.pathsep}{BUILT}'}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', check=False)
    if limit := re.search(r'more than \d+ steps', done.stdout):
        raise Failed(f'no theorem: the run has {limit[0]}, see --limit')
    if done.returncode:
        memory = ', perhaps for want of memory, see -j' if done.returncode < 0 else ''
        raise Failed(f'no theorem: Lean ends with {done.returncode} on {source}{memory}\n{done.stdout[:2000]}')
    return done.stdout


def words(body, *imports):
    return ''.join(f'import {i}\n' for i in imports) + f'namespace Soulgem.Accepts\n{body}\nend Soulgem.Accepts\n'


def quoted(path):
    return json.dumps(str(path), ensure_ascii=False)


def comment(text):
    return text.replace('-/', '- /').replace('/-', '/ -')


class Case:
    def __init__(self, path, taken):
        self.path = path.resolve()
        self.shown = path
        self.data = path.read_bytes()
        self.name = 'F_' + re.sub(r'\W', '_', path.stem, flags=re.A)
        while self.name in taken:
            self.name += '_'
        taken.add(self.name)

    def ordinary(self):
        try:
            with open(self.path, 'rb') as f:
                done = subprocess.run([IMAGE], stdin=f, stdout=subprocess.PIPE, env={}, timeout=60, check=False)
        except subprocess.TimeoutExpired:
            raise Failed('no theorem: bin/soulgem has not ended after 60 s') from None
        if done.returncode:
            raise Failed(f'no theorem: bin/soulgem ends with {done.returncode}, so it does not accept this file')
        self.output = done.stdout

    def states(self, folder, limit):
        said = module(folder, f'S_{self.name}', words(f'run_states {self.name} T {quoted(IMAGE)} {quoted(self.path)} {int.from_bytes(self.output, "little"):#x} {len(self.output)} {PART} {limit} {quoted(folder / self.name)}', 'Program'))
        self.steps, self.count = map(int, said.split()[-2:])

    def part(self, folder, table, k):
        table.result()
        module(folder, f'P{k}_{self.name}', words(f'run_parts {self.name} T {k} {min(k + GROUP - 1, self.count)}', 'Table', f'S_{self.name}'))

    def end(self, folder, proof, parts):
        for p in parts:
            p.result()
        shown = comment(self.output.decode('ascii', 'replace'))
        shown = shown if len(shown) < 3000 else shown[:3000] + '...'
        text = {'name': self.name, 'size': len(self.data), 'output': int.from_bytes(self.output, 'little'), 'length': len(self.output)}
        module(folder, self.name, STATEMENT.format(path=comment(str(self.shown)), sha=hashlib.sha256(self.data).hexdigest(), file=int.from_bytes(self.data, 'little'), shown=shown.rstrip('\n'), **text))
        said = module(folder, f'H_{self.name}', words(PROOF.format(parts=self.count, **text), self.name, *(f'P{k}_{self.name}' for k in range(1, self.count + 1, GROUP))))
        found = re.search(rf"'Soulgem\.{self.name}_holds' depends on axioms: \[(.*)\]", said, re.S)
        if not found or not {a.strip() for a in found[1].split(',')} <= AXIOMS:
            raise Failed(f'the axioms are not the three of Lean\n{said[-2000:]}')
        if compiled() != proof:
            raise Failed('no theorem: the proof or the program in this folder has changed during this call')
        return f'proved that an accepting run exists: theorem Soulgem.{self.name}_holds, axioms {found[1]}\n  what it says: {folder / self.name}.lean'


def table(folder, pool):
    """The code that the runs reach, checked against the decoder, for all files together."""
    at = f'T {quoted(IMAGE)} {quoted(folder / "places")}'
    shares = [pool.submit(module, folder, f'Code{i}', words(f'code_share {at} {i} {SHARES}', 'Program')) for i in range(SHARES)]

    def whole():
        for s in shares:
            s.result()
        module(folder, 'Table', words(f'code_table {at}', *(f'Code{i}' for i in range(SHARES))))

    return pool.submit(whole)


def main():
    p = argparse.ArgumentParser(usage='python3 tools/accepts.py [-j N] [--limit STEPS] FILE...', description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('-j', type=int, default=min(4, os.cpu_count() or 1), help=argparse.SUPPRESS)
    p.add_argument('--limit', type=int, default=5000000, help=argparse.SUPPRESS)
    p.add_argument('files', nargs='+', type=Path, help=argparse.SUPPRESS)
    a = p.parse_args()
    if not (shutil.which('lean') and shutil.which('lake')):
        sys.exit('There is no `lean` or no `lake` here. Install elan, which has both and reads the version from lean-toolchain.')
    if not (proof := compiled()):
        sys.exit('The compiled proof is missing, or it is not that of the Lean files here. Run `python3 check.py` first.')
    taken, bad = set(), 0

    def told(case, job):
        nonlocal bad
        try:
            said = job()
        except Failed as e:
            said, bad = str(e), bad + 1
        if said:
            print(f'{case.shown}: {said}', flush=True)
        return said

    if missing := [str(f) for f in a.files if not f.is_file()]:
        p.error(f'no such file: {", ".join(missing)}')
    cases = [Case(f, taken) for f in {f.resolve(): f for f in a.files}.values()]
    cases = [c for c in cases if not told(c, c.ordinary)]
    if not cases:
        return 1
    print(f'{len(cases)} accepted by the program; now they are followed, first without proofs', flush=True)
    (HERE / '.lake/accepts').mkdir(exist_ok=True)
    folder = Path(tempfile.mkdtemp(dir=HERE / '.lake/accepts'))
    (folder / 'Accepts').mkdir()
    for m in MODULES:
        module(folder, f'Accepts/{m}')
    module(folder, 'Program', words(f'program_pages T {quoted(IMAGE)}', 'Accepts.Drive'))
    with ThreadPoolExecutor(a.j) as pool:
        runs = [(c, pool.submit(c.states, folder, a.limit)) for c in cases]
        cases = [c for c, r in runs if not told(c, r.result)]
        if not cases:
            return 1
        places = sorted({int(n) for c in cases for n in (folder / c.name).read_text().split()})
        (folder / 'places').write_text('\n'.join(map(str, places)) + '\n', newline='\n')
        print(f'{sum(c.steps for c in cases)} steps in {len(cases)} files, {len(places)} blocks of code', flush=True)
        # A job waits only for jobs that were handed in before it, so some job can always go on.
        code = table(folder, pool)
        ends = [(c, pool.submit(c.end, folder, proof, [pool.submit(c.part, folder, code, k) for k in range(1, c.count + 1, GROUP)])) for c in cases]
        for c, e in ends:
            told(c, e.result)
    return 1 if bad else 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Failed as e:
        sys.exit(str(e))
