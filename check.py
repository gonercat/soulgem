#!/usr/bin/env python3
"""python3 check.py: checks this repository from nothing and stops at the first step that fails.

  files      in a git repository: every file is the committed one, and there is no other
  build      Soulgem/Main.lean compiles with all that it imports; Soulgem/, Metalean/ and Kraken/ have no other Lean file, and none uses `sorry`
  replay     the proof is written to one file, and con-ron, a checker with a soundness proof of its own, accepts it
  statement  STATEMENT.lean, compiled alone, has the theorems of Soulgem/Main.lean and every definition behind them as that file
             has them, on no axioms but AXIOMS, and the program in the theorems is the file bin/soulgem; the records of Fixed.lean are Lean's
  cases      the program ends each case of cases.tsv with the exit code and within the time given there, and for an accepted file
             it prints the lines that tools/expect.py finds in the text of the file

It needs Linux on x86-64, Python 3.11 and Lean (elan reads the version from lean-toolchain), and no network after that."""
import difflib
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / '.lake/build'
PROGRAM = 'bin/soulgem'
# Lake may otherwise take compiled files from a cache of the user.
ENV = {**os.environ, 'LAKE_ARTIFACT_CACHE': 'false'}
MAIN = re.sub(r'/-.*?-/|--[^\n]*', '', (HERE / 'Soulgem/Main.lean').read_text(encoding='utf-8'), flags=re.S)
SPACES = re.findall(r'^namespace (\S+)', MAIN, re.M)
THEOREMS = ['.'.join([*SPACES, x]) for x in re.findall(r'^theorem (\w+)', MAIN, re.M)]

# Exported by name because no theorem of Main.lean uses them.
NAMED = ['Soulgem.Upto.of_chain', 'Soulgem.File.Sound.no_false']
JOBS = '4'
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


class Failed(Exception):
    pass


def run(*cmd):
    done = subprocess.run(cmd, cwd=HERE, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    if done.returncode:
        faults = [x for x in done.stdout.splitlines() if 'error:' in x]
        short = done.stdout if len(done.stdout) < 4000 else f'{done.stdout[:2000]}\n...\n{done.stdout[-2000:]}'
        raise Failed('\n'.join(faults)[:3000] or short or f'{cmd[0]}: exit {done.returncode}')
    return done.stdout.strip()


def files():
    if not (HERE / '.git').exists():
        return 'no git repository here, so nothing to compare'
    if changed := run('git', 'status', '--porcelain', '--ignored', '--untracked-files=all', '--', '.', ':!.lake'):
        raise Failed(f'other than committed:\n{changed[:3000]}')
    return f'commit {run("git", "rev-parse", "HEAD")}, tree {run("git", "rev-parse", "HEAD^{tree}")}'


def build():
    shutil.rmtree(OUT, ignore_errors=True)
    run('lake', 'build', '--no-cache', '+Soulgem.Main')
    files = [f for part in ('Metalean', 'Kraken', 'Soulgem') for f in (HERE / part).rglob('*.lean')]
    if missing := [str(f.relative_to(HERE)) for f in files if not (OUT / 'lib/lean' / f.relative_to(HERE)).with_suffix('.olean').is_file()]:
        raise Failed(f'not imported by Soulgem/Main.lean: {missing}')
    if holes := sorted({f.name.split('.')[0] for f in OUT.rglob('*.olean*') if b'sorryAx' in f.read_bytes()}):
        raise Failed(f'`sorry` is used in {holes}')
    return f'{len(files)} files, {sum(f.read_bytes().count(10) for f in files)} lines'


def export(module, path, to):
    with open(to, 'wb') as f:
        done = subprocess.run(['lake', 'env', *path, 'leanexport', module, '--', *THEOREMS, *NAMED, *AXIOMS], cwd=HERE, env=ENV,
                              stdout=f, stderr=subprocess.PIPE, check=False)
    if done.returncode:
        raise Failed(done.stderr.decode()[-3000:])


def replay():
    proof = OUT / 'main.ndjson'
    export('Soulgem.Main', [], proof)
    with open(proof, 'rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    said = run('lake', 'env', 'con-ron', '--verified', f'--jobs={JOBS}', str(proof)).splitlines()[-1]
    return f'{said}\n.lake/build/main.ndjson, sha256 {digest}: the whole proof in one file, for any other checker of Lean exports'


def statement():
    if not THEOREMS or MAIN.count('theorem') != len(THEOREMS) or MAIN.count('namespace') != len(SPACES):
        raise Failed(f'Soulgem/Main.lean has {MAIN.count("theorem")} theorems, and {THEOREMS} begin a line')
    run('lake', 'env', 'lean', 'tools/Fixed.lean')
    alone = OUT / 'alone'
    alone.mkdir()
    path = ['env', f'LEAN_PATH={alone}']
    # A name that is declared nowhere must be an error in the definitions that a reader reads, never a new variable.
    if re.search(r'autoImplicit\s+true', (HERE / 'STATEMENT.lean').read_text(encoding='utf-8')):
        raise Failed('STATEMENT.lean: autoImplicit true')
    run('lake', 'env', *path, 'lean', '-DautoImplicit=false', 'STATEMENT.lean', '-o', str(alone / 'STATEMENT.olean'))
    export('STATEMENT', path, alone / 'statement.ndjson')
    said = run(sys.executable, '-I', 'tools/show.py', str(OUT / 'main.ndjson'), str(alone / 'statement.ndjson'), *THEOREMS, *NAMED)
    if [sorted(x.split(': ')[1].split(', ')) for x in said.splitlines() if x.startswith('axioms of the file: ')] != [sorted(AXIOMS)]:
        raise Failed(f'other axioms than {AXIOMS}:\n{said}')
    want = f'sha256 {hashlib.sha256((HERE / PROGRAM).read_bytes()).hexdigest()}'
    if [x.split(', ')[-1] for x in said.splitlines() if x.startswith('program: ')] != [want]:
        raise Failed(f'{PROGRAM} has {want}, but\n{said}')
    return said


def cases():
    head, *rows = [r.split('\t') for r in (HERE / 'cases.tsv').read_text(encoding='utf-8').splitlines()]
    if head != ['case', 'exit', 'limit_s']:
        raise Failed(f'cases.tsv begins with {head}')
    faults = []
    for name, want, limit_s in rows:
        case = HERE / 'cases' / name
        with open(case, 'rb') as f:
            try:
                done = subprocess.run([HERE / PROGRAM], stdin=f, stdout=subprocess.PIPE, env={}, timeout=float(limit_s), check=False)
            except subprocess.TimeoutExpired:
                faults.append(f'{name}: no end in {limit_s} s')
                continue
        if str(done.returncode) != want:
            faults.append(f'{name}: exit {done.returncode}, expected {want}')
        elif want == '0':
            lines = [x for x in run(sys.executable, '-I', 'tools/expect.py', str(case)).splitlines() if x.startswith(('TRUE ', 'UNPROVED '))]
            lines.append(f'ACCEPT {case.stat().st_size} BYTES {len(lines)} LINES')
            if (said := sorted(done.stdout.decode('ascii').splitlines())) != sorted(lines):
                faults.append('\n'.join([f'{name}: other lines than expected', *difflib.unified_diff(sorted(lines), said, 'expected', 'printed', n=0, lineterm='')][:20]))
    if faults or not rows:
        raise Failed('\n'.join(faults) or 'no case')
    return f'{len(rows)} as expected'


if __name__ == '__main__':
    for step in files, build, replay, statement, cases:
        start = time.monotonic()
        try:
            said, fault = step(), None
        except Failed as e:
            said, fault = str(e), e
        print(f'{step.__name__}: {"FAILED" if fault else "ok"}, {time.monotonic() - start:.0f} s', *(f'  {x}' for x in said.splitlines()), sep='\n', flush=True)
        if fault:
            sys.exit(1)
    print('PASS')
