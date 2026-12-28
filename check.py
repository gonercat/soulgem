#!/usr/bin/env python3
"""python3 check.py: checks this repository from nothing and stops at the first step that fails.

  files      in a git repository: every file is the committed one, and there is no other
  build      Soulgem/Main.lean compiles with all that it imports; Soulgem/ has no other Lean file, and none uses `sorry`
  replay     the proof is written to one file, with NAMED and RULES, and con-ron, a checker with a soundness proof of its own, accepts it
  statement  STATEMENT.lean, compiled alone, states the theorems of Soulgem/Main.lean and NAMED and leaves nothing else unproved; it has
             every definition behind them as the proof has it, on no axioms but AXIOMS, and no notation of its own; the program in the
             theorems is the file bin/soulgem; each word of a name that its comments cite stands somewhere in its definitions; the
             records of Fixed.lean are Lean's
  cases      cases.tsv names the files of cases/, each once, and one that ends in .gz is unpacked first; the program ends each case with the
             exit code and within the time given there: where it may start other processes, where it cannot, and with the name of the
             file as its argument; for an accepted file it prints the lines that tools/expect.py finds in the text of the file, each
             ended by a line feed and ACCEPT last;
             with two arguments it ends each case with 2 and prints nothing

It runs code of this repository, so it finds mistakes and not a repository made to deceive.
It needs Linux on x86-64, Python 3.11 and Lean (elan reads the version from lean-toolchain), and no network after that."""
import difflib
import gzip
import hashlib
import os
import re
import resource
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

# Exported by name because no theorem of Main.lean uses it.
NAMED = ['Soulgem.File.Sound.no_false']
# Injectivity, unique types and the universe bound of the rules: replayed with their axioms, not in STATEMENT.lean.
RULES = ['Main.defEq_pi', 'Main.type_unique', 'Main.defEq_tycon', 'OwnTheory.true_1000000']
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


def lean():
    """The version of the Lean that runs here, which has to be that of lean-toolchain."""
    want = (HERE / 'lean-toolchain').read_text(encoding='utf-8').strip().rpartition(':v')[2]
    if f'version {want},' not in (said := run('lean', '--version')):
        raise Failed(f'lean-toolchain wants {want}, but `lean` is {said}')
    return f'Lean {want}'


def build():
    version = lean()
    if os.path.lexists(OUT):
        shutil.rmtree(OUT)
    run('lake', 'build', '--no-cache', '+Soulgem.Main')
    files = [*(HERE / 'Soulgem').rglob('*.lean')]
    if missing := [str(f.relative_to(HERE)) for f in files if not (OUT / 'lib/lean' / f.relative_to(HERE)).with_suffix('.olean').is_file()]:
        raise Failed(f'not imported by Soulgem/Main.lean: {missing}')
    if holes := sorted({f.name.split('.')[0] for f in OUT.rglob('*.olean*') if b'sorryAx' in f.read_bytes()}):
        raise Failed(f'`sorry` is used in {holes}')
    return f'{version}, {len(files)} files, {sum(f.read_bytes().count(10) for f in files)} lines'


def export(module, path, to, *more):
    with open(to, 'wb') as f:
        done = subprocess.run(['lake', 'env', *path, 'leanexport', module, '--', *THEOREMS, *NAMED, *more, *AXIOMS], cwd=HERE, env=ENV,
                              stdout=f, stderr=subprocess.PIPE, check=False)
    if done.returncode:
        raise Failed(done.stderr.decode()[-3000:])


def replay():
    # leanexport passes over a name that is not there.
    names = OUT / 'names.lean'
    names.write_text('import Soulgem.Main\n' + ''.join(f'#check @{x}\n' for x in RULES), encoding='utf-8')
    run('lake', 'env', 'lean', str(names))
    proof = OUT / 'main.ndjson'
    export('Soulgem.Main', [], proof, *RULES)
    with open(proof, 'rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    said = run('lake', 'env', 'con-ron', '--verified', f'--jobs={JOBS}', str(proof)).splitlines()[-1]
    return f'{said}\n.lake/build/main.ndjson, sha256 {digest}: the whole proof in one file, for any other checker of Lean exports'


def cited():
    """What a comment of STATEMENT.lean cites with a dot or a capital inside is a file, or each of its parts is a word of the definitions."""
    text = (HERE / 'STATEMENT.lean').read_text(encoding='utf-8')
    comment = re.compile(r'/-.*?-/|--[^\n]*', re.S)
    known = set(re.findall(r"[^\W\d][\w'!?]*", comment.sub(' ', text)))
    words = {w for c in comment.findall(text) for q in re.findall(r'`([^`]+)`', c) for w in q.split() if re.search(r'\w\.\w|[a-z][A-Z]', w)}
    here = {w for w in words if (HERE / w).is_file() or (HERE / 'tools' / w).is_file()}
    if lost := sorted(w for w in words - here if not set(re.findall(r"[^\W\d][\w'!?]*", w)) <= known):
        raise Failed(f'STATEMENT.lean: comments cite {lost}, which it does not define')
    return f'{len(words)} words cited in comments, {len(here)} of them files'


def stated(alone, *path):
    """Compiles STATEMENT.lean, which states THEOREMS and NAMED without proof and nothing else; its first comment states them in the same words."""
    want, text = sorted([*THEOREMS, *NAMED]), (HERE / 'STATEMENT.lean').read_text(encoding='utf-8')
    listed, below = ({' '.join(x.split()) for x in re.findall(r'^theorem (.*?) := proof_omitted', t, re.M | re.S)} for t in text.split('-/', 1))
    if listed != below or len(below) != len(want):
        raise Failed(f'STATEMENT.lean has to state {want}, but its first comment has {sorted(listed)}\nand its text {sorted(below)}')
    # With another option Lean may take an unknown name for a new variable, or be silent about `sorry`.
    if options := set(re.findall(r'set_option\s+(\S+\s+\S+)', text)) - {'autoImplicit false'}:
        raise Failed(f'STATEMENT.lean sets {sorted(options)}')
    said = run('lake', 'env', *path, 'lean', '-DautoImplicit=false', 'STATEMENT.lean', '-o', str(alone / 'STATEMENT.olean'))
    left = sorted(run('lake', 'env', *path, 'lean', '--run', 'tools/Stated.lean').splitlines())
    if left != want or said.count('declaration uses `sorry`') != len(want):
        raise Failed(f'STATEMENT.lean has to leave {want} unproved and nothing else, but Stated.lean finds {left}, and Lean says\n{said}')
    return f'{len(want)} theorems stated, nothing else unproved, no notation'


def statement():
    if not THEOREMS or MAIN.count('theorem') != len(THEOREMS) or MAIN.count('namespace') != len(SPACES):
        raise Failed(f'Soulgem/Main.lean has {MAIN.count("theorem")} theorems, and {THEOREMS} begin a line')
    run('lake', 'env', 'lean', 'tools/Fixed.lean')
    alone = OUT / 'alone'
    alone.mkdir()
    path = ['env', f'LEAN_PATH={alone}']
    count = stated(alone, *path)
    export('STATEMENT', path, alone / 'statement.ndjson')
    said = run(sys.executable, '-I', 'tools/show.py', str(OUT / 'main.ndjson'), str(alone / 'statement.ndjson'), *THEOREMS, *NAMED)
    if [sorted(x.split(': ')[1].split(', ')) for x in said.splitlines() if x.startswith('axioms of the file: ')] != [sorted(AXIOMS)]:
        raise Failed(f'other axioms than {AXIOMS}:\n{said}')
    want = f'sha256 {hashlib.sha256((HERE / PROGRAM).read_bytes()).hexdigest()}'
    if [x.split(', ')[-1] for x in said.splitlines() if x.startswith('program: ')] != [want]:
        raise Failed(f'{PROGRAM} has {want}, but\n{said}')
    return f'{cited()}\n{count}\n{said}'


def form(output):
    """The lines of `output`, all but the last one sorted, then what follows its last line feed."""
    *lines, rest = [repr(x) for x in output.split(b'\n')]
    return [*sorted(lines[:-1]), *lines[-1:], rest]


def cases():
    head, *rows = [r.split('\t') for r in (HERE / 'cases.tsv').read_text(encoding='utf-8').splitlines()]
    if head != ['case', 'exit', 'limit_s']:
        raise Failed(f'cases.tsv begins with {head}')
    named, there = sorted(r[0] for r in rows), sorted(f.name for f in (HERE / 'cases').iterdir())
    if named != there:
        raise Failed(f'cases.tsv and cases/ differ: it has {named}\ncases/ has {there}')
    faults = []
    for name, want, limit_s in rows:
        case = HERE / 'cases' / name
        if case.suffix == '.gz':
            packed, case = case, OUT / case.stem
            case.write_bytes(gzip.decompress(packed.read_bytes()))
        lines = []
        if want == '0':
            lines = [x for x in run(sys.executable, '-I', 'tools/expect.py', str(case)).splitlines() if x.startswith(('TRUE ', 'UNPROVED '))]
            lines.append(f'ACCEPT {case.stat().st_size} BYTES {len(lines)} LINES')
        # With three descriptors the program gets no pipe, so its first process does all the work. With 64 it may do so too.
        for way, cmd, stdin, descriptors, code, text in (
                ('other processes allowed', [PROGRAM], case, 64, want, lines), ('alone', [PROGRAM], case, 3, want, lines),
                ('by name', [PROGRAM, case], os.devnull, 64, want, lines), ('with two arguments', [PROGRAM, case, case], case, 64, '2', [])):
            with open(stdin, 'rb') as f:
                try:
                    done = subprocess.run([HERE / cmd[0], *cmd[1:]], stdin=f, stdout=subprocess.PIPE, env={}, timeout=float(limit_s), check=False,
                                          preexec_fn=lambda n=descriptors: resource.setrlimit(resource.RLIMIT_NOFILE, (n, n)))
                except subprocess.TimeoutExpired:
                    faults.append(f'{name}, {way}: no end in {limit_s} s')
                    continue
            said, expected = form(done.stdout), form(''.join(f'{x}\n' for x in text).encode('ascii'))
            if str(done.returncode) != code:
                faults.append(f'{name}, {way}: exit {done.returncode}, expected {code}')
            elif code != '1' and said != expected:
                faults.append('\n'.join([f'{name}, {way}: other lines than expected', *difflib.unified_diff(expected, said, 'expected', 'printed', n=0, lineterm='')][:20]))
    if faults or not rows:
        raise Failed('\n'.join(faults) or 'no case')
    return f'{len(rows)} as expected, each in four ways'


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
