#!/usr/bin/env python3
"""checkers.py [PROOF THEOREM...]: con-ron and gruszka accept the proof and reject three altered copies of it (plants.py).

Default: the proof and the theorems of check.py. gruszka and susz are built once in .lake/checkers, with network, git and rustup.
Memory: 8 GB. Disk: five times the size of the proof."""
import hashlib
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
import check
import plants

HOME = HERE / '.lake/checkers'
RUST = '+1.100.0'
LIMIT_S = 7200
GRUSZKA, SUSZ = 'ef1dbf34d045a24d7cb37d0a9362f5c12dfb95e9', '0.5.0'


def do(*cmd, cwd=HERE):
    if not shutil.which(cmd[0]):
        sys.exit(f'FAILED: {cmd[0]} is not installed, so not every checker can run')
    done = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    if done.returncode:
        sys.exit(f'FAILED: {cmd[0]}, exit {done.returncode}\n{done.stdout[-3000:]}')
    return done.stdout.strip()


def from_git(url, commit, name):
    program = HOME / f'{name}-{commit}'
    if not program.is_file():
        source = HOME / 'source' / name
        shutil.rmtree(source, ignore_errors=True)
        source.mkdir(parents=True)
        do('git', 'init', '-q', cwd=source)
        do('git', 'fetch', '-q', '--depth', '1', url, commit, cwd=source)
        do('git', 'checkout', '-q', commit, cwd=source)
        do('cargo', RUST, 'build', '--release', '--locked', '-q', '--bin', name, cwd=source)
        shutil.copy(source / 'target/release' / name, program)
    return program


def from_crates(name, version):
    program = HOME / f'{name}-{version}'
    if not program.is_file():
        do('cargo', RUST, 'install', name, '--version', version, '--locked', '-q', '--root', HOME / 'source')
        shutil.copy(HOME / 'source/bin' / name, program)
    return program


def checkers():
    """Name, version, programs, their commands on a file, and what they count and how they say it."""
    con_ron = Path(do('lake', 'env', 'lean', '--print-prefix')) / 'bin/con-ron'
    gruszka, susz = from_git('https://github.com/jasisz/gruszka', GRUSZKA, 'gruszka'), from_crates('susz', SUSZ)
    lean = (HERE / 'lean-toolchain').read_text(encoding='utf-8').strip().rpartition(':')[2]
    packed = HOME / 'proof.susz'
    return [
        ('con-ron', f'of Lean {lean}', [con_ron], lambda f: [[con_ron, '--verified', f'--jobs={check.JOBS}', f]],
         'records', r'accepted (\d+) declarations'),
        ('gruszka', f'{GRUSZKA[:12]} with susz {SUSZ}', [gruszka, susz],
         lambda f: [[susz, 'pack', '--no-index', f, packed], [gruszka, packed, check.JOBS]], 'records', r'declarations (\d+) \(blocks')]


def verdict(commands):
    said, start = '', time.monotonic()
    for cmd in commands:
        done = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=LIMIT_S, check=False)
        said += done.stdout
        if done.returncode:
            break
    return done.returncode, said, time.monotonic() - start


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def main(proof, *theorems):
    HOME.mkdir(parents=True, exist_ok=True)
    try:
        count, changed = plants.main(proof, HOME, *theorems)
    except ValueError as e:
        sys.exit(f'FAILED: {proof} is no whole export: {e}')
    print(f'{proof}: {count["constants"]} declarations, with {", ".join(theorems)}', f'sha256 {digest(proof)}', sep='\n', flush=True)
    for name, version, programs, commands, unit, pattern in checkers():
        code, said, seconds = verdict(commands(proof))
        checked = re.findall(pattern, said)
        if code or checked != [str(count[unit])]:
            sys.exit(f'FAILED: {name}: exit {code}, checked {checked} of {count[unit]} {unit}\n{said[-2000:]}')
        for copy, place in changed.items():
            code, said, _ = verdict(commands(HOME / copy))
            if code == 0:
                sys.exit(f'FAILED: {name}, {HOME / copy}')
            if code != 1 or not any('rejected' in x and place in x for x in said.splitlines()):
                sys.exit(f'FAILED: {name}: {copy} is not rejected at {place}, exit {code}\n{said[-2000:]}')
        hashes = ' and '.join(digest(p) for p in programs)
        print(f'{name} ({version}, sha256 {hashes}): accepted, {seconds:.0f} s; {len(changed)} false copies rejected', flush=True)
    for f in *changed, 'proof.susz':
        (HOME / f).unlink(missing_ok=True)
    print('PASS')


if __name__ == '__main__':
    main(*(sys.argv[1:] or (check.OUT / 'main.ndjson', *check.THEOREMS)))
