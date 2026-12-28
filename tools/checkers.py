#!/usr/bin/env python3
"""checkers.py [--shard I N] [PROOF THEOREM...]: con-ron and gruszka accept the proof and reject three altered copies of it (plants.py).

Default: the proof and the theorems of check.py. gruszka and susz are built once in .lake/checkers, with network, git and rustup.
--shard I N runs every Nth run of a checker on a file, from the Ith (0 to N - 1): the N shards together run all of them, each in a clone of its own.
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


def con_ron():
    """Version, programs, their commands on a file, and what they count and how they say it."""
    program = Path(do('lake', 'env', 'lean', '--print-prefix')) / 'bin/con-ron'
    return (f'of {check.lean()}', [program], lambda f: [[program, '--verified', f'--jobs={check.JOBS}', f]],
            'records', r'accepted (\d+) declarations')


def gruszka():
    program, susz = from_git('https://github.com/jasisz/gruszka', GRUSZKA, 'gruszka'), from_crates('susz', SUSZ)
    packed = HOME / 'proof.susz'
    return (f'{GRUSZKA[:12]} with susz {SUSZ}', [program, susz],
            lambda f: [[susz, 'pack', '--no-index', f, packed], [program, packed, check.JOBS]], 'records', r'declarations (\d+) \(blocks')


CHECKERS = {'con-ron': con_ron, 'gruszka': gruszka}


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


def main(index, shards, proof, *theorems):
    HOME.mkdir(parents=True, exist_ok=True)
    try:
        count, changed = plants.main(proof, HOME, *theorems)
    except ValueError as e:
        sys.exit(f'FAILED: {proof} is no whole export: {e}')
    print(f'{proof}: {count["constants"]} declarations, with {", ".join(theorems)}', f'sha256 {digest(proof)}', sep='\n', flush=True)
    every = [(name, copy) for name in CHECKERS for copy in (None, *changed)]
    mine = every[index::shards]
    if not mine:
        sys.exit(f'FAILED: shard {index} of {shards} has none of the {len(every)} runs')
    ready = {name: CHECKERS[name]() for name in dict(mine)}
    for name, copy in mine:
        version, programs, commands, unit, pattern = ready[name]
        code, said, seconds = verdict(commands(HOME / copy if copy else proof))
        if not copy:
            checked = re.findall(pattern, said)
            if code or checked != [str(count[unit])]:
                sys.exit(f'FAILED: {name}: exit {code}, checked {checked} of {count[unit]} {unit}\n{said[-2000:]}')
        elif code == 0:
            sys.exit(f'FAILED: {name}, {HOME / copy}')
        elif code != 1 or not any('rejected' in x and changed[copy] in x for x in said.splitlines()):
            sys.exit(f'FAILED: {name}: {copy} is not rejected at {changed[copy]}, exit {code}\n{said[-2000:]}')
        hashes = ' and '.join(digest(p) for p in programs)
        print(f'{name} ({version}, sha256 {hashes}): {f"rejects {copy}" if copy else "accepts the proof"}, {seconds:.0f} s', flush=True)
    for f in *changed, 'proof.susz':
        (HOME / f).unlink(missing_ok=True)
    print(f'PASS: {len(mine)} of {len(every)} runs' if shards > 1 else 'PASS')


if __name__ == '__main__':
    args, index, shards = sys.argv[1:], 0, 1
    if args[:1] == ['--shard']:
        if len(args) < 3 or not (args[1] + args[2]).isdigit() or int(args[1]) >= int(args[2]):
            sys.exit(__doc__)
        index, shards, args = int(args[1]), int(args[2]), args[3:]
    main(index, shards, *(args or (check.OUT / 'main.ndjson', *check.THEOREMS)))
