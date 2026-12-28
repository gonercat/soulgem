#!/usr/bin/env python3
"""python3 tools/rebuild.py: builds the program from the sources of this repository, as .lake/program/soulgem, and compares it with bin/soulgem.

The proved code comes first in the program: Lean compiles Soulgem/Image/Final.lean and what it imports, and tools/Print.lean writes the
instructions. tools/program.toml leaves out the tactic proofs, but for two files where a term takes a type from one. The C sources in
unproved/ follow, with tables that tools/Tables.lean writes. They load the file and search for proofs; the proof only confines their
machine code (where it writes and jumps), and the theorems hold whatever values it writes.

The theorems are about the bytes of bin/soulgem, so no check of the proof needs this tool: it shows what those bytes are made from.
The compiler, assembler and linker are those of Lean's toolchain, which lean-toolchain fixes. PASS means that each byte agrees."""
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
SOURCE = HERE / 'unproved'
OUT = HERE / '.lake/program/soulgem'
PRINT = HERE / '.lake/program/lean/bin/print'
# Lake may otherwise take compiled files from a cache of the user.
ENV = {**os.environ, 'LAKE_ARTIFACT_CACHE': 'false'}
# Size of the ELF header and its one program header; the file is loaded as a whole at LOAD.
HEADER, LOAD = 120, 0x400000
UNITS = ('loader', '-O2'), ('search', '-O3')
FLAGS = ('-w -std=gnu23 -nostdinc -mno-red-zone -fno-pie -fomit-frame-pointer -fno-asynchronous-unwind-tables -fno-stack-protector '
         '-fcf-protection=none -mno-sse -fno-jump-tables -ffreestanding -fno-builtin -mpopcnt -Xclang -target-feature -Xclang +slow-shld').split()
SCRIPT = """SECTIONS {{ .text {start:#x} : SUBALIGN(8) {{ {objects} *(.text*) *(.rodata*) }} .data : {{ *(.data*) }}
.bss 0x1f000000 (NOLOAD) : {{ *(.bss*) *(COMMON) }} /DISCARD/ : {{ *(.comment) *(.note*) *(.eh_frame*) }} }}
ASSERT(SIZEOF(.data) == 0, "the program has no segment for data")
"""


def do(*cmd, cwd):
    done = subprocess.run([str(c) for c in cmd], cwd=cwd, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    if done.returncode:
        sys.exit(f'FAILED: {cmd[0]}, exit {done.returncode}\n{done.stdout[-3000:]}')
    return done.stdout.strip()


def text_section(elf):
    """The bytes of the section .text of a linked 64-bit file."""
    table, = struct.unpack_from('<Q', elf, 40)
    count, names = struct.unpack_from('<HH', elf, 60)
    rows = [struct.unpack_from('<IIQQQQ', elf, table + 64 * i) for i in range(count)]
    found = [elf[at:at + size] for name, _, _, _, at, size in rows if elf[rows[names][4] + name:].startswith(b'.text\0')]
    if len(found) != 1:
        sys.exit(f'FAILED: {len(found)} sections .text')
    return found[0]


def program(text, entry):
    """A 64-bit file for Linux on x86-64 with one segment, readable and executable."""
    size = HEADER + len(text)
    return (b'\x7fELF\x02\x01\x01' + bytes(9) + struct.pack('<HHIQQQIHHHHHH', 2, 62, 1, entry, 64, 0, 0, 64, 56, 1, 0, 0, 0)
            + struct.pack('<IIQQQQQQ', 1, 5, 0, LOAD, LOAD, size, size, 4096) + text)


def main():
    OUT.unlink(missing_ok=True)
    want = (HERE / 'lean-toolchain').read_text(encoding='utf-8').strip().rpartition(':v')[2]
    if f'version {want},' not in (said := do('lean', '--version', cwd=HERE)):
        sys.exit(f'FAILED: lean-toolchain wants {want}, but `lean` is {said}')
    tools = Path(do('lean', '--print-prefix', cwd=HERE)) / 'bin'
    clang, lld = tools / 'clang', tools / 'ld.lld'
    do('lake', '--log-level=error', '-f', 'tools/program.toml', 'build', 'print', cwd=HERE)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        do(PRINT, tmp, cwd=HERE)
        for unit, level in UNITS:
            do(clang, *FLAGS, '-isystem', SOURCE, '-isystem', tmp, level, '-S', '-o', tmp / f'{unit}.0', SOURCE / f'{unit}_.c', cwd=tmp)
            do(sys.executable, '-I', '-B', SOURCE / 'stores.py', tmp / f'{unit}.0', tmp / f'{unit}.s', cwd=tmp)
        parts = ['proved', *(unit for unit, _ in UNITS)]
        for part in parts:
            do(clang, '-c', '-o', f'{part}.o', f'{part}.s', cwd=tmp)
        script = SCRIPT.format(start=LOAD + HEADER, objects=' '.join(f'{part}.o(.text)' for part in parts))
        (tmp / 'link').write_text(script, encoding='utf-8')
        do(lld, '-static', '-T', 'link', '-e', 'start', '-o', 'linked', *(f'{part}.o' for part in parts), cwd=tmp)
        linked = (tmp / 'linked').read_bytes()
    built = program(text_section(linked), struct.unpack_from('<Q', linked, 24)[0])
    OUT.write_bytes(built)
    OUT.chmod(0o755)
    shipped = (HERE / 'bin/soulgem').read_bytes()
    print(f'{OUT.relative_to(HERE)}: {len(built)} bytes; bin/soulgem: {len(shipped)} bytes')
    if built != shipped:
        at = next((i for i, (a, b) in enumerate(zip(built, shipped)) if a != b), min(len(built), len(shipped)))
        sys.exit(f'FAILED: the first other byte is at {at}')
    print('PASS')


if __name__ == '__main__':
    main()
