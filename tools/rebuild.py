#!/usr/bin/env python3
"""python3 tools/rebuild.py [CLANG LLD]: compiles the C sources in unproved/ and compares the result with bin/soulgem, byte for byte.

These sources are not proved. They load the file and search for proofs; the proof only confines their machine code (where it writes and
jumps), and the theorems hold whatever values it writes. So no check of the proof needs this tool: it shows what the bytes of the program were
compiled from that no Lean file explains. The other bytes, the proved code in front, are taken from bin/soulgem.

The compiler is the clang of Lean's toolchain, which lean-toolchain fixes. unproved/addresses names the places in the proved code that
the C code calls. PASS means that each byte agrees."""
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
SOURCE = HERE / 'unproved'
# Size of the ELF header and its one program header; the file is loaded as a whole at LOAD.
HEADER, LOAD = 120, 0x400000
UNITS = ('loader', '-O2'), ('search', '-O3'), ('layout', '-O3')
FLAGS = ('-w -std=gnu23 -nostdinc -mno-red-zone -fno-pie -fomit-frame-pointer -fno-asynchronous-unwind-tables -fno-stack-protector '
         '-fcf-protection=none -mno-sse -fno-jump-tables -ffreestanding -fno-builtin -mpopcnt -Xclang -target-feature -Xclang +slow-shld').split()
SCRIPT = """SECTIONS {{ .text {start:#x} : SUBALIGN(8) {{ {objects} *(.text*) *(.rodata*) }} .data : {{ *(.data*) }}
.bss 0x1f000000 (NOLOAD) : {{ *(.bss*) *(COMMON) }} /DISCARD/ : {{ *(.comment) *(.note*) *(.eh_frame*) }} }}
"""


def do(*cmd, cwd):
    done = subprocess.run([str(c) for c in cmd], cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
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


def main(clang=None, lld=None):
    if not clang:
        want = (HERE / 'lean-toolchain').read_text(encoding='utf-8').strip().rpartition(':v')[2]
        if f'version {want},' not in (said := do('lean', '--version', cwd=HERE)):
            sys.exit(f'FAILED: lean-toolchain wants {want}, but `lean` is {said}')
        tools = Path(do('lean', '--print-prefix', cwd=HERE)) / 'bin'
        clang, lld = tools / 'clang', tools / 'ld.lld'
    image = (HERE / 'bin/soulgem').read_bytes()
    names = {n: int(a, 16) for n, a in (x.split() for x in (SOURCE / 'addresses').read_text(encoding='utf-8').splitlines())}
    front = names.pop('unproved')
    print(do(clang, '--version', cwd=HERE).splitlines()[0])
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for unit, level in UNITS:
            do(clang, *FLAGS, '-isystem', SOURCE, level, '-S', '-o', tmp / f'{unit}.0', SOURCE / f'{unit}_.c', cwd=tmp)
            do(sys.executable, '-I', '-B', SOURCE / 'stores.py', tmp / f'{unit}.0', tmp / f'{unit}.s', cwd=SOURCE)
            do(clang, '-c', '-o', f'{unit}.o', f'{unit}.s', cwd=tmp)
        objects = ' '.join(f'{unit}.o(.text)' for unit, _ in UNITS)
        script = ''.join(f'{n} = {a:#x};\n' for n, a in names.items()) + SCRIPT.format(start=LOAD + front, objects=objects)
        (tmp / 'link').write_text(script, encoding='utf-8')
        do(lld, '-static', '-T', 'link', '-e', 'start', '-o', 'linked', *(f'{unit}.o' for unit, _ in UNITS), cwd=tmp)
        built = text_section((tmp / 'linked').read_bytes())
    shipped = image[front:]
    print(f'proved code: {front - HEADER} bytes; code from unproved/: {len(built)} bytes, in bin/soulgem {len(shipped)}')
    if built != shipped:
        at = next((i for i, (a, b) in enumerate(zip(built, shipped)) if a != b), min(len(built), len(shipped)))
        sys.exit(f'FAILED: the first other byte is at {front + at}')
    print('PASS')


if __name__ == '__main__':
    main(*sys.argv[1:])
