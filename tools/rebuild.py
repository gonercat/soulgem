#!/usr/bin/env python3
"""python3 tools/rebuild.py [--write]: compiles the program again as .lake/program/soulgem and compares it with bin/soulgem, byte for byte.

The compiler is Soulgem/Compiler (Gen and what it imports), run by Soulgem/Image/Compiled.lean; the assembler is the clang of Lean's
toolchain. The tactic proofs are left out, which the program does not need. No check of the proof needs this tool: Soulgem/Image compares
the shipped bytes with the instructions in Lean's kernel. --write puts the result in the place of bin/soulgem and compares nothing."""
import shutil
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
from check import Failed, lean, run

FOLDER = HERE / '.lake/program'
OUT = FOLDER / 'soulgem'
CONFIG = FOLDER / 'lakefile.toml'
LAKE = 'lake', '-f', str(CONFIG.relative_to(HERE))
# Changes to lakefile.toml: a build folder of its own, and `sorry` for each `by`.
CHANGES = [('name = "soulgem"\n', 'name = "program"\nbuildDir = ".lake/program/lean"\n'),
           ('[leanOptions]\n', '[leanOptions]\ndebug.byAsSorry = true\nwarn.sorry = false\n')]
# A term of each of these takes a type from one of its proofs.
PROOFS = '''
[[lean_lib]]
name = "Proofs"
roots = ["Soulgem.Checker.Blocks.InCxt", "Soulgem.Checker.Blocks.BlkSelf"]
leanOptions = { debug.byAsSorry = false }
'''


def config():
    text = (HERE / 'lakefile.toml').read_text(encoding='utf-8')
    for old, new in CHANGES:
        if text.count(old) != 1:
            raise Failed(f'lakefile.toml has {text.count(old)} times {old!r}')
        text = text.replace(old, new)
    CONFIG.write_text(text + PROOFS, encoding='utf-8')


def main(*args):
    if args not in ((), ('--write',)):
        sys.exit(__doc__)
    FOLDER.mkdir(parents=True, exist_ok=True)
    OUT.unlink(missing_ok=True)
    version = lean()
    config()
    tools, shipped = f'{run("lean", "--print-prefix")}/bin', HERE / 'bin/soulgem'
    run(*LAKE, 'build', 'Soulgem.Image.Compiled')
    with tempfile.TemporaryDirectory() as tmp:
        text, code = f'{tmp}/image.s', f'{tmp}/image.o'
        run(*LAKE, 'env', 'env', f'IMAGE_TEXT={text}', 'lean', 'tools/Image.lean')
        run(f'{tools}/clang', '--target=x86_64-linux-gnu', '-c', '-o', code, text)
        run(f'{tools}/ld.lld', '-m', 'elf_x86_64', '--oformat=binary', '-Ttext=0x400000', '-e', '0', '-o', str(OUT), code)
    OUT.chmod(0o755)
    if args:
        shutil.copy(OUT, shipped)
        return f'{version}: written, {OUT.stat().st_size} bytes, not compared'
    built, old = OUT.read_bytes(), shipped.read_bytes()
    if built != old:
        at = next((i for i, (a, b) in enumerate(zip(built, old)) if a != b), min(len(built), len(old)))
        raise Failed(f'built {len(built)} bytes, shipped {len(old)}, the first other byte is at {at}')
    return f'PASS: {len(built)} bytes, {version}'


if __name__ == '__main__':
    try:
        print(main(*sys.argv[1:]))
    except Failed as e:
        sys.exit(f'FAILED: {e}')
