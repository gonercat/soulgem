#!/usr/bin/env python3
"""Compare P's keyed names (Policy/Defs.lean `keyedNames`) with the name literals of the 4.36 kernel and checker.

usage: keyedcheck.py LEAN4_SRC_DIR [DEFS_LEAN]
LEAN4_SRC_DIR is a lean4 checkout's src/ at v4.36.0 (611c117b). Reads every file of src/kernel, the two kernel-called
helpers of src/library/util.cpp (mk_bool_true/false), Lean/Expr.lean's `Literal.type`, Lean/Replay.lean and
LeanChecker.lean. Prints the files read, every literal found with its classification, and two mismatch lists: literals
neither keyed nor listed as not keyed with a reason, and keyed names no source line names. Exit 0 only if both are
empty (K-plan §3.3: "K.6 compares the result with P's list in both directions and is red on any mismatch").
"""
import re
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", newline="\n")

# Name literals the kernel builds that are not constants it trusts, each with its reason (K-plan §3.3 at 470d5ce,
# re-read at 611c117b).
NOT_KEYED = {
    "_kernel_fresh": "prefix of free-variable names, never a constant (type_checker.cpp:1243)",
    "_ind_fresh": "prefix of fresh names in inductive elaboration (inductive.cpp:1374)",
    "_nested": "prefix of auxiliary names in nested elimination; a clash refuses (inductive.cpp)",
    "_nested_fresh": "prefix of fresh names in nested elimination (inductive.cpp:1376)",
    "dontcare": "placeholder for unused binders, never looked up (type_checker.cpp:1248)",
    "__expr_for_default_constructor__": "the default value of `expr`, never looked up (expr.cpp:126)",
    "rec": "suffix of the generated recursor's name `I.rec` (inductive.cpp:24)",
    "motive": "binder name of the recursor's motive (inductive.cpp:643)",
    "a": "binder name",
    "u": "universe parameter name of generated declarations",
    "v": "universe parameter name of generated declarations",
    "trace": "option-name prefix (trace.cpp:19)",
}

CPP_PATTERNS = [
    re.compile(r'name\s*\{\s*((?:"[^"]*"\s*,?\s*)+)\}'),
    re.compile(r'name\s*\(\s*"([^"]*)"\s*\)'),
    re.compile(r'new_persistent_expr_const\s*\(\s*\{\s*((?:"[^"]*"\s*,?\s*)+)\}\s*\)'),
    re.compile(r'new_persistent_expr_const\s*\(\s*"([^"]*)"\s*\)'),
    re.compile(r'mk_constant\s*\(\s*"([^"]*)"'),
    re.compile(r'\.get\s*\(\s*"([^"]*)"\s*\)'),
]


def cpp_literals(text):
    for pat in CPP_PATTERNS:
        for m in pat.finditer(text):
            parts = re.findall(r'"([^"]*)"', m.group(0))
            yield ".".join(parts), text.count("\n", 0, m.start()) + 1


def blank_comments(text):
    """Lean comments replaced by spaces (newlines kept, so line numbers hold): doc spans like `Environment` are prose."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
            out.append("  ")
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
            out.append("  ")
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif two == "--":
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def lean_literals(text):
    # A name literal `A.b, not a code span `A.b` (closing backtick) and not a string's content.
    for m in re.finditer(r"`([A-Za-z_][A-Za-z0-9_.']*)(?![A-Za-z0-9_.'`])", blank_comments(text)):
        yield m.group(1), text.count("\n", 0, m.start()) + 1


def keyed_from_defs(path):
    text = path.read_text(encoding="utf-8", errors="replace")
    m = re.search(r"def keyedNames : List Name :=\s*\[(.*?)\]", text, re.S)
    if not m:
        sys.exit(f"keyedcheck: no `def keyedNames` list in {path}")
    return set(re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)", m.group(1)))


def main():
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    src = Path(sys.argv[1])
    defs = Path(sys.argv[2]) if len(sys.argv) == 3 else Path(__file__).with_name("Defs.lean")
    keyed = keyed_from_defs(defs)
    found = {}  # name -> list of "file:line"
    read = []

    def add(name, where):
        found.setdefault(name, []).append(where)

    kernel = sorted((src / "kernel").glob("*.[ch]*"))
    if not kernel:
        sys.exit(f"keyedcheck: no files under {src / 'kernel'}")
    for f in kernel:
        read.append(f"kernel/{f.name}")
        for n, line in cpp_literals(f.read_text(encoding="utf-8", errors="replace")):
            add(n, f"kernel/{f.name}:{line}")
    # util.cpp: only the two helpers the kernel calls (type_checker.cpp:600-601, 665), whose names come from
    # library/constants.cpp's get_bool_true_name / get_bool_false_name.
    util = (src / "library" / "util.cpp")
    if util.exists():
        read.append("library/util.cpp (mk_bool_true/false)")
        for line_no, line in enumerate(util.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            m = re.search(r"get_bool_(true|false)_name\(\)", line)
            if m:
                add(f"Bool.{m.group(1)}", f"library/util.cpp:{line_no}")
    else:
        print(f"NOT READ: {util} (absent: Bool.true/Bool.false fall back to the kernel's own literals)")
    expr = src / "Lean" / "Expr.lean"
    if expr.exists():
        text = expr.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"def Literal\.type : Literal → Expr\n(.*?)\n\n", text, re.S)
        if not m:
            sys.exit("keyedcheck: Literal.type not found in Lean/Expr.lean")
        read.append("Lean/Expr.lean (Literal.type)")
        base = text.count("\n", 0, m.start(1)) + 1
        for n, line in lean_literals(m.group(1)):
            add(n, f"Lean/Expr.lean:{base + line - 1}")
    else:
        print(f"NOT READ: {expr}")
    for rel in ("Lean/Replay.lean", "LeanChecker.lean"):
        f = src / rel
        if not f.exists():
            print(f"NOT READ: {f}")
            continue
        read.append(rel)
        for n, line in lean_literals(f.read_text(encoding="utf-8", errors="replace")):
            add(n, f"{rel}:{line}")

    print(f"read {len(read)} files ({len(kernel)} of src/kernel): {', '.join(read)}")
    print(f"literals found: {len(found)}; keyed names in {defs.name}: {len(keyed)}")
    unclassified = []
    for n in sorted(found):
        cls = "KEYED" if n in keyed else ("not keyed: " + NOT_KEYED[n] if n in NOT_KEYED else "UNCLASSIFIED")
        print(f"  {n:36} {cls:12.60} {', '.join(found[n][:3])}")
        if cls == "UNCLASSIFIED":
            unclassified.append(n)
    unsourced = sorted(keyed - set(found))
    print(f"unclassified literals: {len(unclassified)} {unclassified}")
    print(f"keyed names with no source literal: {len(unsourced)} {unsourced}")
    sys.exit(0 if not unclassified and not unsourced else 1)


if __name__ == "__main__":
    main()
