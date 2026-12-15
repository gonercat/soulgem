#!/usr/bin/env python3
"""List every claim-text line a change to policy P can make false (k-policy436 r1 B2's mechanism fix).

r1 B2: the pack's list of claim sentences a P change touches was written from memory and missed four K-plan lines.
A first version of this tool took terms from the diff's changed lines; on r1's own diff (a new module) it hit 400 of
K-plan's 524 lines, so it separated nothing. This version takes the terms from the claim side:
- SYMBOLS: the names the claim texts give P, its inputs, its clauses, its consumer and the K.6 obligation tied to
  clause 3 (K-plan §2 K-replay, §3.1-3.2, §4 K.P; GOAL-v02 C6);
- the record fields P's code reads (`.field` accessors of Lean's ConstantInfo structures in the policy source),
  matched only where a claim text writes them in backticks.
Every claim line holding a term is printed; the pack states each one edited (new text) or unchanged (reason).

usage: claimhits.py POLICY_SRC CLAIM_FILE...
  POLICY_SRC  the policy's Lean source (Policy/Defs.lean)
  CLAIM_FILE  a text file, or DIR@REV:PATH read with `git -C DIR show REV:PATH`
  claimhits.py --selftest SOULGEM_REPO   r1's control: K-plan at d7ec1faa must hit 139-141, 221-222, 298-299, 310
Prints the terms, then `HIT file:line [terms] text` per hit, then `CLAIMHITS N hits of M lines read`.
"""
import re
import subprocess
import sys

SYMBOLS = [r"\bP\b", r"\bB_K\b", r"\bInPolicy\b", r"\bpolicyB\b", r"K-replay", r"[Cc]lause [0-9]", r"\bbaseline\b",
           r"O-IND", r"\bK\.P\b"]
# Fields of Lean's ConstantInfo structures (Lean/Declaration.lean), the universe the accessor regex draws from.
FIELDS = {"levelParams", "type", "value", "hints", "safety", "all", "isUnsafe", "kind", "numParams", "numIndices",
          "ctors", "numNested", "isRec", "isReflexive", "induct", "cidx", "numFields", "numMotives", "numMinors",
          "rules", "k", "ctor", "nfields", "rhs"}
R1_EXPECTED = {139, 140, 141, 221, 222, 298, 299, 310}


def sh(*args: str) -> str:
    return subprocess.run(args, check=True, capture_output=True, text=True, encoding="utf-8").stdout


def read_text(spec: str) -> list[str]:
    if "@" in spec and ":" in spec.split("@", 1)[1]:
        repo, rest = spec.split("@", 1)
        return sh("git", "-C", repo, "show", rest).splitlines()
    with open(spec, encoding="utf-8", errors="replace") as f:
        return f.read().replace("\r\n", "\n").split("\n")


def terms_of(policy_src: str) -> list[str]:
    read = {f for f in re.findall(r"\.([A-Za-z]+)\b", "\n".join(read_text(policy_src))) if f in FIELDS}
    return SYMBOLS + [r"`" + re.escape(f) + r"`" for f in sorted(read)]


def hits(terms: list[str], lines: list[str]) -> list[tuple[int, list[str], str]]:
    out = []
    for i, ln in enumerate(lines, 1):
        found = [t for t in terms if re.search(t, ln)]
        if found:
            out.append((i, found, ln.strip()))
    return out


def selftest(repo: str) -> int:
    src = f"{repo}@d7ec1faa:design/K-plan.md"
    got = {i for i, _, _ in hits(SYMBOLS + [r"`numIndices`", r"`numNested`"], read_text(src))}
    missing = sorted(R1_EXPECTED - got)
    print(f"CLAIMHITS selftest: r1 lines expected {sorted(R1_EXPECTED)}, missing {missing}, hits {len(got)}")
    return 1 if missing else 0


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    argv = sys.argv[1:]
    if len(argv) == 2 and argv[0] == "--selftest":
        return selftest(argv[1])
    if len(argv) < 2:
        print(__doc__)
        return 2
    terms = terms_of(argv[0])
    print(f"CLAIMHITS terms {terms}")
    total = read = 0
    for c in argv[1:]:
        lines = read_text(c)
        read += len(lines)
        for i, found, ln in hits(terms, lines):
            total += 1
            print(f"HIT {c}:{i} {found} {ln[:220]}")
    print(f"CLAIMHITS {total} hits of {read} lines read")
    return 0


if __name__ == "__main__":
    sys.exit(main())
