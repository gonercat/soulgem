#!/usr/bin/env python3
"""Generate Policy/ReplayVendored.lean from the 4.36 toolchain's src/lean/Lean/Replay.lean (instrument MR).

The output is Replay's own code with the kernel swapped for Policy/ReplayModel.lean's model: every substitution below
must apply exactly once, and the unified diff against the source is printed, so a reader sees the whole difference.

usage: vendor_replay.py REPLAY_LEAN GITHASH [--write | --check]
  GITHASH  the lean4 commit REPLAY_LEAN comes from (`lean --githash` of the toolchain); written as
           `toolchainGithash`, which the policy binary compares with its own `Lean.githash` before evaluating P
  --write  write Policy/ReplayVendored.lean
  --check  print VENDOR SAME or VENDOR DIFFERENT (the committed file against a fresh generation); exit 1 if different
"""
import difflib
import hashlib
import pathlib
import sys

OUT = pathlib.Path(__file__).with_name("ReplayVendored.lean")

# (old, new): each must occur exactly once in the source.
SUBS = [
    ("  env : Kernel.Environment\n", "  env : Soulgem.Policy.ModelEnv\n"),
    # P's trace must be a total Lean function (k-policy436 r3): a `partial def` is an opaque constant in Lean's logic,
    # so `InPolicy` would not mean what the binary computes. So the monad is pure (`Except` in place of `IO`; Replay
    # does no IO but throw) and the two mutually recursive functions take fuel; running out is a refusal, never an
    # acceptance. Each call to `replayConstant` on a name still to do moves it out of `remaining` before it recurses,
    # so the depth is at most two calls per name plus `Eq`'s: `replay` gives `2 * newConstants.size + 4`.
    ("abbrev M := ReaderT Context <| StateRefT State IO\n",
     "abbrev M := ReaderT Context <| StateT State (Except IO.Error)\n"),
    ("partial def replayConstant (name : Name) : M Unit := do\n",
     "def replayConstant (fuel : Nat) (name : Name) : M Unit := do\n"
     "  let fuel + 1 := fuel | throw <| .userError \"policy: replay fuel exhausted\"\n"),
    ("    replayConstants ci.getUsedConstantsAsSet\n", "    replayConstants fuel ((← get).env.usedOf ci)\n"),
    ("              replayConstants ctor.getUsedConstantsAsSet\n",
     "              replayConstants fuel ((← get).env.usedOf ctor)\n"),
    ("          replayConstant `Eq\n", "          replayConstant fuel `Eq\n"),
    ("partial def replayConstants (names : NameSet) : M Unit := do\n  for n in names do replayConstant n\n",
     "def replayConstants (fuel : Nat) (names : NameSet) : M Unit := do\n"
     "  let fuel + 1 := fuel | throw <| .userError \"policy: replay fuel exhausted\"\n"
     "  for n in names do replayConstant fuel n\n"),
    ("  let (_, s) ← StateRefT'.run (s := { env, remaining }) do\n",
     "  let (_, s) ← StateT.run (s := { env, remaining }) do\n"),
    ("        replayConstant n\n", "        replayConstant (2 * newConstants.size + 4) n\n"),
    # P's equality, not the opaque `Expr.eqv` (Policy/Struct.lean): in the model both sides are E's own record, so
    # any reflexive equality gives the same verdict; the substitution keeps P free of opaque functions.
    ("              info.type == info'.type &&\n",
     "              Soulgem.Policy.exprEq info.type info'.type &&\n"),
    ("      if ! (info == info') then throw <| IO.userError s!\"Invalid constructor {ctor}\"\n",
     "      if ! Soulgem.Policy.ciEq (.ctorInfo info) (.ctorInfo info') then throw <| IO.userError s!\"Invalid constructor {ctor}\"\n"),
    ("      if ! (info == info') then throw <| IO.userError s!\"Invalid recursor {ctor}\"\n",
     "      if ! Soulgem.Policy.ciEq (.recInfo info) (.recInfo info') then throw <| IO.userError s!\"Invalid recursor {ctor}\"\n"),
    # The trace: Replay returns only after comparing every postponed constructor and recursor.
    ("  return s.env\n",
     "  return { s.env with comparedCtors := s.postponedConstructors, comparedRecs := s.postponedRecursors }\n"),
    (
        "/-- Use the current `Environment` to throw a `Kernel.Exception`. -/\n"
        "def throwKernelException (ex : Kernel.Exception) : M Unit := do\n"
        "  throw <| .userError <| (← ex.toMessageData {} |>.toString)\n\n",
        "",
    ),
    (
        "  match (← get).env.addDeclCore 0 0 d (cancelTk? := none) with\n"
        "  | .ok env => modify fun s => { s with env := env }\n"
        "  | .error ex => throwKernelException ex\n",
        # The environment is taken out of the state first, so the model updates it in place (a shared HashMap is
        # copied on every insert: 18 s per replay of Init, run polr2-mut-2).
        "  let env ← modifyGet fun s => (s.env, { s with env := default })\n"
        "  match Soulgem.Policy.modelAddDecl env d with\n"
        "  | .ok env => modify fun s => { s with env := env }\n"
        "  | .error ex => throw <| .userError ex\n",
    ),
    # (The used-constant sets come from the model's cache, ModelEnv.usedOf: the same set, computed once for H; see the
    # fuel substitutions above.)
    (
        "public def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) :\n"
        "    IO Kernel.Environment := do\n",
        "def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Soulgem.Policy.ModelEnv) :\n"
        "    Except IO.Error Soulgem.Policy.ModelEnv := do\n",
    ),
]
START = "namespace Replay\n"
END = "end Kernel.Environment\n"


def generate(src: str, digest: str, githash: str) -> str:
    assert len(githash) == 40 and all(ch in "0123456789abcdef" for ch in githash), f"GITHASH not a full sha: {githash!r}"
    assert src.count(START) == 1 and src.count(END) == 1, "Replay.lean: section markers not found once each"
    body = src[src.index(START): src.index(END)]
    for old, new in SUBS:
        n = body.count(old)
        assert n == 1, f"substitution applies {n} times, expected 1: {old[:60]!r}"
        body = body.replace(old, new)
    notice = src[: src.index("-/\n") + 3]  # the source's copyright and licence block, kept verbatim
    assert notice.startswith("/-\nCopyright"), "Replay.lean: licence block not at the top"
    head = notice + (
        f"-- GENERATED by Policy/vendor_replay.py from the 4.36 toolchain's Lean/Replay.lean (sha256 {digest}).\n"
        "-- Do not edit: rerun the script. The kernel is Policy/ReplayModel.lean's model; nothing here runs a kernel.\n"
        "import Policy.ReplayModel\n\nopen Lean\n\nnamespace Soulgem.Policy.Vendored\n\n"
    )
    pin = (
        "/-- The lean4 commit of the Replay.lean this file was generated from; the policy binary refuses to evaluate P\n"
        "when its own `Lean.githash` differs (k-policy436 r3: the vendored copy cannot drift from the toolchain). -/\n"
        f'def toolchainGithash : String := "{githash}"\n\n'
    )
    return head + pin + body + "end Soulgem.Policy.Vendored\n"


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    if len(sys.argv) != 4 or sys.argv[3] not in ("--write", "--check"):
        print(__doc__)
        return 2
    raw = pathlib.Path(sys.argv[1]).read_bytes()
    src = raw.decode("utf-8").replace("\r\n", "\n")
    out = generate(src, hashlib.sha256(raw).hexdigest(), sys.argv[2])
    if sys.argv[3] == "--write":
        OUT.write_text(out, encoding="utf-8", newline="\n")
        diff = difflib.unified_diff(src.splitlines(), out.splitlines(), "Replay.lean", OUT.name, lineterm="", n=0)
        print("\n".join(diff))
        print(f"VENDOR WROTE {OUT}")
        return 0
    same = OUT.exists() and OUT.read_text(encoding="utf-8") == out
    print("VENDOR SAME" if same else "VENDOR DIFFERENT")
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
