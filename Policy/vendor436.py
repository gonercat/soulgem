#!/usr/bin/env python3
"""Generate and check Policy's copies of Lean v4.36.0 sources (Lean436, Export436, ReplayVendored).

Each output is a fixed transform of upstream files pinned by sha256; git blob ids of the pins equal
leanprover/lean4 tag v4.36.0 (src/<path>).

usage: vendor436.py UPSTREAM [--write | --check | --selftest]
  UPSTREAM    the v4.36.0 toolchain's src/lean directory
  --write     write the three outputs next to this script, printing each diff against the committed file
  --check     VENDOR SAME or VENDOR DIFFERENT per output; rc 1 on any difference or pin mismatch
  --selftest  plant a one-token edit in an upstream file and in each output; each must be refused
"""
import difflib
import hashlib
import pathlib
import shutil
import sys
import tempfile

PINS = {
    "Lean/Declaration.lean": "3c0a5641cdd36fede77a3a2fd07a151968b78a8cf235fd0e9fe70e82603fff3d",
    "Lean/Util/FoldConsts.lean": "bc3748d1faae55d11cc0fcf3e9d74935c01187c499d36ceadffcb0df46bbfbf3",
    "LeanExport/Parse.lean": "93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972",
    "Lean/Replay.lean": "251ed00e1cedd95c5d1fc4104ac191beb1de618abbc2fc49319ff0e37d139329",
}
HERE = pathlib.Path(__file__).parent


class PinError(Exception):
    pass


def lines(src: str, first: int, last: int) -> str:
    return "".join(src.splitlines(keepends=True)[first - 1: last])


def substitute(body: str, subs: list[tuple[str, str, int]], where: str) -> str:
    for old, new, count in subs:
        n = body.count(old)
        assert n == count, f"{where}: substitution applies {n} times, expected {count}: {old[:60]!r}"
        body = body.replace(old, new)
    return body


def drop_export_paragraphs(text: str, expected: int) -> str:
    paras = text.split("\n\n")
    kept = [p for p in paras if not p.lstrip("\n").startswith("@[export ")]
    assert len(paras) - len(kept) == expected, f"Declaration.lean: {len(paras) - len(kept)} @[export] paragraphs, expected {expected}"
    assert all("@[export" not in p for p in kept), "Declaration.lean: an @[export] inside a kept paragraph"
    return "\n\n".join(kept)


def lean436(up: dict[str, str]) -> str:
    decl, fold = up["Lean/Declaration.lean"], up["Lean/Util/FoldConsts.lean"]
    head = (
        lines(decl, 1, 5)
        + "-- From the v4.36.0 toolchain's src/lean/Lean/Declaration.lean: the declarations 4.38 changed, without `@[export]`.\n"
        "-- vendored: Soulgem.Policy = Lean\n"
        "module\n\npublic import Lean.Declaration\npublic import Lean.Util.FoldConsts\n\n@[expose] public section\n\n"
        "namespace Soulgem.Policy\nopen Lean\n\n"
    )
    part1 = drop_export_paragraphs(lines(decl, 156, 304), 4)
    part2 = drop_export_paragraphs(lines(decl, 406, 527), 0)
    tail = "\n-- From the v4.36.0 toolchain's src/lean/Lean/Util/FoldConsts.lean.\n" + lines(fold, 64, 76)
    return head + part1 + "\n" + part2 + tail + "\nend Soulgem.Policy\n"


def export436(up: dict[str, str]) -> str:
    src = up["LeanExport/Parse.lean"]
    notice_end = src.index("-/\n") + 3
    out = src[:notice_end] + (
        "-- From the v4.36.0 toolchain's src/lean/LeanExport/Parse.lean, over Policy/Lean436's 4.36 declaration types.\n"
        "-- vendored: Soulgem.Policy.LeanExport = LeanExport\n"
    ) + src[notice_end:]
    return substitute(out, [
        ("\nprelude\n", "\n", 1),
        ("public import Lean.Declaration\n", "public import Policy.Lean436\n", 1),
        ("namespace LeanExport\n", "namespace Soulgem.Policy.LeanExport\n", 1),
        ("end LeanExport\n", "end Soulgem.Policy.LeanExport\n", 1),
        ("Lean.ConstantInfo", "ConstantInfo", 3),
    ], "Parse.lean")


REPLAY_SUBS = [
    ("  env : Kernel.Environment\n", "  env : Soulgem.Policy.ModelEnv\n", 1),
    ("abbrev M := ReaderT Context <| StateRefT State IO\n",
     "abbrev M := ReaderT Context <| StateT State (Except IO.Error)\n", 1),
    ("partial def replayConstant (name : Name) : M Unit := do\n",
     "def replayConstant (fuel : Nat) (name : Name) : M Unit := do\n"
     "  let fuel + 1 := fuel | throw <| .userError \"policy: replay fuel exhausted\"\n", 1),
    ("    replayConstants ci.getUsedConstantsAsSet\n", "    replayConstants fuel ((← get).env.usedOf ci)\n", 1),
    ("              replayConstants ctor.getUsedConstantsAsSet\n",
     "              replayConstants fuel ((← get).env.usedOf ctor)\n", 1),
    ("          replayConstant `Eq\n", "          replayConstant fuel `Eq\n", 1),
    ("partial def replayConstants (names : NameSet) : M Unit := do\n  for n in names do replayConstant n\n",
     "def replayConstants (fuel : Nat) (names : NameSet) : M Unit := do\n"
     "  let fuel + 1 := fuel | throw <| .userError \"policy: replay fuel exhausted\"\n"
     "  for n in names do replayConstant fuel n\n", 1),
    ("  let (_, s) ← StateRefT'.run (s := { env, remaining }) do\n",
     "  let (_, s) ← StateT.run (s := { env, remaining }) do\n", 1),
    ("        replayConstant n\n", "        replayConstant (2 * newConstants.size + 4) n\n", 1),
    ("              info.type == info'.type &&\n", "              Soulgem.Policy.exprEq info.type info'.type &&\n", 1),
    ("      if ! (info == info') then throw <| IO.userError s!\"Invalid constructor {ctor}\"\n",
     "      if ! Soulgem.Policy.ciEq (.ctorInfo info) (.ctorInfo info') then throw <| IO.userError s!\"Invalid constructor {ctor}\"\n", 1),
    ("      if ! (info == info') then throw <| IO.userError s!\"Invalid recursor {ctor}\"\n",
     "      if ! Soulgem.Policy.ciEq (.recInfo info) (.recInfo info') then throw <| IO.userError s!\"Invalid recursor {ctor}\"\n", 1),
    ("  return s.env\n",
     "  return { s.env with comparedCtors := s.postponedConstructors, comparedRecs := s.postponedRecursors }\n", 1),
    ("/-- Use the current `Environment` to throw a `Kernel.Exception`. -/\n"
     "def throwKernelException (ex : Kernel.Exception) : M Unit := do\n"
     "  throw <| .userError <| (← ex.toMessageData {} |>.toString)\n\n", "", 1),
    ("  match (← get).env.addDeclCore 0 0 d (cancelTk? := none) with\n"
     "  | .ok env => modify fun s => { s with env := env }\n"
     "  | .error ex => throwKernelException ex\n",
     "  let env ← modifyGet fun s => (s.env, { s with env := default })\n"
     "  match Soulgem.Policy.modelAddDecl env d with\n"
     "  | .ok env => modify fun s => { s with env := env }\n"
     "  | .error ex => throw <| .userError ex\n", 1),
    ("public def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) :\n"
     "    IO Kernel.Environment := do\n",
     "def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Soulgem.Policy.ModelEnv) :\n"
     "    Except IO.Error Soulgem.Policy.ModelEnv := do\n", 1),
]


def replay_vendored(up: dict[str, str]) -> str:
    src = up["Lean/Replay.lean"]
    start, end = "namespace Replay\n", "end Kernel.Environment\n"
    assert src.count(start) == 1 and src.count(end) == 1, "Replay.lean: section markers not found once each"
    body = substitute(src[src.index(start): src.index(end)], REPLAY_SUBS, "Replay.lean")
    notice = src[: src.index("-/\n") + 3]
    assert notice.startswith("/-\nCopyright"), "Replay.lean: licence block not at the top"
    return notice + (
        "-- GENERATED by Policy/vendor436.py from the v4.36.0 toolchain's Lean/Replay.lean; the kernel is Policy/ReplayModel.lean's model.\n"
        "module\n\npublic import Policy.ReplayModel\n\n@[expose] public section\n\nopen Lean\n\nnamespace Soulgem.Policy.Vendored\n\n"
    ) + body + "end Soulgem.Policy.Vendored\n"


OUTPUTS = {"Lean436.lean": lean436, "Export436.lean": export436, "ReplayVendored.lean": replay_vendored}


def read_upstream(upstream: pathlib.Path) -> dict[str, str]:
    up = {}
    for rel, pin in PINS.items():
        raw = (upstream / rel).read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        if got != pin:
            raise PinError(f"VENDOR REFUSED: {upstream / rel} sha256 {got}, pinned {pin} (not v4.36.0's {rel})")
        up[rel] = raw.decode("utf-8")
    return up


def check(upstream: pathlib.Path, outdir: pathlib.Path) -> list[str]:
    up = read_upstream(upstream)
    bad = []
    for name, gen in OUTPUTS.items():
        path = outdir / name
        same = path.exists() and path.read_bytes().decode("utf-8") == gen(up)
        print(f"VENDOR {'SAME' if same else 'DIFFERENT'} {name}")
        if not same:
            bad.append(name)
    print(f"VENDOR {len(OUTPUTS) - len(bad)} of {len(OUTPUTS)} outputs equal their generation from {len(PINS)} pinned sources")
    return bad


def flip_token(path: pathlib.Path, token: str) -> None:
    text = path.read_text(encoding="utf-8")
    assert token in text, f"plant token {token!r} absent from {path}"
    path.write_text(text.replace(token, token + "X", 1), encoding="utf-8", newline="\n")


def selftest(upstream: pathlib.Path) -> int:
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        t = pathlib.Path(tmp)
        up, out = t / "up", t / "out"
        for rel in PINS:
            (up / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(upstream / rel, up / rel)
        out.mkdir()
        for name in OUTPUTS:
            shutil.copyfile(HERE / name, out / name)
        if check(up, out):
            print("SELFTEST FAIL: control (unplanted copies) differs")
            return 1
        flip_token(up / "Lean/Replay.lean", "replayConstant")
        try:
            check(up, out)
            print("SELFTEST FAIL: upstream plant accepted")
            failures += 1
        except PinError as e:
            print(f"SELFTEST plant upstream Replay.lean refused: {e}")
        shutil.copyfile(upstream / "Lean/Replay.lean", up / "Lean/Replay.lean")
        for name, token in (("Lean436.lean", "isRec"), ("Export436.lean", "constMap"), ("ReplayVendored.lean", "fuel")):
            shutil.copyfile(HERE / name, out / name)
            flip_token(out / name, token)
            bad = check(up, out)
            ok = bad == [name]
            print(f"SELFTEST plant {name} token {token}: {'refused' if ok else 'MISSED'} ({bad})")
            failures += not ok
            shutil.copyfile(HERE / name, out / name)
    print(f"SELFTEST {'PASS' if failures == 0 else 'FAIL'}: 4 plants, {failures} missed")
    return 1 if failures else 0


def write(upstream: pathlib.Path) -> int:
    up = read_upstream(upstream)
    for name, gen in OUTPUTS.items():
        path = HERE / name
        new = gen(up)
        old = path.read_text(encoding="utf-8") if path.exists() else ""
        print("\n".join(difflib.unified_diff(old.splitlines(), new.splitlines(), name, name + " (generated)", lineterm="", n=0)))
        path.write_text(new, encoding="utf-8", newline="\n")
        print(f"VENDOR WROTE {path}")
    return 0


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    if len(sys.argv) != 3 or sys.argv[2] not in ("--write", "--check", "--selftest"):
        print(__doc__)
        return 2
    upstream = pathlib.Path(sys.argv[1])
    try:
        if sys.argv[2] == "--write":
            return write(upstream)
        if sys.argv[2] == "--selftest":
            return selftest(upstream)
        return 1 if check(upstream, HERE) else 0
    except PinError as e:
        print(e)
        return 1


if __name__ == "__main__":
    sys.exit(main())
