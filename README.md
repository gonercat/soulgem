# soulgem: Lean 4 Consistency Project

soulgem provides a checker for Lean 4 export files and a proof about the bytes of its executable. When it accepts a
file, each declaration of the file that is not `unsafe` or `partial` has a derivation in soulgem's type theory, whose
rules largely follow Lean 4's. A theorem of the file counts as proved only if no `UNPROVED` line names it. A file that
uses `sorry` or its own axioms can be accepted too.

soulgem's checker checks exports in format 3.1.0 or 3.2.0. No theorem of an accepted file is stated as
`∀ p : Prop, p`, unless an `UNPROVED` line names it. The trusted base is detailed under [Trusted base](#trusted-base).
Refusing everything that the kernel refuses is currently best effort.

This project builds on metalean.

soulgem v0.2.4 is based on Lean v4.38.0-rc2.

## Main theorems

```lean
theorem Soulgem.C.Fin.image_claim (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) Short.Typed
```

Checker: `image` is the file `bin/soulgem`. `Cpu.Performs image` are its runs on an x86-64 processor under
Linux, as soulgem describes them. When a run ends with exit code 0, the bytes that it read are a Lean export file, and each
safe declaration of that file has a derivation in the type theory. The output of the run then consists of these lines:

- `UNPROVED a ;` - These lines detail exactly the constants that are unsafe or partial, or that need an axiom other than
  `propext`, `Classical.choice` and `Quot.sound` as Lean declares them.
- `TRUE φ ;` - The sentence `φ` about numbers, propositions and functions is true.
  `Op.eval` in `STATEMENT.lean` defines its words, such as `monus` and `div`.
- `# text` - A note. It says nothing about the file.
- `ACCEPT n BYTES k LINES` - The last line. The file has `n` bytes, and `k` lines stand above this one.

In `UNPROVED` lines each part of a name follows a `.`, or a `#` if it is a number, and `#`, `%`, `.` and bytes outside
of visible ASCII are written as `%` and two hex digits: `Foo.α` is `.Foo.%CE%B1`. `Soulgem/Main.lean`

```lean
theorem Soulgem.C.Fin.image_sound (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) fun _ => True
```

Soundness: the same without the type theory. A theorem of an accepted file is true if no `UNPROVED` line names it and its
type is literally one of the sentences that `STATEMENT.lean` calls `Plain`. These are written with nothing but `Prop`, `→`,
`∀`, `fun` and Lean's own `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, `Eq` and `False`. `Soulgem/Main.lean`

```lean
theorem Soulgem.Upto.of_chain {n : Nat} (h : UniverseChain.{u} n) : Upto n
```

Universes: `Upto n` says that a sentence is true if its proof needs at most `n` universes of sets (`n` also bounds how
deep definitions use each other). Lean proves it from a chain of `n + 1` Grothendieck universes, and it proves that such a
chain exists for each single numeral `n`. For all `n` together, `Upto n` is assumed.
`Soulgem/Theory/Truth/Main.lean`

Π-injectivity and unique typing: `Metalean.TypeEq.forallE_inj` and `Metalean.Defeq.uniqTy` prove both for every well-formed
environment of the type theory. `Metalean/Injectivity/Inversion.lean`

## Init and Mathlib

`bin/soulgem` reads a kernel export from standard input, checks each safe declaration, and prints `ACCEPT` when the whole
file passes. It accepts the exports of Init, Std and Mathlib that the Lean Kernel Arena uses.

To check Init, use the Lean Kernel Arena's `init` export as `init.ndjson`:

```
bin/soulgem < init.ndjson
```

The input has to be a file. The program needs Linux 5.5 or newer and an x86-64 processor with POPCNT,
BMI1 and BMI2.

## Lean Kernel Arena checker

Exit codes:

- 0 - Accept: every safe declaration passed.
- 1 - Reject: a check failed. That the file is wrong is not proved.
- 2 - Decline: no verdict, for example because of a resource limit or an unsupported declaration.
- 3 - The output could not be written.

Unsafe and partial definitions are not checked, shown with `UNPROVED` lines. A file in which a safe declaration uses one
is not accepted.

## Trusted base

The theorems are checked by the kernel of Lean v4.38.0-rc2, with the axioms `propext`, `Classical.choice` and `Quot.sound`.

An accept also relies on:

- set theory: the assumption `∀ n, Upto n`
- the processor and Linux: that they do what soulgem's description of them says, in `STATEMENT.lean`
- the file: that the `bin/soulgem` you run is the `image` of the theorem, which `check.py` compares
- the run: no debugger, emulator or system call filter that answers in Linux's place, and that there are no changes to the program, its
  memory, its input or its output
- the input and the output: that the bytes Linux sends to the program are those of the file, and that what the program writes
  reaches you. The theorem pertains to the bytes that the run read, and the `ACCEPT` line gives only their number
- the definitions in `STATEMENT.lean`: that they say what is meant by an export file, a derivation and a true sentence
- Lean's front end and exporter: that the export file says what the Lean source means

`image_claim` covers the whole run, from the first instruction to the exit code, with file reading, the worker processes
and printed output. The compiler, the assembler, the linker and Lean's runtime are not trusted for the checker.

## Type theory

- Rules: a modified copy of metalean's. They largely follow Lean v4.38.0-rc2 and are a little wider. For example, they
  allow some nested propositions that Lean v4.38.0-rc2 refuses, and files in format 3.1.0 get the rules of the older versions
  that write them.
- Axioms: any. `propext`, `Classical.choice` and `Quot.sound` count as standard.
- Terms: metalean's `Expr`.
- Declarations: `axiom`, `def`, `theorem`, `opaque`, mutual inductive blocks with recursors, ι rules and structure η, nested
  inductives, and quotients.

## Building

Checking the proof requires Linux on x86-64, Python 3.11 and [elan](https://github.com/leanprover/elan). The toolchain is pinned to
`leanprover/lean4:v4.38.0-rc2`.

```
python3 check.py              # build, replay, statement, program and test files
python3 tools/checkers.py     # other checkers, after check.py; needs network, git and rustup
python3 tools/accepts.py FILE # proves that the program can accept FILE, if it is small; after check.py
python3 tools/rebuild.py      # builds the program from source and compares it with bin/soulgem
```

`check.py` builds the proof, replays it with a second checker from Lean's toolchain, compares it with `STATEMENT.lean` and
`bin/soulgem`, and runs the program on the files in `cases/`.

The build has no external Lake dependencies.

## Layout

```
bin/soulgem         the checker
STATEMENT.lean      the theorems and every definition behind them, except the bytes of `image`
Soulgem/Main.lean   the theorems with their proofs
Soulgem/Statement/  export format, claim, short form of the typing rules
Soulgem/Theory/     from export files to the type theory
Soulgem/Machine/    x86-64 processor and Linux
Soulgem/Checker/    the checker's program and its proof
Soulgem/Compiler/   compiler from this program to x86-64
Soulgem/Image/      bytes of the executable
Soulgem/Whole/      parts of the proof put together
Metalean/           modified copy of metalean: type theory, set model, injectivity
Kraken/             x86-64 semantics
unproved/           C sources of the unproved parts of the program
cases/              small export files with expected results
check.py            checks the repository
tools/              tools
```

## Future work

Close gaps between the type theory and the kernel, improve checker optimization, functionality, soundness, verify kernel

## Contributions

soulgem is implemented by Claude. Thanks to metalean, lean4lean, and con-leche for the groundwork that soulgem builds on.

| Path | Upstream | Commit |
|---|---|---|
| Metalean/, parts of Soulgem/ | [intgrah/metalean](https://github.com/intgrah/metalean) | a235a1c, modified |
| Kraken/, parts of Soulgem/ | [AeneasVerif/kraken](https://github.com/AeneasVerif/kraken) | ba12834, modified |
| parts of Metalean/ and Soulgem/ | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | 3b556f8, modified |
| parts of Metalean/ and Soulgem/ | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | 208461c, modified |

`THIRD-PARTY` lists each file with sources from these projects.
