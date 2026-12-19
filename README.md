# soulgem: Lean 4 Consistency Project

soulgem is a formal specification of the Lean 4 kernel's rules, Spec_K. It comes with a consistency and soundness proof.
Every environment Spec_K admits has a model in any `V` with a `ConLeche.SetTheory V` instance: ZF-style axioms with
replacement over Lean functions and an ω-chain of Grothendieck universes. An instance exists given ω + 1 inaccessible
cardinals.

soulgem also has two checkers. `sgcheck-u` computes Spec_K's admission of the pinned Init and Mathlib exports apart from
their axioms outside the core and shows their environments have a set model and contain no closed term of type
`∀ p : Prop, p`. `sgarena` runs the same sweep on any export for the Lean Kernel Arena. Both rest on Lean's compiler and
runtime.

Spec_K admits every declaration of the pinned Init and Mathlib exports apart from their axioms outside the core. Proving
Spec_K admits everything the kernel does within Policy P's scope is in progress, and refusing what the kernel refuses is
currently best effort.

This project builds off of lean4lean and con-leche.

soulgem v0.2.1 is based on Lean v4.36.0 and Mathlib at `fc4f59e5`.

## Main theorems

```lean
theorem Soulgem.SpecK.specK_consistent (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false
```

Consistency - Spec_K doesn't admit any environment over the core environment that has a closed term of type
`∀ p : Prop, p`. `Soulgem/SpecK/Sound.lean`

```lean
theorem Soulgem.SpecK.specK_model (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) :
    ∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f
```

Soundness - every environment Spec_K admits has a model satisfying the recursor invariant. `Soulgem/SpecK/Sound.lean`

```lean
theorem Sgcheck.U.Sweep.usweep_consistent {ls : List ByteArray} {d : Dec} {cap : Nat}
    {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    Sgcheck.decodeLines ls = .ok d.out.toList ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsK Core.coreEnv (keepCoreAxioms d.out.toList) env rec ∧
      ∀ (V : Type u) [SetTheory V],
        (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
          IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
        ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false
```

Checker - when `sgcheck-u` decodes an export's lines and its sweep returns true, Spec_K admits the export's declarations
apart from axioms outside the core, the environment has a model, and it proves no closed `False`.
`Sgcheck/U/SweepC3.lean`

Π-injectivity and unique typing - `Sgcheck.U.Walk.piInjK_of_walk owed : PiInjK`. Every environment reached by a step of
the checker's walk is ordered, has unique types up to conversion, and has injective Π types. The plain inductive type
formers it records are injective, besides `Nonempty`. `Sgcheck/U/WalkPiInj.lean`

## Init and Mathlib

`sgcheck-u` is compiled from `Sgcheck/`. It reads a kernel export, searches for each declaration's Spec_K admission and
checks it, and prints `FOLD true` when the whole log passes. It prints `FOLD true` for Init and Mathlib.

Scope is set by policy P (`Policy/`).

The theorems and their closure are also replayed by `leanchecker --fresh`, and nanoda.

To check Init - `init.ndjson` is the Lean Kernel Arena's `init` export (lean4export 3.1.0; `./lka.py build-test init` in
a lean-kernel-arena checkout).

```
lake build sgcheck-u
.lake/build/bin/sgcheck-u usweep init.ndjson init-out.txt cap=10000000
```

## Lean Kernel Arena checker

`sgarena` (`Sgcheck/U/Arena.lean`) sweeps any export. Exit codes:

- `0`, accept. Every declaration passed, relative to the non-core axioms printed on the `AXIOMS assumed` line. Spec_K's
  walk admits the declarations with each assumed axiom entered as an opaque constant, and when no axiom is assumed,
  Spec_K admits them over the core and the environment has a set model with no closed `False`.
- `1`, reject. `engine`: soulgem's checker found no derivation for a declaration. Its algorithm is currently incomplete
  for Spec_K, so this does not necessarily show that Spec_K refuses the declaration. `kernel-clause`: one of eight
  syntactic checks simulating a v4.36.0 kernel refusal fired, which is argued from the kernel source and tested against
  `leanchecker`.
- `2`, decline. Per-declaration step budget ran out, memory ran low, an axiom or export shape is unsupported, or the
  export did not decode. A process exit before the verdict is committed is exit 2 (`Sgcheck/U/arena_init.c`).

```lean
theorem Sgcheck.U.Sweep.arena_outcome_consistentA (capOf : Cfg → SwSt → KDecl → Array Nat → Nat)
    {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (mask : ByteArray) (hall : AllPassR (entryRowV capOf) cfg (claimLog (realizeAxioms d)) (st0.freeSrc mask))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount true decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog (realizeAxioms d)).length ∧
    (realizeAxioms d).out.size = d.out.size ∧
    (∀ {n : Nat} {k k' : KDecl}, d.out[n]? = some k → (realizeAxioms d).out[n]? = some k' → RealizedOf k k') ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT axs Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false)
```

Arena - an exit 0 gives the outcome conditions, the realized axioms' relation to the export's, and admission relative to
the assumed axioms. `Sgcheck/U/ArenaParSound.lean`

## Trusted base

The trusted base for soulgem is Lean 4.36's compiler and runtime, GMP, the C compiler, and the operating system's file
reads. Two short C files are linked in: `Sgcheck/U/stack_init.c` sets the thread stack size, and
`Sgcheck/U/arena_init.c` maps an exit without a committed verdict to 2. The code that reads the export, renumbers
out-of-order exports, runs sweep loops and maps verdicts to exit codes, and `sgarena`'s parallel scheduler, are argued
from the code, not yet proven.

## Spec_K

- Base environment: `Eq`, `Iff`, `Nonempty`, `Quot`, standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- Terms - lean4lean's `VExpr`.
- Extension steps: `def`, `theorem`, `opaque`, mutual inductive blocks with recursors and ι rules, structure η, nested
  inductives, and quotients.
- Refusing what the kernel refuses is best effort.

## Building

Requires [elan](https://github.com/leanprover/elan). Toolchain is pinned to `leanprover/lean4:v4.36.0`.

```
lake build
lake build Checks         # axiom check and kernel probes
lake build SoulgemNatOps  # Nat literal proofs
lake build Release        # release claim modules
lake build sgcheck-u      # Init and Mathlib checker
lake build sgarena        # Lean Kernel Arena checker
```

`lake build` is zero-dependency.

Lake starts one `lean` per hardware thread. The largest modules need up to 12 GiB each, so a plain build can run out of
memory. `tools/leanbudget.sh` bounds the build's total `lean` memory:

```
tools/leanbudget.sh setup "$PWD/.lake/sr" tools/leanbudget.tsv 12288 8 "$PWD/.lake/sr/build.log"
LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$PWD/.lake/sr" lake build sgarena
```

## Layout

```
Soulgem/Spec/       VExpr-level spec
Soulgem/SpecK/      Spec_K, soundness proof, Nat literal operations
Soulgem/Model/      set model of each extension step
Soulgem/            core logic, collapse model, soundness and Nat witness
Sgcheck/            Init and Mathlib checker, Arena checker
Policy/             policy P
Reach/              whole-log statement, AdmitsK
Checks/             axiom check, kernel probes, Spec_K gap register
Examples/           typed WF, Tr and level checkers used by Sgcheck
ConLeche/           con-leche's set theory and set-model library
vendor/lean4lean/   lean4lean's VExpr, VLevel and typing judgment
vendor/batteries/   batteries
tools/              tools
scripts/            scripts
```

## Future work

Closing Spec_K and kernel gaps, expanding checker functionality, optimization and soundness, verifying kernel.

## Contributions

soulgem is implemented by Claude. Thanks to con-leche, lean4lean, and batteries for the groundwork soulgem builds on.

| Path | Upstream | Commit |
|---|---|---|
| ConLeche/ | [leanprover/con-leche](https://github.com/leanprover/con-leche) | 65e74db |
| vendor/lean4lean/ | [digama0/lean4lean](https://github.com/digama0/lean4lean) | 23fd034 |
| vendor/batteries/ | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | 66e46918 |
