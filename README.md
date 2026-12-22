# soulgem: Lean 4 Consistency Project

soulgem provides Spec_K, a formal specification of the Lean 4 kernel's rules, with a proof of its consistency and
soundness. Every environment Spec_K admits has a model in any `V` with a `ConLeche.SetTheory V` instance: ZF-style
axioms with replacement over Lean functions and an ω-chain of Grothendieck universes. An instance exists given ω + 1
inaccessible cardinals.

soulgem also has two checkers. `sgcheck-u` checks that Spec_K admits the pinned v4.36.0 Init and Mathlib exports, apart
from their axioms outside the core. The resulting environments have a set model and contain no closed term of type
`∀ p : Prop, p`. `sgarena` checks any export in format 3.1.0 or 3.2.0 for the Lean Kernel Arena.

A proof that Spec_K admits everything the kernel accepts within the scope of policy P is in progress. Refusing
everything that the kernel refuses is currently best effort.

This project builds on lean4lean and con-leche.

soulgem v0.2.2 is based on Lean v4.38.0-rc1. Spec_K has two kernel profiles, one for the v4.36.0 kernel and one for
the v4.38.0-rc1 kernel. The Init and Mathlib results are for Lean v4.36.0 and Mathlib at `fc4f59e5`.

## Main theorems

```lean
theorem Soulgem.SpecK.specK_consistent (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK km Core.coreEnv E env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false
```

Consistency: Spec_K admits no environment over the core environment that contains a closed term of type
`∀ p : Prop, p`. `Soulgem/SpecK/Sound.lean`

```lean
theorem Soulgem.SpecK.specK_model (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK km Core.coreEnv E env rec) :
    ∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M env ∧ RecInv km.prof M env rec MJf envJf envJ₁f
```

Soundness: every environment that Spec_K admits has a model that satisfies the recursor invariant.
`Soulgem/SpecK/Sound.lean`

`specK_consistentK` and `specK_modelK` state both results over the core environment `Core.coreEnvK p` of every profile
`p`. `Soulgem/SpecK/Sound438.lean`

```lean
theorem Sgcheck.U.Sweep.usweep_consistent {ls : List ByteArray} {d : Sgcheck.V021.Dec} {cap : Nat}
    {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hd : ls.foldlM Sgcheck.V021.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt (ofV021 d) cap memoR zI = .ok (cfg, st0))
    (hacc : (foldRows cfg (claimLog (ofV021 d)) st0).1 = true) :
    Sgcheck.V021.decodeLines ls = .ok d.out.toList ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsK KMode.k436 Core.coreEnv (keepCoreAxioms d.out.toList) env rec ∧
      ∀ (V : Type u) [SetTheory V],
        (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
          IsModel M env ∧ RecInv KProfile.k436 M env rec MJf envJf envJ₁f) ∧
        ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false
```

Checker: when an export's lines decode and the sweep returns true, Spec_K admits the export's declarations apart from
axioms outside the core, and the environment has a model and contains no closed proof of `False`. This statement uses
the v0.2.1 decoder; `usweep_consistent_any` covers the current one. `Sgcheck/U/SweepC3.lean`

Π-injectivity and unique typing: `Sgcheck.U.Walk.piInjK_of_walk` proves both for every environment that the checker's
walk reaches. `Sgcheck/U/WalkPiInj.lean`

## Init and Mathlib

`sgcheck-u` reads a kernel export, checks each declaration with an algorithm that is proved to accept only what Spec_K
admits, and prints `FOLD true` when the whole log passes.

Policy P (`Policy/`) defines the scope: the declarations that the kernel treats by name, the core, and everything these
depend on must be those of Lean v4.36.0.

The theorems and their closure are also replayed by `leanchecker --from-export`.

To check Init, use the Lean Kernel Arena's `init` export at Lean v4.36.0 (lean4export 3.1.0) as `init.ndjson`:

```
lake build sgcheck-u
.lake/build/bin/sgcheck-u usweep init.ndjson init-out.txt cap=10000000
```

## Lean Kernel Arena checker

`sgarena` (`Sgcheck/U/Arena.lean`) checks any export in format 3.1.0 or 3.2.0.

- 0 - Accept: every declaration passed.
- 1 - Reject: a declaration or a simulated kernel check failed. This does not prove that Spec_K refuses the export.
- 2 - Decline: no verdict, for example because of a resource limit or an unsupported declaration.

An accept is relative to the axioms on the `AXIOMS assumed` line. When that line lists none, Spec_K admits the checked
declarations, and the environment has a set model and contains no closed proof of `False`. The checked declarations
leave out unsafe axioms and replace axioms that only declare a type, a proposition or a family of
these by opaque definitions. The theorem is `Sgcheck.U.Sweep.arena_sound`.
`Sgcheck/U/ArenaRunSound.lean`

Unsafe and partial definitions are rejected, although Lean's replay skips them.

## Trusted base

The theorems are checked by the kernel of Lean v4.38.0-rc1. The compiled checkers also rely on Lean's compiler and
runtime, GMP, the C compiler, the operating system, and two short C files in `Sgcheck/U/`.

For an accept, `arena_sound` covers decoding, checking, the parallel scheduler and the exit code of `sgarena`, and
`usweep_consistent_any` covers decoding and checking in `sgcheck-u`. The rest of the program code, such as file reading
and printed output, is argued from the source and is not yet proved.

## Spec_K

- Profiles: k436 largely follows the v4.36.0 kernel, and k438 largely follows the v4.38.0-rc1 kernel.
  `Checks/SpecKGaps.lean` records known differences from v4.36.0.
- Base environment: `Eq`, `Iff`, `Nonempty`, `Quot`, and the standard axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- Terms: lean4lean's `VExpr`.
- Extension steps: `def`, `theorem`, `opaque`, mutual inductive blocks with recursors, ι rules and structure η, nested
  inductives, and, over a base without `Quot`, quotients.

## Building

Building requires [elan](https://github.com/leanprover/elan). The toolchain is pinned to `leanprover/lean4:v4.38.0-rc1`.

```
lake build
lake build Checks         # axiom check and kernel probes
lake build SoulgemNatOps  # Nat and String literal proofs
lake build Release        # release claim modules
lake build sgcheck-u      # Init and Mathlib checker
lake build sgarena        # Lean Kernel Arena checker
```

The build has no external Lake dependencies.

Lake starts one `lean` process per hardware thread. On Linux, `tools/leanbudget.sh` limits their total memory.

## Layout

```
Soulgem/Spec/       VExpr-level spec
Soulgem/SpecK/      Spec_K, soundness proof, Nat literal operations
Soulgem/Model/      set model of each extension step
Soulgem/            core logic, collapse model, soundness and Nat witness
Sgcheck/            Init and Mathlib checker, Arena checker
Policy/             policy P
Reach/              whole-log lemmas for AdmitsK
Checks/             axiom check, kernel probes, Spec_K gap register
Examples/           typed WF, Tr and level checkers used by Sgcheck
ConLeche/           con-leche's set theory and set-model library
vendor/lean4lean/   lean4lean's VExpr, VLevel and typing judgment
vendor/batteries/   batteries
tools/              tools
scripts/            scripts
```

## Future work

Close gaps between Spec_K and the kernel, improve checker optimization, functionality, soundness, verify kernel

## Contributions

soulgem is implemented by Claude. Its checker follows lean4lean's type-checking algorithm on
its own term representation. Thanks to con-leche, lean4lean and batteries for the groundwork that soulgem builds on.

| Path | Upstream | Commit |
|---|---|---|
| ConLeche/ | [leanprover/con-leche](https://github.com/leanprover/con-leche) | 65e74db |
| vendor/lean4lean/ | [digama0/lean4lean](https://github.com/digama0/lean4lean) | 23fd034, adapted to v4.38.0-rc1 |
| vendor/batteries/ | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | 8002ef06 |
