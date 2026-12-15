# soulgem: Lean 4 Consistency Project

soulgem is a formal specification of the Lean 4 kernel's rules, Spec_K. It comes with a consistency and soundness
proof and a checker showing that Spec_K admits every declaration of Init and Mathlib. Every environment Spec_K admits
has a model in any `V` with a `ConLeche.SetTheory V` instance: ZF-style axioms with replacement over Lean functions and
an ω-chain of Grothendieck universes. An instance exists given ω + 1 inaccessible cardinals.

Spec_K admits everything the kernel accepts in scope. Init and Mathlib are admitted, so the kernel's verdicts on them
are backed by Spec_K's model: no closed term in their environment has type `∀ p : Prop, p`.

This project builds off of lean4lean and con-leche.

soulgem v0.2.0 is based on Lean v4.36.0 and Mathlib at `fc4f59e5`.

## Main theorems

```lean
theorem Soulgem.SpecK.specK_consistent (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false
```

Consistency - Spec_K doesn't admit any environment over the core environment that has a closed term of type
`∀ p : Prop, p`.
`Soulgem/SpecK/Sound.lean`

```lean
theorem Soulgem.SpecK.specK_model (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) :
    ∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f
```

Soundness - every environment Spec_K admits has a model extending the core model with the recursor invariant.
`Soulgem/SpecK/Sound.lean`

```lean
theorem Sgcheck.U.Sweep.usweep_consistent {ls : List String} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    Sgcheck.decodeLines ls = .ok d.out.toList ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsK Core.coreEnv (keepCoreAxioms d.out.toList) env rec ∧
      ∀ (V : Type) [SetTheory V],
        (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
          IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
        ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false
```

Checker - Spec_K admits the export's declarations over the core (axioms outside the core are removed), the
environment has a model, and it proves no closed `False` given `sgcheck-u usweep` decodes an export and its run
returns true.
`Sgcheck/U/SweepC3.lean`

Π-injectivity and unique typing - proved for every environment the checker types in.
`Sgcheck/U/WalkPiInj.lean`

## Init and Mathlib

`sgcheck-u` is compiled from `Sgcheck/`. It reads a kernel export, searches for each declaration's Spec_K admission
and checks it, and prints `FOLD true` when the whole log passes. It shows the whole of Init and Mathlib is admitted.

Scope is set by policy P (`Policy/`).

The theorems and their closure are also replayed by `leanchecker --fresh` and nanoda.

To check Init:

```
lake build sgcheck-u
.lake/build/bin/sgcheck-u usweep init.ndjson init-out.txt cap=10000000
```

## Spec_K

- Base environment: `Eq`, `Iff`, `Nonempty`, `Quot`, standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- Terms - lean4lean's `VExpr`.
- Extension steps: `def`, `theorem`, `opaque`, mutual inductive blocks with recursors and ι rules, structure η,
  nested inductives, and quotients.
- Spec_K admits what the v4.36.0 kernel accepts in scope. Refusing what the kernel refuses is best effort.

## Building

Requires [elan](https://github.com/leanprover/elan). Toolchain is pinned to `leanprover/lean4:v4.36.0`.

```
lake build
lake build Checks         # axiom check and kernel probes
lake build SoulgemNatOps  # Nat literal proofs
lake build sgcheck-u      # Init and Mathlib checker
```

`lake build` is zero-dependency.

## Layout

```
Soulgem/Spec/       VExpr-level spec
Soulgem/SpecK/      Spec_K, soundness proof, Nat literal operations
Soulgem/Model/      set model of each extension step
Soulgem/            core logic, collapse model, soundness and Nat witness
Sgcheck/            Init and Mathlib checker and its soundness proof
Policy/             policy P
Reach/              whole-log statement and link to AdmitsK
Checks/             axiom check and kernel probes
Examples/           typed WF, Tr and level checkers used by Sgcheck
ConLeche/           con-leche's set theory and set-model library
vendor/lean4lean/   lean4lean's VExpr, VLevel and typing judgment
vendor/batteries/   batteries
```

## Future work

Closing Spec_K and kernel gaps, verifying kernel.

## Contributions

soulgem is implemented by Claude. Thanks to con-leche, lean4lean, and batteries for the groundwork soulgem builds on.

| Path | Upstream | Commit |
|---|---|---|
| ConLeche/ | [leanprover/con-leche](https://github.com/leanprover/con-leche) | 65e74db |
| vendor/lean4lean/ | [digama0/lean4lean](https://github.com/digama0/lean4lean) | 23fd034 |
| vendor/batteries/ | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | 66e46918 |
