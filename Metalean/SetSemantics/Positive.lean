/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.SetSemantics.Container
public import Metalean.SetTheory.ZFC.Sort

@[expose] public section

/-! A positive type grows with the types of the block and stays in a universe that is closed enough. -/

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet Filter

variable {ζ : Sigs} {n m : Nat} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι}
  {ε : SemEnv.{u} ζ ι.nlevels} {ν : Param ι.nlevels → Nat} {J : TypingRel ζ ι.nlevels}

namespace Role

variable {r : Role ζ ι n} {σ : Subst ζ ι.nlevels n m}

@[simp] theorem subst_eq_type {k : ι.Cls} : r.subst σ = .type k ↔ r = .type k := by
  cases r <;> simp [subst]

@[simp] theorem fixed_subst : (r.subst σ).Fixed ↔ r.Fixed := by
  cases r <;> simp [subst, Fixed]

@[simp] theorem plain_subst : (r.subst σ).Plain ↔ r.Plain := by
  rcases r with v | k | φ
  · simp [subst, Plain]
  · simp [subst, Plain]
  · cases φ <;> simp [subst, Form.subst, Plain]

@[simp] theorem plain_field {φ : Form ζ ι.nlevels ι.ar n} : (Role.field φ).Plain ↔ φ = .const := by
  cases φ <;> simp [Plain]

@[simp] theorem fixed_field {φ : Form ζ ι.nlevels ι.ar n} : (Role.field φ).Fixed := trivial

theorem Plain.fixed (h : r.Plain) : r.Fixed := by
  cases r <;> simp_all [Plain, Fixed]

end Role

/-- The types of the block grow and everything else is equal. -/
structure Roles.Le (R : Roles ζ ι n) (θ θ' : Slots.{u} n) : Prop where
  type : ∀ v k, R v = .type k → ∀ xs : Slots.{u} (ι.ar k), Aczel.apps (θ v) xs ⊆ Aczel.apps (θ' v) xs
  fixed : ∀ v, (R v).Fixed → θ v = θ' v

namespace Roles

variable {R : Roles ζ ι n} {θ θ' : Slots.{u} n}

theorem Le.snoc (h : R.Le θ θ') (x : ZFSet.{u}) : R.snoc.Le (θ.snoc x) (θ'.snoc x) := by
  constructor
  · intro v k hv
    cases v using Fin.lastCases with
    | last => simp [Roles.snoc] at hv
    | cast v => simpa [Slots.snoc] using h.type v k (by simpa [Roles.snoc] using hv)
  · intro v hv
    cases v using Fin.lastCases with
    | last => simp [Slots.snoc]
    | cast v => simpa [Slots.snoc] using h.fixed v (by simpa [Roles.snoc] using hv)

theorem Le.bind (h : R.Le θ θ') {g : ι.Grp} {V V' : Slots.{u} (ι.sigOf g).nsorts}
    (hV : SemGroup.Sub (G := (ι.sigOf g).types) V V') : (R.bind g).Le (Fin.append θ V) (Fin.append θ' V') := by
  constructor
  · intro v k hv
    cases v using Fin.addCases with
    | left v => simpa using h.type v k (by simpa [Roles.bind] using hv)
    | right s =>
      simp only [Roles.bind, Fin.append_right, Role.type.injEq] at hv
      subst hv
      simpa using hV s
  · intro v hv
    cases v using Fin.addCases with
    | left v => simpa using h.fixed v (by simpa [Roles.bind] using hv)
    | right s => simp [Roles.bind, Role.Fixed] at hv

theorem Le.fields (h : R.Le θ θ') {count : Nat} {φ} (δ : Slots.{u} count) :
    (R.fields count φ).Le (Fin.append θ δ) (Fin.append θ' δ) := by
  constructor
  · intro v k hv
    cases v using Fin.addCases with
    | left v => simpa using h.type v k (by simpa [Roles.fields] using hv)
    | right j => simp [Roles.fields] at hv
  · intro v hv
    cases v using Fin.addCases with
    | left v => simpa using h.fixed v (by simpa [Roles.fields] using hv)
    | right j => simp

/-- Agreement on the variables that are not types of the block or recursive fields. -/
def Agree (R : Roles ζ ι n) (p θ : Slots.{u} n) : Prop := ∀ v, (R v).Plain → θ v = p v

/-- The types of the block lie in `W`. -/
def TypesIn (R : Roles ζ ι n) (θ : Slots.{u} n) (W : ZFSet.{u}) : Prop :=
  ∀ v k, R v = .type k → ∀ xs : Slots.{u} (ι.ar k), Aczel.apps (θ v) xs ⊆ W

theorem Agree.snoc {p : Slots.{u} n} (h : R.Agree p θ) (x : ZFSet.{u}) : R.snoc.Agree (p.snoc x) (θ.snoc x) := by
  intro v hv
  cases v using Fin.lastCases with
  | last => simp [Slots.snoc]
  | cast v => simpa [Slots.snoc] using h v (by simpa [Roles.snoc] using hv)

theorem Agree.bind {p : Slots.{u} n} (h : R.Agree p θ) (g : ι.Grp) (V V' : Slots.{u} (ι.sigOf g).nsorts) :
    (R.bind g).Agree (Fin.append p V') (Fin.append θ V) := by
  intro v hv
  cases v using Fin.addCases with
  | left v => simpa using h v (by simpa [Roles.bind] using hv)
  | right s => simp [Roles.bind, Role.Plain] at hv

theorem Agree.fields {p : Slots.{u} n} (h : R.Agree p θ) {count : Nat} {φ} {q δ : Slots.{u} count}
    (hq : ∀ f, φ f = .const → δ f = q f) : (R.fields count φ).Agree (Fin.append p q) (Fin.append θ δ) := by
  intro v hv
  cases v using Fin.addCases with
  | left v => simpa using h v (by simpa [Roles.fields] using hv)
  | right j =>
    simp only [Roles.fields, Fin.append_right] at hv
    have hv : (Role.field (φ j) : Role ζ ι _).Plain := Role.plain_subst (r := .field (φ j)).mp hv
    simpa using hq j (Role.plain_field.mp hv)

theorem TypesIn.snoc {W : ZFSet.{u}} (h : R.TypesIn θ W) (x : ZFSet.{u}) : R.snoc.TypesIn (θ.snoc x) W := by
  intro v k hv
  cases v using Fin.lastCases with
  | last => simp [Roles.snoc] at hv
  | cast v => simpa [Slots.snoc] using h v k (by simpa [Roles.snoc] using hv)

theorem TypesIn.bind {W : ZFSet.{u}} (h : R.TypesIn θ W) {g : ι.Grp} {V : Slots.{u} (ι.sigOf g).nsorts}
    (hV : ∀ s (xs : Slots.{u} ((ι.sigOf g).nindices s)), Aczel.apps (V s) xs ⊆ W) :
    (R.bind g).TypesIn (Fin.append θ V) W := by
  intro v k hv
  cases v using Fin.addCases with
  | left v => simpa using h v k (by simpa [Roles.bind] using hv)
  | right s =>
    simp only [Roles.bind, Fin.append_right, Role.type.injEq] at hv
    subst hv
    simpa using hV s

theorem TypesIn.fields {W : ZFSet.{u}} (h : R.TypesIn θ W) {count : Nat} {φ} (δ : Slots.{u} count) :
    (R.fields count φ).TypesIn (Fin.append θ δ) W := by
  intro v k hv
  cases v using Fin.addCases with
  | left v => simpa using h v k (by simpa [Roles.fields] using hv)
  | right j => simp [Roles.fields] at hv

end Roles

namespace Inductive

section Restrict

variable {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {Γ₀ : Ctx ζ ι.nlevels 0 m} {R₀ : Roles ζ ι m} {ρ : Ren m n}
  {θ θ' : Slots.{u} n}

theorem Restrict.ctx (h : Restrict Γ R Γ₀ R₀ ρ) (hθ : ε[ν] ⊨ θ : Γ) : ε[ν] ⊨ (fun v => θ (ρ v)) : Γ₀ := by
  refine semCtx_iff_get.mpr fun v => ?_
  have := hθ.get (ρ v)
  rw [h.types, Expr.denote_rename] at this
  exact this

theorem Restrict.type (h : Restrict Γ R Γ₀ R₀ ρ) {v k} (hv : R₀ v = .type k) : R (ρ v) = .type k := by
  have := h.roles v
  rwa [hv] at this

theorem Restrict.fixed (h : Restrict Γ R Γ₀ R₀ ρ) {v} (hv : (R₀ v).Fixed) : (R (ρ v)).Plain := by
  have := h.roles v
  revert this hv
  cases R₀ v <;> simp +contextual [Role.Fixed, Role.Plain]

theorem Restrict.le (h : Restrict Γ R Γ₀ R₀ ρ) (hl : R.Le θ θ') :
    R₀.Le (fun v => θ (ρ v)) (fun v => θ' (ρ v)) :=
  ⟨fun _ _ hv => hl.type _ _ (h.type hv), fun _ hv => hl.fixed _ (h.fixed hv).fixed⟩

end Restrict

theorem Pos.const_inv {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {t u φ} (h : I.Pos E J Γ R t u φ)
    (hφ : φ = .const) : ∃ e, J Γ t e (.sort u) ∧ e.Only fun v => (R v).Plain := by
  cases h with
  | const e ht he => exact ⟨e, ht, he⟩
  | pi | type | nest => cases hφ

variable (hJ : Sem J ε ν) (hC : ∀ g, ContainerOK E ε ν (I.inst g).head (I.inst g).levels)
include hJ hC

mutual

theorem Pos.mono : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {t u φ}, I.Pos E J Γ R t u φ →
    ∀ {θ θ' : Slots.{u} n}, ε[ν] ⊨ θ : Γ → ε[ν] ⊨ θ' : Γ → R.Le θ θ' → ε[ν; θ]⟦t⟧ ⊆ ε[ν; θ']⟦t⟧
  | _, _, _, _, _, _, .const e ht he, θ, θ', hθ, hθ', hl => by
    rw [(hJ ht θ hθ).eq, (hJ ht θ' hθ').eq, he.denote fun v hv => hl.fixed v hv.fixed]
  | _, _, _, _, _, _, .pi A b v w ht hA' hA hb, θ, θ', hθ, hθ', hl => by
    rw [(hJ ht θ hθ).eq, (hJ ht θ' hθ').eq]
    intro f hf
    simp only [Expr.denote] at hf ⊢
    have e := hA.denote (ε := ε) (ν := ν) fun v hv => hl.fixed v hv.fixed
    obtain ⟨f, hv, rfl⟩ := Aczel.mem_pi.mp hf
    refine Aczel.mem_pi.mpr ⟨f, fun x hx => ?_, by rw [e]⟩
    have hx' := e ▸ hx
    exact Pos.mono hb (hθ.snoc hx') (hθ'.snoc hx) (hl.snoc x) (hv x hx')
  | _, _, _, _, _, _, .type x k is ht hx hi, θ, θ', hθ, hθ', hl => by
    rw [(hJ ht θ hθ).eq, (hJ ht θ' hθ').eq, Expr.denote_apps, Expr.denote_apps,
      funext fun i => (hi i).denote (ε := ε) (ν := ν) hl.fixed]
    exact hl.type x k hx _
  | _, _, _, _, _, _, .nest ρ g a s is ht hargs hi hr _ heq hg, θ, θ', hθ, hθ', hl => by
    have hc := heq.container (a := a.subst (I.close E _)) (hC g)
    have ⟨V, hV, e⟩ := ContainerOK.at (a := a.subst fun v => .var (ρ v)) hc (hargs.ok hJ hθ)
    have ⟨V', hV', e'⟩ := ContainerOK.at (a := a.subst fun v => .var (ρ v)) hc (hargs.ok hJ hθ')
    rw [IndArgs.types_ren] at hV hV'
    have hle := hV.le hV' rfl fun W hW hWV =>
      GroupPos.step hg (hr.ctx hθ) (hr.ctx hθ') hW hV'.fams (hr.le hl) hWV
    rw [(hJ ht θ hθ).eq, (hJ ht θ' hθ').eq, e, e', funext fun i => (hi i).denote (ε := ε) (ν := ν) hl.fixed]
    exact hle s _

theorem GroupPos.step : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {g : ι.Grp}
    {S : Group ζ ι.nlevels n (ι.sigOf g).types} {σ}, I.GroupPos E J Γ R g S σ →
    ∀ {θ θ' : Slots.{u} n} {V V' : Slots.{u} (ι.sigOf g).nsorts}, ε[ν] ⊨ θ : Γ → ε[ν] ⊨ θ' : Γ →
      (S.sem ε ν θ).Fams V → (S.sem ε ν θ').Fams V' → R.Le θ θ' →
      SemGroup.Sub (G := (ι.sigOf g).types) V V' → SemGroup.Step (S.sem ε ν θ) (S.sem ε ν θ') V V'
  | _, _, _, g, S, _, .mk φ ht htar _, θ, θ', V, V', hθ, hθ', hV, hV', hl, hVV => by
    intro s c δ hδ
    have hle := hl.bind hVV
    have hm := fun f => @Pos.mono _ _ _ _ _ _ (ht s c f)
    have key : ∀ (k : Nat) (f : Fin ((ι.sigOf g).nfields s c)), f.val < k →
        δ f ∈ (S.sem ε ν θ').type V' s c f (δ.pre f) := by
      intro k
      induction k with
      | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
      | succ k ih =>
        exact fun f hf => hm f (Group.ctx_tele f.isLt.le hθ hV fun j _ => hδ j)
          (Group.ctx_tele f.isLt.le hθ' hV' fun j hj => ih j (by omega)) (hle.fields _) (hδ f)
    have hδ' : (S.sem ε ν θ').Fields V' s c δ := fun f => key _ f (Nat.lt_succ_self _)
    refine ⟨hδ', funext fun i => ?_⟩
    have ⟨e, _, he, hu⟩ := htar s c i
    exact (hJ he _ (Group.ctx_fields hθ hV hδ)).eq.trans
      ((hu.denote (hle.fields δ).fixed).trans (hJ he _ (Group.ctx_fields hθ' hV' hδ')).eq.symm)

end

variable {l : Nat}

omit hC in
/-- The fields that do not recurse range over a small set. -/
theorem GroupPos.small {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {g : ι.Grp}
    {S : Group ζ ι.nlevels n (ι.sigOf g).types} {s} {c}
    {φ : (f : Fin ((ι.sigOf g).nfields s c)) → Form ζ ι.nlevels ι.ar (n + (ι.sigOf g).nsorts + f.val)}
    (ht : ∀ f, I.Pos E J (Γ ++ S.fams ++ S.tele s c f.val f.isLt.le)
      ((R.bind g).fields f.val fun j => φ (j.castLE f.isLt.le)) (S.type s c f) (S.fieldLevel s c f) (φ f))
    (hlev : ∀ f, (S.fieldLevel s c f).eval ν ≤ l + 1) (p : Slots.{u} n) :
    ∀ count (h : count ≤ (ι.sigOf g).nfields s c), ∃ T : Type (u + 1), Small (U_ l) T ∧ ∃ q : T → Slots.{u} count,
      ∀ θ V δ, ε[ν] ⊨ θ : Γ → (S.sem ε ν θ).Fams V → R.Agree p θ → (S.sem ε ν θ).Fields V s c δ →
        ∃ t, ∀ f : Fin count, φ (f.castLE h) = .const → δ (f.castLE h) = q t f := by
  classical
  intro count
  induction count with
  | zero =>
    exact fun _ => ⟨PUnit, .of_injective (.of_mem (singleton_mem_type empty_mem_type)) (fun _ => ⟨∅, mem_singleton.mpr rfl⟩)
      fun _ _ _ => rfl, fun _ => ![], fun _ _ _ _ _ _ _ => ⟨⟨⟩, fun f => f.elim0⟩⟩
  | succ count ih =>
    intro h
    have ⟨T, hT, q, hq⟩ := ih (Nat.le_of_succ_le h)
    let f : Fin ((ι.sigOf g).nfields s c) := ⟨count, h⟩
    by_cases hf : φ f = .const
    · have ⟨e, he, hu⟩ := (ht f).const_inv hf
      let A (t : T) : ZFSet.{u} := ε[ν; Fin.append (Fin.append p fun _ => ∅) (q t)]⟦e⟧
      refine ⟨Σ t : T, ↥(if A t ∈ U_ l then A t else ∅), hT.sigma (type_isUniverse l) fun t => ?_,
        fun y => (q y.1).snoc y.2.val, fun θ V δ hθ hV hp hδ => ?_⟩
      · split
        · exact Small.of_mem ‹_›
        · exact Small.of_mem empty_mem_type
      · have ⟨t, htq⟩ := hq θ V δ hθ hV hp hδ
        have hs := hJ he _ (Group.ctx_tele f.isLt.le hθ hV fun j _ => hδ j)
        have hA : ε[ν; Fin.append (Fin.append θ V) (δ.pre f)]⟦e⟧ = A t :=
          hu.denote ((hp.bind g V fun _ => ∅).fields htq)
        have hm := mem_type_of_mem_sort (hlev f) hs.mem
        rw [hs.eq] at hm
        have hd : δ f ∈ ε[ν; Fin.append (Fin.append θ V) (δ.pre f)]⟦e⟧ := hs.eq ▸ hδ f
        rw [hA] at hm hd
        refine ⟨⟨t, δ f, by rw [ite_eq_left hm]; exact hd⟩, fun j hj => ?_⟩
        cases j using Fin.lastCases with
        | last => exact (Fin.snoc_last (α := ZFSet.{u}) _ _).symm
        | cast j => exact (htq j hj).trans (Fin.snoc_castSucc (α := ZFSet.{u}) _ _ _).symm
    · refine ⟨T, hT, fun t => (q t).snoc ∅, fun θ V δ hθ hV hp hδ => ?_⟩
      have ⟨t, htq⟩ := hq θ V δ hθ hV hp hδ
      refine ⟨t, fun j hj => ?_⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj hf
      | cast j => exact (htq j hj).trans (Fin.snoc_castSucc (α := ZFSet.{u}) _ _ _).symm

variable (hL : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level)
include hL

mutual

theorem Pos.bounded : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {t u φ}, I.Pos E J Γ R t u φ →
    u.eval ν ≤ l + 1 → ∀ p : Slots.{u} n, ∀ᶠ W in ZFSet.closed l,
      ∀ θ, ε[ν] ⊨ θ : Γ → R.Agree p θ → R.TypesIn θ W → ε[ν; θ]⟦t⟧ ⊆ W
  | _, _, _, _, _, _, .const e ht he, hu, p => by
    by_cases hA : ε[ν; p]⟦e⟧ ∈ U_ l
    · refine (eventually_closed hA).mono fun W hW θ hθ hp _ => ?_
      rw [(hJ ht θ hθ).eq, he.denote hp]
      exact hW.subset
    · refine Eventually.of_forall fun W θ hθ hp _ => absurd ?_ hA
      have := hJ ht θ hθ
      rw [← he.denote hp, ← this.eq]
      exact mem_type_of_mem_sort hu this.mem
  | _, _, _, _, _, _, .pi A b v w ht hA' hA hb, hu, p => by
    by_cases hz : w.eval ν = 0
    · refine (eventually_closed (empty_mem_type.{u} (n := l))).mono fun W hW θ hθ _ _ x hx => ?_
      have := (hJ ht θ hθ).mem
      simp only [Expr.denote, Level.eval_imax, hz, Nat.imax, ite_true] at this
      rw [mem_verum.mp (mem_powerset.mp this hx)]
      exact hW.empty
    rw [Level.eval_imax, Nat.imax_le_iff] at hu
    have ⟨hv, hw⟩ := hu hz
    by_cases hA₀ : ε[ν; p]⟦A⟧ ∈ U_ l
    · have hf := eventually_all_of_small (Small.of_mem hA₀) fun z => Pos.bounded hb hw (p.snoc z.val)
      refine ((eventually_closed (singleton_mem_type hA₀)).and hf).mono ?_
      intro W ⟨hW, hf⟩ θ hθ hp hR x hx
      rw [(hJ ht θ hθ).eq] at hx
      simp only [Expr.denote] at hx
      obtain ⟨f, hv, rfl⟩ := Aczel.mem_pi.mp hx
      have e := hA.denote (ε := ε) (ν := ν) hp
      rw [e]
      refine hW.lam (mem_singleton.mpr rfl) fun z hz => ?_
      have hz' : z ∈ ε[ν; θ]⟦A⟧ := e ▸ hz
      exact hf ⟨z, hz⟩ _ (hθ.snoc hz') (hp.snoc z) (hR.snoc _) (hv z hz')
    · refine Eventually.of_forall fun W θ hθ hp _ => absurd ?_ hA₀
      rw [← hA.denote hp]
      exact mem_type_of_mem_sort hv (hJ hA' θ hθ).mem
  | _, _, _, _, _, _, .type x k is ht hx hi, _, _ => by
    refine Eventually.of_forall fun W θ hθ _ hR => ?_
    rw [(hJ ht θ hθ).eq, Expr.denote_apps]
    exact hR x k hx _
  | _, _, _, _, _, _, .nest (R₀ := R₀) ρ g a s is ht hargs hi hr _ heq hg, hu, p => by
    have hlv : (a.block E).level{a.levels} = I.level := by
      have h := hL g
      rwa [IndArgs.block, ← heq.head, ← heq.levels] at h
    have hc := heq.container (a := a.subst (I.close E _)) (hC g)
    have hle (s c f) (hz : I.level.eval ν ≠ 0) :
        (((a.block E).types.inst a.levels a.params).fieldLevel s c f).eval ν ≤ l + 1 := by
      have h := hc.fieldLevel (by simpa [hlv] using hz) s c f
      simp only [hlv] at h
      exact h.trans hu
    by_cases hz : I.level.eval ν = 0
    · refine (eventually_closed (empty_mem_type.{u} (n := l))).mono fun W hW θ hθ _ _ x hx => ?_
      have := (hJ ht θ hθ).mem
      simp only [Expr.denote, hz] at this
      rw [mem_verum.mp (mem_powerset.mp this hx)]
      exact hW.empty
    have h := GroupPos.bounded hg (fun s c f => hle s c f hz) fun v => p (ρ v)
    refine ((eventually_closed (empty_mem_type.{u} (n := l))).and h).mono ?_
    intro W ⟨hW, h⟩ θ hθ hp hR
    have ⟨V, hV, e⟩ := ContainerOK.at (a := a.subst fun v => .var (ρ v)) hc (hargs.ok hJ hθ)
    rw [IndArgs.types_ren] at hV
    rw [(hJ ht θ hθ).eq, e]
    exact hV.bounded hW (h _ (hr.ctx hθ) (fun v hv => hp _ (hr.fixed hv.fixed))
      (fun v k hv => hR _ _ (hr.type hv))) _ _

theorem GroupPos.bounded : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {g : ι.Grp}
    {S : Group ζ ι.nlevels n (ι.sigOf g).types} {σ}, I.GroupPos E J Γ R g S σ →
    (∀ s c f, (S.fieldLevel s c f).eval ν ≤ l + 1) → ∀ p : Slots.{u} n, ∀ᶠ W in ZFSet.closed l,
      ∀ θ, ε[ν] ⊨ θ : Γ → R.Agree p θ → R.TypesIn θ W → (S.sem ε ν θ).StepIn W
  | _, Γ, R, g, S, _, .mk φ ht _ _, hlev, p => by
    have h (s c f) : ∀ᶠ W in ZFSet.closed l, ∀ θ V δ, ε[ν] ⊨ θ : Γ → (S.sem ε ν θ).Fams V → R.Agree p θ →
        R.TypesIn θ W → (∀ s (xs : Slots.{u} ((ι.sigOf g).nindices s)), Aczel.apps (V s) xs ⊆ W) →
        (S.sem ε ν θ).Fields V s c δ → δ f ∈ W := by
      have ⟨T, hT, q, hq⟩ := GroupPos.small hJ (ht s c) (hlev s c) p f.val f.isLt.le
      have hb := eventually_all_of_small hT fun t =>
        Pos.bounded (ht s c f) (hlev s c f) (Fin.append (Fin.append p fun _ => ∅) (q t))
      refine hb.mono fun W hb θ V δ hθ hV hp hR hVW hδ => ?_
      have ⟨t, htq⟩ := hq θ V δ hθ hV hp hδ
      exact hb t _ (Group.ctx_tele f.isLt.le hθ hV fun j _ => hδ j) ((hp.bind g V _).fields htq)
        ((hR.bind hVW).fields _) (hδ f)
    have h := eventually_all.mpr fun s => eventually_all.mpr fun c => eventually_all.mpr fun f => h s c f
    exact h.mono fun W h θ hθ hp hR V hV hVW s c δ hδ f => h s c f θ V δ hθ hV hp hR hVW hδ

end

end Inductive

open Inductive

variable {π : Slots.{u} ι.nparams}

theorem BlockWF.targetsFit (h : BlockWF J E I) (hJ : Sem J ε ν) (hπ : ε[ν] ⊨ π : I.params) :
    (I.types.sem ε ν π).TargetsFit := by
  intro V s c δ hV hδ i
  have := (hJ (h.targets s c i) _ (Group.ctx_fields hπ hV hδ)).mem
  rw [Expr.denote_subst] at this
  simp only [Group.sem, Ctx.doms]
  refine cast (congrArg (fun γ => _ ∈ Expr.denote ε ν γ _) (funext fun v => ?_)) this
  cases v using Fin.addCases <;> simp [Expr.denote]

/-- The types of a block exist at all parameters. -/
theorem BlockWF.exists_own (h : BlockWF J E I) (hJ : Sem J ε ν)
    (hC : ∀ g, ContainerOK E ε ν (I.inst g).head (I.inst g).levels) (hπ : ε[ν] ⊨ π : I.params) :
    ∃ V, (I.types.sem ε ν π).IsLfp V := by
  have hle : (Roles.Le (ζ := ζ) (ι := ι) .param π π) := ⟨fun _ _ hv => by simp at hv, fun _ _ => rfl⟩
  suffices ∃ W ∈ S_ (I.level.eval ν), (I.types.sem ε ν π).ClosedFam ((I.types.sem ε ν π).full W) by
    have ⟨W, hW, hc⟩ := this
    exact SemGroup.exists_lfp (h.targetsFit hJ hπ) (fun V V' hV hV' hVV =>
      GroupPos.step hJ hC (h.positive none) hπ hπ hV hV' hle hVV) hW hc
  cases hl : I.level.eval ν with
  | zero =>
    refine ⟨verum, mem_powerset.mpr fun _ h => h, fun s c δ hδ => ?_⟩
    have hF : (I.types.sem ε ν π).Fams ((I.types.sem ε ν π).full verum) :=
      SemGroup.fams_full (by simp only [Group.sem, hl]; exact mem_powerset.mpr fun _ h => h)
    exact SemGroup.mem_full.mpr ⟨h.targetsFit hJ hπ _ s c δ hF hδ, by simp [SemGroup.con, Group.sem, hl]⟩
  | succ l =>
    have hlev (s c f) : (I.types.fieldLevel s c f).eval ν ≤ l + 1 := by
      rcases h.levelOK s c f with hu | hu
      · simp [hu] at hl
      · exact hl ▸ hu ν
    have hb := GroupPos.bounded hJ hC h.levels (h.positive none) hlev π
    have ⟨W, hW, hc, hb⟩ := exists_mem_type_of_eventually
      ((eventually_closed (empty_mem_type.{u} (n := l))).and hb)
    have hF : (I.types.sem ε ν π).Fams ((I.types.sem ε ν π).full W) :=
      SemGroup.fams_full (by simp only [Group.sem, hl]; exact hW)
    refine ⟨W, hW, fun s c δ hδ => SemGroup.mem_full.mpr ⟨h.targetsFit hJ hπ _ s c δ hF hδ, ?_⟩⟩
    exact SemGroup.con_mem hc (hb π hπ (fun _ _ => rfl) (fun _ _ hv => by simp [ambRoles] at hv) _ hF
      (fun s xs v hv => (SemGroup.mem_full.mp hv).2) s c δ hδ)

end Metalean
