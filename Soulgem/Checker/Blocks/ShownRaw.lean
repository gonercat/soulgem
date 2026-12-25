module

public import Soulgem.Checker.Blocks.Flat
public import Soulgem.Theory.Blocks.Shown

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ℓ n : Nat}

inductive Tree.HeadStep (Φ : Table) : Tree → Tree → Prop
  | app {f g a : Tree} : HeadStep Φ f g → HeadStep Φ (.app f a) (.app g a)
  | beta {D b a : Tree} : HeadStep Φ (.app (.lam D b) a) (b.put (argsAt [a]) 0)
  | zeta {A v b : Tree} : HeadStep Φ (.letE A v b) (b.put (argsAt [v]) 0)
  | delta {c : Name} {us : List RawLevel} {ps T v u} : Φ.decl c = some (.def ps T v) → (us.length = ps.length → Spelt (v.instL ps us) u) →
    HeadStep Φ (.const c us) u

def upVars (N : Nat → Prop) : Nat → Prop
  | 0 => False
  | i + 1 => N i

def Tree.Free (N : Nat → Prop) (t : Tree) : Prop := ∀ i, t.reads i → ¬ N i

inductive Tree.Shown (Φ : Table) : (Nat → Prop) → Tree → Prop
  | free {N t} : t.Free N → Shown Φ N t
  | pi {N A b} : A.Free N → Shown Φ (upVars N) b → Shown Φ N (.pi A b)
  | type {N i as} : N i → (∀ a ∈ as, a.Free N) → Shown Φ N ((Tree.bvar i).apps as)
  | step {N t u} : t.HeadStep Φ u → Shown Φ N u → Shown Φ N t

inductive Tree.ShownCtor (Φ : Table) : (Nat → Prop) → Tree → Prop
  | field {N A b} : A.Shown Φ N → ShownCtor Φ (upVars N) b → ShownCtor Φ N (.pi A b)
  | result {N i as} : N i → (∀ a ∈ as, a.Free N) → ShownCtor Φ N ((Tree.bvar i).apps as)

section
variable {I : Interp ζ ℓ}

theorem upBv_get {bv : List (Expr ζ ℓ n)} {i : Nat} {x} (h : (upBv bv)[i]? = some x) :
    (i = 0 ∧ x = .var (Fin.last n)) ∨ ∃ j y, i = j + 1 ∧ bv[j]? = some y ∧ x = y.wk := by
  cases i with
  | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | succ j =>
    simp only [upBv, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨y, h1, rfl⟩ := h
    exact .inr ⟨j, y, rfl, h1, rfl⟩

theorem go_keep (t : Tree) : ∀ {n : Nat} {bv : List (Expr ζ ℓ n)} {σ : Subst ζ ℓ n n} {e},
    (∀ i x, t.reads i → bv[i]? = some x → x.subst σ = x) → go I noVal bv t = some e → e.subst σ = e := by
  have up {t : Tree} {n : Nat} {bv : List (Expr ζ ℓ n)} {σ : Subst ζ ℓ n n} (h : ∀ i x, t.reads (i + 1) → bv[i]? = some x → x.subst σ = x) :
      ∀ i x, t.reads i → (upBv bv)[i]? = some x → x.subst σ.lift = x := fun i x hi hx => by
    rcases upBv_get hx with ⟨rfl, rfl⟩ | ⟨j, y, rfl, h1, rfl⟩
    · simp [Expr.subst]
    · have := h j y hi h1
      simp [this]
  induction t with
  | atom => intro _ _ _ _ _ h; cases h
  | bvar i => intro n bv σ e h he; exact h i e rfl he
  | sort => intro n bv σ e _ he; cases he; rfl
  | const | lit =>
    intro n bv σ e _ he
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp he
    exact Soulgem.wkClosed_subst a σ
  | app f a h1 h2 =>
    intro n bv σ e h he
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨f', e1, a', e2, rfl⟩ := he
    exact congrArg₂ Expr.app (h1 (fun i x hi => h i x (.inl hi)) e1) (h2 (fun i x hi => h i x (.inr hi)) e2)
  | lam A b h1 h2 =>
    intro n bv σ e h he
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', e1, b', e2, rfl⟩ := he
    exact congrArg₂ Expr.lam (h1 (fun i x hi => h i x (.inl hi)) e1) (h2 (up fun i x hi => h i x (.inr hi)) e2)
  | pi A b h1 h2 =>
    intro n bv σ e h he
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', e1, b', e2, rfl⟩ := he
    exact congrArg₂ Expr.forallE (h1 (fun i x hi => h i x (.inl hi)) e1) (h2 (up fun i x hi => h i x (.inr hi)) e2)
  | letE A v b h1 h2 h3 =>
    intro n bv σ e h he
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', e1, v', e2, b', e3, rfl⟩ := he
    have k1 := h1 (fun i x hi => h i x (.inl hi)) e1
    have k2 := h2 (fun i x hi => h i x (.inr (.inl hi))) e2
    have k3 := h3 (up fun i x hi => h i x (.inr (.inr hi))) e3
    simp only [Expr.subst, k1, k2, k3]
  | proj S i a h1 =>
    intro n bv σ e h he
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
    obtain ⟨_, a', e1, rfl⟩ := he
    exact congrArg _ (h1 h e1)

def VarsAt (bv : List (Expr ζ ℓ n)) (N : Nat → Prop) (M : Var n → Prop) : Prop := ∀ i x, bv[i]? = some x → ∃ v, x = .var v ∧ (N i ↔ M v)

theorem VarsAt.up {bv : List (Expr ζ ℓ n)} {N M} (h : VarsAt bv N M) :
    VarsAt (upBv bv) (upVars N) (Fin.lastCases (motive := fun _ => Prop) False M) := fun i x hx => by
  rcases upBv_get hx with ⟨rfl, rfl⟩ | ⟨j, y, rfl, h1, rfl⟩
  · exact ⟨Fin.last n, rfl, by simp [upVars]⟩
  · obtain ⟨v, rfl, h2⟩ := h j y h1
    exact ⟨v.castSucc, by simp, by simpa [upVars] using h2⟩

theorem VarsAt.free {bv : List (Expr ζ ℓ n)} {N M} (h : VarsAt bv N M) {t : Tree} {e} (ht : t.Free N) (he : go I noVal bv t = some e) :
    e.Only (¬ M ·) := only_iff.mpr <| go_keep t (fun i x hi hx => by
  obtain ⟨v, rfl, h1⟩ := h i x hx
  simp [Expr.subst, kill, show ¬ M v from fun hv => ht i hi (h1.mpr hv)]) he

theorem go_lift (t : Tree) : ∀ {n : Nat} {val : Val ζ ℓ n} (b₁ b₂ b₃ : List (Expr ζ ℓ n)),
    go I val (b₁ ++ (b₂ ++ b₃)) (t.lift b₂.length b₁.length) = go I val (b₁ ++ b₃) t := by
  have up {n : Nat} (b c : List (Expr ζ ℓ n)) : upBv (b ++ c) = upBv b ++ c.map Expr.wk := upBv_append b c
  have len {n : Nat} (b : List (Expr ζ ℓ n)) : (upBv b).length = b.length + 1 := by simp [upBv]
  induction t with
  | atom | sort | const | lit => intros; rfl
  | bvar i =>
    intro n val b₁ b₂ b₃
    simp only [Tree.lift, go]
    split
    · next h => rw [List.getElem?_append_left h, List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      congr 1; omega
  | app f a h1 h2 => intro n val b₁ b₂ b₃; simp only [Tree.lift, go, h1, h2]
  | lam A b h1 h2 | pi A b h1 h2 =>
    intro n val b₁ b₂ b₃
    have := h2 (val := val.up) (upBv b₁) (b₂.map Expr.wk) (b₃.map Expr.wk)
    rw [len, List.length_map] at this
    simp only [Tree.lift, go, h1, up, List.map_append, this]
  | letE A v b h1 h2 h3 =>
    intro n val b₁ b₂ b₃
    have := h3 (val := val.up) (upBv b₁) (b₂.map Expr.wk) (b₃.map Expr.wk)
    rw [len, List.length_map] at this
    simp only [Tree.lift, go, h1, h2, up, List.map_append, this]
  | proj S i a h1 => intro n val b₁ b₂ b₃; simp only [Tree.lift, go, h1]

theorem go_put {W : Nat → Tree} (t : Tree) : ∀ {n : Nat} {val val' : Val ζ ℓ n} (b₁ : List (Expr ζ ℓ n)) {b₂ b₃ : List (Expr ζ ℓ n)}, t.atoms = ∅ →
    (∀ i, go I val b₂ (W i) = b₃[i]?) → go I val (b₁ ++ b₂) (t.put W b₁.length) = go I val' (b₁ ++ b₃) t := by
  have up {n : Nat} {val : Val ζ ℓ n} {b₂ b₃ : List (Expr ζ ℓ n)} (h : ∀ i, go I val b₂ (W i) = b₃[i]?) (i : Nat) :
      go I val.up (b₂.map Expr.wk) (W i) = (b₃.map Expr.wk)[i]? := by rw [go_wk, h, List.getElem?_map]
  have len {n : Nat} (b : List (Expr ζ ℓ n)) : (upBv b).length = b.length + 1 := by simp [upBv]
  induction t with
  | atom => intro _ _ _ _ _ _ h; simp [Tree.atoms] at h
  | sort | const | lit => intros; rfl
  | bvar i =>
    intro n val val' b₁ b₂ b₃ _ h
    simp only [Tree.put]
    split
    · next hi => simp only [go]; rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
    · have := go_lift (I := I) (W (i - b₁.length)) (val := val) [] b₁ b₂
      simp only [List.nil_append, List.length_nil] at this
      rw [this, h]; simp only [go]; rw [List.getElem?_append_right (by omega)]
  | app f a h1 h2 =>
    intro n val val' b₁ b₂ b₃ h0 h
    simp only [Tree.atoms, Set.union_empty_iff] at h0
    simp only [Tree.put, go, h1 (val' := val') b₁ h0.1 h, h2 (val' := val') b₁ h0.2 h]
  | lam A b h1 h2 | pi A b h1 h2 =>
    intro n val val' b₁ b₂ b₃ h0 h
    simp only [Tree.atoms, Set.union_empty_iff] at h0
    have := h2 (val' := val'.up) (upBv b₁) h0.2 (up h)
    rw [len] at this
    simp only [Tree.put, go, h1 (val' := val') b₁ h0.1 h, upBv_append, this]
  | letE A v b h1 h2 h3 =>
    intro n val val' b₁ b₂ b₃ h0 h
    simp only [Tree.atoms, Set.union_empty_iff] at h0
    have := h3 (val' := val'.up) (upBv b₁) h0.2 (up h)
    rw [len] at this
    simp only [Tree.put, go, h1 (val' := val') b₁ h0.1.1 h, h2 (val' := val') b₁ h0.1.2 h, upBv_append, this]
  | proj S i a h1 => intro n val val' b₁ b₂ b₃ h0 h; simp only [Tree.put, go, h1 (val' := val') b₁ h0 h]

theorem go_put_one {b a : Tree} {bv : List (Expr ζ ℓ n)} {b' a'} (hb : b.atoms = ∅) (h1 : go I noVal (upBv bv) b = some b') (h2 : go I noVal bv a = some a') :
    go I noVal bv (b.put (argsAt [a]) 0) = some (b'.inst a') := by
  have h3 := go_put (I := I) (val := noVal) (val' := noVal) (W := argsAt [a]) b ([]) (b₂ := bv) (b₃ := a' :: bv) hb fun i => by
    cases i with
    | zero => exact h2
    | succ i => simp [argsAt, go]
  have h4 := go_subst I b noVal (upBv bv) (Subst.id.extend a')
  rw [h1] at h4
  have e : (upBv bv).map (·.subst (Subst.id.extend a')) = a' :: bv := by
    simp [upBv, Expr.subst, Function.comp_def, Expr.wk_subst_extend]
  rw [e] at h4
  exact h3.trans h4

theorem forall₂_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) : ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => exact nofun
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, .head _, h⟩
    · obtain ⟨a, h1, h2⟩ := ih b hb
      exact ⟨a, .tail _ h1, h2⟩

theorem Expr.appL_apps : ∀ (as : List (Expr ζ ℓ n)) (f : Expr ζ ℓ n), appL f as = f.apps fun i : Fin as.length => as[i]
  | [], _ => rfl
  | a :: as, f => (appL_apps as (.app f a)).trans (by simp [Expr.apps, Fin.foldl_succ])

end

section
variable (hE : Builds (theBlocks Φ) E pl) {lv : Name → Level ℓ}

theorem atoms_of_go' {I : Interp ζ ℓ} {bv : List (Expr ζ ℓ n)} {t : Tree} {e} (h : go I noVal bv t = some e) : t.atoms = ∅ := atoms_of_go I t bv e h

include hE in
theorem def_length {c : Name} {us : List RawLevel} {ps T v x} (hd : Φ.decl c = some (.def ps T v))
    (h : (interp (theBlocks Φ) E pl lv).const c (us.map (·.eval lv)) = some x) : us.length = ps.length := by
  have h : trConst (theBlocks Φ) E pl c (us.map (·.eval lv)) = some x := h
  simp only [trConst, Option.bind_eq_some_iff] at h
  obtain ⟨i, h1, y, h2, z, h3, h4⟩ := h
  obtain ⟨ζ₀, E₀, pl₀, pre, d', sig, e, η, k1, k2, k3, k4, k5⟩ := hE.get h1
  rw [Φ.home_eq hd (d := .def ps T v) rfl, hd] at k1
  cases k1
  obtain ⟨kind, e', he, -⟩ := trEntry_statement (d := .def ps T v) rfl k2
  cases he
  cases h2.symm.trans k3
  simp only [headTerm] at h3
  split at h3
  · cases h3
    unfold atLevels at h4
    split at h4
    · next h => simpa using h
    · cases h4
  · cases h3

include hE in
theorem Tree.HeadStep.reads {t u : Tree} (h : t.HeadStep Φ u) {n : Nat} {bv : List (Expr ζ ℓ n)} {e} (he : go (interp (theBlocks Φ) E pl lv) noVal bv t = some e) :
    ∃ e', go (interp (theBlocks Φ) E pl lv) noVal bv u = some e' ∧ WHRed E e e' := by
  induction h generalizing e with
  | app _ ih =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨f', h1, a', h2, rfl⟩ := he
    obtain ⟨g', h3, h4⟩ := ih h1
    exact ⟨.app g' a', by simp [go, h3, h2], .frame (.app a') h4⟩
  | beta =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨_, ⟨D', h1, b', h2, rfl⟩, a', h3, rfl⟩ := he
    exact ⟨_, go_put_one (atoms_of_go' h2) h2 h3, .beta⟩
  | zeta =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', h1, v', h2, b', h3, rfl⟩ := he
    exact ⟨_, go_put_one (atoms_of_go' h3) h3 h2, .zeta⟩
  | @delta c us ps T v u hd hu =>
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp he
    have hl := def_length hE hd h1
    have hu := hu hl
    let w : World (theBlocks Φ) := ⟨E, pl, hE, .nil, .nil, lv, noVal⟩
    have hc : (pl c).isSome := by
      rw [← Φ.home_eq hd (d := .def ps T v) rfl]
      obtain ⟨i, h2, _⟩ := Option.bind_eq_some_iff.mp h1
      simp [h2]
    obtain ⟨kind, η, h2, _, _, h3⟩ := w.tr_const theBlocks_lawful hd rfl hl hc
    obtain ⟨rfl, h4, _⟩ := h3 v rfl
    have h5 : x = .const η (rawLevels lv us hl) := by
      have h2 : (((interp (theBlocks Φ) E pl lv).const c (us.map (·.eval lv))).map (·.wkClosed) : Option (Expr ζ ℓ 0)) = _ := h2
      have h6 : Option.map (fun y : Expr ζ ℓ 0 => (y.wkClosed : Expr ζ ℓ 0)) (some x) = _ := (congrArg _ h1).symm.trans h2
      exact Option.some.inj h6
    subst h5
    have h4 : go (interp (theBlocks Φ) E pl lv) noVal ([] : List (Expr ζ ℓ 0)) (v.instL ps us) = _ := h4
    rw [hu.go] at h4
    have h6 := go_append _ u noVal ([]) bv _ (go_closed _ u noVal _ h4)
    exact ⟨_, h6, by rw [Expr.wkClosed_const]; exact .delta⟩

include hE in
theorem Tree.Shown.reads {N} {t : Tree} (h : t.Shown Φ N) : ∀ {n : Nat} {bv : List (Expr ζ ℓ n)} {M e}, VarsAt bv N M →
    go (interp (theBlocks Φ) E pl lv) noVal bv t = some e → ∀ (J : TypingRel ζ ℓ) (Γ : Ctx ζ ℓ 0 n), Metalean.Shown J E Γ M e := by
  induction h with
  | free h => intro n bv M e hM he J Γ; exact .free (hM.free h he)
  | pi h _ ih =>
    intro n bv M e hM he J Γ
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', h1, b', h2, rfl⟩ := he
    exact .pi (hM.free h h1) (ih hM.up h2 _ _)
  | type h1 h2 =>
    intro n bv M e hM he J Γ
    obtain ⟨x, as', h3, h4, rfl⟩ := go_apps _ _ _ _ _ _ he
    obtain ⟨v, rfl, h5⟩ := hM _ _ h3
    rw [Expr.appL_apps]
    refine .type (h5.mp h1) fun i => ?_
    obtain ⟨a, h6, h7⟩ := forall₂_right h4 _ (List.getElem_mem i.isLt)
    exact hM.free (h2 a h6) h7
  | step h1 _ ih =>
    intro n bv M e hM he J Γ
    obtain ⟨e', h2, h3⟩ := h1.reads hE he
    exact .step (.red h3) (ih hM h2 _ _)

include hE in
theorem Tree.ShownCtor.reads {N} {t : Tree} (h : t.ShownCtor Φ N) : ∀ {n : Nat} {bv : List (Expr ζ ℓ n)} {M e}, VarsAt bv N M →
    go (interp (theBlocks Φ) E pl lv) noVal bv t = some e → ∀ (J : TypingRel ζ ℓ) (Γ : Ctx ζ ℓ 0 n), Metalean.ShownCtor J E Γ M e := by
  induction h with
  | field h _ ih =>
    intro n bv M e hM he J Γ
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', h1, b', h2, rfl⟩ := he
    exact .field (h.reads hE hM h1 _ _) (ih hM.up h2 _ _)
  | result h1 h2 =>
    intro n bv M e hM he J Γ
    obtain ⟨x, as', h3, h4, rfl⟩ := go_apps _ _ _ _ _ _ he
    obtain ⟨v, rfl, h5⟩ := hM _ _ h3
    rw [Expr.appL_apps]
    refine .result (h5.mp h1) fun i => ?_
    obtain ⟨a, h6, h7⟩ := forall₂_right h4 _ (List.getElem_mem i.isLt)
    exact hM.free (h2 a h6) h7

end

section
variable {F : DSkel} {D : Set Name} {ps Ss : List Name} {N : Name → Prop} {ι : IndSig}

def blockVars (np ns : Nat) : List (Expr ζ ℓ (np + ns)) := (List.ofFn fun i : Fin ns => .var ⟨np + (ns - 1 - i.val), by omega⟩) ++ paramVars np ns

theorem blockVars_at (np ns : Nat) : VarsAt (blockVars np ns : List (Expr ζ ℓ _)) (· < ns) (fun v => np ≤ v.val) := fun i x hx => by
  by_cases hi : i < ns
  · rw [blockVars, List.getElem?_append_left (by simpa using hi), List.getElem?_ofFn, dite_eq_left hi] at hx
    cases hx
    exact ⟨_, rfl, by simp [hi]⟩
  · rw [blockVars, List.getElem?_append_right (by simpa using hi), List.length_ofFn, paramVars, List.getElem?_ofFn] at hx
    split at hx
    · next h => cases hx; exact ⟨_, rfl, by simp only [hi, false_iff]; omega⟩
    · cases hx

theorem go_ownAtom {I : Interp ζ ℓ} {np ns : Nat} {t : Tree} (h : t.atoms = ∅) :
    go I (ownVal np ns) (paramVars np ns) (t.put (ownAtom ns) 0) = go I noVal (blockVars np ns) t :=
  go_put t ([]) (b₂ := paramVars np ns) (b₃ := blockVars np ns) h fun i => by
    unfold ownAtom
    show _ = (blockVars np ns)[i]?
    unfold blockVars
    split
    · next hi =>
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_ofFn, dite_eq_left hi]
      have : ns - 1 - i < ns := by omega
      simp [go, ownVal, this]
    · next hi => rw [List.getElem?_append_right (by simpa using hi), List.length_ofFn]; rfl

theorem DSkel.ctor_shown (hE : Builds (theBlocks Φ) E pl) (hG : F.Groups Φ D ps (selfLevels ps)) (hn : ps.Nodup) {y : Inductive ζ ι}
    {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)} (h : (F.skel ps (selfLevels ps) ps).ReadsAt Φ E pl y vP vT)
    (hs : Ss.Nodup) (hl : Ss.length = F.own.length) (j : Fin ι.nsorts) (c : Fin (ι.nctors j)) {C : DCtor}
    (hC : DGroup.ctor ⟨F.own, F.ctors⟩ j.val c.val = some C) (hf : ∀ S ∈ Ss, S ∉ (F.ctorTree j.val C).names) (hp : (F.ctorTree j.val C).levelsIn ps)
    (hN : ∀ S ∈ Ss, N S) (hN' : ∀ S ∈ (F.ctorTree j.val C).names, ¬ N S) (sh : (F.ctorTree j.val C).ShownCtor Φ (· < F.own.length)) :
    Metalean.ShownCtor (typing E) E y.ctx (fun v => ι.nparams ≤ v.val) ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c))) := by
  have hO : (F.skel ps (selfLevels ps) ps).own.length = F.own.length := by rw [own_skel, newVars_length]; simp [Cxt.types]
  have hns : F.own.length = ι.nsorts := by have := h.own.length; rw [List.length_reverse] at this; omega
  have hnp : F.params.length = ι.nparams := by have := h.nparams; simpa [skel, withLevels] using this
  obtain ⟨-, -, a3, a4⟩ := ctorTree_low hG hC (by have := j.isLt; omega)
  have e1 := ctor_reads hG hn h hs hl j c hC hf hp hN hN'
  rw [(ownVars_read (Φ := Φ) (E := E) (pl := pl) hn h.lps hs (hl.trans hns) a3 (by rwa [hns, hnp] at a4) hf hp hN hN').1, readAt] at e1
  split at e1
  · rw [go_ownAtom a3] at e1
    exact sh.reads hE (by rw [hns]; exact blockVars_at _ _) e1 _ _
  · cases e1

end

end Soulgem
