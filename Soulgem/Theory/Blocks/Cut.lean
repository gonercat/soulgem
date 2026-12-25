module

public import Soulgem.Theory.Blocks.Transfer
public import Soulgem.Theory.Blocks.Agree

/-! Reading a term of a record before its block is there, and in the environment with the block. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₁ ζ₂ : Sigs} {ζ : Sigs} {ℓ n m : Nat}

structure Longer (pre : Sigs.Prefix ζ₁ ζ₂) (I₁ : Interp ζ₁ ℓ) (I₂ : Interp ζ₂ ℓ) : Prop where
  lv : I₂.lv = I₁.lv
  const : ∀ c us e, I₁.const c us = some e → I₂.const c us = some (e.map pre)
  lit : ∀ l e, I₁.lit l = some e → I₂.lit l = some (e.map pre)
  proj : ∀ S, I₁.proj S → I₂.proj S

theorem interp_longer {B : Blocks Φ} (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) (lv : Name → Level ℓ) :
    Longer pre.sigs (interp B E₁ pl₁ lv) (interp B E₂ pl₂ lv) := by
  have T : Transport pre.sigs ([]) ([]) (Level.param : Param ℓ → Level ℓ) (interp B E₁ pl₁ lv) (interp B E₂ pl₂ lv) :=
    interp_transport hB pre hp fun l _ => by rw [RawLevel.subst_nil, Level.inst_id]
  refine ⟨rfl, fun c us e h => ?_, fun l e h => ?_, T.proj⟩
  · have := T.const c us e h
    simpa [Expr.instL_param] using this
  · have := T.lit l e h
    simpa [Expr.instL_param] using this

def later (pre : Sigs.Prefix ζ₁ ζ₂) (τ : Subst ζ₂ ℓ n m) (e : Expr ζ₁ ℓ n) : Expr ζ₂ ℓ m := (e.map pre).subst τ

theorem later_wk (pre : Sigs.Prefix ζ₁ ζ₂) (τ : Subst ζ₂ ℓ n m) (e : Expr ζ₁ ℓ n) : later pre τ.lift e.wk = (later pre τ e).wk := by
  simp [later]

theorem go_ownApp_up {I : Interp ζ ℓ} {v : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)} {S : Name} {ps : List Name} {np d : Nat}
    (hd : np ≤ d) {e} (h : go I v bv (Tree.ownApp S ps np d) = some e) :
    go I v.up (upBv bv) (Tree.ownApp S ps np (d + 1)) = some e.wk := by
  have hc : go I v.up (upBv bv) (.const S (ps.map .param)) = (go I v bv (.const S (ps.map .param))).map Expr.wk := by
    simp only [go, Option.map_map]
    rfl
  have key : ∀ k ≤ np, ∀ e, go I v bv ((Tree.const S (ps.map .param)).apps ((List.range k).map fun i => .bvar (d - 1 - i))) = some e →
      go I v.up (upBv bv) ((Tree.const S (ps.map .param)).apps ((List.range k).map fun i => .bvar (d + 1 - 1 - i))) = some e.wk := by
    intro k
    induction k with
    | zero => intro _ e h; exact hc.trans (by rw [show go I v bv (.const S (ps.map .param)) = some e from h]; rfl)
    | succ k ih =>
      intro hk e h
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, Tree.apps, List.foldl_append, List.foldl_cons,
        List.foldl_nil, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨f', h1, a', h2, rfl⟩ := h
      refine ⟨_, ih (by omega) _ h1, a'.wk, ?_, rfl⟩
      rw [show d + 1 - 1 - k = d - 1 - k + 1 by omega]
      simp [upBv, h2]
  exact key np le_rfl e h

theorem go_longer_own {pre : Sigs.Prefix ζ₁ ζ₂} {I₁ : Interp ζ₁ ℓ} {I₂ : Interp ζ₂ ℓ} (T : Longer pre I₁ I₂) {Ss ps : List Name}
    {np : Nat} (t : Tree) (ht : t.atoms = ∅) {n m d : Nat} (hd : np ≤ d) {v₁ : Val ζ₁ ℓ n} {v₂ : Val ζ₂ ℓ m} {bv₁ : List (Expr ζ₁ ℓ n)} {bv₂ : List (Expr ζ₂ ℓ m)}
    {τ : Subst ζ₂ ℓ n m} {e} (hb : ∀ (i : Nat) a, bv₁[i]? = some a → bv₂[i]? = some (later pre τ a))
    (hS : ∀ i < Ss.length, ∀ a, v₁ (i, .sort .zero) = some a →
      go I₂ v₂ bv₂ (Tree.ownApp (Ss.getD i .anonymous) ps np d) = some (later pre τ a))
    (h : go I₁ v₁ bv₁ (t.own Ss ps np d) = some e) : go I₂ v₂ bv₂ t = some (later pre τ e) := by
  have hit {i : Nat} {t : Tree} {n m d : Nat} {v₁ : Val ζ₁ ℓ n} {v₂ : Val ζ₂ ℓ m} {bv₁ : List (Expr ζ₁ ℓ n)} {bv₂ : List (Expr ζ₂ ℓ m)} {τ : Subst ζ₂ ℓ n m} {e}
      (hS : ∀ i < Ss.length, ∀ a, v₁ (i, .sort .zero) = some a →
        go I₂ v₂ bv₂ (Tree.ownApp (Ss.getD i .anonymous) ps np d) = some (later pre τ a))
      (h : (List.range Ss.length).find? (fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d)) = some i)
      (hg : go I₁ v₁ bv₁ (.atom i (.sort .zero)) = some e) : go I₂ v₂ bv₂ t = some (later pre τ e) := by
    have h1 := List.find?_some h
    simp only [decide_eq_true_eq] at h1
    rw [h1]
    exact hS i (List.mem_range.mp (List.mem_of_find?_eq_some h)) e hg
  have up {n m d : Nat} (hd : np ≤ d) {v₁ : Val ζ₁ ℓ n} {v₂ : Val ζ₂ ℓ m} {bv₁ : List (Expr ζ₁ ℓ n)} {bv₂ : List (Expr ζ₂ ℓ m)} {τ : Subst ζ₂ ℓ n m}
      (hb : ∀ (i : Nat) a, bv₁[i]? = some a → bv₂[i]? = some (later pre τ a))
      (hS : ∀ i < Ss.length, ∀ a, v₁ (i, .sort .zero) = some a →
        go I₂ v₂ bv₂ (Tree.ownApp (Ss.getD i .anonymous) ps np d) = some (later pre τ a)) :
      (∀ (i : Nat) a, (upBv bv₁)[i]? = some a → (upBv bv₂)[i]? = some (later pre τ.lift a)) ∧
      ∀ i < Ss.length, ∀ a, v₁.up (i, .sort .zero) = some a →
        go I₂ v₂.up (upBv bv₂) (Tree.ownApp (Ss.getD i .anonymous) ps np (d + 1)) = some (later pre τ.lift a) := by
    refine ⟨fun i a h => ?_, fun i hi a h => ?_⟩
    · cases i with
      | zero =>
        simp only [upBv, List.getElem?_cons_zero, Option.some.injEq] at h ⊢
        subst h
        simp [later]
      | succ i =>
        simp only [upBv, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
        obtain ⟨b, h, rfl⟩ := h
        exact ⟨_, hb i b h, (later_wk pre τ b).symm⟩
    · obtain ⟨b, h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [later_wk]
      exact go_ownApp_up hd (hS i hi b h')
  induction t generalizing n m d with
  | atom j A => simp [Tree.atoms] at ht
  | bvar i =>
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · exact hb i e h
  | sort l =>
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.some.injEq] at h
      subst h
      simp [go, later, T.lv, Expr.subst]
  | const c us =>
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.map_eq_some_iff] at h
      obtain ⟨e', h1, rfl⟩ := h
      simp [go, T.lv, T.const _ _ _ h1, later]
  | lit l =>
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.map_eq_some_iff] at h
      obtain ⟨e', h1, rfl⟩ := h
      simp [go, T.lit _ _ h1, later]
  | app a b iha ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', h1, b', h2, rfl⟩ := h
      simp [go, iha ht.1 hd hb hS h1, ihb ht.2 hd hb hS h2, later, Expr.subst]
  | lam A b iha ihb | pi A b iha ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', h1, b', h2, rfl⟩ := h
      have hu := up hd hb hS
      simp [go, iha ht.1 hd hb hS h1, ihb ht.2 (Nat.le_succ_of_le hd) hu.1 hu.2 h2, later, Expr.subst]
  | letE A v b iha ihv ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', h1, v', h2, b', h3, rfl⟩ := h
      have hu := up hd hb hS
      simp [go, iha ht.1.1 hd hb hS h1, ihv ht.1.2 hd hb hS h2, ihb ht.2 (Nat.le_succ_of_le hd) hu.1 hu.2 h3, later, Expr.subst]
  | proj S i a ih =>
    simp only [Tree.atoms] at ht
    unfold Tree.own at h
    split at h
    · exact hit hS (by assumption) h
    · simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
      obtain ⟨h1, a', h2, rfl⟩ := h
      simp [go, T.proj S h1, ih ht hd hb hS h2, later, Expr.subst]
      try rfl

theorem Ctx.pi_append' {a b k : Nat} (Θ : Ctx ζ ℓ a b) (Δ : Ctx ζ ℓ b (b + k)) (e : Expr ζ ℓ (b + k)) :
    (Θ ++ Δ).pi e = Θ.pi (Δ.pi e) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih => exact ih (.forallE A e)


def Val.to (v : Val ζ ℓ n) (h : n ≤ m) : Val ζ ℓ m := fun x => (v x).map (·.rename (Fin.castLE h))

def bvTo (bv : List (Expr ζ ℓ n)) (h : n ≤ m) : List (Expr ζ ℓ m) :=
  (List.ofFn fun i : Fin (m - n) => .var ⟨m - 1 - i.val, by omega⟩) ++ bv.map (·.rename (Fin.castLE h))

theorem go_binders (I : Interp ζ ℓ) : ∀ (k : Nat) {n m : Nat} (hm : m = n + k) {v : Val ζ ℓ n} {bv} {t f r : Tree} {e'},
    t.cut k = some (f, r) → go I v bv f = some e' → ∃ Δ : Ctx ζ ℓ n m, e' = Δ.pi .prop ∧
      ∀ e, go I (v.to (by omega)) (bvTo bv (by omega)) r = some e → go I v bv t = some (Δ.pi e)
  | 0, n, m, hm, v, bv, t, f, r, e', hc, hf => by
    obtain rfl : m = n := hm
    cases hc
    cases hf
    refine ⟨.nil, rfl, fun e h => ?_⟩
    have h1 : v.to (Nat.le_refl m) = v := by
      funext x
      simp only [Val.to]
      exact (congrArg (fun g => Option.map g (v x)) (funext Expr.rename_id)).trans Option.map_id'
    have h2 : bvTo bv (Nat.le_refl m) = bv := by
      have : bv.map (fun e => e.rename (Fin.castLE (Nat.le_refl m))) = bv := by
        exact (congrArg (fun g => bv.map g) (funext Expr.rename_id)).trans (List.map_id _)
      rw [bvTo, this, List.ofFn_eq_nil_iff.mpr (Nat.sub_self m), List.nil_append]
    rw [h1, h2] at h
    exact h
  | k + 1, n, m, hm, v, bv, .pi A b, f, r, e', hc, hf => by
    obtain ⟨⟨f', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hc
    cases h2
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
    obtain ⟨A', h3, b', h4, rfl⟩ := hf
    obtain ⟨Δ, rfl, h5⟩ := go_binders I k (n := n + 1) (m := m) (by omega) h1 h4
    obtain rfl : m = n + 1 + k := by omega
    have hp (e) : (Tele.snoc Tele.nil A' ++ Δ : Ctx ζ ℓ n _).pi e = .forallE A' (Δ.pi e) := Ctx.pi_append' _ _ _
    refine ⟨Tele.snoc Tele.nil A' ++ Δ, (hp _).symm, fun e h => ?_⟩
    have h6 := h5 e ?_
    · rw [hp]; simp [go, h3, h6]
    · refine Eq.trans ?_ h
      congr 1
      · funext x
        simp only [Val.to, Val.up, Option.map_map]
        refine congrArg (fun g => Option.map g (v x)) (funext fun e => ?_)
        simp only [Function.comp, Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1
        funext i
        exact Fin.ext (by simp [Ren.comp, Ren.wkFrom])
      · have e2 (e : Expr ζ ℓ n) : e.wk.rename (Fin.castLE (show n + 1 ≤ n + 1 + k by omega)) = e.rename (Fin.castLE (by omega)) := by
          simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
          congr 1
          funext i
          exact Fin.ext (by simp [Ren.comp, Ren.wkFrom])
        refine List.ext_getElem (by simp [bvTo, upBv]; omega) fun i h1 h2 => ?_
        simp only [bvTo, upBv, List.getElem_append, List.length_ofFn, List.getElem_ofFn, List.map_cons, List.map_map,
          List.getElem_cons, List.getElem_map, Function.comp, e2, Expr.rename]
        split_ifs <;> first | rfl | omega | skip
        all_goals first | (congr 1; exact Fin.ext (by simp; omega)) | (congr 2; omega)

theorem go_closed_binders (I : Interp ζ ℓ) {np : Nat} {t f r : Tree} (hc : t.cut np = some (f, r)) {Θ : Ctx ζ ℓ 0 np}
    (hf : go I noVal ([]) f = some (Θ.pi .prop)) {e} (h : go I noVal (paramVars np 0) r = some e) :
    go I noVal ([]) t = some (Θ.pi e) := by
  obtain ⟨Δ, h1, h2⟩ := go_binders I np (n := 0) (m := np) (by omega) hc hf
  obtain ⟨rfl, -⟩ := pi_inj h1
  refine h2 e (Eq.trans ?_ h)
  congr 1
  simp [bvTo, paramVars]

theorem own_nil {ps : List Name} {np : Nat} (t : Tree) (d : Nat) : t.own ([]) ps np d = t := by
  induction t generalizing d <;> simp_all [Tree.own]

theorem go_later {pre : Sigs.Prefix ζ₁ ζ₂} {I₁ : Interp ζ₁ ℓ} {I₂ : Interp ζ₂ ℓ} (T : Longer pre I₁ I₂) {t : Tree}
    {bv : List (Expr ζ₁ ℓ n)} {e} (h : go I₁ noVal bv t = some e) :
    go I₂ noVal (bv.map (·.map pre)) t = some (e.map pre) := by
  have := go_longer_own T (Ss := []) (ps := []) (np := 0) t (atoms_of_go I₁ t bv e h) (d := 0) le_rfl (v₂ := noVal)
    (bv₂ := bv.map (·.map pre)) (v₁ := noVal) (bv₁ := bv) (τ := Subst.id) (fun i a h => by simp [h, later]) (by simp) (by rwa [own_nil])
  simpa [later] using this

end Soulgem
