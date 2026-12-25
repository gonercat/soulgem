module

public import Soulgem.Theory.Blocks.Tele

/-! Telescopes in a scope, and what the readings of opened containers need. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

theorem Ctx.append_lam {a b c : Nat} (Δ : Ctx ζ ℓ a b) (Δ' : Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ ++ Δ').lam e = Δ.lam (Δ'.lam e) := by
  induction Δ' with
  | nil => rfl
  | snoc Δ' A ih => exact ih _

theorem IndArgs.former_value (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a) (s) :
    E[Γ] ⊢ (a.head.formerTerm E s){a.levels}.wkClosed.apps a.params ≡ a.former E s :
      ((a.block E).indexTele a.levels s a.params).pi (.sort (a.block E).level{a.levels}) := by
  have h := a.head.formerTerm_typed hE s
  have e : a.head.formerTerm E s = (a.block E).params.lam (((a.block E).indices s).lam
      (((a.head.own .param).subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0))) := by
    rw [Head.formerTerm, Head.formerCtx, Ctx.append_lam]
  rw [e] at h ⊢
  refine h.value hE hΓ a.levels (Inductive.paramSubstEq ha.params) ?_ (ha.former hE s)
  simp [IndArgs.former, Inductive.indexTele, Ctx.lam_subst, IndArgs.ind, Expr.subst, Subst.comp, Head.own]
  congr 2 <;> funext i <;> simp [Subst.wkN, Expr.subst, ← Expr.subst_wkN, Expr.boundVars]

end Metalean

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat}

theorem names_of_go {I : Interp ζ ℓ} (hc : ∀ c us e, I.const c us = some e → (pl (Φ.home c)).isSome)
    (hp : ∀ S, I.proj S = true → (pl (Φ.home S)).isSome) (t : Tree) {n : Nat} {v : Val ζ ℓ n} {bv e} (hv : ∀ x, v x = none)
    (h : go I v bv t = some e) : ∀ a ∈ t.names, (pl (Φ.home a)).isSome := by
  have up {n : Nat} {v : Val ζ ℓ n} (hv : ∀ x, v x = none) : ∀ x, v.up x = none := fun x => by simp [Val.up, hv x]
  induction t generalizing n with
  | atom k A => simp only [go, hv] at h; cases h
  | bvar | sort | lit => exact fun a ha => ha.elim
  | const c us =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h, _⟩ := h
    rintro a rfl
    exact hc _ _ _ h
  | app a b iha ihb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h3, b', h4, rfl⟩ := h
    rintro y (hy | hy)
    exacts [iha hv h3 y hy, ihb hv h4 y hy]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h3, b', h4, rfl⟩ := h
    rintro y (hy | hy)
    exacts [hA hv h3 y hy, hb (up hv) h4 y hy]
  | letE A a b hA ha hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h3, a', h4, b', h5, rfl⟩ := h
    rintro y ((hy | hy) | hy)
    exacts [hA hv h3 y hy, ha hv h4 y hy, hb (up hv) h5 y hy]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h3, a', h4, rfl⟩ := h
    rintro y (hy | hy)
    · cases hy; exact hp _ h3
    · exact he hv h4 y hy

theorem trConst_placed {c us e} (h : trConst B E pl c us = some (e : Expr ζ ℓ 0)) : (pl (Φ.home c)).isSome := by
  obtain ⟨i, h, _⟩ := Option.bind_eq_some_iff.mp h
  simp [h]

theorem placed_of_go {lv : Name → Level ℓ} (t : Tree) {n : Nat} {v : Val ζ ℓ n} {bv e}
    (hv : ∀ x ∈ t.atoms, ∀ c ∈ x.2.consts Φ, (pl c).isSome) (h : go (interp B E pl lv) v bv t = some e) :
    ∀ c ∈ t.consts Φ, (pl c).isSome := by
  induction t generalizing n with
  | atom k A => exact hv (k, A) (.inl rfl)
  | bvar | sort => exact fun a ha => ha.elim
  | const c us =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h, _⟩ := h
    rintro a rfl
    exact trConst_placed h
  | lit l =>
    simp only [go, interp, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨e', h, _⟩, _⟩ := h
    unfold trLit at h
    split at h
    · rintro _ ⟨a, ha, rfl⟩
      exact names_of_go (I := bareInterp B E pl fun _ => .zero) (fun c us e h => trConst_placed h)
        (fun S h => canProj_declared h) _ (fun _ => rfl) h a ha
    · cases h
  | app a b iha ihb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h3, b', h4, rfl⟩ := h
    rintro y (hy | hy)
    exacts [iha (fun x hx => hv x (.inl hx)) h3 y hy, ihb (fun x hx => hv x (.inr hx)) h4 y hy]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h3, b', h4, rfl⟩ := h
    rintro y (hy | hy)
    exacts [hA (fun x hx => hv x (.inl hx)) h3 y hy, hb (fun x hx => hv x (.inr hx)) h4 y hy]
  | letE A a b hA ha hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h3, a', h4, b', h5, rfl⟩ := h
    rintro y ((hy | hy) | hy)
    exacts [hA (fun x hx => hv x (.inl (.inl hx))) h3 y hy, ha (fun x hx => hv x (.inl (.inr hx))) h4 y hy,
      hb (fun x hx => hv x (.inr hx)) h5 y hy]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h3, a', h4, rfl⟩ := h
    rintro y (hy | hy)
    · cases hy; exact canProj_declared h3
    · exact he hv h4 y hy

def Locals.Extends (L : Locals) : Locals → Prop
  | [] => True
  | z :: zs => Extends L zs ∧ Locals.Fresh (zs ++ L) z.1 ∧ Locals.Has (zs ++ L) z.1.2

namespace Scope

variable {I : Interp ζ ι.nlevels} {Γ : Ctx ζ ι.nlevels 0 n} {v : Val ζ ι.nlevels n} {L : Locals} {R : Roles ζ ι n}
  {lv : Name → Level ι.nlevels}

theorem placed (h : Scope (interp B E pl lv) E Γ v L R) : ∀ {t : Tree} {e}, L.Has t →
    go (interp B E pl lv) v ([]) t = some e → ∀ c ∈ t.consts Φ, (pl c).isSome
  | t, e, ht, h1 => placed_of_go t (fun x hx =>
      have ⟨r, h2, _⟩ := ht x hx
      have ⟨i, _, _, h3⟩ := h.sees x r h2
      have : sizeOf x.2 < sizeOf t := Tree.sizeOf_atom hx
      placed h (h.types x r h2) h3) h1
termination_by t => sizeOf t

theorem here (h : Scope (interp B E pl lv) E Γ v L R) {t : Tree} {e} (ht : L.Has t)
    (h1 : go (interp B E pl lv) v ([]) t = some e) : Here Φ pl L t := ⟨h.placed ht h1, ht⟩

theorem tele (h : Scope I E Γ v L R) : ∀ {k : Nat} {zs : Locals} {v' : Val ζ ι.nlevels (n + k)} {Δ : Ctx ζ ι.nlevels n (n + k)}
    {R' : Roles ζ ι (n + k)}, ReadsTele I v (zs.map Prod.fst) v' Δ → E[Γ ++ Δ] ⊢ ok → L.Extends zs →
      (∀ i r, RRole.Is r (R i) → RRole.Is r (R' (i.castAdd k))) →
      (∀ (j : Fin k) z, zs[k - 1 - j.val]? = some z → z.2.Is (R' (j.natAdd n))) →
      Scope I E (Γ ++ Δ) v' (zs ++ L) R'
  | k, [], v', Δ, R', ht, _, _, hR, _ => by
    obtain rfl : k = 0 := by have := ht.length; simpa using this
    cases ht
    refine ⟨h.wf, fun x r hx => ?_, h.types⟩
    obtain ⟨i, h1, h2, h3⟩ := h.sees x r hx
    exact ⟨i, h1, hR i r h2, h3⟩
  | 0, z :: zs, v', Δ, R', ht, _, _, _, _ => by have := ht.length; simp at this
  | k + 1, z :: zs, v', Δ, R', ht, hok, ⟨hz, hf, hh⟩, hR, hn => by
    cases ht with
    | @cons _ _ v₀ Δ A _ ht hA =>
    obtain ⟨hΔ, hA'⟩ : (E[Γ ++ Δ] ⊢ ok) ∧ E[Γ ++ Δ] ⊢ A typ := by
      have hok' : E[(Γ ++ Δ).snoc A] ⊢ ok := hok
      cases hok' with
      | snoc h1 h2 => exact ⟨h1, h2⟩
    let R₀ : Roles ζ ι (n + k) := fun i => (R' i.castSucc).subst (Subst.id.extend .prop)
    exact (tele h (R' := R₀) ht hΔ hz (fun i r hi => (RRole.is_subst _).mpr (hR i r hi))
      (fun j y hy => (RRole.is_subst _).mpr (hn j.castSucc y (by
        rw [show k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 by simp; omega]; exact hy)))).push hf hh hA hA'
          (fun i r hi => (RRole.is_subst _).mp hi) (hn (Fin.last k) z (by simp))

end Scope

inductive Pushed (v : Val ζ ℓ n) : List (Nat × Tree) → {m : Nat} → Val ζ ℓ m → Prop
  | nil : Pushed v ([]) v
  | cons {xs : List (Nat × Tree)} {m : Nat} {v' : Val ζ ℓ m} (x : Nat × Tree) :
    Pushed v xs v' → Pushed v (x :: xs) (pushVal x.1 x.2 v')

theorem Pushed.length {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {m : Nat} {v' : Val ζ ℓ m} (h : Pushed v xs v') :
    m = n + xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons]; omega

theorem ReadsTele.pushed {I : Interp ζ ℓ} {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m}
    (h : ReadsTele I v xs v' Δ) : Pushed v xs v' := by
  induction h with
  | nil => exact .nil
  | cons x _ _ ih => exact .cons x ih

theorem Pushed.values {v : Val ζ ℓ n} {L : Locals} : ∀ {k : Nat} {zs : Locals} {v' : Val ζ ℓ (n + k)},
      Pushed v (zs.map Prod.fst) v' → L.Extends zs →
      (∀ x r, (x, r) ∈ L → v' x = (v x).map (·.wkN k)) ∧
        ∀ (j : Fin k) z, zs[k - 1 - j.val]? = some z → v' z.1 = some (.var (j.natAdd n))
  | k, [], v', ht, _ => by
    obtain rfl : k = 0 := by have := ht.length; simpa using this
    cases ht
    exact ⟨fun x r _ => by cases v x <;> rfl, fun j => j.elim0⟩
  | 0, z :: zs, v', ht, _ => by have := ht.length; simp at this
  | k + 1, z :: zs, v', ht, ⟨hz, hf, hh⟩ => by
    cases ht with
    | @cons _ _ v₀ _ ht =>
    obtain ⟨h2, h3⟩ := values ht hz
    refine ⟨fun x r hx => ?_, fun j y hy => ?_⟩
    · have hne : x ≠ (z.1.1, z.1.2) := by rintro rfl; exact hf r (List.mem_append_right _ hx)
      rw [pushVal, ite_eq_right hne, Val.up, h2 x r hx, Option.map_map]
      rfl
    · cases j using Fin.lastCases with
      | last =>
        obtain rfl : z = y := by simpa using hy
        exact pushVal_self' z.1 v₀
      | cast j =>
        rw [show k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 by simp; omega] at hy
        have hy' : zs[k - 1 - j.val]? = some y := hy
        have hne : y.1 ≠ (z.1.1, z.1.2) := by
          intro e
          have h4 : (y.1, y.2) ∈ zs := List.mem_of_getElem? hy'
          rw [e] at h4
          exact hf y.2 (List.mem_append_left _ h4)
        rw [pushVal, ite_eq_right hne, Val.up, h3 j y hy', Option.map_some, Expr.var_wk]
        rfl

theorem ReadsTele.values {I : Interp ζ ℓ} {v : Val ζ ℓ n} {L : Locals} {zs : Locals} {v' : Val ζ ℓ (n + k)}
    {Δ : Ctx ζ ℓ n (n + k)} (h : ReadsTele I v (zs.map Prod.fst) v' Δ) (hz : L.Extends zs) :
    (∀ x r, (x, r) ∈ L → v' x = (v x).map (·.wkN k)) ∧
      ∀ (j : Fin k) z, zs[k - 1 - j.val]? = some z → v' z.1 = some (.var (j.natAdd n)) := h.pushed.values hz

theorem Locals.Extends.at {L : Locals} (ys : Locals) : ∀ {k : Nat}, L.Extends (ys.take k).reverse → ∀ {f : Nat} {y}, f < k →
    ys[f]? = some y → L.Extends (ys.take f).reverse ∧ Fresh ((ys.take f).reverse ++ L) y.1 ∧ Has ((ys.take f).reverse ++ L) y.1.2
  | 0, _, f, _, hf, _ => absurd hf (Nat.not_lt_zero f)
  | k + 1, h, f, y, hf, hy => by
    cases hk : ys[k]? with
    | none =>
      have hl := List.getElem?_eq_none_iff.mp hk
      rw [List.take_of_length_le (by omega)] at h
      have hl' : f < ys.length := (List.getElem?_eq_some_iff.mp hy).1
      exact Extends.at ys (k := k) (by rwa [List.take_of_length_le hl]) (by omega) hy
    | some z =>
      rw [List.take_add_one, hk, Option.toList_some, List.reverse_append] at h
      obtain ⟨h1, h2, h3⟩ : Extends L (z :: (ys.take k).reverse) := h
      by_cases e : f = k
      · subst e
        cases hk.symm.trans hy
        exact ⟨h1, h2, h3⟩
      · exact Extends.at ys h1 (by omega) hy

theorem ReadsTele.first {I : Interp ζ ℓ} {v : Val ζ ℓ n} : ∀ {k : Nat} {xs : List (Nat × Tree)} {ts : (i : Fin k) → Expr ζ ℓ (n + i.val)}
    {v' : Val ζ ℓ (n + k)}, ReadsTele I v xs.reverse v' (Ctx.ofEntries ts) → ∀ (f : Fin k), ∃ (x : Nat × Tree) (w : Val ζ ℓ (n + f.val)),
      xs[f.val]? = some x ∧ ReadsTele I v (xs.take f.val).reverse w (Ctx.ofEntries fun i : Fin f.val => ts (i.castLE f.isLt.le)) ∧
      go I w ([]) x.2 = some (ts f)
  | 0, _, _, _, _, f => f.elim0
  | k + 1, xs, ts, v', h, f => by
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
    · have := h.length; simp at this
    rw [List.concat_eq_append, List.reverse_append] at h
    have hl : ys.length = k := by have := h.length; simp at this; omega
    cases h with
    | @cons _ _ v₀ Δ A _ h hA =>
    cases f using Fin.lastCases with
    | last =>
      refine ⟨y, v₀, by simp [hl], ?_, hA⟩
      have : (ys.concat y).take (Fin.last k).val = ys := by simp [← hl]
      rw [this]
      exact h
    | cast f =>
      obtain ⟨x, w, h1, h2, h3⟩ := ReadsTele.first h f
      have hf : f.val < ys.length := hl ▸ f.isLt
      refine ⟨x, w, ?_, ?_, h3⟩
      · rw [List.concat_eq_append, Fin.val_castSucc, List.getElem?_append_left hf]; exact h1
      · change ReadsTele I v ((ys.concat y).take f.val).reverse w _
        rw [List.concat_eq_append, List.take_append_of_le_length hf.le]; exact h2

theorem only_proj {P : Fin n → Prop} (Δ : Ctx ζ ℓ n (n + k)) {B : Expr ζ ℓ (n + k)} (h : (Δ.pi B).Only P) (i : Fin k) :
    (Δ.proj i).Only fun v => ∀ h : v.val < n, P ⟨v.val, h⟩ := by
  have h1 := only_iff.mp h
  rw [Ctx.pi_subst] at h1
  have h2 := congrArg (fun Θ : Ctx ζ ℓ n (n + k) => Θ.proj i) (pi_inj h1).1
  simp only [Ctx.proj_substN] at h2
  refine only_iff.mpr (Eq.trans (congrArg (fun σ => (Δ.proj i).subst σ) ?_) h2)
  funext v
  cases v using Fin.addCases with
  | left v => 
    by_cases hv : P v
    · simp only [kill, Fin.val_castAdd, v.isLt, forall_prop_of_true, Fin.eta, hv, ite_true, Subst.liftN_castAdd,
        Expr.wkN_eq_rename]
      rfl
    · simp [kill, hv, Expr.wkN_eq_rename, Expr.rename, Expr.prop]
  | right j => simp [kill, show ¬n + j.val < n by omega]

def _root_.Metalean.Expr.lead : {n : Nat} → Expr ζ ℓ n → Nat
  | _, .forallE _ b => b.lead + 1
  | _, _ => 0

theorem lead_pi {a b : Nat} (Δ : Ctx ζ ℓ a b) (T : Expr ζ ℓ b) : a + (Δ.pi T).lead = b + T.lead := by
  induction Δ with
  | nil => rfl
  | snoc Δ A ih => rw [show Ctx.pi T (Δ.snoc A) = Ctx.pi (.forallE A T) Δ from rfl, ih]; simp only [Expr.lead]; omega

theorem lead_apps {k : Nat} (e : Expr ζ ℓ n) (he : e.lead = 0) (xs : Fin k → Expr ζ ℓ n) : (e.apps xs).lead = 0 := by
  cases k with
  | zero => simpa using he
  | succ k => rw [Expr.apps_last]; rfl

theorem Pushed.exists (v : Val ζ ℓ n) : ∀ {k : Nat} (xs : List (Nat × Tree)), xs.length = k → ∃ v' : Val ζ ℓ (n + k), Pushed v xs v'
  | 0, [], _ => ⟨v, .nil⟩
  | _ + 1, x :: xs, h => have ⟨v', h'⟩ := Pushed.exists v xs (by simpa using h); ⟨_, .cons x h'⟩

theorem OpensTo.length {I : Interp ζ ℓ} {v : Val ζ ℓ n} {t u : Tree} {xs} (h : OpensTo t xs u) {m : Nat} {Δ : Ctx ζ ℓ n m}
    {T : Expr ζ ℓ m} (ht : go I v ([]) t = some (Δ.pi T)) (hT : T.lead = 0)
    (hu : ∀ (w : Val ζ ℓ (n + xs.length)) e, Pushed v xs w → go I w ([]) u = some e → e.lead = 0) : m = n + xs.length := by
  have key : ∀ {xs u}, OpensTo t xs u → ∃ (w : Val ζ ℓ (n + xs.length)) (Θ : Ctx ζ ℓ n (n + xs.length)) (e : _),
      Δ.pi T = Θ.pi e ∧ Pushed v xs w ∧ go I w ([]) u = some e := by
    intro xs u h
    induction h with
    | nil => exact ⟨v, .nil, _, rfl, .nil, ht⟩
    | @cons xs b x _ hx ih =>
      obtain ⟨w, Θ, e, h1, hp, h2⟩ := ih
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h2
      obtain ⟨A', h3, b', h4, rfl⟩ := h2
      exact ⟨pushVal x.1 x.2 w, Θ.snoc A', b', h1, .cons x hp, (go_open I w hx).trans h4⟩
  obtain ⟨w, Θ, e, h1, hp, h2⟩ := key h
  have h3 := lead_pi Δ T
  have h4 := lead_pi Θ e
  rw [h1, h4, hu w e hp h2, hT] at h3
  omega

theorem Pushed.value {v : Val ζ ℓ n} : ∀ {k : Nat} {xs : List (Nat × Tree)} {v' : Val ζ ℓ (n + k)}, Pushed v xs v' →
    ∀ x a, v' x = some a → (∃ j : Fin k, xs[k - 1 - j.val]? = some x ∧ a = .var (j.natAdd n)) ∨
      ∃ b, v x = some b ∧ a = b.wkN k
  | k, [], v', h, x, a, hx => by
    obtain rfl : k = 0 := by have := h.length; simpa using this
    cases h
    exact .inr ⟨a, hx, rfl⟩
  | 0, z :: xs, v', h, _, _, _ => by have := h.length; simp at this
  | k + 1, z :: xs, v', h, x, a, hx => by
    cases h with
    | @cons _ _ v₀ _ h =>
    by_cases hz : x = z
    · subst hz
      rw [pushVal_self'] at hx
      cases hx
      exact .inl ⟨Fin.last k, by simp, rfl⟩
    · rw [pushVal, ite_eq_right (show x ≠ (z.1, z.2) from hz)] at hx
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
      rcases Pushed.value h x b hb with ⟨j, h1, rfl⟩ | ⟨c, h1, rfl⟩
      · refine .inl ⟨j.castSucc, ?_, by rw [Expr.var_wk]; rfl⟩
        rw [show k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 by simp; omega]
        simpa using h1
      · exact .inr ⟨c, h1, rfl⟩

end Soulgem
