module

public import Soulgem.Rules.Connect.Lead

/-! A field of a container's copy goes the way of the container's own field, unless the container's arguments hide a type of the block. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

local infix:50 " ≈L " => Term.EqUpToLevels

/-- No constant of `t` is among `ns`. -/
abbrev NoConst (ns : List Name) (t : Term) : Prop := t.All { const := fun c _ => c ∉ ns }

/-- `t`, below `k` binders and `m` variables for types, goes to a form: to the variable `j` at `is` below the binders `γ`, or to a term without these variables. -/
inductive Leads (Φ : Table) (ns : List Name) (m : Nat) : Nat → Term → Option (Tele × Nat × List Term) → Prop
  | free {k t} : NoConst ns t → Leads Φ ns m k (t.shift m k) none
  | type {k j is} : j < m → Leads Φ ns m k (apps (.var (k + (m - 1 - j))) (is.map (·.shift m k))) (some ([], j, is))
  | pi {k A b r} : Leads Φ ns m (k + 1) b r → Leads Φ ns m k (.pi (A.shift m k) b) (r.map fun x => (A :: x.1, x.2))
  | step {k t u r} : HStep Φ t u → Leads Φ ns m k u r → Leads Φ ns m k t r

/-- `σ` closes `m` variables for types. -/
structure Shuts (Φ : Table) (ar : Name → Nat) (m : Nat) (σ : Nat → Term) : Prop where
  type : ∀ i < m, ∃ S vs as, σ i = apps (.const S vs) as ∧ as.length = ar S ∧ NoDef Φ S
  rest : ∀ i, σ (m + i) = .var i

variable {Φ : Table} {ar : Name → Nat} {ns ns' : List Name} {m₀ m : Nat} {σ₀ σ δ : Nat → Term} {ls : List Level}

theorem ups_at {k i : Nat} {σ : Nat → Term} : upn k σ (k + i) = (σ i).shift k 0 := by simp [upn_eq, show ¬ k + i < k by omega]

theorem shift_close {t : Term} {k : Nat} (h : ∀ i, σ (m + i) = .var i) : (t.shift m k).subst (upn k σ) = t := by
  rw [shift_eq_subst, subst_subst]
  refine (subst_congr fun i => ?_).trans subst_var
  by_cases hi : i < k
  · simp [hi, Term.subst, upn_eq]
  · simp only [hi, ite_false, Term.subst]
    obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
    rw [Nat.add_assoc, ups_at, Nat.add_comm j, h]
    simp [Term.shift, Nat.add_comm]

theorem shift_ups {t : Term} {k : Nat} {δ : Nat → Term} : (t.shift k 0).subst (upn k δ) = (t.subst δ).shift k 0 := by
  rw [shift0_subst, subst_shift]
  exact subst_congr fun i => by rw [Nat.add_comm, ups_at]

/-- The text `t` of a container at its levels and arguments. -/
def atArgs (ls : List Level) (δ : Nat → Term) (k : Nat) (t : Term) : Term := (t.instL ls).subst (upn k δ)

theorem atArgs_apps {k : Nat} {f : Term} {as : List Term} : atArgs ls δ k (apps f as) = apps (atArgs ls δ k f) (as.map (atArgs ls δ k)) := by
  simp only [atArgs, instL_apps, subst_apps, List.map_map]; rfl

theorem HStep.atArgs {t u : Term} (h : HStep Φ t u) (k : Nat) : HStep Φ (atArgs ls δ k t) (atArgs ls δ k u) := (h.instL ls).subst _

theorem Leads.reads {k : Nat} {t : Term} {r' r} (h : Leads Φ ns m k t r') (e : r' = some r) : r.2.1 < m ∧ t.hasVar (k + (m - 1 - r.2.1)) = true := by
  induction h generalizing r with
  | free => cases e
  | type hj =>
    cases e
    refine ⟨hj, ?_⟩
    have : ∀ {as : List Term} {f : Term} {i : Nat}, f.hasVar i = true → (apps f as).hasVar i = true := by
      intro as; induction as with
      | nil => exact fun h => h
      | cons a as ih => exact fun h => ih (f := .app _ a) (by simp [Term.hasVar, h])
    exact this (by simp [Term.hasVar])
  | pi _ ih =>
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    grind [hasVar]
  | step h _ ih => exact ⟨(ih e).1, h.hasVar (ih e).2⟩

/-- The two fields lead to the same place, up to the spelling of levels. -/
structure Same (ls : List Level) (δ σ₀ σ : Nat → Term) (m₀ m k : Nat) (r₀ r : Tele × Nat × List Term) : Prop where
  lt₀ : r₀.2.1 < m₀
  lt : r.2.1 < m
  type : atArgs ls δ 0 (σ₀ (m₀ - 1 - r₀.2.1)) ≈L σ (m - 1 - r.2.1)
  tele : Pts EqUpToLevels (r₀.1.mapIdx fun i => atArgs ls δ (k + i)) r.1
  args : Pts EqUpToLevels (r₀.2.2.map (atArgs ls δ (k + r₀.1.length))) r.2.2

/-- Below `d` binders a text of the container without `ns` becomes, at its arguments, one that contains what stands for the variable `i`. -/
def Hidden (ns : List Name) (ls : List Level) (δ σ : Nat → Term) (i : Nat) : Prop :=
  ∃ (d : Nat) (w u : Term), NoConst ns w ∧ atArgs ls δ d w ≈L u.subst (upn d σ) ∧ u.hasVar (d + i) = true

theorem Shuts.stuck (h : Shuts Φ ar m σ) {i k : Nat} (hi : i < m) {is : List Term} :
    ∃ S vs as, (apps (.var (k + i)) (is.map (·.shift m k))).subst (upn k σ) = apps (.const S vs) (as ++ is) ∧ (σ i).shift k 0 = apps (.const S vs) as ∧ as.length = ar S ∧ NoDef Φ S := by
  obtain ⟨S, vs, as, h1, h2, h3⟩ := h.type i hi
  refine ⟨S, vs, as.map (·.shift k 0), ?_, by rw [h1, shift_apps]; rfl, by simpa using h2, h3⟩
  rw [subst_apps, List.map_map]
  have : is.map ((fun x => x.subst (upn k σ)) ∘ fun x => x.shift m k) = is := (List.map_congr_left fun a _ => shift_close h.rest).trans (List.map_id' _)
  rw [this, Term.subst, ups_at, h1, shift_apps, apps_append]; rfl

theorem sim (h₀ : Shuts Φ ar m₀ σ₀) (h : Shuts Φ ar m σ) {k : Nat} {t₀ : Term} {r₀} (l₀ : Leads Φ ns m₀ k t₀ r₀) :
    ∀ {t : Term} {r' r}, Leads Φ ns' m k t r' → r' = some r → atArgs ls δ k (t₀.subst (upn k σ₀)) ≈L t.subst (upn k σ) →
      (∃ x, r₀ = some x ∧ Same ls δ σ₀ σ m₀ m k x r) ∨ Hidden ns ls δ σ (m - 1 - r.2.1) := by
  induction l₀ with
  | @free k w hw =>
    intro t r' r l e q
    rw [shift_close h₀.rest] at q
    exact .inr ⟨k, w, t, hw, q, (l.reads e).2⟩
  | @type k j₀ is₀ hj₀ =>
    intro t r' r l e q
    have hstuck : ∃ S vs as, atArgs ls δ k ((apps (.var (k + (m₀ - 1 - j₀))) (is₀.map (·.shift m₀ k))).subst (upn k σ₀)) = apps (.const S vs) (as ++ is₀.map (atArgs ls δ k)) ∧
        (atArgs ls δ 0 (σ₀ (m₀ - 1 - j₀))).shift k 0 = apps (.const S vs) as ∧ as.length = ar S ∧ NoDef Φ S := by
      obtain ⟨S, vs, as, h1, h2, h3, h4⟩ := h₀.stuck (k := k) (is := is₀) (show m₀ - 1 - j₀ < m₀ by omega)
      refine ⟨S, vs.map (·.inst ls), as.map (atArgs ls δ k), by rw [h1, atArgs_apps, List.map_append]; rfl, ?_, by simpa using h3, h4⟩
      have := congrArg (atArgs ls δ k) h2
      rw [atArgs_apps, atArgs, instL_shift, shift_ups] at this
      rw [atArgs, upn_zero, this]; rfl
    obtain ⟨S, vs, as, e1, e2, e3, e4⟩ := hstuck
    rw [e1] at q
    cases l with
    | free => cases e
    | @type _ j is hj =>
      cases e
      obtain ⟨S', vs', as', h1, h2, h3, h4⟩ := h.stuck (k := k) (is := is) (show m - 1 - j < m by omega)
      rw [h1] at q
      obtain ⟨rfl, q1, q2⟩ := eqL_consts q
      obtain ⟨q3, q4⟩ := q2.split (e3.trans h3.symm)
      refine .inl ⟨_, rfl, hj₀, hj, ?_, ⟨rfl, nofun⟩, by simpa using q4⟩
      exact (eqL_shift_iff (m := k) (k := 0)).1 (by rw [e2, h2]; exact eqL_apps q3 ⟨rfl, q1⟩)
    | pi => exact (const_not_pi q).elim
    | step hs _ =>
      obtain ⟨vs', as', h1, -, -⟩ := eqL_const_inv q
      have := hs.subst (upn k σ)
      rw [h1] at this
      exact (no_step e4 this).elim
  | @pi k A b r₁ l₁ ih =>
    intro t r' r l e q
    have q : Term.pi (atArgs ls δ k ((A.shift m₀ k).subst (upn k σ₀))) (atArgs ls δ (k + 1) (b.subst (upn (k + 1) σ₀))) ≈L t.subst (upn k σ) := by
      have q := q
      simp only [atArgs, Term.subst, Term.instL, ← upn_add_one] at q ⊢
      exact q
    rw [shift_close h₀.rest] at q
    cases l with
    | free => cases e
    | type hj =>
      obtain ⟨S', vs', as', h1, -⟩ := h.stuck (k := k) (show m - 1 - _ < m by omega)
      rw [h1] at q
      exact (const_not_pi (eqL_symm q)).elim
    | @pi _ A' b' r₂ l₂ =>
      obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      have q : atArgs ls δ k A ≈L (A'.shift m k).subst (upn k σ) ∧ atArgs ls δ (k + 1) (b.subst (upn (k + 1) σ₀)) ≈L b'.subst (upn (k + 1) σ) := by
        rw [upn_add_one (σ := σ)]; exact q
      rw [shift_close h.rest] at q
      refine (ih l₂ rfl q.2).imp (fun ⟨y, h1, h2⟩ => ⟨(A :: y.1, y.2), by rw [h1]; rfl, h2.lt₀, h2.lt, h2.type, ?_, ?_⟩) id
      · refine ⟨by simpa using h2.tele.1, fun i a b ha hb => ?_⟩
        cases i with
        | zero => simp at ha hb; subst ha; subst hb; exact q.1
        | succ i =>
          refine h2.tele.2 i a b ?_ (by simpa using hb)
          simpa [Nat.add_assoc, Nat.add_comm 1] using ha
      · have := h2.args
        rwa [Nat.add_assoc, Nat.add_comm 1] at this
    | step hs _ =>
      have := hs.subst (upn k σ)
      generalize t.subst (upn k σ) = T at this q
      cases T with
      | pi => cases this
      | _ => exact q.elim
  | @step k t₀ u₀ r₁ hs l₁ ih =>
    intro t r' r l e q
    have s := (hs.subst (upn k σ₀)).atArgs (ls := ls) (δ := δ) k
    cases l with
    | free => cases e
    | type hj =>
      obtain ⟨S', vs', as', h1, -, -, h4⟩ := h.stuck (k := k) (show m - 1 - _ < m by omega)
      rw [h1] at q
      obtain ⟨_, _, h5, -⟩ := eqL_const_inv (eqL_symm q)
      rw [h5] at s
      exact (no_step h4 s).elim
    | pi =>
      generalize atArgs ls δ k (t₀.subst (upn k σ₀)) = T at s q
      cases T with
      | pi => cases s
      | _ => exact q.elim
    | step hs' l' => exact ih l' e (s.det q (hs'.subst _))

/-! ### A type of the container's block at its arguments is not hidden -/

/-- `x`, under `d` binders, is a part of `t`, up to the spelling of levels. -/
def OccL (x : Term) (d : Nat) (t : Term) : Prop := t ≈L x.shift d 0 ∨ match t with
  | .app f a => OccL x d f ∨ OccL x d a
  | .lam A b | .pi A b => OccL x d A ∨ OccL x (d + 1) b
  | .letE A v b => OccL x d A ∨ OccL x d v ∨ OccL x (d + 1) b
  | .proj _ _ e => OccL x d e
  | _ => False

theorem OccL.here {x : Term} {d : Nat} {t : Term} (h : t ≈L x.shift d 0) : OccL x d t := by unfold OccL; exact .inl h

theorem OccL.eqL {x t : Term} : ∀ {d : Nat} {u : Term}, OccL x d t → t ≈L u → OccL x d u := by
  induction t <;> intro d u h e <;> cases u <;> first | exact e.elim | refine Or.imp (eqL_trans (eqL_symm e)) ?_ h
  case app.app h1 h2 _ _ => exact Or.imp (h1 · e.1) (h2 · e.2)
  case lam.lam h1 h2 _ _ => exact Or.imp (h1 · e.1) (h2 · e.2)
  case pi.pi h1 h2 _ _ => exact Or.imp (h1 · e.1) (h2 · e.2)
  case letE.letE h1 h2 h3 _ _ _ => exact Or.imp (h1 · e.1) (Or.imp (h2 · e.2.1) (h3 · e.2.2))
  case proj.proj h1 _ _ _ => exact (h1 · e.2.2)
  all_goals exact id

theorem OccL.shift {x : Term} {d : Nat} {t : Term} : ∀ {e : Nat}, OccL x e t → OccL x (e + d) (t.shift d e) := by
  have sh {e : Nat} {t : Term} (h : t ≈L x.shift e 0) : t.shift d e ≈L x.shift (e + d) 0 := by
    have := (eqL_shift_iff (m := d) (k := e)).2 h
    rwa [shift_shift (Nat.zero_le _) (by omega)] at this
  induction t with
  | app _ _ h1 h2 => exact Or.imp sh (Or.imp h1 h2)
  | lam _ _ h1 h2 | pi _ _ h1 h2 => exact Or.imp sh (Or.imp h1 (Nat.add_right_comm .. ▸ h2 ·))
  | letE _ _ _ h1 h2 h3 => exact Or.imp sh (Or.imp h1 (Or.imp h2 (Nat.add_right_comm .. ▸ h3 ·)))
  | proj _ _ _ h1 => exact Or.imp sh h1
  | _ => exact fun h => .here (sh (Or.resolve_right h id))

theorem occ_subst {x : Term} {σ : Nat → Term} {i : Nat} (hx : OccL x 0 (σ i)) : ∀ {t : Term} {d : Nat}, t.hasVar (d + i) = true → OccL x d (t.subst (upn d σ)) := by
  intro t
  induction t with
  | var j =>
    intro d h
    simp only [Term.hasVar, beq_iff_eq] at h
    subst h
    rw [Term.subst, ups_at]
    simpa using hx.shift (d := d)
  | sort | const | lit => intro d h; cases h
  | app _ _ h1 h2 => intro d h; exact .inr ((Bool.or_eq_true _ _ ▸ h).imp h1 h2)
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro d h; exact .inr ((Bool.or_eq_true _ _ ▸ h).imp h1 fun h => by rw [← upn_add_one]; exact h2 (Nat.add_right_comm .. ▸ h))
  | letE _ _ _ h1 h2 h3 =>
    intro d h; simp only [Term.hasVar, Bool.or_eq_true, or_assoc] at h
    exact .inr (h.imp h1 (Or.imp h2 fun h => by rw [← upn_add_one]; exact h3 (Nat.add_right_comm .. ▸ h)))
  | proj _ _ _ h1 => exact fun h => .inr (h1 h)

theorem OccL.unshift {x : Term} {d : Nat} {t : Term} : ∀ {e : Nat}, OccL x (e + d) (t.shift d e) → OccL x e t := by
  have sh {t : Term} {e : Nat} (h : t.shift d e ≈L x.shift (e + d) 0) : t ≈L x.shift e 0 := by
    refine (eqL_shift_iff (m := d) (k := e)).1 ?_
    rwa [shift_shift (Nat.zero_le _) (by omega)]
  induction t with
  | var i =>
    refine fun {e} h => .here (sh ?_)
    simp only [Term.shift] at h ⊢
    by_cases hi : i < e <;> simp only [hi, ite_true, ite_false] at h ⊢ <;> exact Or.resolve_right (b := False) h id
  | app _ _ h1 h2 => exact Or.imp sh (Or.imp h1 h2)
  | lam _ _ h1 h2 | pi _ _ h1 h2 => exact Or.imp sh (Or.imp h1 fun h => h2 (Nat.add_right_comm .. ▸ h))
  | letE _ _ _ h1 h2 h3 => exact Or.imp sh (Or.imp h1 (Or.imp h2 fun h => h3 (Nat.add_right_comm .. ▸ h)))
  | proj _ _ _ h1 => exact Or.imp sh h1
  | _ => exact Or.imp sh id

theorem tsize_eqL {t : Term} : ∀ {u : Term}, t ≈L u → tsize t = tsize u := by
  induction t with
  | var | lit | sort | const => intro u h; cases u <;> first | exact h.elim | rfl
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro u h; cases u <;> first | exact h.elim | exact congrArg (· + 1) (by rw [h1 h.1, h2 h.2])
  | letE _ _ _ h1 h2 h3 => intro u h; cases u <;> first | exact h.elim | exact congrArg (· + 1) (by rw [h1 h.1, h2 h.2.1, h3 h.2.2])
  | proj _ _ _ h1 => intro u h; cases u <;> first | exact h.elim | exact congrArg (· + 1) (h1 h.2.2)

theorem OccL.size {x t : Term} : ∀ {d : Nat}, OccL x d t → tsize x ≤ tsize t := by
  have base {d : Nat} {t : Term} (h : t ≈L x.shift d 0) : tsize x ≤ tsize t := by rw [tsize_eqL h, tsize_shift]
  induction t with
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro d h; rcases h with h | h | h <;> [exact base h; have := h1 h; have := h2 h] <;> simp only [tsize] <;> omega
  | letE _ _ _ h1 h2 h3 =>
    intro d h; rcases h with h | h | h | h <;> [exact base h; have := h1 h; have := h2 h; have := h3 h] <;> simp only [tsize] <;> omega
  | proj _ _ _ h1 => intro d h; rcases h with h | h <;> [exact base h; have := h1 h] <;> simp only [tsize] <;> omega
  | _ => exact fun h => base (Or.resolve_right h id)

/-- A type of the container's block at `ls` and `Ds` inside a text at these arguments comes from one of the arguments. -/
theorem occ_args {n : Name} {us : List Level} (hn : n ∈ ns) {Ds : List Term} : ∀ {w : Term} {d : Nat}, NoConst ns w →
    OccL (apps (.const n us) Ds) d (w.subst (upn d δ)) → ∃ i, OccL (apps (.const n us) Ds) 0 (δ i) ∨ ∃ l ≤ Ds.length, δ i ≈L apps (.const n us) (Ds.take l) := by
  have head {d : Nat} : ∀ {w : Term} {as : List Term}, NoConst ns w → w.subst (upn d δ) ≈L (apps (.const n us) as).shift d 0 →
      ∃ i, ∃ l ≤ as.length, δ i ≈L apps (.const n us) (as.take l) := by
    intro w
    induction w with
    | var i =>
      intro as _ h
      by_cases hi : i < d
      · rw [shift_apps] at h
        obtain ⟨_, _, h1, -⟩ := eqL_const_inv (eqL_symm h)
        have := congrArg Term.spine h1
        simp [upn_eq, hi, Term.subst, spine_apps, Term.spine] at this
      · obtain ⟨j, rfl⟩ : ∃ j, i = d + j := ⟨i - d, by omega⟩
        rw [Term.subst, ups_at] at h
        exact ⟨j, as.length, Nat.le_refl _, by rw [List.take_length]; exact eqL_shift_iff.1 h⟩
    | const c vs =>
      intro as hw h
      rw [shift_apps] at h
      obtain ⟨_, _, h1, -⟩ := eqL_const_inv (eqL_symm h)
      have h2 := term_apps (as := ([])) (show apps (.const c vs) ([]) = _ from h1)
      exact (hw (h2.1 ▸ hn)).elim
    | app f a ih _ =>
      intro as hw h
      induction as using List.reverseRecOn with
      | nil => exact h.elim
      | append_singleton as x _ =>
        rw [apps_append] at h
        have h : f.subst (upn d δ) ≈L (apps (.const n us) as).shift d 0 ∧ _ := h
        obtain ⟨i, l, h1, h2⟩ := ih hw.1 h.1
        exact ⟨i, l, by simp; omega, by rwa [List.take_append_of_le_length h1]⟩
    | _ =>
      intro as _ h
      rw [shift_apps] at h
      obtain ⟨_, _, h1, -⟩ := eqL_const_inv (eqL_symm h)
      have := congrArg Term.spine h1
      simp [Term.subst, spine_apps, Term.spine] at this
  have here {w : Term} {d : Nat} (hw : NoConst ns w) (h : w.subst (upn d δ) ≈L (apps (.const n us) Ds).shift d 0) :
      ∃ i, OccL (apps (.const n us) Ds) 0 (δ i) ∨ ∃ l ≤ Ds.length, δ i ≈L apps (.const n us) (Ds.take l) :=
    have ⟨i, h⟩ := head hw h; ⟨i, .inr h⟩
  intro w
  induction w with
  | var i =>
    intro d hw h
    by_cases hi : i < d
    · refine here (w := .var i) (d := d) hw ?_
      rw [Term.subst, upn_eq, ite_eq_left hi] at h ⊢
      exact Or.resolve_right (b := False) h id
    · obtain ⟨j, rfl⟩ : ∃ j, i = d + j := ⟨i - d, by omega⟩
      grind [subst, ups_at, OccL.unshift]
  | sort | const | lit => exact fun hw h => here hw (Or.resolve_right h id)
  | app _ _ h1 h2 => exact fun hw h => Or.elim h (here hw) (Or.elim · (h1 hw.1) (h2 hw.2))
  | lam _ _ h1 h2 | pi _ _ h1 h2 => exact fun hw h => Or.elim h (here hw) (Or.elim · (h1 hw.1) fun h => h2 hw.2 (by rw [upn_add_one]; exact h))
  | letE _ _ _ h1 h2 h3 =>
    exact fun hw h => Or.elim h (here hw) (Or.elim · (h1 hw.1) (Or.elim · (h2 hw.2.1) fun h => h3 hw.2.2 (by rw [upn_add_one]; exact h)))
  | proj _ _ _ h1 => exact fun hw h => Or.elim h (here hw) (h1 hw.2)

/-- The container at the levels `ls` is not among its own arguments beyond the place where it ends. -/
def NotSelf (ns : List Name) (ls : List Level) (Ds : List Term) : Prop :=
  ∀ n ∈ ns, ∀ (j l : Nat) u, l ≤ j → Ds[j]? = some u → ¬ u ≈L apps (.const n ls) (Ds.take l)

/-- What stands for `i` contains no type of the container's block at these arguments, if it is hidden. -/
theorem not_hidden {Ds : List Term} {us : List Level} (hN : NotSelf ns us Ds) {n : Name} (hn : n ∈ ns) {i : Nat} (hi : OccL (apps (.const n us) Ds) 0 (σ i)) :
    ¬ Hidden ns ls (pushes .var Ds) σ i := fun ⟨d, w, u, h1, h2, h3⟩ => by
  have h4 := (occ_subst hi h3).eqL (eqL_symm h2)
  obtain ⟨j, h5⟩ := occ_args hn (all_instL.2 h1) h4
  cases h6 : Ds.reverse[j]? with
  | none =>
    simp only [pushes_get, h6, Option.getD_none] at h5
    have key {as : List Term} : ¬ Term.var (j - Ds.length) ≈L apps (.const n us) as := fun h => by
      obtain ⟨_, _, h7, -⟩ := eqL_const_inv (eqL_symm h)
      have := congrArg Term.spine h7
      simp [spine_apps, Term.spine] at this
    rcases h5 with h5 | ⟨l, -, h5⟩
    · exact key (Term.shift_zero (t := apps (.const n us) Ds) ▸ Or.resolve_right h5 id)
    · exact key h5
  | some x =>
    simp only [pushes_get, h6, Option.getD_some] at h5
    obtain ⟨p, h7⟩ := List.getElem?_of_mem (List.mem_reverse.1 (List.mem_of_getElem? h6))
    have big {l : List Term} (h : x ∈ l) : tsize x < tsize (apps (.const n us) l) := tsize_apps.2 _ h
    rcases h5 with h5 | ⟨l, -, h5⟩
    · have := h5.size
      grind
    · rcases Nat.lt_or_ge p l with h8 | h8
      · have := big (l := Ds.take l) (List.mem_of_getElem? (i := p) (by rw [List.getElem?_take, ite_eq_left h8]; exact h7))
        grind [tsize_eqL]
      · exact hN n hn p l x h8 h7 h5

end Soulgem.Conn
