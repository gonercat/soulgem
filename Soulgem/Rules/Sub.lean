module

public import Soulgem.Rules.LeanRules

/-! Composition of substitutions. -/

@[expose] public section

set_option autoImplicit false

universe u v

namespace LeanRules.Term

theorem shift_zero {t : Term} {k : Nat} : t.shift 0 k = t := by
  induction t generalizing k <;> simp_all [shift]

theorem subst_congr {t : Term} {σ τ : Nat → Term} (h : ∀ i, σ i = τ i) : t.subst σ = t.subst τ := by
  rw [show σ = τ from funext h]

theorem shift_eq_subst {t : Term} {m k : Nat} : t.shift m k = t.subst fun i => if i < k then var i else var (i + m) := by
  have up {k : Nat} : (up fun i => if i < k then var i else var (i + m)) = fun i => if i < k + 1 then var i else var (i + m) := by
    funext i; cases i <;> grind [Term.up, shift]
  induction t generalizing k <;> simp_all [shift, subst]

theorem shift_subst {t : Term} {m k : Nat} {τ : Nat → Term} :
    (t.shift m k).subst τ = t.subst fun i => if i < k then τ i else τ (i + m) := by
  have up {k : Nat} {τ : Nat → Term} : (up fun i => if i < k then τ i else τ (i + m)) = fun i => if i < k + 1 then Term.up τ i else Term.up τ (i + m) := by
    funext i; cases i <;> grind [Term.up, shift]
  induction t generalizing k τ with
  | var => simp only [shift, subst]; split <;> rfl
  | _ => simp_all [shift, subst]

theorem shift0_subst {t : Term} {m : Nat} {τ : Nat → Term} : (t.shift m 0).subst τ = t.subst fun i => τ (i + m) := by
  simp [shift_subst]

theorem shift_shift {t : Term} {m n k c : Nat} (hc : k ≤ c) (hc' : c ≤ k + m) : (t.shift m k).shift n c = t.shift (m + n) k := by
  grind [shift_eq_subst, shift_subst]

theorem subst_shift {t : Term} {m k : Nat} {σ : Nat → Term} : (t.subst σ).shift m k = t.subst fun i => (σ i).shift m k := by
  have up {k : Nat} {σ : Nat → Term} : (fun i => (up σ i).shift m (k + 1)) = up fun i => (σ i).shift m k := by
    funext i
    cases i <;> grind [up, shift, shift_eq_subst, shift_subst]
  induction t generalizing k σ <;> simp_all [shift, subst]

theorem subst_subst {t : Term} {σ τ : Nat → Term} : (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  have up {σ τ : Nat → Term} : (fun i => (up σ i).subst (up τ)) = up fun i => (σ i).subst τ := by
    funext i; cases i <;> simp [Term.up, shift0_subst, subst_shift, subst]
  induction t generalizing σ τ <;> simp_all [subst]

theorem subst_var {t : Term} : t.subst var = t := by
  have := shift_eq_subst (t := t) (m := 0) (k := 0)
  simpa [shift_zero] using this.symm

theorem shift_inj {t s : Term} {m k : Nat} (h : t.shift m k = s.shift m k) : t = s := by
  have h1 {t : Term} : (t.shift m k).subst (fun i => if i < k then var i else var (i - m)) = t := by
    rw [shift_subst]
    refine (subst_congr fun i => ?_).trans subst_var
    grind
  rw [← h1 (t := t), h, h1]

theorem instL_shift {t : Term} {m k : Nat} {ls : List Level} : (t.shift m k).instL ls = (t.instL ls).shift m k := by
  induction t generalizing k with
  | var i => simp only [shift, instL]; split <;> rfl
  | _ => simp_all only [shift, instL]

theorem instL_subst {t : Term} {σ : Nat → Term} {ls : List Level} :
    (t.subst σ).instL ls = (t.instL ls).subst fun i => (σ i).instL ls := by
  have up {σ : Nat → Term} : (fun i => (up σ i).instL ls) = up fun i => (σ i).instL ls := by
    funext i; cases i <;> simp [Term.up, instL_shift, instL]
  induction t generalizing σ <;> simp_all [instL, subst]

theorem subst_apps {σ : Nat → Term} : ∀ {as : List Term} {f : Term}, (f.apps as).subst σ = (f.subst σ).apps (as.map (·.subst σ))
  | [], _ => rfl
  | _ :: as, _ => subst_apps (as := as)

theorem instL_apps {f : Term} {as : List Term} {ls : List Level} : (f.apps as).instL ls = (f.instL ls).apps (as.map (·.instL ls)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem shift_apps {f : Term} {as : List Term} {m k : Nat} : (f.apps as).shift m k = (f.shift m k).apps (as.map (·.shift m k)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem subst_agree {t : Term} : ∀ {σ τ : Nat → Term}, (∀ i, t.hasVar i → σ i = τ i) → t.subst σ = t.subst τ := by
  have up {b : Term} {σ τ : Nat → Term} (h : ∀ i, b.hasVar (i + 1) → σ i = τ i) : ∀ i, b.hasVar i → Term.up σ i = Term.up τ i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact congrArg (·.shift 1 0) (h i hi)
  induction t <;> intro σ τ h <;> simp only [hasVar, Bool.or_eq_true] at h <;> grind [subst]

theorem spine_apps {f : Term} {as : List Term} : (f.apps as).spine = (f.spine.1, f.spine.2 ++ as) := by
  induction as generalizing f with
  | nil => simp [apps]
  | cons a as ih => exact ih.trans (by simp [spine])

theorem eqUp_refl {t : Term} : t.EqUpToLevels t := by
  induction t <;> simp_all [EqUpToLevels, LevelsEquiv]

/-- `x` put in front of `ρ`. -/
def push {α : Type u} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i + 1 => ρ i

/-- `σ` under `n` binders. -/
def upn : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | n + 1, σ => up (upn n σ)

theorem upn_zero {σ : Nat → Term} : upn 0 σ = σ := rfl
theorem upn_add_one {n : Nat} {σ : Nat → Term} : upn (n + 1) σ = up (upn n σ) := rfl

theorem up_upn {n : Nat} {σ : Nat → Term} : upn n (up σ) = upn (n + 1) σ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upn, ih]

theorem upn_succ {k : Nat} {σ : Nat → Term} : upn k (up σ) = up (upn k σ) := up_upn

theorem upn_lt {k i : Nat} : ∀ {σ : Nat → Term}, i < k → upn k σ i = .var i := by
  induction k generalizing i <;> simp_all [upn, up, shift] <;> grind [upn, up, shift]

theorem upn_ge {k i : Nat} {σ : Nat → Term} : upn k σ (i + k) = (σ i).shift k 0 := by
  induction k with
  | zero => simp only [upn, shift_zero, Nat.add_zero]
  | succ k ih =>
    show (upn k σ (i + k)).shift 1 0 = _
    rw [ih, shift_shift (Nat.le_refl _) (Nat.zero_le _)]

theorem upn_eq {n : Nat} {σ : Nat → Term} {i : Nat} : upn n σ i = if i < n then var i else (σ (i - n)).shift n 0 := by
  split
  · next h => exact upn_lt h
  · next h => obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩; rw [upn_ge, Nat.add_sub_cancel]

theorem apps_append {f : Term} {as bs : List Term} : f.apps (as ++ bs) = (f.apps as).apps bs := List.foldl_append
theorem apps_concat {f a : Term} {as : List Term} : f.apps (as ++ [a]) = app (f.apps as) a := apps_append
theorem pis_append {Δ Δ' : Tele} {b : Term} : pis (Δ ++ Δ') b = pis Δ (pis Δ' b) := List.foldr_append
theorem lams_append {Δ Δ' : Tele} {b : Term} : lams (Δ ++ Δ') b = lams Δ (lams Δ' b) := List.foldr_append

theorem instL_pis {b : Term} {ls : List Level} : ∀ {Δ : Tele}, (pis Δ b).instL ls = pis (Δ.map (·.instL ls)) (b.instL ls)
  | [] => rfl
  | A :: _ => congrArg (pi (A.instL ls)) instL_pis

theorem instL_lams {b : Term} {ls : List Level} : ∀ {Δ : Tele}, (lams Δ b).instL ls = lams (Δ.map (·.instL ls)) (b.instL ls)
  | [] => rfl
  | A :: _ => congrArg (lam (A.instL ls)) instL_lams

theorem pis_shift {m : Nat} {B : Term} : ∀ {Δ : Tele} {k : Nat}, (pis Δ B).shift m k = pis (Δ.shift m k) (B.shift m (k + Δ.length))
  | [], _ => rfl
  | A :: Δ, k => (congrArg (pi _) (pis_shift (Δ := Δ) (k := k + 1))).trans (by simp [Tele.shift, pis, Nat.add_assoc, Nat.add_comm 1])

theorem shift_length {Δ : Tele} {m k : Nat} : (Δ.shift m k).length = Δ.length := by simp [Tele.shift]

theorem vars_shift {n m s k : Nat} (h : k ≤ m) : (vars n m).map (·.shift s k) = vars n (m + s) := by
  simp only [vars, List.map_map]
  exact List.map_congr_left fun i _ => by simp [shift, show ¬ i + m < k by omega, Nat.add_assoc]

/-! ### Telescopes and applications determine their parts -/

section
variable {d : Term → Term → Term} (hd : ∀ {a b a' b'}, d a b = d a' b' → a = a' ∧ b = b') {X Y : Term}
include hd

theorem foldr_inj : ∀ {Δ Θ : Tele}, Δ.length = Θ.length → Δ.foldr d X = Θ.foldr d Y → Δ = Θ ∧ X = Y
  | [], [], _, h => ⟨rfl, h⟩
  | A :: Δ, B :: Θ, hl, h => have ⟨h1, h2⟩ := hd h; have ⟨h3, h4⟩ := foldr_inj (Nat.succ.inj hl) h2; ⟨by rw [h1, h3], h4⟩

theorem foldr_inj_of_ne (hX : ∀ a b, X ≠ d a b) (hY : ∀ a b, Y ≠ d a b) : ∀ {Δ Θ : Tele}, Δ.foldr d X = Θ.foldr d Y → Δ = Θ ∧ X = Y
  | [], [], h => ⟨rfl, h⟩
  | [], _ :: _, h => absurd h (hX _ _)
  | _ :: _, [], h => absurd h.symm (hY _ _)
  | A :: Δ, B :: Θ, h => have ⟨h1, h2⟩ := hd h; have ⟨h3, h4⟩ := foldr_inj_of_ne hX hY h2; ⟨by rw [h1, h3], h4⟩
end

section
variable {Δ Θ : Tele} {X Y : Term}

theorem pis_inj (h : Δ.length = Θ.length) : pis Δ X = pis Θ Y → Δ = Θ ∧ X = Y := foldr_inj (d := .pi) Term.pi.inj h
theorem pis_inj_of_ne (hX : ∀ A b, X ≠ .pi A b) (hY : ∀ A b, Y ≠ .pi A b) (h : pis Δ X = pis Θ Y) : Δ = Θ ∧ X = Y := foldr_inj_of_ne (d := .pi) Term.pi.inj hX hY h
theorem pis_sort_inj {l l' : Level} (h : pis Δ (.sort l) = pis Θ (.sort l')) : Δ = Θ ∧ l = l' := (pis_inj_of_ne (by simp) (by simp) h).imp_right Term.sort.inj
theorem lams_inj (h : Δ.length = Θ.length) : lams Δ X = lams Θ Y → Δ = Θ ∧ X = Y := foldr_inj (d := .lam) Term.lam.inj h
theorem lams_inj_of_ne (hX : ∀ A b, X ≠ .lam A b) (hY : ∀ A b, Y ≠ .lam A b) (h : lams Δ X = lams Θ Y) : Δ = Θ ∧ X = Y := foldr_inj_of_ne (d := .lam) Term.lam.inj hX hY h
end

theorem apps_inj : ∀ {as bs : List Term} {f g : Term}, as.length = bs.length → f.apps as = g.apps bs → f = g ∧ as = bs
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | _ :: as, _ :: bs, _, _, hl, h => have ⟨h1, h2⟩ := apps_inj (as := as) (bs := bs) (Nat.succ.inj hl) h; by cases h1; exact ⟨rfl, h2 ▸ rfl⟩

theorem apps_ne {f X : Term} (h : f ≠ X) (h' : ∀ g a, .app g a ≠ X) : ∀ {as : List Term}, f.apps as ≠ X
  | [] => h
  | _ :: as => apps_ne (as := as) (h' _ _) h'

theorem params_inst {n : Nat} {ls : List Level} (h : ls.length = n) : (Level.params n).map (·.inst ls) = ls := by
  subst h
  refine List.ext_getElem (by simp [Level.params]) fun i h1 h2 => ?_
  simp [Level.params, Level.inst, h2]

theorem vars_instL {n m : Nat} {L : List Level} : (vars n m).map (·.instL L) = vars n m := by simp [vars, Term.instL]

theorem up_eq {σ : Nat → Term} : up σ = push (var 0) fun i => (σ i).shift 1 0 := by funext i; cases i <;> rfl

theorem inst_eq {b a : Term} : b.inst a = b.subst (push a var) := by
  rw [inst, instMany]; refine subst_congr fun i => ?_
  cases i <;> simp [push]

theorem shift_push {A t : Term} {m : Nat} {σ : Nat → Term} : (A.shift (m + 1) 0).subst (push t σ) = (A.shift m 0).subst σ := by
  rw [shift0_subst, shift0_subst]; rfl

theorem shift1_push {A t : Term} {σ : Nat → Term} : (A.shift 1 0).subst (push t σ) = A.subst σ := by rw [shift_push, shift_zero]

theorem up_inst {b a : Term} {σ : Nat → Term} : (b.subst (up σ)).inst a = b.subst (push a σ) := by
  rw [inst_eq, subst_subst]
  refine subst_congr fun i => ?_
  cases i with
  | zero => rfl
  | succ i => exact shift1_push.trans subst_var

theorem inst_sub {b a : Term} {σ : Nat → Term} : (b.inst a).subst σ = b.subst (push (a.subst σ) σ) := by
  rw [inst_eq, subst_subst]; exact subst_congr fun i => by cases i <;> rfl

theorem inst_subst {b a : Term} {σ : Nat → Term} : (b.inst a).subst σ = (b.subst (up σ)).inst (a.subst σ) := inst_sub.trans up_inst.symm

/-- `as` put in front of `σ`, the last one innermost. -/
def pushes {α : Type u} : (Nat → α) → List α → Nat → α
  | σ, [] => σ
  | σ, a :: as => pushes (push a σ) as

theorem pushes_get {α : Type u} {as : List α} : ∀ {σ : Nat → α} {i : Nat}, pushes σ as i = (as.reverse[i]?).getD (σ (i - as.length)) := by
  induction as <;> simp_all [pushes, push] <;> grind [pushes, push]

theorem pushes_append {α : Type u} {as bs : List α} : ∀ {σ : Nat → α}, pushes σ (as ++ bs) = pushes (pushes σ as) bs := by
  induction as with
  | nil => exact rfl
  | cons a as ih => exact ih

theorem pushes_concat {α : Type u} {as : List α} {a : α} {σ : Nat → α} : pushes σ (as ++ [a]) = push a (pushes σ as) := by rw [pushes_append]; rfl

theorem pushes_map {α : Type u} {β : Type v} {as : List α} {f : α → β} : ∀ {σ : Nat → α}, (fun i => f (pushes σ as i)) = pushes (fun i => f (σ i)) (as.map f) := by
  induction as with
  | nil => exact rfl
  | cons a as ih =>
    intro σ
    refine ih.trans ?_
    rw [List.map_cons, pushes]; congr 1; funext i; cases i <;> rfl

theorem pushes_add {α : Type u} {as : List α} : ∀ {σ : Nat → α} {i : Nat}, pushes σ as (i + as.length) = σ i := by
  induction as with
  | nil => exact rfl
  | cons b as ih =>
    intro σ i
    have := ih (σ := push b σ) (i := i + 1)
    rw [List.length_cons, show i + (as.length + 1) = i + 1 + as.length by omega]; exact this

theorem pushes_drop {α : Type u} {σ : Nat → α} {as : List α} {i j : Nat} (h : j ≤ as.length) : pushes σ as (i + (as.length - j)) = pushes σ (as.take j) i := by
  have := pushes_add (σ := pushes σ (as.take j)) (as := as.drop j) (i := i)
  rwa [← pushes_append, List.take_append_drop, List.length_drop] at this

theorem pushes_at {α : Type u} {σ : Nat → α} {as : List α} {j : Nat} {a : α} (h : as[j]? = some a) : pushes σ as (as.length - 1 - j) = a := by
  grind [pushes_get]

theorem pushes_getElem {α : Type u} {σ : Nat → α} {as : List α} {i : Nat} (h : i < as.length) : pushes σ as (as.length - 1 - i) = as[i] := pushes_at (List.getElem?_eq_getElem h)

theorem range_pushes {α : Type u} {σ : Nat → α} {as : List α} : (List.range as.length).reverse.map (pushes σ as) = as := by
  refine List.ext_getElem? fun i => ?_
  grind [pushes_at]

theorem pushes_base {α : Type u} {σ σ' : Nat → α} {as : List α} {i : Nat} (h : i < as.length) : pushes σ as i = pushes σ' as i := by
  rw [pushes_get, pushes_get, List.getElem?_eq_getElem (by simpa using h)]; rfl

theorem shift_up {t : Term} {σ : Nat → Term} : (t.shift 1 0).subst (up σ) = (t.subst σ).shift 1 0 := by
  rw [shift0_subst, subst_shift]; rfl

/-! ### Lists of variables, composition and telescopes -/

/-- Renaming by adding `k`. -/
def wk (k : Nat) : Nat → Term := fun i => .var (i + k)

/-- The `k` innermost values of a substitution, outermost first. -/
def lst (τ : Nat → Term) (k : Nat) : List Term := (List.range k).reverse.map τ

theorem vars_length {n m : Nat} : (vars n m).length = n := by simp [vars]

theorem vars_get {n m i : Nat} (h : i < n) : (vars n m)[i]? = some (.var (n - 1 - i + m)) := by
  grind [vars]

theorem vars_rev {n m i : Nat} (h : i < n) : (vars n m).reverse[i]? = some (.var (i + m)) := by
  grind [vars]

theorem vars_succ {n m : Nat} : vars (n + 1) m = vars n (m + 1) ++ [.var m] := by
  simp only [vars, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.map_reverse, List.map_map, Nat.zero_add]
  congr 2; exact List.map_congr_left fun i _ => by simp only [Function.comp]; congr 1; omega

/-- The variables of an environment, as arguments. -/
theorem vars_pushes {σ : Nat → Term} {as : List Term} : (vars as.length 0).map (·.subst (pushes σ as)) = as := (List.map_map ..).trans range_pushes

theorem lst_pushes {σ : Nat → Term} {as : List Term} : lst (pushes σ as) as.length = as := range_pushes

theorem lst_succ {τ : Nat → Term} {k : Nat} : lst τ (k + 1) = τ k :: lst τ k := by simp [lst, List.range_succ]

theorem pushes_lst {k : Nat} : ∀ {τ : Nat → Term}, pushes (fun i => τ (i + k)) (lst τ k) = τ := by
  induction k with
  | zero => intro τ; rfl
  | succ k ih =>
    intro τ
    rw [lst_succ]
    show pushes (push _ _) _ = _
    rw [show push (τ k) (fun i => τ (i + (k + 1))) = fun i => τ (i + k) from funext fun i => by cases i with
      | zero => simp [push]
      | succ i => simp only [push]; congr 1; omega, ih]

/-- Composition: first `σ`, then `τ`. -/
def cmp (σ τ : Nat → Term) : Nat → Term := fun i => (σ i).subst τ

theorem vars_eq {k m : Nat} : vars k m = lst (wk m) k := rfl

theorem shift_wk {t : Term} {k : Nat} : t.shift k 0 = t.subst (wk k) := by rw [shift_eq_subst]; rfl

theorem subst_cmp {t : Term} {σ τ : Nat → Term} : (t.subst σ).subst τ = t.subst (cmp σ τ) := subst_subst

/-- A substitution under `k` binders is determined by its values. -/
theorem upn_ext {k : Nat} {σ τ : Nat → Term} (h : ∀ i, i < k → τ i = .var i) (h' : ∀ i, τ (i + k) = (σ i).shift k 0) : upn k σ = τ := by
  funext i
  by_cases hi : i < k
  · rw [upn_lt hi, h i hi]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
    rw [upn_ge, h']

theorem shift_upn {t : Term} {m k : Nat} : t.shift m k = t.subst (upn k (wk m)) := by
  rw [shift_eq_subst]
  congr 1
  refine (upn_ext (fun i hi => ite_eq_left hi) fun i => ?_).symm
  grind [wk, shift]

theorem lst_length {τ : Nat → Term} {k : Nat} : (lst τ k).length = k := by simp [lst]

theorem lst_add {τ : Nat → Term} {k m : Nat} : lst τ (k + m) = lst (fun i => τ (i + m)) k ++ lst τ m := by
  induction k with
  | zero => simp [lst]
  | succ k ih => rw [show k + 1 + m = (k + m) + 1 by omega, lst_succ, ih, lst_succ]; rfl

theorem lst_subst {τ σ : Nat → Term} {k : Nat} : (lst τ k).map (·.subst σ) = lst (cmp τ σ) k := by simp only [lst, List.map_map]; rfl

theorem lst_congr {τ σ : Nat → Term} {k : Nat} (h : ∀ i, i < k → τ i = σ i) : lst τ k = lst σ k :=
  List.map_congr_left fun i hi => h i (by simpa using hi)

theorem wk_zero : wk 0 = .var := rfl

theorem cmp_var {σ : Nat → Term} : cmp σ .var = σ := funext fun _ => subst_var

theorem wk_wk {a b : Nat} : cmp (wk a) (wk b) = wk (a + b) := funext fun i => congrArg Term.var (Nat.add_assoc i a b)

theorem upn_wk_ge {k i : Nat} {σ : Nat → Term} : upn k σ (i + k) = (σ i).subst (wk k) := by rw [upn_ge, shift_wk]

theorem wk_upn {k : Nat} {σ : Nat → Term} : cmp (wk k) (upn k σ) = cmp σ (wk k) := funext fun _ => upn_wk_ge

theorem cmp_assoc {ρ σ τ : Nat → Term} : cmp (cmp ρ σ) τ = cmp ρ (cmp σ τ) := funext fun _ => subst_cmp

theorem cmp_upn {k : Nat} {σ τ : Nat → Term} : cmp (upn k σ) (upn k τ) = upn k (cmp σ τ) := by
  refine (upn_ext (fun i hi => ?_) fun i => ?_).symm
  · simp only [cmp, upn_lt hi, Term.subst]
  · simp only [cmp, upn_wk_ge, shift_wk]; rw [subst_cmp, wk_upn, ← subst_cmp]

theorem wk_pushes {as : List Term} {σ : Nat → Term} : cmp (wk as.length) (pushes σ as) = σ := funext fun _ => pushes_add

theorem cmp_push {σ τ : Nat → Term} {a : Term} : cmp (up σ) (push a τ) = push a (cmp σ τ) := funext fun i => by
  cases i with
  | zero => rfl
  | succ i => simp only [cmp, up, shift0_subst]; rfl

theorem push_cmp {σ τ : Nat → Term} {a : Term} : cmp (push a σ) τ = push (a.subst τ) (cmp σ τ) := funext fun i => by cases i <;> rfl

theorem upn_pushes {as : List Term} {ρ σ : Nat → Term} : cmp (upn as.length ρ) (pushes σ as) = pushes (cmp ρ σ) as := by
  funext i
  by_cases hi : i < as.length
  · simp only [cmp, upn_lt hi, Term.subst]; exact pushes_base hi
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + as.length := ⟨i - as.length, by omega⟩
    rw [cmp, upn_wk_ge, subst_cmp, wk_pushes, pushes_add]; rfl

theorem lst_wk {k m : Nat} : (lst .var k).map (·.subst (wk m)) = vars k m := lst_subst

theorem lst_upn {k : Nat} {σ : Nat → Term} : (lst .var k).map (·.subst (upn k σ)) = lst .var k := by
  rw [lst_subst]; exact lst_congr fun i hi => upn_lt hi

theorem pushes_cmp {as : List Term} : ∀ {σ τ : Nat → Term}, cmp (pushes σ as) τ = pushes (cmp σ τ) (as.map (·.subst τ)) := by
  induction as with
  | nil => intros; rfl
  | cons a as ih => intro σ τ; simp only [pushes, List.map_cons, ih, push_cmp]

/-- A telescope under a substitution. -/
def telS (σ : Nat → Term) : Tele → Tele
  | [] => []
  | A :: Δ => A.subst σ :: telS (up σ) Δ

theorem upn_upn {a : Nat} {σ : Nat → Term} : ∀ {p : Nat}, upn p (upn a σ) = upn (a + p) σ
  | 0 => rfl
  | _ + 1 => congrArg up upn_upn

theorem instL_upn {p : Nat} {σ : Nat → Term} {ls : List Level} : (fun i => (upn p σ i).instL ls) = upn p fun i => (σ i).instL ls := by
  funext i; rw [upn_eq, upn_eq]; split
  · rfl
  · rw [instL_shift]

theorem instMany_eq {b : Term} {as : List Term} : b.instMany as = b.subst (pushes .var as) := subst_congr fun _ => pushes_get.symm

theorem telS_length {Δ : Tele} : ∀ {σ : Nat → Term}, (telS σ Δ).length = Δ.length := by
  induction Δ with
  | nil => exact rfl
  | cons A Δ ih => exact congrArg (· + 1) ih

theorem telS_get {Δ : Tele} : ∀ {σ : Nat → Term} {i : Nat}, (telS σ Δ)[i]? = Δ[i]?.map (·.subst (upn i σ)) := by
  induction Δ with
  | nil => intro σ i; rfl
  | cons A Δ ih =>
    intro σ i
    cases i with
    | zero => rfl
    | succ i => simp only [telS, List.getElem?_cons_succ, ih, upn_succ]; rfl

theorem telS_append {Δ Δ' : Tele} : ∀ {σ : Nat → Term}, telS σ (Δ ++ Δ') = telS σ Δ ++ telS (upn Δ.length σ) Δ' := by
  induction Δ with
  | nil => exact rfl
  | cons A Δ ih => intro σ; simp only [List.cons_append, telS, ih, List.length_cons, upn, upn_succ]

theorem telS_telS {Δ : Tele} : ∀ {σ τ : Nat → Term}, telS τ (telS σ Δ) = telS (cmp σ τ) Δ := by
  induction Δ with
  | nil => exact rfl
  | cons A Δ ih =>
    intro σ τ
    simp only [telS, subst_cmp, ih]
    congr 2; funext i; cases i with
    | zero => rfl
    | succ i => exact shift_up

theorem telS_mapIdx {Δ : Tele} {f : Nat → Term → Term} : ∀ {σ : Nat → Term}, (∀ i (A : Term), Δ[i]? = some A → f i A = A.subst (upn i σ)) → Δ.mapIdx f = telS σ Δ := by
  induction Δ generalizing f with
  | nil => exact fun _ => rfl
  | cons A Δ ih =>
    intro σ h
    rw [List.mapIdx_cons, h 0 A rfl]
    exact congrArg _ (ih fun i B hB => by rw [upn_succ]; exact h (i + 1) B hB)

theorem tele_shift {Δ : Tele} {m : Nat} : Tele.shift Δ m 0 = telS (wk m) Δ :=
  telS_mapIdx fun i A _ => by rw [Nat.zero_add, shift_upn]

theorem instL_wk {t : Term} {k : Nat} {ls : List Level} : (t.subst (wk k)).instL ls = (t.instL ls).subst (wk k) := by rw [LeanRules.Term.instL_subst]; rfl

theorem lst_instL {k : Nat} {ls : List Level} : (lst .var k).map (·.instL ls) = lst .var k := by simp only [lst, List.map_map]; rfl

theorem subst_pis {b : Term} : ∀ {Δ : Tele} {σ : Nat → Term}, (pis Δ b).subst σ = pis (telS σ Δ) (b.subst (upn Δ.length σ))
  | [], _ => rfl
  | A :: Δ, σ => by show pi _ ((pis Δ b).subst (up σ)) = _; rw [subst_pis, up_upn]; rfl

theorem upn_pushes_eq {as : List Term} {p i : Nat} : upn p (pushes var as) i = if i < p then var i else (as.reverse[i - p]?.map (·.shift p 0)).getD (var (i - as.length)) := by
  grind [upn_eq, pushes_get, shift]

theorem instAt_eq {ls : List Level} {Ds : List Term} {p : Nat} {t : Term} : instAt ls Ds p t = (t.instL ls).subst (upn p (pushes var Ds)) :=
  subst_congr fun _ => upn_pushes_eq.symm

end LeanRules.Term

namespace Inj

open LeanRules LeanRules.Term

export LeanRules.Term (vars_length vars_get vars_rev vars_succ vars_pushes lst wk lst_pushes lst_succ pushes_lst lst_upn lst_subst subst_cmp wk_upn wk_wk tele_shift shift_wk telS cmp instMany_eq shift_up shift_zero subst_congr shift_eq_subst shift_subst shift0_subst subst_shift subst_subst subst_var instL_shift instL_subst subst_apps instL_apps shift_apps shift_shift vars_shift shift_length upn upn_succ upn_lt upn_ge upn_eq params_inst vars_instL pis_append inst_eq up_inst inst_subst inst_sub)

theorem shift_inst {t a : Term} : (t.shift 1 0).inst a = t := by rw [inst_eq, shift1_push, subst_var]

theorem up_var : up var = var := by funext i; cases i <;> rfl

theorem list_subst {α : Term} {xs : List Term} {σ : Nat → Term} :
    (Literal.list α xs).subst σ = Literal.list (α.subst σ) (xs.map (·.subst σ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Literal.list, List.foldr, List.map_cons, apps, List.foldl, subst] at ih ⊢; rw [ih]

end Inj

namespace LeanRules.Term
open Inj

theorem expand_subst {l : Literal} {σ : Nat → Term} : l.expand.subst σ = l.expand := by
  match l with
  | .nat 0 | .nat (n + 1) => rfl
  | .str s => simp only [Literal.expand, subst, list_subst, List.map_map]; rfl
  | .bytes bs => simp only [Literal.expand, subst, subst_apps, list_subst, List.map_map, List.map_cons, List.map_nil]; rfl

end LeanRules.Term

namespace OwnTheory
export LeanRules.Term (push pushes pushes_append pushes_concat pushes_add pushes_base pushes_getElem)
end OwnTheory
