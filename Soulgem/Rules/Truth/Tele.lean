module

public import Soulgem.Rules.Truth.Interp

/-! Telescopes of variables and their values. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

/-- `ρ` with the values `xs` put below it, the last one innermost. -/
def ext (ρ : Nat → M.V) : List M.V → Nat → M.V
  | [] => ρ
  | x :: xs => ext (cons x ρ) xs

theorem ext_append {ρ : Nat → M.V} {xs ys : List M.V} : ext ρ (xs ++ ys) = ext (ext ρ xs) ys := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons x xs ih => exact ih

theorem ext_ge {ρ : Nat → M.V} {xs : List M.V} {i : Nat} : ext ρ xs (i + xs.length) = ρ i := by
  induction xs generalizing ρ i with
  | nil => rfl
  | cons x xs ih =>
    show ext (cons x ρ) xs (i + (xs.length + 1)) = ρ i
    rw [show i + (xs.length + 1) = i + 1 + xs.length by omega, ih]; rfl

theorem ext_get {ρ : Nat → M.V} {xs : List M.V} {i : Nat} (h : i < xs.length) :
    ext ρ xs (xs.length - 1 - i) = xs[i] := by
  induction xs generalizing ρ i with
  | nil => cases h
  | cons x xs ih =>
    show ext (cons x ρ) xs (xs.length + 1 - 1 - i) = _
    cases i with
    | zero =>
      have := ext_ge (ρ := cons x ρ) (xs := xs) (i := 0)
      rw [Nat.zero_add] at this
      exact this
    | succ i =>
      rw [show xs.length + 1 - 1 - (i + 1) = xs.length - 1 - i by omega]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem ext_lt {ρ ρ' : Nat → M.V} {xs : List M.V} {i : Nat} (h : i < xs.length) : ext ρ xs i = ext ρ' xs i := by
  have := ext_get (ρ := ρ) (xs := xs) (i := xs.length - 1 - i) (by omega)
  have h' := ext_get (ρ := ρ') (xs := xs) (i := xs.length - 1 - i) (by omega)
  rw [show xs.length - 1 - (xs.length - 1 - i) = i by omega] at this h'
  rw [this, h']

theorem ext_drop {ρ : Nat → M.V} {xs ys : List M.V} :
    (fun i => if i < ys.length then ext (ext ρ xs) ys i else ext (ext ρ xs) ys (i + xs.length)) = ext ρ ys := by
  funext i
  split
  · exact ext_lt ‹_›
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + ys.length := ⟨i - ys.length, by omega⟩
    rw [show j + ys.length + xs.length = (j + xs.length) + ys.length by omega, ext_ge, ext_ge, ext_ge]

theorem val_shift_ext {t : Term} {ρ : Nat → M.V} {xs ys : List M.V} {m k : Nat} (hm : m = xs.length)
    (hk : k = ys.length) : val I v (t.shift m k) (ext (ext ρ xs) ys) = val I v t (ext ρ ys) := by
  subst hm hk; rw [val_shift, ext_drop]

theorem val_shift_ext0 {t : Term} {ρ : Nat → M.V} {xs : List M.V} {m : Nat} (hm : m = xs.length) :
    val I v (t.shift m 0) (ext ρ xs) = val I v t ρ := val_shift_ext (ys := []) hm rfl

theorem val_vars {ρ : Nat → M.V} {xs ys : List M.V} {n m : Nat} (hn : n = xs.length) (hm : m = ys.length) :
    (vars n m).map (val I v · (ext (ext ρ xs) ys)) = xs := by
  subst hn hm
  refine List.ext_getElem (by simp [vars]) fun i h1 h2 => ?_
  simp only [vars, List.map_map, List.getElem_map, List.getElem_reverse, List.getElem_range,
    Function.comp, val, List.length_range]
  rw [ext_ge]; exact ext_get h2

theorem val_vars0 {ρ : Nat → M.V} {xs : List M.V} {n : Nat} (hn : n = xs.length) :
    (vars n 0).map (val I v · (ext ρ xs)) = xs := val_vars (ys := []) hn rfl

theorem val_var_get {ρ : Nat → M.V} {xs ys : List M.V} {i k : Nat} {x : M.V} (hx : xs[i]? = some x)
    (hk : k = ys.length + (xs.length - 1 - i)) : val I v (.var k) (ext (ext ρ xs) ys) = x := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  subst hk; rw [Nat.add_comm]
  exact ext_ge.trans (ext_get h)

section
variable (I v)

/-- `xs` are values for the telescope `Δ` over `ρ`. -/
def TelSat (ρ : Nat → M.V) : Tele → List M.V → Prop
  | [], xs => xs = []
  | A :: Δ, xs => ∃ x ys, xs = x :: ys ∧ x ∈ val I v A ρ ∧ TelSat (cons x ρ) Δ ys

def TelTy (ρ : Nat → M.V) : Tele → Prop
  | [] => True
  | A :: Δ => Ty (val I v A ρ) ∧ ∀ x ∈ val I v A ρ, TelTy (cons x ρ) Δ

noncomputable def lamT (ρ : Nat → M.V) : Tele → (List M.V → M.V) → M.V
  | [], g => g []
  | A :: Δ, g => Lam (val I v A ρ) fun x => lamT (cons x ρ) Δ fun xs => g (x :: xs)

noncomputable def piT (ρ : Nat → M.V) : Tele → (List M.V → M.V) → M.V
  | [], B => B []
  | A :: Δ, B => Pi (val I v A ρ) fun x => piT (cons x ρ) Δ fun xs => B (x :: xs)
end

theorem val_lams {Δ : Tele} {b : Term} {ρ : Nat → M.V} :
    val I v (b.lams Δ) ρ = lamT I v ρ Δ fun xs => val I v b (ext ρ xs) := by
  induction Δ generalizing ρ with
  | nil => rfl
  | cons A Δ ih => exact Lam_congr rfl fun x _ => ih

theorem val_pis {Δ : Tele} {b : Term} {ρ : Nat → M.V} :
    val I v (b.pis Δ) ρ = piT I v ρ Δ fun xs => val I v b (ext ρ xs) := by
  induction Δ generalizing ρ with
  | nil => rfl
  | cons A Δ ih => exact Pi_congr rfl fun x _ => ih

theorem TelSat.length {Δ : Tele} {ρ : Nat → M.V} {xs : List M.V} (h : TelSat I v ρ Δ xs) :
    xs.length = Δ.length := by
  induction Δ generalizing ρ xs with
  | nil => cases h; rfl
  | cons A Δ ih => obtain ⟨x, ys, rfl, _, h⟩ := h; exact congrArg (· + 1) (ih h)

theorem telSat_append {Δ Δ' : Tele} {ρ : Nat → M.V} {xs : List M.V} : TelSat I v ρ (Δ ++ Δ') xs ↔
    ∃ ys zs, xs = ys ++ zs ∧ TelSat I v ρ Δ ys ∧ TelSat I v (ext ρ ys) Δ' zs := by
  induction Δ generalizing ρ xs with
  | nil => exact ⟨fun h => ⟨[], xs, rfl, rfl, h⟩, fun ⟨ys, zs, h, h1, h2⟩ => by cases h1; cases h; exact h2⟩
  | cons A Δ ih =>
    constructor
    · rintro ⟨x, ys, rfl, hx, h⟩
      obtain ⟨ys, zs, rfl, h1, h2⟩ := ih.1 h
      exact ⟨x :: ys, zs, rfl, ⟨x, ys, rfl, hx, h1⟩, h2⟩
    · rintro ⟨_, zs, rfl, ⟨x, ys, rfl, hx, h1⟩, h2⟩
      exact ⟨x, ys ++ zs, rfl, hx, ih.2 ⟨ys, zs, rfl, h1, h2⟩⟩

theorem TelSat.append {Δ Δ' : Tele} {ρ : Nat → M.V} {ys zs : List M.V} (h : TelSat I v ρ Δ ys)
    (h' : TelSat I v (ext ρ ys) Δ' zs) : TelSat I v ρ (Δ ++ Δ') (ys ++ zs) :=
  telSat_append.2 ⟨ys, zs, rfl, h, h'⟩

theorem telSat_single {A : Term} {ρ : Nat → M.V} {xs : List M.V} :
    TelSat I v ρ [A] xs ↔ ∃ x, xs = [x] ∧ x ∈ val I v A ρ :=
  ⟨fun ⟨x, _, h, hx, h'⟩ => ⟨x, h' ▸ h, hx⟩, fun ⟨x, h, hx⟩ => ⟨x, [], h, hx, rfl⟩⟩

theorem telTy_append {Δ Δ' : Tele} {ρ : Nat → M.V} : TelTy I v ρ (Δ ++ Δ') ↔
    TelTy I v ρ Δ ∧ ∀ xs, TelSat I v ρ Δ xs → TelTy I v (ext ρ xs) Δ' := by
  induction Δ generalizing ρ with
  | nil => exact ⟨fun h => ⟨trivial, fun xs hx => by cases hx; exact h⟩, fun h => h.2 [] rfl⟩
  | cons A Δ ih =>
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun x hx => (ih.1 (h2 x hx)).1⟩, ?_⟩
      rintro _ ⟨x, ys, rfl, hx, h⟩
      exact (ih.1 (h2 x hx)).2 ys h
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun x hx => ih.2 ⟨h2 x hx, fun ys hy => h3 (x :: ys) ⟨x, ys, rfl, hx, hy⟩⟩⟩

theorem TelSat.top {Δ : Tele} {ρ : Nat → M.V} {xs : List M.V} (ht : TelTy I v ρ Δ) (h : TelSat I v ρ Δ xs) :
    ∀ x ∈ xs, Top x := by
  induction Δ generalizing ρ xs with
  | nil => cases h; intro _ h; cases h
  | cons A Δ ih =>
    obtain ⟨x, ys, rfl, hx, h⟩ := h
    intro y hy
    cases hy with
    | head => exact .of_mem hx ht.1.1
    | tail _ hy => exact ih (ht.2 x hx) h y hy

theorem lamT_congr {Δ : Tele} {ρ : Nat → M.V} {g g' : List M.V → M.V}
    (h : ∀ xs, TelSat I v ρ Δ xs → g xs = g' xs) : lamT I v ρ Δ g = lamT I v ρ Δ g' := by
  induction Δ generalizing ρ g g' with
  | nil => exact h [] rfl
  | cons A Δ ih => exact Lam_congr rfl fun x hx => ih fun ys hy => h _ ⟨x, ys, rfl, hx, hy⟩

theorem piT_congr {Δ : Tele} {ρ : Nat → M.V} {g g' : List M.V → M.V}
    (h : ∀ xs, TelSat I v ρ Δ xs → g xs = g' xs) : piT I v ρ Δ g = piT I v ρ Δ g' := by
  induction Δ generalizing ρ g g' with
  | nil => exact h [] rfl
  | cons A Δ ih => exact Pi_congr rfl fun x hx => ih fun ys hy => h _ ⟨x, ys, rfl, hx, hy⟩

section
variable {Δ : Tele} {ρ : Nat → M.V} {B g : List M.V → M.V}

theorem piT_Ty (ht : TelTy I v ρ Δ) (hB : ∀ xs, TelSat I v ρ Δ xs → Ty (B xs)) : Ty (piT I v ρ Δ B) := by
  induction Δ generalizing ρ B with
  | nil => exact hB [] rfl
  | cons A Δ ih => exact Pi_Ty ht.1 fun x hx => ih (ht.2 x hx) fun ys hy => hB _ ⟨x, ys, rfl, hx, hy⟩

theorem lamT_mem (ht : TelTy I v ρ Δ) (hB : ∀ xs, TelSat I v ρ Δ xs → Ty (B xs))
    (hg : ∀ xs, TelSat I v ρ Δ xs → g xs ∈ B xs) : lamT I v ρ Δ g ∈ piT I v ρ Δ B := by
  induction Δ generalizing ρ B g with
  | nil => exact hg [] rfl
  | cons A Δ ih =>
    exact Lam_mem_Pi ht.1 (fun x hx => piT_Ty (ht.2 x hx) fun ys hy => hB _ ⟨x, ys, rfl, hx, hy⟩)
      fun x hx => ih (ht.2 x hx) (fun ys hy => hB _ ⟨x, ys, rfl, hx, hy⟩) fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩

theorem lamT_top (ht : TelTy I v ρ Δ) (hg : ∀ xs, TelSat I v ρ Δ xs → Top (g xs)) : Top (lamT I v ρ Δ g) := by
  induction Δ generalizing ρ g with
  | nil => exact hg [] rfl
  | cons A Δ ih =>
    exact Lam_top ht.1.1 fun x hx => ih (ht.2 x hx) fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩


theorem top_lamT (hg : Δ = [] → Top (g [])) : Top (lamT I v ρ Δ g) := by
  cases Δ with
  | nil => exact hg rfl
  | cons A Δ => exact top_Lam _ _

theorem aps_lamT (ht : TelTy I v ρ Δ) (hg : ∀ xs, TelSat I v ρ Δ xs → Top (g xs)) {xs : List M.V}
    (hx : TelSat I v ρ Δ xs) : aps (lamT I v ρ Δ g) xs = g xs := by
  induction Δ generalizing ρ g xs with
  | nil => cases hx; rfl
  | cons A Δ ih =>
    obtain ⟨x, ys, rfl, hx, hy⟩ := hx
    have h1 := fun x hx => lamT_top (ht.2 x hx) fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩
    show aps (ap (Lam _ _) x) ys = _
    rw [ap_Lam ht.1.1 h1 hx]
    exact ih (ht.2 x hx) (fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩) hy

theorem aps_mem {f : M.V} (hf : f ∈ piT I v ρ Δ B) {xs : List M.V} (hx : TelSat I v ρ Δ xs) : aps f xs ∈ B xs := by
  induction Δ generalizing ρ B f xs with
  | nil => cases hx; exact hf
  | cons A Δ ih => obtain ⟨x, ys, rfl, hx, hy⟩ := hx; exact ih (B := fun ys => B (x :: ys)) (ap_mem_Pi hf hx) hy

theorem lamT_eta {f : M.V} (hf : f ∈ piT I v ρ Δ B) : lamT I v ρ Δ (aps f) = f := by
  induction Δ generalizing ρ B f with
  | nil => rfl
  | cons A Δ ih => exact (Lam_congr rfl fun x hx => ih (ap_mem_Pi hf hx)).trans (Pi_eta hf)


/-- The element of an iterated function set that reaches `y` through the arguments `xs`. -/
noncomputable def path (xs : List M.V) (y : M.V) : M.V := xs.foldr pair y

theorem mem_lamT (ht : TelTy I v ρ Δ) (hg : ∀ xs, TelSat I v ρ Δ xs → Top (g xs)) {z : M.V} :
    z ∈ᵣ lamT I v ρ Δ g ↔ ∃ xs, TelSat I v ρ Δ xs ∧ ∃ y, y ∈ᵣ g xs ∧ z = path xs y := by
  induction Δ generalizing ρ g z with
  | nil => exact ⟨fun h => ⟨[], rfl, z, h, rfl⟩, fun ⟨xs, h, y, hy, e⟩ => by cases h; cases e; exact hy⟩
  | cons A Δ ih =>
    have h1 := fun x hx => lamT_top (ht.2 x hx) fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩
    refine (mem_Lam ht.1.1 h1).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨xs, hxs, u, hu, rfl⟩ := (ih (ht.2 x hx) fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩).1 hy
      exact ⟨x :: xs, ⟨x, xs, rfl, hx, hxs⟩, u, hu, rfl⟩
    · rintro ⟨_, ⟨x, xs, rfl, hx, hxs⟩, u, hu, rfl⟩
      exact ⟨x, hx, path xs u, (ih (ht.2 x hx) fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩).2 ⟨xs, hxs, u, hu, rfl⟩, rfl⟩
end


/-- What an element of a family of sets, applied to any arguments, says about the arguments. -/
theorem mem_aps_lamT {Δ : Tele} {ρ : Nat → M.V} {g : List M.V → M.V} (ht : TelTy I v ρ Δ)
    (hg : ∀ xs, TelSat I v ρ Δ xs → Ty (g xs)) {ys : List M.V} {y : M.V} (hy : y ∈ aps (lamT I v ρ Δ g) ys) :
    TelSat I v ρ Δ ys ∧ y ∈ g ys := by
  induction Δ generalizing ρ g ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, hy⟩
    | cons a ys =>
      have hy : y ∈ aps (ap (g []) a) ys := hy
      rw [(hg [] rfl).2.1, ap_code (El_top (hg [] rfl).1), aps_empty] at hy
      exact (not_mem_empty hy).elim
  | cons A Δ ih =>
    have h1 := fun x hx => lamT_top (ht.2 x hx) fun ys hy => (hg _ ⟨x, ys, rfl, hx, hy⟩).1
    cases ys with
    | nil => exact (not_mem_Lam ht.1.1 h1 hy).elim
    | cons a ys =>
      have hy : y ∈ aps (ap (Lam _ _) a) ys := hy
      by_cases ha : a ∈ val I v A ρ
      · rw [ap_Lam ht.1.1 h1 ha] at hy
        obtain ⟨h2, h3⟩ := ih (ht.2 a ha) (fun ys hy => hg _ ⟨a, ys, rfl, ha, hy⟩) hy
        exact ⟨⟨a, ys, rfl, ha, h2⟩, h3⟩
      · rw [ap_Lam_out ht.1.1 h1 ha, aps_empty] at hy
        exact (not_mem_empty hy).elim

theorem small_tel {n : Nat} (hn : n ≤ M.N) {Δ : Tele} {ρ : Nat → M.V} {G : List M.V → M.V → Prop}
    (h : ∀ Δ₁ A Δ₂ xs, Δ = Δ₁ ++ A :: Δ₂ → TelSat I v ρ Δ₁ xs → val I v A (ext ρ xs) ∈ᵣ M.W n)
    (hG : ∀ xs, TelSat I v ρ Δ xs → Small n (G xs)) : Small n fun y => ∃ xs, TelSat I v ρ Δ xs ∧ G xs y := by
  induction Δ generalizing ρ G with
  | nil => exact (hG [] rfl).sub hn fun y ⟨xs, hx, h⟩ => by cases hx; exact h
  | cons A Δ ih =>
    refine Raw.small_bUnion hn (Raw.small_El hn (h [] A Δ [] rfl rfl)).coll_mem
      (F := fun x y => ∃ xs, TelSat I v (cons x ρ) Δ xs ∧ G (x :: xs) y) (fun x hx => ?_) ?_
    · refine ih (ρ := cons x ρ) (G := fun xs => G (x :: xs)) ?_ fun xs hxs => hG _ ⟨x, xs, rfl, hx, hxs⟩
      rintro Δ₁ A' Δ₂ xs rfl hxs
      exact h (A :: Δ₁) A' Δ₂ (x :: xs) rfl ⟨x, xs, rfl, hx, hxs⟩
    · rintro y ⟨_, ⟨x, xs, rfl, hx, hxs⟩, h⟩
      exact ⟨x, hx, xs, hxs, h⟩

theorem Sat.ext {Γ : Ctx} {Δ : Tele} {ρ : Nat → M.V} {xs : List M.V} (h : Sat I v Γ ρ) (ht : TelTy I v ρ Δ)
    (hx : TelSat I v ρ Δ xs) : Sat I v (Δ.reverse ++ Γ) (ext ρ xs) := by
  induction Δ generalizing ρ Γ xs with
  | nil => cases hx; exact h
  | cons A Δ ih =>
    obtain ⟨x, ys, rfl, hx, hy⟩ := hx
    have := ih (h.cons ht.1 hx) (ht.2 x hx) hy
    rwa [List.reverse_cons, List.append_assoc]

theorem piT_inv {Δ : Tele} {ρ : Nat → M.V} {B : List M.V → M.V} {x : M.V} (hx : x ∈ piT I v ρ Δ B)
    (h : Ty (piT I v ρ Δ B)) : TelTy I v ρ Δ ∧ ∀ ys, TelSat I v ρ Δ ys → Ty (B ys) := by
  induction Δ generalizing ρ B x with
  | nil => exact ⟨trivial, fun ys hy => by cases hy; exact h⟩
  | cons A Δ ih =>
    have h1 := mem_Pi.1 hx
    refine ⟨⟨h1.1, fun a ha => (ih (ap_mem_Pi hx ha) (h1.2.1 a ha)).1⟩, ?_⟩
    rintro _ ⟨a, ys, rfl, ha, hy⟩
    exact (ih (ap_mem_Pi hx ha) (h1.2.1 a ha)).2 ys hy

theorem lamT_empty {Δ : Tele} {ρ : Nat → M.V} (ht : TelTy I v ρ Δ) : lamT I v ρ Δ (fun _ => empty) = empty :=
  Raw.eq_empty fun _ h => let ⟨_, _, _, h, _⟩ := (mem_lamT ht fun _ _ => Top.empty).1 h; Raw.not_mem_empty h

/-- Satisfaction position by position. -/
theorem telSat_iff {Δ : Tele} {ρ : Nat → M.V} {xs : List M.V} : TelSat I v ρ Δ xs ↔ xs.length = Δ.length ∧
    ∀ i A x, Δ[i]? = some A → xs[i]? = some x → x ∈ val I v A (ext ρ (xs.take i)) := by
  induction Δ generalizing ρ xs with
  | nil =>
    refine ⟨fun h => ?_, fun h => List.length_eq_zero_iff.1 h.1⟩
    cases h; exact ⟨rfl, fun i A x h => by cases h⟩
  | cons A Δ ih =>
    constructor
    · rintro ⟨x, ys, rfl, hx, h⟩
      obtain ⟨h1, h2⟩ := ih.1 h
      refine ⟨congrArg (· + 1) h1, fun i B y hB hy => ?_⟩
      cases i with
      | zero => cases hB; cases hy; exact hx
      | succ i => exact h2 i B y hB hy
    · rintro ⟨h1, h2⟩
      cases xs with
      | nil => cases h1
      | cons x ys =>
        exact ⟨x, ys, rfl, h2 0 A x rfl rfl, ih.2 ⟨Nat.succ.inj h1, fun i B y hB hy => h2 (i + 1) B y hB hy⟩⟩

theorem TelSat.take {Δ : Tele} {ρ : Nat → M.V} {xs : List M.V} (h : TelSat I v ρ Δ xs) (p : Nat) :
    TelSat I v ρ (Δ.take p) (xs.take p) := by
  rw [← List.take_append_drop p Δ] at h
  obtain ⟨ys, zs, rfl, h1, h2⟩ := telSat_append.1 h
  have hl := h1.length
  have : (ys ++ zs).take p = ys := by
    rw [List.length_take] at hl
    by_cases hp : p ≤ Δ.length
    · exact List.take_left' (by omega)
    · rw [List.drop_eq_nil_of_le (by omega)] at h2
      cases h2
      rw [List.append_nil]; exact List.take_of_length_le (by omega)
  rwa [this]

theorem sat_nil {ρ : Nat → M.V} : Sat I v [] ρ := fun _ _ h => by cases h

theorem isTele_sound [Bd] {E : Env} {n m : Nat} {𝓘 : Itps.{u}} (h : Models E 𝓘) (v : Nat → Nat) (hv : Room m v) {Γ : Ctx} {Δ : Tele}
    (hΔ : TeleB Bd.H m E n Γ Δ) : Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ → TelTy (𝓘 M) v ρ Δ := by
  induction Δ generalizing Γ with
  | nil => exact .of_all fun _ _ _ => trivial
  | cons A Δ ih =>
    obtain ⟨⟨l, hA, hl⟩, hΔ⟩ := hΔ
    refine (((hasType_sound h v hv hA).and (ih hΔ)).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega))).mono fun M hM ρ hρ => ?_
    have h1 := U_Ty hM.2 (hM.1.1 ρ hρ).2
    exact ⟨h1, fun x hx => hM.1.2 _ (hρ.cons h1 hx)⟩

end OwnTheory
