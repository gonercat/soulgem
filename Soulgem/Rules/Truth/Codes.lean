module

public import Soulgem.Rules.Truth.Sets

/-! Types as codes. A type is a nonempty set that lists its elements in boxes, and no element is an argument-value pair, so the
empty set is the value of proofs and of no type. `x ∈ X` says that `X` lists `x`. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

namespace Raw
open Classical
variable {M : Model}

noncomputable def single (x : M.V) : M.V := two x x

theorem mem_single {x y : M.V} (hx : Top x) : y ∈ single x ↔ y = x := (mem_two hx hx).trans or_self_iff

theorem single_top {x : M.V} (hx : Top x) : Top (single x) := hx.two hx

theorem single_mem {n : Nat} (hn : n ≤ M.N) {x : M.V} (hx : x ∈ M.W n) : single x ∈ M.W n := two_mem hn hx hx

theorem single_inj {x y : M.V} (hx : Top x) (hy : Top y) (h : single x = single y) : x = y :=
  (mem_single hy).1 (h ▸ (mem_single hx).2 rfl)

theorem single_not_pair {A : M.V} (hA : Top A) : ¬ IsPair (single A) := by
  rintro ⟨x, y, hx, hy, h⟩
  have hk : Top (kpair x y) := kpair_mem (Nat.le_refl _) hx hy
  have e1 : (empty : M.V) = A := (mem_single hA).1 (h ▸ empty_mem_pair hx hy)
  have h2 : two empty (kpair x y) ∈ (pair x y : M.V) := (mem_two Top.empty (Top.empty.two hk)).2 (.inr rfl)
  have e2 := (mem_single hA).1 (h ▸ h2)
  exact not_mem_empty ((e2.trans e1.symm) ▸ (mem_two Top.empty hk).2 (.inl rfl))

theorem empty_not_pair : ¬ IsPair (empty : M.V) := trace_empty.not_pair

noncomputable def code (A : M.V) : M.V := coll fun w => w = empty ∨ ∃ z ∈ A, w = single z

theorem small_code {n : Nat} (hn : n ≤ M.N) {A : M.V} (hA : A ∈ M.W n) : Small n fun w : M.V => w = empty ∨ ∃ z ∈ A, w = single z :=
  (small_one hn (empty_mem hn)).or hn (small_bUnion hn hA (F := fun z w => w = single z)
    (fun _ hz => small_one hn (single_mem hn (mem_trans hn hz hA))) fun _ h => h)

noncomputable def El (X : M.V) : M.V := coll fun z => Top z ∧ single z ∈ X

theorem small_El {n : Nat} (hn : n ≤ M.N) {X : M.V} (hX : X ∈ M.W n) : Small n fun z : M.V => Top z ∧ single z ∈ X :=
  small_bUnion hn hX (F := fun w z => z ∈ w) (fun _ hw => mem_W_iff.1 (mem_trans hn hw hX))
    fun z h => ⟨_, h.2, (mem_single h.1).2 rfl⟩

theorem mem_code {A w : M.V} (hA : Top A) : w ∈ code A ↔ w = empty ∨ ∃ z ∈ A, w = single z := (small_code (Nat.le_refl _) hA).mem

theorem mem_El {X z : M.V} (hX : Top X) : z ∈ El X ↔ Top z ∧ single z ∈ X := (small_El (Nat.le_refl _) hX).mem

theorem El_code {A : M.V} (hA : Top A) : El (code A) = A := by
  have hc : Top (code A) := (small_code (Nat.le_refl _) hA).coll_mem
  refine ext' fun z => (mem_El hc).trans ⟨fun ⟨hz, h⟩ => ?_, fun h => ⟨.of_mem h hA, (mem_code hA).2 (.inr ⟨z, h, rfl⟩)⟩⟩
  rcases (mem_code hA).1 h with h | ⟨y, hy, h⟩
  · exact (not_mem_empty (h ▸ (mem_single hz).2 rfl)).elim
  · exact single_inj hz (.of_mem hy hA) h ▸ hy

theorem El_no_single {X : M.V} (hX : Top X) (h : ∀ w ∈ X, IsPair w) : El X = empty :=
  eq_empty fun _ hz => have ⟨h1, h2⟩ := (mem_El hX).1 hz; single_not_pair h1 (h _ h2)

theorem code_no_pair {A : M.V} (hA : Top A) : ∀ w ∈ code A, ¬ IsPair w := by
  intro w hw
  rcases (mem_code hA).1 hw with rfl | ⟨z, hz, rfl⟩
  · exact empty_not_pair
  · exact single_not_pair (.of_mem hz hA)

theorem code_ne {A : M.V} (hA : Top A) : code A ≠ empty := fun h => not_mem_empty (h ▸ (mem_code hA).2 (.inl rfl))
end Raw

namespace Model

open Classical
variable {M : Model}

/-- Membership in the sets of the model. -/
scoped notation:50 z:51 " ∈ᵣ " x:51 => @Membership.mem _ _ Raw.rawMem x z

scoped instance codeMem : Membership M.V M.V := ⟨fun X x => x ∈ᵣ Raw.El X⟩

noncomputable scoped instance : Inhabited M.V := ⟨M.W 0⟩

noncomputable abbrev empty : M.V := Raw.empty
noncomputable abbrev pair (x y : M.V) : M.V := Raw.pair x y
noncomputable abbrev num (k : Nat) : M.V := Raw.num k
noncomputable abbrev ap (f x : M.V) : M.V := Raw.ap f x
abbrev Small (n : Nat) (C : M.V → Prop) : Prop := Raw.Small n C
abbrev Trace (t : M.V) : Prop := Raw.Trace t
noncomputable def aps (f : M.V) (as : List M.V) : M.V := as.foldl ap f

/-- An element of the largest universe. -/
def Top (x : M.V) : Prop := x ∈ᵣ M.W M.N

/-- Values outside the largest universe are replaced, so that every construction below stays in it. -/
noncomputable def clip (x : M.V) : M.V := if Top x then x else empty
theorem clip_eq {x : M.V} (h : Top x) : clip x = x := ite_eq_left h
theorem clip_top (x : M.V) : Top (clip x) := by
  unfold clip; split
  · assumption
  · exact Raw.Top.empty

noncomputable def code (A : M.V) : M.V := clip (Raw.code A)
theorem code_eq {A : M.V} (hA : Raw.Top A) : code A = Raw.code A := clip_eq (Raw.small_code (Nat.le_refl _) hA).coll_mem
theorem top_code (A : M.V) : Top (code A) := clip_top _
theorem code_top {A : M.V} (_ : Raw.Top A) : Top (code A) := top_code A
noncomputable def coll (C : M.V → Prop) : M.V := code (Raw.coll C)

theorem El_top {X : M.V} (hX : Top X) : Raw.Top (Raw.El X) := (Raw.small_El (Nat.le_refl _) hX).coll_mem

theorem Top.of_mem {x y : M.V} (h : x ∈ y) (hy : Top y) : Top x := Raw.Top.of_mem h (El_top hy)
theorem Top.empty : Top (empty : M.V) := Raw.Top.empty
theorem Top.pair {x y : M.V} (hx : Top x) (hy : Top y) : Top (pair x y) := Raw.Top.pair hx hy
theorem Top.ap {f x : M.V} (hf : Top f) : Top (ap f x) := Raw.Top.ap hf
theorem num_top (k : Nat) : Top (num k : M.V) := Raw.num_top k

theorem code_mem {n : Nat} (hn : n ≤ M.N) {A : M.V} (hA : A ∈ᵣ M.W n) : code A ∈ᵣ M.W n :=
  code_eq (Raw.W_mono (Nat.le_refl _) hn hA) ▸ (Raw.small_code hn hA).coll_mem

theorem mem_code {A x : M.V} (hA : Raw.Top A) : x ∈ code A ↔ x ∈ᵣ A := by
  show x ∈ᵣ Raw.El (code A) ↔ _; rw [code_eq hA, Raw.El_code hA]

theorem mem_code_raw {A w : M.V} (hA : Raw.Top A) : w ∈ᵣ code A ↔ w = empty ∨ ∃ z, z ∈ᵣ A ∧ w = Raw.single z :=
  code_eq hA ▸ Raw.mem_code hA

theorem code_inj {A B : M.V} (hA : Raw.Top A) (hB : Raw.Top B) (h : code A = code B) : A = B :=
  (Raw.El_code hA).symm.trans ((congrArg Raw.El (code_eq hA ▸ code_eq hB ▸ h)).trans (Raw.El_code hB))

theorem El_code {A : M.V} (hA : Raw.Top A) : Raw.El (code A) = A := code_eq hA ▸ Raw.El_code hA
theorem code_ne {A : M.V} (hA : Raw.Top A) : code A ≠ empty := code_eq hA ▸ Raw.code_ne hA

theorem Small.top {n : Nat} (hn : n ≤ M.N) {C : M.V → Prop} (h : Small n C) : Raw.Top (Raw.coll C) :=
  Raw.W_mono (Nat.le_refl _) hn (Raw.Small.coll_mem h)

theorem mem_coll {n : Nat} (hn : n ≤ M.N) {C : M.V → Prop} (h : Small n C) {y : M.V} : y ∈ coll C ↔ C y :=
  (mem_code (Small.top hn h)).trans (Raw.Small.mem h)

theorem not_mem_empty {x : M.V} : ¬ x ∈ (empty : M.V) := by
  show ¬ x ∈ᵣ Raw.El Raw.empty
  rw [Raw.El_no_single Raw.Top.empty fun _ h => (Raw.not_mem_empty h).elim]; exact Raw.not_mem_empty

theorem ap_empty {x : M.V} : ap empty x = empty := Raw.ap_empty

theorem aps_empty {xs : List M.V} : aps empty xs = (empty : M.V) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show aps (ap empty x) xs = _; rw [ap_empty, ih]

theorem ap_code {A x : M.V} (hA : Raw.Top A) : ap (code A) x = empty := code_eq hA ▸ Raw.ap_of_no_pair (Raw.code_no_pair hA)

/-! ### Related values and types -/

/-- The same emptiness under all arguments. -/
def Rel (z z' : M.V) : Prop := ∀ xs, aps z xs = empty ↔ aps z' xs = empty

theorem rel_code {A B : M.V} (hA : Raw.Top A) (hB : Raw.Top B) : Rel (code A) (code B) := by
  intro xs
  cases xs with
  | nil => exact ⟨fun h => (code_ne hA h).elim, fun h => (code_ne hB h).elim⟩
  | cons x xs =>
    show aps (Model.ap (code A) x) xs = _ ↔ aps (Model.ap (code B) x) xs = _
    rw [ap_code hA, ap_code hB]

/-- No function value: a type, a datum, a class or empty. -/
def Flat (x : M.V) : Prop := x = empty ∨ ∃ A, Raw.Top A ∧ x = code A

def Unif (X : M.V) : Prop := ∀ z ∈ X, ∀ z' ∈ X, Rel z z'

/-- What every type satisfies. -/
def Ty (X : M.V) : Prop := Top X ∧ X = code (Raw.El X) ∧ Unif X

theorem Ty.ne {X : M.V} (h : Ty X) : X ≠ empty := h.2.1 ▸ code_ne (El_top h.1)

theorem Ty.rel {X Y : M.V} (h : Ty X) (h' : Ty Y) : Rel X Y := by
  rw [h.2.1, h'.2.1]; exact rel_code (El_top h.1) (El_top h'.1)

theorem ext' {x y : M.V} (hx : Ty x) (hy : Ty y) (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  rw [hx.2.1, hy.2.1]; exact congrArg _ (Raw.ext' h)

theorem coll_eq {x : M.V} (hx : Ty x) : coll (· ∈ x) = x := (congrArg _ Raw.coll_eq).trans hx.2.1.symm

theorem code_Ty {A : M.V} (hA : Raw.Top A) (h : Unif (code A)) : Ty (code A) :=
  ⟨code_top hA, by rw [show Raw.El (code A) = A from El_code hA], h⟩

/-! ### Functions -/

noncomputable def Lam (A : M.V) (f : M.V → M.V) : M.V := clip (Raw.Lam (Raw.El A) f)
theorem top_Lam (A : M.V) (f : M.V → M.V) : Top (Lam A f) := clip_top _

theorem Lam_congr {A A' : M.V} {f g : M.V → M.V} (hA : A = A') (h : ∀ x ∈ A, f x = g x) : Lam A f = Lam A' g :=
  congrArg clip (Raw.Lam_congr (congrArg _ hA) h)

section
variable {A : M.V} {f : M.V → M.V} (hA : Top A) (hf : ∀ x ∈ A, Top (f x))
include hA hf

theorem Lam_eq : Lam A f = Raw.Lam (Raw.El A) f := clip_eq (Raw.Lam_top (El_top hA) hf)
theorem mem_Lam {z : M.V} : z ∈ᵣ Lam A f ↔ ∃ x ∈ A, ∃ y, y ∈ᵣ f x ∧ z = pair x y := Lam_eq hA hf ▸ Raw.mem_Lam (El_top hA) hf
theorem Lam_top : Top (Lam A f) := Lam_eq hA hf ▸ Raw.Lam_top (El_top hA) hf
theorem Lam_trace : Trace (Lam A f) := Lam_eq hA hf ▸ Raw.Lam_trace (El_top hA) hf
theorem ap_Lam {x : M.V} (hx : x ∈ A) : ap (Lam A f) x = f x := Lam_eq hA hf ▸ Raw.ap_Lam (El_top hA) hf hx

theorem ap_Lam_out {x : M.V} (hx : ¬ x ∈ A) : ap (Lam A f) x = empty := by
  by_cases tx : Raw.Top x
  · exact Lam_eq hA hf ▸ Raw.ap_Lam_out (El_top hA) hf tx hx
  · show Raw.ap _ _ = _; rw [Raw.ap, ite_eq_right fun h => tx h.2]

/-- A function has no elements. -/
theorem not_mem_Lam {z : M.V} : ¬ z ∈ Lam A f := by
  show ¬ z ∈ᵣ Raw.El (Lam A f)
  rw [Raw.El_no_single (Lam_top hA hf) (Lam_trace hA hf)]; exact Raw.not_mem_empty
end

def IsPi (A : M.V) (B : M.V → M.V) (z : M.V) : Prop :=
  Ty A ∧ (∀ x ∈ A, Ty (B x)) ∧ ∃ f : M.V → M.V, (∀ x ∈ A, f x ∈ B x) ∧ z = Lam A f

/-- Dependent functions; no type when the domain or a codomain is none. -/
noncomputable def Pi (A : M.V) (B : M.V → M.V) : M.V :=
  if Ty A ∧ ∀ x ∈ A, Ty (B x) then coll (IsPi A B) else empty

theorem small_Pi {n : Nat} {A : M.V} {B : M.V → M.V} (hn : n ≤ M.N) (hA : A ∈ᵣ M.W n) (hB : ∀ x ∈ A, B x ∈ᵣ M.W n) :
    Small n (IsPi A B) := by
  have hA' : Raw.El A ∈ᵣ M.W n := (Raw.small_El hn hA).coll_mem
  have hB' : ∀ x ∈ A, Raw.El (B x) ∈ᵣ M.W n := fun x hx => (Raw.small_El hn (hB x hx)).coll_mem
  have h1 : Raw.Small n fun z : M.V => ∃ x, x ∈ᵣ Raw.El A ∧ ∃ Y, Y ∈ᵣ Raw.El (B x) ∧ ∃ y, y ∈ᵣ Y ∧ z = pair x y :=
    Raw.small_bUnion hn hA' (F := fun x z => ∃ Y, Y ∈ᵣ Raw.El (B x) ∧ ∃ y, y ∈ᵣ Y ∧ z = pair x y)
      (fun x hx => Raw.small_bUnion hn (hB' x hx) (F := fun Y z => ∃ y, y ∈ᵣ Y ∧ z = pair x y)
        (fun Y hY => Raw.small_bUnion hn (Raw.mem_trans hn hY (hB' x hx)) (F := fun y z => z = pair x y)
          (fun y hy => Raw.small_one hn (Raw.pair_mem hn (Raw.mem_trans hn hx hA')
            (Raw.mem_trans hn hy (Raw.mem_trans hn hY (hB' x hx))))) fun _ h => h) fun _ h => h) fun _ h => h
  refine (Raw.small_power hn h1.coll_mem).sub hn ?_
  rintro z ⟨_, _, f, hf, rfl⟩ y hy
  have hW := fun x hx => Raw.mem_trans hn (hf x hx) (hB' x hx)
  have up {x : M.V} (h : x ∈ᵣ M.W n) : Top x := Raw.W_mono (Nat.le_refl _) hn h
  obtain ⟨x, hx, u, hu, rfl⟩ := (mem_Lam (up hA) fun x hx => up (hW x hx)).1 hy
  exact h1.mem.2 ⟨x, hx, _, hf x hx, u, hu, rfl⟩

theorem top_Pi (A : M.V) (B : M.V → M.V) : Top (Pi A B) := by
  unfold Pi; split
  · exact top_code _
  · exact .empty

theorem Pi_congr {A A' : M.V} {B B' : M.V → M.V} (hA : A = A') (h : ∀ x ∈ A, B x = B' x) : Pi A B = Pi A' B' := by
  subst hA
  have e : (Ty A ∧ ∀ x ∈ A, Ty (B x)) ↔ (Ty A ∧ ∀ x ∈ A, Ty (B' x)) :=
    and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]
  have e' : IsPi A B = IsPi A B' := by
    refine funext fun z => propext (and_congr_right fun _ => and_congr ?_ ?_)
    · exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]
    · exact exists_congr fun f => and_congr_left fun _ => forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]
  simp only [Pi, e, e']

theorem mem_Pi {A : M.V} {B : M.V → M.V} {z : M.V} : z ∈ Pi A B ↔ IsPi A B z := by
  rw [Pi]
  split
  · rename_i h
    exact mem_coll (Nat.le_refl _) (small_Pi (Nat.le_refl _) h.1.1 fun x hx => (h.2 x hx).1)
  · rename_i h
    exact ⟨fun h => (not_mem_empty h).elim, fun hz => (h ⟨hz.1, hz.2.1⟩).elim⟩

section
variable {A : M.V} {B : M.V → M.V}

theorem Lam_mem_Pi {f : M.V → M.V} (hA : Ty A) (hB : ∀ x ∈ A, Ty (B x)) (hf : ∀ x ∈ A, f x ∈ B x) :
    Lam A f ∈ Pi A B := mem_Pi.2 ⟨hA, hB, f, hf, rfl⟩

theorem ap_mem_Pi {g x : M.V} (hg : g ∈ Pi A B) (hx : x ∈ A) : ap g x ∈ B x := by
  obtain ⟨hA, hB, f, hf, rfl⟩ := mem_Pi.1 hg
  rw [ap_Lam hA.1 (fun x hx => .of_mem (hf x hx) (hB x hx).1) hx]
  exact hf x hx

theorem Pi_eta {g : M.V} (hg : g ∈ Pi A B) : Lam A (ap g) = g := by
  obtain ⟨hA, hB, f, hf, rfl⟩ := mem_Pi.1 hg
  exact Lam_congr rfl fun x hx => ap_Lam hA.1 (fun x hx => .of_mem (hf x hx) (hB x hx).1) hx

theorem Pi_trace {g : M.V} (hg : g ∈ Pi A B) : Trace g ∧ Top g := by
  obtain ⟨hA, hB, f, hf, rfl⟩ := mem_Pi.1 hg
  have := fun x hx => Top.of_mem (hf x hx) (hB x hx).1
  exact ⟨Lam_trace hA.1 this, Lam_top hA.1 this⟩

/-- A function records its domain wherever its value is not empty. -/
theorem ap_dom {f x : M.V} (hf : f ∈ Pi A B) (h : ap f x ≠ empty) : x ∈ A := by
  obtain ⟨hA, hB, g, hg, rfl⟩ := mem_Pi.1 hf
  exact Classical.byContradiction fun hn => h (ap_Lam_out hA.1 (fun x hx => .of_mem (hg x hx) (hB x hx).1) hn)

theorem Lam_empty {A : M.V} {f : M.V → M.V} (hA : Top A) (h : ∀ x ∈ A, f x = empty) : Lam A f = empty := by
  refine Raw.eq_empty fun p hp => ?_
  obtain ⟨x, hx, y, hy, _⟩ := (mem_Lam hA fun x hx => h x hx ▸ Top.empty).1 hp
  exact Raw.not_mem_empty (h x hx ▸ hy)

theorem Pi_empty {z : M.V} (hz : z ∈ Pi A B) (h : ∀ x ∈ A, ap z x = empty) : z = empty :=
  (Pi_eta hz).symm.trans (Lam_empty (mem_Pi.1 hz).1.1 h)

theorem Pi_Ty (hA : Ty A) (hB : ∀ x ∈ A, Ty (B x)) : Ty (Pi A B) := by
  have hs := small_Pi (Nat.le_refl _) hA.1 fun x hx => (hB x hx).1
  have e : Pi A B = code (Raw.coll (IsPi A B)) := ite_eq_left ⟨hA, hB⟩
  have key {z z' : M.V} (hz : z ∈ Pi A B) (hz' : z' ∈ Pi A B) : ∀ xs, aps z xs = empty → aps z' xs = empty := by
    intro xs e
    cases xs with
    | nil =>
      refine Pi_empty hz' fun x hx => ((hB x hx).2.2 _ (ap_mem_Pi hz hx) _ (ap_mem_Pi hz' hx) []).1 ?_
      show ap z x = empty
      rw [show z = empty from e, ap_empty]
    | cons x xs =>
      by_cases hx : x ∈ A
      · exact ((hB x hx).2.2 _ (ap_mem_Pi hz hx) _ (ap_mem_Pi hz' hx) xs).1 e
      · have : ap z' x = empty := Classical.byContradiction fun hn => hx (ap_dom hz' hn)
        show aps (ap z' x) xs = _
        rw [this, aps_empty]
  exact e ▸ code_Ty (Small.top (Nat.le_refl _) hs) (e ▸ fun z hz z' hz' xs => ⟨key hz hz' xs, key hz' hz xs⟩)
end

/-! ### Universes -/

noncomputable def zero : M.V := code empty
noncomputable def one : M.V := code (Raw.single empty)

theorem zero_mem {n : Nat} (hn : n ≤ M.N) : (zero : M.V) ∈ᵣ M.W n := code_mem hn (Raw.empty_mem hn)
theorem one_mem {n : Nat} (hn : n ≤ M.N) : (one : M.V) ∈ᵣ M.W n := code_mem hn (Raw.single_mem hn (Raw.empty_mem hn))
theorem not_mem_zero {x : M.V} : ¬ x ∈ (zero : M.V) := fun h => Raw.not_mem_empty ((mem_code Raw.Top.empty).1 h)
theorem mem_one {x : M.V} : x ∈ (one : M.V) ↔ x = empty :=
  (mem_code (Raw.single_top Raw.Top.empty)).trans (Raw.mem_single Raw.Top.empty)

theorem Ty_of_empty {A : M.V} (hA : Raw.Top A) (h : ∀ x ∈ code A, x = empty) : Ty (code A) :=
  code_Ty hA fun z hz z' hz' xs => by rw [h z hz, h z' hz']

def IsU (n : Nat) (A : M.V) : Prop := A ∈ᵣ M.W n ∧ Ty A

noncomputable def rawU : Nat → M.V
  | 0 => Raw.two zero one
  | n + 1 => Raw.coll (IsU n)

noncomputable def U (k : Nat) : M.V := code (rawU k)

theorem small_U {n : Nat} (hn : n < M.N) : Small (n + 1) (IsU n : M.V → Prop) :=
  (Raw.mem_W_iff.1 (M.tower hn)).sub hn fun _ h => h.1

theorem rawU_mem {k : Nat} (hk : k ≤ M.N) : (rawU k : M.V) ∈ᵣ M.W k := by
  cases k with
  | zero => exact Raw.two_mem hk (zero_mem hk) (one_mem hk)
  | succ k => exact (small_U hk).coll_mem

theorem rawU_top {k : Nat} (hk : k ≤ M.N) : Raw.Top (rawU k : M.V) := Raw.W_mono (Nat.le_refl _) hk (rawU_mem hk)

theorem mem_U_zero {x : M.V} : x ∈ (U 0 : M.V) ↔ x = zero ∨ x = one :=
  (mem_code (rawU_top (Nat.zero_le _))).trans (Raw.mem_two (zero_mem (Nat.le_refl _)) (one_mem (Nat.le_refl _)))

theorem mem_U_succ {n : Nat} (hn : n < M.N) {A : M.V} : A ∈ (U (n + 1) : M.V) ↔ IsU n A :=
  (mem_code (rawU_top hn)).trans (Raw.Small.mem (small_U hn))

theorem U_zero_sub {x y : M.V} (hx : x ∈ (U 0 : M.V)) (hy : y ∈ x) : y = empty := by
  rcases mem_U_zero.1 hx with rfl | rfl
  · exact (not_mem_zero hy).elim
  · exact mem_one.1 hy

theorem mem_U_zero_of {A : M.V} (h : ∀ y, y ∈ᵣ A → y = empty) : code A ∈ (U 0 : M.V) := by
  by_cases e : empty ∈ᵣ A
  · exact mem_U_zero.2 (.inr (congrArg code (Raw.ext' fun z =>
      ⟨fun hz => (Raw.mem_single Raw.Top.empty).2 (h z hz), fun hz => (Raw.mem_single Raw.Top.empty).1 hz ▸ e⟩)))
  · exact mem_U_zero.2 (.inl (congrArg code (Raw.eq_empty fun z hz => e (h z hz ▸ hz))))

/-- Elements of `U k` lie in `W n` when `k ≤ n + 1`. -/
theorem U_sub_W {k n : Nat} (hn : n < M.N) (hk : k ≤ n + 1) {A : M.V} (h : A ∈ (U k : M.V)) : A ∈ᵣ M.W n := by
  cases k with
  | zero => rcases mem_U_zero.1 h with rfl | rfl <;> first | exact zero_mem (by omega) | exact one_mem (by omega)
  | succ k => exact Raw.W_mono (by omega) (by omega) ((mem_U_succ (by omega)).1 h).1

theorem U_Ty {k : Nat} (hk : k ≤ M.N) {A : M.V} (h : A ∈ (U k : M.V)) : Ty A := by
  cases k with
  | zero =>
    rcases mem_U_zero.1 h with rfl | rfl
    · exact Ty_of_empty Raw.Top.empty fun _ h => (not_mem_zero h).elim
    · exact Ty_of_empty (Raw.single_top Raw.Top.empty) fun _ h => mem_one.1 h
  | succ k => exact ((mem_U_succ hk).1 h).2

theorem U_mono {k m : Nat} (hm : m ≤ M.N) (hk : k ≤ m) {A : M.V} (h : A ∈ (U k : M.V)) : A ∈ (U m : M.V) := by
  cases m with
  | zero => cases Nat.le_zero.1 hk; exact h
  | succ m => exact (mem_U_succ hm).2 ⟨U_sub_W hm hk h, U_Ty (by omega) h⟩

/-- Small enough for the universe `U k`. -/
def SmallU : Nat → (M.V → Prop) → Prop
  | 0, C => ∀ y, C y → y = empty
  | m + 1, C => Small m C

theorem SmallU.small {k : Nat} (hk : k ≤ M.N) {C : M.V → Prop} (h : SmallU k C) : Small M.N C := by
  cases k with
  | zero => exact (Raw.small_one (Nat.le_refl _) (Raw.empty_mem (Nat.le_refl _))).sub (Nat.le_refl _) h
  | succ m => exact Raw.Small.mono (Nat.le_refl _) (by omega) h

/-- A small collection of related values is a type of its level. -/
theorem small_mem_U {k : Nat} (hk : k ≤ M.N) {C : M.V → Prop} (h : SmallU k C) (ht : ∀ y y', C y → C y' → Rel y y') :
    coll C ∈ (U k : M.V) := by
  have hs := SmallU.small hk h
  cases k with
  | zero => exact mem_U_zero_of fun y hy => h y ((Raw.Small.mem hs).1 hy)
  | succ m =>
    have hm := fun {y} => mem_coll (Nat.le_refl _) hs (y := y)
    exact (mem_U_succ hk).2 ⟨code_mem (by omega) (Raw.Small.coll_mem (n := m) h),
      code_Ty (Small.top (Nat.le_refl _) hs) fun z hz z' hz' => ht z z' (hm.1 hz) (hm.1 hz')⟩

theorem U_mem_U {k : Nat} (hk : k < M.N) : (U k : M.V) ∈ (U (k + 1) : M.V) := by
  have hle := Nat.le_of_lt hk
  exact (mem_U_succ hk).2 ⟨code_mem hle (rawU_mem hle), code_Ty (rawU_top hle) fun X hX Y hY => (U_Ty hle hX).rel (U_Ty hle hY)⟩

theorem Pi_mem_U {a b : Nat} {A : M.V} {B : M.V → M.V} (ha : a ≤ M.N) (hb : b ≤ M.N) (hA : A ∈ (U a : M.V))
    (hB : ∀ x ∈ A, B x ∈ (U b : M.V)) : Pi A B ∈ (U (if b = 0 then 0 else Nat.max a b) : M.V) := by
  have h1 := U_Ty ha hA
  have h2 := fun x hx => U_Ty hb (hB x hx)
  have hT := Pi_Ty h1 h2
  have hs := small_Pi (Nat.le_refl _) h1.1 fun x hx => (h2 x hx).1
  split
  · subst b
    have e : Pi A B = code (Raw.coll (IsPi A B)) := ite_eq_left ⟨h1, h2⟩
    rw [e]
    refine mem_U_zero_of fun z hz => ?_
    have hz := mem_Pi.2 ((Raw.Small.mem hs).1 hz)
    exact Pi_empty hz fun x hx => U_zero_sub (hB x hx) (ap_mem_Pi hz hx)
  · obtain ⟨m, hm⟩ : ∃ m, Nat.max a b = m + 1 := ⟨Nat.max a b - 1, by have : b ≤ Nat.max a b := Nat.le_max_right a b; generalize Nat.max a b = m at *; omega⟩
    have h3 : Nat.max a b ≤ M.N := Nat.max_le.2 ⟨ha, hb⟩
    have ha' : a ≤ Nat.max a b := Nat.le_max_left a b
    have hb' : b ≤ Nat.max a b := Nat.le_max_right a b
    rw [hm] at h3 ha' hb' ⊢
    refine (mem_U_succ h3).2 ⟨?_, hT⟩
    rw [Pi, ite_eq_left ⟨h1, h2⟩]
    exact code_mem (by omega) (Raw.Small.coll_mem (small_Pi (by omega) (U_sub_W h3 ha' hA) fun x hx => U_sub_W h3 hb' (hB x hx)))

/-! ### Data -/

/-- Constructor number `k` applied to the fields `vs`. -/
noncomputable def data (k : Nat) (vs : List M.V) : M.V := code (Raw.data k vs)

noncomputable def field (i : Nat) (x : M.V) : M.V := Raw.ap (Raw.El x) (num (i + 1))

theorem field_empty {i : Nat} : field i (empty : M.V) = empty := by
  rw [field, Raw.El_no_single Raw.Top.empty fun _ h => (Raw.not_mem_empty h).elim]; exact Raw.ap_empty

section
variable {k : Nat} {vs : List M.V} (h : ∀ x ∈ vs, Top x)
include h
theorem data_top : Top (data k vs) := code_top (Raw.data_top h)

theorem field_data {i : Nat} {x : M.V} (hx : vs[i]? = some x) : field i (data k vs) = x := by
  rw [field, data, show Raw.El (code _) = _ from El_code (Raw.data_top h)]; exact Raw.ap_data_succ h hx

end

theorem data_inj {k k' : Nat} {vs vs' : List M.V} (h : ∀ x ∈ vs, Top x) (h' : ∀ x ∈ vs', Top x)
    (e : data k vs = data k' vs') : k = k' ∧ (vs.length = vs'.length → vs = vs') :=
  Raw.data_inj h h' (code_inj (Raw.data_top h) (Raw.data_top h') e)

end Model
end OwnTheory
