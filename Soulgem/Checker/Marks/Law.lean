module

public import Soulgem.Checker.Equality.Same
public import Soulgem.Theory.Blocks.Stored
public import Soulgem.Checker.Evaluate.ApplyOk
public import Soulgem.Checker.Infer.Redex

/-! An argument of a constant is a proof when the declared type of the head of its domain ends in `Prop` after as many
arguments as the head gets. -/

@[expose] public section

namespace Soulgem

open Judge.Lawful

variable {Φ : Table}

inductive Ends (l : RawLevel) : Nat → Tree → Prop
  | sort : Ends l 0 (.sort l)
  | pi {k A b} : Ends l k b → Ends l (k + 1) (.pi A b)

inductive DomAt : Tree → Nat → Tree → Prop
  | zero {D b} : DomAt (.pi D b) 0 D
  | succ {A b k D} : DomAt b k D → DomAt (.pi A b) (k + 1) D

inductive PropForm (Φ : Table) (V : Nat → Nat → Prop) : Nat → Tree → Prop
  | pi {d A b} : PropForm Φ V (d + 1) b → PropForm Φ V d (.pi A b)
  | const {d c ls ps A} {as : List Tree} : Φ.typeOf c = some (ps, A) → Ends .zero as.length A →
      PropForm Φ V d ((Tree.const c ls).apps as)
  | at {d c u A} {as : List Tree} : Φ.typeOf c = some ([u], A) → Ends (.param u) as.length A →
      PropForm Φ V d ((Tree.const c [.zero]).apps as)
  | var {d r} {as : List Tree} : V r as.length → PropForm Φ V d ((Tree.bvar (d + r)).apps as)

def ProofAt (Φ : Table) (A : Tree) (j : Nat) : Prop := ∃ D, DomAt A j D ∧
  PropForm Φ (fun r k => ∃ S, r < j ∧ DomAt A (j - 1 - r) S ∧ Ends .zero k S) 0 D

theorem Ends.instL {l : RawLevel} {k : Nat} {t : Tree} (h : Ends l k t) (ps ls) :
    Ends (l.subst ps ls) k (t.instL ps ls) := by
  induction h with
  | sort => exact .sort
  | pi _ ih => exact .pi ih

theorem DomAt.instL {k : Nat} {t D : Tree} (h : DomAt t k D) (ps ls) : DomAt (t.instL ps ls) k (D.instL ps ls) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem PropForm.instL {V V' : Nat → Nat → Prop} (hV : ∀ r k, V r k → V' r k) {d : Nat} {t : Tree} (h : PropForm Φ V d t)
    (ps ls) : PropForm Φ V' d (t.instL ps ls) := by
  induction h with
  | pi _ ih => exact .pi ih
  | const h1 h2 => rw [Tree.instL_applied]; exact .const h1 (by simpa using h2)
  | «at» h1 h2 => rw [Tree.instL_applied]; exact .at h1 (by simpa using h2)
  | var h1 => rw [Tree.instL_applied]; exact .var (by simpa using hV _ _ h1)

theorem Ends.instAt {l : RawLevel} {k : Nat} {t : Tree} (h : Ends l k t) (a : Tree) : ∀ d, Ends l k (Tree.instAt a d t) := by
  induction h with
  | sort => exact fun _ => .sort
  | pi _ ih => exact fun d => .pi (ih (d + 1))

theorem Ends.close {l : RawLevel} {k : Nat} {t : Tree} (h : Ends l k t) (ρ : Nat → Tree) : ∀ d, Ends l k (t.close ρ d) := by
  induction h with
  | sort => exact fun _ => .sort
  | pi _ ih => exact fun d => .pi (ih (d + 1))

theorem DomAt.consts {k : Nat} {t D : Tree} (h : DomAt t k D) : D.consts Φ ⊆ t.consts Φ := by
  induction h with
  | zero => exact Set.subset_union_left
  | succ _ ih => exact ih.trans Set.subset_union_right

/-- A form uses at most one variable. -/
theorem PropForm.one {V : Nat → Nat → Prop} {d : Nat} {t : Tree} (h : PropForm Φ V d t) :
    ∃ r₀ k₀, PropForm Φ (fun r k => V r k ∧ r = r₀ ∧ k = k₀) d t := by
  induction h with
  | pi _ ih => obtain ⟨r, k, h⟩ := ih; exact ⟨r, k, .pi h⟩
  | const h1 h2 => exact ⟨0, 0, .const h1 h2⟩
  | «at» h1 h2 => exact ⟨0, 0, .at h1 h2⟩
  | @var d r as h => exact ⟨r, as.length, .var ⟨h, rfl, rfl⟩⟩

section
variable {B : Judge Φ} [B.Lawful] {w : World B}

theorem ends_apps : ∀ {as : List Tree} {f F : Tree}, w.HasType f F → Ends .zero as.length F → w.IsTyped (f.apps as) →
    w.HasType (f.apps as) (.sort .zero)
  | [], _, _, h, .sort, _ => h
  | a :: as, _, _, h, .pi hk, ht => ends_apps (as := as) (h.app_of (World.IsTyped.head (us := as) ht)) (hk.instAt a 0) ht

theorem args_typed {us : List Tree} : ∀ {f F : Tree} {ρ : Nat → Tree}, (∀ j, (ρ j).Closed) → w.HasType f (F.close ρ 0) →
    w.IsTyped (f.apps us) → ∀ {j D} (hj : j < us.length), DomAt F j D → w.HasType us[j] (D.close (R.pushT (us.take j) ρ) 0) := by
  induction us with
  | nil => exact fun _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)
  | cons u us ih =>
    intro f F ρ hρ hf ht j D hj hD
    have hu := World.IsTyped.head (us := us) (f := .app f u) ht
    cases hD with
    | zero => exact World.HasType.arg hf hu
    | @succ _ b j _ hD =>
      have h1 := hf.app_of hu
      rw [Tree.inst_close hρ] at h1
      exact ih (closed_push (closed (.inl (app_parts hu).2)) hρ) h1 ht (Nat.lt_of_succ_lt_succ hj) hD

theorem pushT_take {us : List Tree} {ρ : Nat → Tree} : ∀ {j r : Nat} (hj : j ≤ us.length) (hr : r < j),
    R.pushT (us.take j) ρ r = us[j - 1 - r]
  | j + 1, r, hj, hr => by
    rw [List.take_succ_eq_append_getElem hj, R.pushT, List.foldl_append]
    cases r with
    | zero => rfl
    | succ r =>
      refine (pushT_take (Nat.le_of_succ_le hj) (Nat.lt_of_succ_lt_succ hr)).trans ?_
      congr 1; omega

theorem ends_type (law : ConstLaw B) {c : Name} {ps A ls} {as : List Tree} (hc : Φ.typeOf c = some (ps, A)) (hd : B.Declared w.at_ (Φ.home c))
    (h : Ends .zero as.length (A.instL ps ls)) (ht : w.IsType ((Tree.const c ls).apps as)) :
    w.HasType ((Tree.const c ls).apps as) (.sort .zero) := by
  have h1 := World.IsTyped.up (ty_typed ht)
  have h2 : w.up.IsElem (.const c ls) := by
    obtain ⟨T, h1⟩ := h1
    cases as with
    | nil => exact ⟨T, h1⟩
    | cons a as => exact (app_parts (World.IsTyped.head (us := as) (.inl ⟨T, h1⟩))).1
  have hs : w.up.Sat (.const c ls) := ⟨fun a ha => by cases ha; exact declared_up hd, fun _ h => h.elim⟩
  exact (ends_apps ((law c ps A ls hc).2 _ hs h2) h (.inl h1)).prop_down ht

theorem PropForm.prop (law : ConstLaw B) {V : Nat → Nat → Prop} {r₀ k₀ d : Nat} {D : Tree}
    (h : PropForm Φ (fun r k => V r k ∧ r = r₀ ∧ k = k₀) d D) :
    ∀ {w : World B} {ρ : Nat → Tree}, (∀ j, (ρ j).Closed) → w.Declares (D.consts Φ) → w.IsType (D.close ρ 0) →
      (V r₀ k₀ → ∃ S, w.HasType (ρ (d + r₀)) S ∧ Ends .zero k₀ S) → w.HasType (D.close ρ 0) (.sort .zero) := by
  induction h with
  | @pi d A b _ ih =>
    intro w ρ hρ hc ht hV
    have hA : w.IsType (A.close ρ 0) := pi_dom (ty_typed ht)
    obtain ⟨S, hS⟩ : ∃ S, V r₀ k₀ → w.HasType (ρ (d + r₀)) S ∧ Ends .zero k₀ S := by
      by_cases h : V r₀ k₀
      · obtain ⟨S, h'⟩ := hV h; exact ⟨S, fun _ => h'⟩
      · exact ⟨.bvar 0, fun h' => absurd h' h⟩
    obtain ⟨k, f1, f2⟩ := Tree.exists_fresh (A.close ρ 0) (b.close ρ 1) (.app (ρ (d + r₀)) S)
    have hb := pi_body hA (ty_typed ht) hA.refl f1
    rw [Tree.inst_close hρ] at hb
    have h1 := ih (closed_push (closed_atom _ _) hρ) ((World.push_declares hA).mpr fun c h => hc c (.inr h)) hb fun h => by
      rw [Nat.add_right_comm]
      exact ⟨S, World.push_has hA (fun h => f2 (.inl h)) (fun h => f2 (.inr h)) (hS h).1, (hS h).2⟩
    rw [← Tree.inst_close hρ] at h1
    exact term (symm (Judge.Lawful.pi hA hA.refl f1 (ty_sort h1))) (fn_prop h1)
  | @const _ c ls ps A as h1 h2 =>
    intro w ρ _ hc ht _
    rw [Tree.close_apps] at ht ⊢
    exact ends_type law h1 (hc _ (Tree.consts_head _ _ rfl)) (by simpa [RawLevel.subst] using h2.instL ps ls) ht
  | @«at» _ c u A as h1 h2 =>
    intro w ρ _ hc ht _
    rw [Tree.close_apps] at ht ⊢
    exact ends_type law h1 (hc _ (Tree.consts_head _ _ rfl)) (by simpa [RawLevel.subst] using h2.instL [u] [.zero]) ht
  | @var d r as h =>
    intro w ρ _ _ ht hV
    obtain ⟨hv, rfl, rfl⟩ := h
    obtain ⟨S, h1, h2⟩ := hV hv
    rw [Tree.close_apps] at ht ⊢
    exact (ends_apps (World.up_hasType h1) (by simpa using h2) (.inl (World.IsTyped.up (ty_typed ht)))).prop_down ht

theorem ProofAt.isProof (law : ConstLaw B) {c : Name} {ps A} (hc : Φ.typeOf c = some (ps, A)) {j : Nat} (h : ProofAt Φ A j)
    (w : World B) (vs : List RawLevel) (us : List Tree) (hw : w.Good ((Tree.const c vs).apps us)) (hj : j < us.length) :
    w.IsProof us[j] := by
  obtain ⟨D, h1, h2⟩ := h
  have hd : B.Declared w.at_ (Φ.home c) := hw.1.1 _ (Tree.consts_head _ _ rfl)
  have hs : w.Sat (.const c vs) := ⟨fun a ha => by cases ha; exact hd, fun _ h => h.elim⟩
  have he : w.IsElem (.const c vs) := by
    cases us with
    | nil => exact absurd hj (Nat.not_lt_zero _)
    | cons u us => exact (app_parts (World.IsTyped.head (us := us) hw.2)).1
  have hA := (law c ps A vs hc).2 w hs he
  have cA := closed (ty_typed (regular hA))
  let ρ : Nat → Tree := fun _ => .sort .zero
  have cρ : ∀ j, (ρ j).Closed := fun _ _ h => h
  have hA' : w.HasType (.const c vs) ((A.instL ps vs).close ρ 0) := by rwa [Tree.close_closed ρ _ 0 fun j hj => absurd hj (cA j)]
  have at' {i S} (hi : i < us.length) (h : DomAt A i S) := args_typed cρ hA' hw.2 hi (h.instL ps vs)
  have cu : ∀ u ∈ us, u.Closed := fun u hu => closed (.inl (World.IsTyped.arg hw.2 u hu))
  have hD := at' hj h1
  obtain ⟨r₀, k₀, h2⟩ := h2.one
  refine ⟨_, (h2.instL (fun _ _ h => h) ps vs).prop law (R.closed_pushT (fun u hu => cu u (List.mem_of_mem_take hu)) cρ)
    (fun a ha => ((law c ps A vs hc).1.sat hs).1 a ((h1.instL ps vs).consts ha)) (regular hD) fun ⟨S, hr, h8, h9⟩ => ?_, hD⟩
  rw [Nat.zero_add, pushT_take (Nat.le_of_lt hj) hr]
  exact ⟨_, at' (by omega) h8, (h9.instL ps vs).close _ 0⟩

end

end Soulgem
