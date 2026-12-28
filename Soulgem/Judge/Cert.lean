module

public import Soulgem.Judge.Laws

/-! Equations at open variables, their instances, and rewriting with them. -/

@[expose] public section

namespace Soulgem

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} {S : Set Name}

/-- `a` has the type `A` in every world that knows its parts. -/
def Always (B : Judge Φ) (a A : Tree) : Prop := Supp B a A ∧ ∀ w : World B, w.Sat a → w.HasType a A

def Tree.at_ (as : List Tree) (x : Nat × Tree) : Tree := as.getD x.1 (.sort .zero)

open Tree

def World.Ok (S : Set Name) (Ts : List Tree) (w : World B) : Prop :=
  w.Declares S ∧ ∀ i T, Ts[i]? = some T → w.HasType (.atom i T) T

def NTy (B : Judge Φ) (S : Set Name) (Ts : List Tree) (a A : Tree) : Prop := ∀ w : World B, w.Ok S Ts → w.HasType a A

def Cv (B : Judge Φ) (S : Set Name) (Ts : List Tree) (a b : Tree) : Prop := ∀ w : World B, w.Ok S Ts → w.DefEq a b

def Covers (Ts : List Tree) (t : Tree) : Prop := ∀ x ∈ t.atoms, Ts[x.1]? = some x.2

theorem World.Ok.sat {Ts : List Tree} {w : World B} (h : w.Ok S Ts) {t : Tree} (ha : Covers Ts t)
    (hc : ∀ w : World B, w.Declares S → w.Declares (t.consts Φ)) : w.Sat t :=
  ⟨hc w h.1, fun x hx => h.2 x.1 x.2 (ha x hx)⟩

theorem NTy.of_always {Ts : List Tree} {a A : Tree} (h : Always B a A) (ha : Covers Ts a)
    (hc : ∀ w : World B, w.Declares S → w.Declares (a.consts Φ)) : NTy B S Ts a A :=
  fun w hw => h.2 w (hw.sat ha hc)

theorem World.sat_app {w : World B} {f a : Tree} : w.Sat (.app f a) ↔ w.Sat f ∧ w.Sat a :=
  ⟨fun h => ⟨⟨fun c hc => h.1 c (.inl hc), fun x hx => h.2 x (.inl hx)⟩,
      ⟨fun c hc => h.1 c (.inr hc), fun x hx => h.2 x (.inr hx)⟩⟩,
    fun ⟨h1, h2⟩ => ⟨fun c hc => hc.elim (h1.1 c) (h2.1 c), fun x hx => hx.elim (h1.2 x) (h2.2 x)⟩⟩

variable [B.Lawful] {Ts Us : List Tree} {a b c f g A C : Tree}

namespace Cv

theorem symm (h : Cv B S Ts a b) : Cv B S Ts b a := fun w hw => Judge.Lawful.symm (h w hw)

theorem trans (h1 : Cv B S Ts a b) (h2 : Cv B S Ts b c) : Cv B S Ts a c := fun w hw => Judge.Lawful.trans (h1 w hw) (h2 w hw)

theorem left (h : Cv B S Ts a b) : Cv B S Ts a a := h.trans h.symm

end Cv

theorem NTy.refl (h : NTy B S Ts a A) : Cv B S Ts a a := fun w hw => Judge.Lawful.refl (.inl ⟨_, h w hw⟩)

theorem NTy.regular (h : NTy B S Ts a A) : Cv B S Ts A A := fun w hw => Judge.Lawful.refl (.inr (Judge.Lawful.regular (h w hw)))

theorem NTy.conv (h : NTy B S Ts a A) (e : Cv B S Ts A C) : NTy B S Ts a C := fun w hw => Judge.Lawful.conv (h w hw) (e w hw)

theorem Cv.ty (e : Cv B S Ts a b) (h : NTy B S Ts b A) : NTy B S Ts a A := fun w hw => term (Judge.Lawful.symm (e w hw)) (h w hw)

theorem inst_ok {as : List Tree} (h : List.Forall₂ (fun a T => NTy B S Us a (T.sub (at_ as))) as Ts) {w : World B} (hw : w.Ok S Us) :
    ∃ w' : World B, w'.Ok S Ts ∧ ∀ t A : Tree, (w'.HasType t A ↔ w.HasType (t.sub (at_ as)) (A.sub (at_ as))) ∧
      (w'.DefEq t A ↔ w.DefEq (t.sub (at_ as)) (A.sub (at_ as))) := by
  obtain ⟨hl, h⟩ := List.forall₂_iff_get.mp h
  have ty : ∀ x, w.IsTyped (at_ as x) := fun x => by
    rcases Nat.lt_or_ge x.1 as.length with hx | hx
    · rw [show at_ as x = as[x.1] by simp [at_, hx]]; exact .inl ⟨_, h x.1 hx (hl ▸ hx) w hw⟩
    · rw [show at_ as x = .sort .zero by simp [at_, List.getD, hx]]; exact .inl ⟨_, Judge.Lawful.sort room_zero⟩
  obtain ⟨w', h1, h2⟩ := revalue (w := w) (at_ as)
  have h2 := fun t A => h2 t A fun x _ => ty x
  refine ⟨w', ⟨fun c hc => (h1 c).mpr (hw.1 c hc), fun i T hT => (h2 _ _).1.mpr ?_⟩, h2⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hT
  have := h i (hl ▸ hi) hi w hw
  rwa [Tree.sub, show at_ as (i, Ts[i]) = as[i]'(hl ▸ hi) by simp [at_, hl ▸ hi]]

theorem Cv.inst (h : Cv B S Ts a b) (as : List Tree) (hs : List.Forall₂ (fun a T => NTy B S Us a (T.sub (at_ as))) as Ts) :
    Cv B S Us (a.sub (at_ as)) (b.sub (at_ as)) := fun _ hw =>
  let ⟨w', hk, e⟩ := inst_ok hs hw; (e a b).2.mp (h w' hk)

theorem NTy.inst (h : NTy B S Ts a A) (as : List Tree) (hs : List.Forall₂ (fun a T => NTy B S Us a (T.sub (at_ as))) as Ts) :
    NTy B S Us (a.sub (at_ as)) (A.sub (at_ as)) := fun _ hw =>
  let ⟨w', hk, e⟩ := inst_ok hs hw; (e a A).1.mp (h w' hk)

inductive Rw (B : Judge Φ) (S : Set Name) (Ts : List Tree) : Tree → Tree → Prop
  | refl (t : Tree) : Rw B S Ts t t
  | of {t u : Tree} : Cv B S Ts t u → Rw B S Ts t u
  | app {f g a b : Tree} : Rw B S Ts f g → Rw B S Ts a b → Rw B S Ts (.app f a) (.app g b)
  | proj {a b : Tree} (T : Name) (i : Nat) : Rw B S Ts a b → Rw B S Ts (.proj T i a) (.proj T i b)

theorem Rw.sound (h : Rw B S Ts a b) (w : World B) (hw : w.Ok S Ts) : w.IsTyped a → w.DefEq a b := by
  induction h with
  | refl t => exact Judge.Lawful.refl
  | of e => exact fun _ => e w hw
  | app _ _ hf ha => exact fun h => app_eq h (hf (.inl (app_parts h).1)) (ha (.inl (app_parts h).2))
  | proj T i _ ih => exact fun h => proj_eq h (ih (.inl (proj_major h)))

theorem Cv.rw (h : Cv B S Ts c a) (r : Rw B S Ts a b) : Cv B S Ts c b := fun w hw =>
  Judge.Lawful.trans (h w hw) (r.sound w hw (Judge.Lawful.left (Judge.Lawful.symm (h w hw))))

theorem NTy.rw (h : NTy B S Ts a A) (r : Rw B S Ts A C) : NTy B S Ts a C := h.conv (h.regular.rw r)

theorem Cv.red (h : Cv B S [] a b) (hb : b.atoms = ∅) (hS : ∀ w : World B, w.Declares (a.consts Φ) → w.Declares S)
    (hc : ∀ w : World B, w.Declares S → w.Declares (b.consts Φ)) : Red B a b :=
  ⟨⟨by simp [hb], fun w hw => hc w (hS w hw)⟩, fun w hw _ => h w ⟨hS w hw.1, by simp⟩⟩

end Soulgem
