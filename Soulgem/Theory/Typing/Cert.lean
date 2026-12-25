module

public import Soulgem.Theory.Typing.Native

/-! Equations at open variables, their instances, and rewriting with them. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {S : Set Name}

namespace Tree

def at_ (as : List Tree) (x : Nat × Tree) : Tree := as.getD x.1 (.sort .zero)

end Tree

open Tree

def World.Ok (S : Set Name) (Ts : List Tree) (w : World B) : Prop :=
  w.Declares S ∧ ∀ i T, Ts[i]? = some T → w.HasType (.atom i T) T

def NTy (B : Blocks Φ) (S : Set Name) (Ts : List Tree) (a A : Tree) : Prop :=
  ∀ w : World B, w.Ok S Ts → w.HasType a A

def Cv (B : Blocks Φ) (S : Set Name) (Ts : List Tree) (a b : Tree) : Prop :=
  ∀ w : World B, w.Ok S Ts → ∃ (A : Expr w.ζ w.ℓ w.n) (a' b' : Expr w.ζ w.ℓ w.n),
    w.tr a = some a' ∧ w.tr b = some b' ∧ w.env[w.Γ] ⊢ a' ≡ b' : A

variable {Ts Us : List Tree} {a b c f g A C : Tree}

namespace Cv

theorem symm (h : Cv B S Ts a b) : Cv B S Ts b a := fun w hw =>
  let ⟨A, a', b', ha, hb, e⟩ := h w hw
  ⟨A, b', a', hb, ha, e.symm⟩

theorem trans (h1 : Cv B S Ts a b) (h2 : Cv B S Ts b c) : Cv B S Ts a c := fun w hw => by
  obtain ⟨A, a', b', ha, hb, e1⟩ := h1 w hw
  obtain ⟨C, b'', c', hb', hc, e2⟩ := h2 w hw
  rw [hb] at hb'; cases hb'
  exact ⟨A, a', c', ha, hc, e1.trans (e2.retype w.builds.envWF w.ctxWF e1.right)⟩

theorem left (h : Cv B S Ts a b) : Cv B S Ts a a := h.trans h.symm

end Cv

theorem NTy.refl (h : NTy B S Ts a A) : Cv B S Ts a a := fun w hw =>
  let ⟨a', A', ha, _, e⟩ := h w hw
  ⟨A', a', a', ha, ha, e⟩

theorem NTy.regular (h : NTy B S Ts a A) : Cv B S Ts A A := fun w hw =>
  let ⟨_, A', _, hA, e⟩ := h w hw
  let ⟨l, hl⟩ := e.regular
  ⟨.sort l, A', A', hA, hA, hl⟩

theorem NTy.conv (h : NTy B S Ts a A) (e : Cv B S Ts A C) : NTy B S Ts a C := fun w hw => by
  obtain ⟨a', A', ha, hA, h1⟩ := h w hw
  obtain ⟨T, A'', C', hA', hC, h2⟩ := e w hw
  rw [hA] at hA'; cases hA'
  obtain ⟨l, hl⟩ := h1.regular
  exact ⟨a', C', ha, hC, .defeqDF (h2.retype w.builds.envWF w.ctxWF hl) h1⟩

theorem Cv.ty (e : Cv B S Ts a b) (h : NTy B S Ts b A) : NTy B S Ts a A := fun w hw => by
  obtain ⟨b', A', hb, hA, h1⟩ := h w hw
  obtain ⟨T, a', b'', ha, hb', h2⟩ := e w hw
  rw [hb] at hb'; cases hb'
  exact ⟨a', A', ha, hA, (h2.symm.retype w.builds.envWF w.ctxWF h1).right⟩

theorem inst_ok {as : List Tree} (h : List.Forall₂ (fun a T => NTy B S Us a (T.sub (at_ as))) as Ts)
    {w : World B} (hw : w.Ok S Us) :
    (∀ t : Tree, (w.at (at_ as)).tr t = w.tr (t.sub (at_ as))) ∧ (w.at (at_ as)).Ok S Ts := by
  have tr : ∀ t : Tree, (w.at (at_ as)).tr t = w.tr (t.sub (at_ as)) := fun t =>
    (go_sub (interp B w.env w.place w.lv) t (at_ as) w.val (fun x => w.tr (at_ as x)) []
      fun x _ => by
        have : ∃ e, w.tr (at_ as x) = some e := by
          unfold at_
          rcases Nat.lt_or_ge x.1 as.length with hx | hx
          · have := (List.forall₂_iff_get.mp h).2 x.1 hx ((List.forall₂_iff_get.mp h).1 ▸ hx) w hw
            obtain ⟨a', _, ha, _⟩ := this
            exact ⟨a', by simpa [hx] using ha⟩
          · exact ⟨.sort .zero, by simp [List.getD, hx, World.tr, go, interp, RawLevel.eval]⟩
        obtain ⟨e, he⟩ := this
        exact ⟨e, he, he⟩).symm
  refine ⟨tr, hw.1, fun i T hT => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hT
  have hl := (List.forall₂_iff_get.mp h).1
  obtain ⟨a', A', ha, hA, e⟩ := (List.forall₂_iff_get.mp h).2 i (hl ▸ hi) hi w hw
  refine ⟨a', A', (tr _).trans ?_, (tr _).trans hA, e⟩
  have e : at_ as (i, Ts[i]) = as[i]'(hl ▸ hi) := by simp [at_, hl ▸ hi]
  exact (congrArg w.tr e).trans ha

theorem Cv.inst (h : Cv B S Ts a b) (as : List Tree)
    (hs : List.Forall₂ (fun a T => NTy B S Us a (T.sub (at_ as))) as Ts) :
    Cv B S Us (a.sub (at_ as)) (b.sub (at_ as)) := fun w hw => by
  obtain ⟨tr, hok⟩ := inst_ok hs hw
  obtain ⟨A, a', b', ha, hb, e⟩ := h _ hok
  exact ⟨A, a', b', (tr a).symm.trans ha, (tr b).symm.trans hb, e⟩

theorem NTy.inst (h : NTy B S Ts a A) (as : List Tree)
    (hs : List.Forall₂ (fun a T => NTy B S Us a (T.sub (at_ as))) as Ts) :
    NTy B S Us (a.sub (at_ as)) (A.sub (at_ as)) := fun w hw => by
  obtain ⟨tr, hok⟩ := inst_ok hs hw
  obtain ⟨a', A', ha, hA, e⟩ := h _ hok
  exact ⟨a', A', (tr a).symm.trans ha, (tr A).symm.trans hA, e⟩

inductive Rw (B : Blocks Φ) (S : Set Name) (Ts : List Tree) : Tree → Tree → Prop
  | refl (t : Tree) : Rw B S Ts t t
  | of {t u : Tree} : Cv B S Ts t u → Rw B S Ts t u
  | app {f g a b : Tree} : Rw B S Ts f g → Rw B S Ts a b → Rw B S Ts (.app f a) (.app g b)
  | proj {a b : Tree} (T : Name) (i : Nat) : Rw B S Ts a b → Rw B S Ts (.proj T i a) (.proj T i b)

theorem Rw.sound (h : Rw B S Ts a b) (w : World B) (hw : w.Ok S Ts) :
    ∀ a' A, w.tr a = some a' → w.env[w.Γ] ⊢ a' : A →
      ∃ b', w.tr b = some b' ∧ w.env[w.Γ] ⊢ a' ≡ b' : A := by
  induction h with
  | refl t => exact fun a' A ha hA => ⟨a', ha, hA⟩
  | of e =>
    intro a' A ha hA
    obtain ⟨T, a'', b', ha', hb, h⟩ := e w hw
    rw [ha] at ha'; cases ha'
    exact ⟨b', hb, h.retype w.builds.envWF w.ctxWF hA⟩
  | app _ _ hf ha =>
    intro e T he hT
    simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨f', e1, a', e2, rfl⟩ := he
    obtain ⟨_, _, hf', ha', ht⟩ := hT.app_inv
    obtain ⟨g', e3, h3⟩ := hf f' _ e1 hf'
    obtain ⟨b', e4, h4⟩ := ha a' _ e2 ha'
    simp only [World.tr] at e3 e4
    exact ⟨_, by simp only [World.tr, go, e3, e4]; rfl, ht.symm.conv (h3.app h4)⟩
  | proj T i _ ih =>
    intro e A he hT
    simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
    obtain ⟨e1, a', e2, rfl⟩ := he
    obtain ⟨C, ha⟩ := proj_major w.builds.envWF hT
    obtain ⟨b', e3, h3⟩ := ih a' C e2 ha
    simp only [World.tr] at e3
    exact ⟨_, by simp only [World.tr, go, e1, e3]; rfl, Defeq.proj_congr_defeq w.builds.envWF
      hT fun hT' => h3.retype w.builds.envWF w.ctxWF hT'⟩

theorem Cv.rw (h : Cv B S Ts c a) (r : Rw B S Ts a b) : Cv B S Ts c b := fun w hw => by
  obtain ⟨A, c', a', hc, ha, e⟩ := h w hw
  obtain ⟨b', hb, e'⟩ := r.sound w hw a' A ha e.right
  exact ⟨A, c', b', hc, hb, e.trans e'⟩

theorem NTy.rw (h : NTy B S Ts a A) (r : Rw B S Ts A C) : NTy B S Ts a C := h.conv (h.regular.rw r)

def Covers (Ts : List Tree) (t : Tree) : Prop := ∀ x ∈ t.atoms, Ts[x.1]? = some x.2

theorem World.Ok.sat {w : World B} (h : w.Ok S Ts) {t : Tree} (ha : Covers Ts t)
    (hc : ∀ w : World B, w.Declares S → w.Declares (t.consts Φ)) : w.Sat t :=
  ⟨hc w h.1, fun x hx => h.2 x.1 x.2 (ha x hx)⟩

theorem NTy.of_typed (h : Typed B a A) (ha : Covers Ts a)
    (hc : ∀ w : World B, w.Declares S → w.Declares (a.consts Φ)) : NTy B S Ts a A :=
  fun w hw => h.2 w (hw.sat ha hc)

theorem Cv.red (h : Cv B S [] a b) (hb : b.atoms = ∅)
    (hS : ∀ w : World B, w.Declares (a.consts Φ) → w.Declares S)
    (hc : ∀ w : World B, w.Declares S → w.Declares (b.consts Φ)) : Red B a b := by
  refine ⟨⟨by simp [hb], fun w hw => hc w (hS w hw)⟩, fun w hw a' A ha hA => ?_⟩
  obtain ⟨T, a'', b', ha', hb', e⟩ := h w ⟨hS w hw.1, by simp⟩
  rw [ha] at ha'; cases ha'
  exact ⟨b', hb', e.retype w.builds.envWF w.ctxWF hA⟩

end Soulgem
