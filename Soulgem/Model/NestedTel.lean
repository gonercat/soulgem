module

public import Soulgem.Model.NestedScope
public import Soulgem.Model.NestedTop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Nested blocks: restored telescopes and constructor parameters -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

theorem eq_of_nodup_map {α β : Type _} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a a' : α}, a ∈ l → a' ∈ l → f a' = f a → a' = a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hnd, a, a', ha, ha', h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | hx <;> rcases List.mem_cons.mp ha' with rfl | hx'
    · rfl
    · exact absurd ⟨a', hx', h⟩ hnd.1
    · exact absurd ⟨a, hx, h.symm⟩ hnd.1
    · exact eq_of_nodup_map f hnd.2 hx hx' h

theorem addFold_get {env env' : VEnv} {cs : List (Name × VConstant)}
    (h : addFold env cs = some env')
    {x : Name × VConstant} (hx : x ∈ cs) : env'.constants x.1 = some x.2 := by
  obtain ⟨hfresh, _, _, hcs, hnd, hex⟩ := addFold_spec h
  obtain ⟨ci, hci⟩ := hex x hx
  rcases hcs _ _ hci with ⟨y, hy, hyx, hyc⟩ | henv
  · rw [hci, ← hyc, eq_of_nodup_map (·.1) hnd hx hy hyx]
  · rw [hfresh x hx] at henv; cases henv

theorem addFold_dom {env env' : VEnv} {cs : List (Name × VConstant)}
    (h : addFold env cs = some env') {x : Name × VConstant} (hx : x ∈ cs) : Dom env' x.1 := by
  unfold Dom; rw [addFold_get h hx]; nofun

section CtorParams
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S

theorem _root_.Soulgem.BlockModel.Setting.ctor_params_ext {M' : CInterp V}
    (hag : ∀ x, Dom env₁ x → M' x = Setting.Mc M b x)
    {Ps : List VExpr} (hPl : Ps.length = b.nparams)
    (hPd : ∀ i < b.nparams, DefEqTy env₁ b.uvars (b.params.take i).reverse Ps[i]! b.params[i]!)
    (ls : List Nat) {ys : List V} (hys : Ext M' ls Ps [] ys) : Ext M ls b.params [] ys := by
  have hC := carrier_tupleFn M b
  have hM₁ := S.model₁ hC
  have hM' : IsModel M' env₁ := IsModel.congr hM₁.1 hM₁.2 hag
  have h1 : Ext M' ls Ps [] ys ↔ Ext M' ls b.params [] ys :=
    ext_transfer (by rw [hPl]; rfl) fun i hi hi' zs hzs => by
      obtain ⟨_, hd⟩ := hPd i (by rw [← hPl]; exact hi)
      have hsat := Sat.of_ext (Γ := []) (ρ := []) trivial hzs
      have := (hM'.sound hd ls _ (by simpa using hsat)).1
      have e1 : Ps[i]! = Ps[i] := by
        rw [← getElem_eq_getElem! hi]
      have e2 : b.params[i]! = b.params[i] := by
        rw [← getElem_eq_getElem! hi']
      rw [e1, e2] at this
      simpa using this
  refine (Ext.congrM (fun _ h => h) fun A hA => ?_).mpr (h1.mp hys)
  exact (S.params_consts' A hA).mono fun x hx => by
    rw [hag x (Dom.mono S.le₁ hx)]; exact (S.agree hx).symm

end CtorParams

theorem scoped_tel_inv {P : Name → Prop} (lam : Bool) : ∀ {As : List VExpr} {R : VExpr} {k : Nat},
    Scoped P k (if lam then Spec.lamTel As R else Spec.forallTel As R) →
    (∀ i (h : i < As.length), Scoped P (k + i) As[i]) ∧ Scoped P (k + As.length) R
  | [], R, k, h => by cases lam <;> exact ⟨nofun, by simpa [Spec.lamTel, Spec.forallTel] using h⟩
  | A :: As, R, k, h => by
    have hA : Scoped P k A ∧ Scoped P (k + 1) (if lam then Spec.lamTel As R else
        Spec.forallTel As R) := by
      cases lam <;> exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
    obtain ⟨hAs, hR⟩ := scoped_tel_inv lam hA.2
    refine ⟨fun i hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hR⟩
    cases i with
    | zero => simpa using hA.1
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using hAs i (by simpa using hi)

namespace ScopeHyp
variable {tr : Translated} {auxRec : List (Name × Name)} {ns ms : List Name} {n : Nat}
  {P P' : Name → Prop} {us : List VLevel} (H : ScopeHyp tr auxRec ns ms n P P')
include H

theorem scoped_restore_tel (lam : Bool) (As : List VExpr) (X : VExpr) (hn : As.length = n)
    (hs : restoreSafeTop ns ms us n (if lam then Spec.lamTel As X else Spec.forallTel As X) = true)
    (he : Scoped P 0 (if lam then Spec.lamTel As X else Spec.forallTel As X)) :
    Scoped P' 0 (tr.restore auxRec n (if lam then Spec.lamTel As X else Spec.forallTel As X)) := by
  have hs' := restoreSafeTop_tel ns ms us n lam As X 0 (by
      unfold restoreSafeTop at hs; rw [hn]; exact hs)
  obtain ⟨hAs, hX⟩ := scoped_tel_inv lam he
  rw [Nat.zero_add] at hX hs'
  have hAs' : ∀ i (h : i < As.length), Scoped P' (0 + i) As[i] := fun i hi =>
    H.free (hAs i hi) (hs'.1 _ (List.getElem_mem hi))
  have hX' := H.scoped_restoreBody X (d := As.length) (by omega) hs'.2 hX
  rw [hn] at hX'
  cases lam
  · rw [ite_eq_right (by decide), restore_forallTel tr auxRec n As X hn]
    exact Scoped.forallTel hAs' (by rw [Nat.zero_add, hn]; exact hX')
  · rw [ite_eq_left rfl, restore_lamTel As X hn]
    exact Scoped.lamTel hAs' (by rw [Nat.zero_add, hn]; exact hX')

end ScopeHyp

theorem restore_read {M₀ M₁' : CInterp V} {ls : List Nat} {tr' : Translated}
    {auxRec : List (Name × Name)} {ns ms : List Name} {us : List VLevel} {n : Nat}
    {Q : List V → Prop} {P P' : Name → Prop}
    (H : RestoreHyp M₀ M₀ ls tr' auxRec ns ms us n Q) (SH : ScopeHyp tr' auxRec ns ms n P P')
    (hag : ∀ c, P c → M₀ c = M₁' c) (lam : Bool) (As : List VExpr) (X : VExpr)
    (hn : As.length = n)
    (hs : restoreSafeTop ns ms us n (if lam then Spec.lamTel As X else Spec.forallTel As X) = true)
    (he : Scoped P 0 (if lam then Spec.lamTel As X else Spec.forallTel As X))
    (hQ : ∀ ys, Ext M₀ ls As [] ys → Q ys) :
    Scoped P' 0 (tr'.restore auxRec n (if lam then Spec.lamTel As X else Spec.forallTel As X)) ∧
      ∀ ρ, interp M₀ ls (tr'.restore auxRec n (if lam then Spec.lamTel As X else
          Spec.forallTel As X)) ρ =
        interp M₁' ls (if lam then Spec.lamTel As X else Spec.forallTel As X) ρ := by
  have hsc := SH.scoped_restore_tel lam As X hn hs he
  refine ⟨hsc, fun ρ => ?_⟩
  rw [interp_closed _ _ hsc.1 ρ, RestoreHyp.interp_restore_tel H lam As X hn hs hQ,
    interp_congr (he.2.mono hag), interp_closed _ _ he.1 ρ]

end Soulgem.Nested
