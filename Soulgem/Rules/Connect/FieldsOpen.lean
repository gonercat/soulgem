module

public import Soulgem.Rules.Connect.Sides

/-! The fields of the constructors of the first block, declared types and containers alike, closed and typed below the parameters. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)
open Inj (J SubEq upn)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {X X' : Inj.Sig} {Con : Inj.TyD → Prop} {Y : Judgements Φ}

theorem forall₂_get {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → ∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → P a b
  | _, _, .cons h _, 0, _, _, ha, hb => by cases ha; cases hb; exact h
  | _, _, .cons _ h, i + 1, a, b, ha, hb => forall₂_get h i a b ha hb

theorem former_const {g s : Nat} {C : Tree} (h : S.former Φ g s = some C) : ∃ n us, C = .const n us := by
  simp only [DSkel.former, Option.bind_eq_some_iff] at h
  obtain ⟨J, -, h⟩ := h
  split at h
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, _, rfl⟩
  · cases h

section
variable (H : Delivered Y D c r S F Ms Gs)
include H

/-- A container at the closed arguments is its family. -/
theorem former_at {g s : Nat} {C : Tree} {J : DInst} (hJ : S.insts[g]? = some J) (h : S.former Φ g s = some C) :
    atS Φ r S F (g + 1, s) = apps (tm r.params C) (J.params.map fun t => (tm r.params t).instMany (selves r S)) := by
  obtain ⟨b', h1, -⟩ := (H.facts.groups.insts g J hJ).2.1.block
  have hr : recordOf Φ r J.head = b' := by simp [recordOf, h1]
  simp only [DSkel.former, hJ, Option.bind_some, h1, Option.map_eq_some_iff] at h
  obtain ⟨t, h2, rfl⟩ := h
  have hs := (List.getElem?_eq_some_iff.1 h2).1
  have hp := DSkel.class_get' (S := S) (Φ := Φ) (b := r) (g := g + 1) (s := s) (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.1 hJ).1) (by simpa [DSkel.record, hJ, hr] using hs)
  obtain ⟨f, hf⟩ : ∃ f, (blockOf Φ r S F).fams[S.first Φ r (g + 1) + s]? = some f := ⟨_, List.getElem?_eq_getElem (by rw [fams_length H, H.flat.count]; exact (List.getElem?_eq_some_iff.1 hp).1)⟩
  rw [atS_eq H hp hf]
  rcases fams_from H hf with ⟨_, _, h3, -⟩ | ⟨g', s', J', h3, -, h4, -, h5, -, rfl, -⟩
  · cases hp.symm.trans h3
  · cases hp.symm.trans h3
    cases hJ.symm.trans h4
    simp [famOf, Family.at, DSkel.typeAt, h5, hr, h2, List.getD_eq_getElem?_getD, tm]

omit H in
/-- The arguments of an occurrence equal those that the container is listed with. -/
theorem placed_args (H : Delivered (within Φ X) D c r S F Ms Gs) (Q : Sits E X X' Con (blockOf Φ r S F)) {Δ : Cxt} {m : Nat}
    (hm : SubEq X' r.params.length (blockOf Φ r S F).params.reverse (ctxOf r.params (Δ.map Prod.fst)) (closing Φ r S F Δ m) (closing Φ r S F Δ m))
    (hcl : ∀ i, i < Δ.length → (tm r.params (S.closer Φ Δ i)).subst (closing Φ r S F S.base r.types.length) = closing Φ r S F Δ m i)
    {g : Nat} {J : DInst} {Ds : List Tree} (hJ : S.insts[g]? = some J) (h : S.OccAt (within Φ X) D r.params (selfLevels r.params) Δ g J Ds) :
    Pts (Eqv X' r.params.length (blockOf Φ r S F).params.reverse) (Ds.map fun t => (tm r.params t).subst (closing Φ r S F Δ m)) (J.params.map fun t => (tm r.params t).instMany (selves r S)) := by
  have R := Q.ready
  have hP : Inj.CtxOK X' r.params.length (blockOf Φ r S F).params.reverse := Q.ctx
  have hb := base_maps H Q
  obtain ⟨_, C, h1, _, h2⟩ := h.typed
  obtain ⟨_, C', h1', _, h2'⟩ := (H.facts.groups.insts g J hJ).2.1.typed
  have h2 := (h2.mono Q.le).subst R.cl hm
  have h2' := (h2'.mono Q.le).subst R.cl hb
  rw [tm_apps, subst_apps, List.map_map] at h2 h2'
  have tD := (apps_args R.cl hP h2).2
  have tJ := (apps_args R.cl hP h2').2
  refine ⟨by simpa using h.params.length_eq, fun i a a' ha ha' => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ha ha'
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨t', ht', rfl⟩ := ha'
  have h3 := forall₂_get h.params i t t' ht ht'
  have h6 := spelt_eqL (ps := r.params) h3
  rw [Tree.instL_self, Tree.instL_self, tm_put0] at h6
  have h7 := eqL_subst (σ := closing Φ r S F S.base r.types.length) h6 fun _ => LeanRules.Term.eqUp_refl
  rw [subst_subst, tm_agree (τ := closing Φ r S F Δ m) fun i hi => hcl i ((h.has t (List.mem_of_getElem? ht)).reads i hi)] at h7
  obtain ⟨_, h8⟩ := tD _ (List.mem_map_of_mem (List.mem_of_getElem? ht))
  obtain ⟨_, h9⟩ := tJ _ (List.mem_map_of_mem (List.mem_of_getElem? ht'))
  rw [← base_sub H]
  exact ⟨_, Near.eq R (.lev h7 (h9.levels.1)) hP h8⟩

omit H in
theorem fields_snoc {C : DCtor} {φ : List DForm} (hφ : φ.length = C.fields.length) {f : Nat} {t : Tree} (ht : C.fields[f]? = some t) :
    ∃ ρ : RRole, (∀ k, ρ ≠ .type k) ∧ Cxt.fields C φ (f + 1) = Cxt.fields C φ f ++ [(t, ρ)] := by
  have hf := (List.getElem?_eq_some_iff.1 ht).1
  have h1 := (List.getElem?_zip_eq_some (l₁ := C.fields) (l₂ := φ) (z := (t, φ[f]'(hφ ▸ hf)))).2 ⟨ht, List.getElem?_eq_getElem (hφ ▸ hf)⟩
  revert h1
  cases φ[f]'(hφ ▸ hf) with
  | const => exact fun h1 => ⟨.plain, nofun, by simp [Cxt.fields, List.take_add_one, h1]⟩
  | _ => exact fun h1 => ⟨.recursive, nofun, by simp [Cxt.fields, List.take_add_one, h1]⟩

omit H in
/-- **The closed fields of a constructor**: each has a sort, and equals its form. -/
theorem group_open (le : X.Le X') (R : TE.Ready X' Con) {Δ₀ : Cxt} {m : Nat} {P : Ctx} {σ : Nat → Term} {at_ : Nat × Nat → Term} (hσ : Closes at_ Δ₀ m σ)
    (hm : SubEq X' r.params.length P (ctxOf r.params (Δ₀.map Prod.fst)) σ σ) {o : Nat → List Tree → Prop}
    (ho : ∀ g s C Ds, S.former Φ g s = some C → o g Ds → ∃ Js, at_ (g + 1, s) = apps (tm r.params C) Js ∧ Pts (Eqv X' r.params.length P) (Ds.map fun t => (tm r.params t).subst σ) Js)
    {C : DCtor} {φ : List DForm} (hφ : φ.length = C.fields.length)
    (h : ∀ (f : Nat) t ψ, C.fields[f]? = some t → φ[f]? = some ψ → ψ.Holds (within Φ X) D r.params (selfLevels r.params) (S.former Φ) o f (Δ₀ ++ Cxt.fields C φ f) t) :
    ∀ f ≤ C.fields.length, let Δc := Tele.sub (C.fields.map (tm r.params)) σ
      Inj.CtxOK X' r.params.length ((Δc.take f).reverse ++ P) ∧ SubEq X' r.params.length ((Δc.take f).reverse ++ P) (ctxOf r.params ((Δ₀ ++ Cxt.fields C φ f).map Prod.fst)) (upn f σ) (upn f σ) ∧
      Ext Δ₀ f (Δ₀ ++ Cxt.fields C φ f) ∧
      ∀ t ψ, C.fields[f]? = some t → φ[f]? = some ψ → (∃ l, J X' r.params.length ((Δc.take f).reverse ++ P) ((tm r.params t).subst (upn f σ)) ((tm r.params t).subst (upn f σ)) (.sort l)) ∧
        ∀ γ k is, formS r.params m f ψ = some (γ, k, is) →
          Eqv X' r.params.length ((Δc.take f).reverse ++ P) ((tm r.params t).subst (upn f σ)) (pis γ (apps ((at_ k).shift (f + γ.length) 0) is)) := by
  intro f hf Δc
  have hl : Δc.length = C.fields.length := by simp [Δc, Tele.sub]
  have fin {f : Nat} (hf : f ≤ C.fields.length) (h1 : Inj.CtxOK X' r.params.length ((Δc.take f).reverse ++ P)) (h2 : SubEq X' r.params.length ((Δc.take f).reverse ++ P) (ctxOf r.params ((Δ₀ ++ Cxt.fields C φ f).map Prod.fst)) (upn f σ) (upn f σ))
      (h3 : Ext Δ₀ f (Δ₀ ++ Cxt.fields C φ f)) : ∀ t ψ, C.fields[f]? = some t → φ[f]? = some ψ → (∃ l, J X' r.params.length ((Δc.take f).reverse ++ P) ((tm r.params t).subst (upn f σ)) ((tm r.params t).subst (upn f σ)) (.sort l)) ∧
        ∀ γ k is, formS r.params m f ψ = some (γ, k, is) →
          Eqv X' r.params.length ((Δc.take f).reverse ++ P) ((tm r.params t).subst (upn f σ)) (pis γ (apps ((at_ k).shift (f + γ.length) 0) is)) := fun t ψ ht hψ => by
    have h4 := h f t ψ ht hψ
    refine ⟨?_, fun γ k is h5 => form_open le R hσ (fun _ _ _ => former_const) ho h3 (by simp [hl, Nat.min_eq_left hf]) h2 h4 h5⟩
    have key {u : Tree} (hu : MeetsIn (within Φ X) D r.params (selfLevels r.params) (Δ₀ ++ Cxt.fields C φ f) t u) : (∃ l, J X' r.params.length ((Δc.take f).reverse ++ P) ((tm r.params t).subst (upn f σ)) ((tm r.params t).subst (upn f σ)) (.sort l)) := by
      obtain ⟨l, -, h6, -⟩ := hu.sort
      have h7 : J X' r.params.length _ _ _ _ := (h6.mono le).subst R.cl h2
      exact ⟨_, Eqv.typed R h1 (Eqv.symm R h1 (eqv_sub le R h2 hu.eq)) h7⟩
    cases ψ with
    | const => obtain ⟨u, h5, -⟩ := h4; exact key h5
    | pi A φ => obtain ⟨b, h5, -⟩ := h4; exact key h5
    | recur k is =>
      obtain ⟨-, ⟨_, -, h5⟩ | ⟨_, _, _, _, -, -, -, h5⟩⟩ := h4
      · exact key h5
      · exact key h5
  suffices h1 : Inj.CtxOK X' r.params.length ((Δc.take f).reverse ++ P) ∧ SubEq X' r.params.length ((Δc.take f).reverse ++ P) (ctxOf r.params ((Δ₀ ++ Cxt.fields C φ f).map Prod.fst)) (upn f σ) (upn f σ) ∧ Ext Δ₀ f (Δ₀ ++ Cxt.fields C φ f) from
    ⟨h1.1, h1.2.1, h1.2.2, fin hf h1.1 h1.2.1 h1.2.2⟩
  induction f with
  | zero => simpa [Cxt.fields, upn] using ⟨hm.ctx, hm, Ext.zero⟩
  | succ f ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hf)
    have ht := List.getElem?_eq_getElem hf
    have hψ := List.getElem?_eq_getElem (l := φ) (i := f) (by omega)
    obtain ⟨h4, -⟩ := fin (Nat.le_of_succ_le hf) h1 h2 h3 _ _ ht hψ
    obtain ⟨ρ, h5, h6⟩ := fields_snoc hφ ht
    have h7 : Δc[f]? = some ((tm r.params C.fields[f]).subst (upn f σ)) := by simp [Δc, Tele.sub, ht]
    rw [List.take_add_one, h7, h6, ← List.append_assoc]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, List.map_append, List.map_cons, List.map_nil, ctxOf_snoc]
    obtain ⟨_, h4⟩ := h4
    refine ⟨⟨⟨_, h4⟩, h1⟩, ?_, h3.snoc h5⟩
    simpa [upn] using h2.up R.cl (A := tm r.params C.fields[f]) h4 h4

end

end Soulgem.Conn
