module

public import Soulgem.Rules.Truth.Main
public import Soulgem.Rules.Sentences
import all Init.Prelude

/-! Proved statements of arithmetic are true. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

abbrev _root_.LeanRules.Block.fam (B : Block) : Family := B.own.headD default
abbrev _root_.LeanRules.Block.ctor (B : Block) (k : Nat) : Ctor := B.fam.ctors.getD k default

/-! ### The numbers of the model -/

/-- The value of `Nat` is the set of the values of the numerals, and `Nat.rec` computes on it. -/
structure NatSem (M : Model.{u}) (I : Itp M) : Prop where
  ty : I `Nat [] ∈ U 1
  mem : ∀ x, x ∈ I `Nat [] ↔ ∃ k, x = natVal I k
  inj : ∀ k k', natVal I k = natVal I k' → k = k'
  recr : ∀ C z s : M.V, C ∈ Pi (I `Nat []) (fun _ => U 1) → z ∈ ap C (natVal I 0) →
    s ∈ Pi (I `Nat []) (fun n => Pi (ap C n) fun _ => ap C (ap (I `Nat.succ []) n)) →
    aps (I `Nat.rec [1]) [C, z, s, natVal I 0] = z ∧ ∀ k, aps (I `Nat.rec [1]) [C, z, s, natVal I (k + 1)] =
      ap (ap s (natVal I k)) (aps (I `Nat.rec [1]) [C, z, s, natVal I k])

def recTele : Tele := [pi natT (sort (.param 0)), app (.var 0) (const `Nat.zero []),
  pi natT (pi (app (.var 2) (.var 0)) (app (.var 3) (app (const `Nat.succ []) (.var 1))))]

variable {l : Nat → Level}

theorem rec_const : (natBlock l).recConsts = [⟨`Nat.rec, 1, pis (recTele ++ [natT]) (app (.var 3) (.var 0))⟩] := rfl

theorem rec_eqns : (natBlock l).iotaEqns =
    [⟨1, lams recTele (apps (const `Nat.rec [.param 0]) [.var 2, .var 1, .var 0, const `Nat.zero []]), lams recTele (.var 1)⟩,
     ⟨1, lams (recTele ++ [natT]) (apps (const `Nat.rec [.param 0]) [.var 3, .var 2, .var 1, app (const `Nat.succ []) (.var 0)]),
      lams (recTele ++ [natT]) (apps (.var 1) [.var 0, apps (const `Nat.rec [.param 0]) [.var 3, .var 2, .var 1, .var 0]])⟩] := rfl

theorem nat_set [Bd] {𝓘 : Itps.{u}} (hb : BlockAt 𝓘 (natBlock l)) (hv : Room (Bd.H `Nat.rec) fun _ => 0) : Ev fun M => 𝓘 M `Nat [] ∈ U 1 ∧
    (∀ x, x ∈ 𝓘 M `Nat [] ↔ ∃ k, x = natVal (𝓘 M) k) ∧ ∀ k k', natVal (𝓘 M) k = natVal (𝓘 M) k' → k = k' := by
  refine (hb (fun _ => 0) hv).mono fun M hM => ?_
  obtain ⟨hB, hA⟩ := (hM base).2 [] rfl
  have h1 : 𝓘 M `Nat [] = coll (Ind (𝓘 M) (fun _ => 0) (natBlock l) base 0 []) :=
    fam_app hB hA (j := 0) (f := (natBlock l).fam) (xs := []) rfl rfl
  have hω (t : M.V) : t ∈ 𝓘 M `Nat [] ↔ Ind (𝓘 M) (fun _ => 0) (natBlock l) base 0 [] t :=
    h1 ▸ mem_coll_ind hB (j := 0) (f := (natBlock l).fam) (xs := []) rfl rfl
  have hF : (famVals (𝓘 M) (fun _ => 0) (natBlock l) base (Ind (𝓘 M) (fun _ => 0) (natBlock l) base)) = [𝓘 M `Nat []] := by
    rw [h1]; rfl
  have r0 := (mk_rule hB (j := 0) (k := 0) (f := (natBlock l).fam) (c := ⟨`Nat.zero, [], []⟩) rfl rfl (fs := []) rfl).1
  have rs {x : M.V} (hx : x ∈ 𝓘 M `Nat []) := (mk_rule hB (j := 0) (k := 1) (f := (natBlock l).fam)
    (c := ⟨`Nat.succ, [⟨.var 0, l 0, some ([], 0, [])⟩], []⟩) rfl rfl (fs := [x]) (by
      show FieldsSat (𝓘 M) (fun _ => 0) base (famVals (𝓘 M) (fun _ => 0) (natBlock l) base
        (Ind (𝓘 M) (fun _ => 0) (natBlock l) base)) _ _ _
      rw [hF]; exact ⟨x, [], rfl, hx, rfl⟩)).1
  have hd (k : Nat) (fs : List M.V) : ctorVal (fun _ => 0) (natBlock l) k fs = data k fs := ite_eq_right Nat.one_ne_zero
  have e0 : natVal (𝓘 M) 0 = data 0 [] := (hA.ctor r0).trans (hd _ _)
  have es {x : M.V} (hx : x ∈ 𝓘 M `Nat []) : ap (𝓘 M `Nat.succ []) x = data 1 [x] := (hA.ctor (rs hx)).trans (hd _ _)
  have hk : ∀ k, natVal (𝓘 M) k ∈ 𝓘 M `Nat [] := by
    intro k
    induction k with
    | zero => rw [e0, ← hd]; exact (hω _).2 (ind_intro hB r0)
    | succ k ih =>
      show ap (𝓘 M `Nat.succ []) (natVal (𝓘 M) k) ∈ _
      rw [es ih, ← hd]; exact (hω _).2 (ind_intro hB (rs ih))
  have hU : 𝓘 M `Nat [] ∈ U 1 := h1 ▸ (good_ind hB 0 _ rfl [] rfl).1
  have ht {x : M.V} (hx : x ∈ 𝓘 M `Nat []) : Top x := .of_mem hx (U_Ty (k := 1) hB.lvl_le hU).1
  refine ⟨hU, fun x => ⟨fun hx => ?_, fun ⟨k, h⟩ => h ▸ hk k⟩, fun k => ?_⟩
  · refine ind_induction hB (Q := fun _ _ x => ∃ k, x = natVal (𝓘 M) k) ?_ ((hω x).1 hx)
    intro j k f c fs xs t hr ih
    have hf := hr.1; have hc := hr.2; have hs := hr.3; have ht := hr.5
    match j, hf with
    | 0, hf =>
      cases hf
      match k, hc with
      | 0, hc => cases hc; cases hs; exact ⟨0, ht.trans ((hd _ _).trans e0.symm)⟩
      | 1, hc =>
        cases hc
        obtain ⟨x, _, rfl, hx, rfl⟩ := hs
        obtain ⟨k, rfl⟩ := ih 0 _ [] 0 [] x rfl rfl rfl [] rfl
        exact ⟨k + 1, ht.trans ((hd _ _).trans (es (hk k)).symm)⟩
  · have hz : ∀ x ∈ ([] : List M.V), Top x := nofun
    have hs {x : M.V} (hx : x ∈ 𝓘 M `Nat []) : ∀ y ∈ [x], Top y := fun y hy => List.mem_singleton.1 hy ▸ ht hx
    induction k with
    | zero =>
      intro k' e
      cases k' with
      | zero => rfl
      | succ k' =>
        have e : natVal (𝓘 M) 0 = ap (𝓘 M `Nat.succ []) (natVal (𝓘 M) k') := e
        rw [e0, es (hk k')] at e
        exact absurd (data_inj hz (hs (hk k')) e).1 (by decide)
    | succ k ih =>
      intro k' e
      cases k' with
      | zero =>
        have e : ap (𝓘 M `Nat.succ []) (natVal (𝓘 M) k) = natVal (𝓘 M) 0 := e
        rw [e0, es (hk k)] at e
        exact absurd (data_inj (hs (hk k)) hz e).1 (by decide)
      | succ k' =>
        have e : ap (𝓘 M `Nat.succ []) (natVal (𝓘 M) k) = ap (𝓘 M `Nat.succ []) (natVal (𝓘 M) k') := e
        rw [es (hk k), es (hk k')] at e
        exact congrArg (· + 1) (ih k' (List.cons.inj ((data_inj (hs (hk k)) (hs (hk k')) e).2 rfl)).1)

theorem nat_sem [Bd] {E : Env} {𝓘 : Itps.{u}} (hm : Models E 𝓘) (hb : BlockAt 𝓘 (natBlock l))
    (hv : Room (Bd.H `Nat.rec) fun _ => 0)
    (hE : .induct (natBlock l) ∈ E) : Ev fun M => NatSem M (𝓘 M) := by
  have hq {q : Eqn} (h : q ∈ (natBlock l).iotaEqns) : q ∈ (Decl.induct (natBlock l)).eqns :=
    List.mem_append_left _ (List.mem_append_left _ h)
  have hq1 := hq (rec_eqns.symm ▸ List.Mem.head _)
  have hq2 := hq (rec_eqns.symm ▸ List.Mem.tail _ (List.Mem.head _))
  have hr : ⟨`Nat.rec, 1, pis (recTele ++ [natT]) (app (.var 3) (.var 0))⟩ ∈ E.consts :=
    List.mem_flatMap.2 ⟨_, hE, List.mem_append_right _ (rec_const.symm ▸ .head _)⟩
  have h1 : Room (Bd.H `Nat.rec) fun _ => 1 := hv.const 0 (Nat.le_max_left ..)
  refine ((nat_set hb hv).and (((hm.const _ hr _ h1).and (hm.eqn _ hE _ hq1 _ h1)).and
    ((hm.eqn _ hE _ hq2 _ h1).and (Ev.height (n := 2) (by have := hv.var 0; omega))))).mono fun M hM => ?_
  obtain ⟨⟨hU, hω, hinj⟩, ⟨h1, h2⟩, h3, hN⟩ := hM
  have h1 := (h1 base).2
  have h2 := h2 base
  have h3 := h3 base
  have ht : Ty (𝓘 M `Nat []) := U_Ty (Nat.le_of_succ_le hN) hU
  have hk (k : Nat) : natVal (𝓘 M) k ∈ 𝓘 M `Nat [] := (hω _).2 ⟨k, rfl⟩
  have hs {x : M.V} (hx : x ∈ 𝓘 M `Nat []) : ap (𝓘 M `Nat.succ []) x ∈ 𝓘 M `Nat [] := by
    obtain ⟨k, rfl⟩ := (hω x).1 hx; exact hk (k + 1)
  have hCT {C x : M.V} (hC : C ∈ Pi (𝓘 M `Nat []) fun _ => U 1) (hx : x ∈ 𝓘 M `Nat []) : Ty (ap C x) :=
    U_Ty (Nat.le_of_succ_le hN) (ap_mem_Pi hC hx)
  have hT : TelTy (𝓘 M) (fun _ => 1) base recTele :=
    ⟨Pi_Ty ht fun _ _ => univ_Ty hN, fun C hC => ⟨hCT hC (hk 0), fun z hz =>
      ⟨Pi_Ty ht fun n hn => Pi_Ty (hCT hC hn) fun _ _ => hCT hC (hs hn), fun _ _ => trivial⟩⟩⟩
  have hT' : TelTy (𝓘 M) (fun _ => 1) base (recTele ++ [natT]) := telTy_append.2 ⟨hT, fun _ _ => ⟨ht, fun _ _ => trivial⟩⟩
  have hR {C z s n : M.V} (hx : TelSat (𝓘 M) (fun _ => 1) base recTele [C, z, s]) (hn : n ∈ 𝓘 M `Nat []) :
      aps (𝓘 M `Nat.rec [1]) [C, z, s, n] ∈ ap C n := by
    rw [val_pis] at h1
    exact aps_mem h1 (hx.append ⟨n, [], rfl, hn, rfl⟩)
  have inv {xs : List M.V} (hx : TelSat (𝓘 M) (fun _ => 1) base recTele xs) : ∃ C z s, xs = [C, z, s] ∧
      C ∈ Pi (𝓘 M `Nat []) (fun _ => U 1) ∧ z ∈ ap C (natVal (𝓘 M) 0) ∧
      s ∈ Pi (𝓘 M `Nat []) (fun n => Pi (ap C n) fun _ => ap C (ap (𝓘 M `Nat.succ []) n)) := by
    obtain ⟨C, _, rfl, h1, z, _, rfl, h2, s, _, rfl, h3, rfl⟩ := hx
    exact ⟨C, z, s, rfl, h1, h2, h3⟩
  refine ⟨hU, hω, hinj, fun C z s hC hz hs' => ?_⟩
  have hx : TelSat (𝓘 M) (fun _ => 1) base recTele [C, z, s] := ⟨C, _, rfl, hC, z, _, rfl, hz, s, _, rfl, hs', rfl⟩
  constructor
  · have := congrArg (aps · [C, z, s]) h2
    simp only [val_lams] at this
    rw [aps_lamT hT (fun xs hx => ?_) hx, aps_lamT hT (fun xs hx => ?_) hx] at this
    · exact this
    · obtain ⟨C, z, s, rfl, hC, hz, _⟩ := inv hx
      exact Top.of_mem (x := z) hz (hCT hC (hk 0)).1
    · obtain ⟨C, z, s, rfl, hC, hz, _⟩ := inv hx
      exact Top.of_mem (hR hx (hk 0)) (hCT hC (hk 0)).1
  · intro k
    have hx' : TelSat (𝓘 M) (fun _ => 1) base (recTele ++ [natT]) ([C, z, s] ++ [natVal (𝓘 M) k]) :=
      hx.append ⟨_, [], rfl, hk k, rfl⟩
    have := congrArg (aps · ([C, z, s] ++ [natVal (𝓘 M) k])) h3
    simp only [val_lams] at this
    rw [aps_lamT hT' (fun xs hx => ?_) hx', aps_lamT hT' (fun xs hx => ?_) hx'] at this
    · exact this
    · obtain ⟨_, _, rfl, hy, n, _, rfl, hn, rfl⟩ := telSat_append.1 hx
      obtain ⟨C, z, s, rfl, hC, hz, hs'⟩ := inv hy
      have h5 : ap (ap s n) (aps (𝓘 M `Nat.rec [1]) [C, z, s, n]) ∈ ap C (ap (𝓘 M `Nat.succ []) n) :=
        ap_mem_Pi (B := fun _ => ap C (ap (𝓘 M `Nat.succ []) n)) (ap_mem_Pi hs' hn) (hR hy hn)
      exact Top.of_mem h5 (hCT hC (hs hn)).1
    · obtain ⟨_, _, rfl, hy, n, _, rfl, hn, rfl⟩ := telSat_append.1 hx
      obtain ⟨C, z, s, rfl, hC, hz, _⟩ := inv hy
      exact Top.of_mem (hR hy (hs hn)) (hCT hC (hs hn)).1

section
variable {M : Model.{u}} {I : Itp M} (h : NatSem M I) (hEq : EqSem M I 1) (hN : 2 ≤ M.N)
include h

theorem num_mem_nat (k : Nat) : natVal I k ∈ I `Nat [] := (h.mem _).2 ⟨k, rfl⟩

end

end OwnTheory
