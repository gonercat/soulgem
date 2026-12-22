module

public import Sgcheck.U.GluedCore
public import Soulgem.Model.CoreBase438
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The core environment is `Ordered` -/

namespace Lean4Lean
namespace VEnv
namespace CoreOrd
open VExpr Soulgem Soulgem.Core Lean4Lean.VEnv.Infer

def isTypeB (env : VEnv) (U : Nat) (e : VExpr) : Bool :=
  match infer env.constants U [] e with
  | some (.sort _) => true
  | _ => false

theorem isType_of {env : VEnv} {U : Nat} {e : VExpr} (h : isTypeB env U e = true) : env.IsType U [] e := by
  unfold isTypeB at h
  split at h
  · rename_i u hu; exact ⟨u, infer_sound (fun _ _ h => h) hu⟩
  · cases h

def hasTypeB (env : VEnv) (U : Nat) (e T : VExpr) : Bool := infer env.constants U [] e = some T

theorem hasType_of {env : VEnv} {U : Nat} {e T : VExpr} (h : hasTypeB env U e T = true) :
    env.HasType U [] e T := infer_sound (fun _ _ h => h) (of_decide_eq_true h)

/-! ## Environments as lists, built the way `addConst` and `addDefEq` build them -/

def lookupR : List (Name × VConstant) → Name → Option VConstant
  | [], _ => none
  | (k, c) :: l, n => if k = n then some c else lookupR l n

def memR : List VDefEq → VDefEq → Prop
  | [], _ => False
  | d :: ds, x => x = d ∨ memR ds x

def envR (cs : List (Name × VConstant)) (ds : List VDefEq) : VEnv := ⟨lookupR cs, memR ds⟩

theorem envR_addConst {cs : List (Name × VConstant)} {n : Name} {ci : VConstant}
    (h : lookupR cs n = none) : (envR cs []).addConst n ci = some (envR ((n, ci) :: cs) []) := by
  simp only [VEnv.addConst, envR, h]; rfl

theorem ordered_const {cs : List (Name × VConstant)} {n : Name} {ci : VConstant}
    (H : (envR cs []).Ordered) (h : lookupR cs n = none) (hT : isTypeB (envR cs []) ci.uvars ci.type = true) :
    (envR ((n, ci) :: cs) []).Ordered :=
  .const H (isType_of hT) (envR_addConst h)

theorem ordered_defeq {cs : List (Name × VConstant)} {ds : List VDefEq} {df : VDefEq}
    (H : (envR cs ds).Ordered) (hl : hasTypeB (envR cs ds) df.uvars df.lhs df.type = true)
    (hr : hasTypeB (envR cs ds) df.uvars df.rhs df.type = true) : (envR cs (df :: ds)).Ordered :=
  .defeq (df := df) H ⟨hasType_of hl, hasType_of hr⟩

/-! ## The core environment -/

theorem lookupC_eq_lookupR : ∀ (l : List (Name × VConstant)) (n : Name), lookupC l n = lookupR l n
  | [], _ => rfl
  | (k, c) :: l, n => by
    simp only [lookupC, lookupR]
    by_cases h : n = k
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), lookupC_eq_lookupR l n]

theorem lookupR_some : ∀ {l : List (Name × VConstant)}, (l.map Prod.fst).Nodup →
    ∀ {n c}, lookupR l n = some c ↔ (n, c) ∈ l
  | [], _, _, _ => by simp [lookupR]
  | (k, c') :: l, hnd, n, c => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [lookupR, List.mem_cons, Prod.mk.injEq]
    by_cases h : k = n
    · subst h
      rw [ite_eq_left rfl]
      constructor
      · intro e; cases e; exact .inl ⟨rfl, rfl⟩
      · rintro (⟨-, rfl⟩ | hm)
        · rfl
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hm) hnd.1
    · rw [ite_eq_right h, lookupR_some hnd.2]
      constructor
      · exact .inr
      · rintro (⟨rfl, -⟩ | hm)
        · exact absurd rfl h
        · exact hm

theorem lookupR_reverse {l : List (Name × VConstant)} (hnd : (l.map Prod.fst).Nodup) (n : Name) :
    lookupR l.reverse n = lookupR l n := by
  have hnd' : (l.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.2 hnd
  apply Option.ext
  intro c
  rw [lookupR_some hnd', lookupR_some hnd, List.mem_reverse]

theorem memR_iff : ∀ {ds : List VDefEq} {x : VDefEq}, memR ds x ↔ x ∈ ds
  | [], _ => by simp [memR]
  | d :: ds, x => by simp only [memR, List.mem_cons, memR_iff]

theorem coreEnv_eq :
    coreEnv = envR coreConsts.reverse [quotDefEq, Nonempty_rec_iota0, Iff_rec_iota0, Eq_rec_iota0] := by
  refine VEnv.ext ?_ ?_
  · funext n
    show lookupC coreConsts n = lookupR coreConsts.reverse n
    rw [lookupR_reverse coreConsts_nodup, lookupC_eq_lookupR]
  · funext x
    show (x ∈ coreDefeqs) = memR _ x
    rw [memR_iff]
    simp only [coreDefeqs, List.mem_cons, List.mem_nil_iff, or_false]
    exact propext ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
      fun h => by rcases h with h | h | h | h <;> simp [h]⟩


def chkConsts : List (Name × VConstant) → List (Name × VConstant) → Bool
  | _, [] => true
  | cs, (n, ci) :: l => (lookupR cs n).isNone && isTypeB (envR cs []) ci.uvars ci.type &&
    chkConsts ((n, ci) :: cs) l

theorem ordered_consts : ∀ (l cs : List (Name × VConstant)), (envR cs []).Ordered →
    chkConsts cs l = true → (envR (l.reverse ++ cs) []).Ordered
  | [], _, H, _ => H
  | (n, ci) :: l, cs, H, h => by
    simp only [chkConsts, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    have := ordered_consts l _ (ordered_const H h.1.1 h.1.2) h.2
    simpa [List.reverse_cons, List.append_assoc] using this

def chkDefeqs (cs : List (Name × VConstant)) : List VDefEq → List VDefEq → Bool
  | _, [] => true
  | ds, df :: l => hasTypeB (envR cs ds) df.uvars df.lhs df.type &&
    hasTypeB (envR cs ds) df.uvars df.rhs df.type && chkDefeqs cs (df :: ds) l

theorem ordered_defeqs (cs : List (Name × VConstant)) : ∀ (l ds : List VDefEq), (envR cs ds).Ordered →
    chkDefeqs cs ds l = true → (envR cs (l.reverse ++ ds)).Ordered
  | [], _, H, _ => H
  | df :: l, ds, H, h => by
    simp only [chkDefeqs, Bool.and_eq_true] at h
    have := ordered_defeqs cs l _ (ordered_defeq H h.1.1 h.1.2) h.2
    simpa [List.reverse_cons, List.append_assoc] using this

theorem envR_nil : envR [] [] = ∅ := VEnv.ext (funext fun _ => rfl) (funext fun _ => rfl)

theorem coreEnv_ordered : coreEnv.Ordered := by
  have h1 := ordered_consts coreConsts [] (envR_nil ▸ .empty) (by decide +kernel)
  have h2 := ordered_defeqs _ coreDefeqs [] h1 (by decide +kernel)
  rw [coreEnv_eq]
  simpa [coreDefeqs] using h2

theorem injChain_baseU : (Core.coreEnvOf Core.CoreGroup.all).InjChain := by
  rw [coreEnvOf_all]; exact Glued.injChain_coreEnv coreEnv_ordered

theorem coreEnv438_ordered : Core.coreEnv438.Ordered := by
  have h1 := ordered_consts Core.coreConsts438 [] (envR_nil ▸ .empty) (by decide +kernel)
  have h2 := ordered_defeqs _ coreDefeqs [] h1 (by decide +kernel)
  have e : Core.coreEnv438 = envR Core.coreConsts438.reverse
      [quotDefEq, Nonempty_rec_iota0, Iff_rec_iota0, Eq_rec_iota0] := by
    refine VEnv.ext ?_ ?_
    · funext n
      show lookupC Core.coreConsts438 n = lookupR Core.coreConsts438.reverse n
      rw [lookupR_reverse Core.coreConsts438_nodup, lookupC_eq_lookupR]
    · exact (congrArg VEnv.defeqs coreEnv_eq :)
  rw [e]
  simpa [coreDefeqs] using h2

theorem coreEnvK_ordered (p : Soulgem.Spec.KProfile) : (Core.coreEnvK p).Ordered := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact coreEnv_ordered
  · exact coreEnv438_ordered

theorem injChain_baseK (p : Soulgem.Spec.KProfile) : (Core.coreEnvOfK p Core.CoreGroup.all).InjChain := by
  rw [Core.coreEnvOfK_all]; exact Glued.injChain_coreEnvK p (coreEnvK_ordered p)

/-! Controls -/
example : chkConsts [] coreConsts.reverse = false := by decide +kernel
example : chkDefeqs coreConsts.reverse [] [{ Eq_rec_iota0 with type := Iff_rec_iota0.type }] = false := by
  decide +kernel

end CoreOrd
end VEnv
end Lean4Lean

