module

public import ConLeche.SetTheory.Derive.Sigma
public import ConLeche.SetTheory.Core
public import ConLeche.SetTheory.Derive.Empty

@[expose] public section

/-! # The uniform tuple model: unit-terminated pair towers -/

namespace ConLeche.SetTheory.Tower

universe u

inductive TeleS (V : Type u) : Nat → Type u where
  | nil : TeleS V 0
  | cons {n : Nat} (A : V) (B : V → TeleS V n) : TeleS V (n + 1)

variable {V : Type u} [SetTheory V]

def FitsS : {n : Nat} → TeleS V n → List V → Prop
  | _, .nil, [] => True
  | _, .nil, _ :: _ => False
  | _, .cons _ _, [] => False
  | _, .cons A B, a :: as => a ∈ˢ A ∧ FitsS (B a) as

noncomputable def towerSet (w : Nat) : {n : Nat} → TeleS V n → V
  | _, .nil => unitSet
  | _, .cons A B => sigmaSet w A (fun a => towerSet w (B a))

noncomputable def mkTower : List V → V
  | [] => pt
  | a :: as => spair a (mkTower as)

noncomputable def projS : Nat → V → V
  | 0, x => sfst x
  | i + 1, x => projS i (ssnd x)

/-- The first-`n` projection tuple of a value. -/
noncomputable def projList : Nat → V → List V
  | 0, _ => []
  | n + 1, x => sfst x :: projList n (ssnd x)

noncomputable def dropS : Nat → V → V
  | 0, x => x
  | k + 1, x => dropS k (ssnd x)

theorem projS_add_dropS : ∀ (i k : Nat) (x : V), projS (i + k) x = projS i (dropS k x)
  | _, 0, _ => rfl
  | i, k + 1, x => by
    show projS (i + k) (ssnd x) = projS i (dropS k (ssnd x))
    exact projS_add_dropS i k (ssnd x)

theorem dropS_pt : ∀ k : Nat, dropS k (pt : V) = pt
  | 0 => rfl
  | k + 1 => by show dropS k (ssnd pt) = pt; rw [ssnd_pt, dropS_pt k]

noncomputable def teleNth : {n : Nat} → TeleS V n → Nat → List V → V
  | _, .nil, _, _ => empty
  | _, .cons A _, 0, _ => A
  | _, .cons _ B, i + 1, a :: as => teleNth (B a) i as
  | _, .cons _ _, _ + 1, [] => empty

def PropS : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A B => A ∈ˢ (univZero : V) ∧ ∀ a, a ∈ˢ A → PropS (B a)

def BoundS (w : Nat) : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A B => A ∈ˢ (univ w : V) ∧ ∀ a, a ∈ˢ A → BoundS w (B a)

/-! ## Auxiliary lemmas -/

theorem FitsS.length_eq : ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → as.length = n
  | _, .nil, [], _ => rfl
  | _, .cons _ _, _ :: _, h =>
    congrArg Nat.succ (FitsS.length_eq h.2)

theorem projList_length : ∀ (n : Nat) (x : V), (projList n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg Nat.succ (projList_length n (ssnd x))

theorem projList_get : ∀ (n i : Nat) (x : V) (h : i < n),
    (projList n x)[i]'((projList_length n x).symm ▸ h) = projS i x
  | _ + 1, 0, _, _ => rfl
  | n + 1, i + 1, x, h =>
    projList_get n i (ssnd x) (Nat.lt_of_succ_lt_succ h)

theorem projList_take : ∀ (n i : Nat) (x : V), i ≤ n →
    (projList n x).take i = projList i x
  | _, 0, _, _ => rfl
  | n + 1, i + 1, x, h => by
    show sfst x :: (projList n (ssnd x)).take i = sfst x :: projList i (ssnd x)
    rw [projList_take n i (ssnd x) (Nat.le_of_succ_le_succ h)]

theorem projList_mkTower : ∀ (n : Nat) (as : List V), as.length = n →
    projList n (mkTower as) = as
  | 0, [], _ => rfl
  | n + 1, a :: as, h => by
    show sfst (spair a (mkTower as)) :: projList n (ssnd (spair a (mkTower as)))
      = a :: as
    rw [sfst_spair, ssnd_spair, projList_mkTower n as (Nat.succ.inj h)]

theorem projList_pt : ∀ n : Nat, projList n (pt : V) = List.replicate n pt
  | 0 => rfl
  | n + 1 => by
    show sfst (pt : V) :: projList n (ssnd (pt : V)) = pt :: List.replicate n pt
    rw [sfst_pt, ssnd_pt, projList_pt n]

theorem projS_pt : ∀ i : Nat, projS i (pt : V) = pt
  | 0 => sfst_pt
  | i + 1 => by rw [projS, ssnd_pt, projS_pt i]

theorem fitsS_mem_teleNth : ∀ {n} {T : TeleS V n} {as : List V},
    (hf : FitsS T as) → ∀ (i : Nat) (h : i < n),
    as[i]'(FitsS.length_eq hf ▸ h) ∈ˢ teleNth T i (as.take i)
  | _, .cons _ _, _ :: _, hf, 0, _ => hf.1
  | _, .cons _ B, a :: as, hf, i + 1, h =>
    fitsS_mem_teleNth (T := B a) (as := as) hf.2 i (Nat.lt_of_succ_lt_succ h)

theorem fitsS_replicate_of_prop : ∀ {n} {T : TeleS V n} {as : List V},
    PropS T → FitsS T as → FitsS T (List.replicate n pt)
  | _, .nil, [], _, _ => trivial
  | _, .cons _ B, a :: as, hP, hf => by
    have ha : a = pt := eq_pt_of_mem_univZero hP.1 hf.1
    show (pt : V) ∈ˢ _ ∧ FitsS (B pt) (List.replicate _ pt)
    exact ⟨ha ▸ hf.1, ha ▸ fitsS_replicate_of_prop (hP.2 a hf.1) hf.2⟩

/-! ## The law families (frozen in the DESIGN amendment) -/

theorem mkTower_mem {w : Nat} (hw : w ≠ 0) :
    ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → mkTower as ∈ˢ towerSet w T
  | _, .nil, [], _ => pt_mem_unitSet
  | _, .cons _ B, a :: _, hf =>
    spair_mem hw hf.1 (mkTower_mem hw (T := B a) hf.2)

theorem pt_mem_tower : ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → (pt : V) ∈ˢ towerSet 0 T
  | _, .nil, [], _ => pt_mem_unitSet
  | _, .cons _ B, a :: _, hf =>
    pt_mem_sigma hf.1 (pt_mem_tower (T := B a) hf.2)

theorem projS_mkTower : ∀ (i : Nat) (as : List V) (h : i < as.length),
    projS i (mkTower as) = as[i]
  | 0, a :: as, _ => by
    show sfst (spair a (mkTower as)) = a
    exact sfst_spair a (mkTower as)
  | i + 1, a :: as, h => by
    show projS i (ssnd (spair a (mkTower as))) = as[i]'(Nat.lt_of_succ_lt_succ h)
    rw [ssnd_spair]
    exact projS_mkTower i as (Nat.lt_of_succ_lt_succ h)

theorem projList_mkTower_take {fs : List V} {i : Nat} (hi : i ≤ fs.length) :
    projList i (mkTower (fs ++ [pt])) = fs.take i := by
  have h1 : projList (fs.length + 1) (mkTower (fs ++ [pt])) = fs ++ [pt] := projList_mkTower _ _ (by simp)
  have h2 := projList_take (fs.length + 1) i (mkTower (fs ++ [pt])) (by omega)
  rw [h1, List.take_append_of_le_length hi] at h2
  exact h2.symm

theorem projS_mkTower_getD {fs : List V} {i : Nat} (hi : i < fs.length) :
    projS i (mkTower (fs ++ [pt])) = fs.getD i pt := by
  rw [projS_mkTower i (fs ++ [pt]) (by simp; omega), List.getElem_append_left hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem towerSet_elim {w : Nat} (hw : w ≠ 0) :
    ∀ {n} (T : TeleS V n) {x : V}, x ∈ˢ towerSet w T →
    FitsS T (projList n x) ∧ x = mkTower (projList n x)
  | _, .nil, x, hx => ⟨trivial, mem_unitSet_iff.mp hx⟩
  | _, .cons A B, x, hx => by
    obtain ⟨a, b, ha, hb, -, hpos⟩ :=
      mem_sigma_elim (A := A) (B := fun a => towerSet w (B a)) hx
    have hx' : x = spair a b := hpos hw
    subst hx'
    obtain ⟨hfit, heta⟩ := towerSet_elim hw (B a) hb
    constructor
    · show sfst (spair a b) ∈ˢ A ∧ FitsS (B (sfst (spair a b)))
        (projList _ (ssnd (spair a b)))
      rw [sfst_spair, ssnd_spair]
      exact ⟨ha, hfit⟩
    · show spair a b
        = spair (sfst (spair a b)) (mkTower (projList _ (ssnd (spair a b))))
      rw [sfst_spair, ssnd_spair, ← heta]

theorem towerSet_zero_elim : ∀ {n} (T : TeleS V n) {x : V},
    x ∈ˢ towerSet 0 T → x = pt ∧ ∃ as, FitsS T as
  | _, .nil, x, hx => ⟨mem_unitSet_iff.mp hx, [], trivial⟩
  | _, .cons A B, x, hx => by
    obtain ⟨a, b, ha, hb, hz, -⟩ :=
      mem_sigma_elim (A := A) (B := fun a => towerSet 0 (B a)) hx
    obtain ⟨-, as, hfit⟩ := towerSet_zero_elim (B a) hb
    exact ⟨hz rfl, a :: as, ha, hfit⟩

theorem projS_mem {w : Nat} (hw : w ≠ 0) {n} {T : TeleS V n} {x : V}
    (hx : x ∈ˢ towerSet w T) (i : Nat) (h : i < n) :
    projS i x ∈ˢ teleNth T i (projList i x) := by
  obtain ⟨hfit, -⟩ := towerSet_elim hw T hx
  have hm := fitsS_mem_teleNth hfit i h
  rw [projList_take n i x (Nat.le_of_lt h)] at hm
  rw [← projList_get n i x h]
  exact hm

theorem projS_mem_zero {n} {T : TeleS V n} {x : V} (hP : PropS T)
    (hx : x ∈ˢ towerSet 0 T) (i : Nat) (h : i < n) :
    projS i x ∈ˢ teleNth T i (projList i x) := by
  obtain ⟨rfl, as, hfit⟩ := towerSet_zero_elim T hx
  have hrep := fitsS_replicate_of_prop hP hfit
  have hm := fitsS_mem_teleNth hrep i h
  rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt h),
    List.getElem_replicate] at hm
  rw [projS_pt, projList_pt]
  exact hm

theorem mkTower_inj {as bs : List V} (hlen : as.length = bs.length)
    (h : mkTower as = mkTower bs) : as = bs := by
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← projS_mkTower i as h1, ← projS_mkTower i bs h2, h]

theorem towerSet_mem_univ {w : Nat} : ∀ {n} (T : TeleS V n),
    BoundS w T → towerSet w T ∈ˢ (univ w : V)
  | _, .nil, _ => unitSet_mem_univ w
  | _, .cons A B, hb => by
    simp only [towerSet]
    have h := sigma_mem_univ (u := w) (v := w) hb.1
      (fun a ha => towerSet_mem_univ (B a) (hb.2 a ha))
    rwa [show Nat.max w w = w from Nat.max_self w] at h

theorem towerSet_zero_mem_univZero : ∀ {n} (T : TeleS V n),
    towerSet 0 T ∈ˢ (univZero : V)
  | _, .nil => univ_zero (V := V) ▸ unitSet_mem_univ 0
  | _, .cons _ B => by
    show sigmaSet 0 _ (fun a => towerSet 0 (B a)) ∈ˢ (univZero : V)
    rw [sigmaSet_zero]
    exact truthVal_mem_univZero _

theorem towerSet_nil {w : Nat} : towerSet w (.nil : TeleS V 0) = unitSet := by
  rfl

/-! ## Degeneracy checks (build-time regressions) -/

example (a : V) : projS 0 (mkTower [a]) = a :=
  projS_mkTower 0 [a] (by simp)

example (a b : V) : projS 0 (mkTower [a, b]) = a ∧ projS 1 (mkTower [a, b]) = b :=
  ⟨projS_mkTower 0 [a, b] (by simp), projS_mkTower 1 [a, b] (by simp)⟩

example {w : Nat} {x : V} (hx : x ∈ˢ towerSet w (.nil : TeleS V 0)) :
    x = mkTower [] :=
  mem_unitSet_iff.mp hx

end ConLeche.SetTheory.Tower
