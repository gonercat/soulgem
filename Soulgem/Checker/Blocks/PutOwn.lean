module

public import Soulgem.Checker.Blocks.InGroup
public import Soulgem.Theory.Blocks.Placed

@[expose] public section

namespace Soulgem

open Metalean

variable {Ss ps : List Name} {np : Nat}

def ownPut (Ss ps : List Name) (np i : Nat) : Tree :=
  if i < Ss.length then Tree.ownApp (Ss.getD (Ss.length - 1 - i) .anonymous) ps np np else .bvar (i - Ss.length)

def ownAtom (n i : Nat) : Tree := if i < n then .atom (n - 1 - i) (.sort .zero) else .bvar (i - n)

namespace Tree

theorem ownApp_head (S : Name) (d : Nat) : (ownApp S ps np d).head = .const S (ps.map .param) := head_apps ..

theorem ownApp_args (S : Name) (d : Nat) : (ownApp S ps np d).args.length = np := by simp [ownApp, args_apps, args]

theorem lift_apps' (s d : Nat) (as : List Tree) : ∀ f : Tree, (f.apps as).lift s d = (f.lift s d).apps (as.map (·.lift s d)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

theorem ownApp_lift (S : Name) (d : Nat) : (ownApp S ps np np).lift d 0 = ownApp S ps np (np + d) := by
  rw [ownApp, lift_apps', ownApp, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [Function.comp_def, lift, Nat.not_lt_zero, ite_false, bvar.injEq]
  omega

theorem put_head {S : Name} {us : List RawLevel} : ∀ {G : Tree} {d : Nat}, (∀ S ∈ Ss, S ∉ G.names) → S ∈ Ss →
    (G.put (ownPut Ss ps np) d).head = .const S us → (G.put (ownPut Ss ps np) d).args.length = np + G.args.length ∧
      ∃ i, G.head = .bvar i ∧ d ≤ i ∧ i - d < Ss.length
  | .app f a, d, hc, hS, h => by
    have ⟨h1, h2⟩ := put_head (G := f) (d := d) (fun S hS hm => hc S hS (.inl hm)) hS h
    refine ⟨?_, h2⟩
    simp only [put, args, List.length_append, List.length_singleton] at h1 ⊢
    omega
  | .bvar i, d, _, _, h => by
    simp only [put] at h ⊢
    split at h
    · cases h
    next hi =>
    rw [ite_eq_right hi]
    unfold ownPut at h ⊢
    split at h
    · next hj =>
      rw [ite_eq_left hj, ownApp_lift, ownApp_args]
      exact ⟨rfl, i, rfl, by omega, hj⟩
    · cases h
  | .const c _, _, hc, hS, h => by cases h; exact absurd rfl (hc _ hS)
  | .atom .., _, _, _, h | .sort _, _, _, _, h | .lam .., _, _, _, h | .pi .., _, _, _, h | .letE .., _, _, _, h
  | .proj .., _, _, _, h | .lit _, _, _, _, h => by cases h

theorem put_eq_ownApp {S : Name} (hS : S ∈ Ss) {G : Tree} {d : Nat} (hc : ∀ S ∈ Ss, S ∉ G.names)
    (h : G.put (ownPut Ss ps np) d = ownApp S ps np (np + d)) : ∃ i, G = .bvar i ∧ d ≤ i ∧ i - d < Ss.length := by
  obtain ⟨h1, i, h2, h3⟩ := put_head hc hS (by rw [h, ownApp_head])
  rw [h, ownApp_args] at h1
  have h4 : G.args = [] := List.eq_nil_of_length_eq_zero (by omega)
  cases G <;> first | exact ⟨i, h2, h3⟩ | simp [args] at h4 | cases h2

theorem own_other {G t : Tree} {d : Nat} (hc : ∀ S ∈ Ss, S ∉ G.names) (hG : ∀ i, G ≠ .bvar i)
    (ht : G.put (ownPut Ss ps np) d = t) :
    (List.range Ss.length).find? (fun i => decide (t = ownApp (Ss.getD i .anonymous) ps np (np + d))) = none := by
  refine List.find?_eq_none.mpr fun i hi h => ?_
  have hi := List.mem_range.mp hi
  obtain ⟨j, h1, _⟩ := put_eq_ownApp (S := Ss.getD i .anonymous) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
    hc (ht.trans (of_decide_eq_true h))
  exact hG j h1

theorem own_put (hn : Ss.Nodup) {G : Tree} {d : Nat} (ha : G.atoms = ∅) (hc : ∀ S ∈ Ss, S ∉ G.names) :
    (G.put (ownPut Ss ps np) d).own Ss ps np (np + d) = G.put (ownAtom Ss.length) d := by
  induction G generalizing d with
  | bvar i =>
    by_cases hi : i < d
    · have e (W : Nat → Tree) : (Tree.bvar i).put W d = .bvar i := by simp [put, hi]
      rw [e, e]
      unfold own
      have : (List.range Ss.length).find? (fun j => decide (Tree.bvar i = ownApp (Ss.getD j .anonymous) ps np (np + d))) = none := by
        refine List.find?_eq_none.mpr fun j _ h => ?_
        have := congrArg head (of_decide_eq_true h)
        rw [ownApp_head] at this
        cases this
      rw [this]
    · by_cases hj : i - d < Ss.length
      · have e1 : (Tree.bvar i).put (ownPut Ss ps np) d = ownApp (Ss.getD (Ss.length - 1 - (i - d)) .anonymous) ps np (np + d) := by
          simp only [put, ite_eq_right hi, ownPut, ite_eq_left hj, ownApp_lift]
        have e2 : (Tree.bvar i).put (ownAtom Ss.length) d = .atom (Ss.length - 1 - (i - d)) (.sort .zero) := by
          simp only [put, ite_eq_right hi, ownAtom, ite_eq_left hj, lift]
        rw [e1, e2]
        unfold own
        have h1 : Ss.length - 1 - (i - d) < Ss.length := by omega
        have : (List.range Ss.length).find? (fun j => decide (ownApp (Ss.getD (Ss.length - 1 - (i - d)) .anonymous) ps np (np + d) =
            ownApp (Ss.getD j .anonymous) ps np (np + d))) = some (Ss.length - 1 - (i - d)) := by
          refine List.find?_range_eq_some.mpr ⟨by simp, List.mem_range.mpr h1, fun j hj' => ?_⟩
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          have h2 := congrArg head h
          rw [ownApp_head, ownApp_head, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
            List.getElem?_eq_getElem (Nat.lt_trans hj' h1)] at h2
          exact absurd (hn.getElem_inj.mp (const.inj h2).1) (by omega)
        rw [this]
      · have e (W : Nat → Tree) (h : W (i - d) = .bvar (i - d - Ss.length)) : (Tree.bvar i).put W d = .bvar (i - d - Ss.length + d) := by
          simp only [put, ite_eq_right hi, h, lift, Nat.not_lt_zero, ite_false]
        rw [e _ (by simp [ownPut, hj]), e _ (by simp [ownAtom, hj])]
        unfold own
        have : (List.range Ss.length).find? (fun j => decide (Tree.bvar (i - d - Ss.length + d) = ownApp (Ss.getD j .anonymous) ps np (np + d))) = none := by
          refine List.find?_eq_none.mpr fun j _ h => ?_
          have := congrArg head (of_decide_eq_true h)
          rw [ownApp_head] at this
          cases this
        rw [this]
  | atom k A => exact absurd ha fun h => (h ▸ (.inl rfl : (k, A) ∈ (Tree.atom k A).atoms) : (k, A) ∈ (∅ : Set _)).elim
  | sort | const | lit =>
    have := own_other (ps := ps) (np := np) (d := d) hc (fun _ h => by cases h) rfl
    unfold own; rw [this]; rfl
  | app f a h1 h2 =>
    have h0 := own_other (ps := ps) (np := np) (d := d) hc (fun _ h => by cases h) rfl
    have ⟨a1, a2⟩ := Set.union_empty_iff.mp ha
    unfold own; rw [h0]
    exact congrArg₂ Tree.app (h1 a1 fun S hS hm => hc S hS (.inl hm)) (h2 a2 fun S hS hm => hc S hS (.inr hm))
  | lam A c h1 h2 | pi A c h1 h2 =>
    have h0 := own_other (ps := ps) (np := np) (d := d) hc (fun _ h => by cases h) rfl
    have ⟨a1, a2⟩ := Set.union_empty_iff.mp ha
    unfold own; rw [h0]
    exact congrArg₂ _ (h1 a1 fun S hS hm => hc S hS (.inl hm)) (h2 (d := d + 1) a2 fun S hS hm => hc S hS (.inr hm))
  | letE A v c h1 h2 h3 =>
    have h0 := own_other (ps := ps) (np := np) (d := d) hc (fun _ h => by cases h) rfl
    have ⟨a0, a3⟩ := Set.union_empty_iff.mp ha
    have ⟨a1, a2⟩ := Set.union_empty_iff.mp a0
    have h3 := h3 (d := d + 1) a3 fun S hS hm => hc S hS (.inr hm)
    unfold own; rw [h0]
    show Tree.letE _ _ _ = Tree.letE _ _ _
    rw [h1 a1 fun S hS hm => hc S hS (.inl (.inl hm)), h2 a2 fun S hS hm => hc S hS (.inl (.inr hm)), show np + d + 1 = np + (d + 1) from rfl, h3]
  | proj S i e h1 =>
    have h0 := own_other (ps := ps) (np := np) (d := d) hc (fun _ h => by cases h) rfl
    unfold own; rw [h0]
    exact congrArg (Tree.proj S i) (h1 ha fun S hS hm => hc S hS (.inr hm))

theorem put_atoms_empty {W : Nat → Tree} (hW : ∀ i, (W i).atoms = ∅) (t : Tree) (ht : t.atoms = ∅) (d : Nat) : (t.put W d).atoms = ∅ := by
  induction t generalizing d <;> simp_all [put, atoms, Set.union_empty_iff]
  split <;> simp_all [atoms, lift_atoms]

theorem ownPut_atoms (i : Nat) : (ownPut Ss ps np i).atoms = ∅ := by
  unfold ownPut
  split
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [ownApp, atoms_apps] at hx
    rcases hx with hx | ⟨a, ha, hx⟩
    · exact hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact hx
  · rfl

end Tree

theorem RawBlock.Splits.of_put {b : RawBlock} {ps : List Name} {t G : Tree} (hn : (b.types.map (·.name)).Nodup) (ha : G.atoms = ∅)
    (hc : ∀ T ∈ b.types, T.name ∉ G.names) (h : G.put (ownPut (b.types.map (·.name)) ps b.nparams) 0 = b.rest t) : b.Splits ps t G := by
  refine ⟨ha, h ▸ Tree.put_atoms_empty Tree.ownPut_atoms G ha 0, ?_⟩
  rw [← h]
  have := Tree.own_put (ps := ps) (np := b.nparams) hn (G := G) (d := 0) ha fun S hS => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    exact hc T hT
  rw [List.length_map] at this
  exact this

end Soulgem
