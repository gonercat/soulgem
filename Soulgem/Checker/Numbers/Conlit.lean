module

public import Soulgem.Checker.Numbers.NumOps

/-! `Nat.zero` and `Nat.succ` of a number are numbers. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {X : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost}

theorem natTree_plain (k : Nat) : (natTree k).levelsIn [] ∧ (natTree k).lits = ∅ ∧ (natTree k).atoms = ∅ := by
  induction k <;> simp_all [natTree, Tree.levelsIn, Tree.lits, Tree.atoms]

theorem tr_nat (hB : B.Lawful) (w : World B) (k : Nat) : w.tr (.lit (.nat k)) = w.tr (natTree k) :=
  w.tr_lit hB (.nat k) (natTree_plain k).1 (natTree_plain k).2.1 (natTree_plain k).2.2

theorem nat_consts (k : Nat) : (Tree.lit (.nat k)).consts Φ = (natTree k).consts Φ :=
  lit_consts Φ (.nat k) (natTree_plain k).2.1

theorem red_zero (hB : B.Lawful) : Red B (.const `Nat.zero []) (.lit (.nat 0)) :=
  ⟨⟨by simp [Tree.atoms], fun w h => by rw [nat_consts]; exact h⟩,
    fun w _ a' _ ha hty => ⟨a', (tr_nat hB w 0).trans ha, hty⟩⟩

theorem red_succ (hB : B.Lawful) (k : Nat) : Red B (.app (.const `Nat.succ []) (.lit (.nat k))) (.lit (.nat (k + 1))) := by
  refine ⟨⟨by simp [Tree.atoms], fun w h => ?_⟩, fun w _ a' _ ha hty => ⟨a', Eq.trans ?_ ha, hty⟩⟩
  · have e : (Tree.app (.const `Nat.succ []) (.lit (.nat k))).consts Φ = (natTree (k + 1)).consts Φ := by
      show _ ∪ (Tree.lit (.nat k)).consts Φ = _
      rw [nat_consts]; rfl
    rwa [nat_consts, ← e]
  · have e1 := tr_nat hB w (k + 1)
    have e2 := tr_nat hB w k
    simp only [World.tr, natTree] at e1 e2 ⊢
    simp only [go] at e1 e2 ⊢
    rw [e1, e2]

variable [Tabs B]

/-- 0 name, 1 levels, 2 base of the arguments, 3 count; 4 argument, 5 the number 1. -/
def conlitP : Stmt :=
  4 ≔ L .st &2 ;;
  .ite (&1 ≐ #0 ⋏ &0 ≐ C 6 ⋏ &3 ≐ #0) (lit 0 0) (
  .ite (&1 ≐ #0 ⋏ &0 ≐ C 7 ⋏ &3 ≐ #1 ⋏ isNumC 4) (lit 5 1 ;; .call 0 .natop [&4, &5, #0]) (0 ≔ #0))

theorem conlit_ok (hB : B.Lawful) (hX : X .conlit = conlitP) (hi : ∀ j < n, InternSpec B (prog X) j)
    (ho : ∀ j < n, NatSpec B (prog X) j) : ConSpec B (prog X) n .conlit True := by
  intro m G a l p c nm us hI hc _ _ _ _ _
  show wp (prog X) _ n (X .conlit) _ _ _
  rw [hX]
  have S₀ : ∀ F, Step m G B m G F := fun F => .refl hI F
  have hnm := hI.con a l nm us hc
  obtain ⟨z1, z2, z3⟩ := hI.lits
  refine wp_mono (Q' := fun m' l => ∃ G', (∀ F, Step m G B m' G' F) ∧ (l 0 = 0 ∧ True ∧ (∀ i, rd m' .st i = rd m .st i) ∨
    l 0 ≠ 0 ∧ Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m p c)) (l 0))) ?_
    fun _ _ ⟨G', S, h⟩ => ⟨G', fun F => (S F).but, h⟩
  refine wp_seq (wp_set (wp_ite (fun h => ?_) fun _ => wp_ite (fun h => ?_) fun _ => wp_set ⟨G, S₀, .inl ⟨rfl, trivial, fun _ => rfl⟩⟩))
  · obtain ⟨h1, h2, h3⟩ : l = 0 ∧ a = rd m .gl 6 ∧ c = 0 := h
    subst h1; subst h3
    obtain rfl := z1 nm (h2 ▸ hnm)
    obtain rfl := z3 _ _ _ hc
    refine wp_const S₀ hi (by decide) fun m₁ G₁ v S K hv => ⟨G₁, S, .inr ⟨Nat.pos_iff_ne_zero.mp hv.is.1, hv.is, ?_⟩⟩
    rintro w s ⟨f, ts, rfl, h, rfl⟩ -
    cases h
    exact ⟨_, hv.fill, (red_zero hB).at w.toWorld⟩
  · obtain ⟨h1, h2, h3, h4⟩ : l = 0 ∧ a = rd m .gl 7 ∧ c = 1 ∧ _ := h
    subst h1; subst h3
    obtain rfl := z2 nm (h2 ▸ hnm)
    obtain rfl := z3 _ _ _ hc
    obtain ⟨k, hk⟩ := isNumC.num hI h4
    have hk : IsNum m G (rd m .st p) k := hk
    refine wp_seq (wp_const S₀ hi (by decide) fun m₁ G₁ v S K hv => ?_)
    refine wp_nat S ho (a := k) (b := 1) (o := 0) (by loc; exact hk.grow K) (by loc; exact hv) rfl fun m₂ G₂ r S₂ K₂ hr =>
      ⟨G₂, S₂, .inr ⟨Nat.pos_iff_ne_zero.mp hr.is.1, hr.is, ?_⟩⟩
    have hr : IsNum m₂ G₂ r (k + 1) := hr
    have hk₂ := (hk.grow K).grow K₂
    rintro w s ⟨f, ts, rfl, h, rfl⟩ -
    refine ⟨_, hr.fill, ?_⟩
    simp only [vec, List.range_one, List.map_cons, List.map_nil, Nat.add_zero] at h
    cases h with
    | cons h1 h2 =>
      cases h2
      have h1 := h1.2.resolve_left (Nat.pos_iff_ne_zero.mp hk₂.is.1)
      have e2 := hk₂.kind
      cases h1 with
      | leaf _ _ h5 =>
        rw [e2] at h5
        obtain rfl := Option.some.inj (h5.symm.trans hk₂.leaf)
        exact (red_succ hB k).at w.toWorld
      | _ => omega

end Soulgem.R
