module

public import Soulgem.Theory.Native.ConvProg
public import Soulgem.Checker.Equality.Ops
public import Soulgem.Checker.Recursors.RedState

/-! The search keeps the store, and what `eqsame` says after it is so. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem nconvP_calls : nconvP.all (fun | .call _ f _ => (.nconv :: .eqsame :: convOps).contains f | .set .. | .skip => true | _ => false) = true := by decide +kernel

def ConvSpec (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop :=
  ∀ m G as, Inv m G B → Runs P n .nconv as m fun m' _ => ∃ G', Step m G B m' G' border

theorem eqsameP_sets : eqsameP.all (fun | .set .. | .skip | .refuse => true | _ => false) = true := by decide +kernel

theorem eqsame_moves (hP : P .eqsame = eqsameP) : Moves B P .eqsame := by
  intro m G as n hI
  unfold Runs; rw [hP]
  exact wp_all (J := fun m' _ => ∃ G', Step m G B m' G' border) (fun _ h => h) (fun h _ => by cases h) (fun _ _ {_ _ _ _ _} _ h _ => by cases h)
    (fun _ _ => trivial) eqsameP_sets ⟨G, .refl hI _⟩

theorem nconv_ok (hP : P .nconv = nconvP) (hs : Moves B P .eqsame) (ho : ∀ f ∈ convOps, Moves B P f) (n : Nat) : ConvSpec B P n := by
  intro m G as hI
  induction n using Nat.strongRecOn generalizing m G as with
  | _ n ih =>
    unfold Runs; rw [hP]
    refine wp_all (J := fun m' _ => ∃ G', Step m G B m' G' border) (fun _ h => h) (fun h _ => by cases h) (fun k hk x f as m' l _ hf ⟨G', S⟩ => ?_)
      (fun _ _ => trivial) nconvP_calls ⟨G, .refl hI _⟩
    refine wp_call fun j hj => ?_
    have to : Runs P j f (as.map (·.eval m' l)) m' fun m'' _ => ∃ G'', Step m' G' B m'' G'' border := by
      rcases List.mem_cons.mp (List.contains_iff_mem.mp hf) with rfl | hf
      · exact ih j (by omega) m' G' _ S.inv
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact hs m' G' _ j S.inv
        · exact ho f hf m' G' _ j S.inv
    exact wp_mono to fun _ _ ⟨G'', S'⟩ => ⟨G'', S.trans S' (Nat.le_refl _)⟩

def Asks (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) (R : Mem → Ghost → Nat → Nat → Prop) : Prop :=
  ∀ m G a b, Inv m G B → Runs P n .eqsame [a, b] m fun m' z => m' = m ∧ (z ≠ 0 → R m G a b)

theorem wp_ask {R : Mem → Ghost → Nat → Nat → Prop} {X : Mem → Prop} (hn : ∀ j < n, ∀ as, Runs P j .nconv as m fun m' _ => (∃ G', Step m G B m' G' border) ∧ X m')
    (he : ∀ j < n, Asks B P j R) {x y z : Nat} {a b : Exp} {l : Loc} {Q : Mem → Loc → Prop} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hb : b.eval m (set l y (a.eval m l)) = b.eval m l)
    (hQ : ∀ m' G' l' r, Step m G B m' G' border → X m' → (∀ i, i ≠ x → i ≠ y → i ≠ z → l' i = l i) → l' x = r →
      (r ≠ 0 → R m' G' (a.eval m l) (b.eval m l)) → Q m' l') :
    wp P (fun _ => True) n (sameP x a b y z) Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (call_of (fun j hj => hn j hj _) ?_)))))
  rintro m₁ r₁ ⟨⟨G₁, S⟩, hX⟩
  refine call_of (R := fun m' r => m' = m₁ ∧ (r ≠ 0 → R m₁ G₁ (a.eval m l) (b.eval m l))) (fun j hj => ?_) ?_
  · have := he j hj m₁ G₁ (a.eval m l) (b.eval m l) S.inv
    simpa only [List.map_cons, List.map_nil, Exp.eval, set, hb, hyz, Ne.symm hxy, Ne.symm hxz, ite_true, ite_false] using this
  · rintro _ r ⟨rfl, h⟩
    exact hQ _ G₁ _ r S hX (fun i h1 h2 h3 => by simp only [set, h1, h2, h3, ite_false]) (ite_eq_left rfl) h

theorem wp_same (hn : ∀ j < n, ConvSpec B P j) (he : ∀ j < n, RedSameSpec B P j) {x y z : Nat} {a b : Exp} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hb : b.eval m (set l y (a.eval m l)) = b.eval m l)
    (hQ : ∀ m' G' l' r, Step m G B m' G' border → (∀ i, i ≠ x → i ≠ y → i ≠ z → l' i = l i) → l' x = r →
      (r ≠ 0 → Is m' (a.eval m l) ∧ Is m' (b.eval m l) ∧ EqV m' G' B (a.eval m l) (b.eval m l)) → Q m' l') :
    wp P (fun _ => True) n (sameP x a b y z) Q m l :=
  wp_ask (X := fun _ => True) (R := fun m G a b => Is m a ∧ Is m b ∧ EqV m G B a b) (fun j hj as => wp_mono (hn j hj m G as hI) fun _ _ h => ⟨h, trivial⟩)
    he hyz hxy hxz hb fun m' G' l' r S _ => hQ m' G' l' r S

end Soulgem.R
