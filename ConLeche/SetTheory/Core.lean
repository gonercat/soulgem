module

@[expose] public section

/-! # The axiomatic core: ZF⁻ plus an ω-chain of Grothendieck universes -/

namespace ConLeche

universe u

def Equinumerous {V : Type u} (mem : V → V → Prop) (y u : V) : Prop :=
  ∃ f : V → V,
    (∀ z, mem z y → mem (f z) u) ∧
    (∀ z z', mem z y → mem z' y → f z = f z' → z = z') ∧
    (∀ w, mem w u → ∃ z, mem z y ∧ f z = w)

def IsTGUniverse {V : Type u} (mem : V → V → Prop) (u : V) : Prop :=
  (∀ y z, mem y u → mem z y → mem z u) ∧
  (∀ y z, mem y u → (∀ w, mem w z → mem w y) → mem z u) ∧
  (∀ y, mem y u → ∃ p, mem p u ∧ ∀ z, (∀ w, mem w z → mem w y) → mem z p) ∧
  (∀ y, (∀ w, mem w y → mem w u) → Equinumerous mem y u ∨ mem y u)

class SetTheory (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  upair : V → V → V
  mem_upair : ∀ {z a b : V}, Mem z (upair a b) ↔ z = a ∨ z = b
  sUnion : V → V
  mem_sUnion : ∀ {z x : V}, Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y
  power : V → V
  mem_power : ∀ {z x : V}, Mem z (power x) ↔ ∀ w, Mem w z → Mem w x
  regularity : ∀ x : V, (∃ y, Mem y x) → ∃ y, Mem y x ∧ ¬ ∃ z, Mem z y ∧ Mem z x
  image : (V → V) → V → V
  mem_image : ∀ {f : V → V} {a z : V}, Mem z (image f a) ↔ ∃ w, Mem w a ∧ z = f w
  univChain : Nat → V
  univChain_mem : ∀ n : Nat, Mem (univChain n) (univChain (n + 1))
  univChain_tg : ∀ n : Nat, IsTGUniverse Mem (univChain n)

namespace SetTheory

@[inherit_doc] scoped infix:50 " ∈ˢ " => Mem

variable {V : Type u} [SetTheory V]

protected def Subset (x y : V) : Prop := ∀ z, z ∈ˢ x → z ∈ˢ y

@[inherit_doc] scoped infix:50 " ⊆ˢ " => SetTheory.Subset

theorem Subset.refl (x : V) : x ⊆ˢ x := fun _ hz => hz

theorem Subset.trans {x y z : V} (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ z) : x ⊆ˢ z :=
  fun w hw => h₂ w (h₁ w hw)

theorem Subset.antisymm {x y : V} (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ x) : x = y :=
  ext fun z => ⟨h₁ z, h₂ z⟩

theorem mem_power_iff_subset {z x : V} : z ∈ˢ power x ↔ z ⊆ˢ x := mem_power

end SetTheory

end ConLeche
