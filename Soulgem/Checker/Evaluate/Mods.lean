module

public import Soulgem.Checker.Evaluate.Reset
public import Soulgem.Theory.Blocks.Proper

@[expose] public section

namespace Soulgem.R

variable {Φ : Table}

structure Fixed (Φ : Table) where
  B : Blocks Φ
  blocks : B = theBlocks Φ
  proper : Φ.Proper
  record : Nat → Option Name
  rank : Name → Nat
  out : Name → Bool
  pf : Name → Option Tree

theorem Fixed.laws (C : Fixed Φ) : C.B.Laws := C.blocks ▸ C.proper.laws

theorem Fixed.lawful (C : Fixed Φ) : C.B.Lawful := C.laws.lawful

theorem Fixed.typed (C : Fixed Φ) (c : Name) (ps : List Name) (A : Tree) (ls : List RawLevel)
    (ht : Φ.typeOf c = some (ps, A)) (hl : ls.length = ps.length) : Typed C.B (.const c ls) (A.instL ps ls) :=
  C.blocks ▸ C.proper.typed c ps A ls ht hl

@[reducible] def Tabs.and {B : Blocks Φ} (S T : Tabs B) : Tabs B where
  holds m G := S.holds m G ∧ T.holds m G
  keep h h' K e s q l := .imp (S.keep h h' K e s q l) (T.keep h h' K e s q l)
  drop h h' D := .imp (S.drop h h' D) (T.drop h h' D)

@[reducible] def marks (C : Fixed Φ) : Tabs C.B where
  holds m _ := ∀ r c, C.record r = some c → rd m .cm r ≠ 0 → Mark C.B C.rank C.out c (C.pf c)
  keep _ _ _ _ _ q _ h r c hr hm := h r c hr (by rwa [q.1 .cm (by decide)] at hm)
  drop _ _ D h r c hr hm := h r c hr (by rwa [D.same .cm (by decide) (by decide)] at hm)

variable {C : Fixed Φ} [Tabs C.B] {P : Fn → Stmt} {m m' : Mem} {G : Ghost}

inductive Calls (P : Fn → Stmt) (ops : List Fn) (m : Mem) : Mem → Prop
  | refl : Calls P ops m m
  | call {m₁ m₂ l} (f : Fn) (as : List Nat) (n : Nat) : Calls P ops m m₁ → f ∈ ops →
      (P f).exec P n m₁ (args as) = .go m₂ l → Calls P ops m m₂
  | again {m₁ m₂ m₃ l} (f : Fn) (as : List Nat) (n k : Nat) : Calls P ops m m₁ → f ∈ ops →
      (P f).exec P n m₁ (args as) = .stop m₂ → (P .again).exec P k m₂ (args []) = .go m₃ l → Calls P ops m m₃

def OpOk (P : Fn → Stmt) (C : Fixed Φ) [Tabs C.B] (f : Fn) : Prop :=
  ∀ m G as n, Inv m G C.B → Runs P n f as m fun m' _ => ∃ G', Inv m' G' C.B

theorem calls_ok {ops : List Fn} {I : Mem → Prop}
    (h : ∀ f ∈ ops, ∀ {m m' as n l}, I m → (P f).exec P n m (args as) = .go m' l → I m')
    (h' : ∀ f ∈ ops, ∀ {m m₁ m' as n k l}, I m → (P f).exec P n m (args as) = .stop m₁ → (P .again).exec P k m₁ (args []) = .go m' l → I m')
    (hr : Calls P ops m m') (hI : I m) : I m' := by
  induction hr with
  | refl => exact hI
  | call f as n _ hf e ih => exact h f hf ih e
  | again f as n k _ hf e e' ih => exact h' f hf ih e e'

theorem reset_op {X : Fn → Stmt} : OpOk (prog X) C .reset := fun _ _ as _ h =>
  wp_mono (reset_ok as h) fun _ _ ⟨G', _, hI⟩ => ⟨G', hI⟩

end Soulgem.R
