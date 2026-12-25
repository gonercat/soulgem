import Soulgem.Image.Asm
import Soulgem.Image.Scan

namespace Soulgem.X86.Ops

def read (N len : Nat) (off : Nat → Nat) (i : Nat) : Option Fetched :=
  force (off i) fun o => decodeK (N >>> (8 * o)) (len - o)

def each {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | j, a :: l => force j fun j => f j a :: each f (j + 1) l

theorem each_get {α β : Type} (f : Nat → α → β) : ∀ (l : List α) (j k : Nat) (h : k < l.length),
    (each f j l)[k]? = some (f (j + k) l[k])
  | a :: l, j, 0, _ => by simp [each, force_eq]
  | a :: l, j, k + 1, h => by
    simp only [each, force_eq, List.getElem?_cons_succ, List.getElem_cons_succ]
    rw [each_get f l (j + 1) k (by simpa using h), Nat.add_right_comm, Nat.add_assoc]

end Soulgem.X86.Ops
