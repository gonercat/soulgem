import Soulgem.Image.Pieces
import Soulgem.Compiler.Lit

namespace Soulgem.C
open X86 X86.Ops

inductive Codes
  | one (a : Nat) (l : List I)
  | two (mid : Nat) (l r : Codes)

def Codes.getC : Codes → Nat → Option I
  | .one a l, i => if a ≤ i then l[i - a]? else none
  | .two m l r, i => if i < m then l.getC i else r.getC i

def nthC (l : List I) (i : Nat) : Option I := l[i]?

/-- `l[i]?` by recursors, for the kernel. -/
@[implemented_by nthC] def nth (l : List I) : Nat → Option I :=
  l.rec (motive := fun _ => Nat → Option I) (fun _ => none) fun a _ r i => i.rec (motive := fun _ => Option I) (some a) fun n _ => r n

@[implemented_by Codes.getC] def Codes.get (t : Codes) (i : Nat) : Option I :=
  t.rec (motive := fun _ => Option I) (fun a l => (Nat.ble a i).rec (motive := fun _ => Option I) none (nth l (i - a)))
    fun m _ _ l r => (Nat.blt i m).rec (motive := fun _ => Option I) r l

theorem nth_eq : ∀ (l : List I) (i : Nat), nth l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth_eq l i

def Codes.leaves : Codes → List (Nat × List I)
  | .one a l => [(a, l)]
  | .two _ l r => l.leaves ++ r.leaves

theorem Codes.get_leaf {i : Nat} {c : I} : ∀ {t : Codes}, t.get i = some c → ∃ a l, (a, l) ∈ t.leaves ∧ a ≤ i ∧ l[i - a]? = some c
  | .one a l, h => by
    change (Nat.ble a i).rec (motive := fun _ => Option I) none (nth l (i - a)) = _ at h
    cases e : Nat.ble a i with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; replace h := (nth_eq l (i - a)).symm.trans h; exact ⟨a, l, .head _, Nat.le_of_ble_eq_true e, h⟩
  | .two m l r, h => by
    change (Nat.blt i m).rec (motive := fun _ => Option I) (r.get i) (l.get i) = _ at h
    cases e : Nat.blt i m <;> rw [e] at h
    · obtain ⟨a, x, h1, h2⟩ := get_leaf (t := r) h; exact ⟨a, x, List.mem_append_right _ h1, h2⟩
    · obtain ⟨a, x, h1, h2⟩ := get_leaf (t := l) h; exact ⟨a, x, List.mem_append_left _ h1, h2⟩

structure Sheet where
  a : Nat
  l : List I
  p : Piece

structure Sheets (off : Nat → Nat) (len : Nat) (s : List Sheet) : Prop where
  bytes : (s.map fun x => dec x.l.length x.p.N x.p.n) = s.map fun x => expects off x.a (x.l.map some)
  steps : (s.all fun x => Nat.beq (off x.a) x.p.at' && (each (steps len off) x.a (x.l.map some)).all id) = true

theorem Sheets.items {M : Im} {len : Nat} {s : List Sheet} (h : Sheets M.off len s) (hl : M.img.length = len) (hm : len ≤ 2 ^ 46)
    (hp : ∀ x ∈ s, X86.Holds M.img x.p.at' x.p.N x.p.n) : ∀ x ∈ s, M.Items x.a (x.l.map some) := by
  intro x hx
  have h1 := List.map_inj_left.mp h.bytes x hx
  have h2 := List.all_eq_true.mp h.steps x hx
  simp only [Bool.and_eq_true] at h2
  exact items_of (hp x hx) hl hm (Nat.eq_of_beq_eq_true h2.1) (by rw [List.length_map]; exact h1) h2.2

theorem code_at_of {M : Im} {t : Codes} (h : ∀ x ∈ t.leaves, M.Items x.1 (x.2.map some)) (X : Ctx) (h1 : X.img = M.img) (h2 : X.e = M.e) (h3 : X.off = M.off)
    (i : Nat) (c : I) (hc : t.get i = some c) : At X i c := by
  obtain ⟨a, l, hm, le, hi⟩ := t.get_leaf hc
  have := h _ hm (i - a) (some c) (by rw [List.getElem?_map, hi]; rfl) X.R X.gs X.rs X.out X.dead
  rw [Nat.add_sub_cancel' le] at this
  obtain ⟨img, e, R, o, gs, rs, out, d⟩ := X
  cases h1; cases h2; cases h3
  exact this

end Soulgem.C
