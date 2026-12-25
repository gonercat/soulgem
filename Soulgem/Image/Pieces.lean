import Soulgem.Image.Code

/-! Each piece of the image is one number, so that checking it handles only its own bytes. -/

namespace Soulgem.X86

structure Piece where
  at' : Nat
  N : Nat
  n : Nat

def bytesIn (l : List Piece) : Bytes := l.flatMap fun p => bytesOf p.N p.n

def laid (e : Nat) : Nat → List Piece → Bool
  | o, [] => o.beq e
  | o, p :: l => force o fun o => o.beq p.at' && laid e (o + p.n) l

theorem laid_ok {e : Nat} : ∀ {l : List Piece} {o : Nat} {pre : Bytes}, laid e o l = true → pre.length = o →
    (pre ++ bytesIn l).length = e ∧ ∀ p ∈ l, Holds (pre ++ bytesIn l) p.at' p.N p.n
  | [], o, pre, h, hp => ⟨by simp only [laid] at h; simp [bytesIn, hp, Nat.eq_of_beq_eq_true h], nofun⟩
  | p :: l, o, pre, h, hp => by
    simp only [laid, force_eq, Bool.and_eq_true] at h
    have ha := Nat.eq_of_beq_eq_true h.1
    have ih := laid_ok (pre := pre ++ bytesOf p.N p.n) h.2 (by simp [length_bytesOf, hp])
    have e' : pre ++ bytesIn (p :: l) = pre ++ bytesOf p.N p.n ++ bytesIn l := by simp [bytesIn]
    rw [e']
    refine ⟨ih.1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨bytesIn l, by rw [← ha, ← hp, List.append_assoc, List.drop_left], by simp [length_bytesOf]; omega⟩
    · exact ih.2 q hq

structure Chunk where
  o : Nat
  b : Blocks
  p : Piece

def glued : List Chunk → Blocks
  | [] => .none
  | [c] => c.b
  | c :: d :: l => .node d.o c.b (glued (d :: l))

theorem glued_all {P : Nat → Nat → Nat → Bool} : ∀ {l : List Chunk}, (∀ c ∈ l, c.b.all P = true) → (glued l).all P = true
  | [], _ => rfl
  | [c], h => h c (.head _)
  | c :: d :: l, h => all_node (h c (.head _)) (glued_all (l := d :: l) fun x hx => h x (.tail _ hx))

theorem chunks_ok {c : Code} {T : Blocks} {E : List Nat} {l : List Chunk} (ht : T = glued l) (hp : ∀ x ∈ l, Holds c x.p.at' x.p.N x.p.n)
    (h : l.all (fun x => walkAll T E x.b x.p.N x.p.n x.p.at') = true) : isolated (readAt c) T E = true := by
  have e : ∀ P, T.all P = (glued l).all P := fun P => by rw [ht]
  exact (e _).trans (glued_all fun x hx => walk_all (hp x hx) (List.all_eq_true.mp h x hx))

def chain : List Piece → Bytes
  | [] => .nil
  | [p] => bytesOf p.N p.n
  | p :: q :: l => .append (bytesOf p.N p.n) (chain (q :: l))

theorem chain_eq : ∀ l : List Piece, bytesIn l = chain l
  | [] => rfl
  | [p] => List.append_nil _
  | p :: q :: l => congrArg (bytesOf p.N p.n ++ ·) (chain_eq (q :: l))

inductive Cells
  | one (a N : Nat)
  | two (mid : Nat) (l r : Cells)

def Cells.get : Cells → Nat → Nat
  | .one a N, i => force i fun i => (N >>> (32 * (i - a))) % 2 ^ 32
  | .two m l r, i => force i fun i => bif Nat.blt i m then l.get i else r.get i

def Fetched.len : Fetched → Nat
  | .syscall => 2
  | .op c => c.len

def dec : Nat → Nat → Nat → List Fetched
  | 0, _, _ => []
  | n + 1, M, m => force M fun M => force m fun m => match decodeK M m with
    | some f => force f.len fun k => bif k.ble m then f :: dec n (M >>> (8 * k)) (m - k) else []
    | none => []

def elfOf (h : Bytes) (len : Nat) : Option Elf :=
  let u (off n : Nat) := Cpu.le ((h.drop off).take n)
  if h.take 9 = [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0]
    ∧ u 16 2 = 2 ∧ u 18 2 = 62 ∧ u 20 4 = 1
    ∧ u 32 8 = 64 ∧ u 52 2 = 64 ∧ u 54 2 = 56 ∧ u 56 2 = 1
    ∧ u 64 4 = 1 ∧ u 68 4 = 5 ∧ u 72 8 = 0 ∧ u 96 8 = len ∧ u 104 8 = len ∧ u 112 8 = 4096
    ∧ u 80 8 % 4096 = 0 ∧ 65536 ≤ u 80 8 ∧ u 80 8 + len ≤ 2 ^ 46
  then some ⟨.ofNat 64 (u 24 8), .ofNat 64 (u 80 8), len⟩ else none

theorem elf_of {img h t : Bytes} (e : img = h ++ t) (hh : h.length = 120) : elf? img = elfOf h img.length := by
  have u : ∀ off n, off + n ≤ 120 → (img.drop off).take n = (h.drop off).take n := fun off n l => by
    rw [e, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have t9 : img.take 9 = h.take 9 := u 0 9 (by decide)
  unfold elf? elfOf
  simp only [t9, u 16 2 (by decide), u 18 2 (by decide), u 20 4 (by decide), u 24 8 (by decide), u 32 8 (by decide), u 52 2 (by decide), u 54 2 (by decide),
    u 56 2 (by decide), u 64 4 (by decide), u 68 4 (by decide), u 72 8 (by decide), u 80 8 (by decide), u 96 8 (by decide), u 104 8 (by decide), u 112 8 (by decide)]

end Soulgem.X86

namespace Soulgem.C
open X86 X86.Ops

def expects (off : Nat → Nat) (j : Nat) (l : List Item) : List Fetched := each (expect off) j l

theorem dec_len (c : I) (len : Nat) (rel : Int64) : (c.dec len rel).len = len := by
  cases c <;> first | rfl | (unfold I.dec; split <;> rfl)

theorem expect_len {off : Nat → Nat} {i : Nat} {it : Item} {len : Nat} (h : steps len off i it = true) : (expect off i it).len = off (i + 1) - off i ∧ off i < off (i + 1) := by
  simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1.1⟩
  cases it with
  | none => have := h.2; simp only [decide_eq_true_eq] at this; simp only [expect, Fetched.len]; omega
  | some c => exact dec_len c _ _

theorem dec_reads {c : Code} {off : Nat → Nat} {len : Nat} : ∀ {l : List Item} {M m j : Nat}, X86.Holds c (off j) M m → dec l.length M m = expects off j l →
    (each (steps len off) j l).all id = true → ∀ (k : Nat) (hk : k < l.length), readAt c (off (j + k)) = some (expect off (j + k) l[k])
  | it :: l, M, m, j, hc, h, hs, k, hk => by
    simp only [List.length_cons, dec, force_eq, expects, each] at h
    simp only [each, force_eq, List.all_cons, id, Bool.and_eq_true] at hs
    obtain ⟨e, lt⟩ := expect_len hs.1
    split at h
    · next f hf =>
      cases q : f.len.ble m with
      | false => rw [q] at h; cases h
      | true =>
        rw [q] at h
        injection h with h1 h2
        subst h1
        rw [e] at h2 q
        have le := Nat.le_of_ble_eq_true q
        have hc' := (hc.cut le).2
        rw [Nat.add_sub_cancel' (Nat.le_of_lt lt)] at hc'
        cases k with
        | zero =>
          show readAt c (off j) = _
          rw [readAt, ite_eq_left (by obtain ⟨_, -, h⟩ := hc; omega)]
          exact hc.decodeK hf
        | succ k =>
          have := dec_reads hc' h2 hs.2 k (Nat.lt_of_succ_lt_succ hk)
          rw [show j + (k + 1) = j + 1 + k by omega]
          exact this
    · cases h

variable {M : Im} {j : Nat} {l : List Item} {len : Nat}

theorem items_of {p : Piece} (hp : X86.Holds M.img p.at' p.N p.n) (hl : M.img.length = len) (hm : len ≤ 2 ^ 46) (ho : M.off j = p.at') (hb : dec l.length p.N p.n = expects M.off j l)
    (hs : (each (steps len M.off) j l).all id = true) : M.Items j l := by
  intro k it hk
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  clear hk
  have hk := hk'
  have h2 := List.all_eq_true.mp hs _ (List.mem_of_getElem? (each_get _ _ _ _ hk))
  simp only [C.steps, id, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2
  have hf := readAt_fetch (c := M.img) (e := M.e) (by omega) (M.off (j + k)) _ (dec_reads (ho ▸ hp) hb hs k hk)
  generalize l[k] = it at hf h5
  cases it with
  | none =>
    simp only [decide_eq_true_eq] at h5
    refine ⟨hf, ?_⟩
    show M.e.addr _ + .ofNat 2 = M.e.addr _
    rw [addr_len, h5]
  | some c =>
    intro R gs rs out d
    refine ⟨_, _, hf, ?_, fun t ht => ?_⟩
    · show M.e.addr _ + _ = M.e.addr _
      rw [addr_len, show M.off (j + k) + (M.off (j + k + 1) - M.off (j + k)) = M.off (j + k + 1) by omega]
    · simp only [ht, decide_eq_true_eq] at h5 ⊢
      have hz : (Int64.ofInt ((M.off t : Int) - M.off (j + k + 1))).toInt = (M.off t : Int) - M.off (j + k + 1) :=
        Int64.toInt_ofInt_of_le (by omega) (by omega)
      show M.e.addr (M.off (j + k + 1)) + _ = M.e.addr (M.off t)
      rw [addr_add _ _ _ (by rw [hz]; omega), hz]
      congr 1; omega

end Soulgem.C
