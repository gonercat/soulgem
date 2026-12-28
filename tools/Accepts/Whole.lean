import Accepts.Call
import Soulgem.Image.Image
import Soulgem.Theory.Typing.Input

/-! From a followed script to the statement: the program stands in memory, the code table is what the decoder reads there, and the run read the whole file. -/

namespace Soulgem.Accepts
open Cpu
open C.Fin (M len pieces)

def text (t : Trie) (L : Nat) : Mem := .region false 0x400000 L t
/-- What the kernel leaves at `rsp`: one word on the command line, its address, and the word, which is empty. -/
def stack : Mem := .region false 0x200000 17 (.node (1 + 0x200010 * 2 ^ 64) .nil .nil)
def memory (t : Trie) (L : Nat) : Mem := .split 0x400000 stack (text t L)
/-- The registers at the start, which are open but for `rsp`, register 4. -/
def regs : Nat := 0x200000 <<< (64 * 4)
def first (t : Trie) (L entry F K : Nat) : Sys := { procs := [{ s := ⟨regs, none4, entry, memory t L⟩ }], file := F, size := K }

def equals (v w : Nat) : Option Unit := yes (Nat.beq v w) (some ()) none
noncomputable def textOk (t : Trie) (L entry : Nat) : Bool :=
  Nat.beq len L && Nat.beq (0x400000 + C.Fin.off C.Fin.ENTER) entry && pieces.all fun p => (getNum (text t L) 16 p.n (0x400000 + p.at') (equals p.N)).isSome

variable {t : Trie} {L entry : Nat}

theorem laid_cover {e : Nat} : ∀ {l : List X86.Piece} {o : Nat}, X86.laid e o l = true → ∀ i < e, o ≤ i → ∃ p ∈ l, p.at' ≤ i ∧ i < p.at' + p.n
  | [], o, h, i, h1, h2 => by have := Nat.eq_of_beq_eq_true h; omega
  | p :: l, o, h, i, h1, h2 => by
    simp only [X86.laid, X86.force_eq, Bool.and_eq_true] at h
    have := Nat.eq_of_beq_eq_true h.1
    by_cases hi : i < o + p.n
    · exact ⟨p, .head _, by omega, by omega⟩
    · obtain ⟨q, hq, h⟩ := laid_cover h.2 i h1 (by omega); exact ⟨q, .tail _ hq, h⟩

theorem text_ok (h : textOk t L entry = true) : M.img.length = L ∧ M.e = ⟨.ofNat 64 entry, .ofNat 64 0x400000, L⟩ ∧ (text t L).Ok 0 (2 ^ 64) ∧ L ≤ 2 ^ 46 ∧
    ∀ i < L, (text t L).byte (0x400000 + i) = M.img[i]? := by
  simp only [textOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain rfl := Nat.eq_of_beq_eq_true h1
  obtain rfl := Nat.eq_of_beq_eq_true h2
  have hl := C.Fin.len_ok
  have ho : (text t len).Ok 0 (2 ^ 64) := ⟨Nat.zero_le _, by show 0x400000 + len ≤ _; omega⟩
  refine ⟨C.Fin.img_len, rfl, ho, hl, fun i hi => ?_⟩
  obtain ⟨p, hp, a1, a2⟩ := laid_cover C.Fin.laid_all i hi (Nat.zero_le _)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (h3 p hp)
  obtain ⟨v, h4, -, -, h5⟩ := getNum_ok ho hu
  unfold equals at h4; rw [yes_eq] at h4
  split at h4
  · next e =>
    obtain rfl := Nat.eq_of_beq_eq_true e
    obtain ⟨r, h6, -⟩ := C.Fin.piece hp
    have := h5 (i - p.at') (by omega)
    rw [show 0x400000 + p.at' + (i - p.at') = 0x400000 + i by omega, ← bytes_get (show i - p.at' < p.n by omega)] at this
    have h7 := congrArg (·[i - p.at']?) h6
    simp only [List.getElem?_drop, show p.at' + (i - p.at') = i by omega] at h7
    rw [this, h7, List.getElem?_append_left (by rw [X86.length_bytesOf]; omega)]
  · cases h4

theorem text_byte {a : Nat} : (text t L).byte a = if 0x400000 ≤ a ∧ a - 0x400000 < L then (text t L).byte a else none := by
  unfold text; rw [Mem.byte_region]; split <;> rfl

theorem high_byte {a : Nat} (h : 0x400000 ≤ a) : (memory t L).byte a = (text t L).byte a := Mem.byte_split.trans (ite_eq_left h)

theorem stack_byte {a : Cpu.Word} {bs : Bytes} (h : ∀ i < bs.length, (a.plus i).toNat < 0x400000 ∧ stack.byte (a.plus i).toNat = bs[i]?) :
    Has (fun x => (memory t L).byte x.toNat) a bs := fun i hi =>
  (Mem.byte_split.trans (ite_eq_right (Nat.not_le_of_lt (h i hi).1))).trans (h i hi).2

theorem rsp {pc : Nat} : (⟨regs, none4, pc, memory t L⟩ : St).view.reg 4 = 0x200000 := congrArg (BitVec.ofNat 64) (show bits regs 256 64 = 0x200000 by decide +kernel)

theorem first_ok {F K : Nat} (h : textOk t L entry = true) : (first t L entry F K).Ok M.e ∧ Leads M.img (.live (first t L entry F K).kernel) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := text_ok h
  refine ⟨fun p hp => ?_, .start (args := [[]]) C.Fin.elf_all ⟨fun i hi => ?_, ⟨X86.bytesOf 1 8, rfl, by decide, rsp (t := t) (L := L) (pc := entry) ▸ stack_byte (a := 0x200000) (by decide)⟩, fun i a ha => ?_, by rw [h2]; rfl⟩⟩
  · obtain rfl := List.mem_singleton.mp hp
    refine ⟨⟨Nat.zero_le _, by decide, ⟨Nat.zero_le _, by decide⟩, Nat.le_refl _, by omega⟩, fun a ha => ?_, by simp⟩
    obtain ⟨j, hj, rfl⟩ := ha
    have hj : j < L := by rw [h2] at hj; exact hj
    show ((memory t L).byte _).isSome ∧ (memory t L).writes _ = _
    rw [show (M.e.text.start.plus j).toNat = 0x400000 + j by rw [h2]; exact plus_nat (by omega), high_byte (Nat.le_add_right ..), h5 j hj, List.getElem?_eq_getElem (by omega)]
    exact ⟨rfl, Mem.writes_split.trans ((ite_eq_left (Nat.le_add_right ..)).trans (by unfold text; rw [Mem.writes_region]; rfl))⟩
  · show (memory t L).byte (M.e.base.plus i).toNat = _
    rw [h1] at hi
    rw [show (M.e.base.plus i).toNat = 0x400000 + i by rw [h2]; exact plus_nat (by omega), high_byte (Nat.le_add_right ..), h5 i hi]
  · match i, ha with
    | 0, ha =>
      cases ha
      exact ⟨nofun, X86.bytesOf 0x200010 8, rfl, rsp (t := t) (L := L) (pc := entry) ▸ stack_byte (a := 0x200008) (by decide), stack_byte (by decide)⟩

/-- The decoder reads `f` at `a`. -/
def reads (t : Trie) (L a : Nat) (f : Fetched) : Bool :=
  force (min 15 (0x400000 + L - a)) fun n => (getNum (text t L) 1 n a fun v => yes (decide (decode (X86.bytesK v n) = some f)) (some ()) none).isSome

theorem reads_ok {a : Nat} {f : Fetched} (h : textOk t L entry = true) (hr : reads t L a f = true) : fetch M.img M.e (.ofNat 64 a) = some f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := text_ok h
  unfold reads at hr; rw [force_eq] at hr
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨v, h6, -, h7, h8⟩ := getNum_ok h3 hu
  generalize hn : min 15 (0x400000 + L - a) = n at *
  rw [yes_eq] at h6
  split at h6
  · next hd =>
    have hd := of_decide_eq_true hd
    rw [X86.bytesK_eq] at hd
    have n0 : n ≠ 0 := fun e => by subst e; cases hd
    have ha : 0x400000 ≤ a := by
      have := h8 0 (by omega)
      rw [text_byte] at this
      split at this
      · omega
      · cases this
    have e : (BitVec.ofNat 64 a - M.e.base).toNat = a - 0x400000 := by rw [h2, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hw : X86.bytesOf v n = (M.img.drop (a - 0x400000)).take n := by
      apply List.ext_getElem?; intro i
      by_cases hi : i < n
      · rw [bytes_get hi, ← h8 i hi, List.getElem?_take_of_lt hi, List.getElem?_drop, ← h5 _ (by omega)]; congr 1; omega
      · rw [List.getElem?_eq_none (by rw [X86.length_bytesOf]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
    unfold Cpu.fetch
    rw [e, ite_eq_left (by omega), ← List.take_append_drop n (M.img.drop _), ← hw]
    exact decode_append hd
  · cases h6

def Block.check (t : Trie) (L : Nat) : Nat → Block → Bool
  | _, .nil => true
  | a, .cons n i r => Nat.blt a n && fits i && reads t L a (.op i (n - a)) && r.check t L n
def Code.check (t : Trie) (L : Nat) : Code → Bool
  | .none => true
  | .at a x => x.check t L a
  | .split _ l r => l.check t L && r.check t L

theorem check_split {s : Nat} {l r : Code} (hl : l.check t L = true) (hr : r.check t L = true) : (Code.split s l r).check t L = true := by
  simp only [Code.check, hl, hr, Bool.and_self]

theorem Block.check_ok (h : textOk t L entry = true) : ∀ {x : Block} {a : Nat}, x.check t L a = true → x.Good (Fact M.img M.e) a
  | .nil, _, _ => trivial
  | .cons n i r, a, hc => by
    simp only [Block.check, Bool.and_eq_true] at hc
    have := Nat.le_of_ble_eq_true hc.1.1.1
    exact ⟨⟨n - a, reads_ok h hc.1.2, by omega, hc.1.1.2⟩, check_ok h hc.2⟩

theorem Code.check_ok (h : textOk t L entry = true) : ∀ {c : Code}, c.check t L = true → c.Good (Fact M.img M.e)
  | .none, _ => trivial
  | .at _ _, hc => Block.check_ok h hc
  | .split _ l r, hc => by
    simp only [Code.check, Bool.and_eq_true] at hc
    exact ⟨check_ok h hc.1, check_ok h hc.2⟩

theorem follow_append {c : Code} {calls : List Nat} {l' : List (Nat × Act)} {S₂ : Sys} : ∀ {l S S₁}, follow c calls l S = some S₁ → follow c calls l' S₁ = some S₂ →
    follow c calls (l ++ l') S = some S₂
  | [], _, _, h, h' => by cases h; exact h'
  | (i, x) :: l, S, S₁, h, h' => by
    unfold follow at h
    show (match step c calls i x S with | some S => follow c calls (l ++ l') S | none => none) = _
    split at h
    · next hx => rw [hx]; exact follow_append h h'
    · cases h

/-- From byte `x` on the reads join each other up to `K`, and the last one is at `K`. -/
def joins (K : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => false
  | x, (o, n) :: l => Nat.beq o x && Nat.ble 1 n && if K ≤ x then Nat.beq x K && l.isEmpty else joins K (min K (x + n)) l

/-- Some last reads join from the first byte to the end. -/
def readAll (S : Sys) : Bool := (List.range S.reads.length).any fun k => joins S.size 0 (S.reads.drop k)

def Sys.answer (S : Sys) (r : Nat × Nat) : ReadEv := ⟨r.1, r.2, X86.bytesOf (S.file >>> (8 * r.1)) (S.got r.1 r.2)⟩

theorem answer_at {S : Sys} {r : Nat × Nat} {i : Nat} (h1 : r.1 ≤ i) (h2 : i < r.1 + S.got r.1 r.2) : (S.answer r).at i = some (.ofNat (bits S.file (8 * i) 8)) := by
  unfold ReadEv.at Sys.answer
  rw [ite_eq_left h1, bytes_get (show i - r.1 < _ by omega), bits_shift]
  congr 3; show 8 * r.1 + 8 * (i - r.1) = _; omega

theorem joins_ok {S : Sys} : ∀ {l : List (Nat × Nat)} {x : Nat}, joins S.size x l = true →
    (∀ i, x ≤ i → i < S.size → ∃ r ∈ l, r.1 ≤ i ∧ i < r.1 + S.got r.1 r.2) ∧ (∀ r ∈ l, S.got r.1 r.2 = 0 → r.1 = S.size) ∧ ∃ r ∈ l, 0 < r.2 ∧ r.1 = S.size
  | [], _, h => by cases h
  | (o, n) :: l, x, h => by
    simp only [joins, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    unfold Sys.got
    split at h3
    · next hx =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h3
      obtain ⟨h3, rfl⟩ := h3
      have h3 := Nat.eq_of_beq_eq_true h3
      exact ⟨fun i _ _ => by omega, fun r hr _ => by rw [List.mem_singleton.mp hr]; exact h3, _, .head _, h2, h3⟩
    · next hx =>
      obtain ⟨a, b, r, hr, c⟩ := joins_ok h3
      refine ⟨fun i h4 h5 => ?_, fun r hr h => ?_, r, .tail _ hr, c⟩
      · by_cases hi : i < min S.size (o + n)
        · exact ⟨_, .head _, h4, by show i < o + min n (S.size - o); omega⟩
        · obtain ⟨r, hr, h⟩ := a i (by omega) h5; exact ⟨r, .tail _ hr, h⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd h (by show ¬ min n (S.size - o) = 0; omega)
        · exact b r hr h

theorem input_ok {S : Sys} {k : Nat} (h : joins S.size 0 (S.reads.drop k) = true) : inputOf S.kernel.reads = some (X86.bytesOf S.file S.size) := by
  obtain ⟨a, b, r, hr, c⟩ := joins_ok h
  have hl := X86.length_bytesOf S.file S.size
  rw [show S.kernel.reads = (S.reads.take k).map S.answer ++ (S.reads.drop k).map S.answer by rw [← List.map_append, List.take_append_drop]; rfl]
  refine input_of_tiles ⟨fun r hr i x hx => ?_, fun i hi => ?_, fun r hr he => ?_, S.answer r, List.mem_map_of_mem hr, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
    have h2 : r.1 ≤ i ∧ i < r.1 + S.got r.1 r.2 := by
      unfold ReadEv.at Sys.answer at hx
      split at hx
      · next h =>
        have := (List.getElem?_eq_some_iff.mp hx).1
        rw [X86.length_bytesOf] at this
        have this : i - r.1 < S.got r.1 r.2 := this
        have h : r.1 ≤ i := h
        exact ⟨h, by omega⟩
      · cases hx
    rw [answer_at h2.1 h2.2] at hx
    rw [← hx, bytes_get (by unfold Sys.got at h2; omega)]
  · rw [hl] at hi
    obtain ⟨r, hr, h1, h2⟩ := a i (Nat.zero_le _) hi
    exact ⟨_, List.mem_map_of_mem hr, by rw [answer_at h1 h2]; rfl⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr
    simp only [ReadEv.isEnd, Bool.and_eq_true, List.isEmpty_iff] at he
    rw [hl]; exact b r ‹_› (by have := congrArg List.length he.2; rwa [show (S.answer _).got = X86.bytesOf _ _ from rfl, X86.length_bytesOf] at this)
  · have e : S.got r.1 r.2 = 0 := by unfold Sys.got; omega
    simp [ReadEv.isEnd, Sys.answer, e, X86.bytesOf, c.1]

/-- The first process has ended with 0, the last reads show that `F`, `K` is all of the input, and the output is `Q`, `n`. -/
def done (S : Sys) (F K Q n : Nat) : Bool :=
  (match S.procs with | p :: _ => p.code == some 0 | [] => false) && Nat.beq S.file F && Nat.beq S.size K && readAll S && decide (bytes S.out = X86.bytesOf Q n)

theorem accepts_of {c : Code} {calls : List Nat} {l : List (Nat × Act)} {S : Sys} {F K Q n : Nat} (h : textOk t L entry = true) (hc : c.check t L = true)
    (hs : calls.all (fun a => reads t L a .syscall) = true) (hr : follow c calls l (first t L entry F K) = some S) (hd : done S F K Q n = true) :
    ∃ k, Leads C.Fin.image (.live k) ∧ k.failed = false ∧ k.run.input = some (X86.bytesOf F K) ∧ k.run.exit = .code 0 ∧ k.run.reported = X86.bytesOf Q n := by
  simp only [done, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hd
  obtain rfl := Nat.eq_of_beq_eq_true h2
  obtain rfl := Nat.eq_of_beq_eq_true h3
  obtain ⟨a1, a2⟩ := first_ok (F := S.file) (K := S.size) h
  refine ⟨S.kernel, C.Fin.img_eq ▸ (follow_ok C.Fin.elf_all (Code.check_ok h hc) (fun a ha => reads_ok h (List.all_eq_true.mp hs a ha)) a1 a2 hr).2, rfl, ?_, ?_, h5⟩
  · obtain ⟨k, -, h⟩ := List.any_eq_true.mp h4; exact input_ok h
  · show (((S.procs.map Proc.view)[0]?).bind Cpu.Proc.ended).getD .killed = _
    split at h1
    · next p l hp => rw [hp]; show (p.code.map Exit.code).getD .killed = _; rw [beq_iff_eq.mp h1]; rfl
    · cases h1

end Soulgem.Accepts
