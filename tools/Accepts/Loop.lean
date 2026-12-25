import Accepts.Mem
import Accepts.Run

/-! Rounds of a loop that clears cells, over cells that hold 0 already, taken as one step. A round: `heads`, `Form.probe`, a jump over the store, `tails`, `jb`. -/

namespace Soulgem.Accepts
open X86 (Elf)
open Cpu

variable {img : Bytes} {e : Elf}

def Trie.blankC (M : Nat) (t : Trie) (a b : Nat) : Bool := match t with
  | .nil => true
  | .node v l r => b ≤ a || ((a != 0 || v &&& M == 0) && l.blankC M (a / 2) (b / 2) && r.blankC M ((a - 1) / 2) ((b - 1) / 2))
@[implemented_by Trie.blankC] def Trie.blank (M : Nat) (t : Trie) : Nat → Nat → Bool :=
  Trie.rec (fun _ _ => true) (fun v _ _ il ir a b => force a fun a => force b fun b => yes (Nat.ble b a) true
    (yes (yes (Nat.beq a 0) (Nat.beq (Nat.land v M) 0) true) (yes (il (Nat.div a 2) (Nat.div b 2)) (ir (Nat.div (Nat.sub a 1) 2) (Nat.div (Nat.sub b 1) 2)) false) false)) t

theorem Trie.blank_node {M v : Nat} {l r : Trie} {a b : Nat} : (Trie.node v l r).blank M a b = true ↔
    b ≤ a ∨ (a = 0 → v &&& M = 0) ∧ l.blank M (a / 2) (b / 2) = true ∧ r.blank M ((a - 1) / 2) ((b - 1) / 2) = true := by
  have : (Trie.node v l r).blank M a b = force a fun a => force b fun b => yes (Nat.ble b a) true
    (yes (yes (Nat.beq a 0) (Nat.beq (Nat.land v M) 0) true) (yes (l.blank M (Nat.div a 2) (Nat.div b 2)) (r.blank M (Nat.div (Nat.sub a 1) 2) (Nat.div (Nat.sub b 1) 2)) false) false) := rfl
  rw [this]; simp only [force_eq, yes_eq, Nat.beq_eq, Nat.ble_eq]
  by_cases h : b ≤ a
  · simp [h]
  · by_cases h0 : a = 0
    · subst h0; simp only [h, ite_false, ite_true, false_or, true_implies]
      by_cases hv : Nat.land v M = 0
      · simp only [Nat.beq_eq, hv, ite_true, show v &&& M = 0 from hv, true_and]
        cases l.blank M (Nat.div 0 2) (Nat.div b 2) <;> simp_all [n_div]
      · simp only [Nat.beq_eq, hv, ite_false, show ¬ v &&& M = 0 from hv, false_and]; simp
    · simp only [h, h0, ite_false, ite_true, false_or, false_implies, true_and]
      cases h1 : l.blank M (Nat.div a 2) (Nat.div b 2) <;> simp_all [n_div]

theorem Trie.blank_ok {M : Nat} : ∀ {t : Trie} {a b : Nat}, t.blank M a b = true → ∀ i, a ≤ i → i < b → t.get i &&& M = 0
  | .nil, _, _, _, i, _, _ => by rw [get_nil, Nat.zero_and]
  | .node v l r, a, b, h, i, h1, h2 => by
    rcases blank_node.mp h with h | ⟨h3, h4, h5⟩
    · omega
    · rw [get_node]
      by_cases i0 : i = 0
      · rw [ite_eq_left i0]; exact h3 (by omega)
      · rw [ite_eq_right i0]
        by_cases i1 : i % 2 = 1
        · rw [ite_eq_left i1]; exact blank_ok h4 _ (by omega) (by omega)
        · rw [ite_eq_right i1]; exact blank_ok h5 _ (by omega) (by omega)

theorem bits_land {x y a w : Nat} : bits (x &&& y) a w = bits x a w &&& bits y a w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [bits_bit, Nat.testBit_and]
  cases decide (i < w) <;> simp

/-- Bytes `s` to `e` behind `a` are 0 where `M`, a mask for a page, picks them. They reach over the end of a page. -/
def Mem.blank (M : Nat) (m : Mem) (a s e : Nat) : Bool :=
  m.find a (fun _ lo len t => force (Nat.sub a lo) fun d => yes (Nat.beq (Nat.mod d 256) 0) (yes (Nat.ble (Nat.add d e) len)
    (force (Nat.div (Nat.add d s) 256) fun p => force (Nat.div (Nat.add d e) 256) fun q => force (Nat.mul 8 (Nat.mod s 256)) fun u => yes (Nat.ble (Nat.add p 1) q)
      (yes (Nat.beq (Nat.land (t.get p) (Nat.shiftLeft (Nat.shiftRight M u) u)) 0)
        (yes (Nat.beq (Nat.land (t.get q) (Nat.mod M (Nat.pow 2 (Nat.mul 8 (Nat.mod e 256))))) 0) (t.blank M (Nat.add p 1) q) false) false) false) false) false) false

theorem bits_zero {v M x : Nat} (h : v &&& M = 0) (hM : bits M (8 * x) 8 = 255) : bits v (8 * x) 8 = 0 := by
  have h1 := congrArg (bits · (8 * x) 8) h
  simp only [bits_land, hM] at h1
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bits_lt] at h1
  rw [h1]; show (0 >>> _) % _ = 0; simp

theorem bits_above {M u x : Nat} (h : u ≤ x) : bits (M >>> (8 * u) <<< (8 * u)) (8 * x) 8 = bits M (8 * x) 8 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [bits_bit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rw [show 8 * u + (8 * x + i - 8 * u) = 8 * x + i by omega, decide_eq_true (show 8 * x + i ≥ 8 * u by omega), Bool.true_and]

theorem Mem.blank_ok {M : Nat} {m : Mem} {a s e : Nat} (ho : m.Ok 0 (2 ^ 64)) (h : m.blank M a s e = true) :
    a + e ≤ 2 ^ 64 ∧ ∀ x, s ≤ x → x < e → bits M (8 * (x % 256)) 8 = 255 → m.byte (a + x) = some 0 := by
  unfold blank at h
  by_cases hA : ∃ wr lo len t, m.At a wr lo len t
  · obtain ⟨wr, lo, len, t, hA⟩ := hA
    rw [hA.find] at h
    simp only [force_eq, yes_eq, Nat.beq_eq, Nat.ble_eq, n_add, n_sub, n_mul, n_div, n_mod, n_pow, n_shl, n_shr, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have l1 := hA.le
    have l2 := hA.range ho
    refine ⟨by omega, fun x hs he hM => ?_⟩
    rw [byte_at (hA.same (b := a + x) (by omega) (by omega) ho), ite_eq_left (by omega)]
    have : t.byte (a + x - lo) = 0 := by
      unfold Trie.byte
      rw [show (a + x - lo) % 256 = x % 256 by omega]
      by_cases p1 : (a + x - lo) / 256 = (a - lo + s) / 256
      · rw [p1]; exact bits_zero h4 (by rw [bits_above (by omega)]; exact hM)
      · by_cases p2 : (a + x - lo) / 256 = (a - lo + e) / 256
        · rw [p2]; exact bits_zero h5 (by rw [bits_below (by omega)]; exact hM)
        · exact bits_zero (Trie.blank_ok h6 _ (by omega) (by omega)) hM
    rw [this]; rfl
  · rw [find_no hA] at h; cases h

/-- What a loop looks at in each round: a word, half a word, or the last 4 of 16 bytes. -/
inductive Form | words | halves | rows
deriving DecidableEq

def Form.size : Form → Nat | .words => 8 | .halves => 4 | .rows => 16
/-- Bytes in front that are not looked at. -/
def Form.off : Form → Nat | .words => 0 | .halves => 0 | .rows => 12
def Form.mask : Form → Nat | .words => 2 ^ 2048 - 1 | .halves => 2 ^ 2048 - 1 | .rows => (2 ^ 32 - 1) * 2 ^ 96 * ((2 ^ 2048 - 1) / (2 ^ 128 - 1))
def Form.probe : Form → List Instr
  | .words => [.mov 64 (.reg 0) (.loc (.mem ⟨.reg 2, some (0, 8), 0, false⟩)), .alu .test 64 (.reg 0) (.loc (.reg 0))]
  | .halves => [.alu .cmp 32 (.mem ⟨.reg 2, some (0, 4), 0, false⟩) (.imm 0)]
  | .rows => [.lea 64 10 ⟨.reg 0, some (0, 1), 0, false⟩, .alu .cmp 32 (.mem ⟨.reg 2, some (10, 8), 0, false⟩) (.imm 0)]
def heads (L : Nat) : List Instr := [.mov 64 (.reg 0) (.loc (.reg 1)), .alu .and 64 (.reg 0) (.imm (.ofNat 64 (L - 1)))]
def tails (L : Nat) : List Instr := [.alu .add 64 (.reg 1) (.imm 1), .alu .cmp 64 (.reg 1) (.imm (.ofNat 64 L))]

/-- The rest of a block at `a` behind the instructions `l`. -/
def Block.strip : Block → Nat → List Instr → Option (Nat × Block)
  | b, a, [] => some (a, b)
  | .cons n i r, _, x :: l => if i = x then r.strip n l else none
  | .nil, _, _ :: _ => none
def Block.from : Block → Nat → Nat → Option Block
  | .nil, _, _ => none
  | .cons n i r, a, t => if a = t then some (.cons n i r) else r.from n t

/-- The end of the loop at `a`, from its block behind the jump over the store. -/
def loopEnd (L a t : Nat) (r : Block) : Option Nat :=
  match r.strip t (tails L) with
  | some (_, .cons out i _) => if i = .jcc 2 (.ofNat 64 a - .ofNat 64 out) then some out else none
  | _ => none
def loopRest (L a m : Nat) (r : Block) : Instr → Option Nat
  | .jcc c d => if c = 4 then match r.from m (m + d.toNat) with | some r => loopEnd L a (m + d.toNat) r | none => none else none
  | _ => none
/-- At `a` stands the loop with `L` rounds that clears the cells that are not 0; the answer is the place behind it. -/
def loopAt (c : Code) (f : Form) (L a : Nat) : Option Nat :=
  c.find a (fun b => match b.strip a (heads L ++ f.probe) with
    | some (_, .cons m i r) => loopRest L a m r i
    | _ => none) none

def Form.last (f : Form) (j : Nat) : Nat := match f with | .words => 0 | _ => j
def Form.temp (f : Form) (R j : Nat) : Nat := match f with | .rows => putBits R 640 64 (2 * j) | _ => R
/-- The state behind `k` more rounds of the loop at `s` with the end `out`, all over cells with 0. -/
def skipped (f : Form) (s : St) (L out k : Nat) : Option St :=
  force (s.reg 1 + k) fun J =>
    if 0 < k ∧ J ≤ L ∧ f.off ≤ s.reg 2 ∧ force f.mask (fun M => s.M.blank M (s.reg 2 - f.off) (f.size * s.reg 1) (f.size * J)) = true then
      force (putBits (putBits (f.temp s.R (J - 1)) 0 64 (f.last (J - 1))) 64 64 J) fun R => force (yes (Nat.ble L J) out s.pc) fun pc =>
        some ⟨R, (Cpu.sub (.ofNat 64 J) (.ofNat 64 L : Word) 0).2, pc, s.M⟩
    else none
def skipLoop (c : Code) (f : Form) (n k : Nat) (s : St) : Option St :=
  if n < 32 then match loopAt c f (2 ^ n) s.pc with | some out => skipped f s (2 ^ n) out k | none => none else none

theorem fact_step {P : State → Prop} {W : World} {a n : Nat} {x : Instr} {s s' : State} (hS : Steps img e W P)
    (hF : Fact img e a n x) (hp : s.pc = .ofNat 64 a) (hx : x.run W { s with pc := .ofNat 64 n } = some ((), s')) (h : P s) : P s' := by
  obtain ⟨len, h1, rfl, -⟩ := hF
  have e1 : s.pc + .ofNat 64 len = .ofNat 64 (a + len) := by rw [hp, BitVec.ofNat_add]
  exact hS (by rw [hp]; exact h1) (by rw [e1]; exact hx) h

def upd (g : Reg → Word) (r : Reg) (v : Word) : Reg → Word := fun q => if q = r then v else g q
def Form.tmp (f : Form) (g : Reg → Word) (j : Nat) : Reg → Word := match f with | .rows => upd g 10 (.ofNat 64 (2 * j)) | _ => g

theorem load_zero {W : World} {s : State} {w c : Nat} {a : Word} (hw : w = 8 * c)
    (h : ∀ i < c, W.deny false (a + .ofNat 64 i) = false ∧ s.mem (a + .ofNat 64 i) = some 0) : Does (Cpu.load w a) W s (0 : BitVec w) s := by
  have e8 : w / 8 = c := by omega
  refine .bind (access_ok fun i hi => ?_) (.bind .read (.bind .get ?_))
  · rw [e8] at hi; obtain ⟨h1, h2⟩ := h i hi; exact ⟨h1, by rw [h2]; rfl⟩
  · refine congrArg (fun x => some (x, s)) ?_
    rw [e8, le_bits 0 _ c fun i hi => by dsimp only; rw [(h i hi).2]; show 0 = (0 >>> _) % _; simp]
    show BitVec.ofNat w ((0 >>> 0) % _) = _; simp

theorem and_low {j K : Nat} {n : Nat} (hK : K = 2 ^ n) (hj : j < K) : j &&& (K - 1) = j := by
  subst hK; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hj]

theorem full (x : Word) : x.setWidth 64 = x := by simp

theorem run_mov {W : World} {s : State} {d q : Reg} : (Instr.mov 64 (.reg d) (.loc (.reg q))).run W s = some ((), { s with reg := upd s.reg d (s.reg q) }) := by
  have : (Instr.mov 64 (.reg d) (.loc (.reg q))).run W s = some ((), { s with reg := upd s.reg d (((s.reg q).setWidth 64).setWidth 64) }) := rfl
  rw [this, full, full]

theorem run_and {W : World} {s : State} {d : Reg} {v : Word} : (Instr.alu .and 64 (.reg d) (.imm v)).run W s =
    some ((), { s with reg := upd s.reg d (s.reg d &&& v), flags := flagsOf (s.reg d &&& v) false false }) := by
  have : (Instr.alu .and 64 (.reg d) (.imm v)).run W s =
    some ((), { s with reg := upd s.reg d (((s.reg d).setWidth 64 &&& v.setWidth 64).setWidth 64), flags := flagsOf ((s.reg d).setWidth 64 &&& v.setWidth 64) false false }) := rfl
  rw [this, full, full, full]

theorem run_add {W : World} {s : State} {d : Reg} {v : Word} : (Instr.alu .add 64 (.reg d) (.imm v)).run W s =
    some ((), { s with reg := upd s.reg d (Cpu.add (s.reg d) v 0).1, flags := (Cpu.add (s.reg d) v 0).2 }) := by
  have : (Instr.alu .add 64 (.reg d) (.imm v)).run W s =
    some ((), { s with reg := upd s.reg d ((Cpu.add ((s.reg d).setWidth 64) (v.setWidth 64) 0).1.setWidth 64), flags := (Cpu.add ((s.reg d).setWidth 64) (v.setWidth 64) 0).2 }) := rfl
  rw [this, full, full, full]

theorem run_cmp {W : World} {s : State} {d : Reg} {v : Word} : (Instr.alu .cmp 64 (.reg d) (.imm v)).run W s = some ((), { s with flags := (Cpu.sub (s.reg d) v 0).2 }) := by
  have : (Instr.alu .cmp 64 (.reg d) (.imm v)).run W s = some ((), { s with flags := (Cpu.sub ((s.reg d).setWidth 64) (v.setWidth 64) 0).2 }) := rfl
  rw [this, full, full]

theorem run_jb {W : World} {s : State} {d : Word} : (Instr.jcc 2 d).run W s = some ((), { s with pc := if s.flags.cf then s.pc + d else s.pc }) := by
  obtain ⟨g, ⟨cf, _, _, _⟩, _, _⟩ := s
  cases cf <;> rfl

theorem run_lea {W : World} {s : State} {d : Reg} {a : Cpu.Addr} : (Instr.lea 64 d a).run W s = some ((), { s with reg := upd s.reg d (a.at s) }) := by
  have : (Instr.lea 64 d a).run W s = some ((), { s with reg := upd s.reg d (((a.at s).setWidth 64).setWidth 64) }) := rfl
  rw [this, full, full]

theorem run_probe_mov {W : World} {s : State} {a : Cpu.Addr} (h : Does (Cpu.load 64 (a.at s)) W s (0 : Word) s) :
    (Instr.mov 64 (.reg 0) (.loc (.mem a))).run W s = some ((), { s with reg := upd s.reg 0 0 }) := by
  have : Does (Instr.mov 64 (.reg 0) (.loc (.mem a))).run W s () { s with reg := upd s.reg 0 (((0 : Word)).setWidth 64) } :=
    .bind .get (.bind .read (.bind (.bind .get h) rfl))
  rw [full] at this; exact this

theorem run_probe_cmp {W : World} {s : State} {a : Cpu.Addr} (h : Does (Cpu.load 32 (a.at s)) W s (0 : BitVec 32) s) :
    (Instr.alu .cmp 32 (.mem a) (.imm 0)).run W s = some ((), { s with flags := ⟨false, true, false, false⟩ }) := by
  have : Does (Instr.alu .cmp 32 (.mem a) (.imm 0)).run W s () { s with flags := (Cpu.sub (0 : BitVec 32) ((0 : Word).setWidth 32) 0).2 } :=
    .bind .get (.bind .read (.bind (s₁ := s) rfl (.bind (.bind .get h) rfl)))
  rw [show (Cpu.sub (0 : BitVec 32) ((0 : Word).setWidth 32) 0).2 = ⟨false, true, false, false⟩ by decide] at this; exact this

theorem run_test {W : World} {s : State} (h : s.reg 0 = 0) : (Instr.alu .test 64 (.reg 0) (.loc (.reg 0))).run W s = some ((), { s with flags := ⟨false, true, false, false⟩ }) := by
  have : (Instr.alu .test 64 (.reg 0) (.loc (.reg 0))).run W s = some ((), { s with flags := flagsOf ((s.reg 0).setWidth 64 &&& (s.reg 0).setWidth 64) false false }) := rfl
  rw [this, h]; congr 1

theorem run_je {W : World} {s : State} {d : Word} (h : s.flags.zf = true) : (Instr.jcc 4 d).run W s = some ((), { s with pc := s.pc + d }) := by
  obtain ⟨g, ⟨_, zf, _, _⟩, _, _⟩ := s
  cases h; rfl

def Path (img : Bytes) (e : Elf) : Nat → List Instr → Nat → Prop
  | a, [], n => a = n
  | a, i :: l, n => ∃ b, Fact img e a b i ∧ Path img e b l n

theorem Path.append {l l' : List Instr} : ∀ {a n : Nat}, Path img e a (l ++ l') n → ∃ b, Path img e a l b ∧ Path img e b l' n := by
  induction l with
  | nil => exact fun h => ⟨_, rfl, h⟩
  | cons i l ih => intro a n ⟨b, h1, h2⟩; obtain ⟨c, h3, h4⟩ := ih h2; exact ⟨c, ⟨b, h1, h3⟩, h4⟩

theorem strip_ok : ∀ {l : List Instr} {b : Block} {a n : Nat} {r : Block}, b.Good (Fact img e) a → b.strip a l = some (n, r) → Path img e a l n ∧ r.Good (Fact img e) n
  | [], b, a, n, r, hb, h => by cases b <;> (cases h; exact ⟨rfl, hb⟩)
  | x :: l, .nil, _, _, _, _, h => by cases h
  | x :: l, .cons m i b, a, n, r, hb, h => by
    unfold Block.strip at h
    split at h
    · next e => subst e; obtain ⟨h1, h2⟩ := strip_ok hb.2 h; exact ⟨⟨_, hb.1, h1⟩, h2⟩
    · cases h

theorem from_ok : ∀ {b : Block} {a t : Nat} {r : Block}, b.Good (Fact img e) a → b.from a t = some r → r.Good (Fact img e) t
  | .nil, _, _, _, _, h => by cases h
  | .cons n i b, a, t, r, hb, h => by
    unfold Block.from at h
    split at h
    · next e => subst e; cases h; exact hb
    · exact from_ok hb.2 h

theorem Form.tmp_low (f : Form) (g : Reg → Word) (j : Nat) {r : Reg} (h : r = 0 ∨ r = 1 ∨ r = 2) : f.tmp g j r = g r := by
  cases f with
  | rows => show (if r = 10 then _ else _) = _; rw [ite_eq_right]; rintro rfl; revert h; decide
  | _ => rfl
theorem Form.off_lt (f : Form) : f.off < f.size := by cases f <;> decide
theorem Form.size_le (f : Form) : f.size ≤ 16 := by cases f <;> decide

theorem probe_ok {P : State → Prop} {W : World} {f : Form} {a n j : Nat} {σ : State} (hS : Steps img e W P) (hF : Path img e a f.probe n)
    (hp : σ.pc = .ofNat 64 a) (h0 : σ.reg 0 = .ofNat 64 j)
    (hm : ∀ x < f.size - f.off, W.deny false (σ.reg 2 + .ofNat 64 (f.size * j) + .ofNat 64 x) = false ∧ σ.mem (σ.reg 2 + .ofNat 64 (f.size * j) + .ofNat 64 x) = some 0) (h : P σ) :
    P { σ with reg := upd (f.tmp σ.reg j) 0 (.ofNat 64 (f.last j)), flags := ⟨false, true, false, false⟩, pc := .ofNat 64 n } := by
  have add0 : ∀ x : Word, x + 0 = x := BitVec.add_zero
  cases f with
  | words =>
    obtain ⟨b, f0, m, f1, hb⟩ := hF; have hb : m = n := hb; subst hb
    have ha : (⟨.reg 2, some (0, 8), 0, false⟩ : Cpu.Addr).at { σ with pc := .ofNat 64 b } = σ.reg 2 + .ofNat 64 (8 * j) := by
      show σ.reg 2 + σ.reg 0 * .ofNat 64 8 + 0 = _
      rw [h0, add0, ← BitVec.ofNat_mul, Nat.mul_comm]
    have h1 := fact_step hS f0 hp (run_probe_mov (load_zero (c := 8) rfl fun i hi => by rw [ha]; exact hm i hi)) h
    exact fact_step hS f1 rfl (run_test rfl) h1
  | halves =>
    obtain ⟨b, f0, hb⟩ := hF; have hb : b = n := hb; subst hb
    have ha : (⟨.reg 2, some (0, 4), 0, false⟩ : Cpu.Addr).at { σ with pc := .ofNat 64 b } = σ.reg 2 + .ofNat 64 (4 * j) := by
      show σ.reg 2 + σ.reg 0 * .ofNat 64 4 + 0 = _
      rw [h0, add0, ← BitVec.ofNat_mul, Nat.mul_comm]
    have h1 := fact_step hS f0 hp (run_probe_cmp (load_zero (c := 4) rfl fun i hi => by rw [ha]; exact hm i hi)) h
    have : upd (Form.halves.tmp σ.reg j) 0 (.ofNat 64 (Form.halves.last j)) = σ.reg := by
      funext r; show (if r = 0 then _ else _) = _; split
      · next h => rw [h]; exact h0.symm
      · rfl
    rw [this]; exact h1
  | rows =>
    obtain ⟨b, f0, m, f1, hb⟩ := hF; have hb : m = n := hb; subst hb
    have h1 := fact_step hS f0 hp run_lea h
    have hl : (⟨.reg 0, some (0, 1), 0, false⟩ : Cpu.Addr).at { σ with pc := .ofNat 64 b } = .ofNat 64 (2 * j) := by
      show σ.reg 0 + σ.reg 0 * .ofNat 64 1 + 0 = _
      rw [h0, add0, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; omega
    rw [hl] at h1
    have ha : (⟨.reg 2, some (10, 8), 0, false⟩ : Cpu.Addr).at { ({ σ with reg := upd σ.reg 10 (.ofNat 64 (2 * j)), pc := .ofNat 64 b } : State) with pc := .ofNat 64 m } = σ.reg 2 + .ofNat 64 (16 * j) := by
      show σ.reg 2 + BitVec.ofNat 64 (2 * j) * .ofNat 64 8 + 0 = _
      rw [add0, ← BitVec.ofNat_mul]; congr 2; omega
    have h2 := fact_step hS f1 rfl (run_probe_cmp (load_zero (c := 4) rfl fun i hi => by rw [ha]; exact hm i hi)) h1
    have : upd (Form.rows.tmp σ.reg j) 0 (.ofNat 64 (Form.rows.last j)) = upd σ.reg 10 (.ofNat 64 (2 * j)) := by
      funext r; show (if r = 0 then _ else _) = _; split
      · next h => rw [h]; exact h0.symm
      · rfl
    rw [this]; exact h2

/-- The code of one round; the store stands between `a2` and `t`. -/
structure Loop (img : Bytes) (e : Elf) (f : Form) (L a out : Nat) : Prop where
  code : ∃ a1 a2 t b d d', Path img e a (heads L ++ f.probe) a1 ∧ Fact img e a1 a2 (.jcc 4 d) ∧ BitVec.ofNat 64 a2 + d = .ofNat 64 t ∧
    Path img e t (tails L) b ∧ Fact img e b out (.jcc 2 d') ∧ BitVec.ofNat 64 out + d' = .ofNat 64 a

/-- The state before round `J` if `s` was before an earlier one and all cells between hold 0. -/
def after (f : Form) (s : State) (L a out J : Nat) : State :=
  ⟨upd (upd (f.tmp s.reg (J - 1)) 0 (.ofNat 64 (f.last (J - 1)))) 1 (.ofNat 64 J), (Cpu.sub (.ofNat 64 J) (.ofNat 64 L : Word) 0).2, s.mem, .ofNat 64 (if J < L then a else out)⟩

theorem round {P : State → Prop} {W : World} {f : Form} {a out : Nat} {s σ : State} {L n j : Nat}
    (hS : Steps img e W P) (hF : Loop img e f L a out) (hL : L = 2 ^ n) (hs : L < 2 ^ 32) (hj : j < L)
    (hm : ∀ x < f.size - f.off, W.deny false (s.reg 2 + .ofNat 64 (f.size * j) + .ofNat 64 x) = false ∧ s.mem (s.reg 2 + .ofNat 64 (f.size * j) + .ofNat 64 x) = some 0)
    (e1 : σ.reg 1 = .ofNat 64 j) (e2 : ∀ r, r ≠ 0 → r ≠ 1 → σ.reg r = s.reg r ∨ (f = .rows ∧ r = 10)) (e3 : σ.mem = s.mem) (e4 : σ.pc = .ofNat 64 a) (h : P σ) :
    P (after f s L a out (j + 1)) := by
  obtain ⟨a3, a4, t, b, d, d', hA, f3, hd, ⟨b1, f4, _, f5, rfl⟩, f6, hd'⟩ := hF.code
  obtain ⟨_, ⟨a1, f1, a2, f2, rfl⟩, hB⟩ := hA.append
  have h1 := fact_step hS f1 e4 run_mov h
  have h2 := fact_step hS f2 rfl run_and h1
  generalize hτ : ({ σ with reg := upd (upd σ.reg 0 (σ.reg 1)) 0 _, flags := _, pc := .ofNat 64 a2 } : State) = τ at h2
  have g0 : τ.reg 0 = .ofNat 64 j := by
    subst hτ
    show σ.reg 1 &&& BitVec.ofNat 64 (L - 1) = _
    rw [e1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), and_low hL hj]
  have g1 : ∀ r, r ≠ 0 → τ.reg r = σ.reg r := fun r hr => by subst hτ; show (if r = 0 then _ else if r = 0 then _ else _) = _; simp [hr]
  have gm : τ.mem = s.mem := by subst hτ; exact e3
  have gp : τ.pc = .ofNat 64 a2 := by subst hτ; rfl
  have g2 : τ.reg 2 = s.reg 2 := by
    rw [g1 2 (by decide)]
    rcases e2 2 (by decide) (by decide) with h | ⟨_, h⟩
    · exact h
    · cases h
  have h3 := probe_ok hS hB gp g0 (fun x hx => by rw [g2, gm]; exact hm x hx) h2
  have h4 := fact_step hS f3 rfl (run_je rfl) h3
  have h5 := fact_step hS f4 hd run_add h4
  have h6 := fact_step hS f5 rfl run_cmp h5
  have h7 := fact_step hS f6 rfl run_jb h6
  have q1 : upd (f.tmp τ.reg j) 0 (.ofNat 64 (f.last j)) 1 + 1 + BitVec.ofNat 64 0 = .ofNat 64 (j + 1) := by
    show f.tmp τ.reg j 1 + 1 + _ = _
    rw [f.tmp_low _ _ (.inr (.inl rfl)), g1 1 (by decide), e1, show ∀ x : Word, x + BitVec.ofNat 64 0 = x from BitVec.add_zero, BitVec.ofNat_add]; rfl
  have q2 : (Cpu.sub (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 L) 0).2.cf = decide (j + 1 < L) := by
    show decide ((BitVec.ofNat 64 (j + 1)).toNat < (BitVec.ofNat 64 L).toNat + 0) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  refine cast (congrArg P ?_) h7
  unfold after
  refine (State.mk.injEq ..).mpr ⟨?_, ?_, gm, ?_⟩
  · funext r
    show (if r = 1 then _ else if r = 0 then _ else f.tmp τ.reg j r) = if r = 1 then _ else if r = 0 then _ else f.tmp s.reg j r
    by_cases r1 : r = 1
    · rw [ite_eq_left r1, ite_eq_left r1]; exact q1
    · rw [ite_eq_right r1, ite_eq_right r1]
      by_cases r0 : r = 0
      · rw [ite_eq_left r0, ite_eq_left r0]; rfl
      · rw [ite_eq_right r0, ite_eq_right r0]
        have := e2 r r0 r1
        rw [← g1 r r0] at this
        cases f with
        | rows =>
          show (if r = 10 then _ else τ.reg r) = if r = 10 then _ else s.reg r
          by_cases r10 : r = 10
          · rw [ite_eq_left r10, ite_eq_left r10]
          · rw [ite_eq_right r10, ite_eq_right r10]; exact this.elim id fun h => absurd h.2 r10
        | _ => exact this.elim id fun h => by cases h.1
  · show (Cpu.sub (upd (f.tmp τ.reg j) 0 (.ofNat 64 (f.last j)) 1 + 1 + BitVec.ofNat 64 0) _ 0).2 = _; rw [q1]
  · show (if (Cpu.sub (upd (f.tmp τ.reg j) 0 (.ofNat 64 (f.last j)) 1 + 1 + BitVec.ofNat 64 0) (.ofNat 64 L) 0).2.cf = true then BitVec.ofNat 64 out + d' else BitVec.ofNat 64 out) = _
    rw [q1, q2, hd']; by_cases h : j + 1 < L <;> simp [h]

theorem rounds {P : State → Prop} {W : World} {f : Form} {a out : Nat} {s : State} {L n j : Nat}
    (hS : Steps img e W P) (hF : Loop img e f L a out) (hL : L = 2 ^ n) (hs : L < 2 ^ 32) (h1 : s.reg 1 = .ofNat 64 j) (hp : s.pc = .ofNat 64 a) (h : P s) :
    ∀ k, j + k + 1 ≤ L → (∀ i, j ≤ i → i ≤ j + k → ∀ x < f.size - f.off, W.deny false (s.reg 2 + .ofNat 64 (f.size * i) + .ofNat 64 x) = false ∧
      s.mem (s.reg 2 + .ofNat 64 (f.size * i) + .ofNat 64 x) = some 0) → P (after f s L a out (j + k + 1))
  | 0, hk, hm => round hS hF hL hs hk (hm j (Nat.le_refl _) (Nat.le_refl _)) h1 (fun _ _ _ => .inl rfl) rfl hp h
  | k + 1, hk, hm => by
    have ih := rounds hS hF hL hs h1 hp h k (by omega) fun i h1 h2 => hm i h1 (by omega)
    refine round (σ := after f s L a out (j + k + 1)) hS hF hL hs hk (hm _ (by omega) (Nat.le_refl _)) rfl (fun r r0 r1 => ?_) rfl (by show BitVec.ofNat 64 (if _ then _ else _) = _; rw [ite_eq_left (by omega)]) ih
    show (if r = 1 then _ else if r = 0 then _ else f.tmp s.reg (j + k) r) = _ ∨ _
    rw [ite_eq_right r1, ite_eq_right r0]
    cases f with
    | rows => by_cases r10 : r = 10
              · exact .inr ⟨rfl, r10⟩
              · exact .inl (ite_eq_right r10)
    | _ => exact .inl rfl

theorem Form.mask_ok (f : Form) : ∀ k < 256, f.off ≤ k % f.size → bits f.mask (8 * k) 8 = 255 := by cases f <;> decide +kernel

theorem Form.temp_ok (f : Form) (R j : Nat) (hj : j < 2 ^ 32) (r : Reg) : BitVec.ofNat 64 (bits (f.temp R j) (64 * r.val) 64) = f.tmp (fun r => .ofNat 64 (bits R (64 * r.val) 64)) j r := by
  cases f with
  | rows =>
    show BitVec.ofNat 64 (bits (putBits R 640 64 (2 * j)) _ _) = if r = 10 then _ else _
    have l : 2 * j < 2 ^ 64 := by omega
    by_cases h : r = 10
    · subst h; rw [ite_eq_left rfl]; congr 1; show bits _ 640 64 = _; rw [bits_in l (Nat.le_refl _) (Nat.le_refl _)]; exact bits_all l
    · have h' : r.val ≠ 10 := fun e => h (Fin.ext e)
      rw [ite_eq_right h, bits_put l (by omega)]
  | _ => rfl

theorem loopAt_ok {c : Code} {f : Form} {L a out : Nat} (hc : c.Good (Fact img e)) (h : loopAt c f L a = some out) : Loop img e f L a out := by
  obtain ⟨b, hb, h⟩ := Code.find_ok hc h
  split at h
  case h_2 => cases h
  next a1 m i r hq =>
  obtain ⟨hF, f5, hr⟩ := strip_ok hb hq
  cases i with
  | jcc c d =>
    unfold loopRest at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next h4 =>
    subst h4
    split at h
    case h_2 => cases h
    next r' hr' =>
    unfold loopEnd at h
    split at h
    case h_2 => cases h
    next b out i _ hq =>
    split at h
    case isFalse => cases h
    next hi =>
    subst hi; cases h
    obtain ⟨hG, f6, -⟩ := strip_ok (from_ok hr hr') hq
    exact ⟨a1, m, m + d.toNat, b, d, _, hF, f5, by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, full], hG, f6, by bv_omega⟩
  | _ => cases h

theorem skipLoop_ok {c : Code} {P : State → Prop} {W : World} {f : Form} {n k : Nat} {s s' : St} (hS : Steps img e W P)
    (hc : c.Good (Fact img e)) (hf : Fine W s.M) (h : skipLoop c f n k s = some s') (hl : P (s.view)) :
    s.M.Like s'.M ∧ P (s'.view) := by
  unfold skipLoop at h
  split at h
  case isFalse => cases h
  next hn =>
  split at h
  case h_2 => cases h
  next out hp =>
  have hF := loopAt_ok hc hp
  unfold skipped at h
  rw [force_eq] at h
  split at h
  case isFalse => cases h
  next h0 =>
  obtain ⟨k0, hJ, h2, h3⟩ := h0
  rw [force_eq] at h3
  simp only [force_eq, yes_eq, Nat.ble_eq] at h
  cases h
  refine ⟨.refl _, ?_⟩
  obtain ⟨b1, b2⟩ := Mem.blank_ok hf.ok h3
  have hs : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hn
  have hof := f.off_lt
  have hsz := f.size_le
  generalize hj : s.reg 1 = j at *
  generalize hA : s.reg 2 - f.off = A at *
  have r2 : s.reg 2 = A + f.off := by omega
  have key := rounds (s := s.view) (j := j) (n := n) hS hF rfl hs (by show BitVec.ofNat 64 (s.reg 1) = _; rw [hj]) rfl hl (k - 1) (by omega) (fun i h4 h5 x hx => by
    have u1 : f.size * j ≤ f.size * i := Nat.mul_le_mul_left _ h4
    have u2 : f.size * i + f.size ≤ f.size * (j + k) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have u3 : (s.view.reg 2 + .ofNat 64 (f.size * i) + .ofNat 64 x).toNat = A + (f.size * i + (f.off + x)) := by
      show (BitVec.ofNat 64 (s.reg 2) + _ + _).toNat = _
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, r2]; omega
    have u4 : (f.size * i + (f.off + x)) % 256 % f.size = f.off + x := by
      rw [Nat.mod_mod_of_dvd _ (by cases f <;> decide), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have u5 := b2 (f.size * i + (f.off + x)) (by omega) (by omega) (f.mask_ok _ (Nat.mod_lt _ (by decide)) (by rw [u4]; omega))
    exact ⟨hf.read _ (by rw [u3, u5]; rfl), by show s.M.byte _ = _; rw [u3, u5]⟩)
  rw [show j + (k - 1) + 1 = j + k by omega] at key
  refine cast (congrArg P ?_) key
  unfold after St.view
  refine (State.mk.injEq ..).mpr ⟨?_, rfl, rfl, ?_⟩
  · funext r
    unfold upd
    show _ = BitVec.ofNat 64 (bits _ (64 * r.val) 64)
    have l1 : j + k < 2 ^ 64 := by omega
    have l2 : f.last (j + k - 1) < 2 ^ 64 := by cases f <;> (simp only [Form.last]; omega)
    by_cases r1 : r = 1
    · subst r1; rw [ite_eq_left rfl]; congr 1; show _ = bits _ 64 64; rw [bits_in l1 (Nat.le_refl _) (Nat.le_refl _)]; exact (bits_all l1).symm
    · have r1' : r.val ≠ 1 := fun h => r1 (Fin.ext h)
      rw [ite_eq_right r1, bits_put l1 (by omega)]
      by_cases r0 : r = 0
      · subst r0; rw [ite_eq_left rfl]; congr 1; show _ = bits _ 0 64; rw [bits_in l2 (Nat.le_refl _) (Nat.le_refl _)]; exact (bits_all l2).symm
      · have r0' : r.val ≠ 0 := fun h => r0 (Fin.ext h)
        rw [ite_eq_right r0, bits_put l2 (by omega)]; exact (f.temp_ok _ _ (by omega) r).symm
  · congr 1; by_cases h : j + k < 2 ^ n
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]

end Soulgem.Accepts
