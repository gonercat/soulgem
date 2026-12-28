import Accepts.Loop
import Soulgem.Machine.OneLinux
import Soulgem.Machine.Local

/-! Several processes under Linux, followed by the kernel along a script. All that the tool knows of `OneLinux` is here. -/

namespace Soulgem.Accepts
open X86 (Elf Range)
open Cpu

structure Proc where
  s : St
  guards : List (Nat × Nat) := []
  code : Option Nat := none

/-- Bytes as numbers with their lengths, the lowest byte first. -/
abbrev Bits := List (Nat × Nat)

def bytes (l : Bits) : Bytes := l.flatMap fun x => X86.bytesOf x.1 x.2

/-- `given`: what was written to the pipe; `left`: how many of its bytes are unread. The pipe has the numbers 3 and 4. -/
structure Bag where
  given : Bits := []
  left : Nat := 0

/-- `file`, `size`: the input. `reads`: offset and size asked for; every read is answered from the file. -/
structure Sys where
  procs : List Proc
  pipe : Option Bag := none
  file : Nat
  size : Nat
  reads : List (Nat × Nat) := []
  out : Bits := []

inductive Act
  | run (n : Nat)
  | skip (f : Form) (n k : Nat)
  | input
  | read (v n : Nat)
  | write
  | print
  | mmap (a : Nat)
  | pipe
  | fork
  | wait (a : Nat)
  | exit

/-- The process goes on behind the call with the answer `a` and the memory `M`. -/
def St.back (s : St) (a : Nat) (M : Mem) : St := ⟨putBits s.R 0 64 a, s.F, s.pc + 2, M⟩

/-- The length of an answer to a read of `n` bytes from `o` on. -/
def Sys.got (S : Sys) (o n : Nat) : Nat := min n (S.size - o)

def apart (a n : Nat) (g : Nat × Nat) : Bool := Nat.ble (a + n) g.1 || Nat.ble (g.1 + g.2) a

def Sys.put (S : Sys) (i : Nat) (p : Proc) : Sys := { S with procs := S.procs.set i p }
/-- The pipe, if `fd` is one of its ends. -/
def Sys.bag (S : Sys) (fd : Nat) : Option Bag := if fd = 3 ∨ fd = 4 then S.pipe else none

/-- The call at which process `i` stands, answered as `x` says. -/
def answer (S : Sys) (i : Nat) (p : Proc) (x : Act) : Option Sys :=
  let s := p.s
  let (rax, rdi, rsi, rdx) := (s.reg 0, s.reg 7, s.reg 6, s.reg 2)
  let go (a : Nat) (M : Mem) : Sys := S.put i { p with s := s.back a M }
  match x with
  | .run _ | .skip .. => none
  | .input =>
    let n := S.got (s.reg 10) rdx
    if rax = 17 ∧ rdi = 0 ∧ 0 < rdx ∧ s.M.span rsi rdx = true then
      putNum 24 n rsi (S.file >>> (8 * s.reg 10)) s.M fun M => some { go n M with reads := S.reads ++ [(s.reg 10, rdx)] }
    else none
  | .read v n =>
    match S.bag rdi with
    | some q =>
      if rax = 0 ∧ 0 < rdx ∧ n ≤ rdx ∧ X86.bytesOf v n = bytes q.given ∧ s.M.span rsi rdx = true then
        putNum 9 n rsi v s.M fun M => some { go n M with pipe := some { q with left := q.left - n } }
      else none
    | none => none
  | .write =>
    match S.bag rdi with
    | some q =>
      if rax = 1 ∧ 0 < rdx ∧ rdx ≤ 4096 then
        getNum s.M 9 rdx rsi fun v => some { go rdx s.M with pipe := some { q with given := q.given ++ [(v, rdx)], left := q.left + rdx } }
      else none
    | none => none
  | .print =>
    if rax = 1 ∧ rdi = 1 ∧ i = 0 ∧ 0 < rdx then getNum s.M 24 rdx rsi fun v => some { go rdx s.M with out := S.out ++ [(v, rdx)] } else none
  | .mmap a =>
    if rax = 9 ∧ s.reg 10 = 0x124022 ∧ s.reg 8 = 0xffffffffffffffff ∧ s.reg 9 = 0 ∧ 0 < rsi ∧ rsi % 4096 = 0 ∧ rdi + rsi ≤ 2 ^ 47 ∧ a + rsi ≤ 2 ^ 64 then
      match s.M.add a rsi with
      | some M =>
        if rdx = 0 then some (S.put i { p with s := s.back a s.M, guards := (a, rsi) :: p.guards })
        else if rdx = 3 ∧ p.guards.all (apart a rsi) = true then some (go a M) else none
      | none => none
    else none
  | .pipe =>
    if rax = 22 ∧ i = 0 ∧ S.pipe.isNone ∧ s.M.span rdi 8 = true then putNum 0 8 rdi (3 + 2 ^ 32 * 4) s.M fun M => some { go 0 M with pipe := some {} } else none
  | .fork => if rax = 57 ∧ i = 0 ∧ S.procs.length ≤ 1000 then some { go (1000 + S.procs.length) s.M with procs := S.procs.set i { p with s := s.back (1000 + S.procs.length) s.M } ++ [{ p with s := s.back 0 s.M }] } else none
  | .wait a => if rax = 61 ∧ i = 0 ∧ rdi = 0xffffffffffffffff ∧ rsi = 0 ∧ rdx = 0 ∧ s.reg 10 = 0 ∧ a < 2 ^ 64 then some (go a s.M) else none
  | .exit => if rax = 231 then some (S.put i { p with code := some (rdi % 256) }) else none

/-- Process `i` does `x`. `calls`: where the `syscall` instructions stand. -/
def step (c : Code) (calls : List Nat) (i : Nat) (x : Act) (S : Sys) : Option Sys :=
  match S.procs[i]? with
  | none => none
  | some p => match p.code with
    | some _ => none
    | none => match x with
      | .run n => match run c n p.s with | some s => some (S.put i { p with s }) | none => none
      | .skip f n k => match skipLoop c f n k p.s with | some s => some (S.put i { p with s }) | none => none
      | x => if calls.any (Nat.beq p.s.pc) = true then answer S i p x else none

def follow (c : Code) (calls : List Nat) : List (Nat × Act) → Sys → Option Sys
  | [], S => some S
  | (i, x) :: l, S => match step c calls i x S with | some S => follow c calls l S | none => none

/-! ### What a state stands for -/


def Proc.view (p : Proc) : Cpu.Proc := ⟨p.s.view, p.guards.map fun g => ⟨.ofNat 64 g.1, g.2⟩, p.code.map .code⟩
def Bag.view (q : Bag) : Cpu.Pipe := ⟨3, 4, bytes q.given, q.left⟩
def Sys.kernel (S : Sys) : Cpu.Kernel where
  procs := S.procs.map Proc.view
  pipe := S.pipe.map Bag.view
  reads := S.reads.map fun r => ⟨r.1, r.2, X86.bytesOf (S.file >>> (8 * r.1)) (S.got r.1 r.2)⟩
  reported := bytes S.out
  args := [[]]

structure Proc.Ok (e : Elf) (p : Proc) : Prop where
  mem : p.s.M.Ok 0 (2 ^ 64)
  text : ∀ a : Word, e.text.Has a → (p.s.M.byte a.toNat).isSome ∧ p.s.M.writes a.toNat = false
  guards : ∀ g ∈ p.guards, g.1 + g.2 ≤ 2 ^ 64 ∧ p.s.M.free g.1 g.2
def Sys.Ok (e : Elf) (S : Sys) : Prop := ∀ p ∈ S.procs, p.Ok e

variable {img : Bytes} {e : Elf} {S S' : Sys} {p q : Proc} {i : Nat}

theorem Sys.Ok.put (h : S.Ok e) (hp : p.Ok e) : (S.put i p).Ok e := by
  intro q hq
  rcases List.mem_or_eq_of_mem_set hq with hq | rfl
  · exact h q hq
  · exact hp

open scoped Classical in
noncomputable def world (e : Elf) (t : Cpu.Proc) : World :=
  ⟨fun w a => decide ((∃ g ∈ t.guards, g.Has a) ∨ w = true ∧ e.text.Has a), none4, 64, false, fun _ => 0⟩
theorem world_ok {t : Cpu.Proc} : Cpu.Allows e t (world e t) := fun _ _ => by simp [world]

theorem Proc.Ok.guard {g : Range} {a : Word} (h : p.Ok e) (hg : g ∈ p.view.guards) (ha : g.Has a) : p.s.M.byte a.toNat = none := by
  obtain ⟨⟨x, n⟩, h1, rfl⟩ := List.mem_map.mp hg
  obtain ⟨j, hj, rfl⟩ := ha
  obtain ⟨h2, h3⟩ := h.guards _ h1
  dsimp only at hj h2 h3 ⊢
  rw [plus_nat (by omega)]; exact h3 _ (by omega) (by omega)

theorem Proc.Ok.fine (h : p.Ok e) : Fine (world e p.view) p.s.M where
  ok := h.mem
  read a ha := Bool.eq_false_iff.mpr fun h' => by
    rcases (world_ok false a).mp h' with ⟨g, hg, h'⟩ | ⟨h', -⟩
    · rw [h.guard hg h'] at ha; cases ha
    · cases h'
  write a ha := Bool.eq_false_iff.mpr fun h' => by
    rcases (world_ok true a).mp h' with ⟨g, hg, h'⟩ | ⟨-, h'⟩
    · have := Mem.writes_known ha; rw [h.guard hg h'] at this; cases this
    · rw [(h.text a h').2] at ha; cases ha

theorem Proc.Ok.like {s : St} (h : p.Ok e) (hl : p.s.M.Like s.M) : ({ p with s } : Proc).Ok e where
  mem := hl.ok h.mem
  text a ha := by show (s.M.byte _).isSome ∧ s.M.writes _ = _; rw [hl.known, hl.writes]; exact h.text a ha
  guards g hg := ⟨(h.guards g hg).1, fun b h1 h2 => by
    have := hl.known b; rw [(h.guards g hg).2 b h1 h2] at this
    cases hb : s.M.byte b with | none => rfl | some x => rw [hb] at this; cases this⟩

theorem back_ok {s : St} {a : Nat} {M : Mem} {m : Cpu.Mem} (ha : a < 2 ^ 64) (hm : m = fun x => M.byte x.toNat) : Returns s.view (s.back a M).view (.ofNat 64 a) m := by
  refine ⟨s.view.reg 1, s.view.reg 11, s.F, ?_⟩
  subst hm
  unfold St.view St.back
  congr 1
  · funext r
    show BitVec.ofNat 64 (bits (putBits s.R 0 64 a) _ 64) = _
    by_cases h : r = 0
    · subst h; rw [ite_eq_left rfl]; congr 1; show bits _ 0 64 = a; rw [bits_in ha (Nat.le_refl _) (Nat.le_refl _)]; exact bits_all ha
    · rw [ite_eq_right h, bits_put ha (.inr (by have : r.val ≠ 0 := fun h' => h (Fin.ext h'); show 0 + 64 ≤ 64 * r.val; omega))]
      split
      · next h => subst h; rfl
      · split
        · next h => subst h; rfl
        · rfl
  · show BitVec.ofNat 64 (s.pc + 2) = _; rw [BitVec.ofNat_add]; rfl

theorem bytes_get : ∀ {n N i : Nat}, i < n → (X86.bytesOf N n)[i]? = some (.ofNat (bits N (8 * i) 8))
  | n + 1, N, 0, _ => by
    show some (UInt8.ofNat N) = some (.ofNat (N % 2 ^ 8))
    congr 1; apply UInt8.toNat_inj.mp; simp
  | n + 1, N, i + 1, h => by
    show (X86.bytesOf (N >>> 8) n)[i]? = _
    rw [bytes_get (by omega), bits_shift]; congr 3; omega

theorem fill_ok {s : St} {a n v : Nat} {M : Mem} (hM : ∀ b, ¬ (a ≤ b ∧ b < a + n) → M.byte b = s.M.byte b)
    (hv : ∀ i < n, M.byte (a + i) = some (.ofNat (bits v (8 * i) 8))) (ha : a + n ≤ 2 ^ 64) (ha' : a < 2 ^ 64) :
    fill s.view.mem (.ofNat 64 a) (X86.bytesOf v n) = fun x => M.byte x.toNat := by
  funext b
  unfold fill
  have e : (b - BitVec.ofNat 64 a).toNat = (2 ^ 64 - a + b.toNat) % 2 ^ 64 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha']
  have hb := b.isLt
  rw [X86.length_bytesOf, e]
  split
  · next hi =>
    have := hv _ hi
    rw [show a + (2 ^ 64 - a + b.toNat) % 2 ^ 64 = b.toNat by omega] at this
    rw [this]; exact bytes_get hi
  · next hi => exact (hM _ (by omega)).symm

theorem writable_ok {a n : Nat} (hp : p.Ok e) (h : p.s.M.span a n = true) (hn : 0 < n) : a < 2 ^ 64 ∧ a + n ≤ 2 ^ 64 ∧ Writable e p.s.view.mem (.ofNat 64 a) n := by
  obtain ⟨h1, h2, h3⟩ := Mem.span_ok hp.mem h
  have e (i) (hi : i < n) : ((BitVec.ofNat 64 a).plus i).toNat = a + i := plus_nat (by omega)
  refine ⟨by omega, by omega, fun i hi => ?_, fun i hi ht => ?_⟩
  · show (p.s.M.byte _).isSome; rw [e i hi]; exact (h3 i hi).2
  · have := (hp.text _ ht).2; rw [e i hi, (h3 i hi).1] at this; cases this

theorem bytes_ok {s : St} {a n v : Nat} (h2 : a + n ≤ 2 ^ 64) (h4 : ∀ i < n, s.M.byte (a + i) = some (.ofNat (bits v (8 * i) 8))) :
    Known s.view.mem (.ofNat 64 a) n ∧ Has s.view.mem (.ofNat 64 a) (X86.bytesOf v n) := by
  have e (i) (hi : i < n) : ((BitVec.ofNat 64 a).plus i).toNat = a + i := plus_nat (by omega)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · show (s.M.byte _).isSome; rw [e i hi, h4 i hi]; rfl
  · rw [X86.length_bytesOf] at hi; show s.M.byte _ = _; rw [e i hi, h4 i hi]; exact (bytes_get hi).symm

/-! ### Calls -/

theorem set_same {α : Type} {l : List α} {a : α} (h : l[i]? = some a) : l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact List.set_getElem_self hi

theorem kernel_put : (S.put i p).kernel = { S.kernel with procs := S.kernel.procs.set i p.view } := by
  unfold Sys.kernel Sys.put; simp only [List.map_set, Sys.got]

theorem runs_of (h : S.procs[i]? = some p) (hc : p.code = none) : S.kernel.Runs i p.view := by
  refine ⟨?_, by unfold Proc.view; rw [hc]; rfl⟩
  show (S.procs.map _)[i]? = _; rw [List.getElem?_map, h]; rfl

theorem ends_of {fd : Nat} : S.kernel.ends fd = (S.bag fd).map Bag.view := by
  unfold Cpu.Kernel.ends Sys.bag Sys.kernel
  cases S.pipe with
  | none => show none = _; split <;> rfl
  | some q =>
    show (if decide (fd = 3 ∨ fd = 4) = true then some q.view else none) = _
    by_cases h : fd = 3 ∨ fd = 4 <;> simp [h]

theorem wreg {s : St} {r : Reg} {n : Nat} (h : s.reg r = n) : s.view.reg r = .ofNat 64 n := congrArg (BitVec.ofNat 64) h
theorem Proc.Ok.ret {a : Nat} {M : Mem} (h : p.Ok e) (hl : p.s.M.Like M) : ({ p with s := p.s.back a M } : Proc).Ok e := h.like (s := p.s.back a M) hl
theorem ite_yes {c a b : Prop} {_ : Decidable c} (h : c) (x : a) : if c then a else b := by rw [ite_eq_left h]; exact x
theorem bytes_one {v n : Nat} : bytes [(v, n)] = X86.bytesOf v n := List.append_nil _

/-- The moment behind a call that lets process `i` go on. -/
theorem on_put {k : Cpu.Kernel} (h : S'.kernel = { k with procs := S.kernel.procs.set i q.view }) : (Cpu.After.on q.view k).moment S.kernel i p.view = .live S'.kernel := by
  rw [h]; rfl

theorem calls_ok {x : Act} (hO : S.Ok e) (hf : S.procs[i]? = some p) (h : answer S i p x = some S') :
    S'.Ok e ∧ ∃ a, Cpu.Calls e S.kernel i p.view a ∧ a.moment S.kernel i p.view = .live S'.kernel := by
  have hp : p.Ok e := hO p (List.mem_of_getElem? hf)
  have lt (r : Reg) : p.s.reg r < 2 ^ 64 := bits_lt
  have back {M : Mem} (hl : p.s.M.Like M) (a : Nat) : ({ p with s := p.s.back a M } : Proc).Ok e := hp.ret hl
  have hv : p.view.cpu = p.s.view := rfl
  cases x with
  | run n => cases h
  | skip _ _ _ => cases h
  | input =>
    simp only [answer] at h
    split at h
    · next hc =>
      obtain ⟨h0, h1, hn, h3⟩ := hc
      obtain ⟨M, hM, hl, h5, h6⟩ := putNum_ok hp.mem h
      cases hM
      obtain ⟨b1, b2, b3⟩ := writable_ok hp h3 hn
      have h4 : S.got (p.s.reg 10) (p.s.reg 2) ≤ p.s.reg 2 := Nat.min_le_left ..
      refine ⟨(hO.put (back hl _) : (S.put _ _).Ok e), .on ({ p with s := p.s.back (S.got (p.s.reg 10) (p.s.reg 2)) M } : Proc).view
        { S.kernel with reads := S.kernel.reads ++ [⟨p.s.reg 10, p.s.reg 2, X86.bytesOf (S.file >>> (8 * p.s.reg 10)) (S.got (p.s.reg 10) (p.s.reg 2))⟩] }, ?_, ?_⟩
      · simp only [Cpu.Calls, hv, State.rax, vreg, h0]
        rw [ends_of, show S.bag 0 = none from rfl]
        refine ite_yes (by simp only [hv, State.rdi, vreg]; exact wreg h1) (ite_yes rfl ?_)
        unfold Cpu.ReadInput
        refine ite_yes (by simp only [hv, State.rdi, State.rsi, State.rdx, vreg]; exact ⟨.inl rfl, wreg h1, b3⟩) ?_
        simp only [hv, State.rsi, State.rdx, State.r10, vreg]
        refine ⟨X86.bytesOf (S.file >>> (8 * p.s.reg 10)) (S.got (p.s.reg 10) (p.s.reg 2)), [], _, _, ?_, back_ok (Nat.lt_of_le_of_lt h4 (lt 2)) ?_, .inl ⟨?_, rfl⟩⟩
        · simp only [X86.length_bytesOf, List.length_nil]; exact h4
        · rw [List.append_nil]; exact fill_ok h5 h6 (by omega) b1
        · rw [X86.length_bytesOf]
      · refine on_put ?_
        show Sys.kernel { S.put i _ with reads := _ } = _
        simp [Sys.kernel, Sys.put, List.map_set, Sys.got]
    · cases h
  | read v n =>
    simp only [answer] at h
    split at h
    · next q hq =>
      split at h
      · next hc =>
        obtain ⟨h0, h1, h2, h3, h4⟩ := hc
        obtain ⟨M, hM, hl, h5, h6⟩ := putNum_ok hp.mem h
        cases hM
        refine ⟨(hO.put (back hl _) : (S.put _ _).Ok e), .on ({ p with s := p.s.back n M } : Proc).view { S.kernel with pipe := some { q.view with left := q.left - n } }, ?_, ?_⟩
        · simp only [Cpu.Calls, hv, State.rax, State.rdi, vreg, h0]
          rw [ends_of, hq]
          obtain ⟨b1, b2, b3⟩ := writable_ok hp h4 h1
          show Cpu.ReadPipe _ _ _ _ q.view
          unfold Cpu.ReadPipe
          refine ite_yes (by simp only [hv, State.rsi, State.rdx, vreg]; exact b3) ?_
          simp only [hv, State.rsi, State.rdx, vreg]
          refine ⟨X86.bytesOf v n, [], _, _, ?_, back_ok (M := M) (Nat.lt_of_le_of_lt h2 (lt 2)) ?_, .inl ⟨?_, ?_, ?_⟩⟩
          · simp only [X86.length_bytesOf, List.length_nil]; exact h2
          · rw [List.append_nil]; exact fill_ok h5 h6 (by omega) b1
          · rw [X86.length_bytesOf]
          · rw [h3]; exact fun _ hx => hx
          · rw [X86.length_bytesOf]; rfl
        · refine on_put ?_
          show Sys.kernel { S.put i _ with pipe := _ } = _
          simp [Sys.kernel, Sys.put, List.map_set, Bag.view, Sys.got]
      · cases h
    · cases h
  | write =>
    simp only [answer] at h
    split at h
    · next q hq =>
      split at h
      · next hc =>
        obtain ⟨h0, h1, h2⟩ := hc
        obtain ⟨v, hv', -, h3, h4⟩ := getNum_ok hp.mem h
        cases hv'
        obtain ⟨b2, b3⟩ := bytes_ok h3 h4
        have h5 : p.s.reg 7 ≠ 1 := fun h => by rw [h] at hq; cases hq
        refine ⟨(hO.put (back (.refl _) _) : (S.put _ _).Ok e), .on ({ p with s := p.s.back (p.s.reg 2) p.s.M } : Proc).view
          { S.kernel with pipe := some { q.view with given := q.view.given ++ X86.bytesOf v (p.s.reg 2), left := q.left + p.s.reg 2 } }, ?_, ?_⟩
        · simp only [Cpu.Calls, hv, State.rax, vreg, h0]
          rw [ite_eq_right (fun h => h5 (by rw [← vreg]; exact congrArg BitVec.toNat h)), State.rdi, vreg, ends_of, hq]
          show Cpu.WritePipe _ _ _ q.view
          unfold Cpu.WritePipe
          refine ite_yes (by simp only [hv, State.rsi, State.rdx, vreg]; exact ⟨h1, h2, b2⟩) ?_
          simp only [hv, State.rsi, State.rdx, vreg]
          exact ⟨_, _, _, b3, Nat.le_of_eq (X86.length_bytesOf ..), back_ok (lt 2) rfl, .inl ⟨by rw [X86.length_bytesOf], by rw [X86.length_bytesOf]; rfl⟩⟩
        · refine on_put ?_
          show Sys.kernel { S.put i _ with pipe := _ } = _
          simp [Sys.kernel, Sys.put, List.map_set, Bag.view, bytes, Sys.got]
      · cases h
    · cases h
  | print =>
    simp only [answer] at h
    split at h
    · next hc =>
      obtain ⟨h0, h1, h3, h4⟩ := hc
      obtain ⟨v, hv', -, h5, h6⟩ := getNum_ok hp.mem h
      cases hv'
      obtain ⟨b2, b3⟩ := bytes_ok h5 h6
      refine ⟨(hO.put (back (.refl _) _) : (S.put _ _).Ok e), .on ({ p with s := p.s.back (p.s.reg 2) p.s.M } : Proc).view
        { S.kernel with reported := S.kernel.reported ++ X86.bytesOf v (p.s.reg 2) }, ?_, ?_⟩
      · simp only [Cpu.Calls, hv, State.rax, vreg, h0]
        rw [ends_of, show S.bag 1 = none from rfl]
        refine ite_yes (wreg h1) (ite_yes rfl ?_)
        unfold Cpu.Write
        refine ite_yes (by simp only [hv, State.rsi, State.rdx, vreg]; exact ⟨h3, h4, b2⟩) ?_
        simp only [hv, State.rsi, State.rdx, vreg]
        exact ⟨_, _, _, b3, Nat.le_of_eq (X86.length_bytesOf ..), back_ok (lt 2) rfl, .inl ⟨by rw [X86.length_bytesOf], rfl⟩⟩
      · refine on_put ?_
        show Sys.kernel { S.put i _ with out := _ } = _
        simp [Sys.kernel, Sys.put, List.map_set, bytes, Sys.got]
    · cases h
  | mmap a =>
    simp only [answer] at h
    split at h
    · next hc =>
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hc
      split at h
      · next M hM =>
        obtain ⟨a1, a2, a3⟩ := Mem.add_ok hp.mem (Nat.zero_le _) h7 hM
        have hfree (j : Nat) (hj : j < p.s.reg 6) : p.s.view.mem ((BitVec.ofNat 64 a).plus j) = none := by
          show p.s.M.byte _ = _; rw [plus_nat (by omega)]; exact a2 _ (by omega) (by omega)
        have hC (c : Cpu.After) (hr : p.s.reg 2 = 0 ∨ p.s.reg 2 = 3) (hx : if p.s.view.reg 2 = 0
              then Returns p.s.view (p.s.back a (if p.s.reg 2 = 0 then p.s.M else M)).view (.ofNat 64 a) p.s.view.mem ∧
                c = .on { p.view with cpu := (p.s.back a (if p.s.reg 2 = 0 then p.s.M else M)).view, guards := ⟨.ofNat 64 a, p.s.reg 6⟩ :: p.view.guards } S.kernel
              else Returns p.s.view (p.s.back a (if p.s.reg 2 = 0 then p.s.M else M)).view (.ofNat 64 a) (fill p.s.view.mem (.ofNat 64 a) (List.replicate (p.s.reg 6) 0)) ∧
                c = .on { p.view with cpu := (p.s.back a (if p.s.reg 2 = 0 then p.s.M else M)).view } S.kernel) : Cpu.Calls e S.kernel i p.view c := by
          simp only [Cpu.Calls, hv, State.rax, vreg, h0]
          unfold Cpu.Mmap
          refine ite_yes (by simp only [hv, State.rdi, State.rsi, State.rdx, State.r10, State.r8, State.r9, vreg]; exact ⟨wreg h1, wreg h2, wreg h3, h4, h5, h6, hr.imp wreg wreg⟩) ?_
          simp only [hv, State.rsi, State.rdx, vreg]
          exact ⟨_, _, .inr ⟨hfree, hx⟩⟩
        split at h
        · next hz =>
          cases h
          refine ⟨hO.put ⟨hp.mem, hp.text, fun g hg => ?_⟩, .on ({ p with s := p.s.back a p.s.M, guards := (a, p.s.reg 6) :: p.guards } : Proc).view S.kernel, hC _ (.inl hz) ?_, on_put kernel_put⟩
          · rcases List.mem_cons.mp hg with rfl | hg
            · exact ⟨h7, a2⟩
            · exact hp.guards g hg
          · refine ite_yes (wreg hz) ?_; exact ⟨back_ok (by omega) (by rw [ite_eq_left hz]; rfl), by rw [ite_eq_left hz]; rfl⟩
        · next hz =>
          split at h
          · next h8 =>
            cases h
            have hw : p.s.view.reg 2 ≠ 0 := fun h => hz (by rw [← vreg, h]; rfl)
            refine ⟨hO.put ⟨a1, fun x hx => ?_, fun g hg => ⟨(hp.guards g hg).1, fun b hb hb' => ?_⟩⟩, .on ({ p with s := p.s.back a M } : Proc).view S.kernel, hC _ (.inr h8.1) ?_, on_put kernel_put⟩
            rotate_left 2
            · rw [ite_eq_right hw]
              refine ⟨back_ok (by omega) ?_, by rw [ite_eq_right hz]; rfl⟩
              rw [ite_eq_right hz]
              funext x
              have e1 : (x - BitVec.ofNat 64 a).toNat = (2 ^ 64 - a + x.toNat) % 2 ^ 64 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
              have hx := x.isLt
              rw [(a3 _).1]
              unfold fill
              rw [List.length_replicate, e1]
              split
              · next hj => rw [ite_eq_left (by omega), List.getElem?_replicate_of_lt hj]
              · next hj => rw [ite_eq_right (by omega)]; rfl
            · have := hp.text x hx
              have hn : ¬ (a ≤ x.toNat ∧ x.toNat < a + p.s.reg 6) := fun h => by rw [a2 _ h.1 h.2] at this; cases this.1
              show (M.byte _).isSome ∧ M.writes _ = _
              rw [(a3 _).1, (a3 _).2, ite_eq_right hn, ite_eq_right hn]; exact this
            · have h9 := List.all_eq_true.mp h8.2 g hg
              simp only [apart, Bool.or_eq_true, Nat.ble_eq] at h9
              show M.byte _ = _
              rw [(a3 _).1, ite_eq_right (by omega)]; exact (hp.guards g hg).2 b hb hb'
          · cases h
      · cases h
    · cases h
  | pipe =>
    simp only [answer] at h
    split at h
    · next hc =>
      obtain ⟨h0, h1, h2, h3⟩ := hc
      obtain ⟨M, hM, hl, h5, h6⟩ := putNum_ok hp.mem h
      cases hM
      obtain ⟨b1, b2, b3⟩ := writable_ok hp h3 (by decide)
      have hn : S.pipe = none := Option.isNone_iff_eq_none.mp h2
      refine ⟨(hO.put (back hl _) : (S.put _ _).Ok e), .on ({ p with s := p.s.back 0 M } : Proc).view { S.kernel with pipe := some ⟨3, 4, [], 0⟩ }, ?_, ?_⟩
      · simp only [Cpu.Calls, hv, State.rax, vreg, h0]
        unfold Cpu.MakePipe
        refine ite_yes (by simp only [hv, State.rdi]; exact ⟨h1, by show (S.pipe.map _).isNone; rw [hn]; rfl, b3⟩) ?_
        simp only [hv, State.rdi]
        exact ⟨0, _, _, X86.length_bytesOf .., back_ok (by decide) (fill_ok h5 h6 b2 b1), .inl ⟨rfl, by
          rw [show le ((X86.bytesOf (3 + 2 ^ 32 * 4) 8).take 4) = 3 by decide, show le ((X86.bytesOf (3 + 2 ^ 32 * 4) 8).drop 4) = 4 by decide]; rfl⟩⟩
      · refine on_put ?_
        show Sys.kernel { S.put i _ with pipe := _ } = _
        simp [Sys.kernel, Sys.put, List.map_set, Bag.view, bytes, Sys.got]
    · cases h
  | fork =>
    simp only [answer] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨h0, h1, h2⟩ := hc
      obtain ⟨a, ha, h3, h4⟩ : ∃ a, 1000 + S.procs.length = a ∧ 0 < a ∧ a ≤ 2000 := ⟨_, rfl, by omega, by omega⟩
      rw [ha]
      refine ⟨fun q hq => ?_, .fork ({ p with s := p.s.back a p.s.M } : Proc).view ({ p with s := p.s.back 0 p.s.M } : Proc).view S.kernel, ?_, ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact (hO.put (i := i) (back (.refl _) a)) q hq
        · obtain rfl := List.mem_singleton.mp hq; exact back (.refl _) 0
      · simp only [Cpu.Calls, hv, State.rax, vreg, h0]
        unfold Cpu.Fork
        rw [ite_eq_left h1]
        refine ⟨.ofNat 64 a, _, back_ok (by omega) rfl, .inr ⟨_, ?_, ?_, back_ok (by decide) rfl, rfl⟩⟩
        · intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; simp at this; omega
        · unfold X86.isError; rw [BitVec.toNat_ofNat]; omega
      · show Cpu.Moment.live _ = .live (Sys.kernel _)
        simp [Sys.kernel, Sys.put, List.map_set, Sys.got]
    · cases h
  | wait a =>
    simp only [answer] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hc
      refine ⟨hO.put (back (.refl _) _), .on ({ p with s := p.s.back a p.s.M } : Proc).view S.kernel, ?_, on_put kernel_put⟩
      simp only [Cpu.Calls, hv, State.rax, vreg, h0]
      unfold Cpu.Wait
      refine ite_yes (by simp only [hv, State.rdi, State.rsi, State.rdx, State.r10]; exact ⟨h1, wreg h2, wreg h3, wreg h4, wreg h5⟩) ?_
      exact ⟨_, _, back_ok h6 rfl, rfl⟩
    · cases h
  | exit =>
    simp only [answer] at h
    split at h
    · next hc =>
      cases h
      refine ⟨hO.put ⟨hp.mem, hp.text, hp.guards⟩, .stop (.code (p.s.reg 7 % 256)) S.kernel, ?_, ?_⟩
      · simp only [Cpu.Calls, hv, State.rax, vreg, hc]; exact .inl (by simp only [hv, State.rdi, vreg])
      · rw [kernel_put]; rfl
    · cases h

theorem step_ok {c : Code} {calls : List Nat} {x : Act} (he : X86.elf? img = some e) (hc : c.Good (Fact img e)) (hs : ∀ a ∈ calls, fetch img e (.ofNat 64 a) = some .syscall)
    (hO : S.Ok e) (hl : Cpu.Leads img (.live S.kernel)) (h : step c calls i x S = some S') : S'.Ok e ∧ Cpu.Leads img (.live S'.kernel) := by
  unfold step at h
  split at h
  · cases h
  · next p hf =>
    have hp : p.Ok e := hO p (List.mem_of_getElem? hf)
    split at h
    · cases h
    · next hq =>
      have hi : i < S.kernel.procs.length := by
        show i < (S.procs.map _).length; rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hf).1
      let P (s : State) : Prop := Cpu.Leads img (.live { S.kernel with procs := S.kernel.procs.set i { p.view with cpu := s } })
      have hS : Steps img e (world e p.view) P := fun {s s' x n} h1 h2 h3 => by
        have a := Cpu.Leads.step he h3 (.act (i := i) (p := { p.view with cpu := s }) ⟨List.getElem?_set_self hi, (runs_of hf hq).2⟩ (.next h1 world_ok h2))
        simpa only [Cpu.After.moment, List.set_set] using a
      have h0 : P p.s.view := by
        show Cpu.Leads img (.live { S.kernel with procs := S.kernel.procs.set i p.view })
        rw [set_same (runs_of hf hq).1]; exact hl
      split at h
      · next n =>
        split at h
        · next s hr =>
          cases h
          obtain ⟨h1, h2⟩ := run_ok hS hc ⟨rfl, rfl⟩ n p.s hp.fine hr h0
          exact ⟨hO.put (hp.like h1), kernel_put ▸ h2⟩
        · cases h
      · next f n k =>
        split at h
        · next s hr =>
          cases h
          obtain ⟨h1, h2⟩ := skipLoop_ok hS hc hp.fine hr h0
          exact ⟨hO.put (hp.like h1), kernel_put ▸ h2⟩
        · cases h
      · split at h
        · next ha =>
          obtain ⟨a, h1, h2⟩ := List.any_eq_true.mp ha
          have h1 := hs a h1
          rw [← Nat.eq_of_beq_eq_true h2] at h1
          obtain ⟨b1, a, b2, b3⟩ := calls_ok hO hf h
          exact ⟨b1, b3 ▸ .step he hl (.act (runs_of hf hq) (.call h1 b2))⟩
        · cases h

theorem follow_ok {c : Code} {calls : List Nat} (he : X86.elf? img = some e) (hc : c.Good (Fact img e)) (hs : ∀ a ∈ calls, fetch img e (.ofNat 64 a) = some .syscall) :
    ∀ {l S}, S.Ok e → Cpu.Leads img (.live S.kernel) → follow c calls l S = some S' → S'.Ok e ∧ Cpu.Leads img (.live S'.kernel)
  | [], _, hO, hl, h => by cases h; exact ⟨hO, hl⟩
  | (i, x) :: l, S, hO, hl, h => by
    unfold follow at h
    split at h
    · next S₁ h1 =>
      obtain ⟨a1, a2⟩ := step_ok he hc hs hO hl h1
      exact follow_ok he hc hs a1 a2 h
    · cases h

end Soulgem.Accepts
