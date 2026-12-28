import Soulgem.Machine.Wp

/-! What is asked of the first process and of its workers. Between the first `fork` and the last byte the first process reads no input. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After)

section
variable (img : Bytes) (e : Elf) (R : Run → Prop) (D : Nat → List ReadEv → Prop)

def Told (l : List ReadEv) : Ends := ⟨fun x => x.reads = l ∧ x.reported = [], fun _ => False⟩

def Still (l : List ReadEv) (H : Proc → Prop) : Ends := ⟨fun x => x.reads = l ∧ x.reported = [] ∧ x.exit ≠ .code 0, H⟩

/-- Worker `i` is about to write its byte into the pipe: 254, or `i` if it has done its part. -/
structure Tells (w i : Nat) (q : Proc) : Prop where
  at_ : Cpu.fetch img e q.pc = some .syscall
  rax : q.cpu.rax.toNat = 1
  rdi : q.cpu.rdi.toNat = w
  rdx : q.cpu.rdx.toNat = 1
  byte : ∃ b : UInt8, Cpu.Has q.cpu.mem q.cpu.rsi [b] ∧ (b = 254 ∨ b.toNat = i ∧ D i q.reads)
  after : ∀ n a q', Resumes q q' a q.cpu.mem → Safe img e (Told q.reads) n q'

def Working (w i : Nat) : Ends := ⟨fun x => x.reported = [], Tells img e D w i⟩

structure Heard where
  pipe : Option (Nat × Nat) := none
  /-- 0: may write its byte, 1: has written it, 2: has read. -/
  said : Nat := 0
  heard : Bytes := []

def Heard.High (g : Heard) : Prop := ∃ r w, g.pipe = some (r, w) ∧ 2 ≤ r ∧ 2 ≤ w

def Parts (n : Nat) (l : List ReadEv) : Prop := ∃ L : Nat → List ReadEv, (∀ r, r ∈ l ↔ ∃ i < n, r ∈ L i) ∧ ∀ i < n, D i (L i)

/-- The first process is about to make a call that concerns its workers; `B` holds after it. -/
inductive Call (B : Nat → Heard → Proc → Prop) : Nat → Heard → Proc → Prop
  | pipe {kids g q} : kids = 0 → q.cpu.rax.toNat = 22 → g.pipe = none → Cpu.Writable e q.cpu.mem q.cpu.rdi 8 →
      (∀ bs q', bs.length = 8 → Resumes q q' 0 (Cpu.fill q.cpu.mem q.cpu.rdi bs) → B kids { g with pipe := some (Cpu.le (bs.take 4), Cpu.le (bs.drop 4)) } q') →
      (∀ a bs q', bs.length = 8 → Resumes q q' a (Cpu.fill q.cpu.mem q.cpu.rdi bs) → isError a → B kids g q') → Call B kids g q
  | fork {kids g q r w} : q.cpu.rax.toNat = 57 → g.pipe = some (r, w) → 2 ≤ r → 2 ≤ w → kids < 254 →
      (∀ q', Resumes q q' 0 q.cpu.mem → ∀ m, Safe img e (Working img e D w kids) m { q' with reads := [] }) →
      (∀ a q', Resumes q q' a q.cpu.mem → a ≠ 0 → ¬ isError a → B (kids + 1) g q') → (∀ a q', Resumes q q' a q.cpu.mem → isError a → B kids g q') → Call B kids g q
  | wait {kids g q} : q.cpu.rax.toNat = 61 → q.cpu.rdi = 0xffffffffffffffff → q.cpu.rsi = 0 → q.cpu.rdx = 0 → q.cpu.r10 = 0 →
      (∀ a q', Resumes q q' a q.cpu.mem → B kids g q') → Call B kids g q
  | say {kids g q r w b} : q.cpu.rax.toNat = 1 → g.pipe = some (r, w) → 2 ≤ w → q.cpu.rdi.toNat = w → q.cpu.rdx.toNat = 1 → g.said = 0 →
      Cpu.Has q.cpu.mem q.cpu.rsi [b] → b.toNat = 255 → (∀ q', Resumes q q' 1 q.cpu.mem → B kids { g with said := 1 } q') →
      (∀ a q', Resumes q q' a q.cpu.mem → a = 0 ∨ isError a → B kids { g with said := 2 } q') → Call B kids g q
  | hear {kids g q r w} : q.cpu.rax.toNat = 0 → g.pipe = some (r, w) → q.cpu.rdi.toNat = r → g.said = 1 → Cpu.Writable e q.cpu.mem q.cpu.rsi q.cpu.rdx.toNat →
      (∀ got rest q', got.length + rest.length ≤ q.cpu.rdx.toNat → Resumes q q' (.ofNat 64 got.length) (Cpu.fill q.cpu.mem q.cpu.rsi (got ++ rest)) →
        B kids { g with said := 2, heard := got } q') →
      (∀ m a q', Resumes q q' a m → isError a → B kids { g with said := 2 } q') → Call B kids g q

/-- Every worker has reported its part. The first process takes over their reads and goes on alone. -/
structure Back (n kids : Nat) (g : Heard) (q : Proc) : Prop where
  all : ∀ i < kids, UInt8.ofNat i ∈ g.heard
  low : g.pipe = none ∨ g.High
  next : ∀ l, Parts D kids l → Safe img e R n { q with reads := q.reads ++ l }

/-- The first process, its input read as `l`, has started `kids` workers. -/
def Boss (l : List ReadEv) : Nat → Nat → Heard → Proc → Prop
  | 0, _, _, _ => True
  | n + 1, kids, g, q => (Still l fun _ => False).run q.killed ∧ (Back img e R D (n + 1) kids g q ∨
      Cpu.fetch img e q.pc = some .syscall ∧ Call img e D (Boss l n) kids g q ∨ Goes img e (Still l fun _ => False).run (Boss l n kids g) q)

def Before : Ends := ⟨R, fun q => ∃ D l, ∀ n, Boss img e R D l n 0 {} q⟩

end

variable {img : Bytes} {e : Elf} {R : Run → Prop} {D : Nat → List ReadEv → Prop} {l : List ReadEv} {n kids : Nat} {g : Heard} {q : Proc}

theorem Call.imp {B B' : Nat → Heard → Proc → Prop} (h : ∀ {kids g q}, B kids g q → B' kids g q) (hc : Call img e D B kids g q) : Call img e D B' kids g q := by
  cases hc with
  | pipe h0 h1 h2 h3 h4 h5 => exact .pipe h0 h1 h2 h3 (fun _ _ a b => h (h4 _ _ a b)) fun _ _ _ a b c => h (h5 _ _ _ a b c)
  | fork h1 h2 h3 h4 h5 h6 h7 h8 => exact .fork h1 h2 h3 h4 h5 h6 (fun _ _ a b c => h (h7 _ _ a b c)) fun _ _ a b => h (h8 _ _ a b)
  | wait h1 h2 h3 h4 h5 h6 => exact .wait h1 h2 h3 h4 h5 fun _ _ a => h (h6 _ _ a)
  | say h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .say h1 h2 h3 h4 h5 h6 h7 h8 (fun _ a => h (h9 _ a)) fun _ _ a b => h (h10 _ _ a b)
  | hear h1 h2 h3 h4 h5 h6 h7 => exact .hear h1 h2 h3 h4 h5 (fun _ _ _ a b => h (h6 _ _ _ a b)) fun _ _ _ a b => h (h7 _ _ _ a b)

theorem Boss.less (h : Boss img e R D l (n + 1) kids g q) : Boss img e R D l n kids g q := by
  induction n generalizing kids g q with
  | zero => trivial
  | succ n ih =>
    exact ⟨h.1, h.2.imp (fun h => { h with next := fun l hl => (h.next l hl).mono (Nat.le_succ _) })
      (.imp (fun h => ⟨h.1, h.2.imp ih⟩) fun h k i p hs => ⟨(h k i p hs).1, fun a ha => ((h k i p hs).2 a ha).mono (fun _ h => h) fun _ => ih⟩)⟩

/-- Between two calls the rules of `Soulgem/Machine/Wp.lean` serve the first process. -/
theorem Boss.of_safe {H : Proc → Prop} (hs : Safe img e (Still l H) n q) (h : ∀ m ≤ n, ∀ q, H q → Boss img e R D l m kids g q) : Boss img e R D l n kids g q := by
  induction n generalizing q with
  | zero => trivial
  | succ n ih => exact hs.2.elim (h _ (Nat.le_refl _) q) fun h' => ⟨hs.1, .inr (.inr fun k i p x => ⟨(h' k i p x).1, fun a ha => ((h' k i p x).2 a ha).mono (fun _ h => h) fun _ hq =>
      ih hq fun m hm => h m (Nat.le_succ_of_le hm)⟩)⟩

end Soulgem.X86.One
