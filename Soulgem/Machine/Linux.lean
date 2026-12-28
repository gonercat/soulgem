import Soulgem.Machine.OneLinux

set_option autoImplicit true

/-! What a proof knows of one process among others, and what a step of the process may do to a kernel. -/

namespace Soulgem.X86

open Cpu (Mem Word World Returns Kernel After)

structure Proc where
  cpu : Cpu.State
  guards : List Range
  reads : List ReadEv
  reported : Bytes

def Proc.pc (p : Proc) : Word := p.cpu.pc

def Proc.killed (p : Proc) : Run := ⟨p.reads, p.reported, .killed⟩

def Fits (e : Elf) (g : List Range) (W : World) : Prop :=
  ∀ write a, W.deny write a = true ↔ (∃ r ∈ g, r.Has a) ∨ write = true ∧ e.text.Has a

def Resumes (p p' : Proc) (a : Word) (m : Mem) : Prop := ∃ s, Returns p.cpu s a m ∧ p' = { p with cpu := s }

/-- Empty ranges among the guards are marks; `mmap` adds none. `torn`: a `write` has failed. `filed a`: the memory file has the number `a`, which is not 0. -/
def torn : Range := ⟨0, 0⟩

def filed (a : Word) : Range := ⟨a, 0⟩

def bare (g : List Range) : List Range := g.filter (0 < ·.len)

/-- The number of the memory file, if the process knows it. -/
def fileOf (g : List Range) : Option Word := g.findSome? fun r => if r.len = 0 ∧ r.start ≠ 0 then some r.start else none

theorem fileOf_filed {a : Word} (h : a ≠ 0) (g : List Range) : fileOf (filed a :: g) = some a := by
  rw [fileOf, List.findSome?_cons, if_pos ⟨rfl, h⟩]; rfl

/-- The process that had the guards `g` knows no other file with the guards `g'`. -/
def Knows (g g' : List Range) : Prop := ∀ a, fileOf g' = some a → fileOf g = some a

theorem Knows.refl (g : List Range) : Knows g g := fun _ => id

theorem Knows.torn (g : List Range) : Knows g (torn :: g) := fun _ h => by simpa [fileOf, X86.torn] using h

theorem Knows.guard {a : Addr} {n : Nat} (hn : 0 < n) (g : List Range) : Knows g (⟨a, n⟩ :: g) := fun _ h => by simpa [fileOf, Nat.ne_of_gt hn] using h

theorem bare_has {g : List Range} {a : Addr} : (∃ r ∈ bare g, r.Has a) ↔ ∃ r ∈ g, r.Has a :=
  ⟨fun ⟨r, h1, h2⟩ => ⟨r, (List.mem_filter.1 h1).1, h2⟩, fun ⟨r, h1, h2⟩ => ⟨r, List.mem_filter.2 ⟨h1, decide_eq_true (h2.elim fun _ x => Nat.lt_of_le_of_lt (Nat.zero_le _) x.1)⟩, h2⟩⟩

theorem bare_torn (g : List Range) : bare (torn :: g) = bare g := by simp [bare, torn]

theorem bare_filed (a : Word) (g : List Range) : bare (filed a :: g) = bare g := by simp [bare, filed]

theorem bare_guard {a : Addr} {n : Nat} (hn : 0 < n) (g : List Range) : bare (⟨a, n⟩ :: g) = ⟨a, n⟩ :: bare g := by
  simp [bare, hn]

structure As (p : Cpu.Proc) (q : Proc) : Prop where
  cpu : p.cpu = q.cpu
  guards : p.guards = bare q.guards

/-- All runs have the same reads and the same output. -/
def Mute (R : Run → Prop) : Prop := ∀ x y, R x → R y → x.reads = y.reads ∧ x.reported = y.reported

/-- The process `q` may stand at place `i` of `k`. Only the first one prints. Unless `q` neither reads nor prints, descriptor 0 is the input that the
command asks for, and the pipe has other numbers than 0 and 1. -/
structure Sees (R : Run → Prop) (k : Kernel) (i : Nat) (p : Cpu.Proc) (q : Proc) : Prop where
  as : As p q
  place : i ≠ 0 → ∀ x, R x → x.reported = []
  low : Mute R ∨ (k.args.length = 1 ∨ k.opened) ∧ (k.ends 0).isNone ∧ (k.ends 1).isNone
  failed : i = 0 → k.failed = true → torn ∈ q.guards
  file : ∀ a, fileOf q.guards = some a → k.file = some a.toNat

/-- A step ends in a run of `R` or in a process of `S`. -/
inductive Then (R : Run → Prop) (S : Proc → Prop) (k : Kernel) (i : Nat) (p : Cpu.Proc) (q : Proc) : After → Prop
  | on {p' q' new out f} : As p' q' → p'.ended = p.ended → q'.reads = q.reads ++ new → q'.reported = q.reported ++ out → (i ≠ 0 → out = [] ∧ f = k.failed) →
      (i = 0 → f = true → torn ∈ q'.guards) → (f = false → p'.guards = p.guards → q'.guards = q.guards) → Knows q.guards q'.guards → S q' → Then R S k i p q (.on p' { k with reads := k.reads ++ new, reported := k.reported ++ out, failed := f })
  | stop {x} : R ⟨q.reads, q.reported, x⟩ → Then R S k i p q (.stop x k)
  | left {out} : i = 0 → R ⟨q.reads, out, .code 0⟩ → Then R S k i p q (.stop (.code 0) { k with reported := out })

theorem Then.mono {R R' : Run → Prop} {S S' : Proc → Prop} (hR : ∀ x, R x → R' x) (hS : ∀ q, S q → S' q) (h : Then R S k i p q a) : Then R' S' k i p q a := by
  cases h with
  | on h1 h2 h3 h4 h5 h6 h7 hm h8 => exact .on h1 h2 h3 h4 h5 h6 h7 hm (hS _ h8)
  | stop h => exact .stop (hR _ h)
  | left h0 h => exact .left h0 (hR _ h)

theorem Then.quiet {s : Cpu.State} {g g' : List Range} (h : Sees R k i p q) (hg : g' = bare g) (ht : torn ∈ q.guards → torn ∈ g) (he : g' = p.guards → g = q.guards) (hm : Knows q.guards g) (hS : S { q with cpu := s, guards := g }) :
    Then R S k i p q (.on { p with cpu := s, guards := g' } k) := by
  have := Then.on (R := R) (S := S) (k := k) (i := i) (p := p) (q := q) (p' := { p with cpu := s, guards := g' }) (q' := { q with cpu := s, guards := g }) (new := []) (out := []) (f := k.failed) ⟨rfl, hg⟩ rfl (List.append_nil _).symm
    (List.append_nil _).symm (fun _ => ⟨rfl, rfl⟩) (fun h0 hf => ht (h.failed h0 hf)) (fun _ => he) hm hS
  simpa using this

theorem Then.back {p' : Cpu.Proc} (h : Then R S k i p q (.on p' k)) (hf : k.failed = false) (hg : p'.guards = p.guards) : S { q with cpu := p'.cpu } := by
  generalize ha : After.on p' k = a at h
  cases h with
  | @on p₁ q' new out f h1 _ h3 h4 _ _ h7 _ h8 =>
    injection ha with e1 e2
    subst e1
    have e3 := congrArg Kernel.reads e2
    have e4 := congrArg Kernel.reported e2
    have e5 : k.failed = f := congrArg Kernel.failed e2
    clear e2
    obtain rfl : new = [] := by simpa using e3
    obtain rfl : out = [] := by simpa using e4
    rw [List.append_nil] at h3 h4
    rw [← h3, ← h4, h1.cpu, ← h7 (e5.symm.trans hf) hg]; exact h8
  | _ => cases ha

end Soulgem.X86
