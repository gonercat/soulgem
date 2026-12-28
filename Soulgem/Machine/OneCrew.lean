import Soulgem.Machine.Wp

/-! What is asked of the first process and of its workers. It may start several crews of them, one after another, over one pipe.
Between the first `fork` of a crew and its last byte the first process reads no input. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After)

section
variable (img : Bytes) (e : Elf) (R : Run → Prop) (D : Nat → List ReadEv → Prop)

def Told (l : List ReadEv) : Ends := ⟨fun x => x.reads = l ∧ x.reported = [], fun _ => False⟩

def Still (l : List ReadEv) (H : Proc → Prop) : Ends := ⟨fun x => x.reads = l ∧ x.reported = [] ∧ x.exit ≠ .code 0, H⟩

/-- Worker `i` is about to write its byte into the pipe, the last thing it does: `i` if it has done its part, `i + 128` if it lacks room, else 254. -/
structure Tells (w i : Nat) (q : Proc) : Prop where
  at_ : Cpu.fetch img e q.pc = some .syscall
  rax : q.cpu.rax.toNat = 1
  rdi : q.cpu.rdi.toNat = w
  rdx : q.cpu.rdx.toNat = 1
  byte : ∃ b : UInt8, Cpu.Has q.cpu.mem q.cpu.rsi [b] ∧ (b = 254 ∨ b.toNat = i + 128 ∨ b.toNat = i ∧ D i q.reads)
  after : ∀ a q', Resumes q q' a q.cpu.mem → Safe img e (Told q.reads) q'

def Working (w i : Nat) : Ends := ⟨fun x => x.reported = [], Tells img e D w i⟩

/-- `base`: the first worker of the present crew. The bytes of earlier crews may come again, so the numbers go on. -/
structure Heard where
  pipe : Option (Nat × Nat) := none
  file : Option Nat := none
  base : Nat := 0
  /-- 0: may write its byte, 1: has written it, 2: has read. -/
  said : Nat := 0
  heard : Bytes := []

def Heard.High (g : Heard) : Prop := ∃ r w, g.pipe = some (r, w) ∧ 2 ≤ r ∧ 2 ≤ w

def Heard.next (g : Heard) (kids : Nat) : Heard := { pipe := g.pipe, file := g.file, base := kids }

/-- `l` are the reads of the workers from `b` to `n`. -/
def Parts (b n : Nat) (l : List ReadEv) : Prop := ∃ L : Nat → List ReadEv, (∀ r, r ∈ l ↔ ∃ i, b ≤ i ∧ i < n ∧ r ∈ L i) ∧ ∀ i, b ≤ i → i < n → D i (L i)

/-- The first process is about to make a call that concerns its workers; `B` holds after it. -/
inductive Call (B : Nat → Heard → Proc → Prop) : Nat → Heard → Proc → Prop
  | pipe {kids g q} : kids = 0 → q.cpu.rax.toNat = 22 → g.pipe = none → Cpu.Writable e q.cpu.mem q.cpu.rdi 8 →
      (∀ bs q', bs.length = 8 → Resumes q q' 0 (Cpu.fill q.cpu.mem q.cpu.rdi bs) → B kids { g with pipe := some (Cpu.le (bs.take 4), Cpu.le (bs.drop 4)) } q') →
      (∀ a bs q', bs.length = 8 → Resumes q q' a (Cpu.fill q.cpu.mem q.cpu.rdi bs) → isError a → B kids g q') → Call B kids g q
  | file {kids g q} : q.cpu.rax.toNat = 319 → g.pipe.isSome → g.file = none →
      (∀ a q', Resumes q q' a q.cpu.mem → isError a → B kids g q') → (∀ q', Resumes q q' 0 q.cpu.mem → B kids { g with file := some 0 } q') →
      (∀ a q', Resumes { q with guards := filed a :: q.guards } q' a q.cpu.mem → a ≠ 0 → ¬ isError a → B kids { g with file := some a.toNat } q') → Call B kids g q
  | fork {kids g q r w} : q.cpu.rax.toNat = 57 → g.pipe = some (r, w) → 2 ≤ r → 2 ≤ w → kids < 126 →
      (∀ q', Resumes q q' 0 q.cpu.mem → Safe img e (Working img e D w kids) { q' with reads := [] }) →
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

variable (K : Nat → Heard → Proc → Prop)

/-- Every worker of the crew has reported. The first process takes over their reads and goes on alone, where `K` is asked of it. -/
structure Back (kids : Nat) (g : Heard) (q : Proc) : Prop where
  all : ∀ i, g.base ≤ i → i < kids → UInt8.ofNat i ∈ g.heard ∨ UInt8.ofNat (i + 128) ∈ g.heard
  low : g.pipe = none ∨ g.High
  next : ∀ l, ((∀ i, g.base ≤ i → i < kids → UInt8.ofNat i ∈ g.heard) → Parts D g.base kids l) → K kids (g.next kids) { q with reads := q.reads ++ l }

/-- What the first process does next, its input read as `l` and `kids` workers started. -/
def Next (l : List ReadEv) (B : Nat → Heard → Proc → Prop) (kids : Nat) (g : Heard) (q : Proc) : Prop :=
  Back D K kids g q ∨ Cpu.fetch img e q.pc = some .syscall ∧ Call img e D B kids g q ∨ Goes img e (Still l fun _ => False).run (B kids g) q

def Boss (l : List ReadEv) (kids : Nat) (g : Heard) (q : Proc) : Prop :=
  ∀ B : Nat → Heard → Proc → Prop, (∀ kids g q, (Still l fun _ => False).run q.killed → Next img e D K l B kids g q → B kids g q) → B kids g q

/-- What is asked of the first process between two crews, with `c` crews to come at most. -/
def Alone : Nat → Nat → Heard → Proc → Prop
  | 0, _, _ => Safe img e R
  | c + 1, kids, g => Safe img e ⟨R, fun q => ∃ D l, Boss img e D (Alone c) l kids g q⟩

def Before : Ends := ⟨R, fun q => ∃ D l, Boss img e D (Alone img e R 2) l 0 {} q⟩

/-- The program is about to call `open` for the file that the command names. If the answer is 0 it goes on, else it ends without reading. -/
structure Opens (args : List Bytes) (q : Proc) : Prop where
  at_ : Cpu.fetch img e q.pc = some .syscall
  rax : q.cpu.rax.toNat = 2
  rsi : q.cpu.rsi = 0x800
  path : ∃ name path, args = [name, path] ∧ Cpu.Has q.cpu.mem q.cpu.rdi (path ++ [0])
  after : ∀ a q', Resumes q q' a q.cpu.mem → if a = 0 then Safe img e (Before img e R) q' else Safe img e (Still [] fun _ => False) q'

/-- What the program does before its first step on the input: nothing if the command has one word, else `close` of descriptor 0, then `open`. -/
inductive Enters (args : List Bytes) (q : Proc) : Prop
  | none : args.length = 1 → Safe img e (Before img e R) q → Enters args q
  | close : Cpu.fetch img e q.pc = some .syscall → q.cpu.rax.toNat = 3 → q.cpu.rdi = 0 →
      (∀ a q', Resumes q q' a q.cpu.mem → Safe img e (Still [] (Opens img e R args)) q') → Enters args q
  | opens : Opens img e R args q → Enters args q

end

variable {img : Bytes} {e : Elf} {R : Run → Prop} {D : Nat → List ReadEv → Prop} {K : Nat → Heard → Proc → Prop} {l : List ReadEv} {kids : Nat} {g : Heard} {q : Proc}

theorem Call.imp {B B' : Nat → Heard → Proc → Prop} (h : ∀ {kids g q}, B kids g q → B' kids g q) (hc : Call img e D B kids g q) : Call img e D B' kids g q := by
  cases hc with
  | pipe h0 h1 h2 h3 h4 h5 => exact .pipe h0 h1 h2 h3 (fun _ _ a b => h (h4 _ _ a b)) fun _ _ _ a b c => h (h5 _ _ _ a b c)
  | file h1 h2 h3 h4 h5 h6 => exact .file h1 h2 h3 (fun _ _ a b => h (h4 _ _ a b)) (fun _ a => h (h5 _ a)) fun _ _ a b c => h (h6 _ _ a b c)
  | fork h1 h2 h3 h4 h5 h6 h7 h8 => exact .fork h1 h2 h3 h4 h5 h6 (fun _ _ a b c => h (h7 _ _ a b c)) fun _ _ a b => h (h8 _ _ a b)
  | wait h1 h2 h3 h4 h5 h6 => exact .wait h1 h2 h3 h4 h5 fun _ _ a => h (h6 _ _ a)
  | say h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .say h1 h2 h3 h4 h5 h6 h7 h8 (fun _ a => h (h9 _ a)) fun _ _ a b => h (h10 _ _ a b)
  | hear h1 h2 h3 h4 h5 h6 h7 => exact .hear h1 h2 h3 h4 h5 (fun _ _ _ a b => h (h6 _ _ _ a b)) fun _ _ _ a b => h (h7 _ _ _ a b)

theorem Next.imp {B B' : Nat → Heard → Proc → Prop} (h : ∀ {kids g q}, B kids g q → B' kids g q) (hc : Next img e D K l B kids g q) : Next img e D K l B' kids g q :=
  Or.imp id (Or.imp (fun hc => ⟨hc.1, hc.2.imp h⟩) (.mono (fun _ => id) (fun _ => id) fun _ => h)) hc

theorem Boss.mk (hk : (Still l fun _ => False).run q.killed) (h : Next img e D K l (Boss img e D K l) kids g q) : Boss img e D K l kids g q := fun B hB =>
  hB _ _ _ hk (h.imp fun h => h B hB)

theorem Boss.ind {B : Nat → Heard → Proc → Prop} (h : Boss img e D K l kids g q)
    (hB : ∀ kids g q, (Still l fun _ => False).run q.killed → Next img e D K l (fun kids g q => (Still l fun _ => False).run q.killed ∧ B kids g q) kids g q → B kids g q) : B kids g q :=
  (h (fun kids g q => (Still l fun _ => False).run q.killed ∧ B kids g q) fun _ _ _ hk h => ⟨hk, hB _ _ _ hk h⟩).2

/-- Between two calls the rules of `Soulgem/Machine/Wp.lean` serve the first process. -/
theorem Boss.of_safe {H : Proc → Prop} (hs : Safe img e (Still l H) q) (h : ∀ q, H q → Boss img e D K l kids g q) : Boss img e D K l kids g q :=
  hs _ fun _ hk h' => h'.elim (h _) fun h' => .mk hk (.inr (.inr (h'.mono (fun _ => id) (fun _ => id) fun _ => id)))

theorem Alone.of_safe (h : Safe img e R q) : ∀ {c}, Alone img e R c kids g q
  | 0 => h
  | _ + 1 => fun S hS => h S fun q hk hg => hS q hk (.inr (hg.resolve_left id))

/-- What worker `i` may do next; `o`: it still owes its byte. -/
def KidGo (img : Bytes) (e : Elf) (D : Nat → List ReadEv → Prop) (w i : Nat) (S : Proc → Bool → Prop) (q : Proc) : Bool → Prop
  | true => Tells img e D w i q ∧ (∀ a q', Resumes q q' a q.cpu.mem → S q' false) ∨ Goes img e (Working img e D w i).run (S · true) q
  | false => Goes img e (Told q.reads).run (fun q' => q'.reads = q.reads ∧ S q' false) q

theorem KidGo.mono {w i : Nat} {S S' : Proc → Bool → Prop} {o : Bool} (h : KidGo img e D w i S q o) (hS : ∀ q o, S q o → S' q o) : KidGo img e D w i S' q o := by
  cases o with
  | true => exact h.imp (fun h => ⟨h.1, fun a q' hq => hS _ _ (h.2 a q' hq)⟩) (.mono (fun _ => id) (fun _ => id) fun _ => hS _ _)
  | false => exact Goes.mono (fun _ => id) (fun _ => id) (fun _ h => ⟨h.1, hS _ _ h.2⟩) h

def KidOk (img : Bytes) (e : Elf) (D : Nat → List ReadEv → Prop) (w i : Nat) (q : Proc) (o : Bool) : Prop :=
  Safe img e (if o = true then Working img e D w i else Told q.reads) q

/-- A worker with `true` still runs. -/
abbrev KidAt := Proc × Bool × Bool

theorem KidOk.ind {w i : Nat} {S : KidAt → Prop} (stop : ∀ q o, S (q, o, false))
    (step : ∀ q o, KidOk img e D w i q o → KidGo img e D w i (fun q o => KidOk img e D w i q o ∧ S (q, o, true)) q o → S (q, o, true)) : ∀ x : KidAt, KidOk img e D w i x.1 x.2.1 → S x := by
  have told : ∀ q, KidOk img e D w i q false → S (q, false, true) := fun q h => by
    generalize hl : q.reads = l
    have h : Safe img e (Told l) q := hl ▸ h
    refine h.ind (S := fun q => q.reads = l → S (q, false, true)) (fun q hk hg hq => ?_) hl
    subst hq
    refine step q false (.mk hk (.inr ((hg.resolve_left id).mono (fun _ => id) (fun _ => id) fun _ h => h.1))) ((hg.resolve_left id).mono (fun _ => id) (fun _ => id) fun q' h => ?_)
    have hr : q'.reads = q.reads := h.1.out.1.1
    exact ⟨hr, by show Safe img e (Told q'.reads) q'; rw [hr]; exact h.1, h.2 hr⟩
  rintro ⟨q, o, l⟩ h
  cases l with
  | false => exact stop q o
  | true =>
    cases o with
    | false => exact told q h
    | true =>
      refine Safe.ind (R := Working img e D w i) (S := fun q => S (q, true, true)) h fun q hk hg => step q true (.mk hk (hg.imp id (.mono (fun _ => id) (fun _ => id) fun _ h => h.1))) (hg.imp (fun ht => ⟨ht, fun a q' hq => ?_⟩) (.mono (fun _ => id) (fun _ => id) fun _ h => h))
      have := ht.after a q' hq
      have hr : q'.reads = q.reads := this.out.1.1
      have : KidOk img e D w i q' false := by show Safe img e (Told q'.reads) q'; rw [hr]; exact this
      exact ⟨this, told q' this⟩

/-- An induction over `n` things at once, each with its own steps `C`. -/
theorem all_kids {α : Type} {Good : Nat → α → Prop} {C : Nat → (α → Prop) → α → Prop} (mono : ∀ {j S S' a}, (∀ a, S a → S' a) → C j S a → C j S' a)
    (ind : ∀ {j} {S : α → Prop}, (∀ a, Good j a → C j (fun a => Good j a ∧ S a) a → S a) → ∀ a, Good j a → S a) :
    ∀ {n : Nat} {Q : (Nat → α) → Prop}, (∀ x, (∀ j < n, Good j (x j)) → (∀ j < n, C j (fun a => Good j a ∧ Q fun i => if i = j then a else x i) (x j)) → Q x) → ∀ x, (∀ j < n, Good j (x j)) → Q x
  | 0, _, h, x, _ => h x nofun nofun
  | n + 1, Q, h, x, hx => by
    refine ind (j := n) (S := fun a => ∀ x, x n = a → (∀ j < n, Good j (x j)) → Q x) (fun a ha hc x hx hj => ?_) _ (hx n (Nat.lt_succ_self n)) x rfl fun j hj => hx j (by omega)
    refine all_kids @mono @ind (Q := fun x => x n = a → Q x) (fun x hj hs hx => h x (fun j h => ?_) fun j h => ?_) x hj hx
    · by_cases e : j = n
      · rw [e, hx]; exact ha
      · exact hj j (by omega)
    · by_cases e : j = n
      · subst e
        rw [hx]
        exact mono (fun a' h => ⟨h.1, h.2 _ (if_pos rfl) fun i hi => by show Good i (if i = j then a' else x i); rw [if_neg (by omega)]; exact hj i hi⟩) hc
      · exact mono (fun a' h => ⟨h.1, h.2 (by show (if n = j then a' else x n) = a; rw [if_neg (Ne.symm e)]; exact hx)⟩) (hs j (by omega))

end Soulgem.X86.One
