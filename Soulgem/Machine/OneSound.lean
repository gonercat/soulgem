import Soulgem.Machine.OneCrew

/-! From the demands of `Soulgem/Machine/OneCrew.lean` to every run of the program. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After Pipe)

/-- `crew l g`: the first process, its input read as `l`, works with a crew. `alone g`: no crew yet, or it has reported. -/
inductive Turn
  | alone (g : Heard)
  | crew (l : List ReadEv) (g : Heard)

/-- The first process, which stands as `q`. `old`: the workers of earlier crews, `past`: how many crews. `on`: it still runs. -/
structure Head where
  D : Nat → List ReadEv → Prop
  turn : Turn := .alone {}
  q : Proc
  kids : Nat := 0
  old : Nat := 0
  past : Nat := 0
  on : Bool := true

/-- `owe`: the workers that have not written. `late`: reads of workers that `q` does not count. -/
structure Ghost extends Head where
  kid : Nat → Proc := fun _ => q
  owe : List Nat := []
  late : List ReadEv := []

/-- The first process may read: one word on the command line, or two, and the file that the second names is open. -/
def Asked (k : Kernel) : Prop := k.args.length = 1 ∨ k.args.length = 2 ∧ k.opened = true

theorem Asked.weak {k : Kernel} (h : Asked k) : k.args.length = 1 ∨ k.opened := h.imp id And.right

def Low (pp : Option Pipe) : Prop := pp = none ∨ ∃ P, pp = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other

/-- What is asked of the first process. -/
def Turn.run (R : Run → Prop) : Turn → Run → Prop
  | .crew l _ => (Still l fun _ => False).run
  | _ => R

/-- How many bytes the first process may have written into the pipe for the present crew. -/
def Turn.said : Turn → Nat
  | .crew _ g => if g.said = 0 then 0 else 1
  | _ => 0

def Marks (f : Option Nat) (q : Proc) : Prop := ∀ a, fileOf q.guards = some a → f = some a.toNat

theorem Marks.knows {f : Option Nat} {q q' : Proc} (h : Marks f q) (hk : Knows q.guards q'.guards) : Marks f q' := fun a ha => h a (hk a ha)

structure Link (g : Heard) (pp : Option Pipe) (f : Option Nat) (G : Ghost) : Prop where
  pipe : g.pipe = pp.map fun P => (P.one, P.other)
  file : g.file = f
  old : g.base = G.old
  left : g.said = 1 → ∃ P, pp = some P ∧ 1 ≤ P.left
  heard : ∀ b ∈ g.heard, ∃ P, pp = some P ∧ b ∈ P.given
  reads : ∀ r, r ∈ G.late ↔ ∃ j, g.base ≤ j ∧ j < G.kids ∧ r ∈ (G.kid j).reads

structure Rests (g : Heard) (pp : Option Pipe) (f : Option Nat) (G : Ghost) : Prop where
  owe : G.owe = []
  late : G.late = []
  low : Low pp
  next : g = { pipe := pp.map fun P => (P.one, P.other), file := f, base := G.kids }

def Turned (pp : Option Pipe) (f : Option Nat) (G : Ghost) : Prop :=
  match G.turn with
  | .alone g => Rests g pp f G
  | .crew _ g => Link g pp f G

/-- A byte in the pipe. -/
def Byte (G : Ghost) (b : UInt8) : Prop :=
  b.toNat = 255 ∨ b.toNat = 254 ∨ (128 ≤ b.toNat ∧ b.toNat - 128 < G.kids ∧ b.toNat - 128 ∉ G.owe) ∨ b.toNat < G.kids ∧ b.toNat ∉ G.owe ∧ (G.old ≤ b.toNat → G.D b.toNat (G.kid b.toNat).reads)

structure Inv (img : Bytes) (e : Elf) (R : Run → Prop) (k : Kernel) (G : Ghost) : Prop where
  input : Asked k
  len : k.procs.length = G.kids + 1
  few : G.kids ≤ 126 ∧ G.past ≤ 3 ∧ G.old ≤ G.kids
  known : ∀ j < G.kids, Marks k.file (G.kid j)
  older : ∀ j ∈ G.owe, G.old ≤ j
  owe : ∀ j ∈ G.owe, j < G.kids
  pipe : G.kids = 0 ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other
  on : ∀ p, k.Runs 0 p → G.on = true
  kid : ∀ j p, k.Runs (j + 1) p → As p (G.kid j)
  ok : ∀ j < G.kids, ∀ P, k.pipe = some P → KidOk img e G.D P.other j (G.kid j) (decide (j ∈ G.owe))
  given : ∀ P, k.pipe = some P → P.given.length + G.owe.length ≤ G.kids + (G.past + G.turn.said) ∧ ∀ b ∈ P.given, Byte G b
  first : ∀ p, k.Runs 0 p → As p G.q ∧ k.reads = G.q.reads ++ G.late ∧ k.reported = G.q.reported ∧ (k.failed = true → torn ∈ G.q.guards) ∧ Marks k.file G.q
  good : ∃ x, G.turn.run R x ∧ k.run = ⟨x.reads ++ G.late, x.reported, x.exit⟩
  turn : Turned k.pipe k.file G

variable {img : Bytes} {e : Elf} {R : Run → Prop} {D : Nat → List ReadEv → Prop} {k k' : Kernel} {i j : Nat} {p p' : Cpu.Proc} {q q' : Proc} {a : After} {G : Ghost} {l : List ReadEv}

theorem Low.ends (h : Low k.pipe) {fd : Nat} (hf : fd < 2) : (k.ends fd).isNone := by
  unfold Kernel.ends
  rcases h with h | ⟨P, h, h1, h2⟩
  · rw [h]; rfl
  · rw [h, Option.filter_some, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]; rfl

theorem Low.free (h : Low k.pipe) : (k.ends 0).isNone ∧ (k.ends 1).isNone := ⟨h.ends (by decide), h.ends (by decide)⟩

theorem still_mute : Mute (Still l fun _ => False).run := fun _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm⟩

theorem run_of (h : k.procs[0]? = some p) : k.run = ⟨k.reads, k.reported, p.ended.getD .killed⟩ := by
  unfold Kernel.run; rw [h]; rfl

theorem runs_set {ps : List Cpu.Proc} (hp : ps = k.procs.set i p') (h : ps[j]? = some p ∧ p.ended = none) : (j = i ∧ p = p') ∨ (j ≠ i ∧ k.Runs j p) := by
  subst hp
  rw [List.getElem?_set] at h
  split at h
  · next hj =>
    split at h
    · exact .inl ⟨hj.symm, (Option.some.inj h.1).symm⟩
    · exact nomatch h.1
  · next hj => exact .inr ⟨fun x => hj x.symm, h⟩

theorem Kernel.ends_pipe {fd : Nat} {P : Pipe} (h : k.ends fd = some P) : k.pipe = some P := (Option.filter_eq_some_iff.1 h).1

theorem ends_of {P : Pipe} (h : k.pipe = some P) : k.ends P.one = some P ∧ k.ends P.other = some P := by
  constructor <;> unfold Kernel.ends <;> rw [h, Option.filter_some, ite_eq_left (by simp)]

/-- The pipe after a step of worker `j`, which now stands as `q'`: as before, or with its one byte. -/
def Wrote (G : Ghost) (j : Nat) (q' : Proc) (pp pp' : Option Pipe) (owe : List Nat) : Prop :=
  pp' = pp ∧ owe = G.owe ∨ ∃ P P', pp = some P ∧ pp' = some P' ∧ P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left ∧ j ∈ G.owe ∧ owe = G.owe.filter (· ≠ j) ∧
    (P'.given = P.given ∨ ∃ b : UInt8, P'.given = P.given ++ [b] ∧ (b.toNat = 254 ∨ b.toNat = j + 128 ∨ b.toNat = j ∧ G.D j q'.reads))

/-- A step of worker `j` that reads `new`. -/
theorem Inv.moved (h : Inv img e R k G) (hj : j < G.kids) {pp : Option Pipe} {owe : List Nat} {new : List ReadEv}
    (hw : Wrote G j q' k.pipe pp owe) (hm : Marks k.file q') (hr : q'.reads = (G.kid j).reads ++ new) (hn : j ∉ G.owe → new = [])
    (hk : p'.ended = none → As p' q') (hok : ∀ P, k.pipe = some P → KidOk img e G.D P.other j q' (decide (j ∈ owe))) :
    Inv img e R { k with procs := k.procs.set (j + 1) p', reads := k.reads ++ new, pipe := pp } { G with kid := fun i => if i = j then q' else G.kid i, owe, late := G.late ++ new } := by
  have ho : ∀ i, i ∈ owe → i ∈ G.owe := fun i hi => by
    rcases hw with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
    · exact hi
    · exact (List.mem_filter.1 hi).1
  have ho' : ∀ i, i ≠ j → i ∈ G.owe → i ∈ owe := fun i hij hi => by
    rcases hw with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
    · exact hi
    · exact List.mem_filter.2 ⟨hi, by simpa using hij⟩
  have pipes : ∀ P', pp = some P' → ∃ P, k.pipe = some P ∧ P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left := fun P' hP => by
    rcases hw with ⟨rfl, -⟩ | ⟨P, _, h1, h2, h3, h4, h5, -⟩
    · exact ⟨P', hP, rfl, rfl, Nat.le_refl _⟩
    · cases hP.symm.trans h2; exact ⟨P, h1, h3, h4, h5⟩
  have pipes' : ∀ P, k.pipe = some P → ∃ P', pp = some P' ∧ P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left ∧ P.given ⊆ P'.given := fun P hP => by
    rcases hw with ⟨rfl, -⟩ | ⟨_, P', h1, h2, h3, h4, h5, -, -, h6⟩
    · exact ⟨P, hP, rfl, rfl, Nat.le_refl _, List.Subset.refl _⟩
    · cases hP.symm.trans h1
      exact ⟨P', h2, h3, h4, h5, by rcases h6 with h6 | ⟨_, h6, -⟩ <;> rw [h6] <;> first | exact List.Subset.refl _ | exact List.subset_append_left ..⟩
  have low : Low k.pipe → Low pp := fun h => h.elim
    (fun h => .inl (hw.elim (fun h' => h'.1.trans h) fun ⟨_, _, h', _⟩ => nomatch h.symm.trans h'))
    fun ⟨P, h1, h2, h3⟩ => let ⟨P', h4, h5, h6, _⟩ := pipes' P h1; .inr ⟨P', h4, h5 ▸ h2, h6 ▸ h3⟩
  have map : (k.pipe.map fun P => (P.one, P.other)) = pp.map fun P => (P.one, P.other) := by
    cases hP : k.pipe with
    | none => cases hP' : pp with
      | none => rfl
      | some P' => obtain ⟨P, x, -⟩ := pipes P' hP'; cases hP.symm.trans x
    | some P => obtain ⟨P', a1, a2, a3, -⟩ := pipes' P hP; rw [a1]; simp only [Option.map_some, a2, a3]
  have head : (k.procs.set (j + 1) p')[0]? = k.procs[0]? := by rw [List.getElem?_set, ite_eq_right (by omega)]
  have reads : ∀ i, (if i = j then q' else G.kid i).reads = (G.kid i).reads ++ if i = j then new else [] := fun i => by split <;> next h => simp [h, hr]
  refine ⟨h.input, by rw [List.length_set]; exact h.len, h.few, fun i hi => ?_, fun i hi => h.older i (ho i hi), fun i hi => h.owe i (ho i hi), ?_, fun p hp => h.on p ⟨head ▸ hp.1, hp.2⟩, fun i p h1 => ?_, fun i hi P' h2 => ?_, fun P' hP' => ?_, fun p hp => ?_, ?_, ?_⟩
  · dsimp only; split
    · exact hm
    · exact h.known i hi
  · exact h.pipe.imp id fun ⟨P, h1, h2, h3⟩ => let ⟨P', h4, h5, h6, _⟩ := pipes' P h1; ⟨P', h4, h5 ▸ h2, h6 ▸ h3⟩
  · dsimp only
    rcases runs_set rfl h1 with ⟨h3, rfl⟩ | ⟨h3, h4⟩
    · obtain rfl : i = j := by omega
      rw [ite_eq_left rfl]; exact hk h1.2
    · rw [ite_eq_right (by omega)]; exact h.kid i p h4
  · obtain ⟨P, a1, -, a2, -⟩ := pipes P' h2
    rw [a2]
    dsimp only
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact hok P a1
    · rw [ite_eq_right hij, show decide (i ∈ owe) = decide (i ∈ G.owe) from decide_eq_decide.2 ⟨ho i, ho' i hij⟩]
      exact h.ok i hi P a1
  · have old : ∀ P, k.pipe = some P → ∀ b ∈ P.given, Byte { G with kid := fun i => if i = j then q' else G.kid i, owe, late := G.late ++ new } b :=
      fun P hP b hb => ((h.given P hP).2 b hb).imp id (.imp id (.imp (fun ⟨h0, h1, h2⟩ => ⟨h0, h1, fun x => h2 (ho _ x)⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, fun x => h2 (ho _ x), fun h0 => by
        replace h3 := h3 h0
        show G.D _ (if b.toNat = j then q' else G.kid b.toNat).reads; rw [reads]; split
        · next hbj => rw [hn (hbj ▸ h2), List.append_nil]; exact h3
        · rw [List.append_nil]; exact h3⟩))
    rcases hw with ⟨rfl, rfl⟩ | ⟨P, P'', a1, a2, -, -, -, a6, rfl, a8⟩
    · exact ⟨(h.given P' hP').1, old P' hP'⟩
    · cases hP'.symm.trans a2
      have hl : (G.owe.filter (· ≠ j)).length < G.owe.length := List.length_filter_lt_length_iff_exists.2 ⟨j, a6, by simp⟩
      have := (h.given P a1).1
      rcases a8 with a8 | ⟨b, a8, a9⟩ <;> rw [a8]
      · exact ⟨by dsimp only; omega, old P a1⟩
      · refine ⟨by rw [List.length_append, List.length_singleton]; dsimp only; omega, fun c hc => ?_⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact old P a1 c hc
        · obtain rfl := List.mem_singleton.1 hc
          exact .inr (a9.imp id (.imp (fun h1 => by rw [h1, Nat.add_sub_cancel]; exact ⟨Nat.le_add_left .., hj, by simp⟩)
            fun ⟨h1, h2⟩ => by rw [h1]; exact ⟨hj, by simp, fun _ => by dsimp only; rw [ite_eq_left rfl]; exact h2⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h.first p ⟨head ▸ hp.1, hp.2⟩
    exact ⟨h1, by dsimp only; rw [h2, List.append_assoc], h3, h4⟩
  · obtain ⟨x, h1, h2⟩ := h.good
    obtain ⟨p₀, hp⟩ : ∃ p, k.procs[0]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [h.len]; omega)⟩
    rw [run_of hp] at h2
    injection h2 with b1 b2 b3
    exact ⟨x, h1, by rw [run_of (head.trans hp)]; dsimp only; rw [b1, b2, b3, List.append_assoc]⟩
  · have h3 := h.turn
    unfold Turned at h3 ⊢
    dsimp only
    split at h3
    · next ht =>
      obtain rfl := hn (by rw [h3.owe]; exact nofun)
      refine ⟨List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_, by rw [h3.late]; rfl, low h3.low, h3.next.trans (by rw [map])⟩
      have := ho i hi; rw [h3.owe] at this; cases this
    next g ht =>
    refine ⟨h3.pipe.trans map, h3.file, h3.old, fun hs => ?_, fun b hb => ?_, fun r => ?_⟩
    · obtain ⟨P, hP, h4⟩ := h3.left hs
      obtain ⟨P', a1, -, -, a4, -⟩ := pipes' P hP
      exact ⟨P', a1, Nat.le_trans h4 a4⟩
    · obtain ⟨P, hP, h4⟩ := h3.heard b hb
      obtain ⟨P', a1, -, -, -, a5⟩ := pipes' P hP
      exact ⟨P', a1, a5 h4⟩
    · simp only [List.mem_append, h3.reads, reads]
      constructor
      · rintro (⟨i, h0, h1, h2⟩ | h1)
        · exact ⟨i, h0, h1, .inl h2⟩
        · refine ⟨j, ?_, hj, .inr (by rw [ite_eq_left rfl]; exact h1)⟩
          exact Classical.byContradiction fun hb => by
            rw [hn fun ho => hb (h3.old ▸ h.older j ho)] at h1; cases h1
      · rintro ⟨i, h0, h1, h2 | h2⟩
        · exact .inl ⟨i, h0, h1, h2⟩
        · split at h2
          · exact .inr h2
          · cases h2

theorem resumes_as (hq : As p q) {s : Cpu.State} {x : Cpu.Word} {m : Cpu.Mem} (h : Cpu.Returns q.cpu s x m) : ∃ q', Resumes q q' x m ∧ As { p with cpu := s } q' :=
  ⟨_, ⟨s, h, rfl⟩, ⟨rfl, hq.guards⟩⟩

theorem prefix_one {m : Cpu.Mem} {a : Cpu.Word} {b : UInt8} {bs : Bytes} (h : Cpu.Has m a [b]) (h' : Cpu.Has m a bs) (hl : bs.length ≤ 1) : bs = [] ∨ bs = [b] := by
  match bs, hl with
  | [], _ => exact .inl rfl
  | [c], _ => exact .inr (congrArg (fun x => [x]) (Option.some.inj ((h' 0 Nat.one_pos).symm.trans (h 0 Nat.one_pos))))

/-- What a `write` of one byte to the pipe does. -/
theorem write_one {b : UInt8} {P : Pipe} (hP : k.pipe = some P) (h2 : 2 ≤ P.other) (hq : As p q) (h1 : q.cpu.rax.toNat = 1) (h3 : q.cpu.rdi.toNat = P.other)
    (h4 : q.cpu.rdx.toNat = 1) (hb : Cpu.Has q.cpu.mem q.cpu.rsi [b]) (h : Cpu.Calls e k i p a) :
    ∃ s x P' q', a = .on { p with cpu := s } { k with pipe := some P' } ∧ As { p with cpu := s } q' ∧ Resumes q q' x q.cpu.mem ∧ P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left ∧
      (x = 1 ∧ 1 ≤ P'.left ∨ x = 0 ∨ isError x) ∧ (P'.given = P.given ∨ P'.given = P.given ++ [b]) := by
  unfold Cpu.Calls at h
  dsimp only at h
  rw [hq.cpu] at h
  simp only [h1, h3] at h
  rw [ite_eq_right fun hx => by have := congrArg BitVec.toNat hx; rw [h3] at this; change P.other = 1 at this; omega, (ends_of hP).2] at h
  dsimp only at h
  unfold Cpu.WritePipe at h
  rw [hq.cpu] at h
  dsimp only at h
  rw [ite_eq_left ⟨by omega, by omega, fun i hi => by have hi : i < [b].length := Nat.lt_of_lt_of_eq hi h4; rw [hb i hi, List.getElem?_eq_getElem hi]; rfl⟩] at h
  obtain ⟨bs, x, s, a1, a2, hs, h⟩ := h
  obtain ⟨q', r1, r2⟩ := resumes_as (m := q.cpu.mem) hq hs
  have hbs : P.given ++ bs = P.given ∨ P.given ++ bs = P.given ++ [b] := (prefix_one hb a1 (h4 ▸ a2)).imp (fun h => by rw [h, List.append_nil]) fun h => by rw [h]
  rcases h with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
  · refine ⟨s, x, _, q', rfl, r2, r1, rfl, rfl, Nat.le_add_right _ _, ?_, hbs⟩
    rcases prefix_one hb a1 (h4 ▸ a2) with rfl | rfl
    · exact .inr (.inl hx)
    · exact .inl ⟨hx, Nat.le_add_left _ _⟩
  · exact ⟨s, x, _, q', rfl, r2, r1, rfl, rfl, Nat.le_refl _, .inr (.inr hx), hbs⟩

theorem calls_of (hq : As p q) (hf : Cpu.fetch img e q.pc = some .syscall) (h : Cpu.Acts img e k i p a) : Cpu.Calls e k i p a := by
  have hf : Cpu.fetch img e p.cpu.pc = some .syscall := by rw [hq.cpu]; exact hf
  cases h with
  | call _ h => exact h
  | lost h | next h | fault h => rw [hf] at h; cases h

theorem _root_.Soulgem.X86.Then.quieted {S : Proc → Prop} {R : Run → Prop} (h : Then R S k (j + 1) p q a) : (∃ x, a = .stop x k) ∨
    ∃ p' q' new, a = .on p' { k with reads := k.reads ++ new } ∧ As p' q' ∧ q'.reads = q.reads ++ new ∧ p'.ended = p.ended ∧ Knows q.guards q'.guards ∧ S q' := by
  cases h with
  | on h1 h2 h3 h4 h5 h6 _ hm h7 =>
    obtain ⟨rfl, rfl⟩ := h5 (Nat.succ_ne_zero j)
    exact .inr ⟨_, _, _, by rw [List.append_nil], h1, h3, h2, hm, h7⟩
  | stop => exact .inl ⟨_, rfl⟩
  | left h => exact absurd h (Nat.succ_ne_zero j)

def feet (pp : Option Pipe) : Option (Nat × Nat) := pp.map fun P => (P.one, P.other)

theorem feet_of {pp pp' : Option Pipe} (h : feet pp' = feet pp) {P' : Pipe} (hP : pp' = some P') : ∃ P, pp = some P ∧ P.one = P'.one ∧ P.other = P'.other := by
  subst hP
  cases pp with
  | none => cases h
  | some P => obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨P, rfl, h1.symm, h2.symm⟩

/-- A step of the first process. -/
theorem Inv.near (h : Inv img e R k G) {pp : Option Pipe} {file : Option Nat} {t : Turn} {on : Bool} {reads : List ReadEv} {reported : Bytes} {failed : Bool} (hp : G.kids = 0 ∨ feet pp = feet k.pipe) (hk : ∀ a, k.file = some a → file = some a)
    (hg : ∀ P, pp = some P → P.given.length + G.owe.length ≤ G.kids + (G.past + t.said) ∧ ∀ b ∈ P.given, Byte G b) (ho : p'.ended = none → on = true)
    (hf : p'.ended = none → As p' q' ∧ reads = q'.reads ++ G.late ∧ reported = q'.reported ∧ (failed = true → torn ∈ q'.guards) ∧ Marks file q')
    (good : ∃ x, t.run R x ∧ (⟨reads, reported, p'.ended.getD .killed⟩ : Run) = ⟨x.reads ++ G.late, x.reported, x.exit⟩) (ht : Turned pp file { G with q := q', turn := t, on }) :
    Inv img e R { k with procs := k.procs.set 0 p', pipe := pp, file, reads, reported, failed } { G with q := q', turn := t, on } := by
  have h0 : (k.procs.set 0 p')[0]? = some p' := by rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (by rw [h.len]; omega)]
  refine ⟨h.input, by rw [List.length_set]; exact h.len, h.few, fun j hj a ha => hk _ (h.known j hj a ha), h.older, h.owe, ?_, fun p hp => ?_, fun j p h1 => ?_, fun j hj P' h2 => ?_, hg, fun p hp => ?_, by rw [run_of h0]; exact good, ht⟩
  · rcases h.pipe with h1 | ⟨P, h1, h2, h3⟩
    · exact .inl h1
    · refine hp.imp id fun hp => ?_
      obtain ⟨P', h4, h5, h6⟩ := feet_of hp.symm h1
      exact ⟨P', h4, h5 ▸ h2, h6 ▸ h3⟩
  · cases h0.symm.trans hp.1; exact ho hp.2
  · rcases runs_set rfl h1 with ⟨h3, -⟩ | ⟨-, h4⟩
    · exact absurd h3 (Nat.succ_ne_zero j)
    · exact h.kid j p h4
  · have hj : j < G.kids := hj
    obtain ⟨P, h5, -, h6⟩ := feet_of (hp.resolve_left (by omega)) h2
    exact h6 ▸ h.ok j hj P h5
  · cases h0.symm.trans hp.1; exact hf hp.2

theorem Inv.out (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Inv img e R k G) : R k.run := by
  obtain ⟨x, h1, h2⟩ := h.good
  have ht := h.turn
  rw [h2]
  unfold Turned at ht
  split at ht
  · next e => rw [e] at h1; rw [ht.late, List.append_nil]; exact h1
  · next e => rw [e] at h1; rw [h1.2.1]; exact hR _ _ h1.2.2

theorem Inv.low (h : Inv img e R k G) (hj : j < G.kids) : Low k.pipe := .inr (h.pipe.resolve_left (by omega))

/-- How worker `j` stands. -/
noncomputable def stand (k : Kernel) (G : Ghost) (j : Nat) : KidAt := open scoped Classical in (G.kid j, decide (j ∈ G.owe), decide (∃ p, k.Runs (j + 1) p))

theorem Inv.lt (h : Inv img e R k G) (hr : k.Runs (j + 1) p) : j < G.kids := by have := (List.getElem?_eq_some_iff.1 hr.1).1; have := h.len; omega

theorem Inv.full {fd : Nat} {P : Pipe} (h : Inv img e R k G) (hP : k.ends fd = some P) : ¬ 4096 < P.given.length + 1 := by
  have := (h.given P (Kernel.ends_pipe hP)).1; have := h.few.1; have := h.few.2.1
  have : G.turn.said ≤ 1 := by unfold Turn.said; split <;> (try split) <;> omega
  omega

theorem Inv.kid_free (h : Inv img e R k G) (hr : k.Runs (j + 1) p) {w : Nat} {S : Proc → Bool → Prop} {o : Bool} (go : KidGo img e G.D w j S (G.kid j) o) : ¬ Cpu.Waits img e k (j + 1) p := by
  have hq := h.kid j p hr
  have free := And.intro h.input.weak (h.low (h.lt hr)).free
  cases o with
  | false => exact (go k (j + 1) p ⟨hq, fun _ _ h => h.2, .inr free, nofun, h.known j (h.lt hr)⟩).1
  | true =>
    rcases go with ⟨ht, -⟩ | go
    · rintro ⟨-, hw⟩
      rw [hq.cpu] at hw
      simp only [ht.rax, ht.rdx] at hw
      obtain ⟨_, h1, h2⟩ := hw
      exact h.full h1 h2
    · exact (go k (j + 1) p ⟨hq, fun _ _ h => h, .inr free, nofun, h.known j (h.lt hr)⟩).1

theorem Inv.kid_step (h : Inv img e R k G) (hr : k.Runs (j + 1) p) {P : Pipe} (hP : k.pipe = some P) {S : Proc → Bool → Prop}
    (go : KidGo img e G.D P.other j (fun q o => KidOk img e G.D P.other j q o ∧ S q o) (G.kid j) (decide (j ∈ G.owe))) (ha : Cpu.Acts img e k (j + 1) p a ∨ a = .stop .killed k) :
    ∃ k' G', a.moment k (j + 1) p = .live k' ∧ Inv img e R k' G' ∧ G'.toHead = G.toHead ∧ (∃ P', k'.pipe = some P' ∧ P'.other = P.other) ∧ (∀ i, i ≠ j → stand k' G' i = stand k G i) ∧
      (stand k' G' j = (G.kid j, decide (j ∈ G.owe), false) ∨ ∃ q o, stand k' G' j = (q, o, true) ∧ S q o) := by
  have hj := h.lt hr
  have hq := h.kid j p hr
  have low := h.low hj
  have hl : j + 1 < k.procs.length := by rw [h.len]; omega
  have others : ∀ {p' q' owe late} {k' : Kernel}, k'.procs = k.procs.set (j + 1) p' → (∀ i, i ≠ j → (i ∈ owe ↔ i ∈ G.owe)) → ∀ i, i ≠ j →
      stand k' { G with kid := fun i => if i = j then q' else G.kid i, owe, late } i = stand k G i := fun {p' q' owe late k'} hk ho i hi => by
    show ((if i = j then q' else G.kid i), _, _) = (G.kid i, _, _)
    rw [ite_eq_right hi]
    refine congrArg _ (congr (congrArg _ (decide_eq_decide.2 (ho i hi))) (decide_eq_decide.2 ?_))
    simp only [Kernel.Runs, hk, List.getElem?_set, show ¬ j = i from fun h => hi h.symm, Nat.add_right_cancel_iff, if_false]
  have self : ∀ {p' q' owe late} {k' : Kernel}, k'.procs = k.procs.set (j + 1) p' → stand k' { G with kid := fun i => if i = j then q' else G.kid i, owe, late } j = (q', decide (j ∈ owe), decide (p'.ended = none)) := fun {p' q' owe late k'} hk => by
    have hs : k'.procs[j + 1]? = some p' := by rw [hk, List.getElem?_set, ite_eq_left rfl, ite_eq_left hl]
    show ((if j = j then q' else G.kid j), _, _) = _
    rw [ite_eq_left rfl]
    exact congrArg _ (congrArg _ (decide_eq_decide.2 ⟨fun ⟨_, h1, h2⟩ => Option.some.inj (hs.symm.trans h1) ▸ h2, fun h => ⟨_, hs, h⟩⟩))
  have stop : ∀ x, ∃ k' G', After.moment k (j + 1) p (.stop x k) = .live k' ∧ Inv img e R k' G' ∧ G'.toHead = G.toHead ∧ (∃ P', k'.pipe = some P' ∧ P'.other = P.other) ∧ (∀ i, i ≠ j → stand k' G' i = stand k G i) ∧
      (stand k' G' j = (G.kid j, decide (j ∈ G.owe), false) ∨ ∃ q o, stand k' G' j = (q, o, true) ∧ S q o) := fun x => by
    have := h.moved (p' := { p with ended := some x }) (q' := G.kid j) (new := []) hj (.inl ⟨rfl, rfl⟩) (h.known j hj) (List.append_nil _).symm (fun _ => rfl) nofun (h.ok j hj)
    rw [List.append_nil] at this
    exact ⟨_, _, rfl, this, rfl, ⟨P, hP, rfl⟩, others rfl fun _ _ => Iff.rfl, .inl ((self rfl).trans (by simp))⟩
  rcases ha with ha | rfl
  case inr => exact stop _
  by_cases ho : j ∈ G.owe
  · rw [show decide (j ∈ G.owe) = true from decide_eq_true ho] at go
    rcases go with ⟨ht, after⟩ | hg
    · obtain ⟨b, hb, hd⟩ := ht.byte
      obtain ⟨P₀, hP₀, _, h2⟩ := h.pipe.resolve_left (by omega)
      cases hP.symm.trans hP₀
      obtain ⟨s, x, P', q', rfl, c1, ⟨s', c2, rfl⟩, c3, c4, c5, -, c7⟩ := write_one hP h2 hq ht.rax ht.rdi ht.rdx hb (calls_of hq ht.at_ ha)
      have hn : decide (j ∈ G.owe.filter (· ≠ j)) = false := by simp
      obtain ⟨ok, hs⟩ := after x _ ⟨s', c2, rfl⟩
      have := h.moved (p' := { p with cpu := s }) (q' := { G.kid j with cpu := s' }) (new := []) (pp := some P') hj
        (.inr ⟨P, P', hP, rfl, c3, c4, c5, ho, rfl, c7.imp id fun h => ⟨b, h, hd.imp (fun h => by rw [h]; rfl) id⟩⟩) (h.known j hj) (List.append_nil _).symm (fun _ => rfl) (fun _ => c1)
        fun P₁ hP₁ => by cases hP.symm.trans hP₁; rw [hn]; exact ok
      rw [List.append_nil] at this
      exact ⟨_, _, rfl, this, rfl, ⟨P', rfl, c4⟩, others rfl fun i hi => by simp [hi], .inr ⟨_, false, (self rfl).trans (by rw [hn, decide_eq_true hr.2]), hs⟩⟩
    · rcases ((hg k (j + 1) p ⟨hq, fun _ _ h => h, .inr ⟨h.input.weak, low.free⟩, nofun, h.known j hj⟩).2 a ha).quieted with ⟨x, rfl⟩ | ⟨p', q', new, rfl, c1, c2, c4, cm, c3⟩
      · exact stop x
      · exact ⟨_, _, rfl, h.moved (q' := q') hj (.inl ⟨rfl, rfl⟩) ((h.known j hj).knows cm) c2 (absurd ho) (fun _ => c1) fun P₁ hP₁ => by cases hP.symm.trans hP₁; rw [decide_eq_true ho]; exact c3.1,
          rfl, ⟨P, hP, rfl⟩, others rfl fun _ _ => Iff.rfl, .inr ⟨q', true, (self rfl).trans (by rw [decide_eq_true ho, decide_eq_true (c4.trans hr.2)]), c3.2⟩⟩
  · have hn := decide_eq_false ho
    rw [hn] at go
    rcases ((go k (j + 1) p ⟨hq, fun _ _ h => h.2, .inr ⟨h.input.weak, low.free⟩, nofun, h.known j hj⟩).2 a ha).quieted with ⟨x, rfl⟩ | ⟨p', q', new, rfl, c1, c2, c4, cm, c5, c3⟩
    · exact stop x
    · obtain rfl : new = [] := by rw [c5] at c2; simpa using c2
      exact ⟨_, _, rfl, h.moved (q' := q') hj (.inl ⟨rfl, rfl⟩) ((h.known j hj).knows cm) c2 (fun _ => rfl) (fun _ => c1) fun P₁ hP₁ => by cases hP.symm.trans hP₁; rw [hn]; exact c3.1,
        rfl, ⟨P, hP, rfl⟩, others rfl fun _ _ => Iff.rfl, .inr ⟨q', false, (self rfl).trans (by rw [hn, decide_eq_true (c4.trans hr.2)]), c3.2⟩⟩

/-- What the first process may do next; `S` holds after it. -/
def HeadGo (img : Bytes) (e : Elf) (R : Run → Prop) (S : Turn → Nat → Proc → Prop) (G : Head) : Prop :=
  match G.turn with
  | .crew l g => Cpu.fetch img e G.q.pc = some .syscall ∧ Call img e G.D (fun kids g q => S (.crew l g) kids q) G.kids g G.q ∨ Goes img e (Still l fun _ => False).run (S (.crew l g) G.kids) G.q
  | t => Goes img e R (S t G.kids) G.q

theorem Turned.same {pp : Option Pipe} {f : Option Nat} {on : Bool} (h : Turned pp f G) : Turned pp f { G with q, on } := by
  obtain ⟨⟨D, t, q, kids, old, past, on⟩, kid, owe, late⟩ := G
  cases t with
  | crew l g => exact ⟨h.pipe, h.file, h.old, h.left, h.heard, h.reads⟩
  | alone g => exact ⟨h.owe, h.late, h.low, h.next⟩

theorem Inv.sees (h : Inv img e R k G) (hr : k.Runs 0 p) (hc : ∀ l g, G.turn ≠ .crew l g) : Sees R k 0 p G.q := by
  obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
  refine ⟨hq, fun h => absurd rfl h, .inr ?_, fun _ => a3.1, a3.2⟩
  have ht := h.turn
  unfold Turned at ht
  split at ht
  · exact ⟨h.input.weak, ht.low.free⟩
  · next g e => exact absurd e (hc _ _)

theorem Inv.sees_still (h : Inv img e R k G) (hr : k.Runs 0 p) : Sees (Still l fun _ => False).run k 0 p G.q := by
  obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
  exact ⟨hq, fun h => absurd rfl h, .inl still_mute, fun _ => a3.1, a3.2⟩

theorem Inv.head_free (h : Inv img e R k G) (hr : k.Runs 0 p) {S : Turn → Nat → Proc → Prop} (go : HeadGo img e R S G.toHead) (none : ∀ j p, ¬ k.Runs (j + 1) p) : ¬ Cpu.Waits img e k 0 p := by
  unfold HeadGo at go
  have hq := (h.first p hr).1
  split at go
  · next l g ht =>
    rcases go with ⟨-, h3⟩ | go
    · have h4 : Link g k.pipe k.file G := by have := h.turn; unfold Turned at this; rw [ht] at this; exact this
      rintro ⟨-, hw⟩
      rw [hq.cpu] at hw
      cases h3 with
      | pipe _ b1 | fork b1 | file b1 => simp only [b1] at hw
      | wait b1 =>
        simp only [b1] at hw
        obtain ⟨j, p', h2, h3⟩ := hw
        cases j with
        | zero => exact h2 rfl
        | succ j => exact none j p' h3
      | say b1 _ _ _ b5 =>
        simp only [b1, b5] at hw
        obtain ⟨_, h1, h2⟩ := hw
        exact h.full h1 h2
      | hear b1 _ _ b4 =>
        simp only [b1] at hw
        obtain ⟨P, h1, h2⟩ := hw
        obtain ⟨P', h3, h5⟩ := h4.left b4
        cases (Kernel.ends_pipe h1).symm.trans h3
        omega
    · exact (go k 0 p (h.sees_still hr)).1
  · next hc => exact (go k 0 p (h.sees hr hc)).1

theorem Inv.head_step (h : Inv img e R k G) (hr : k.Runs 0 p) {S : Turn → Nat → Proc → Prop} (hS : ∀ t kids q, S t kids q → t.run R q.killed) (hk : G.turn.run R G.q.killed)
    (go : HeadGo img e R S G.toHead) (ha : Cpu.Acts img e k 0 p a ∨ a = .stop .killed k) :
    ∃ k', a.moment k 0 p = .live k' ∧ ∃ G', Inv img e R k' G' ∧ (G'.D = G.D ∧ G'.past = G.past) ∧ (G'.on = false ∨ S G'.turn G'.kids G'.q) := by
  obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
  have stop : ∀ {x out}, G.turn.run R ⟨G.q.reads, out, x⟩ → Inv img e R { k with procs := k.procs.set 0 { p with ended := some x }, reported := out } { G with on := false } := fun {x out} hx =>
    h.near (t := G.turn) (q' := G.q) (.inr rfl) (fun _ => id) h.given nofun nofun ⟨_, hx, by rw [a1]; rfl⟩ h.turn.same
  rcases ha with ha | rfl
  case inr => exact ⟨_, rfl, { G with on := false }, by have := stop hk; rwa [← a2] at this, ⟨rfl, rfl⟩, .inl rfl⟩
  have plain : ∀ {R' : Run → Prop}, R' = G.turn.run R → Goes img e R' (S G.turn G.kids) G.q → Sees R' k 0 p G.q → Mute R' ∨ G.late = [] → ∃ k', a.moment k 0 p = .live k' ∧ ∃ G', Inv img e R k' G' ∧ (G'.D = G.D ∧ G'.past = G.past) ∧ (G'.on = false ∨ S G'.turn G'.kids G'.q) := fun {R'} hR' hg hs h2 => by
    subst hR'
    cases (hg k 0 p hs).2 a ha with
    | stop hx => exact ⟨_, rfl, { G with on := false }, by have := stop hx; rwa [← a2] at this, ⟨rfl, rfl⟩, .inl rfl⟩
    | left _ hx => exact ⟨_, rfl, _, stop hx, ⟨rfl, rfl⟩, .inl rfl⟩
    | @on p' q' new out f c1 c2 c3 c4 c5 c6 _ cm c7 =>
      have d1 := hS _ _ _ c7
      have none : new = [] ∨ G.late = [] := h2.imp (fun h2 => List.append_cancel_left (c3.symm.trans ((h2 _ _ d1 hk).1.trans (List.append_nil _).symm))) id
      have hn : k.reads ++ new = q'.reads ++ G.late := by rw [a1, c3]; rcases none with h | h <;> simp [h]
      exact ⟨_, rfl, _, h.near (t := G.turn) (on := G.on) (.inr rfl) (fun _ => id) h.given (fun _ => h.on _ hr) (fun _ => ⟨c1, hn, by rw [a2, c4], c6 rfl, a3.2.knows cm⟩) ⟨_, d1, by dsimp only; rw [c2, hr.2, a2, ← c4, hn]; rfl⟩ h.turn.same, ⟨rfl, rfl⟩, .inr c7⟩
  have late : (∀ l g, G.turn ≠ .crew l g) → G.late = [] := fun hc => by
    have ht := h.turn
    unfold Turned at ht
    split at ht
    · exact ht.late
    · next g e => exact absurd e (hc _ _)
  unfold HeadGo at go
  split at go
  case h_2 hc =>
    refine plain ?_ go (h.sees hr hc) (.inr (late hc))
    cases ht : G.turn with
    | crew l g => exact absurd ht (hc l g)
    | _ => rfl
  next l g ht =>
  rcases go with ⟨h2, h3⟩ | go
  case inr => exact plain (by rw [ht]; rfl) (by rw [ht]; exact go) (h.sees_still hr) (.inl still_mute)
  have h4 : Link g k.pipe k.file G := by have := h.turn; unfold Turned at this; rw [ht] at this; exact this
  have good := hk
  rw [ht] at good
  have said1 : (Turn.crew l g).said ≤ 1 := by unfold Turn.said; dsimp only; split <;> omega
  replace ha := calls_of hq h2 ha
  have go' : ∀ {pp : Option Pipe} {file : Option Nat} {gs : List Range} {g' : Heard} {s' : Cpu.State} {q' x m}, Resumes { G.q with guards := gs } q' x m → As { p with cpu := s' } q' → (G.kids = 0 ∨ feet pp = feet k.pipe) →
      (∀ a, k.file = some a → file = some a) → (torn ∈ G.q.guards → torn ∈ gs) → Marks file q' →
      (∀ P, pp = some P → P.given.length + G.owe.length ≤ G.kids + (G.past + (Turn.crew l g').said) ∧ ∀ b ∈ P.given, Byte G b) →
      S (.crew l g') G.kids q' → Link g' pp file G → ∃ G', Inv img e R { k with procs := k.procs.set 0 { p with cpu := s' }, pipe := pp, file } G' ∧ (G'.D = G.D ∧ G'.past = G.past) ∧ (G'.on = false ∨ S G'.turn G'.kids G'.q) :=
    fun {pp file gs g' s' q' x m} ⟨_, _, e⟩ c2 c3 d1 d2 d3 c5 c6 c7 => ⟨_, h.near (t := .crew l g') (on := G.on) c3 d1 c5 (fun _ => h.on _ hr) (fun _ => ⟨c2, by subst e; exact a1, by subst e; exact a2, by subst e; exact fun hf => d2 (a3.1 hf), d3⟩)
      ⟨_, good, by dsimp only; rw [hr.2, a1, a2]; rfl⟩ ⟨c7.pipe, c7.file, c7.old, c7.left, c7.heard, c7.reads⟩, ⟨rfl, rfl⟩, .inr c6⟩
  have go : ∀ {pp : Option Pipe} {g' : Heard} {s' : Cpu.State} {q' x m}, Resumes G.q q' x m → As { p with cpu := s' } q' → (G.kids = 0 ∨ feet pp = feet k.pipe) →
      (∀ P, pp = some P → P.given.length + G.owe.length ≤ G.kids + (G.past + (Turn.crew l g').said) ∧ ∀ b ∈ P.given, Byte G b) →
      S (.crew l g') G.kids q' → Link g' pp k.file G → ∃ G', Inv img e R { k with procs := k.procs.set 0 { p with cpu := s' }, pipe := pp } G' ∧ (G'.D = G.D ∧ G'.past = G.past) ∧ (G'.on = false ∨ S G'.turn G'.kids G'.q) :=
    fun {pp g' s' q' x m} hs c2 c3 => go' (gs := G.q.guards) hs c2 c3 (fun _ => id) id (by obtain ⟨_, _, e⟩ := hs; subst e; exact a3.2)
  clear stop plain
  replace h : Inv img e R k G := h
  have given := h.given
  rw [ht] at given
  obtain ⟨_, gp, en⟩ := p
  cases hq.cpu
  cases h3 with
  | wait b1 b2 b3 b4 b5 b6 =>
    unfold Cpu.Calls Cpu.Wait at ha
    simp only [b1] at ha
    rw [ite_eq_left ⟨by trivial, b2, b3, b4, b5⟩] at ha
    obtain ⟨x, s', hs, rfl⟩ := ha
    obtain ⟨q', r1, r2⟩ := resumes_as (m := G.q.cpu.mem) hq hs
    obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) given (b6 _ _ r1) h4
    exact ⟨_, rfl, G', h'⟩
  | pipe b0 b1 b2 b3 b4 b5 =>
    have hP : k.pipe = none := by have := h4.pipe; rw [b2] at this; simpa using this.symm
    unfold Cpu.Calls Cpu.MakePipe at ha
    simp only [b1] at ha
    rw [ite_eq_left ⟨by trivial, by rw [hP]; rfl, b3⟩] at ha
    obtain ⟨x, s', bs, hl, hs, ⟨rfl, rfl⟩ | ⟨hx, rfl⟩⟩ := ha <;> obtain ⟨q', r1, r2⟩ := resumes_as hq hs
    · obtain ⟨G', h'⟩ := go (pp := some { one := Cpu.le (bs.take 4), other := Cpu.le (bs.drop 4) }) r1 r2 (.inl b0) (fun P hP' => (by
          cases hP'
          rw [show G.owe = [] from List.eq_nil_iff_forall_not_mem.2 fun i hi => by have := h.owe i hi; omega]
          exact ⟨Nat.zero_le _, nofun⟩)) (b4 bs q' hl r1) ⟨rfl, h4.file, h4.old, fun hs => (h4.left hs).elim fun _ h => (nomatch hP.symm.trans h.1), fun b hb => (h4.heard b hb).elim fun _ h => (nomatch hP.symm.trans h.1), h4.reads⟩
      exact ⟨_, rfl, G', h'⟩
    · obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) given (b5 x bs q' hl r1 hx) h4
      exact ⟨_, rfl, G', h'⟩
  | say b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 =>
    obtain ⟨P, hP, e1, e2⟩ := feet_of (show feet (some ⟨_, _, [], 0⟩) = feet k.pipe from b2.symm.trans h4.pipe) rfl
    obtain ⟨s', x, P', q', rfl, r2, r1, c3, c4, c5, c6, c7⟩ := write_one hP (e2 ▸ b3) hq b1 (b4.trans e2.symm) b5 b7 ha
    obtain ⟨g1, g2⟩ := given P hP
    have hf : feet (some P') = feet k.pipe := by rw [hP]; unfold feet; simp only [Option.map_some, c3, c4]
    have hg : ∀ Q, some P' = some Q → Q.given.length + G.owe.length ≤ G.kids + (G.past + 1) ∧ ∀ b ∈ Q.given, Byte G b := fun Q hQ => by
      cases hQ
      have g1 : P.given.length + G.owe.length ≤ G.kids + (G.past + 0) := (show (Turn.crew l g).said = 0 from ite_eq_left b6) ▸ g1
      rcases c7 with c7 | c7 <;> rw [c7]
      · exact ⟨by omega, g2⟩
      · exact ⟨by rw [List.length_append, List.length_singleton]; omega, fun c hc => (List.mem_append.1 hc).elim (g2 c) fun hc => .inl (List.mem_singleton.1 hc ▸ b8)⟩
    have heard : ∀ b ∈ g.heard, ∃ Q, some P' = some Q ∧ b ∈ Q.given := fun b hb => by
      obtain ⟨Q, x1, x2⟩ := h4.heard b hb
      cases hP.symm.trans x1
      exact ⟨P', rfl, by rcases c7 with c7 | c7 <;> rw [c7]; exact x2; exact List.mem_append_left _ x2⟩
    rcases c6 with ⟨rfl, c6⟩ | c6
    · obtain ⟨G', h'⟩ := go (g' := { g with said := 1 }) r1 r2 (.inr hf) hg (b9 q' r1) ⟨h4.pipe.trans hf.symm, h4.file, h4.old, fun _ => ⟨P', rfl, c6⟩, heard, h4.reads⟩
      exact ⟨_, rfl, G', h'⟩
    · obtain ⟨G', h'⟩ := go (g' := { g with said := 2 }) r1 r2 (.inr hf) hg (b10 x q' r1 c6) ⟨h4.pipe.trans hf.symm, h4.file, h4.old, nofun, heard, h4.reads⟩
      exact ⟨_, rfl, G', h'⟩
  | hear b1 b2 b3 b4 b5 b6 b7 =>
    obtain ⟨P, hP, e1, e2⟩ := feet_of (show feet (some ⟨_, _, [], 0⟩) = feet k.pipe from b2.symm.trans h4.pipe) rfl
    unfold Cpu.Calls Cpu.ReadPipe at ha
    simp only [b1] at ha
    rw [b3.trans e1.symm, (ends_of hP).1] at ha
    dsimp only at ha
    rw [ite_eq_left b5] at ha
    obtain ⟨got, rest, x, s', hl, hs, ⟨rfl, hx, rfl⟩ | ⟨hx, rfl⟩⟩ := ha <;> obtain ⟨q', r1, r2⟩ := resumes_as hq hs
    · obtain ⟨G', h'⟩ := go (pp := some { P with left := P.left - got.length }) r1 r2 (.inr (by rw [hP]; rfl)) (fun Q hQ => by cases hQ; exact ⟨by have := (given P hP).1; have : (Turn.crew l g).said ≤ 1 := said1; show P.given.length + G.owe.length ≤ G.kids + (G.past + 1); omega, (given P hP).2⟩) (b6 got rest q' hl r1)
        ⟨h4.pipe.trans (by rw [hP]; rfl), h4.file, h4.old, nofun, fun b hb => ⟨_, rfl, hx hb⟩, h4.reads⟩
      exact ⟨_, rfl, G', h'⟩
    · obtain ⟨G', h'⟩ := go (pp := some { P with left := 0 }) r1 r2 (.inr (by rw [hP]; rfl)) (fun Q hQ => by cases hQ; exact ⟨by have := (given P hP).1; have : (Turn.crew l g).said ≤ 1 := said1; show P.given.length + G.owe.length ≤ G.kids + (G.past + 1); omega, (given P hP).2⟩) (b7 _ x q' r1 hx)
        ⟨h4.pipe.trans (by rw [hP]; rfl), h4.file, h4.old, nofun, fun b hb => (h4.heard b hb).elim fun Q x => ⟨_, rfl, by cases hP.symm.trans x.1; exact x.2⟩, h4.reads⟩
      exact ⟨_, rfl, G', h'⟩
  | file b1 b2 b3 b4 b5 b6 =>
    have hP : k.pipe.isSome := by have := h4.pipe; rw [this] at b2; simpa using b2
    have hF : k.file = none := h4.file.symm.trans b3
    unfold Cpu.Calls Cpu.MakeFile at ha
    simp only [b1] at ha
    rw [ite_eq_left ⟨by trivial, by rw [hF]; rfl, hP⟩] at ha
    unfold Cpu.FileCall at ha
    dsimp only at ha
    rw [ite_eq_left (show Cpu.Writable e _ _ 0 from ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩)] at ha
    obtain ⟨bs, x, s', hl, hs, rfl⟩ := ha
    obtain rfl := List.length_eq_zero_iff.1 hl
    rw [show Cpu.fill G.q.cpu.mem G.q.cpu.rsi [] = G.q.cpu.mem from funext fun _ => ite_eq_right (Nat.not_lt_zero _)] at hs
    obtain ⟨q', r1, r2⟩ := resumes_as (m := G.q.cpu.mem) hq hs
    have none : ∀ a, k.file = some a → ∀ {f : Option Nat}, f = some a := fun a ha => nomatch hF.symm.trans ha
    have new : ∀ {f : Option Nat}, Link { g with file := f } k.pipe f G := ⟨h4.pipe, rfl, h4.old, h4.left, h4.heard, h4.reads⟩
    have bare : ∀ {f : Option Nat}, Marks f q' := fun a hm => by obtain ⟨_, _, e⟩ := r1; subst e; exact nomatch hF.symm.trans (a3.2 a hm)
    by_cases hx : isError x
    · rw [ite_eq_left hx]
      obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) given (b4 x q' r1 hx) h4
      exact ⟨_, rfl, G', h'⟩
    rw [ite_eq_right hx]
    by_cases h0 : x = 0
    · subst h0
      obtain ⟨G', h'⟩ := go' (gs := G.q.guards) (g' := { g with file := some 0 }) r1 r2 (.inr rfl) (fun a ha => none a ha) id bare given (b5 q' r1) new
      exact ⟨_, rfl, G', h'⟩
    · have hq₂ : As ⟨G.q.cpu, gp, en⟩ { G.q with guards := filed x :: G.q.guards } := ⟨rfl, hq.guards.trans (bare_filed ..).symm⟩
      obtain ⟨q₂, r3, r4⟩ := resumes_as (m := G.q.cpu.mem) hq₂ hs
      obtain ⟨G', h'⟩ := go' (gs := filed x :: G.q.guards) (g' := { g with file := some x.toNat }) r3 r4 (.inr rfl) (fun a ha => none a ha) (List.mem_cons_of_mem _)
        (fun a hm => by obtain ⟨_, _, e⟩ := r3; subst e; exact congrArg (some ·.toNat) (Option.some.inj ((fileOf_filed h0 _).symm.trans hm))) given (b6 x q₂ r3 h0 hx) new
      exact ⟨_, rfl, G', h'⟩
  | fork b1 b2 b3 b4 b5 b6 b7 b8 =>
    obtain ⟨P, hP, e1, e2⟩ := feet_of (show feet (some ⟨_, _, [], 0⟩) = feet k.pipe from b2.symm.trans h4.pipe) rfl
    unfold Cpu.Calls Cpu.Fork at ha
    simp only [b1] at ha
    try rw [ite_eq_left (by trivial)] at ha
    obtain ⟨x, s', hs, ⟨hx, rfl⟩ | ⟨s'', hx, hx', hs', rfl⟩⟩ := ha <;> obtain ⟨q', r1, r2⟩ := resumes_as (m := G.q.cpu.mem) hq hs
    · obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) given (b8 x q' r1 hx) h4
      exact ⟨_, rfl, G', h'⟩
    · obtain ⟨q'', t1, t2⟩ := resumes_as (m := G.q.cpu.mem) hq hs'
      have hl := h.len
      have pr : ∀ {j p₁}, (k.procs.set 0 ⟨s', gp, en⟩ ++ [⟨s'', gp, en⟩])[j]? = some p₁ →
          (j = 0 ∧ p₁ = ⟨s', gp, en⟩) ∨ (j = G.kids + 1 ∧ p₁ = ⟨s'', gp, en⟩) ∨ (0 < j ∧ j < G.kids + 1 ∧ k.procs[j]? = some p₁) := fun {j p₁} hj => by
        rw [List.getElem?_append, List.length_set, hl] at hj
        split at hj
        · next hj' =>
          by_cases j0 : j = 0
          · subst j0; rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (by omega)] at hj; exact .inl ⟨rfl, (Option.some.inj hj).symm⟩
          · rw [List.getElem?_set, ite_eq_right (by omega)] at hj; exact .inr (.inr ⟨by omega, hj', hj⟩)
        · have := (List.getElem?_eq_some_iff.1 hj).1
          obtain rfl : j = G.kids + 1 := by simp only [List.length_singleton] at this; omega
          rw [Nat.sub_self] at hj; exact .inr (.inl ⟨rfl, (Option.some.inj hj).symm⟩)
      have kid : ∀ {i}, i < G.kids → (if i = G.kids then { q'' with reads := [] } else G.kid i) = G.kid i := fun hi => ite_eq_right (by omega)
      refine ⟨_, rfl, { G with q := q', kids := G.kids + 1, kid := fun i => if i = G.kids then { q'' with reads := [] } else G.kid i, owe := G.kids :: G.owe },
        ⟨h.input, by simp; omega, ⟨by dsimp only; omega, h.few.2.1, Nat.le_succ_of_le h.few.2.2⟩, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, .inr ⟨P, hP, e1 ▸ b3, e2 ▸ b4⟩, fun p₁ h5 => ?_, fun j p₁ h5 => ?_, fun j hj Q h6 => ?_, fun Q hQ => ?_, fun p₁ h5 => ?_, ⟨_, hk, ?_⟩, ?_⟩, ⟨rfl, rfl⟩, .inr ?_⟩
      · dsimp only
        by_cases hj' : j = G.kids
        · rw [ite_eq_left hj']; obtain ⟨_, _, e⟩ := t1; subst e; exact a3.2
        · have hj : j < G.kids + 1 := hj
          rw [ite_eq_right hj']; exact h.known j (by omega)
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h.few.2.2
        · exact h.older j hj
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (h.owe j hj)
      · exact h.on _ hr
      · rcases pr h5.1 with ⟨h7, -⟩ | ⟨h7, rfl⟩ | ⟨-, h7, h8⟩
        · cases h7
        · obtain rfl : j = G.kids := by omega
          dsimp only; rw [ite_eq_left rfl]; exact ⟨t2.cpu, t2.guards⟩
        · dsimp only; rw [kid (by omega)]; exact h.kid j p₁ ⟨h8, h5.2⟩
      · cases hP.symm.trans h6
        dsimp only
        by_cases hj' : j = G.kids
        · rw [ite_eq_left hj', decide_eq_true (hj' ▸ List.mem_cons_self ..), hj', e2]; exact b6 q'' t1
        · have hj : j < G.kids + 1 := hj
          rw [ite_eq_right hj', show decide (j ∈ G.kids :: G.owe) = decide (j ∈ G.owe) from decide_eq_decide.2 (by simp [hj'])]
          exact h.ok j (by omega) P hP
      · obtain ⟨g1, g2⟩ := given Q hQ
        refine ⟨by rw [List.length_cons]; dsimp only; rw [ht]; omega, fun b hb => (g2 b hb).imp id (.imp id (.imp (fun ⟨x0, x1, x2⟩ => ⟨x0, by dsimp only; omega, fun h => (List.mem_cons.1 h).elim (by omega) x2⟩)
          fun ⟨x1, x2, x3⟩ => ⟨by dsimp only; omega, ?_, by dsimp only; rw [kid x1]; exact x3⟩))⟩
        exact fun h => (List.mem_cons.1 h).elim (by omega) x2
      · obtain ⟨h7, h7'⟩ | ⟨h7, -⟩ | ⟨h7, -⟩ := pr h5.1
        · subst h7'
          obtain ⟨_, _, e⟩ := r1
          exact ⟨r2, by subst e; exact a1, by subst e; exact a2, by subst e; exact a3.1, by subst e; exact a3.2⟩
        · cases h7
        · cases h7
      · have h0 : (k.procs.set 0 ⟨s', gp, en⟩ ++ [⟨s'', gp, en⟩])[0]? = some ⟨s', gp, en⟩ := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_set, ite_eq_left rfl, ite_eq_left (by omega)]
        rw [run_of h0]
        dsimp only
        rw [show en = none from hr.2, a1, a2]; rfl
      · show Turned _ _ _
        unfold Turned
        dsimp only
        rw [ht]
        refine ⟨h4.pipe, h4.file, h4.old, h4.left, h4.heard, fun r => ?_⟩
        show r ∈ G.late ↔ _
        rw [h4.reads]
        exact ⟨fun ⟨j, x0, x1, x2⟩ => ⟨j, x0, Nat.lt_succ_of_lt x1, by dsimp only; rw [kid x1]; exact x2⟩, fun ⟨j, x0, x1, x2⟩ => by
          dsimp only at x1 x2
          by_cases hj : j = G.kids
          · rw [ite_eq_left hj] at x2; cases x2
          · rw [ite_eq_right hj] at x2; exact ⟨j, x0, by omega, x2⟩⟩
      · show S G.turn _ _
        rw [ht]; exact b7 x q' r1 hx hx'

/-- Every run from here on ends, each with an `R`, its reads from the input that the command asks for; nothing undescribed happens, and nobody waits for ever. -/
inductive Fine (img : Bytes) (e : Elf) (R : Run → Prop) : Kernel → Prop
  | mk {k : Kernel} : R k.run ∧ (k.reads ≠ [] → Asked k) → ¬ Cpu.Moves img e k .wild → (∀ k', Cpu.Moves img e k (.live k') → Fine img e R k') → ((∃ i p, k.Runs i p) → ∃ i p, k.Runs i p ∧ ¬ Cpu.Waits img e k i p) → Fine img e R k

theorem stand_runs (hr : k.Runs (j + 1) p) : (stand k G j).2.2 = true := by unfold stand; simp only [decide_eq_true_eq]; exact ⟨p, hr⟩

theorem Inv.fine (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (hd : Head) (first : ∀ k G p, Inv img e R k G → G.toHead = hd → k.Runs 0 p →
      ((∀ j p, ¬ k.Runs (j + 1) p) → ¬ Cpu.Waits img e k 0 p) ∧ ∀ a, Cpu.Acts img e k 0 p a ∨ a = .stop .killed k → ∃ k', a.moment k 0 p = .live k' ∧ Fine img e R k')
    (h : Inv img e R k G) (hG : G.toHead = hd) : Fine img e R k := by
  let w := (k.pipe.map (·.other)).getD 0
  suffices ∀ x : Nat → KidAt, (∀ j < hd.kids, KidOk img e hd.D w j (x j).1 (x j).2.1) → ∀ k G, Inv img e R k G → G.toHead = hd → (∀ P, k.pipe = some P → P.other = w) → (∀ j < hd.kids, x j = stand k G j) → Fine img e R k from
    this (stand k G) (fun j hj => by
      subst hG
      obtain ⟨P, hP, -⟩ := h.pipe.resolve_left (by omega)
      have := h.ok j hj P hP
      show KidOk img e G.D ((k.pipe.map (·.other)).getD 0) j _ _
      rw [hP]; exact this) k G h hG (fun P hP => by show _ = (k.pipe.map (·.other)).getD 0; rw [hP]; rfl) fun _ _ => rfl
  clear h hG
  generalize w = w
  refine all_kids (n := hd.kids) (Q := fun x => ∀ k G, Inv img e R k G → G.toHead = hd → (∀ P, k.pipe = some P → P.other = w) → (∀ j < hd.kids, x j = stand k G j) → Fine img e R k) (Good := fun j a => KidOk img e hd.D w j a.1 a.2.1) (C := fun j S a => a.2.2 = true → S (a.1, a.2.1, false) ∧ KidGo img e hd.D w j (fun q o => S (q, o, true)) a.1 a.2.1)
    (by intro j S S' a hS h hl; exact ⟨hS _ (h hl).1, (h hl).2.mono fun _ _ => hS _⟩) (fun {j S} h a ha => ?_) fun x hx hs k G h hG hw hst => ?_
  · exact KidOk.ind (S := fun a => KidOk img e hd.D w j a.1 a.2.1 → S a) (fun q o hq => h (q, o, false) hq nofun)
      (fun q o hq hgo _ => h (q, o, true) hq fun _ => ⟨⟨hq, h (q, o, false) hq nofun⟩, hgo.mono fun _ _ h => ⟨h.1, h.2 h.1⟩⟩) a ha ha
  · subst hG
    have key : ∀ {i p a}, k.Runs i p → Cpu.Acts img e k i p a ∨ a = .stop .killed k → ∃ k', a.moment k i p = .live k' ∧ Fine img e R k' := fun {i p a} hr ha => by
      cases i with
      | zero => exact (first k G p h rfl hr).2 a ha
      | succ j =>
        have hj := h.lt hr
        obtain ⟨P, hP, -⟩ := h.pipe.resolve_left (by omega)
        obtain rfl := hw P hP
        have hs := hs j hj
        rw [hst j hj] at hs
        have hs := hs (stand_runs hr)
        obtain ⟨k', G', e1, h', hG, ⟨P', hP', e2⟩, same, new⟩ := h.kid_step (S := fun q o => ∀ k' G', Inv img e R k' G' → G'.toHead = G.toHead → (∀ P', k'.pipe = some P' → P'.other = P.other) →
          (∀ i < G.kids, (if i = j then (q, o, true) else x i) = stand k' G' i) → Fine img e R k') hr hP hs.2 ha
        have pipe : ∀ P₁, k'.pipe = some P₁ → P₁.other = P.other := fun P₁ h => by cases hP'.symm.trans h; exact e2
        refine ⟨k', e1, new.elim (fun new => hs.1.2 k' G' h' hG pipe fun i hi => ?_) fun ⟨q, o, new, hq⟩ => hq k' G' h' hG pipe fun i hi => ?_⟩ <;> show (if i = j then _ else x i) = _ <;>
          (split
           · next hi => rw [hi, new]; try rfl
           · next hne => rw [same i hne]; exact hst i hi)
    refine .mk ⟨h.out hR, fun _ => h.input⟩ (fun hm => ?_) (fun k' hm => ?_) fun ⟨i, p, hr⟩ => ?_
    · generalize hw : Cpu.Moment.wild = m at hm
      cases hm with
      | act hr ha => obtain ⟨_, e, -⟩ := key hr (.inl ha); exact nomatch hw.trans e
      | kill => cases hw
    · generalize hw : Cpu.Moment.live k' = m at hm
      cases hm with
      | act hr ha => obtain ⟨_, e, hf⟩ := key hr (.inl ha); cases hw.trans e; exact hf
      | kill hr => obtain ⟨_, e, hf⟩ := key hr (.inr rfl); cases hw.trans e.symm.symm; exact hf
    · by_cases hk : ∃ j p, k.Runs (j + 1) p
      · obtain ⟨j, p, hr⟩ := hk
        have hj := h.lt hr
        have hs := hs j hj
        rw [hst j hj] at hs
        exact ⟨_, p, hr, h.kid_free hr (hs (stand_runs hr)).2⟩
      · obtain rfl : i = 0 := by cases i with
          | zero => rfl
          | succ j => exact absurd ⟨j, p, hr⟩ hk
        exact ⟨0, p, hr, (first k G p h rfl hr).1 fun j p h => hk ⟨j, p, h⟩⟩

section
variable (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩)
include hR

theorem Inv.over (h : Inv img e R k G) (off : ∀ p, ¬ k.Runs 0 p) : Fine img e R k := by
  refine Inv.fine (G := { G with on := false }) hR { G.toHead with on := false } (fun k₂ G₂ p h₂ e₂ hr => ?_) { h with on := fun p hp => absurd hp (off p), turn := h.turn.same } rfl
  have := h₂.on p hr
  rw [e₂] at this; cases this

/-- The first process does one step, and then `S` holds. -/
theorem Inv.fine_step {S : Turn → Nat → Proc → Prop} (hS : ∀ t kids q, S t kids q → t.run R q.killed) (h : Inv img e R k G) (hk : G.turn.run R G.q.killed) (go : HeadGo img e R S G.toHead)
    (next : ∀ k' G', Inv img e R k' G' → (G'.D = G.D ∧ G'.past = G.past) → S G'.turn G'.kids G'.q → Fine img e R k') : Fine img e R k := by
  refine h.fine hR G.toHead (fun k₁ G₁ p h₁ e₁ hr => ?_) rfl
  rw [← e₁] at go hk next
  refine ⟨h₁.head_free hr go, fun a ha => ?_⟩
  obtain ⟨k', e2, G', h', hD, h2⟩ := h₁.head_step hr hS hk go ha
  exact ⟨k', e2, h2.elim (fun off => h'.over hR fun p hr => by have := h'.on p hr; rw [off] at this; cases this) (next k' G' h' hD)⟩

/-- Alone, until `H` holds. -/
theorem alone_step {H : Proc → Prop} {g : Heard} (hs : Safe img e ⟨R, H⟩ q) (hH : ∀ k G q, Inv img e R k G → G.turn = .alone g → G.q = q → G.kids = i → G.past = j → R q.killed → H q → Fine img e R k) :
    ∀ k G, Inv img e R k G → G.turn = .alone g → G.q = q → G.kids = i → G.past = j → Fine img e R k := by
  refine hs.ind (S := fun q => ∀ k G, Inv img e R k G → G.turn = .alone g → G.q = q → G.kids = i → G.past = j → Fine img e R k) fun q hk hg k G h ht hq hi hj => ?_
  rcases hg with hg | hg
  · exact hH k G q h ht hq hi hj hk hg
  subst hq
  refine h.fine_step hR (S := fun t i' q => t = .alone g ∧ i' = i ∧ R q.killed ∧ ∀ k G, Inv img e R k G → G.turn = .alone g → G.q = q → G.kids = i → G.past = j → Fine img e R k) (fun t _ q ⟨e, _, h, _⟩ => e ▸ h) (by rw [ht]; exact hk) ?_
    fun k' G' h' hp hS => hS.2.2.2 k' G' h' hS.1 rfl hS.2.1 (hp.2.trans hj)
  unfold HeadGo
  rw [ht]
  exact hg.mono (fun _ => id) (fun _ => id) fun q h => ⟨rfl, hi, h.1.out.1, h.2⟩

theorem crew_fine {K : Nat → Heard → Proc → Prop} {g : Heard} (hK : ∀ k G g, Inv img e R k G → G.turn = .alone g → K G.kids g G.q → G.past = j + 1 → Fine img e R k) (hj : j < 3) (hb : Boss img e D K l i g q) :
    ∀ k G, Inv img e R k G → G.D = D → G.turn = .crew l g → G.kids = i → G.q = q → G.past = j → Fine img e R k := by
  refine hb.ind (B := fun i g q => ∀ k G, Inv img e R k G → G.D = D → G.turn = .crew l g → G.kids = i → G.q = q → G.past = j → Fine img e R k) fun kids g q hk hn k G h hD ht hi hq hp => ?_
  subst hD hi hq
  rcases hn with hb | hc | hg
  · have h3 : Link g k.pipe k.file G := by have := h.turn; unfold Turned at this; rw [ht] at this; exact this
    have few := h.few
    have given : ∀ v < 256, UInt8.ofNat v ∈ g.heard → v = 255 ∨ v = 254 ∨ (128 ≤ v ∧ v - 128 < G.kids ∧ v - 128 ∉ G.owe) ∨ v < G.kids ∧ v ∉ G.owe ∧ (G.old ≤ v → G.D v (G.kid v).reads) := fun v hv hb => by
      obtain ⟨P, hP, hb⟩ := h3.heard _ hb
      have := (h.given P hP).2 _ hb
      unfold Byte at this
      rwa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hv] at this
    have told : ∀ i < G.kids, UInt8.ofNat i ∈ g.heard → i ∉ G.owe ∧ (G.old ≤ i → G.D i (G.kid i).reads) := fun i hi hb => by
      rcases given i (by omega) hb with x | x | x | x
      · omega
      · omega
      · exact absurd x.1 (by omega)
      · exact x.2
    have hd : ∀ i, G.old ≤ i → i < G.kids → i ∉ G.owe := fun i h0 hi => (hb.all i (h3.old ▸ h0) hi).elim (fun hb => (told i hi hb).1) fun hb => by
      rcases given (i + 128) (by omega) hb with x | x | x | x
      · omega
      · omega
      · exact Nat.add_sub_cancel i 128 ▸ x.2.2
      · exact absurd x.1 (by omega)
    have owe : G.owe = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => hd i (h.older i hi) (h.owe i hi) hi
    have low : Low k.pipe := by
      have := hb.low
      rw [h3.pipe] at this
      cases hP : k.pipe with
      | none => exact .inl rfl
      | some P =>
        rw [hP] at this
        obtain ⟨_, _, a, b, c⟩ := this.resolve_left nofun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h3.pipe.symm.trans a |>.symm.trans (by rw [hP]; rfl)).symm)
        exact .inr ⟨P, rfl, b, c⟩
    have hn := hb.next G.late fun all => ⟨fun i => (G.kid i).reads, h3.reads, fun i h0 hi => (told i hi (all i h0 hi)).2 (h3.old ▸ h0)⟩
    refine hK k { G with turn := .alone (g.next G.kids), q := { G.q with reads := G.q.reads ++ G.late }, late := [], old := G.kids, past := j + 1 } _
      { h with few := ⟨few.1, by dsimp only; omega, Nat.le_refl _⟩, older := fun i hi => (nomatch (show i ∈ ([] : List Nat) from owe ▸ hi)), given := fun P hP => ⟨?_, fun b hb => ((h.given P hP).2 b hb).imp id (.imp id (.imp id fun ⟨h1, h2, _⟩ => ⟨h1, h2, fun h0 => absurd h1 (Nat.not_lt_of_le h0)⟩))⟩, first := fun p hp => ?_, good := ?_, turn := ⟨owe, rfl, low, ?_⟩ } rfl hn rfl
    · have := (h.given P hP).1
      have : G.turn.said ≤ 1 := by unfold Turn.said; split <;> (try split) <;> omega
      show _ ≤ G.kids + (j + 1 + 0); dsimp only; omega
    · obtain ⟨b1, b2, b3, b4, b5⟩ := h.first p hp
      exact ⟨⟨b1.cpu, b1.guards⟩, b2.trans (List.append_nil _).symm, b3, b4, b5⟩
    · exact ⟨k.run, h.out hR, by simp⟩
    · unfold Heard.next; rw [h3.pipe, h3.file]
  all_goals
    refine h.fine_step hR (S := fun t kids q => ∃ g, t = .crew l g ∧ (Still l fun _ => False).run q.killed ∧ ∀ k G', Inv img e R k G' → G'.D = G.D → G'.turn = .crew l g → G'.kids = kids → G'.q = q → G'.past = j → Fine img e R k)
      (fun t _ q ⟨_, e, h, _⟩ => e ▸ h) (by rw [ht]; exact hk) ?_ fun k' G' h' hp' ⟨g, e1, _, h2⟩ => h2 k' G' h' hp'.1 e1 rfl rfl (hp'.2.trans hp)
    unfold HeadGo
    rw [ht]
  · exact .inl ⟨hc.1, hc.2.imp fun h => ⟨_, rfl, h⟩⟩
  · exact .inr (hg.mono (fun _ => id) (fun _ => id) fun q h => ⟨_, rfl, h⟩)

theorem stages_fine : ∀ c g, ∀ k G, Inv img e R k G → G.turn = .alone g → Alone img e R c G.kids g G.q → G.past + c = 3 → Fine img e R k
  | 0, _, k, G, h, ht, hs, _ => alone_step hR (H := fun _ => False) hs (fun _ _ _ _ _ _ _ _ _ => False.elim) k G h ht rfl rfl rfl
  | c + 1, g, k, G, h, ht, hs, hc => by
    refine alone_step hR hs (fun k G₁ q h ht hq hi hj hk ⟨D, l, hb⟩ => ?_) k G h ht rfl rfl rfl
    subst hq
    have h0 : Rests g k.pipe k.file G₁ := by have := h.turn; unfold Turned at this; rw [ht] at this; exact this
    have hk : (Still l fun _ => False).run G₁.q.killed := hb _ fun _ _ _ hk _ => hk
    by_cases hr : ∃ p, k.Runs 0 p
    case neg => exact h.over hR fun p hp => hr ⟨p, hp⟩
    obtain ⟨p, hr⟩ := hr
    obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
    refine crew_fine hR (j := G.past) (fun k G₂ g h ht hK hp => stages_fine c g k G₂ h ht hK (by omega)) (by omega) hb k { G₁ with D, turn := .crew l g, old := G₁.kids }
      { h with few := ⟨h.few.1, h.few.2.1, Nat.le_refl _⟩, older := fun j hj => (nomatch (show j ∈ ([] : List Nat) from h0.owe ▸ hj)), ok := fun j hj P hP => ?_, given := fun P hP => ⟨?_, ?_⟩, good := ?_, turn := ?_ } rfl rfl hi rfl hj
    · have := h.ok j hj P hP
      rw [show G₁.owe = [] from h0.owe] at this ⊢; exact this
    · have := (h.given P hP).1
      rw [ht] at this
      exact Nat.le_trans this (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _)
    · exact fun b hb => ((h.given P hP).2 b hb).imp id (.imp id (.imp id fun ⟨h1, h2, _⟩ => ⟨h1, h2, fun h0 => absurd h1 (Nat.not_lt_of_le h0)⟩))
    · exact ⟨_, hk, by rw [run_of hr.1, hr.2, a1, a2]; rfl⟩
    · have e := h0.next
      exact ⟨by rw [e], by rw [e], by rw [e], by rw [e]; exact nofun, by rw [e]; exact nofun, fun r => ⟨by rw [show G₁.late = [] from h0.late]; exact nofun, fun ⟨j, x0, x1, _⟩ => by rw [e] at x0; exact absurd x1 (Nat.not_lt_of_le x0)⟩⟩

/-- The first process `p`, alone, has not reached its first step on the input. -/
structure Early (args : List Bytes) (k : Kernel) (p : Cpu.Proc) (q : Proc) : Prop where
  args : k.args = args
  procs : k.procs = [p]
  pipe : k.pipe = none
  file : k.file = none
  known : Marks k.file q
  reads : k.reads = []
  reported : k.reported = []
  failed : k.failed = true → torn ∈ q.guards
  as : p.ended = none → As p q
  ended : p.ended ≠ some (.code 0)
  ghost : q.reads = [] ∧ q.reported = []

variable {args : List Bytes} {H : Proc → Prop}

omit hR in
theorem Early.runs (h : Early args k p q) (hr : k.Runs i p') : i = 0 ∧ p = p' ∧ p.ended = none := by
  have h1 := hr.1
  rw [h.procs] at h1
  cases i with
  | zero => cases h1; exact ⟨rfl, rfl, hr.2⟩
  | succ i => cases h1

theorem Early.fresh (h : Early args k p q) (hp : p.ended = none) (hi : Asked k) (hs : Safe img e (Before img e R) q) : Fine img e R k := by
  have one : k.procs[0]? = some p := by rw [h.procs]; rfl
  refine stages_fine hR 3 {} k { D := fun _ _ => False, q } ⟨hi, by rw [h.procs]; rfl, ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _⟩, nofun, nofun, nofun, .inl rfl, fun _ _ => rfl, fun j p' h' => ?_, nofun, fun P hP => (nomatch h.pipe.symm.trans hP), fun p' h' => ?_,
    ⟨_, hR [] .killed nofun, by rw [run_of one, h.reads, h.reported, hp]; rfl⟩, ⟨rfl, rfl, .inl h.pipe, by rw [h.pipe, h.file]; rfl⟩⟩ rfl hs rfl
  · exact nomatch (h.runs h').1
  · cases (h.runs h').2.1
    exact ⟨h.as hp, by rw [h.reads, h.ghost.1]; rfl, by rw [h.reported, h.ghost.2], h.failed, h.known⟩

/-- `next`: what a step of the process leads to, if it still runs. -/
theorem Early.fine (h : Early args k p q) (next : p.ended = none → ¬ Cpu.Waits img e k 0 p ∧ ∀ a, Cpu.Acts img e k 0 p a → ∃ k', a.moment k 0 p = .live k' ∧ Fine img e R k') : Fine img e R k := by
  have out : ∀ {k p}, Early args k p q → R k.run ∧ (k.reads ≠ [] → Asked k) := fun {k p} h => ⟨by
    rw [run_of (p := p) (by rw [h.procs]; rfl), h.reported]
    refine hR _ _ fun hx => ?_
    cases hp : p.ended with
    | none => rw [hp] at hx; cases hx
    | some x => rw [hp] at hx; exact h.ended (hp.trans (congrArg some hx)), fun hr => absurd h.reads hr⟩
  have dead : ∀ {k p}, Early args k p q → p.ended ≠ none → Fine img e R k := fun {k p} h hp => by
    have none : ∀ {i p'}, ¬ k.Runs i p' := fun hr => hp (h.runs hr).2.2
    have still : ∀ {m}, ¬ Cpu.Moves img e k m := fun hm => by cases hm with | act hr | kill hr => exact none hr
    exact .mk (out h) still (fun _ hm => absurd hm still) fun ⟨_, _, hr⟩ => absurd hr none
  by_cases hp : p.ended = none
  case neg => exact dead h hp
  have hn := next hp
  have key : ∀ {m}, Cpu.Moves img e k m → ∃ k', m = .live k' ∧ Fine img e R k' := fun {m} hm => by
    cases hm with
    | act hr ha => obtain ⟨rfl, rfl, -⟩ := h.runs hr; exact hn.2 _ ha
    | kill hr =>
      obtain ⟨rfl, rfl, -⟩ := h.runs hr
      exact ⟨_, rfl, dead (p := { p with ended := some .killed }) { h with procs := by unfold Kernel.stop; rw [h.procs]; rfl, as := nofun, ended := nofun } nofun⟩
  exact .mk (out h) (fun hm => by obtain ⟨_, e, -⟩ := key hm; cases e) (fun k' hm => by obtain ⟨_, e, h⟩ := key hm; cases e; exact h) fun _ => ⟨0, p, ⟨by rw [h.procs]; rfl, hp⟩, hn.1⟩

omit hR in
theorem fill_none (m : Cpu.Mem) (a : Cpu.Word) : Cpu.fill m a [] = m := by funext b; exact if_neg (Nat.not_lt_zero _)

omit hR in
theorem file_call {next : Cpu.Word → Kernel} (h : Cpu.FileCall e p a 0 next) (hq : As p q) : ∃ x s q', Resumes q q' x q.cpu.mem ∧ As { p with cpu := s } q' ∧ a = .on { p with cpu := s } (next x) := by
  unfold Cpu.FileCall at h
  dsimp only at h
  rw [ite_eq_left ⟨nofun, nofun⟩] at h
  obtain ⟨bs, x, s, hl, hs, rfl⟩ := h
  obtain rfl := List.length_eq_zero_iff.1 hl
  rw [fill_none, hq.cpu] at hs
  obtain ⟨q', r1, r2⟩ := resumes_as hq hs
  exact ⟨x, s, q', r1, r2, rfl⟩

omit hR in
theorem Early.went (h : Early args k p q) (hp : p.ended = none) {s : Cpu.State} {x : Cpu.Word} (hr : Resumes q q' x q.cpu.mem) (ha : As { p with cpu := s } q') (o : Bool) :
    Early args { k with procs := k.procs.set 0 { p with cpu := s }, opened := o } { p with cpu := s } q' := by
  obtain ⟨_, _, rfl⟩ := hr
  exact { h with procs := by rw [h.procs]; rfl, as := fun _ => ha, ended := by rw [show p.ended = none from hp]; nofun }

theorem Early.safe (hs : Safe img e (Still [] H) q) (hand : ∀ k p q, H q → Early args k p q → p.ended = none → Fine img e R k) : ∀ k p, Early args k p q → Fine img e R k := by
  refine hs.ind (S := fun q => ∀ k p, Early args k p q → Fine img e R k) fun q hk hg k p h => ?_
  rcases hg with hh | hg
  · by_cases hp : p.ended = none
    · exact hand k p q hh h hp
    · exact h.fine hR fun h => absurd h hp
  refine h.fine hR fun hp => ?_
  have hg := hg k 0 p ⟨h.as hp, fun h => absurd rfl h, .inl fun _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm⟩, fun _ => h.failed, h.known⟩
  refine ⟨hg.1, fun a ha => ?_⟩
  have stop : ∀ {x}, x ≠ .code 0 → Fine img e R (k.stop 0 p x) := fun {x} hx =>
    Early.fine hR (args := args) (p := { p with ended := some x }) (q := q) { h with procs := by unfold Kernel.stop; rw [h.procs]; rfl, as := nofun, ended := fun h => hx (Option.some.inj h) } nofun
  cases hg.2 a ha with
  | stop hx => exact ⟨_, rfl, stop hx.2.2⟩
  | left _ hx => exact absurd rfl hx.2.2
  | on c1 c2 c3 c4 c5 c6 _ cm c7 =>
    have hk := c7.1.out.1
    obtain rfl := (List.append_eq_nil_iff.1 (c3.symm.trans hk.1)).2
    obtain rfl := (List.append_eq_nil_iff.1 (c4.symm.trans hk.2.1)).2
    exact ⟨_, rfl, c7.2 _ _ ⟨h.args, by rw [h.procs]; rfl, h.pipe, h.file, h.known.knows cm, by dsimp only; rw [h.reads]; rfl, by dsimp only; rw [h.reported]; rfl, c6 rfl, fun _ => c1, by rw [c2]; exact h.ended, ⟨hk.1, hk.2.1⟩⟩⟩

theorem Early.opens (ho : Opens img e R args q) (h : Early args k p q) (hp : p.ended = none) : Fine img e R k := by
  have hq := h.as hp
  refine h.fine hR fun _ => ⟨fun hw => by have := hw.2; rw [hq.cpu] at this; simp only [ho.rax] at this, fun a ha => ?_⟩
  replace ha := calls_of hq ho.at_ ha
  unfold Cpu.Calls Cpu.OpenInput at ha
  simp only [hq.cpu, ho.rax] at ha
  rw [ite_eq_left ⟨⟨h.reads, by rw [h.pipe]; rfl, by rw [h.procs]; rfl⟩, (congrArg Cpu.State.rsi hq.cpu).trans ho.rsi, by rw [hq.cpu, h.args]; exact ho.path⟩] at ha
  obtain ⟨x, s, q', r1, r2, rfl⟩ := file_call ha hq
  have hs := ho.after x q' r1
  refine ⟨_, rfl, ?_⟩
  have h' := h.went hp r1 r2 (k.opened || x == 0)
  split at hs
  · next hx => exact h'.fresh hR hp (.inr ⟨by obtain ⟨_, _, e, -⟩ := ho.path; dsimp only; rw [h.args, e]; rfl, by simp [hx]⟩) hs
  · exact Early.safe hR hs (fun _ _ _ => nofun) _ _ h'

theorem Early.enters (hq : Enters img e R args q) (h : Early args k p q) (hp : p.ended = none) : Fine img e R k := by
  cases hq with
  | none hl hs => exact h.fresh hR hp (.inl (h.args ▸ hl)) hs
  | opens ho => exact h.opens hR ho hp
  | close h1 h2 h3 h4 =>
    have hq := h.as hp
    refine h.fine hR fun _ => ⟨fun hw => by have := hw.2; rw [hq.cpu] at this; simp only [h2] at this, fun a ha => ?_⟩
    replace ha := calls_of hq h1 ha
    unfold Cpu.Calls at ha
    simp only [hq.cpu, h2] at ha
    rw [ite_eq_left (.inl ⟨(congrArg Cpu.State.rdi hq.cpu).trans h3, h.reads, by rw [h.pipe]; rfl, by rw [h.procs]; rfl⟩)] at ha
    obtain ⟨x, s, q', r1, r2, rfl⟩ := file_call ha hq
    exact ⟨_, rfl, Early.safe hR (h4 x q' r1) (fun _ _ _ ho h hp => h.opens hR ho hp) _ _ (h.went hp r1 r2 k.opened)⟩

omit hR in
/-- What is asked of the program where the kernel starts it. -/
def Starts (img : Bytes) (e : Elf) (R : Run → Prop) : Prop :=
  ∀ args s, Cpu.Loads img e args s → ∃ H : Proc → Prop, (∀ q, H q → Enters img e R args q) ∧ Safe img e (Still [] H) ⟨s, [], [], []⟩

theorem fine (he : elf? img = some e) (h : Starts img e R) : ∀ w, Cpu.Leads img w → ∃ k, w = .live k ∧ Fine img e R k := fun w hw => by
  induction hw with
  | unknown h' => rw [he] at h'; cases h'
  | @start _ args s h' hl =>
    cases he.symm.trans h'
    obtain ⟨H, h1, h2⟩ := h args s hl
    exact ⟨_, rfl, Early.safe hR h2 (fun _ _ q hh h hp => h.enters hR (h1 q hh) hp) _ { cpu := s } ⟨rfl, rfl, rfl, rfl, nofun, rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩, nofun, ⟨rfl, rfl⟩⟩⟩
  | @step _ _ w h' _ hm ih =>
    cases he.symm.trans h'
    obtain ⟨_, e, h⟩ := ih
    cases e
    cases h with
    | mk _ h1 h2 _ => cases w with
      | wild => exact absurd hm h1
      | live k => exact ⟨k, rfl, h2 k hm⟩

/-- Every run is one of `R` and ends, nothing undescribed happens, and nobody waits for ever. -/
theorem sound (he : elf? img = some e) (h : Starts img e R) : (∀ x, Cpu.Performs img x → R x) ∧ Cpu.Ends img := by
  have fine : ∀ {k}, Cpu.Leads img (.live k) → Fine img e R k := fun hw => by obtain ⟨_, e, h⟩ := fine hR he h _ hw; cases e; exact h
  have nowild : ¬ Cpu.Leads img .wild := fun hw => by obtain ⟨_, h, _⟩ := One.fine hR he h _ hw; cases h
  refine ⟨fun x hx => ?_, nowild, fun e' r he' hw hm => ?_⟩
  · obtain ⟨k, hw, rfl⟩ := hx.resolve_right nowild
    cases fine hw with | mk h => exact h.1
  · cases he.symm.trans he'
    have := fine hw
    generalize hk : r 0 = k at this
    induction this generalizing r with
    | mk _ _ _ free ih =>
      subst hk
      refine Classical.byContradiction fun hn => ?_
      have go := (hm 0).resolve_right fun ⟨_, h⟩ => by
        obtain ⟨i, p, hr, hf⟩ := free (Classical.byContradiction fun h => hn ⟨0, fun i p hr => h ⟨i, p, hr⟩⟩)
        exact hf (h i p hr)
      obtain ⟨n, h⟩ := ih (r 1) go (fun i => r (i + 1)) (.step he hw go) (fun i => hm (i + 1)) rfl
      exact hn ⟨n + 1, h⟩
end

end Soulgem.X86.One
