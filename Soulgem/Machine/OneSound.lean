import Soulgem.Machine.OneCrew

/-! From the demands of `Soulgem/Machine/OneCrew.lean` to every run of the program. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After Pipe)

/-- `run` is asked of the first process, which stands as `q`. `owe`: the workers that have not written. `late`: reads of workers that `q` does not
count. `said`: the bytes that the first process has written. -/
structure Ghost where
  D : Nat → List ReadEv → Prop
  run : Run → Prop
  q : Proc
  kids : Nat := 0
  kid : Nat → Proc := fun _ => q
  owe : List Nat := []
  late : List ReadEv := []
  said : Nat := 0

def Low (pp : Option Pipe) : Prop := pp = none ∨ ∃ P, pp = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other

section
variable (img : Bytes) (e : Elf) (R : Run → Prop)

def KidOk (D : Nat → List ReadEv → Prop) (w : Nat) (owe : List Nat) (n j : Nat) (q : Proc) : Prop :=
  Safe img e (if j ∈ owe then Working img e D w j else Told q.reads) n q

structure Link (g : Heard) (pp : Option Pipe) (G : Ghost) : Prop where
  pipe : g.pipe = pp.map fun P => (P.one, P.other)
  said : g.said = 0 → G.said = 0
  left : g.said = 1 → ∃ P, pp = some P ∧ 1 ≤ P.left
  heard : ∀ b ∈ g.heard, ∃ P, pp = some P ∧ b ∈ P.given
  reads : ∀ r, r ∈ G.late ↔ ∃ j < G.kids, r ∈ (G.kid j).reads

inductive Mode (n : Nat) (pp : Option Pipe) (G : Ghost) : Prop
  | alone {H : Proc → Prop} : G.run = R → G.owe = [] → G.late = [] → Low pp → (∀ q, H q → G.kids = 0 ∧ pp = none ∧ (Before img e R).hand q) →
      Safe img e ⟨R, H⟩ n G.q → Mode n pp G
  | crew {l : List ReadEv} {g : Heard} : G.run = (Still l fun _ => False).run → Boss img e R G.D l n G.kids g G.q → Link g pp G → Mode n pp G

structure Inv (n : Nat) (k : Kernel) (G : Ghost) : Prop where
  len : k.procs.length = G.kids + 1
  few : G.kids ≤ 254 ∧ G.said ≤ 1
  owe : ∀ j ∈ G.owe, j < G.kids
  pipe : G.kids = 0 ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other
  kid : ∀ j p P, k.Runs (j + 1) p → k.pipe = some P → As p (G.kid j) ∧ KidOk img e G.D P.other G.owe n j (G.kid j)
  given : ∀ P, k.pipe = some P → P.given.length + G.owe.length ≤ G.kids + G.said ∧
    ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ b.toNat < G.kids ∧ b.toNat ∉ G.owe ∧ G.D b.toNat (G.kid b.toNat).reads
  first : ∀ p, k.Runs 0 p → As p G.q ∧ k.reads = G.q.reads ++ G.late ∧ k.reported = G.q.reported ∧ (k.failed = true → torn ∈ G.q.guards)
  good : ∃ x, G.run x ∧ k.run = ⟨x.reads ++ G.late, x.reported, x.exit⟩
  mode : Mode img e R n k.pipe G

end

variable {img : Bytes} {e : Elf} {R : Run → Prop} {D : Nat → List ReadEv → Prop} {k k' : Kernel} {n i j : Nat} {p p' : Cpu.Proc} {q q' : Proc} {a : After} {G : Ghost} {l : List ReadEv}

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

theorem Mode.less {pp : Option Pipe} (h : Mode img e R (n + 1) pp G) : Mode img e R n pp G := by
  cases h with
  | alone h1 h2 h3 h4 h5 h6 => exact .alone h1 h2 h3 h4 h5 (h6.mono (Nat.le_succ n))
  | crew h1 h2 h3 => exact .crew h1 h2.less h3

theorem Inv.less (h : Inv img e R (n + 1) k G) : Inv img e R n k G :=
  { h with kid := fun j p P h1 h2 => ⟨(h.kid j p P h1 h2).1, (h.kid j p P h1 h2).2.mono (Nat.le_succ n)⟩, mode := h.mode.less }

/-- The pipe after a step of worker `j`, which now stands as `q'`: as before, or with its one byte. -/
def Wrote (G : Ghost) (j : Nat) (q' : Proc) (pp pp' : Option Pipe) (owe : List Nat) : Prop :=
  pp' = pp ∧ owe = G.owe ∨ ∃ P P', pp = some P ∧ pp' = some P' ∧ P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left ∧ j ∈ G.owe ∧ owe = G.owe.filter (· ≠ j) ∧
    (P'.given = P.given ∨ ∃ b : UInt8, P'.given = P.given ++ [b] ∧ (b.toNat = 254 ∨ b.toNat = j ∧ G.D j q'.reads))

/-- A step of worker `j` that reads `new`. -/
theorem Inv.moved (h : Inv img e R (n + 1) k G) (hj : j < G.kids) {pp : Option Pipe} {owe : List Nat} {new : List ReadEv}
    (hw : Wrote G j q' k.pipe pp owe) (hr : q'.reads = (G.kid j).reads ++ new) (hn : j ∉ G.owe → new = [])
    (hk : p'.ended = none → ∀ P, k.pipe = some P → As p' q' ∧ KidOk img e G.D P.other owe n j q') :
    Inv img e R n { k with procs := k.procs.set (j + 1) p', reads := k.reads ++ new, pipe := pp } { G with kid := fun i => if i = j then q' else G.kid i, owe, late := G.late ++ new } := by
  have h := h.less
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
  have low : ∀ {A : Prop}, A ∨ Low k.pipe → A ∨ Low pp := fun h => h.imp id fun h => h.elim
    (fun h => .inl (hw.elim (fun h' => h'.1.trans h) fun ⟨_, _, h', _⟩ => nomatch h.symm.trans h'))
    fun ⟨P, h1, h2, h3⟩ => let ⟨P', h4, h5, h6, _⟩ := pipes' P h1; .inr ⟨P', h4, h5 ▸ h2, h6 ▸ h3⟩
  have head : (k.procs.set (j + 1) p')[0]? = k.procs[0]? := by rw [List.getElem?_set, ite_eq_right (by omega)]
  have reads : ∀ i, (if i = j then q' else G.kid i).reads = (G.kid i).reads ++ if i = j then new else [] := fun i => by split <;> next h => simp [h, hr]
  refine ⟨by rw [List.length_set]; exact h.len, h.few, fun i hi => h.owe i (ho i hi), ?_, fun i p P' h1 h2 => ?_, fun P' hP' => ?_, fun p hp => ?_, ?_, ?_⟩
  · exact h.pipe.imp id fun ⟨P, h1, h2, h3⟩ => let ⟨P', h4, h5, h6, _⟩ := pipes' P h1; ⟨P', h4, h5 ▸ h2, h6 ▸ h3⟩
  · obtain ⟨P, a1, -, a2, -⟩ := pipes P' h2
    rw [a2]
    dsimp only
    rcases runs_set rfl h1 with ⟨h3, rfl⟩ | ⟨h3, h4⟩
    · obtain rfl : i = j := by omega
      rw [ite_eq_left rfl]; exact hk h1.2 P a1
    · have hij : i ≠ j := by omega
      have := h.kid i p P h4 a1
      rw [ite_eq_right hij]
      unfold KidOk at this ⊢
      simpa only [show (i ∈ owe) = (i ∈ G.owe) from propext ⟨ho i, ho' i hij⟩] using this
  · have old : ∀ P, k.pipe = some P → ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ b.toNat < G.kids ∧ b.toNat ∉ owe ∧ G.D b.toNat (if b.toNat = j then q' else G.kid b.toNat).reads :=
      fun P hP b hb => ((h.given P hP).2 b hb).imp id (.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, fun x => h2 (ho _ x), by
        rw [reads]; split
        · next hbj => rw [hn (hbj ▸ h2), List.append_nil]; exact h3
        · rw [List.append_nil]; exact h3⟩)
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
          exact .inr (a9.imp id fun ⟨h1, h2⟩ => by rw [h1]; exact ⟨hj, by simp, by dsimp only; rw [ite_eq_left rfl]; exact h2⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := h.first p ⟨head ▸ hp.1, hp.2⟩
    exact ⟨h1, by dsimp only; rw [h2, List.append_assoc], h3, h4⟩
  · obtain ⟨x, h1, h2⟩ := h.good
    obtain ⟨p₀, hp⟩ : ∃ p, k.procs[0]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [h.len]; omega)⟩
    rw [run_of hp] at h2
    injection h2 with b1 b2 b3
    exact ⟨x, h1, by rw [run_of (head.trans hp)]; dsimp only; rw [b1, b2, b3, List.append_assoc]⟩
  · cases h.mode with
    | alone h1 h2 h3 h4 h5 h6 =>
      obtain rfl := hn (by rw [h2]; exact nofun)
      refine .alone h1 (List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_) (by dsimp only; rw [h3]; rfl) ((low (A := False) (.inr h4)).resolve_left id) (fun q hq => ?_) h6
      · have := ho i hi; rw [h2] at this; cases this
      · have : G.kids = 0 := (h5 q hq).1; omega
    | @crew _ g h1 h2 h3 =>
      refine .crew (g := g) h1 h2 ⟨?_, h3.said, fun hs => ?_, fun b hb => ?_, fun r => ?_⟩
      · rw [h3.pipe]
        cases hP : k.pipe with
        | none => cases hP' : pp with
          | none => rfl
          | some P' => obtain ⟨P, x, -⟩ := pipes P' hP'; cases hP.symm.trans x
        | some P => obtain ⟨P', a1, a2, a3, -⟩ := pipes' P hP; rw [a1]; simp only [Option.map_some, a2, a3]
      · obtain ⟨P, hP, h4⟩ := h3.left hs
        obtain ⟨P', a1, -, -, a4, -⟩ := pipes' P hP
        exact ⟨P', a1, Nat.le_trans h4 a4⟩
      · obtain ⟨P, hP, h4⟩ := h3.heard b hb
        obtain ⟨P', a1, -, -, -, a5⟩ := pipes' P hP
        exact ⟨P', a1, a5 h4⟩
      · simp only [List.mem_append, h3.reads, reads]
        constructor
        · rintro (⟨i, h1, h2⟩ | h1)
          · exact ⟨i, h1, .inl h2⟩
          · exact ⟨j, hj, .inr (by rw [ite_eq_left rfl]; exact h1)⟩
        · rintro ⟨i, h1, h2 | h2⟩
          · exact .inl ⟨i, h1, h2⟩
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
    ∃ p' q' new, a = .on p' { k with reads := k.reads ++ new } ∧ As p' q' ∧ q'.reads = q.reads ++ new ∧ S q' := by
  cases h with
  | on h1 h2 h3 h4 h5 h6 _ h7 =>
    obtain ⟨rfl, rfl⟩ := h5 (Nat.succ_ne_zero j)
    exact .inr ⟨_, _, _, by rw [List.append_nil], h1, h3, h7⟩
  | stop => exact .inl ⟨_, rfl⟩
  | left h => exact absurd h (Nat.succ_ne_zero j)

/-- Where a worker stands: at its one `write`, or in a step that concerns only itself. -/
theorem Inv.worker (h : Inv img e R (n + 1) k G) (hr : k.Runs (j + 1) p) : ∃ P, k.pipe = some P ∧ 2 ≤ P.other ∧ j < G.kids ∧ As p (G.kid j) ∧
    (j ∈ G.owe ∧ Tells img e G.D P.other j (G.kid j) ∨ ∃ E : Ends, Goes img e E.run (Safe img e E n) (G.kid j) ∧ Sees E.run k (j + 1) p (G.kid j) ∧
      ∀ q', Safe img e E (n + 1 - 1) q' → (n ≠ 0 → j ∉ G.owe → q'.reads = (G.kid j).reads) ∧ (q'.reads = (G.kid j).reads ∨ j ∈ G.owe → KidOk img e G.D P.other G.owe n j q')) := by
  have hj : j < G.kids := by have := (List.getElem?_eq_some_iff.1 hr.1).1; have := h.len; omega
  obtain ⟨P, hP, h1, h2⟩ := h.pipe.resolve_left (by omega)
  obtain ⟨hq, hok⟩ := h.kid j p P hr hP
  refine ⟨P, hP, h2, hj, hq, ?_⟩
  have low : Low k.pipe := .inr ⟨P, hP, h1, h2⟩
  unfold KidOk at hok
  split at hok
  · next ho =>
    rcases hok.2 with hok | hok
    · exact .inl ⟨ho, hok⟩
    · exact .inr ⟨_, hok, ⟨hq, fun _ _ h => h, .inr low.free, nofun⟩, fun q' h => ⟨fun _ x => absurd ho x, fun _ => by unfold KidOk; rw [ite_eq_left ho]; exact h⟩⟩
  · next ho =>
    refine .inr ⟨_, hok.2.resolve_left id, ⟨hq, fun _ _ h => h.2, .inr low.free, nofun⟩, fun q' h => ⟨fun hn _ => ?_, fun hq => ?_⟩⟩
    · cases n with
      | zero => exact absurd rfl hn
      | succ n => exact h.1.1
    · unfold KidOk; rw [ite_eq_right ho, hq.resolve_right ho]; exact h

theorem Inv.kid_step (h : Inv img e R (n + 2) k G) (hr : k.Runs (j + 1) p) (ha : Cpu.Acts img e k (j + 1) p a ∨ a = .stop .killed k) :
    ∃ k' G', a.moment k (j + 1) p = .live k' ∧ Inv img e R (n + 1) k' G' := by
  obtain ⟨P, hP, h2, hj, hq, hw⟩ := h.worker hr
  have stop : ∀ x, ∃ k' G', After.moment k (j + 1) p (.stop x k) = .live k' ∧ Inv img e R (n + 1) k' G' := fun x => by
    have := h.moved (p' := { p with ended := some x }) (q' := G.kid j) (new := []) hj (.inl ⟨rfl, rfl⟩) (List.append_nil _).symm (fun _ => rfl) nofun
    rw [List.append_nil] at this
    exact ⟨_, _, rfl, this⟩
  rcases ha with ha | rfl
  case inr => exact stop _
  rcases hw with ⟨ho, ht⟩ | ⟨E, hg, hs, hE⟩
  · obtain ⟨b, hb, hd⟩ := ht.byte
    obtain ⟨s, x, P', q', rfl, c1, ⟨s', c2, rfl⟩, c3, c4, c5, -, c7⟩ := write_one hP h2 hq ht.rax ht.rdi ht.rdx hb (calls_of hq ht.at_ ha)
    have := h.moved (p' := { p with cpu := s }) (q' := { G.kid j with cpu := s' }) (new := []) (pp := some P') hj
      (.inr ⟨P, P', hP, rfl, c3, c4, c5, ho, rfl, c7.imp id fun h => ⟨b, h, hd.imp (fun h => by rw [h]; rfl) id⟩⟩) (List.append_nil _).symm (fun _ => rfl) fun _ _ _ =>
        ⟨c1, by unfold KidOk; rw [ite_eq_right (by simp)]; exact ht.after _ x _ ⟨s', c2, rfl⟩⟩
    rw [List.append_nil] at this
    exact ⟨_, _, rfl, this⟩
  · rcases ((hg k _ p hs).2 a ha).quieted with ⟨x, rfl⟩ | ⟨p', q', new, rfl, c1, c2, c3⟩
    · exact stop x
    · have same : j ∉ G.owe → q'.reads = (G.kid j).reads := (hE q' c3).1 (Nat.succ_ne_zero n)
      exact ⟨_, _, rfl, h.moved (q' := q') hj (.inl ⟨rfl, rfl⟩) c2 (fun ho => by simpa [c2] using same ho) fun _ P'' hP' => by
        cases hP.symm.trans hP'; exact ⟨c1, (hE q' c3).2 (Decidable.byContradiction fun x => x (.inl (same fun y => x (.inr y))))⟩⟩

def feet (pp : Option Pipe) : Option (Nat × Nat) := pp.map fun P => (P.one, P.other)

theorem feet_of {pp pp' : Option Pipe} (h : feet pp' = feet pp) {P' : Pipe} (hP : pp' = some P') : ∃ P, pp = some P ∧ P.one = P'.one ∧ P.other = P'.other := by
  subst hP
  cases pp with
  | none => cases h
  | some P => obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨P, rfl, h1.symm, h2.symm⟩

/-- A step of the first process. -/
theorem Inv.near (h : Inv img e R (n + 1) k G) {pp : Option Pipe} {s : Nat} {reads : List ReadEv} {reported : Bytes} {failed : Bool} (hp : G.kids = 0 ∨ feet pp = feet k.pipe) (hs : s ≤ 1)
    (hg : ∀ P, pp = some P → P.given.length + G.owe.length ≤ G.kids + s ∧
      ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ b.toNat < G.kids ∧ b.toNat ∉ G.owe ∧ G.D b.toNat (G.kid b.toNat).reads)
    (hf : p'.ended = none → As p' q' ∧ reads = q'.reads ++ G.late ∧ reported = q'.reported ∧ (failed = true → torn ∈ q'.guards))
    (good : ∃ x, G.run x ∧ (⟨reads, reported, p'.ended.getD .killed⟩ : Run) = ⟨x.reads ++ G.late, x.reported, x.exit⟩) (hm : Mode img e R n pp { G with q := q', said := s }) :
    Inv img e R n { procs := k.procs.set 0 p', pipe := pp, reads, reported, failed } { G with q := q', said := s } := by
  have h := h.less
  have h0 : (k.procs.set 0 p')[0]? = some p' := by rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (by rw [h.len]; omega)]
  refine ⟨by rw [List.length_set]; exact h.len, ⟨h.few.1, hs⟩, h.owe, ?_, fun j p P' h1 h2 => ?_, hg, fun p hp => ?_, by rw [run_of h0]; exact good, hm⟩
  · rcases h.pipe with h1 | ⟨P, h1, h2, h3⟩
    · exact .inl h1
    · refine hp.imp id fun hp => ?_
      obtain ⟨P', h4, h5, h6⟩ := feet_of hp.symm h1
      exact ⟨P', h4, h5 ▸ h2, h6 ▸ h3⟩
  · rcases runs_set rfl h1 with ⟨h3, -⟩ | ⟨-, h4⟩
    · exact absurd h3 (Nat.succ_ne_zero j)
    · have hj : j < G.kids := by have := (List.getElem?_eq_some_iff.1 h4.1).1; have := h.len; omega
      obtain ⟨P, h5, -, h6⟩ := feet_of (hp.resolve_left (by omega)) h2
      exact h6 ▸ h.kid j p P h4 h5
  · cases h0.symm.trans hp.1; exact hf hp.2

/-- What the first process does next: a step of its own, or a call for its workers. -/
inductive Next (img : Bytes) (e : Elf) (R : Run → Prop) (n : Nat) (pp : Option Pipe) (G : Ghost) : Prop
  | plain {S : Proc → Prop} : Goes img e G.run S G.q → Mute G.run ∨ Low pp ∧ G.late = [] → (∀ q', S q' → (n ≠ 0 → G.run q'.killed) ∧ Mode img e R n pp { G with q := q' }) → Next img e R n pp G
  | call {l : List ReadEv} {g : Heard} : G.run = (Still l fun _ => False).run → Cpu.fetch img e G.q.pc = some .syscall → Call img e G.D (Boss img e R G.D l n) G.kids g G.q → Link g pp G → Next img e R n pp G

theorem Inv.next (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Inv img e R (n + 1) k G) (hr : k.Runs 0 p) : ∃ G', Inv img e R (n + 1) k G' ∧ Next img e R n k.pipe G' := by
  have alone : ∀ {G H}, G.run = R → G.owe = [] → G.late = [] → Low k.pipe → (∀ q, H q → G.kids = 0 ∧ k.pipe = none ∧ (Before img e R).hand q) → Goes img e R (Safe img e ⟨R, H⟩ n) G.q →
      Next img e R n k.pipe G := fun {G H} h1 h2 h3 h4 h5 h6 => .plain (h1 ▸ h6) (.inr ⟨h4, h3⟩) fun q' hq => ⟨fun hn => by
        cases n with
        | zero => exact absurd rfl hn
        | succ n => rw [h1]; exact hq.1, .alone h1 h2 h3 h4 h5 hq⟩
  have crew : ∀ {G l g}, Inv img e R (n + 1) k G → G.run = (Still l fun _ => False).run → Boss img e R G.D l (n + 1) G.kids g G.q → Link g k.pipe G → ∃ G', Inv img e R (n + 1) k G' ∧ Next img e R n k.pipe G' :=
    fun {G l g} h h1 h2 h3 => by
      obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
      rcases h2.2 with hb | ⟨hf, hc⟩ | hg
      · have hd : ∀ i < G.kids, i ∉ G.owe ∧ G.D i (G.kid i).reads := fun i hi => by
          have hi' : (UInt8.ofNat i).toNat = i := by rw [UInt8.toNat_ofNat']; have := h.few; omega
          obtain ⟨P, hP, hb⟩ := h3.heard _ (hb.all i hi)
          have := (h.given P hP).2 _ hb
          rw [hi'] at this
          have := h.few
          rcases ‹_ ∨ _ ∨ _› with x | x | x
          · omega
          · omega
          · exact x.2
        have owe : G.owe = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => (hd i (h.owe i hi)).1 hi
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
        have hn := hb.next G.late ⟨fun i => (G.kid i).reads, h3.reads, fun i hi => (hd i hi).2⟩
        have q0 : G.q.reported = [] := h2.1.2.1
        refine ⟨{ G with run := R, q := { G.q with reads := G.q.reads ++ G.late }, late := [] },
          { h with first := fun p hp => ?_, good := ⟨_, hR (G.q.reads ++ G.late) .killed nofun, ?_⟩, mode := .alone rfl owe rfl low (H := fun _ => False) nofun hn }, alone rfl owe rfl low nofun (hn.2.resolve_left id)⟩
        · obtain ⟨b1, b2, b3, b4⟩ := h.first p hp
          exact ⟨⟨b1.cpu, b1.guards⟩, b2.trans (List.append_nil _).symm, b3, b4⟩
        · rw [run_of hr.1, hr.2, a1, a2, q0, List.append_nil]; rfl
      · exact ⟨G, h, .call h1 hf hc h3⟩
      · exact ⟨G, h, .plain (h1 ▸ hg) (.inl (h1 ▸ still_mute)) fun q' hq => ⟨fun hn => by
          cases n with
          | zero => exact absurd rfl hn
          | succ n => rw [h1]; exact hq.1, .crew h1 hq ⟨h3.pipe, h3.said, h3.left, h3.heard, h3.reads⟩⟩⟩
  cases h.mode with
  | alone h1 h2 h3 h4 h5 h6 =>
    rcases h6.2 with hh | hh
    · obtain ⟨k0, hP, D, l, hb⟩ := h5 _ hh
      obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
      refine crew (G := { G with D := D, run := (Still l fun _ => False).run, said := 0 }) (g := {}) { h with few := ⟨h.few.1, Nat.zero_le _⟩, kid := fun _ _ P _ hP' => ?_, given := fun P hP' => ?_, good := ⟨_, (hb 1).1, ?_⟩, mode := ?_ } rfl (by dsimp only; rw [k0]; exact hb _) ?_
      · rw [hP] at hP'; cases hP'
      · rw [hP] at hP'; cases hP'
      · rw [run_of hr.1, hr.2, a1, a2]; rfl
      all_goals have hl : Link {} k.pipe { G with D := D, run := (Still l fun _ => False).run, said := 0 } := ⟨by rw [hP]; rfl, fun _ => rfl, nofun, nofun, fun r => ⟨by rw [h3]; exact nofun, fun ⟨_, h, _⟩ => by dsimp only at h; omega⟩⟩
      · exact .crew rfl (by dsimp only; rw [k0]; exact hb _) hl
      · exact hl
    · exact ⟨G, h, alone h1 h2 h3 h4 h5 hh⟩
  | crew h1 h2 h3 => exact crew h h1 h2 h3

theorem Inv.first_step (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Inv img e R (n + 2) k G) (hr : k.Runs 0 p) (ha : Cpu.Acts img e k 0 p a ∨ a = .stop .killed k) :
    ∃ k' G', a.moment k 0 p = .live k' ∧ Inv img e R (n + 1) k' G' := by
  obtain ⟨G, h, hn⟩ := h.next hR hr
  obtain ⟨hq, a1, a2, a3⟩ := h.first p hr
  have stop : ∀ {x out}, G.run ⟨G.q.reads, out, x⟩ → Inv img e R (n + 1) { k with procs := k.procs.set 0 { p with ended := some x }, reported := out } G := fun {x out} hx =>
    h.near (s := G.said) (q' := G.q) (.inr rfl) h.few.2 h.given nofun ⟨_, hx, by rw [a1]; rfl⟩ h.mode.less
  have good : G.run G.q.killed := by
    obtain ⟨x, h1, h2⟩ := h.good
    rw [run_of hr.1, hr.2, a1, a2] at h2
    injection h2 with b1 b2 b3
    have : G.q.killed = x := by unfold Proc.killed; rw [List.append_cancel_right b1, b2, show Exit.killed = x.exit from b3]
    exact this ▸ h1
  rcases ha with ha | rfl
  case inr => exact ⟨_, G, rfl, by have := stop good; rwa [← a2] at this⟩
  cases hn with
  | plain h1 h2 h3 =>
    cases (h1 k 0 p ⟨hq, fun h => absurd rfl h, h2.imp id fun h => h.1.free, fun _ => a3⟩).2 a ha with
    | stop hx => exact ⟨_, G, rfl, by have := stop hx; rwa [← a2] at this⟩
    | left _ hx => exact ⟨_, G, rfl, stop hx⟩
    | @on p' q' new out f c1 c2 c3 c4 c5 c6 _ c7 =>
      obtain ⟨d1, d2⟩ := h3 _ c7
      have d1 := d1 (Nat.succ_ne_zero n)
      have none : new = [] ∨ G.late = [] := h2.imp (fun h2 => List.append_cancel_left (c3.symm.trans ((h2 _ _ d1 good).1.trans (List.append_nil _).symm))) (·.2)
      have hn : k.reads ++ new = q'.reads ++ G.late := by rw [a1, c3]; rcases none with h | h <;> simp [h]
      exact ⟨_, _, rfl, h.near (s := G.said) (.inr rfl) h.few.2 h.given (fun _ => ⟨c1, hn, by rw [a2, c4], c6 rfl⟩) ⟨_, d1, by dsimp only; rw [c2, hr.2, a2, ← c4, hn]; rfl⟩ d2⟩
  | @call l g h1 h2 h3 h4 =>
    replace ha := calls_of hq h2 ha
    have go : ∀ {pp : Option Pipe} {s} {g' : Heard} {s' : Cpu.State} {q' x m}, Resumes G.q q' x m → As { p with cpu := s' } q' → (G.kids = 0 ∨ feet pp = feet k.pipe) → s ≤ 1 →
        (∀ P, pp = some P → P.given.length + G.owe.length ≤ G.kids + s ∧
          ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ b.toNat < G.kids ∧ b.toNat ∉ G.owe ∧ G.D b.toNat (G.kid b.toNat).reads) →
        Boss img e R G.D l (n + 1) G.kids g' q' → Link g' pp { G with said := s } → ∃ G', Inv img e R (n + 1) { k with procs := k.procs.set 0 { p with cpu := s' }, pipe := pp } G' :=
      fun ⟨_, _, e⟩ c2 c3 c4 c5 c6 c7 => ⟨_, h.near c3 c4 c5 (fun _ => ⟨c2, by subst e; exact a1, by subst e; exact a2, by subst e; exact a3⟩)
        ⟨_, good, by dsimp only; rw [hr.2, a1, a2]; rfl⟩ (.crew h1 c6 ⟨c7.pipe, c7.said, c7.left, c7.heard, c7.reads⟩)⟩
    clear stop
    obtain ⟨_, gp, en⟩ := p
    cases hq.cpu
    cases h3 with
    | wait b1 b2 b3 b4 b5 b6 =>
      unfold Cpu.Calls Cpu.Wait at ha
      simp only [b1] at ha
      rw [ite_eq_left ⟨by trivial, b2, b3, b4, b5⟩] at ha
      obtain ⟨x, s', hs, rfl⟩ := ha
      obtain ⟨q', r1, r2⟩ := resumes_as (m := G.q.cpu.mem) hq hs
      obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) h.few.2 h.given (b6 _ _ r1) h4
      exact ⟨_, G', rfl, h'⟩
    | pipe b0 b1 b2 b3 b4 b5 =>
      have hP : k.pipe = none := by have := h4.pipe; rw [b2] at this; simpa using this.symm
      unfold Cpu.Calls Cpu.MakePipe at ha
      simp only [b1] at ha
      rw [ite_eq_left ⟨by trivial, by rw [hP]; rfl, b3⟩] at ha
      obtain ⟨x, s', bs, hl, hs, ⟨rfl, rfl⟩ | ⟨hx, rfl⟩⟩ := ha <;> obtain ⟨q', r1, r2⟩ := resumes_as hq hs
      · obtain ⟨G', h'⟩ := go (pp := some { one := Cpu.le (bs.take 4), other := Cpu.le (bs.drop 4) }) r1 r2 (.inl b0) h.few.2 (fun P hP' => (by
            cases hP'
            rw [show G.owe = [] from List.eq_nil_iff_forall_not_mem.2 fun i hi => by have := h.owe i hi; omega]
            exact ⟨Nat.zero_le _, nofun⟩)) (b4 bs q' hl r1) ⟨rfl, h4.said, fun hs => (h4.left hs).elim fun _ h => (nomatch hP.symm.trans h.1), fun b hb => (h4.heard b hb).elim fun _ h => (nomatch hP.symm.trans h.1), h4.reads⟩
        exact ⟨_, G', rfl, h'⟩
      · obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) h.few.2 h.given (b5 x bs q' hl r1 hx) h4
        exact ⟨_, G', rfl, h'⟩
    | say b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 =>
      obtain ⟨P, hP, e1, e2⟩ := feet_of (show feet (some ⟨_, _, [], 0⟩) = feet k.pipe from b2.symm.trans h4.pipe) rfl
      obtain ⟨s', x, P', q', rfl, r2, r1, c3, c4, c5, c6, c7⟩ := write_one hP (e2 ▸ b3) hq b1 (b4.trans e2.symm) b5 b7 ha
      obtain ⟨g1, g2⟩ := h.given P hP
      have h0 := h4.said b6
      have hf : feet (some P') = feet k.pipe := by rw [hP]; unfold feet; simp only [Option.map_some, c3, c4]
      have hg : ∀ Q, some P' = some Q → Q.given.length + G.owe.length ≤ G.kids + 1 ∧
          ∀ b ∈ Q.given, b.toNat = 255 ∨ b.toNat = 254 ∨ b.toNat < G.kids ∧ b.toNat ∉ G.owe ∧ G.D b.toNat (G.kid b.toNat).reads := fun Q hQ => by
        cases hQ
        rcases c7 with c7 | c7 <;> rw [c7]
        · exact ⟨by omega, g2⟩
        · exact ⟨by rw [List.length_append, List.length_singleton]; omega, fun c hc => (List.mem_append.1 hc).elim (g2 c) fun hc => .inl (List.mem_singleton.1 hc ▸ b8)⟩
      have heard : ∀ b ∈ g.heard, ∃ Q, some P' = some Q ∧ b ∈ Q.given := fun b hb => by
        obtain ⟨Q, x1, x2⟩ := h4.heard b hb
        cases hP.symm.trans x1
        exact ⟨P', rfl, by rcases c7 with c7 | c7 <;> rw [c7]; exact x2; exact List.mem_append_left _ x2⟩
      rcases c6 with ⟨rfl, c6⟩ | c6
      · obtain ⟨G', h'⟩ := go r1 r2 (.inr hf) (Nat.le_refl 1) hg (b9 q' r1) ⟨h4.pipe.trans hf.symm, nofun, fun _ => ⟨P', rfl, c6⟩, heard, h4.reads⟩
        exact ⟨_, G', rfl, h'⟩
      · obtain ⟨G', h'⟩ := go r1 r2 (.inr hf) (Nat.le_refl 1) hg (b10 x q' r1 c6) ⟨h4.pipe.trans hf.symm, nofun, nofun, heard, h4.reads⟩
        exact ⟨_, G', rfl, h'⟩
    | hear b1 b2 b3 b4 b5 b6 b7 =>
      obtain ⟨P, hP, e1, e2⟩ := feet_of (show feet (some ⟨_, _, [], 0⟩) = feet k.pipe from b2.symm.trans h4.pipe) rfl
      unfold Cpu.Calls Cpu.ReadPipe at ha
      simp only [b1] at ha
      rw [b3.trans e1.symm, (ends_of hP).1] at ha
      dsimp only at ha
      rw [ite_eq_left b5] at ha
      obtain ⟨got, rest, x, s', hl, hs, ⟨rfl, hx, rfl⟩ | ⟨hx, rfl⟩⟩ := ha <;> obtain ⟨q', r1, r2⟩ := resumes_as hq hs
      · obtain ⟨G', h'⟩ := go (pp := some { P with left := P.left - got.length }) r1 r2 (.inr (by rw [hP]; rfl)) h.few.2 (fun Q hQ => by cases hQ; exact h.given P hP) (b6 got rest q' hl r1)
          ⟨h4.pipe.trans (by rw [hP]; rfl), nofun, nofun, fun b hb => ⟨_, rfl, hx hb⟩, h4.reads⟩
        exact ⟨_, G', rfl, h'⟩
      · obtain ⟨G', h'⟩ := go (pp := some { P with left := 0 }) r1 r2 (.inr (by rw [hP]; rfl)) h.few.2 (fun Q hQ => by cases hQ; exact h.given P hP) (b7 _ x q' r1 hx)
          ⟨h4.pipe.trans (by rw [hP]; rfl), nofun, nofun, fun b hb => (h4.heard b hb).elim fun Q x => ⟨_, rfl, by cases hP.symm.trans x.1; exact x.2⟩, h4.reads⟩
        exact ⟨_, G', rfl, h'⟩
    | fork b1 b2 b3 b4 b5 b6 b7 b8 =>
      obtain ⟨P, hP, e1, e2⟩ := feet_of (show feet (some ⟨_, _, [], 0⟩) = feet k.pipe from b2.symm.trans h4.pipe) rfl
      unfold Cpu.Calls Cpu.Fork at ha
      simp only [b1] at ha
      try rw [ite_eq_left (by trivial)] at ha
      obtain ⟨x, s', hs, ⟨hx, rfl⟩ | ⟨s'', hx, hx', hs', rfl⟩⟩ := ha <;> obtain ⟨q', r1, r2⟩ := resumes_as (m := G.q.cpu.mem) hq hs
      · obtain ⟨G', h'⟩ := go r1 r2 (.inr rfl) h.few.2 h.given (b8 x q' r1 hx) h4
        exact ⟨_, G', rfl, h'⟩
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
        refine ⟨_, { G with q := q', kids := G.kids + 1, kid := fun i => if i = G.kids then { q'' with reads := [] } else G.kid i, owe := G.kids :: G.owe }, rfl,
          ⟨by simp; omega, ⟨by dsimp only; omega, h.few.2⟩, fun j hj => ?_, .inr ⟨P, hP, e1 ▸ b3, e2 ▸ b4⟩, fun j p₁ Q h5 h6 => ?_, fun Q hQ => ?_, fun p₁ h5 => ?_, ⟨_, good, ?_⟩, .crew h1 (b7 x q' r1 hx hx') ⟨h4.pipe, h4.said, h4.left, h4.heard, fun r => ?_⟩⟩⟩
        · rcases List.mem_cons.1 hj with rfl | hj
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (h.owe j hj)
        · rcases pr h5.1 with ⟨h7, -⟩ | ⟨h7, rfl⟩ | ⟨-, h7, h8⟩
          · cases h7
          · obtain rfl : j = G.kids := by omega
            cases hP.symm.trans h6
            dsimp only
            unfold KidOk
            rw [ite_eq_left rfl, ite_eq_left (List.mem_cons_self ..), e2]
            exact ⟨⟨t2.cpu, t2.guards⟩, b6 q'' t1 _⟩
          · have := h.less.kid j p₁ Q ⟨h8, h5.2⟩ h6
            dsimp only
            unfold KidOk at this ⊢
            rw [kid (by omega)]
            simpa only [List.mem_cons, show j ≠ G.kids by omega, false_or] using this
        · obtain ⟨g1, g2⟩ := h.given Q hQ
          refine ⟨by rw [List.length_cons]; dsimp only; omega, fun b hb => (g2 b hb).imp id (.imp id fun ⟨x1, x2, x3⟩ => ⟨by dsimp only; omega, ?_, by dsimp only; rw [kid x1]; exact x3⟩)⟩
          exact fun h => (List.mem_cons.1 h).elim (by omega) x2
        · obtain ⟨h7, h7'⟩ | ⟨h7, -⟩ | ⟨h7, -⟩ := pr h5.1
          · subst h7'
            obtain ⟨_, _, e⟩ := r1
            exact ⟨r2, by subst e; exact a1, by subst e; exact a2, by subst e; exact a3⟩
          · cases h7
          · cases h7
        · have h0 : (k.procs.set 0 ⟨s', gp, en⟩ ++ [⟨s'', gp, en⟩])[0]? = some ⟨s', gp, en⟩ := by
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_set, ite_eq_left rfl, ite_eq_left (by omega)]
          rw [run_of h0]
          dsimp only
          rw [show en = none from hr.2, a1, a2]; rfl
        · rw [h4.reads]
          exact ⟨fun ⟨j, x1, x2⟩ => ⟨j, Nat.lt_succ_of_lt x1, by dsimp only; rw [kid x1]; exact x2⟩, fun ⟨j, x1, x2⟩ => by
            dsimp only at x1 x2
            by_cases hj : j = G.kids
            · rw [ite_eq_left hj] at x2; cases x2
            · rw [ite_eq_right hj] at x2; exact ⟨j, by omega, x2⟩⟩

theorem Inv.step (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Inv img e R (n + 2) k G) {m : Cpu.Moment} (hm : Cpu.Moves img e k m) : ∃ k' G', m = .live k' ∧ Inv img e R (n + 1) k' G' := by
  have key : ∀ {i p} {a : After}, k.Runs i p → Cpu.Acts img e k i p a ∨ a = .stop .killed k → ∃ k' G', a.moment k i p = .live k' ∧ Inv img e R (n + 1) k' G' := fun {i p a} hr ha => by
    cases i with
    | zero => exact h.first_step hR hr ha
    | succ j => exact h.kid_step hr ha
  cases hm with
  | act hr ha => exact key hr (.inl ha)
  | kill hr => exact key hr (.inr rfl)

theorem Inv.free (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Inv img e R (n + 1) k G) (hr : ∃ i p, k.Runs i p) : ∃ i p, k.Runs i p ∧ ¬ Cpu.Waits img e k i p := by
  have full : ∀ {G P r}, Inv img e R (n + 1) k G → k.ends r = some P → ¬ 4096 < P.given.length + 1 := fun {_ P _} h hP => by
    have := (h.given P (Kernel.ends_pipe hP)).1; have := h.few; omega
  by_cases hj : ∃ j p, k.Runs (j + 1) p
  · obtain ⟨j, p, hr⟩ := hj
    refine ⟨_, p, hr, ?_⟩
    obtain ⟨P, -, -, -, hq, ⟨-, ht⟩ | ⟨E, hg, hs, -⟩⟩ := h.worker hr
    · rintro ⟨-, hw⟩
      rw [hq.cpu] at hw
      simp only [ht.rax, ht.rdx] at hw
      obtain ⟨_, h1, h2⟩ := hw
      exact full h h1 h2
    · exact (hg k _ p hs).1
  · obtain ⟨i, p, hr⟩ := hr
    obtain rfl : i = 0 := by cases i with
      | zero => rfl
      | succ j => exact absurd ⟨j, p, hr⟩ hj
    refine ⟨0, p, hr, ?_⟩
    obtain ⟨G, h, hn⟩ := h.next hR hr
    obtain ⟨hq, -, -, a3⟩ := h.first p hr
    cases hn with
    | plain h1 h2 => exact (h1 k 0 p ⟨hq, fun h => absurd rfl h, h2.imp id fun h => h.1.free, fun _ => a3⟩).1
    | call h1 h2 h3 h4 =>
      rintro ⟨-, hw⟩
      rw [hq.cpu] at hw
      cases h3 with
      | pipe _ b1 | fork b1 => simp only [b1] at hw
      | wait b1 =>
        simp only [b1] at hw
        obtain ⟨j, p', h2, h3⟩ := hw
        cases j with
        | zero => exact h2 rfl
        | succ j => exact hj ⟨j, p', h3⟩
      | say b1 _ _ _ b5 =>
        simp only [b1, b5] at hw
        obtain ⟨_, h1, h2⟩ := hw
        exact full h h1 h2
      | hear b1 _ _ b4 =>
        simp only [b1] at hw
        obtain ⟨P, h1, h2⟩ := hw
        obtain ⟨P', h3, h5⟩ := h4.left b4
        cases (Kernel.ends_pipe h1).symm.trans h3
        omega

theorem live (he : elf? img = some e) (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : ∀ n p, Loads img e p → Safe img e (Before img e R) n p) {w : Cpu.Moment} (hw : Cpu.Leads img w) :
    ∃ k, w = .live k ∧ ∀ n, ∃ G, Inv img e R (n + 1) k G := by
  induction hw with
  | unknown h' => rw [he] at h'; cases h'
  | @start _ s h' hl =>
    cases he.symm.trans h'
    refine ⟨_, rfl, fun n => ⟨{ D := fun _ _ => False, run := R, q := ⟨s, [], [], []⟩ }, rfl, ⟨Nat.zero_le _, Nat.zero_le _⟩, nofun, .inl rfl, nofun, nofun, fun p hp => ?_, ⟨_, hR [] .killed nofun, rfl⟩,
      .alone (H := (Before img e R).hand) rfl rfl rfl (.inl rfl) (fun q hq => ⟨rfl, rfl, hq⟩) (h _ _ ⟨hl, rfl, rfl, rfl⟩)⟩⟩
    cases hp.1
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, nofun⟩
  | step h' _ hm ih =>
    cases he.symm.trans h'
    obtain ⟨k, hk, ih⟩ := ih
    cases hk
    obtain ⟨k', _, rfl, -⟩ := (ih 1).choose_spec.step hR hm
    exact ⟨k', rfl, fun n => by obtain ⟨_, G', e, h⟩ := (ih (n + 1)).choose_spec.step hR hm; cases e; exact ⟨G', h⟩⟩

/-- Every run is one of `R`, nothing undescribed happens, and nobody waits for ever. -/
theorem sound (he : elf? img = some e) (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : ∀ n p, Loads img e p → Safe img e (Before img e R) n p) :
    (∀ x, Cpu.Performs img x → R x) ∧ Cpu.Progresses img := by
  have nowild : ¬ Cpu.Leads img .wild := fun hw => by obtain ⟨_, h, _⟩ := live he hR h hw; cases h
  refine ⟨fun x hx => ?_, nowild, fun e' k he' hw hr => ?_⟩
  · obtain ⟨k, hw, rfl⟩ := hx.resolve_right nowild
    obtain ⟨_, hk, h⟩ := live he hR h hw
    cases hk
    obtain ⟨G, h⟩ := h 0
    obtain ⟨x, h1, h2⟩ := h.good
    rw [h2]
    cases h.mode with
    | alone h3 _ h4 => rw [h4, List.append_nil]; exact h3 ▸ h1
    | crew h3 => rw [h3] at h1; rw [h1.2.1]; exact hR _ _ h1.2.2
  · cases he.symm.trans he'
    obtain ⟨_, hk, h⟩ := live he hR h hw
    cases hk
    exact (h 0).choose_spec.free hR hr

end Soulgem.X86.One
