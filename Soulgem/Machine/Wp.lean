import Soulgem.Machine.Linux

set_option autoImplicit true

/-! Proof rules. `Safe p`: every run of `p` ends, and in `R`. `p` may be killed at any time, so a fault needs no care.
`Yields x W s Q`: `x` faults or its result has `Q`. -/

namespace Soulgem.X86

open Cpu (Mem Word World Known fetch)

def Elf.addr (e : Elf) (off : Nat) : Word := e.base.plus off

/-- What a run may look like (`run`), and the states in which the code passes control to code proved elsewhere (`hand`). -/
structure Ends where
  run : Run → Prop
  hand : Proc → Prop := fun _ => False

instance : CoeFun Ends fun _ => Run → Prop := ⟨Ends.run⟩

instance : Coe (Run → Prop) Ends := ⟨fun R => ⟨R, fun _ => False⟩⟩

section
variable (img : Bytes) (e : Elf) (R : Ends)

/-- One step of `q`, which waits for no other process, leads to `S`. -/
def Goes (R : Run → Prop) (S : Proc → Prop) (q : Proc) : Prop :=
  ∀ k i p, Sees R k i p q → ¬ Cpu.Waits img e k i p ∧ ∀ a, Cpu.Acts img e k i p a → Then R S k i p q a

/-- `q` ends in `R`, whatever happens: the least set that holds what is handed over and what leads into the set. -/
def Safe (q : Proc) : Prop := ∀ S : Proc → Prop, (∀ q, R q.killed → R.hand q ∨ Goes img e R S q → S q) → S q

variable {img e R}

theorem Goes.mono {R R' : Run → Prop} {S S' : Proc → Prop} {q : Proc} (hR : ∀ x, R' x → R x) (hR' : ∀ x, R x → R' x) (hS : ∀ q, S q → S' q) (h : Goes img e R S q) : Goes img e R' S' q := fun k i p hs =>
  have h := h k i p ⟨hs.as, fun h x hx => hs.place h x (hR' x hx), hs.low.imp (fun h x y hx hy => h x y (hR' x hx) (hR' y hy)) id, hs.failed, hs.file⟩
  ⟨h.1, fun a ha => (h.2 a ha).mono hR' hS⟩

theorem Safe.mk {q : Proc} (hk : R q.killed) (h : R.hand q ∨ Goes img e R (Safe img e R) q) : Safe img e R q := fun S hS =>
  hS q hk (h.imp id (.mono (fun _ => id) (fun _ => id) fun _ h => h S hS))

theorem Safe.out {q : Proc} (h : Safe img e R q) : R q.killed ∧ (R.hand q ∨ Goes img e R (Safe img e R) q) :=
  h (fun q => R q.killed ∧ (R.hand q ∨ Goes img e R (Safe img e R) q)) fun _ hk h => ⟨hk, h.imp id (.mono (fun _ => id) (fun _ => id) fun _ h => .mk h.1 h.2)⟩

theorem Safe.ind {S : Proc → Prop} {q : Proc} (h : Safe img e R q)
    (hS : ∀ q, R q.killed → R.hand q ∨ Goes img e R (fun q => Safe img e R q ∧ S q) q → S q) : S q :=
  (h (fun q => Safe img e R q ∧ S q) fun q hk h => ⟨.mk hk (h.imp id (.mono (fun _ => id) (fun _ => id) fun _ h => h.1)), hS q hk h⟩).2

theorem Safe.op {l : Nat} {x : Cpu.Instr} {q : Proc} (hf : fetch img e q.pc = some (.op x l)) (hk : R q.killed)
    (h : ∀ W, Fits e q.guards W → ∀ s, x.run W { q.cpu with pc := q.pc + .ofNat 64 l } = some ((), s) → Safe img e R { q with cpu := s }) : Safe img e R q := by
    refine .mk hk (.inr fun k i p hs => ?_)
    have hf : fetch img e p.cpu.pc = _ := (congrArg (fetch img e ·.pc) hs.as.cpu).trans hf
    refine ⟨fun hw => (by cases hf.symm.trans hw.1), fun a ha => ?_⟩
    cases ha with
    | next h' hW hx =>
      cases hf.symm.trans h'
      rw [hs.as.cpu] at hx
      exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (h _ (fun w x => (hW w x).trans (or_congr_left (by rw [hs.as.guards]; exact bare_has))) _ hx)
    | fault => exact .stop hk
    | lost h' | call h' => cases hf.symm.trans h'

theorem Safe.call {c : Nat} {q : Proc} (hf : fetch img e q.pc = some .syscall) (hk : R q.killed) (h1 : q.cpu.rax.toNat = c) (hc : c ≠ 0 ∧ c ≠ 61 ∧ (c = 1 → q.cpu.rdi = 1 ∧ ¬ Mute R.run))
    (h : ∀ k i p a, Sees R.run k i p q → p.cpu = q.cpu → Cpu.Calls e k i p a → Then R.run (Safe img e R) k i p q a) : Safe img e R q := by
    refine .mk hk (.inr fun k i p hs => ?_)
    have hf : fetch img e p.cpu.pc = _ := (congrArg (fetch img e ·.pc) hs.as.cpu).trans hf
    refine ⟨fun ⟨_, hw⟩ => ?_, fun a ha => ?_⟩
    · rw [hs.as.cpu, h1] at hw
      split at hw
      · exact hc.1 rfl
      · obtain ⟨h2, h3⟩ := hc.2.2 rfl
        have := (hs.low.resolve_left h3).2.2
        obtain ⟨_, h4, _⟩ := hw
        rw [h2] at h4
        rw [show k.ends 1 = _ from h4] at this; cases this
      · exact hc.2.1 rfl
      · exact hw
    · cases ha with
      | call _ ha => exact h k i p a hs hs.as.cpu ha
      | lost h' | next h' | fault h' => cases hf.symm.trans h'

section
variable {q : Proc} (hf : fetch img e q.pc = some .syscall) (hk : R q.killed)
include hf hk

theorem Safe.exit (h1 : q.cpu.rax.toNat = 231) (h : R ⟨q.reads, q.reported, .code (q.cpu.rdi.toNat % 256)⟩) (h0 : q.cpu.rdi.toNat % 256 = 0 → torn ∉ q.guards)
    (err : ∀ a q', isError a → Resumes q q' a q.cpu.mem → Safe img e R q') : Safe img e R q := .call hf hk h1 ⟨by decide, by decide, nofun⟩ fun k i p a hs hc ha => by
  unfold Cpu.Calls Cpu.Leave at ha
  simp only [hc, h1] at ha
  rcases ha with rfl | ⟨h2, h3, h4, -⟩ | ⟨a, s, he, hr, rfl⟩
  · exact .stop h
  · exact absurd (hs.failed h2 h3) (h0 (Exit.code.inj h4))
  · exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (err a _ he ⟨s, hr, rfl⟩)

theorem Safe.pread (h1 : q.cpu.rax.toNat = 17) (h2 : q.cpu.rdi = 0) (h3 : Cpu.Writable e q.cpu.mem q.cpu.rsi q.cpu.rdx.toNat) (hR : ¬ Mute R.run)
    (good : ∀ got rest q', got.length + rest.length ≤ q.cpu.rdx.toNat → Resumes { q with reads := q.reads ++ [⟨q.cpu.r10.toNat, q.cpu.rdx.toNat, got⟩] } q' (.ofNat 64 got.length)
      (Cpu.fill q.cpu.mem q.cpu.rsi (got ++ rest)) → Safe img e R q')
    (bad : ∀ bs a q', bs.length ≤ q.cpu.rdx.toNat → isError a → Resumes q q' a (Cpu.fill q.cpu.mem q.cpu.rsi bs) → Safe img e R q') : Safe img e R q := .call hf hk h1 ⟨by decide, by decide, nofun⟩ fun k i ⟨_, gp, en⟩ a hs hc ha => by
  cases hc
  unfold Cpu.Calls Cpu.ReadInput at ha
  simp only [h1] at ha
  rw [if_pos h2, if_pos (hs.low.resolve_left hR).2.1, if_pos ⟨(hs.low.resolve_left hR).1, h2, h3⟩] at ha
  obtain ⟨got, rest, a, s, hl, hr, ⟨rfl, rfl⟩ | ⟨he, rfl⟩⟩ := ha
  · have := Then.on (R := R.run) (S := Safe img e R) (k := k) (i := i) (q := q) (q' := { q with cpu := s, reads := q.reads ++ [⟨q.cpu.r10.toNat, q.cpu.rdx.toNat, got⟩] }) (p := ⟨q.cpu, gp, en⟩) (p' := ⟨s, gp, en⟩) (new := [⟨q.cpu.r10.toNat, q.cpu.rdx.toNat, got⟩]) (out := []) (f := k.failed)
      ⟨rfl, hs.as.guards⟩ rfl rfl (List.append_nil _).symm (fun _ => ⟨rfl, rfl⟩) hs.failed (fun _ _ => rfl) (.refl _) (good got rest _ hl ⟨s, hr, rfl⟩)
    simpa using this
  · exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (bad _ a _ (by rwa [List.length_append]) he ⟨s, hr, rfl⟩)

/-- `close` and `pwrite64` on the memory file, whose number the process knows. -/
theorem Safe.file (h1 : q.cpu.rax.toNat = 3 ∨ q.cpu.rax.toNat = 18) (h2 : fileOf q.guards = some q.cpu.rdi) (h : ∀ a q', Resumes q q' a q.cpu.mem → Safe img e R q') : Safe img e R q := by
  have calls : ∀ c, q.cpu.rax.toNat = c → c = 3 ∨ c = 18 → Safe img e R q := fun c hq h1 => .call hf hk hq (by omega) fun k i p a hs hc ha => by
    unfold Cpu.Calls at ha
    simp only [hc, hq] at ha
    have hf := hs.file _ h2
    have hf' : k.file = some p.cpu.rdi.toNat := hc ▸ hf
    replace ha : Cpu.FileCall e p a 0 fun _ => k := by
      rcases h1 with rfl | rfl
      · exact Eq.mp (if_pos (Or.inr hf')) ha
      · exact Eq.mp (if_pos hf) ha
    unfold Cpu.FileCall at ha
    rw [hc] at ha
    dsimp only at ha
    rw [if_pos (show Cpu.Writable e _ _ 0 from ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩)] at ha
    obtain ⟨bs, a, s, hl, hr, rfl⟩ := ha
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (h a _ ⟨s, by rwa [show Cpu.fill q.cpu.mem q.cpu.rsi [] = q.cpu.mem from funext fun _ => if_neg (Nat.not_lt_zero _)] at hr, rfl⟩)
  exact calls _ rfl h1

/-- `pread64` from the memory file. -/
theorem Safe.fread (h1 : q.cpu.rax.toNat = 17) (h0 : q.cpu.rdi ≠ 0) (h2 : fileOf q.guards = some q.cpu.rdi) (h3 : Cpu.Writable e q.cpu.mem q.cpu.rsi q.cpu.rdx.toNat)
    (h : ∀ bs a q', bs.length = q.cpu.rdx.toNat → Resumes q q' a (Cpu.fill q.cpu.mem q.cpu.rsi bs) → Safe img e R q') : Safe img e R q := .call hf hk h1 ⟨by decide, by decide, nofun⟩ fun k i p a hs hc ha => by
  unfold Cpu.Calls at ha
  simp only [hc, h1] at ha
  rw [if_neg h0, if_pos (hs.file _ h2)] at ha
  unfold Cpu.FileCall at ha
  rw [hc] at ha
  dsimp only at ha
  rw [if_pos h3] at ha
  obtain ⟨bs, a, s, hl, hr, rfl⟩ := ha
  exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (h bs a _ hl ⟨s, hr, rfl⟩)

theorem Safe.print (h1 : q.cpu.rax.toNat = 1) (h2 : q.cpu.rdi = 1) (h3 : 0 < q.cpu.rdx.toNat) (h4 : Known q.cpu.mem q.cpu.rsi q.cpu.rdx.toNat) (hR : ¬ Mute R.run) (hR' : ∃ x, R.run x ∧ x.reported ≠ [])
    (good : ∀ bs q', bs.length ≤ q.cpu.rdx.toNat → Cpu.Has q.cpu.mem q.cpu.rsi bs → Resumes { q with reported := q.reported ++ bs } q' (.ofNat 64 bs.length) q.cpu.mem → Safe img e R q')
    (bad : ∀ a q', isError a → Resumes { q with guards := torn :: q.guards } q' a q.cpu.mem → Safe img e R q') : Safe img e R q := .call hf hk h1 ⟨by decide, by decide, fun _ => ⟨h2, hR⟩⟩ fun k i ⟨_, gp, en⟩ a hs hc ha => by
  cases hc
  obtain rfl : i = 0 := Classical.byContradiction fun hi => hR'.elim fun x h => h.2 (hs.place hi x h.1)
  unfold Cpu.Calls Cpu.Write at ha
  simp only [h1] at ha
  rw [if_pos h2, if_pos (hs.low.resolve_left hR).2.2, if_pos ⟨rfl, h3, h4⟩] at ha
  obtain ⟨bs, a, s, hb, hl, hr, ⟨rfl, rfl⟩ | ⟨he, rfl⟩⟩ := ha
  · have := Then.on (R := R.run) (S := Safe img e R) (k := k) (i := 0) (q := q) (q' := { q with cpu := s, reported := q.reported ++ bs }) (p := ⟨q.cpu, gp, en⟩) (p' := ⟨s, gp, en⟩) (new := []) (out := bs) (f := k.failed)
      ⟨rfl, hs.as.guards⟩ rfl (List.append_nil _).symm rfl (fun h => absurd rfl h) hs.failed (fun _ _ => rfl) (.refl _) (good bs _ hl hb ⟨s, hr, rfl⟩)
    simpa using this
  · have := Then.on (R := R.run) (S := Safe img e R) (k := k) (i := 0) (q := q) (q' := { q with cpu := s, guards := torn :: q.guards }) (p := ⟨q.cpu, gp, en⟩) (p' := ⟨s, gp, en⟩) (new := []) (out := []) (f := true)
      ⟨rfl, hs.as.guards.trans (bare_torn _).symm⟩ rfl (List.append_nil _).symm (List.append_nil _).symm (fun h => absurd rfl h) (fun _ _ => List.mem_cons_self ..) nofun (.torn _) (bad a _ he ⟨s, hr, rfl⟩)
    simpa using this

theorem Safe.mmap (h1 : q.cpu.rax.toNat = 9) (h2 : q.cpu.r10 = 0x124022 ∧ q.cpu.r8 = 0xffffffffffffffff ∧ q.cpu.r9 = 0 ∧ 0 < q.cpu.rsi.toNat ∧ q.cpu.rsi.toNat % 4096 = 0 ∧
      q.cpu.rdi.toNat + q.cpu.rsi.toNat ≤ 2 ^ 47 ∧ (q.cpu.rdx = 0 ∨ q.cpu.rdx = 3)) (bad : ∀ a q', isError a → Resumes q q' a q.cpu.mem → Safe img e R q')
    (good : ∀ a q', (∀ i < q.cpu.rsi.toNat, q.cpu.mem (a.plus i) = none) → (if q.cpu.rdx = 0 then Resumes { q with guards := ⟨a, q.cpu.rsi.toNat⟩ :: q.guards } q' a q.cpu.mem
      else Resumes q q' a (Cpu.fill q.cpu.mem a (List.replicate q.cpu.rsi.toNat 0))) → Safe img e R q') : Safe img e R q := .call hf hk h1 ⟨by decide, by decide, nofun⟩ fun k i p a hs hc ha => by
  unfold Cpu.Calls Cpu.Mmap at ha
  simp only [hc, h1, if_pos h2] at ha
  obtain ⟨a, s, ⟨he, hr, rfl⟩ | ⟨free, ha⟩⟩ := ha
  · exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (bad a _ he ⟨s, hr, rfl⟩)
  · replace good := good a
    split at ha <;> next h0 => obtain ⟨hr, rfl⟩ := ha; first
      | rw [hs.as.guards]; exact .quiet hs (bare_guard h2.2.2.2.1 _).symm (List.mem_cons_of_mem _) (fun h => absurd (congrArg List.length h) (by simp [hs.as.guards])) (.guard h2.2.2.2.1 _) (good _ free (by rw [if_pos h0]; exact ⟨s, hr, rfl⟩))
      | exact .quiet hs hs.as.guards id (fun _ => rfl) (.refl _) (good _ free (by rw [if_neg h0]; exact ⟨s, hr, rfl⟩))
end
end

def Yields {α : Type} (x : Cpu.M α) (W : World) (s : Cpu.State) (Q : α → Cpu.State → Prop) : Prop := ∀ v t, x W s = some (v, t) → Q v t

section
variable {α β : Type} {W : World} {s : Cpu.State} {Q : α → Cpu.State → Prop}

theorem Yields.bind {x : Cpu.M β} {f : β → Cpu.M α} (h : Yields x W s fun v t => Yields (f v) W t Q) : Yields (x >>= f) W s Q := fun v t e => by
  obtain ⟨⟨u, r⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (x W s).bind (fun y => f y.1 W y.2) = some (v, t) from e)
  exact h u r h1 v t h2

theorem Yields.pure {v : α} (h : Q v s) : Yields (Pure.pure v) W s Q := fun _ _ e => by cases e; exact h
theorem Yields.get {Q : Cpu.State → Cpu.State → Prop} (h : Q s s) : Yields MonadState.get W s Q := fun _ _ e => by cases e; exact h
theorem Yields.read {Q : World → Cpu.State → Prop} (h : Q W s) : Yields MonadReader.read W s Q := fun _ _ e => by cases e; exact h
theorem Yields.modify {f : Cpu.State → Cpu.State} {Q : Unit → Cpu.State → Prop} (h : Q () (f s)) : Yields (_root_.modify f) W s Q := fun _ _ e => by cases e; exact h
theorem Yields.fail : Yields failure W s Q := fun _ _ e => by cases e

theorem Yields.putReg {r : Cpu.Reg} {v : Word} {Q : Unit → Cpu.State → Prop} (h : Q () { s with reg := fun q => if q = r then v else s.reg q }) :
    Yields (Cpu.putReg r v) W s Q := .modify h

theorem Yields.setReg {w : Nat} {r : Cpu.Reg} {v : BitVec w} {Q : Unit → Cpu.State → Prop} (hw : 32 ≤ w)
    (h : Q () { s with reg := fun q => if q = r then v.setWidth 64 else s.reg q }) : Yields (Cpu.setReg r v) W s Q :=
  .bind (.get (.putReg (by rw [if_pos hw]; exact h)))

theorem Yields.any_access {b : Bool} {a : Word} {n : Nat} {Q : Unit → Cpu.State → Prop} (h : Q () s) : Yields (Cpu.access b a n) W s Q :=
  .bind (.read (.bind (.get (by split; exact .fail; exact .pure h))))

theorem Yields.any_load {w : Nat} {a : Word} {Q : BitVec w → Cpu.State → Prop} (h : ∀ v, Q v s) : Yields (Cpu.load w a) W s Q :=
  .bind (.any_access (.bind (.read (.bind (.get (.pure (h _)))))))

theorem Yields.any_loc {w : Nat} {l : Cpu.Loc} {Q : BitVec w → Cpu.State → Prop} (h : ∀ v, Q v s) : Yields (l.read w) W s Q := by
  cases l <;> refine .bind (.get ?_) <;> first | exact .pure (h _) | exact .any_load h

theorem Yields.any_src {w : Nat} {o : Cpu.Src} {Q : BitVec w → Cpu.State → Prop} (h : ∀ v, Q v s) : Yields (o.read w) W s Q := by
  cases o; exact .any_loc h; exact .pure (h _)
end

/-- Some of the `n` bytes at `a` cannot be accessed. -/
def Faults (e : Elf) (guards : List Range) (write : Bool) (a : Word) (n : Nat) : Prop :=
  ∃ i < n, (∃ g ∈ guards, g.Has (a.plus i)) ∨ (write = true ∧ e.text.Has (a.plus i))

def byteOf (v i : Nat) : UInt8 := .ofNat (v / 256 ^ i)

/-- The `n` bytes at `a` are known and are the number `v`. -/
def Has (m : Mem) (a : Word) (n v : Nat) : Prop := v < 256 ^ n ∧ ∀ i < n, m (a.plus i) = some (byteOf v i)

/-- `n` bytes of `v` written at `a`; what is unknown stays unknown. -/
def poke (m : Mem) (a : Word) (n v : Nat) : Mem := fun b => if (b - a).toNat < n then (m b).map fun _ => byteOf v (b - a).toNat else m b

section
variable {W : World} {s : Cpu.State} {a : Word} {m : Mem} {n k v : Nat}

theorem le_bytes : ∀ {n v : Nat}, v < 256 ^ n → Cpu.le ((List.range n).map (byteOf v)) = v
  | 0, v, h => by simp [Cpu.le] at h ⊢; omega
  | n + 1, v, h => by
    have ih := le_bytes (n := n) (v := v / 256) (by rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by omega))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Cpu.le,
      show (byteOf v ∘ Nat.succ) = byteOf (v / 256) by funext i; simp only [byteOf, Function.comp, Nat.succ_eq_add_one, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm], ih]
    simp only [byteOf, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']; omega

theorem byteOf_bits {w : Nat} (v : BitVec w) (i : Nat) : (⟨(v >>> (8 * i)).setWidth 8⟩ : UInt8) = byteOf v.toNat i := by
  apply UInt8.toNat_inj.mp
  simp [byteOf, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem Yields.access {write : Bool} {Q : Unit → Cpu.State → Prop} {e : Elf} {g : List Range} (hW : Fits e g W) (h : ¬ Faults e g write a n → Q () s) :
    Yields (Cpu.access write a n) W s Q := by
  refine .bind (.read (.bind (.get ?_)))
  split
  · exact .fail
  · next hn => exact .pure (h fun ⟨i, hi, hd⟩ => hn (List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, Bool.or_eq_true_iff.mpr (.inl ((hW write _).mpr hd))⟩))

theorem Yields.load {w : Nat} {Q : BitVec w → Cpu.State → Prop} {e : Elf} {g : List Range} (hW : Fits e g W)
    (h : ¬ Faults e g false a (w / 8) → ∀ v, (∀ u, Has s.mem a (w / 8) u → v = .ofNat w u) → Q v s) : Yields (Cpu.load w a) W s Q := by
  refine .bind (.access hW fun hf => .bind (.read (.bind (.get (.pure (h hf _ fun u hu => ?_))))))
  rw [← le_bytes hu.1]
  refine congrArg (fun l => BitVec.ofNat w (Cpu.le l)) (List.map_congr_left fun i hi => ?_)
  exact congrArg (Option.getD · _) (hu.2 i (List.mem_range.mp hi))

theorem Yields.store {w : Nat} {v : BitVec w} {Q : Unit → Cpu.State → Prop} {e : Elf} {g : List Range} (hW : Fits e g W)
    (h : ¬ Faults e g true a (w / 8) → Q () { s with mem := poke s.mem a (w / 8) v.toNat }) : Yields (Cpu.store a v) W s Q := by
  refine .bind (.access hW fun hf => .modify ?_)
  have := h hf
  unfold poke at this
  simpa only [byteOf_bits] using this

theorem Yields.push {v : Word} {Q : Unit → Cpu.State → Prop} {e : Elf} {g : List Range} (hW : Fits e g W) (h : ¬ Faults e g true (s.reg 4 - 8) 8 →
    Q () { s with reg := fun q => if q = 4 then s.reg 4 - 8 else s.reg q, mem := poke s.mem (s.reg 4 - 8) 8 v.toNat }) : Yields (Cpu.pushWord v) W s Q :=
  .bind (.get (.bind (.store hW fun hf => .setReg (by decide) (by rw [BitVec.setWidth_eq]; exact h hf))))

theorem Yields.pop {Q : Word → Cpu.State → Prop} {e : Elf} {g : List Range} (hW : Fits e g W) (h : ¬ Faults e g false (s.reg 4) 8 →
    ∀ v, (∀ u, Has s.mem (s.reg 4) 8 u → v = .ofNat 64 u) → Q v { s with reg := fun q => if q = 4 then s.reg 4 + 8 else s.reg q }) : Yields Cpu.popWord W s Q :=
  .bind (.get (.bind (.load hW fun hf x hx => .bind (.setReg (by decide) (.pure (by rw [BitVec.setWidth_eq]; exact h hf x hx))))))

theorem sub_plus (a : Word) {i : Nat} (h : i < 2 ^ 64) : (a.plus i - a).toNat = i := by
  rw [BitVec.plus, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem plus_sub (a b : Word) : a.plus (b - a).toNat = b := by
  rw [BitVec.plus, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem toNat_plus {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a.plus i).toNat = a.toNat + i := by
  simp only [BitVec.plus, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem plus_zero (a : Word) : a.plus 0 = a := BitVec.add_zero a

theorem plus_plus (a : Word) (i j : Nat) : (a.plus i).plus j = a.plus (i + j) := by simp only [BitVec.plus, BitVec.add_assoc, BitVec.ofNat_add]

theorem isSome_poke {b : Word} : (poke m a n v b).isSome = (m b).isSome := by unfold poke; split <;> simp

theorem poke_other {b : Word} (ha : a.toNat + n < 2 ^ 64) (h : b.toNat < a.toNat ∨ a.toNat + n ≤ b.toNat) : poke m a n v b = m b := by
  unfold poke; rw [if_neg]; rw [BitVec.toNat_sub]; omega

theorem Has.poke (h : Known m a n) (hn : n < 2 ^ 64) (hv : v < 256 ^ n) : Has (poke m a n v) a n v := ⟨hv, fun i hi => by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [X86.poke, sub_plus a (by omega), if_pos hi, hx]; rfl⟩

theorem Has.known (h : Has m a n v) : Known m a n := fun i hi => by rw [h.2 i hi]; rfl

theorem Has.congr {m' : Mem} (h : Has m a n v) (e : ∀ k < n, m' (a.plus k) = m (a.plus k)) : Has m' a n v := ⟨h.1, fun i hi => (e i hi).trans (h.2 i hi)⟩

theorem Has.other {b : Word} (h : Has m b k v) (ha : a.toNat + n < 2 ^ 64) (hb : b.toNat + k < 2 ^ 64) (hd : b.toNat + k ≤ a.toNat ∨ a.toNat + n ≤ b.toNat) {x : Nat} :
    Has (X86.poke m a n x) b k v := h.congr fun i hi => poke_other ha (by rw [toNat_plus (by omega)]; omega)

theorem byteOf_add (v k i : Nat) : byteOf v (k + i) = byteOf (v / 256 ^ k) i := by simp only [byteOf, Nat.pow_add, Nat.div_div_eq_div_mul]

theorem byteOf_mod (v : Nat) {k i : Nat} (h : i < k) : byteOf (v % 256 ^ k) i = byteOf v i := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofNat', Nat.pow_add, Nat.mod_mul_right_div_self]
  rw [Nat.pow_one, Nat.mul_comm, Nat.mod_mul_right_mod]

theorem Has.split {j : Nat} (h : Has m a (k + j) v) : Has m a k (v % 256 ^ k) ∧ Has m (a.plus k) j (v / 256 ^ k) :=
  ⟨⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), fun i hi => by rw [byteOf_mod v hi]; exact h.2 i (by omega)⟩,
    ⟨Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact h.1), fun i hi => by rw [plus_plus, ← byteOf_add]; exact h.2 _ (by omega)⟩⟩

theorem Has.join {j x y : Nat} (h : Has m a k x) (h' : Has m (a.plus k) j y) : Has m a (k + j) (x + y * 256 ^ k) := by
  have hd : (x + y * 256 ^ k) / 256 ^ k = y := by rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h.1, Nat.zero_add]
  have hm : (x + y * 256 ^ k) % 256 ^ k = x := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.1]
  refine ⟨?_, fun i hi => ?_⟩
  · have := Nat.mul_le_mul_right (256 ^ k) (Nat.succ_le_of_lt h'.1)
    have := h.1
    rw [Nat.pow_add, Nat.mul_comm (256 ^ k)]
    rw [Nat.succ_mul] at *; omega
  · by_cases hk : i < k
    · rw [h.2 i hk, ← byteOf_mod (x + _) hk, hm]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
      rw [← plus_plus, h'.2 t (by omega), byteOf_add, hd]

theorem Known.has : ∀ {n : Nat}, Known m a n → ∃ v, Has m a n v
  | 0, _ => ⟨0, Nat.one_pos, nofun⟩
  | n + 1, h => by
    obtain ⟨v, hv⟩ := Known.has (n := n) fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h n (Nat.lt_succ_self n))
    exact ⟨_, hv.join (k := n) (j := 1) (y := x.toNat) ⟨x.toNat_lt, fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show (a.plus n).plus 0 = a.plus n from BitVec.add_zero _, hx]; simp [byteOf]⟩⟩

theorem Has.inj {u : Nat} (h : Has m a n u) (h' : Has m a n v) : u = v := by
  rw [← le_bytes h.1, ← le_bytes h'.1]
  exact congrArg Cpu.le (List.map_congr_left fun i hi => Option.some.inj ((h.2 i (List.mem_range.mp hi)).symm.trans (h'.2 i (List.mem_range.mp hi))))

theorem fill_known {bs : Bytes} {b : Word} (h : (m b).isSome) : (Cpu.fill m a bs b).isSome := by
  unfold Cpu.fill; split
  · next h => rw [List.getElem?_eq_getElem h]; rfl
  · exact h

theorem not_faults_guard {e : Elf} {g : List Range} {r : Range} {write : Bool} (hr : r ∈ g) (hf : ¬ Faults e g write a n) : ∀ i < n, ¬ r.Has (a.plus i) :=
  fun i hi h => hf ⟨i, hi, .inl ⟨r, hr, h⟩⟩
end

end Soulgem.X86
