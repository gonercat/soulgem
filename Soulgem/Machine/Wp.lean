/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* kraken, Kraken/KVCGen.lean
  Copyright (c) 2026 AeneasVerif. MIT.
-/
import Soulgem.Machine.Exec

set_option autoImplicit true

/-! Proof rules for runs. `wp` is dual to `May`; `Safe n p`: runs of `≤ n` steps end in `R`. -/

namespace Soulgem.X86

section
variable (e : Elf) (g : List Range) (Q : Outcome → Prop)

def wp : Effects → Prop
  | .done s => Q (.next s)
  | .unimplemented _ => Q .wild
  | .gp_unaligned _ _ => Q .fault
  | .nonmem_load m _ _ ret => Q .fault ∧ ∀ v, wp (ret v m)
  | .nonmem_store m a v ret => Q .fault ∧ ∀ m', Stored m m' a v → wp (ret m')
  | @Effects.undefined α _ ret => ∀ v : α, wp (ret v)
  | .require_read_access a w ok =>
    (Faults e g false a w.bytes → Q .fault) ∧ (¬ Faults e g false a w.bytes → wp (ok ()))
  | .require_write_access a w ok =>
    (Faults e g true a w.bytes → Q .fault) ∧ (¬ Faults e g true a w.bytes → wp (ok ()))
  | .require_exec_access _ ok => wp (ok ())

end

theorem wp_iff {e g Q} : ∀ {E : Effects}, wp e g Q E ↔ ∀ o, May e g E o → Q o := by
  intro E
  induction E with
  | done | unimplemented | gp_unaligned => simp [wp, May]
  | nonmem_load _ _ _ ret ih =>
    simp only [wp, May, ih]
    exact ⟨fun h o ho => ho.elim (· ▸ h.1) fun ⟨v, hv⟩ => h.2 v o hv,
      fun h => ⟨h _ (.inl rfl), fun v o hv => h o (.inr ⟨v, hv⟩)⟩⟩
  | nonmem_store _ _ _ ret ih =>
    simp only [wp, May, ih]
    exact ⟨fun h o ho => ho.elim (· ▸ h.1) fun ⟨v, hs, hv⟩ => h.2 v hs o hv,
      fun h => ⟨h _ (.inl rfl), fun v hs o hv => h o (.inr ⟨v, hs, hv⟩)⟩⟩
  | undefined ret ih =>
    simp only [wp, May, ih]
    exact ⟨fun h o ⟨v, hv⟩ => h v o hv, fun h v o hv => h o ⟨v, hv⟩⟩
  | require_read_access _ _ _ ih | require_write_access _ _ _ ih =>
    simp only [wp, May, ih]
    exact ⟨fun h o ho => ho.elim (fun ⟨a, b⟩ => b ▸ h.1 a) fun ⟨a, b⟩ => h.2 a o b,
      fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩), fun a o b => h o (.inr ⟨a, b⟩)⟩⟩
  | require_exec_access _ _ ih => simp only [wp, May, ih]

def State.All (R : Run → Prop) (S : Proc → Prop) : State → Prop
  | .live p => S p
  | .ended x => R x
  | .wild => False

/-- What a run may look like (`run`), and the states in which the code passes control to code proved elsewhere (`hand`). -/
structure Ends where
  run : Run → Prop
  hand : Proc → Prop := fun _ => False

instance : CoeFun Ends fun _ => Run → Prop := ⟨Ends.run⟩

instance : Coe (Run → Prop) Ends := ⟨fun R => ⟨R, fun _ => False⟩⟩

section
variable (img : Bytes) (e : Elf) (S : Int64 → Prop) (R : Ends)

def Safe : Nat → Proc → Prop
  | 0, _ => True
  | n + 1, p => R.hand p ∨ S p.pc ∧ R p.killed ∧ ∀ c, Step img e p c → c.All R.run (Safe n)

variable {img e S R}

theorem Safe.mono {m n : Nat} (hmn : m ≤ n) {p : Proc} (h : Safe img e S R n p) : Safe img e S R m p := by
  induction n generalizing m p with
  | zero => obtain rfl : m = 0 := by omega
            trivial
  | succ n ih =>
    cases m with
    | zero => trivial
    | succ m =>
      refine h.imp id fun h => ⟨h.1, h.2.1, fun c hc => ?_⟩
      have := h.2.2 c hc
      cases c with
      | live p => exact ih (by omega) this
      | _ => exact this

theorem Safe.op {n : Nat} {d : Dec} {data pc gs rs out} (hf : fetch img e pc = some (.op d)) (hs : S pc)
    (hk : R ⟨rs, out, .killed⟩)
    (h : wp e gs (fun
      | .next s => Safe img e S R (n - 1) ⟨s.data, s.pc, gs, rs, out⟩
      | .fault => R ⟨rs, out, .killed⟩
      | .wild => False) (d.run data pc)) : Safe img e S R n ⟨data, pc, gs, rs, out⟩ := by
  cases n with
  | zero => trivial
  | succ n =>
    refine .inr ⟨hs, hk, fun c hc => ?_⟩
    have h := wp_iff.mp h
    cases hc with
    | lost h' => simp [hf] at h'
    | call h' => simp [hf] at h'
    | next h' hm => simp only [hf, Option.some.injEq, Fetched.op.injEq] at h'; subst h'; exact h _ hm
    | fault h' hm => simp only [hf, Option.some.injEq, Fetched.op.injEq] at h'; subst h'; exact h _ hm
    | wild h' hm => simp only [hf, Option.some.injEq, Fetched.op.injEq] at h'; subst h'; exact h _ hm

theorem Safe.syscall {n : Nat} {data pc gs rs out} (hf : fetch img e pc = some .syscall) (hs : S pc)
    (hk : R ⟨rs, out, .killed⟩)
    (h : ∀ c, Answers e ⟨data, pc, gs, rs, out⟩ c → c.All R.run (Safe img e S R (n - 1))) :
    Safe img e S R n ⟨data, pc, gs, rs, out⟩ := by
  cases n with
  | zero => trivial
  | succ n =>
    refine .inr ⟨hs, hk, fun c hc => ?_⟩
    cases hc with
    | call _ ha => exact h c ha
    | _ h' => simp [hf] at h'

/-- `ud2` stands behind every `exit_group`, which a filter may refuse. -/
def trap : Dec := ⟨.extra .W64 .ud2, 2, 0⟩

theorem trap_wp {gs Q data pc} (h : Q .fault) : wp e gs Q (trap.run data pc) := by
  simpa only [trap, Dec.run, Op.interp, Extra.interp, kill, wp] using h

theorem Safe.exit {n : Nat} {data pc gs rs out} (hf : fetch img e pc = some .syscall) (hf' : fetch img e (pc + 2) = some (.op trap)) (hs : S pc) (hs' : S (pc + 2))
    (h0 : data.regs.rax = 231) (hg : data.regs.rdi.toNat % 256 = 0 → torn ∉ gs) (hk : R ⟨rs, out, .killed⟩)
    (h : R ⟨rs, out, .code (data.regs.rdi.toNat % 256)⟩) : Safe img e S R n ⟨data, pc, gs, rs, out⟩ := by
  refine .syscall hf hs hk fun c hc => ?_
  have h0 : data.regs.rax.toNat = 231 := by rw [h0]; rfl
  simp only [Answers, h0] at hc
  rcases hc with rfl | ⟨h1, h2, -⟩ | ⟨a, p', -, rfl, rcx, r11, st, z, rfl⟩
  · exact h
  · exact absurd h1 (hg h2)
  · exact .op hf' hs' hk (trap_wp hk)

end

theorem unsigned_sub_ne {w : Nat} (a b : BitVec w) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.unsigned, BitVec.toNat_sub, bne_iff_ne, decide_eq_true_eq]
  by_cases h : a.toNat < b.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ w - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem AddrExpr.interp_base_idx [Labels] (b i : Reg64) (d : Int64) (r : Reg64s) (p : Std.Rco Int64) :
    ((AddrExpr.interp (address_size := .mk .W64) ⟨some (.reg b), some ⟨i, .W8⟩, .int64 d⟩ r p).zeroExtend 64)
      = r.get64 b + r.get64 i + d.toBitVec := by
  have ht : ∀ x : BitVec 64, x.take Width.W64.bits = x := fun x => by simp [BitVec.take, BitVec.extractLsb']
  simp only [AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, ht]
  show BitVec.ofInt 64 ((r.get64 b).toInt + (r.get64 i).toInt * (1 : Nat) + d.toBitVec.toInt) = _
  simp [BitVec.ofInt_add]

theorem AddrExpr.interp_base [Labels] (b : Reg64) (d : Int64) (r : Reg64s) (p : Std.Rco Int64) :
    ((AddrExpr.interp (address_size := .mk .W64) ⟨some (.reg b), none, .int64 d⟩ r p).zeroExtend 64)
      = r.get64 b + d.toBitVec := by
  rw [AddrExpr.zeroExtend_interp_base_disp]
  exact congrArg _ (BitVec.ofInt_toInt ..)

section
variable {e : Elf} {g : List Range} {Q : Outcome → Prop} {s : MachineData} {a : Addr} {w : Width}

theorem wp_load {ret : w.type → MachineData → Effects} {i : Int} (h : Mem.loadInt s.dmem a w.bytes = some i)
    (hf : Faults e g false a w.bytes → Q .fault) (hr : wp e g Q (ret (.ofInt _ i) s)) :
    wp e g Q (s.load a w ret) := by
  unfold MachineData.load
  exact ⟨hf, fun _ => by simpa only [h] using hr⟩

theorem wp_store {v : w.type} {ret : MachineData → Effects} (h : (Mem.loadInt s.dmem a w.bytes).isSome)
    (hf : Faults e g true a w.bytes → Q .fault)
    (hr : wp e g Q (ret { s with dmem := s.dmem.storeInt a w.bytes v.toInt })) :
    wp e g Q (s.store a v ret) := by
  unfold MachineData.store
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  exact ⟨hf, fun _ => by simpa only [hi] using hr⟩

end

theorem getElem?_storeBytes (m : DataMem) (a b : Addr) (bs : Bytes) (h : bs.length < 2 ^ 64) :
    (m.storeBytes a bs)[b]? = if (b - a).toNat < bs.length then bs[(b - a).toNat]? else m[b]? := by
  rw [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by omega)]
  split
  · next h => rw [List.getElem?_eq_getElem h]; rfl
  · next h => rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem isSome_storeBytes {m : DataMem} {b : Addr} (a : Addr) (bs : Bytes) (h : m[b]?.isSome) :
    (m.storeBytes a bs)[b]?.isSome := by
  rw [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  cases (bs.At a)[b]? <;> simp [h]

theorem Known.storeBytes {m : DataMem} {b : Addr} {n : Nat} (h : Known m b n) (a : Addr) (bs : Bytes) :
    Known (m.storeBytes a bs) b n := fun i hi => isSome_storeBytes _ _ (h i hi)

theorem loadBytes_eq {m : DataMem} {a : Addr} {bs : Bytes} (h : ∀ i < bs.length, m[a.plus i]? = bs[i]?) :
    m.loadBytes a bs.length = some bs := by
  show ((List.range bs.length).map fun i => m.get? (a.plus i)).everySome = _
  rw [List.map_congr_left (g := fun i => bs[i]?) fun i hi =>
      (Std.ExtHashMap.get?_eq_getElem? ..).trans (h i (List.mem_range.mp hi)),
    List.map_range_getElem?, List.everySome_map_some]

theorem loadBytes_known {m : DataMem} {a : Addr} {n : Nat} (h : Known m a n) : ∃ bs, m.loadBytes a n = some bs := by
  have : ∃ bs : Bytes, bs.length = n ∧ ∀ i < n, m[a.plus i]? = bs[i]? := by
    refine ⟨List.ofFn fun i : Fin n => m[a.plus i]?.getD 0, by simp, fun i hi => ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
    rw [List.getElem?_ofFn, dite_eq_left hi, hb]; rfl
  obtain ⟨bs, rfl, hbs⟩ := this
  exact ⟨bs, loadBytes_eq hbs⟩

theorem loadInt_isSome {m : DataMem} {a : Addr} {n : Nat} (h : Known m a n) : (Mem.loadInt m a n).isSome := by
  obtain ⟨bs, hbs⟩ := loadBytes_known h
  simp [Mem.loadInt, hbs]

open Lean Meta in
def closedWord (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  let ty ← whnfR (← inferType e)
  let lit (n : Expr) : MetaM (Option Nat) := do
    let n ← withTransparency .all (whnf n)
    return n.rawNatLit? <|> n.nat?
  match_expr ty with
  | BitVec w =>
    let some w' ← lit w | return none
    let some n ← lit (← mkAppM ``BitVec.toNat #[e]) | return none
    let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w') (mkNatLit n)
    return if e == r then none else some r
  | Int64 =>
    let some n ← lit (← mkAppM ``BitVec.toNat #[← mkAppM ``Int64.toBitVec #[e]]) | return none
    let r ← mkNumeral (mkConst ``Int64) n
    return if e == r then none else some r
  | _ => return none

open Lean Meta Simp in
dsimproc_decl foldAdd (_ + _) := fun e => do
  match ← closedWord e with | some r => return .done r | none => return .continue

open Lean Meta Simp in
dsimproc_decl foldTruncate (BitVec.truncate _ _) := fun e => do
  match ← closedWord e with | some r => return .done r | none => return .continue

open Lean Meta Simp in
dsimproc_decl foldExtend (BitVec.zeroExtend _ _) := fun e => do
  match ← closedWord e with | some r => return .done r | none => return .continue

open Lean Meta Simp in
dsimproc_decl foldInt64 (Int64.toBitVec _) := fun e => do
  match ← closedWord e with | some r => return .done r | none => return .continue

theorem wp_jcc {e g Q} [Labels] [AddressSize] {w : Width} {cc : CondCode} {l : Label} {p s next jmp} :
    wp e g Q (Operation.interp (w := w) (.jcc cc l) p s next jmp) =
      ((cc.interp s.status = true → wp e g Q (jmp (label l) s)) ∧
        (cc.interp s.status = false → wp e g Q (next s))) := by
  unfold Operation.interp
  cases h : cc.interp s.status <;> simp [h]

theorem sub_beq {w : Nat} (a b : BitVec w) : (a - b == BitVec.zero w) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by simp)

theorem sf_from_result {w : Nat} (v : BitVec w) (f) : (StatusFlags.from_result v f).sf = v.msb := rfl

macro "x86" : tactic => `(tactic| (simp only [Dec.run, Op.interp, Instr.interp, wp]; simp only [↓wp_jcc, Operation.interp, Operand.interp, RegOrMem.interp,
  RelRegOrMem.interp, ConstExpr.interp, MachineData.set, MachineData.setReg, wp,
  Reg64s.get_low_W64, Reg64s.set_low_W64, Reg64s.set_low_W32, Reg64s.get_low_W32,
  Reg64s.get64_rax, Reg64s.get64_rbx, Reg64s.get64_rcx, Reg64s.get64_rdx, Reg64s.get64_rsi, Reg64s.get64_rdi,
  Reg64s.get64_rsp, Reg64s.get64_rbp, Reg64s.get64_r8, Reg64s.get64_r9, Reg64s.get64_r10, Reg64s.get64_r11,
  Reg64s.get64_r12, Reg64s.get64_r13, Reg64s.get64_r14, Reg64s.get64_r15,
  Reg64s.set64_rax, Reg64s.set64_rbx, Reg64s.set64_rcx, Reg64s.set64_rdx, Reg64s.set64_rsi, Reg64s.set64_rdi,
  Reg64s.set64_rsp, Reg64s.set64_rbp, Reg64s.set64_r8, Reg64s.set64_r9, Reg64s.set64_r10, Reg64s.set64_r11,
  Reg64s.set64_r12, Reg64s.set64_r13, Reg64s.set64_r14, Reg64s.set64_r15,
  UInt64.toBitVec_ofBitVec, unsigned_sub_ne, BitVec.xor_self, AddrExpr.interp_base_idx, AddrExpr.interp_base,
  CondCode.interp, sub_beq, sf_from_result, BitVec.and_self,
  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
  decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, Nat.not_lt, Reg64s.set_low_W8, Reg64s.get_low_W8,
  StatusFlags.zf_from_result, StatusFlags.cf_from_result, BitVec.add_zero,
  foldAdd, foldTruncate, foldExtend, foldInt64]))

open Lean Elab Tactic Meta in
def goalPc : TacticM Nat := withMainContext do
  let s ← whnfR (← instantiateMVars (← getMainTarget)).consumeMData.getAppArgs.back!
  unless s.isAppOf ``MachineState.mk || s.isAppOf ``Proc.mk do throwError "no process in the goal"
  addressOf (s.getArg! 1)
where
  addressOf (pc : Expr) : MetaM Nat := do
    let pc ← Meta.transform pc (post := fun e => return .done (← whnfR e))
    let some n := (← whnfD (← mkAppM ``BitVec.toNat #[← mkAppM ``Int64.toBitVec #[pc]])).rawNatLit? | throwError "no address: {pc}"
    return n

open Lean Elab Tactic Meta in
def xrun (stop : Option Nat) : TacticM Unit := do
  let step : TacticM Unit := do
    let hex := String.ofList (Nat.toDigits 16 (← goalPc))
    let crew := mkIdent (`Soulgem.X86.Crew ++ .mkSimple s!"s_{hex}")
    let own := mkIdent (.mkSimple s!"i_{hex}")
    evalTactic (← `(tactic| first
      | refine $(mkIdent `Soulgem.X86.Thr.op) ‹_› ($crew ‹_›) trivial ‹_› ?_
      | refine $(mkIdent `Soulgem.X86.Crew.Host.op) ‹_› ($crew ‹_›) ?_
      | refine $(mkIdent `Soulgem.X86.Safe.op) $own trivial ‹_› ?_))
    evalTactic (← `(tactic| x86))
    if (← instantiateMVars (← getMainTarget)).isForall then evalTactic (← `(tactic| intro _))
  step
  repeat
    if stop.isSome && (← observing? goalPc) == stop then break
    let saved ← saveState
    try step catch _ => saved.restore; break

/-- `xrun`: instructions up to the next branch, load, store or system call, by theorem name. -/
elab "xrun" : tactic => xrun none

open Lean Elab Tactic in
elab "xrun " &"to " a:term : tactic => withMainContext do
  xrun (← goalPc.addressOf (← Term.elabTermAndSynthesize a (mkConst ``Int64)))

macro "xload " h:term : tactic => `(tactic| (refine $(Lean.mkIdent `Soulgem.X86.Crew.wp_cell) $h (by first | trivial | assumption) ?_; simp only [wp]))

theorem May.exists {e : Elf} {g : List Range} (E : Effects) : ∃ o, May e g E o := by
  induction E with
  | done s => exact ⟨_, rfl⟩
  | unimplemented => exact ⟨_, rfl⟩
  | gp_unaligned => exact ⟨_, rfl⟩
  | nonmem_load => exact ⟨_, .inl rfl⟩
  | nonmem_store => exact ⟨_, .inl rfl⟩
  | @undefined α i ret ih =>
    have : Nonempty α := ⟨NondetSupportingType.from_hash 0⟩
    obtain ⟨v⟩ := this
    obtain ⟨o, h⟩ := ih v
    exact ⟨o, v, h⟩
  | require_read_access a w ok ih =>
    obtain ⟨o, h⟩ := ih ()
    by_cases hf : Faults e g false a w.bytes
    · exact ⟨_, .inl ⟨hf, rfl⟩⟩
    · exact ⟨o, .inr ⟨hf, h⟩⟩
  | require_write_access a w ok ih =>
    obtain ⟨o, h⟩ := ih ()
    by_cases hf : Faults e g true a w.bytes
    · exact ⟨_, .inl ⟨hf, rfl⟩⟩
    · exact ⟨o, .inr ⟨hf, h⟩⟩
  | require_exec_access _ _ ih => exact ih ()

theorem Resumes.exists (p : Proc) (a : BitVec 64) (m : DataMem) : ∃ p', Resumes p p' a m :=
  ⟨_, 0, 0, p.data.status, p.data.zmms, rfl⟩

theorem isError_minus_one : isError (-1) := by unfold isError; decide

theorem Answers.exists (e : Elf) (p : Proc) : ∃ c, Answers e p c := by
  unfold Answers
  dsimp only
  split
  · unfold Write
    dsimp only
    split
    · obtain ⟨p', h⟩ := Resumes.exists { p with guards := torn :: p.guards } (-1) p.data.dmem
      exact ⟨_, _, p', rfl, .inr ⟨isError_minus_one, h⟩⟩
    · exact ⟨_, rfl⟩
  · unfold Mmap
    dsimp only
    split
    · obtain ⟨p', h⟩ := Resumes.exists p (-1) p.data.dmem
      exact ⟨_, _, p', rfl, .inl ⟨isError_minus_one, h⟩⟩
    · exact ⟨_, rfl⟩
  · unfold Pread
    dsimp only
    split
    · obtain ⟨p', h⟩ := Resumes.exists p (-1) (p.data.dmem.storeBytes p.data.regs.rsi.toBitVec ([] ++ []))
      exact ⟨_, [], [], _, p', Nat.zero_le _, rfl, .inr ⟨isError_minus_one, h⟩⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, rfl⟩

/-- The model never stops without an end: what it does not describe is `wild`. -/
theorem Step.exists (img : Bytes) (e : Elf) (p : Proc) : ∃ c, Step img e p c := by
  cases hf : fetch img e p.pc with
  | none => exact ⟨_, .lost hf⟩
  | some i =>
    cases i with
    | syscall => obtain ⟨c, h⟩ := Answers.exists e p; exact ⟨c, .call hf h⟩
    | op d =>
      obtain ⟨o, h⟩ := May.exists (e := e) (g := p.guards) (d.run p.data p.pc)
      cases o with
      | next s => exact ⟨_, .next hf h⟩
      | fault => exact ⟨_, .fault hf h⟩
      | wild => exact ⟨_, .wild hf h⟩

end Soulgem.X86
