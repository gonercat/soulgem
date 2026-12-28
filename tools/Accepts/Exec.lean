import Accepts.FastOk

/-! One instruction of the evaluator is one instruction of `Soulgem/Machine/Cpu.lean`. -/

namespace Soulgem.Accepts
open Cpu (Instr Loc Src Reg Word State World)

/-- `c` ends in `s'` with the answer `a`. -/
def Does {α : Type} (c : Cpu.M α) (W : World) (s : State) (a : α) (s' : State) : Prop := c W s = some (a, s')

theorem Does.bind {α β : Type} {c : Cpu.M α} {f : α → Cpu.M β} {W s a s₁ b s₂} (h : Does c W s a s₁) (h' : Does (f a) W s₁ b s₂) : Does (c >>= f) W s b s₂ := by
  show (c W s).bind (fun p => f p.1 W p.2) = _
  rw [show c W s = _ from h]; exact h'
theorem Does.get {W s} : Does (MonadState.get : Cpu.M State) W s s s := rfl
theorem Does.read {W : World} {s} : Does (MonadReader.read : Cpu.M World) W s W s := rfl

/-- The world allows what the regions of `m` allow. -/
structure Fine (W : World) (m : Mem) : Prop where
  ok : m.Ok 0 (2 ^ 64)
  read : ∀ a : Word, (m.byte a.toNat).isSome → W.deny false a = false
  write : ∀ a : Word, m.writes a.toNat = true → W.deny true a = false

theorem Fine.like {W m m'} (h : Fine W m) (h' : m.Like m') : Fine W m' :=
  ⟨h'.ok h.ok, fun a ha => h.read a (h'.known _ ▸ ha), fun a ha => h.write a (h'.writes _ ▸ ha)⟩

section
variable {β : Type} {r : β} {W : World} {s : St} {w c v : Nat}

theorem ofNat_plus {a i : Nat} (h : a + i < 2 ^ 64) : (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem access_ok {wr : Bool} {a : Word} {n : Nat} {s : State} (h : ∀ i < n, W.deny wr (a + .ofNat 64 i) = false ∧ (s.mem (a + .ofNat 64 i)).isSome) :
    Does (Cpu.access wr a n) W s () s := by
  have : ((List.range n).any fun i => W.deny wr (a + .ofNat 64 i) || (s.mem (a + .ofNat 64 i)).isNone && W.fault) = false := by
    rw [List.any_eq_false]; intro i hi
    obtain ⟨h1, h2⟩ := h i (List.mem_range.mp hi)
    simp [h1, Option.isNone_eq_false_iff.mpr h2]
  refine .bind .read (.bind .get ?_)
  show (if _ then _ else _ : Cpu.M Unit) W s = _
  dsimp only
  rw [this]; rfl

theorem load_ok {k : Nat → Option β} {a : Nat} (hf : Fine W s.M) (hw : w = 8 * c) (hc : c ≤ 8) (h : load s.M w a k = some r) :
    ∃ v, k v = some r ∧ v < 2 ^ w ∧ Does (Cpu.load w (.ofNat 64 a)) W s.view (.ofNat w v) s.view := by
  obtain ⟨v, h1, h2, h3, h4⟩ := load_num hw hc hf.ok h
  have e8 : w / 8 = c := by omega
  have hb (i : Nat) (hi : i < c) : s.view.mem (.ofNat 64 a + .ofNat 64 i) = some (.ofNat (bits v (8 * i) 8)) := by
    show s.M.byte _ = _; rw [ofNat_plus (by omega)]; exact h4 i hi
  refine ⟨v, h1, h2, ?_⟩
  refine .bind (access_ok fun i hi => ?_) (.bind .read (.bind .get ?_))
  · rw [e8] at hi
    have := hb i hi
    exact ⟨hf.read _ (by show (s.view.mem _).isSome = true; rw [this]; rfl), by rw [this]; rfl⟩
  · refine congrArg (fun x => some (x, s.view)) ?_
    rw [e8]
    rw [le_bits v _ c fun i hi => by dsimp only; rw [hb i hi, Option.getD_some, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt bits_lt]
    rw [← hw, bits_all h2]

theorem byte_bits (v i : Nat) : (⟨(BitVec.ofNat w v >>> (8 * i)).setWidth 8⟩ : UInt8) = .ofNat (bits (v % 2 ^ w) (8 * i) 8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat w v >>> (8 * i)).setWidth 8).toNat = (BitVec.ofNat 8 _).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := bits _ _ _) bits_lt]; rfl

theorem store_ok {k : Mem → Option β} {a : Nat} (hf : Fine W s.M) (hw : w = 8 * c) (hc : c ≤ 8) (hv : v < 2 ^ w) (h : store s.M w a v k = some r) :
    ∃ m', k m' = some r ∧ s.M.Like m' ∧ Does (Cpu.store (.ofNat 64 a) (.ofNat w v : BitVec w)) W s.view () (⟨s.R, s.F, s.pc, m'⟩ : St).view := by
  obtain ⟨m', h1, h2, h3, h5, h6⟩ := store_num hw hc hv hf.ok h
  have e8 : w / 8 = c := by omega
  refine ⟨m', h1, h2, ?_⟩
  refine .bind (access_ok fun i hi => ?_) ?_
  · rw [e8] at hi
    obtain ⟨x, y, -⟩ := h6 i hi
    refine ⟨hf.write _ (by rw [ofNat_plus (by omega)]; exact x), ?_⟩
    show (s.M.byte _).isSome = true
    rw [ofNat_plus (by omega)]; exact y
  · refine congrArg (fun m => some ((), (⟨s.view.reg, s.view.flags, m, s.view.pc⟩ : State))) (funext fun b => ?_)
    rw [e8]
    have hb := b.isLt
    show (if (b - BitVec.ofNat 64 a).toNat < c then _ else s.M.byte b.toNat) = m'.byte b.toNat
    by_cases h7 : c = 0
    · subst h7; rw [ite_eq_right (by omega), h5 _ (by omega)]
    have ha : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, ha]
    by_cases h8 : a ≤ b.toNat ∧ b.toNat < a + c
    · have e : (2 ^ 64 - a + b.toNat) % 2 ^ 64 = b.toNat - a := by omega
      obtain ⟨-, x, y⟩ := h6 (b.toNat - a) (by omega)
      rw [show a + (b.toNat - a) = b.toNat by omega] at x y
      rw [e, ite_eq_left (by omega), y]
      show Option.map _ (s.M.byte b.toNat) = _
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp x
      rw [hz, Option.map_some, byte_bits, Nat.mod_eq_of_lt hv]
    · rw [ite_eq_right (by omega), h5 _ h8]

/-! ### What the evaluator owes to an action of the model -/

/-- `c` leads to a state that `k` goes on from, and there the same memory is known. -/
def Owes (c : Cpu.M Unit) (W : World) (s : St) (k : St → Option β) (r : β) : Prop := ∃ s' : St, k s' = some r ∧ s.M.Like s'.M ∧ Does c W s.view () s'.view

variable {k : St → Option β}

theorem Owes.here (h : k s = some r) : Owes (pure ()) W s k r := ⟨s, h, .refl _, rfl⟩
theorem Owes.read {α : Type} {x : Cpu.M α} {f : α → Cpu.M Unit} {a : α} (h : Does x W s.view a s.view) (h' : Owes (f a) W s k r) : Owes (x >>= f) W s k r :=
  let ⟨s', h1, h2, h3⟩ := h'; ⟨s', h1, h2, .bind h h3⟩
theorem Owes.then {c : Cpu.M Unit} {f : Unit → Cpu.M Unit} {k' : St → Option β} (h : Owes c W s k' r) (h' : ∀ s', s.M.Like s'.M → k' s' = some r → Owes (f ()) W s' k r) :
    Owes (c >>= f) W s k r :=
  let ⟨s₁, h1, h2, h3⟩ := h; let ⟨s₂, h4, h5, h6⟩ := h' s₁ h2 h1; ⟨s₂, h4, h2.trans h5, .bind h3 h6⟩
theorem Owes.flags {f : Cpu.Flags} {c : Unit → Cpu.M Unit} (h : Owes (c ()) W (s.flags f) k r) : Owes (Cpu.setFlags f >>= c) W s k r :=
  let ⟨s', h1, h2, h3⟩ := h; ⟨s', h1, h2, .bind (s₁ := (s.flags f).view) rfl h3⟩

theorem ofNat_toNat {x : BitVec w} : BitVec.ofNat w x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem carry_eq : s.carry k = k s := by
  unfold St.carry
  rw [yes_eq]; cases h : s.F.cf <;> (simp only [Bool.false_eq_true, ite_true, ite_false]; exact congrArg k (by unfold St.flags; rw [← h]))
theorem vreg {q : Reg} : (s.view.reg q).toNat = s.reg q := Nat.mod_eq_of_lt bits_lt

theorem putReg_ok {q : Reg} (hv : v < 2 ^ 64) (h : putReg s q v k = some r) : Owes (Cpu.putReg q (.ofNat 64 v)) W s k r := by
  refine ⟨_, (force_eq _ _).symm.trans h, .refl _, congrArg (fun g => some ((), ({ s.view with reg := g } : State))) (funext fun p => ?_)⟩
  show (if p = q then _ else _) = BitVec.ofNat 64 (bits (putBits _ _ _ _) _ _)
  split
  · next e => subst e; rw [bits_in hv (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, bits_all hv]
  · next e =>
    have : p.val ≠ q.val := fun h => e (Fin.ext h)
    rw [bits_put hv (by show 64 * p.val + 64 ≤ 64 * q.val ∨ 64 * q.val + 64 ≤ 64 * p.val; omega)]; rfl
theorem putReg_val {q : Reg} {x : Word} (h : force x.toNat (fun v => putReg s q v k) = some r) : Owes (Cpu.putReg q x) W s k r := by
  rw [force_eq] at h; exact ofNat_toNat (x := x) ▸ putReg_ok x.isLt h

/-- The sizes that the decoder gives. -/
def size (w : Nat) : Bool := w == 8 || w == 16 || w == 32 || w == 64
theorem size_eq (h : size w = true) : ∃ c, w = 8 * c ∧ 0 < c ∧ c ≤ 8 := by
  simp only [size, Bool.or_eq_true, beq_iff_eq] at h; exact ⟨w / 8, by omega, by omega, by omega⟩

theorem setReg_ok {q : Reg} (hw : size w = true) (hv : v < 2 ^ w) (h : setReg w s q v k = some r) : Owes (Cpu.setReg q (BitVec.ofNat w v)) W s k r := by
  have hv64 : v < 2 ^ 64 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by obtain ⟨c, rfl, h⟩ := size_eq hw; omega))
  have hz : (BitVec.ofNat w v).setWidth 64 = .ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  unfold setReg at h
  refine .read .get ?_
  dsimp only
  rw [hz]
  rw [yes_eq] at h
  split at h <;> rename_i h1
  · rw [ite_eq_left (Nat.ble_eq.mp h1)]; exact putReg_ok hv64 h
  · rw [ite_eq_right fun h => h1 (Nat.ble_eq.mpr h)]; exact putReg_val h
theorem setReg_val {q : Reg} {x : BitVec w} (hw : size w = true) (h : force x.toNat (fun v => setReg w s q v k) = some r) : Owes (Cpu.setReg q x) W s k r := by
  rw [force_eq] at h; exact ofNat_toNat (x := x) ▸ setReg_ok hw x.isLt h

/-! ### Operands -/

theorem readLoc_ok {k : Nat → Option β} {l : Loc} (hf : Fine W s.M) (hw : size w = true) (h : readLoc w s l k = some r) :
    ∃ v, k v = some r ∧ v < 2 ^ w ∧ Does (l.read w) W s.view (.ofNat w v) s.view := by
  obtain ⟨c, hc, -, hc8⟩ := size_eq hw
  unfold readLoc at h
  cases l with
  | reg q =>
    refine ⟨_, (force_eq _ _).symm.trans h, bits_lt, congrArg (fun x => some (x, s.view)) (BitVec.eq_of_getLsbD_eq fun i hi => ?_)⟩
    show ((BitVec.ofNat 64 (s.reg q)).setWidth w).getLsbD i = _
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, St.reg, bits_bit, n_mul, hi, decide_true, Bool.true_and, show i < 64 by omega]
  | high q => exact ⟨_, (force_eq _ _).symm.trans h, BitVec.isLt _, congrArg (fun x => some (x, s.view)) ofNat_toNat.symm⟩
  | mem a =>
    obtain ⟨v, h1, h2, h3⟩ := load_ok hf hc hc8 ((force_eq _ _).symm.trans h)
    rw [ofNat_toNat] at h3; exact ⟨v, h1, h2, .bind .get h3⟩

theorem readSrc_ok {k : Nat → Option β} {x : Src} (hf : Fine W s.M) (hw : size w = true) (h : readSrc w s x k = some r) :
    ∃ v, k v = some r ∧ v < 2 ^ w ∧ Does (x.read w) W s.view (.ofNat w v) s.view := by
  cases x with
  | loc l => exact readLoc_ok hf hw h
  | imm u => exact ⟨_, (force_eq _ _).symm.trans h, BitVec.isLt _, congrArg (fun x => some (x, s.view)) ofNat_toNat.symm⟩

theorem writeLoc_ok {l : Loc} (hf : Fine W s.M) (hw : size w = true) (hv : v < 2 ^ w) (h : writeLoc w s l v k = some r) :
    Owes (l.write (BitVec.ofNat w v)) W s k r := by
  obtain ⟨c, hc, -, hc8⟩ := size_eq hw
  unfold writeLoc at h
  cases l with
  | reg q => exact setReg_ok hw hv h
  | high q => exact .read .get (putReg_val h)
  | mem a =>
    obtain ⟨m', h4, h5, h6⟩ := store_ok hf hc hc8 hv (k := fun M => k ⟨s.R, s.F, s.pc, M⟩) ((force_eq _ _).symm.trans h)
    rw [ofNat_toNat] at h6; exact ⟨_, h4, h5, .bind .get h6⟩
theorem writeLoc_val {l : Loc} {x : BitVec w} (hf : Fine W s.M) (hw : size w = true) (h : force x.toNat (fun v => writeLoc w s l v k) = some r) : Owes (l.write x) W s k r := by
  rw [force_eq] at h; exact ofNat_toNat (x := x) ▸ writeLoc_ok hf hw x.isLt h

theorem push_ok (hf : Fine W s.M) (hv : v < 2 ^ 64) (h : push s v k = some r) : Owes (Cpu.pushWord (.ofNat 64 v)) W s k r := by
  unfold push at h; rw [force_eq] at h
  obtain ⟨m', h1, h2, h3⟩ := store_ok hf (c := 8) rfl (Nat.le_refl _) hv h
  rw [ofNat_toNat] at h3
  obtain ⟨s', h4, h5, h6⟩ := putReg_ok (W := W) (BitVec.isLt _) h1
  rw [ofNat_toNat] at h6
  exact ⟨s', h4, h2.trans h5, .bind .get (.bind h3 (.bind .get (by dsimp only; rw [ite_eq_left (by decide), BitVec.setWidth_eq]; exact h6)))⟩

theorem pop_ok {k : Nat → St → Option β} (hf : Fine W s.M) (h : pop s k = some r) :
    ∃ v, ∃ s' : St, k v s' = some r ∧ v < 2 ^ 64 ∧ s.M.Like s'.M ∧ Does Cpu.popWord W s.view (.ofNat 64 v) s'.view := by
  obtain ⟨v, h1, h2, h3⟩ := load_ok hf (c := 8) rfl (Nat.le_refl _) h
  obtain ⟨s', h4, h5, h6⟩ := putReg_val (W := W) h1
  exact ⟨v, s', h4, h2, h5, .bind .get (.bind h3 (.bind (.bind .get (by dsimp only; rw [ite_eq_left (by decide), BitVec.setWidth_eq]; exact h6)) rfl))⟩

theorem target_ok {k : Nat → Option β} {x : Src} (hf : Fine W s.M) (h : target s x k = some r) : ∃ a, k a = some r ∧ Does (Cpu.target x) W s.view (.ofNat 64 a) s.view := by
  cases x with
  | imm d => exact ⟨_, (force_eq _ _).symm.trans h, congrArg (fun x => some (x, s.view)) ofNat_toNat.symm⟩
  | loc l => obtain ⟨v, h1, -, h3⟩ := readLoc_ok hf (w := 64) rfl h; exact ⟨v, h1, h3⟩

theorem jump_ok {a : Nat} (h : jump s a k = some r) : Owes (Cpu.jumpTo (.ofNat 64 a)) W s k r := ⟨_, h, .refl _, rfl⟩

/-! ### Instructions -/

def fits : Instr → Bool
  | .extend _ w «from» _ _ => size w && size «from»
  | .mov w _ _ | .alu _ w _ _ | .unary _ w _ | .shift _ w _ _ | .shiftx _ w _ _ _ | .mul _ w _ | .imul w _ _ _ | .lea w _ _ | .cmov _ w _ _ | .bt w _ _ | .tzcnt w _ _
  | .popcnt w _ _ => size w
  | _ => true

theorem exec_ok {i : Instr} (hf : Fine W s.M) (hW : W.flags = none4 ∧ W.word = 64) (hi : fits i = true) (h : exec i s k = some r) : Owes i.run W s k r := by
  refine .read .get (.read .read ?_)
  rw [hW.1]
  cases i with
  | mov w d x =>
    obtain ⟨v, h1, h2, h3⟩ := readSrc_ok hf hi h
    exact .read h3 (writeLoc_ok hf hi h2 h1)
  | extend signed w «from» d x =>
    simp only [fits, Bool.and_eq_true] at hi
    obtain ⟨v, h1, -, h3⟩ := readLoc_ok hf hi.2 h
    exact .read h3 (setReg_val hi.1 h1)
  | alu op w d x =>
    obtain ⟨b, h1, -, h3⟩ := readSrc_ok hf hi h
    obtain ⟨a, h4, -, h6⟩ := readLoc_ok hf hi h1
    refine .read h3 (.read h6 (.flags ?_))
    cases op <;> first | exact .here h4 | exact writeLoc_val (s := s.flags _) hf hi h4
  | unary op w d =>
    obtain ⟨a, h1, -, h3⟩ := readLoc_ok hf hi h
    rw [carry_eq] at h1
    exact .read h3 (.flags (writeLoc_val (s := s.flags _) hf hi h1))
  | shift op w d n =>
    obtain ⟨a, h1, -, h3⟩ := readLoc_ok hf hi h
    obtain ⟨n, h4, h5, h6⟩ := readSrc_ok hf (w := 8) rfl h1
    rw [carry_eq, force_eq] at h4
    refine .read h3 (.read h6 ?_)
    rw [show (BitVec.ofNat 8 n).toNat = n from Nat.mod_eq_of_lt h5]
    exact .flags (writeLoc_val (s := s.flags _) hf hi h4)
  | shiftx op w d x n =>
    obtain ⟨a, h1, -, h3⟩ := readLoc_ok hf hi h
    exact .read (a := (s.view.reg n).setWidth w) rfl (.read h3 (setReg_val hi h1))
  | mul signed w x =>
    obtain ⟨b, h1, -, h3⟩ := readLoc_ok hf hi h
    refine .read (a := (s.view.reg 0).setWidth w) rfl (.read h3 ?_)
    dsimp only at h1 ⊢
    split at h1
    · cases h1
    next h8 =>
    rw [ite_eq_right h8]
    exact .then (setReg_val hi h1) fun _ _ h => .then (setReg_val hi h) fun _ _ h => .flags (c := pure) (.here h)
  | imul w d a b =>
    obtain ⟨a, h1, -, h3⟩ := readLoc_ok hf hi h
    obtain ⟨b, h4, -, h6⟩ := readSrc_ok hf hi h1
    exact .read h3 (.read h6 (.then (setReg_val hi h4) fun _ _ h => .flags (c := pure) (.here h)))
  | lea w d a => exact .read .get (setReg_val hi h)
  | cmov c w d x => exact .read (a := (s.view.reg _).setWidth w) rfl (setReg_val hi h)
  | set c d => exact writeLoc_val hf rfl h
  | bt w a n =>
    obtain ⟨n, h1, h2, h3⟩ := readSrc_ok hf hi h
    refine .read (a := (s.view.reg a).setWidth w) rfl (.read h3 (.flags (c := pure) (.here ?_)))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]; exact h1
  | tzcnt w d x =>
    obtain ⟨v, h1, -, h3⟩ := readLoc_ok hf hi h
    refine .read h3 ?_
    dsimp only at h1 ⊢
    split at h1
    · next h0 =>
      rw [ite_eq_left h0]
      refine .read (a := W) .read ?_
      rw [hW.2]
      exact .then (setReg_ok (w := 64) rfl (by decide) h1) fun _ _ h => .flags (c := pure) (.here h)
    next h0 =>
    rw [ite_eq_right h0]
    exact .then (setReg_val hi h1) fun _ _ h => .flags (c := pure) (.here h)
  | popcnt w d x =>
    obtain ⟨v, h1, -, h3⟩ := readLoc_ok hf hi h
    exact .read h3 (.then (setReg_val hi h1) fun _ _ h => .flags (c := pure) (.here h))
  | push x =>
    obtain ⟨v, h1, h2, h3⟩ := readSrc_ok hf (w := 64) rfl h
    exact .read h3 (push_ok hf h2 h1)
  | pop d =>
    obtain ⟨v, s₁, h1, h2, h3, h4⟩ := pop_ok hf h
    obtain ⟨s', h5, h6, h7⟩ := setReg_ok (W := W) (w := 64) rfl h2 h1
    exact ⟨s', h5, h3.trans h6, .bind h4 h7⟩
  | jcc c d =>
    replace h := (yes_eq _ _ _).symm.trans h
    show Owes (if Cpu.holds c s.F = true then _ else _) W s k r
    split at h <;> rename_i hh
    · rw [ite_eq_left hh]
      rw [force_eq] at h; exact .read .get (ofNat_toNat (x := s.view.pc + d) ▸ jump_ok h)
    · rw [ite_eq_right hh]; exact .here h
  | jmp x =>
    obtain ⟨a, h1, h2⟩ := target_ok hf h
    exact .read h2 (jump_ok h1)
  | call x =>
    obtain ⟨a, h1, h2⟩ := target_ok hf h
    rw [force_eq] at h1; exact .read h2 (.read .get (.then (ofNat_toNat (x := s.view.pc) ▸ push_ok hf (BitVec.isLt _) h1) fun _ _ h => jump_ok h))
  | ret =>
    obtain ⟨v, s₁, h1, -, h3, h4⟩ := pop_ok hf h
    obtain ⟨s', h5, h6, h7⟩ := jump_ok (W := W) h1
    exact ⟨s', h5, h3.trans h6, .bind h4 h7⟩
  | nop => exact .here h
  | ud2 => cases h
end
end Soulgem.Accepts
