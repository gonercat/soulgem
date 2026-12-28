import Soulgem.Machine.IsoOps

set_option autoImplicit true

namespace Soulgem.X86
open Cpu (Mem Word Instr)

def frameTo (fall : Nat → Bool) (z : Int) : Bool := decide (0 ≤ z ∧ z ≤ maxFrame) && fall z.toNat

/-- `d`: bytes between `rsp` and the return address. -/
def okInstr (fall : Nat → Bool) (goto : Word → Nat → Bool) (d : Nat) : Instr → Bool
  | .alu .add 64 (.reg 4) (.imm k) => frameTo fall (d - k.toInt)
  | .alu .sub 64 (.reg 4) (.imm k) => frameTo fall (d + k.toInt)
  | .lea 64 4 ⟨.reg 4, none, k, false⟩ => frameTo fall (d - k.toInt)
  | .push _ => frameTo fall (d + 8)
  | .pop r => r ≠ 4 && frameTo fall (d - 8)
  | .jcc _ k => fall d && goto k d
  | .jmp (.imm k) => goto k d
  | .call (.imm k) => fall d && goto k 0
  | .ret => decide (d = 0)
  | i => okOp d i && fall d

structure Region where
  V : Word → Nat → Prop
  E : Word → Prop
  stop : Word

def Region.At (G : Region) (a : Word) (d : Nat) : Prop := G.V a d ∨ (G.E a ∧ d = 0)

def word (m : Mem) (r : Nat) (a : Word) : Prop := Has m (.ofNat 64 r) 8 a.toNat

inductive Rets (K : Stack) (G : Region) (m : Mem) : Nat → Prop
  | last : word m K.top G.stop → Rets K G m K.top
  | frame : K.bot ≤ r → d ≤ maxFrame → word m r a → G.V a d → Rets K G m (r + 8 + d) → Rets K G m r

theorem Rets.le {K G m r} (h : Rets K G m r) : r ≤ K.top := by
  induction h <;> omega

theorem word.congr {m m' : Mem} {r : Nat} (hr : r + 8 < 2 ^ 64) (h : word m r a) (e : ∀ a : Word, r ≤ a.toNat → a.toNat < r + 8 → m' a = m a) : word m' r a :=
  Has.congr h fun i hi => by
    have : ((BitVec.ofNat 64 r).plus i).toNat = r + i := by rw [toNat_plus] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact e _ (by omega) (by omega)

theorem Rets.congr {K G m m' r} (hK : K.Ok) (h : Rets K G m r) (hm : ∀ a : Word, r ≤ a.toNat → a.toNat < K.top + 8 → m' a = m a) : Rets K G m' r := by
  have := hK.high
  induction h with
  | last h => exact .last (h.congr (by omega) fun a x y => hm a x y)
  | frame hb hd hw hv ht ih =>
    have := ht.le
    exact .frame hb hd (hw.congr (by omega) fun a x y => hm a x (by omega)) hv (ih fun a x y => hm a (by omega) y)

/-- `J` reads only what the unproved code cannot change. -/
def Stable (K : Stack) (J : Proc → Prop) : Prop :=
  ∀ p p' : Proc, p'.guards = p.guards → p'.reads = p.reads → p'.reported = p.reported →
    (∀ a, (p.cpu.mem a).isSome → (p'.cpu.mem a).isSome) →
    (∀ a : Word, lowEnd ≤ a.toNat → ¬ (K.bot - guardLen ≤ a.toNat ∧ a.toNat < K.top) → p'.cpu.mem a = p.cpu.mem a) → J p → J p'

def Proc.sp (p : Proc) : Nat := (p.cpu.reg 4).toNat

structure Inv (K : Stack) (G : Region) (J : Proc → Prop) (p : Proc) (d : Nat) : Prop where
  rets : Rets K G p.cpu.mem (p.sp + d)
  bot : K.bot ≤ p.sp + d
  frame : d ≤ maxFrame
  guard : ⟨.ofNat 64 (K.bot - guardLen), guardLen⟩ ∈ p.guards
  known : ∀ a : Word, K.bot ≤ a.toNat → a.toNat < K.top → (p.cpu.mem a).isSome
  held : J p

inductive Out (K : Stack) (G : Region) (J : Proc → Prop) (p : Proc) : Prop
  | at (d : Nat) : G.At p.pc d → Inv K G J p d → Out K G J p
  | stop : p.pc = G.stop → J p → Out K G J p

structure Checked (img : Bytes) (e : Elf) (G : Region) (a : Word) (d : Nat) (i : Instr) (len : Nat) (fall : Nat → Bool) (goto : Word → Nat → Bool) : Prop where
  code : Cpu.fetch img e a = some (.op i len)
  ok : okInstr fall goto d i = true
  fall : ∀ d', fall d' = true → G.V (a + .ofNat 64 len) d'
  goto : ∀ k d', goto k d' = true → G.At (a + .ofNat 64 len + k) d'

theorem push_range {r : Word} (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  have := r.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

section
variable {K : Stack} {G : Region} {J : Proc → Prop} {p : Proc} {d : Nat}

theorem Inv.move (hK : K.Ok) (hJ : Stable K J) (h : Inv K G J p d) {s : Cpu.State} {d' lo : Nat}
    (hs : (s.reg 4).toNat + d' = p.sp + d) (hd : d' ≤ maxFrame) (hlo : K.bot - guardLen ≤ lo) (kn : ∀ a, (p.cpu.mem a).isSome → (s.mem a).isSome)
    (hm : ∀ a : Word, lowEnd ≤ a.toNat → ¬ (lo ≤ a.toNat ∧ a.toNat < p.sp + d) → s.mem a = p.cpu.mem a) : Inv K G J { p with cpu := s } d' := by
  have h1 := hK.low; have h2 := h.rets.le; have h3 := h.bot
  simp only [guardLen] at h1 hlo
  refine ⟨?_, by show _ ≤ (s.reg 4).toNat + _; omega, hd, h.guard, fun a x y => kn a (h.known a x y), ?_⟩
  · show Rets K G s.mem ((s.reg 4).toNat + _)
    rw [hs]
    exact h.rets.congr hK fun a x _ => hm a (Nat.le_trans (Nat.le_trans (Nat.le_of_add_right_le h1) h3) x) fun y => absurd y.2 (Nat.not_lt.mpr x)
  · exact hJ p _ rfl rfl rfl kn (fun a x y => hm a x (by simp only [guardLen] at y; omega)) h.held

/-- What a push leaves; below the stack it faults. -/
theorem Inv.pushed (hK : K.Ok) (h : Inv K G J p d) {e : Elf} {v : Word} (hf : ¬ Faults e p.guards true (p.cpu.reg 4 - 8) 8) :
    let m := poke p.cpu.mem (p.cpu.reg 4 - 8) 8 v.toNat
    K.bot ≤ p.sp - 8 ∧ (p.cpu.reg 4 - 8).toNat = p.sp - 8 ∧ word m (p.sp - 8) v ∧ ∀ a : Word, ¬ (p.sp - 8 ≤ a.toNat ∧ a.toNat < p.sp) → m a = p.cpu.mem a := by
  have h1 := hK.low; have h2 := h.rets.le; have h3 := h.bot; have h4 := h.frame; have h5 := hK.high
  simp only [guardLen, lowEnd, maxFrame] at h1 h4
  have hr : (p.cpu.reg 4 - 8).toNat = p.sp - 8 := push_range (r := p.cpu.reg 4) (by unfold Proc.sp at *; omega)
  have hb : K.bot ≤ p.sp - 8 := Classical.byContradiction fun hb => by
    refine not_faults_guard h.guard hf 0 (by decide) ⟨p.sp - 8 - (K.bot - 65536), by simp only [guardLen]; omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [toNat_plus (by omega), toNat_plus] <;> simp only [guardLen, BitVec.toNat_ofNat] <;> omega
  refine ⟨hb, hr, ?_, fun a ha => poke_other (by omega) (by omega)⟩
  unfold word
  rw [← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact Has.poke (fun i hi => h.known _ (by rw [toNat_plus (by omega)]; omega) (by rw [toNat_plus (by omega)]; omega)) (by decide) v.isLt

theorem isolated_instr (hK : K.Ok) (hJ : Stable K J) {img : Bytes} {e : Elf} {i : Instr} {len : Nat} {fall goto}
    (hc : Checked img e G p.pc d i len fall goto) (h : Inv K G J p d) {W : Cpu.World} (hW : Fits e p.guards W) :
    Yields i.run W { p.cpu with pc := p.pc + .ofNat 64 len } fun _ s => Out K G J { p with cpu := s } := by
  have h1 := hK.low; have h2 := h.rets.le; have h3 := h.bot; have h4 := h.frame; have h5 := hK.high
  have h4' := h4
  have hF : maxFrame = 61440 := rfl
  simp only [guardLen, lowEnd, maxFrame] at h1 h4
  obtain ⟨-, ok, hfall, hgoto⟩ := hc
  have stay : ∀ {s : Cpu.State} {d' : Nat}, G.At s.pc d' → s.mem = p.cpu.mem → (s.reg 4).toNat + d' = p.sp + d → d' ≤ maxFrame → Out K G J { p with cpu := s } :=
    fun ht hm hs hd => .at _ ht (h.move hK hJ hs hd (Nat.le_refl _) (fun a x => hm ▸ x) fun a _ _ => by rw [hm])
  have hsp : p.sp = (p.cpu.reg 4).toNat := rfl
  rw [hsp] at h2 h3
  unfold okInstr at ok
  split at ok
  all_goals try simp only [frameTo, Bool.and_eq_true, decide_eq_true_eq] at ok
  · next k =>
    have hk := toNat_addInt (p.cpu.reg 4) k (by omega) (by omega)
    refine .bind (.get (.bind (.read (.bind (.pure (.bind (.bind (.get (.pure (.bind (.modify (.setReg (by decide) ?_)))))))))))) 
    refine stay (.inl (hfall _ ok.2)) rfl ?_ (by omega)
    simp only [Cpu.Alu.run, Cpu.add, BitVec.setWidth_eq, if_pos, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
  · next k =>
    have hk := toNat_subInt (p.cpu.reg 4) k (by omega) (by omega)
    refine .bind (.get (.bind (.read (.bind (.pure (.bind (.bind (.get (.pure (.bind (.modify (.setReg (by decide) ?_))))))))))))
    refine stay (.inl (hfall _ ok.2)) rfl ?_ (by omega)
    simp only [Cpu.Alu.run, Cpu.sub, BitVec.setWidth_eq, if_pos, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; omega
  · next k =>
    have hk := toNat_addInt (p.cpu.reg 4) k (by omega) (by omega)
    refine .bind (.get (.bind (.read (.bind (.get (.setReg (by decide) (stay (.inl (hfall _ ok.2)) rfl ?_ (by omega))))))))
    show ((BitVec.setWidth 64 (BitVec.setWidth 64 (p.cpu.reg 4 + 0 + k))).toNat) + _ = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, show (0 : Word) = 0#64 from rfl, BitVec.add_zero]; omega
  · refine .bind (.get (.bind (.read (.bind (.any_src fun v => .push hW fun hf => ?_)))))
    obtain ⟨q1, q2, -, q4⟩ := h.pushed hK (v := v) hf
    refine .at _ (.inl (hfall _ ok.2)) (h.move hK hJ (lo := p.sp - 8) ?_ (by omega) (by simp only [guardLen]; omega) (fun a x => isSome_poke.trans x) fun a _ x => q4 a (by omega))
    show (p.cpu.reg 4 - 8).toNat + _ = _
    omega
  · next r =>
    refine .bind (.get (.bind (.read (.bind (.pop hW fun _ v _ => .setReg (by decide) (stay (.inl (hfall _ ok.2.2)) rfl ?_ (by omega)))))))
    show (if 4 = r then _ else p.cpu.reg 4 + 8).toNat + _ = _
    rw [if_neg (Ne.symm ok.1), BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  · next c k =>
    refine .bind (.get (.bind (.read (?_ : Yields (if Cpu.holds c p.cpu.flags = true then _ else _) W _ _))))
    split
    · exact .bind (.get (.modify (stay (hgoto _ _ ok.2) rfl rfl h4')))
    · exact .pure (stay (.inl (hfall _ ok.1)) rfl rfl h4')
  · exact .bind (.get (.bind (.read (.bind (.bind (.get (.pure (.modify (stay (hgoto _ _ ok) rfl rfl h4')))))))))
  · next k =>
    refine .bind (.get (.bind (.read (.bind (.bind (.get (.pure (.bind (.get (.bind (.push hW fun hf => .modify ?_)))))))))))
    obtain ⟨q1, q2, q3, q4⟩ := h.pushed hK (v := p.pc + .ofNat 64 len) hf
    have kn := fun a (x : (p.cpu.mem a).isSome) => (isSome_poke (a := p.cpu.reg 4 - 8) (n := 8) (v := (p.pc + .ofNat 64 len).toNat)).trans x
    refine .at 0 (hgoto _ _ ok.2) ⟨?_, ?_, by decide, h.guard, fun a x y => kn a (h.known a x y), ?_⟩
    · show Rets K G _ ((p.cpu.reg 4 - 8).toNat + 0)
      rw [q2]
      refine .frame q1 h4' q3 (hfall _ ok.1) ?_
      rw [show p.sp - 8 + 0 + 8 + d = p.sp + d by omega]
      exact h.rets.congr hK fun a x _ => q4 a (by omega)
    · show _ ≤ (p.cpu.reg 4 - 8).toNat + 0; omega
    · exact hJ p _ rfl rfl rfl kn (fun a _ y => q4 a (by simp only [guardLen] at y; omega)) h.held
  · subst ok
    refine .bind (.get (.bind (.read (.bind (.pop hW fun _ v hv => .modify ?_)))))
    have hr := h.rets
    have hx : ∀ {r a}, r = p.sp → word p.cpu.mem r a → v = a := fun e hw => by
      subst e; unfold word at hw
      rw [hsp, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hw
      rw [hv _ hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [Nat.add_zero] at hr
    generalize he : p.sp = r at hr
    have hh := hJ p { p with cpu := { p.cpu with reg := fun q => if q = 4 then p.cpu.reg 4 + 8 else p.cpu.reg q, pc := v } } rfl rfl rfl (fun _ h => h) (fun _ _ _ => rfl) h.held
    cases hr with
    | last hl => exact .stop (hx he.symm hl) hh
    | @frame _ d' a hb hd hl hv ht =>
      have hk : (p.cpu.reg 4 + 8).toNat = r + 8 := by
        have := ht.le
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
      refine .at d' (.inl ((hx he.symm hl : v = a) ▸ hv)) ⟨?_, ?_, hd, h.guard, h.known, hh⟩
      · show Rets K G p.cpu.mem ((p.cpu.reg 4 + 8).toNat + d'); rw [hk]; exact ht
      · show _ ≤ (p.cpu.reg 4 + 8).toNat + d'; omega
  · intro v t ht
    have k := ok_keeps ok.1 W _ v t (by show (p.cpu.reg 4).toNat + d < _; omega) ht
    exact .at d (.inl (by show G.V t.pc d; rw [k.pc]; exact hfall _ ok.2)) (h.move hK hJ (by rw [k.rsp]; rfl) h.frame (lo := p.sp) (by simp only [guardLen]; omega) k.known k.mem)

end

end Soulgem.X86
