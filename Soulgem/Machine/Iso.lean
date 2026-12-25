import Soulgem.Machine.IsoOps

set_option autoImplicit true

namespace Soulgem.X86

def frameTo (fall : Nat → Bool) (z : Int) : Bool := decide (0 ≤ z ∧ z ≤ maxFrame) && fall z.toNat

/-- `d`: bytes between `rsp` and the return address. -/
def okDec (fall : Nat → Bool) (goto : Int64 → Nat → Bool) (d : Nat) (c : Dec) : Bool :=
  match c.instr with
  | .kraken (.avx ..) => false
  | .extra _ e => okExtra e && fall d
  | .kraken (.regular asz w op) =>
    match w, op with
    | .W64, .add (.reg (.low .rsp .W64)) (.imm (.int64 k)) => frameTo fall (d - k.toInt)
    | .W64, .sub (.reg (.low .rsp .W64)) (.imm (.int64 k)) => frameTo fall (d + k.toInt)
    | .W64, .lea (.low .rsp .W64) ⟨some (.reg .rsp), none, .int64 k⟩ => decide (asz = .W64) && frameTo fall (d - k.toInt)
    | .W64, .push _ => frameTo fall (d + 8)
    | .W64, .pop (.reg r) => notRsp r && frameTo fall (d - 8)
    | _, .jcc _ _ => fall d && goto c.rel d
    | _, .jmp (.rel (.int64 k)) => goto k d
    | _, .call (.rel (.int64 k)) => fall d && goto k 0
    | _, .ret => decide (d = 0)
    | _, op => okOp asz d op && fall d

structure Region where
  V : Int64 → Nat → Prop
  E : Int64 → Prop
  stop : Int64

def Region.At (G : Region) (a : Int64) (d : Nat) : Prop := G.V a d ∨ (G.E a ∧ d = 0)

def word (m : DataMem) (r : Nat) : Option Int64 :=
  (m.loadInt (BitVec.ofNat 64 r) 8).map fun x => .ofBitVec (.ofInt 64 x)

inductive Rets (K : Stack) (G : Region) (m : DataMem) : Nat → Prop
  | last : word m K.top = some G.stop → Rets K G m K.top
  | frame : K.bot ≤ r → d ≤ maxFrame → word m r = some a → G.V a d → Rets K G m (r + 8 + d) → Rets K G m r

theorem Rets.le {K G m r} (h : Rets K G m r) : r ≤ K.top := by
  induction h <;> omega

theorem word_congr {m m' : DataMem} {r : Nat} (hr : r + 8 < 2 ^ 64)
    (h : ∀ a : Addr, r ≤ a.toNat → a.toNat < r + 8 → m'[a]? = m[a]?) : word m' r = word m r := by
  unfold word
  rw [Mem.loadInt_congr (m := m') (m' := m)]
  intro i hi
  have : ((BitVec.ofNat 64 r).plus i).toNat = r + i := by
    rw [toNat_plus] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega
  simp only [Std.ExtHashMap.get?_eq_getElem?]
  exact h _ (by show r ≤ ((BitVec.ofNat 64 r).plus i).toNat; omega)
    (by show ((BitVec.ofNat 64 r).plus i).toNat < _; omega)

theorem Rets.congr {K G m m' r} (hK : K.Ok) (h : Rets K G m r)
    (hm : ∀ a : Addr, r ≤ a.toNat → a.toNat < K.top + 8 → m'[a]? = m[a]?) : Rets K G m' r := by
  have := hK.high
  induction h with
  | last h => exact .last (by rw [word_congr (by omega) fun a x y => hm a x y]; exact h)
  | frame hb hd hw hv ht ih =>
    have := ht.le
    refine .frame hb hd ?_ hv (ih fun a x y => hm a (by omega) y)
    rw [word_congr (by omega) fun a x y => hm a x (by omega)]; exact hw

/-- `J` reads only what the unproved code cannot change. -/
def Stable (K : Stack) (J : Proc → Prop) : Prop :=
  ∀ p p' : Proc, p'.guards = p.guards → p'.reads = p.reads → p'.reported = p.reported →
    (∀ a : Addr, p.data.dmem[a]?.isSome → p'.data.dmem[a]?.isSome) →
    (∀ a : Addr, lowEnd ≤ a.toNat → ¬ (K.bot - guardLen ≤ a.toNat ∧ a.toNat < K.top) →
      p'.data.dmem[a]? = p.data.dmem[a]?) → J p → J p'

def Proc.sp (p : Proc) : Nat := (p.data.regs.get64 .rsp).toNat

structure Inv (K : Stack) (G : Region) (J : Proc → Prop) (p : Proc) (d : Nat) : Prop where
  rets : Rets K G p.data.dmem (p.sp + d)
  bot : K.bot ≤ p.sp + d
  frame : d ≤ maxFrame
  guard : ⟨.ofNat 64 (K.bot - guardLen), guardLen⟩ ∈ p.guards
  known : ∀ a : Addr, K.bot ≤ a.toNat → a.toNat < K.top → p.data.dmem[a]?.isSome
  held : J p

inductive Out (K : Stack) (G : Region) (J : Proc → Prop) (p : Proc) : Prop
  | at (d : Nat) : G.At p.pc d → Inv K G J p d → Out K G J p
  | stop : p.pc = G.stop → J p → Out K G J p

section
variable {K : Stack} {G : Region} {J : Proc → Prop} {p : Proc} {d : Nat}

theorem Inv.move (hK : K.Ok) (hJ : Stable K J) (h : Inv K G J p d) {s : MachineData} {pc : Int64} {d' lo : Nat}
    (hs : (s.regs.get64 .rsp).toNat + d' = p.sp + d) (hd : d' ≤ maxFrame) (hlo : K.bot - guardLen ≤ lo)
    (kn : ∀ a : Addr, p.data.dmem[a]?.isSome → s.dmem[a]?.isSome)
    (hm : ∀ a : Addr, lowEnd ≤ a.toNat → ¬ (lo ≤ a.toNat ∧ a.toNat < p.sp + d) → s.dmem[a]? = p.data.dmem[a]?) :
    Inv K G J { p with data := s, pc } d' := by
  have h1 := hK.low; have h2 := h.rets.le; have h3 := h.bot
  simp only [guardLen] at h1 hlo
  refine ⟨?_, by show _ ≤ (s.regs.get64 .rsp).toNat + _; omega, hd, h.guard, fun a x y => kn a (h.known a x y), ?_⟩
  · show Rets K G s.dmem ((s.regs.get64 .rsp).toNat + _)
    rw [hs]
    exact h.rets.congr hK fun a x _ => hm a (Nat.le_trans (Nat.le_trans (Nat.le_of_add_right_le h1) h3) x)
      fun y => absurd y.2 (Nat.not_lt.mpr x)
  · exact hJ p _ rfl rfl rfl kn (fun a x y => hm a x (by simp only [guardLen] at y; omega)) h.held

theorem toNat_addInt (r : BitVec 64) (k : Int64) (h0 : 0 ≤ (r.toNat : Int) + k.toInt)
    (h1 : (r.toNat : Int) + k.toInt < 2 ^ 64) : ((r + k.toBitVec).toNat : Int) = r.toNat + k.toInt := by
  have hz : k.toBitVec.toInt = k.toInt := rfl
  have := BitVec.toInt_eq_toNat_cond k.toBitVec
  have := k.toBitVec.isLt
  rw [BitVec.toNat_add]
  split at * <;> omega

theorem toNat_subInt (r : BitVec 64) (k : Int64) (h0 : 0 ≤ (r.toNat : Int) - k.toInt)
    (h1 : (r.toNat : Int) - k.toInt < 2 ^ 64) : ((r - k.toBitVec).toNat : Int) = r.toNat - k.toInt := by
  have hz : k.toBitVec.toInt = k.toInt := rfl
  have := BitVec.toInt_eq_toNat_cond k.toBitVec
  have := k.toBitVec.isLt
  have := r.isLt
  rw [BitVec.toNat_sub]
  split at * <;> omega

structure Checked (img : Bytes) (e : Elf) (G : Region) (a : Int64) (d : Nat) (c : Dec)
    (fall : Nat → Bool) (goto : Int64 → Nat → Bool) : Prop where
  code : fetch img e a = some (.op c)
  ok : okDec fall goto d c = true
  fall : ∀ d', fall d' = true → G.V (a + .ofNat c.len) d'
  goto : ∀ k d', goto k d' = true → G.At (a + .ofNat c.len + k) d'

def Post (K : Stack) (G : Region) (J : Proc → Prop) (p : Proc) : Outcome → Prop
  | .next s => Out K G J { p with data := s.data, pc := s.pc }
  | .fault => True
  | .wild => False

theorem push_range {r : BitVec 64} (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  have := r.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem wp_pushStore (hK : K.Ok) (h : Inv K G J p d) {e : Elf} {s : MachineData} {v : BitVec 64}
    {ret : MachineData → Effects} (hm : s.dmem = p.data.dmem) {r : BitVec 64} (hr : r.toNat = p.sp - 8)
    (hc : ∀ m : DataMem, (∀ a : Addr, p.data.dmem[a]?.isSome → m[a]?.isSome) →
      (∀ a : Addr, ¬ (r.toNat ≤ a.toNat ∧ a.toNat < p.sp) → m[a]? = p.data.dmem[a]?) →
      K.bot ≤ r.toNat → word m r.toNat = some (.ofBitVec v) →
      wp e p.guards (Post K G J p) (ret { s with dmem := m })) :
    wp e p.guards (Post K G J p) (s.store (w := .W64) r v ret) := by
  have h1 := hK.low; have h2 := h.rets.le; have h3 := h.bot; have h4 := h.frame; have h5 := hK.high
  simp only [guardLen, lowEnd, maxFrame] at h1 h4
  have pl : ∀ i < 8, (r.plus i).toNat = r.toNat + i := fun i hi => toNat_plus (by omega)
  by_cases hb : K.bot ≤ r.toNat
  · have kn : Known s.dmem r 8 := fun i hi => by
      rw [hm]; exact h.known _ (by rw [pl i hi]; omega) (by rw [pl i hi]; omega)
    refine wp_store (loadInt_isSome kn) (fun _ => trivial) (hc _ ?_ ?_ hb ?_)
    · rw [hm]; exact fun a ha => isSome_storeBytes _ _ ha
    · intro a ha
      rw [← hm]
      have := Mem.get?_storeInt_of_ne s.dmem r a 8 v.toInt (by
        rintro i hi rfl
        have := pl i hi
        exact ha ⟨by show _ ≤ (r.plus i).toNat; omega, by show (r.plus i).toNat < _; omega⟩)
      simpa [Std.ExtHashMap.get?_eq_getElem?] using this
    · have hx : BitVec.ofNat 64 r.toNat = r := by simp
      unfold word
      rw [hx]
      show Option.map _ (Mem.loadInt (Mem.storeInt s.dmem r 8 v.toInt) r 8) = _
      rw [Mem.loadInt_storeInt _ _ _ _ (by decide)]
      simp only [Option.map_some]
      congr 2
      exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  · unfold MachineData.store
    refine ⟨fun _ => trivial, fun hn => absurd ?_ hn⟩
    refine ⟨0, by decide, .inl ⟨_, h.guard, r.toNat - (K.bot - 65536), ?_, ?_⟩⟩
    · simp only [guardLen]; omega
    · apply BitVec.eq_of_toNat_eq
      have := pl 0 (by omega)
      rw [this, toNat_plus] <;> simp only [guardLen, BitVec.toNat_ofNat] <;> omega

theorem isolated_instr (hK : K.Ok) (hJ : Stable K J) {img : Bytes} {e : Elf} {c : Dec} {fall goto}
    (hc : Checked img e G p.pc d c fall goto) (h : Inv K G J p d) :
    wp e p.guards (Post K G J p) (c.run p.data p.pc) := by
  have h1 := hK.low; have h2 := h.rets.le; have h3 := h.bot; have h4 := h.frame; have h5 := hK.high
  have h4' := h4
  have hF : maxFrame = 61440 := rfl
  simp only [guardLen, lowEnd, maxFrame] at h1 h4
  obtain ⟨data, pc, gs, rs, out⟩ := p
  obtain ⟨instr, len, rel⟩ := c
  obtain ⟨hcode, ok, hfall, hgoto⟩ := hc
  clear hcode
  have stay : ∀ {s : MachineData} {t : Int64} {d' : Nat}, G.At t d' →
      s.dmem = data.dmem → (s.regs.get64 .rsp).toNat + d' = (data.regs.get64 .rsp).toNat + d → d' ≤ maxFrame →
      Post K G J ⟨data, pc, gs, rs, out⟩ (.next ⟨s, t⟩) := fun ht hm hs hd =>
    .at _ ht (h.move hK hJ hs hd (Nat.le_refl _) (fun a x => hm ▸ x) fun a _ _ => by rw [hm])
  simp only [Proc.sp] at h2 h3
  rcases instr with ⟨⟨asz, w, op⟩ | _⟩ | ⟨asz, x⟩
  rotate_left
  · cases ok
  · let _ : Labels := ⟨fun _ => pc + .ofNat len + rel⟩
    simp only [okDec, Bool.and_eq_true] at ok
    exact wp_extra (jmp := fun a s => .done ⟨s, a⟩) trivial ok.1 fun s' hr hm => stay (.inl (hfall _ ok.2)) hm (by rw [hr]) h4'
  · 
    let _ : Labels := ⟨fun _ => pc + .ofNat len + rel⟩
    let _ : AddressSize := ⟨asz⟩
    simp only [okDec] at ok
    simp only [Dec.run, Op.interp, Instr.interp, wp]
    split at ok
    · next k =>
      simp only [frameTo, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [Operation.interp, Operand.interp, RegOrMem.interp, ConstExpr.interp, MachineData.set,
        MachineData.setReg, wp, Reg64s.get_low_W64, Reg64s.set_low_W64, BitVec.truncate_eq_setWidth,
        BitVec.setWidth_eq]
      have hk := toNat_addInt (data.regs.get64 .rsp) k (by omega) (by omega)
      rw [BitVec.add_comm] at hk
      exact stay (.inl (hfall _ ok.2)) rfl (by rw [get64_set64_rsp]; omega) (by omega)
    · next k =>
      simp only [frameTo, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [Operation.interp, Operand.interp, RegOrMem.interp, ConstExpr.interp, MachineData.set,
        MachineData.setReg, wp, Reg64s.get_low_W64, Reg64s.set_low_W64, BitVec.truncate_eq_setWidth,
        BitVec.setWidth_eq]
      have hk := toNat_subInt (data.regs.get64 .rsp) k (by omega) (by omega)
      exact stay (.inl (hfall _ ok.2)) rfl (by rw [get64_set64_rsp]; omega) (by omega)
    · next k =>
      simp only [frameTo, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨rfl, ok⟩ := ok
      simp only [Operation.interp, MachineData.setReg, wp, Reg64s.set_low_W64, AddrExpr.interp_base]
      have hk := toNat_addInt (data.regs.get64 .rsp) k (by omega) (by omega)
      exact stay (.inl (hfall _ ok.2)) rfl (by rw [get64_set64_rsp]; omega) (by omega)
    · next src =>
      simp only [frameTo, Bool.and_eq_true, decide_eq_true_eq] at ok
      have hr := push_range (r := data.regs.get64 .rsp) (by omega)
      have hr' : ((data.regs.set64 .rsp (data.regs.get64 .rsp - Width.bytesv .W64)).get64 .rsp).toNat =
        (data.regs.get64 .rsp).toNat - 8 := by rw [get64_set64_rsp]; exact hr
      simp only [Operation.interp]
      refine wp_opnd (Q := Post K G J ⟨data, pc, gs, rs, out⟩) trivial fun v => ?_
      refine wp_pushStore hK h rfl hr fun m kn hm _ _ => ?_
      refine .at _ (.inl (hfall _ ok.2)) (h.move hK hJ (lo := (data.regs.get64 .rsp).toNat - 8) ?_ (by omega) (by simp only [guardLen]; omega) kn fun a _ x => ?_)
      · show ((data.regs.set64 .rsp (data.regs.get64 .rsp - Width.bytesv .W64)).get64 .rsp).toNat + ((d : Int) + 8).toNat = (data.regs.get64 .rsp).toNat + d
        rw [hr']; omega
      · refine hm a fun y => x ?_
        have y1 : (data.regs.get64 .rsp - 8#64).toNat ≤ a.toNat := y.1
        have y2 : a.toNat < (data.regs.get64 .rsp).toNat := y.2
        show _ ∧ a.toNat < (data.regs.get64 .rsp).toNat + d
        omega
    · next r =>
      simp only [frameTo, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [Operation.interp, MachineData.set]
      refine wp_loadAny (Q := Post K G J ⟨data, pc, gs, rs, out⟩) trivial fun v => ?_
      have hk : (data.regs.get64 .rsp + Width.bytesv .W64).toNat = (data.regs.get64 .rsp).toNat + 8 := by
        rw [BitVec.toNat_add]; simp only [Width.bytesv, Width.bytes, BitVec.toNat_ofNat]; omega
      refine stay (.inl (hfall _ ok.2.2)) rfl ?_ (by omega)
      show ((Reg64s.set _ _ _).get64 _).toNat + _ = _
      rw [get64_set ok.1, get64_set64_rsp, hk]; omega
    · simp only [Bool.and_eq_true] at ok
      rw [wp_jcc]
      exact ⟨fun _ => stay (hgoto _ _ ok.2) rfl rfl h4', fun _ => stay (.inl (hfall _ ok.1)) rfl rfl h4'⟩
    · next k =>
      simp only [Operation.interp, RelRegOrMem.interp, ConstExpr.interp]
      exact stay (hgoto _ _ ok) rfl rfl h4'
    · next k =>
      simp only [Bool.and_eq_true] at ok
      have hr := push_range (r := data.regs.get64 .rsp) (by omega)
      have hr' : ((data.regs.set64 .rsp (data.regs.get64 .rsp - Width.bytesv .W64)).get64 .rsp).toNat =
        (data.regs.get64 .rsp).toNat - 8 := by rw [get64_set64_rsp]; exact hr
      simp only [Operation.interp, RelRegOrMem.interp, ConstExpr.interp]
      refine wp_pushStore (s := { data with regs := data.regs.set64 .rsp (data.regs.get64 .rsp - Width.bytesv .W64) }) hK h rfl hr fun m kn hm hb hw => ?_
      simp only [Proc.sp] at hm hw hb
      have hb' : K.bot ≤ (data.regs.get64 .rsp).toNat - 8 := by rw [← hr]; exact hb
      refine .at 0 (hgoto _ _ ok.2) ⟨?_, ?_, by decide, h.guard, fun a x y => kn a (h.known a x y), ?_⟩
      · refine .frame ?_ h4' ?_ (hfall _ ok.1) ?_
        · show _ ≤ (Reg64s.get64 _ _).toNat + 0; rw [hr']; omega
        · show word m ((Reg64s.get64 _ _).toNat + 0) = _
          rw [hr', Nat.add_zero, ← hr]; exact hw
        · show Rets K G m ((Reg64s.get64 _ _).toNat + 0 + 8 + d)
          rw [hr', show (data.regs.get64 .rsp).toNat - 8 + 0 + 8 + d = (data.regs.get64 .rsp).toNat + d by omega]
          exact h.rets.congr hK fun a x _ => hm a fun y => by
            have y2 : a.toNat < (data.regs.get64 .rsp).toNat := y.2
            omega
      · show _ ≤ (Reg64s.get64 _ _).toNat + 0; rw [hr']; omega
      · exact hJ ⟨data, pc, gs, rs, out⟩ _ rfl rfl rfl kn (fun a _ y => hm a (by simp only [guardLen] at y; omega)) h.held
    · obtain rfl : d = 0 := of_decide_eq_true ok
      simp only [Operation.interp]
      have hx : BitVec.ofNat 64 (data.regs.get64 .rsp).toNat = data.regs.get64 .rsp := by simp
      have hw : ∀ a, word data.dmem (data.regs.get64 .rsp).toNat = some a →
          ∃ i, Mem.loadInt data.dmem (data.regs.get64 .rsp) 8 = some i ∧ Int64.ofBitVec (.ofInt 64 i) = a := by
        intro a h; unfold word at h; rw [hx] at h; exact Option.map_eq_some_iff.mp h
      have hr := h.rets
      simp only [Proc.sp, Nat.add_zero] at hr
      generalize hsp : (data.regs.get64 .rsp).toNat = r at hr hw
      cases hr with
      | last hl =>
        obtain ⟨i, hi, hs⟩ := hw _ hl
        exact wp_load hi (fun _ => trivial) (.stop hs (hJ ⟨data, pc, gs, rs, out⟩ _ rfl rfl rfl (fun _ h => h) (fun _ _ _ => rfl) h.held))
      | @frame _ d' a hb hd hl hv ht =>
        obtain ⟨i, hi, hs⟩ := hw _ hl
        have hk : ((data.regs.set64 .rsp (data.regs.get64 .rsp + 8)).get64 .rsp).toNat = r + 8 := by
          have := ht.le
          rw [get64_set64_rsp, BitVec.toNat_add, hsp]; show (r + 8) % _ = _; omega
        refine wp_load hi (fun _ => trivial) (.at d' (.inl (hs ▸ hv)) ⟨?_, ?_, hd, h.guard, h.known, ?_⟩)
        · show Rets K G data.dmem ((Reg64s.get64 _ _).toNat + d'); rw [hk]; exact ht
        · show _ ≤ (Reg64s.get64 _ _).toNat + d'; rw [hk]; omega
        · exact hJ ⟨data, pc, gs, rs, out⟩ _ rfl rfl rfl (fun _ h => h) (fun _ _ _ => rfl) h.held
    · simp only [Bool.and_eq_true] at ok
      refine wp_ok (Q := Post K G J ⟨data, pc, gs, rs, out⟩) trivial (r := data.regs.get64 .rsp) (d := d) (by omega) rfl ok.1 fun s' k => ?_
      refine .at d (.inl (hfall _ ok.2)) (h.move hK hJ (by rw [k.rsp]; rfl) h.frame (lo := (data.regs.get64 .rsp).toNat) (by simp only [guardLen]; omega) k.known k.mem)

end

end Soulgem.X86
