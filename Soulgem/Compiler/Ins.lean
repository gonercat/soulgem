import Soulgem.Compiler.Isa

/-! One rule per instruction: `X.Sf i s` follows from `X.Sf` at the next one. -/

namespace Soulgem.C

open X86 X86.Ops

variable {X : Ctx} {i : Nat} {s : Cpu.State}

theorem low_signed {w v : Nat} (h : w ≤ v) (x : BitVec w) : (x.signExtend v).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < v by omega, decide_true, Bool.true_and, if_true]

def Bin.f (f : Bin) (a b : Cpu.Word) : Cpu.Word :=
  match f with
  | .add => a + b | .sub => a - b | .and => a &&& b | .xor => a ^^^ b | .or => a ||| b | .mul => a * b

set_option hygiene false in
macro "mi" h:ident : tactic => `(tactic| refine go $h fun rel hr W hW => .bind (.get (.bind (.read ?_))))

theorem Yields.reg {W : Cpu.World} {a : Gpr} {Q : Cpu.Word → Cpu.State → Prop} (h : Q (s.get a) s) : Yields (Cpu.getReg 64 a.no) W s Q :=
  .bind (.get (.pure (by rw [BitVec.setWidth_eq]; exact h)))

theorem s_mov {w d o v} (hw : Big w) (h : At X i (.mov w d o)) (hv : o.val w s v)
    (k : ∀ st, X.Sf (i + 1) (put s d (.ofNat 64 v) st)) (hb : v < 2 ^ w) : X.Sf i s := by
  mi h
  refine .bind (Yields.src hW (by rcases hw with rfl | rfl <;> decide) hv (.setReg (by rcases hw with rfl | rfl <;> decide) ?_))
  rw [BitVec.setWidth_ofNat_of_le_of_lt (by rcases hw with rfl | rfl <;> decide) hb]; exact k s.flags

/-- What stands at `o` may be unknown. -/
theorem s_peek {d o} (h : At X i (.mov 64 d o)) (k : ∀ v st, X.Sf (i + 1) (put s d v st)) : X.Sf i s := by
  mi h
  exact .bind (Yields.any_src fun v => .setReg (by decide) (k _ s.flags))

theorem s_big {d v} (h : At X i (.big d v)) (k : ∀ st, X.Sf (i + 1) (put s d (.ofNat 64 v) st)) : X.Sf i s := by
  mi h
  refine .bind (.pure (.setReg (by decide) ?_))
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]; exact k s.flags

theorem s_bin {f d o v} (h : At X i (.bin f d o)) (hv : o.val 64 s v)
    (k : ∀ st, X.Sf (i + 1) (put s d (f.f (s.get d) (.ofNat 64 v)) st)) : X.Sf i s := by
  cases f <;> mi h
  case mul =>
    refine .bind (Yields.reg (.bind (Yields.src hW (by decide) hv (.bind (.setReg (by decide) (.modify ?_))))))
    simp only [Cpu.multiply, if_pos, BitVec.setWidth_mul _ _ (show 64 ≤ 2 * 64 by decide), low_signed (show 64 ≤ 2 * 64 by decide)]
    exact k _
  all_goals
    refine .bind (Yields.src hW (by decide) hv (.bind (Yields.reg (.bind (.modify (.setReg (by decide) ?_))))))
    simp only [Cpu.Alu.run, Cpu.add, Cpu.sub, BitVec.setWidth_eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.sub_zero]
    exact k _

theorem s_sub {d a} (h : At X i (.bin .sub d (.r a)))
    (k : ∀ st : Cpu.Flags, st.zf = decide (s.get d = s.get a) → X.Sf (i + 1) (put s d (s.get d - s.get a) st)) : X.Sf i s := by
  mi h
  refine .bind (Yields.reg (.bind (Yields.reg (.bind (.modify (.setReg (by decide) ?_))))))
  simp only [Cpu.Alu.run, Cpu.sub, BitVec.setWidth_eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
  exact k _ (Bool.eq_iff_iff.mpr (by simp [Cpu.flagsOf, BitVec.sub_eq_iff_eq_add]; rfl))

theorem many_shl {w : Nat} : ∀ (n : Nat) (a : BitVec w) (c : Bool), (Cpu.Shift.shl.many n (a, c)).1 = a <<< n
  | 0, _, _ => (BitVec.shiftLeft_zero ..).symm
  | n + 1, a, c => by rw [BitVec.shiftLeft_add, ← many_shl n a c]; rfl

theorem many_shr {w : Nat} : ∀ (n : Nat) (a : BitVec w) (c : Bool), (Cpu.Shift.shr.many n (a, c)).1 = a >>> n
  | 0, _, _ => (BitVec.ushiftRight_zero ..).symm
  | n + 1, a, c => by rw [BitVec.shiftRight_add, ← many_shr n a c]; rfl

theorem s_shi {l d t} (h : At X i (.shi l d t)) (ht : 0 < t ∧ t < 64)
    (k : ∀ st, X.Sf (i + 1) (put s d (if l then s.get d <<< t else s.get d >>> t) st)) : X.Sf i s := by
  mi h
  refine .bind (Yields.reg (.bind (.pure (.bind (.modify (.setReg (by decide) ?_))))))
  have ht' : Cpu.maskCount 64 (((BitVec.ofNat 64 t).setWidth 8).toNat) = t := by simp [Cpu.maskCount]; omega
  have e (f) : (Cpu.Shift.run (if l then .shl else .shr) (s.get d) t s.flags f).1 = if l then s.get d <<< t else s.get d >>> t := by
    unfold Cpu.Shift.run; rw [if_neg (by omega)]; cases l; exact many_shr ..; exact many_shl ..
  rw [ht', BitVec.setWidth_eq]
  have := k (Cpu.Shift.run (if l then .shl else .shr) (s.get d) t s.flags W.flags).2
  rw [← e W.flags] at this; exact this

theorem s_shx {l d a t} (h : At X i (.shx l d a t))
    (k : ∀ st, X.Sf (i + 1) (put s d (if l then s.get a <<< (V s t % 64) else s.get a >>> (V s t % 64)) st)) : X.Sf i s := by
  mi h
  refine .bind (Yields.reg (.bind (Yields.reg (.setReg (by decide) ?_))))
  have := k s.flags
  rw [BitVec.setWidth_eq]
  cases l <;> simp only [if_true, if_false, Bool.false_eq_true, many_shl, many_shr] at this ⊢ <;> exact this

theorem s_lea {d a} (h : At X i (.lea d a)) (k : ∀ st, X.Sf (i + 1) (put s d (a.at s) st)) : X.Sf i s := by
  mi h
  refine .bind (.get (.setReg (by decide) ?_))
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, ad_eq]; exact k s.flags

theorem s_lea4 {d a} (h : At X i (.lea4 d a)) (k : ∀ st, X.Sf (i + 1) (put s d (.ofNat 64 ((a.at s).toNat % 2 ^ 32)) st)) :
    X.Sf i s := by
  mi h
  refine .bind (.get (.setReg (by decide) ?_))
  rw [ad_eq, show ((a.at _).setWidth 32).setWidth 64 = BitVec.ofNat 64 ((a.at s).toNat % 2 ^ 32) by apply BitVec.eq_of_toNat_eq; simp; rfl]; exact k s.flags

/-- The zeros below the lowest one, as the processor counts them. -/
def zeros (v : Cpu.Word) : Nat := Cpu.count (fun i => v &&& .ofNat 64 (2 ^ (i + 1) - 1) == 0) 64

theorem s_tz {d a} (h : At X i (.tz d a)) (h0 : s.get a ≠ 0)
    (k : ∀ st, X.Sf (i + 1) (put s d (.ofNat 64 (zeros (s.get a))) st)) : X.Sf i s := by
  mi h
  refine .bind (Yields.reg ?_)
  split
  · next e => exact absurd e h0
  · exact .bind (.setReg (by decide) (.modify (by rw [BitVec.setWidth_eq]; exact k _)))

theorem s_tz_zero {d a} (h : At X i (.tz d a)) (h0 : s.get a = 0) (k : ∀ v st, X.Sf (i + 1) (put s d v st)) : X.Sf i s := by
  mi h
  refine .bind (Yields.reg ?_)
  split
  · exact .bind (.read (.bind (.setReg (by decide) (.modify (k _ _)))))
  · next e => exact absurd h0 e

theorem s_cnt {d a} (h : At X i (.cnt d a)) (k : ∀ st, X.Sf (i + 1) (put s d (.ofNat 64 (Cpu.count (s.get a).getLsbD 64)) st)) : X.Sf i s := by
  mi h
  exact .bind (Yields.reg (.bind (.setReg (by decide) (.modify (by rw [BitVec.setWidth_eq]; exact k _)))))

theorem s_zx {d a v} (h : At X i (.zx d a)) (hv : Has s.mem (a.at s) 1 v) (hb : v < 256)
    (k : ∀ st, X.Sf (i + 1) (put s d (.ofNat 64 v) st)) : X.Sf i s := by
  mi h
  refine .bind (Yields.src (o := .m a) hW (by decide) hv (.setReg (by decide) ?_))
  rw [if_neg Bool.false_ne_true, show ((BitVec.ofNat 8 v).setWidth 32).setWidth 64 = BitVec.ofNat 64 v by apply BitVec.eq_of_toNat_eq; simp; omega]; exact k s.flags

def Opd.adr (s : Cpu.State) : Opd → Option Cpu.Word
  | .m a => some (a.at s)
  | .sl d => some (s.get .rsp + .ofNat 64 d)
  | _ => none

theorem s_st {w m o v a} (hw : Fit w) (h : At X i (.st w m o)) (hm : m.adr s = some a) (hv : o.val w s v)
    (k : ¬ Faults X.e X.gs true a (w / 8) → X.Sf (i + 1) { s with mem := poke s.mem a (w / 8) (v % 2 ^ w) }) : X.Sf i s := by
  mi h
  refine .bind (Yields.src hW (by rcases hw with rfl | rfl | rfl <;> decide) hv ?_)
  rw [← BitVec.toNat_ofNat] at k
  cases m with
  | m m => cases hm; exact .bind (.get (.store hW (by rw [ad_eq]; exact k)))
  | sl d => cases hm; exact .bind (.get (.store hW (by rw [sl_eq]; exact k)))
  | _ => cases hm

theorem s_push {a} (h : At X i (.push a)) (k : ¬ Faults X.e X.gs true (s.get .rsp - 8) 8 →
    ∀ st, X.Sf (i + 1) (put { s with mem := poke s.mem (s.get .rsp - 8) 8 (V s a) } .rsp (s.get .rsp - 8) st)) : X.Sf i s := by
  mi h
  exact .bind (Yields.reg (Yields.push hW fun hf => k hf s.flags))

theorem s_pop {a v} (h : At X i (.pop a)) (hv : Has s.mem (s.get .rsp) 8 v)
    (k : ∀ st, X.Sf (i + 1) (put (put s .rsp (s.get .rsp + 8) st) a (.ofNat 64 v) st)) : X.Sf i s := by
  mi h
  exact .bind (Yields.pop hW fun _ x hx => .setReg (by decide) (by rw [BitVec.setWidth_eq, hx v hv]; exact k s.flags))

theorem s_cmp {w a b u v} (hw : Big w) (h : At X i (.cmp w a b)) (ha : a.val w s u) (hi : ∀ n, a ≠ .i n) (hb : b.val w s v)
    (hu : u < 2 ^ w) (hv : v < 2 ^ w)
    (k : ∀ st : Cpu.Flags, st.zf = decide (u = v) → st.cf = decide (u < v) → X.Sf (i + 1) { s with flags := st }) : X.Sf i s := by
  have hw : w ≤ 64 := by rcases hw with rfl | rfl <;> decide
  mi h
  refine .bind (Yields.src hW hw hb (.bind (Yields.loc hW hw hi ha (.bind (.modify (.pure (k _ ?_ ?_)))))))
  · refine Bool.eq_iff_iff.mpr (beq_iff_eq.trans (Iff.trans ⟨fun e => ?_, fun e => ?_⟩ decide_eq_true_iff.symm))
    · have := congrArg (BitVec.toNat <| · + BitVec.ofNat w v) ((BitVec.sub_zero _).symm.trans e)
      simpa [BitVec.sub_add_cancel, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using this
    · subst e; exact (BitVec.sub_zero _).trans (BitVec.sub_self _)
  · simp only [Cpu.Alu.run, Cpu.sub, Cpu.flagsOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]; rfl

theorem s_test {a b v} (h : At X i (.test a b)) (hb : b.val 64 s v)
    (k : ∀ st : Cpu.Flags, st.zf = decide (s.get a &&& .ofNat 64 v = 0) → X.Sf (i + 1) { s with flags := st }) : X.Sf i s := by
  mi h
  exact .bind (Yields.src hW (by decide) hb (.bind (Yields.reg (.bind (.modify (.pure (k _ rfl)))))))

theorem s_jcc {c t} (h : At X i (.jcc c t)) (hy : Cpu.holds c.code s.flags = true → X.Sf t s)
    (hn : Cpu.holds c.code s.flags = false → X.Sf (i + 1) s) : X.Sf i s := by
  mi h
  show Yields (if Cpu.holds c.code s.flags = true then _ else _) W _ _
  split
  · next e => exact .bind (.get (.modify (by rw [hr _ rfl]; exact hy e)))
  · next e => exact .pure (hn (Bool.eq_false_iff.mpr e))

theorem s_jmp {t} (h : At X i (.jmp t)) (k : X.Sf t s) : X.Sf i s := by
  mi h
  exact .bind (.bind (.get (.pure (.modify (by rw [hr _ rfl]; exact k)))))

theorem s_call {t} (h : At X i (.call t)) (k : ¬ Faults X.e X.gs true (s.get .rsp - 8) 8 →
    ∀ st, X.Sf t (put { s with mem := poke s.mem (s.get .rsp - 8) 8 (X.pc (i + 1)).toNat } .rsp (s.get .rsp - 8) st)) : X.Sf i s := by
  mi h
  exact .bind (.bind (.get (.pure (.bind (.get (.bind (Yields.push hW fun hf => .modify (by rw [hr _ rfl]; exact k hf s.flags))))))))

theorem ret_yields {W : Cpu.World} (hW : Fits X.e X.gs W) {a : Cpu.Word} (hw : Has s.mem (s.get .rsp) 8 a.toNat) {Q : Unit → Cpu.State → Prop}
    (h : ¬ Faults X.e X.gs false (s.get .rsp) 8 → Q () { put s .rsp (s.get .rsp + 8) s.flags with pc := a }) : Yields Cpu.Instr.ret.run W s Q := by
  refine .bind (.get (.bind (.read (.bind (Yields.pop hW fun hn x hx => .modify ?_)))))
  rw [hx _ hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact h hn

theorem s_ret {a : Cpu.Word} (h : At X i .ret) (hw : Has s.mem (s.get .rsp) 8 a.toNat)
    (k : ¬ Faults X.e X.gs false (s.get .rsp) 8 → X.From a (put s .rsp (s.get .rsp + 8) s.flags)) : X.Sf i s :=
  go h fun _ _ _ hW => ret_yields (s := { s with pc := X.pc (i + 1) }) hW hw (Q := fun _ t => X.From t.pc t) k

theorem s_tick {a v : Nat} (h : At X i (.tick a)) (hv : Has s.mem (.ofNat 64 a) 8 v)
    (k : ∀ st : Cpu.Flags, st.cf = decide (v < 1) → X.Sf (i + 1) { s with mem := poke s.mem (.ofNat 64 a) 8 ((v + 2 ^ 64 - 1) % 2 ^ 64), flags := st }) :
    X.Sf i s := by
  mi h
  have e : Cpu.Addr.at ⟨.none, none, .ofNat 64 a, false⟩ { s with pc := X.pc (i + 1) } = .ofNat 64 a := by
    show (0 : Cpu.Word) + 0 + _ = _; rw [show (0 : Cpu.Word) = 0#64 from rfl, BitVec.add_zero, BitVec.zero_add]
  refine .bind (.pure (.bind (.bind (.get (.load hW fun _ x hx => ?_)))))
  rw [hx v (by rw [e]; exact hv)]
  refine .bind (.modify (.bind (.get (.store hW fun _ => ?_))))
  have hb : v < 2 ^ 64 := hv.1
  have ev : (BitVec.ofNat 64 v - BitVec.setWidth 64 (1 : Cpu.Word) - 0#64).toNat = (v + 2 ^ 64 - 1) % 2 ^ 64 := by
    rw [BitVec.sub_zero, BitVec.toNat_sub, num hb]; show (2 ^ 64 - 1 + v) % _ = _; congr 1; omega
  rw [← ev, ← e] at k
  exact k _ (by simp only [Cpu.Alu.run, Cpu.sub, Cpu.flagsOf, num hb]; rfl)

theorem s_trap (h : At X i .trap) : X.Sf i s := by
  mi h
  exact .fail

theorem run_bind {α β : Type} {x : Cpu.M α} {f : α → Cpu.M β} {W : Cpu.World} {s t : Cpu.State} {a : α} (h : x W s = some (a, t)) : (x >>= f) W s = f a W t := by
  show (x W s).bind _ = _; rw [h]; rfl

open scoped Classical in
theorem ret_inv {a : Cpu.Word} (h : At X i .ret) (hs : ¬ X.R.hand ⟨{ s with pc := X.pc i }, X.gs, X.rs, X.out⟩) (hw : Has s.mem (s.get .rsp) 8 a.toNat)
    (hn : ¬ Faults X.e X.gs false (s.get .rsp) 8) (k : X.Sf i s) : X.From a (put s .rsp (s.get .rsp + 8) s.flags) := by
  obtain ⟨len, rel, hh⟩ := h
  let W : Cpu.World := ⟨fun w b => decide ((∃ g ∈ X.gs, g.Has b) ∨ w = true ∧ X.e.text.Has b), s.flags, 0, false, fun _ => 0⟩
  have hW : Fits X.e X.gs W := fun _ _ => decide_eq_true_iff
  let s' : Cpu.State := { s with pc := X.pc i + .ofNat 64 len }
  have open_ : Cpu.access false (s.get .rsp) (64 / 8) W s' = some ((), s') := by
    show (if _ then failure else pure () : Cpu.M Unit) W s' = _
    rw [if_neg]
    · rfl
    · intro h
      obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
      exact hn ⟨i, List.mem_range.mp hi, of_decide_eq_true ((Bool.or_false _).symm.trans ((congrArg _ (Bool.and_false _)).symm.trans h))⟩
  obtain ⟨t, ht⟩ : ∃ t, Cpu.Instr.ret.run W s' = some ((), t) := by
    have h1 : Cpu.load 64 (s'.reg 4) W s' = some (_, s') := (run_bind open_).trans rfl
    have h2 : Cpu.popWord W s' = some (_, _) := (run_bind rfl).trans ((run_bind h1).trans ((run_bind rfl).trans rfl))
    exact ⟨_, (run_bind rfl).trans ((run_bind rfl).trans ((run_bind h2).trans rfl))⟩
  obtain rfl := ret_yields (s := s') hW hw (Q := fun _ t => t = _) (fun _ => rfl) () t ht
  refine Then.back ((((Safe.out k).2.resolve_left hs) { procs := [], args := [[]], file := (fileOf X.gs).map (·.toNat) } 0 ⟨_, bare X.gs, none⟩ ⟨⟨rfl, rfl⟩, fun h => absurd rfl h, .inr ⟨.inl rfl, rfl, rfl⟩, nofun, fun _ h => congrArg (Option.map _) h⟩).2 _
    (.next hh.code (fun w x => (hW w x).trans (or_congr_left bare_has.symm)) ht)) rfl rfl

end Soulgem.C
