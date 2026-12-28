import Soulgem.Image.Stages

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Alone Boss Before)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA)

variable {M : Im} {ops fs : List Fn} {es : List Col} {n : Nat}

def Im.Whole (M : Im) (ops fs : List Fn) (es : List Col) : Prop := ∃ S W U F cover, M.All ops fs es S W U F cover

theorem Im.Whole.ok (h : M.Whole ops fs es) : M.Ok := let ⟨_, _, _, _, _, h⟩ := h; h.ok

theorem Im.Whole.apart (h : M.Whole ops fs es) : Apart M.D.P ops fs := let ⟨_, _, _, _, _, h⟩ := h; h.apart

theorem enter_start {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩} {i b : Nat} {s : Cpu.State}
    (hM : M.Ok) (hc : M.Items i (enterItems i b M.quit)) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (k : ∀ s, (M.X E gs rs out d).Sf b s) : (M.X E gs rs out d).Sf (i + 14) s := by
  refine s_mov (.inl rfl) (hc.to 14 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_tz_zero (hc.to 15 rfl) (by simp only [put, get_put, ite_true]; rfl) fun _ _ => ?_
  refine s_jcc (hc.to 16 rfl) (fun _ => quit_ok quit hM.quit _) fun _ => ?_
  exact s_shx (hc.to 17 rfl) fun _ => s_jmp (hc.to 18 rfl) (k _)

/-- From the kernel's start to the test of the processor. -/
theorem open_ok {R : Run → Prop} (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (hM : M.Ok) {i b : Nat} (hc : M.Items i (enterItems i b M.quit)) {args : List Bytes} {s : Cpu.State}
    (hl : Cpu.Loads M.img M.e args s) (hi : M.pc i = M.e.entry) (go : ∀ s, s.pc = M.pc (i + 14) → Safe M.img M.e (Before M.img M.e R) ⟨s, [], [], []⟩) :
    Safe M.img M.e (X86.One.Still [] (X86.One.Enters M.img M.e R args)) ⟨s, [], [], []⟩ := by
  have quit : ∀ {H : Proc → Prop} s, (M.X (X86.One.Still [] H) [] [] [] ⟨rfl, rfl, nofun⟩).Sf M.quit s := fun s => exit_ok hM.quit (by decide) nofun (E := X86.One.Still [] _) ⟨rfl, rfl, nofun⟩ s
  obtain ⟨bs, l8, hb, hh⟩ := hl.count
  have hn : Has s.mem (s.get .rsp + .ofNat 64 0) (64 / 8) args.length := by have := has_le hh; rw [l8] at this; rw [BitVec.add_zero, ← hb]; exact this
  have lt : args.length < 2 ^ 64 := hn.1
  refine Ctx.Sf.here (X := M.X (X86.One.Still [] (X86.One.Enters M.img M.e R args)) [] [] [] ⟨rfl, rfl, nofun⟩) (i := i) ?_ (hl.pc.trans hi.symm)
  refine s_mov (.inr rfl) (hc.to 0 rfl) hn (fun _ => ?_) lt
  have hv : ∀ {st}, V (put s .rcx (.ofNat 64 args.length) st) .rcx = args.length := by intro st; rw [V_put, ite_eq_left rfl, ofNat_nat lt]
  refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .rcx) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  rw [hv] at hz
  refine s_jcc (hc.to 2 rfl) (fun hj => ?_) fun _ => ?_
  · have hj : st.zf = true := hj
    exact hand_ok ⟨rfl, rfl, nofun⟩ (.none (of_decide_eq_true (hz ▸ hj)) (go _ rfl))
  refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rcx) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  replace hz : st.zf = decide (args.length = 2) := by rw [hz]; exact congrArg (fun x => decide (x = 2)) hv
  refine s_jcc (hc.to 4 rfl) (fun _ => quit _) fun hj => ?_
  replace hj : (!st.zf) = false := hj
  have two : args.length = 2 := of_decide_eq_true (hz ▸ (Bool.not_eq_false' _ ▸ hj))
  obtain ⟨name, path, rfl⟩ : ∃ name path, args = [name, path] := by
    match args, two with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨-, ps, p8, hp, hpath⟩ := hl.each 1 path rfl
  refine s_mov (.inl rfl) (hc.to 5 rfl) (v := 3) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 6 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine hand_ok ⟨rfl, rfl, nofun⟩ (.close (hc 7 none rfl).1 rfl rfl fun a q' hr => ?_)
  obtain ⟨s₁, rfl, m₁, -, keep⟩ := res_ok (hc.call 7 rfl) hr
  have sp : s₁.get .rsp = s.get .rsp := BitVec.eq_of_toNat_eq (keep .rsp nofun nofun nofun)
  have hp : Has s₁.mem (s₁.get .rsp + .ofNat 64 16) (64 / 8) (Cpu.le ps) := by have := has_le hp; rw [p8] at this; rw [m₁, sp]; exact this
  show (M.X (X86.One.Still [] (X86.One.Opens M.img M.e R [name, path])) [] [] [] ⟨rfl, rfl, nofun⟩).Sf (i + 8) s₁
  refine s_mov (.inr rfl) (hc.to 8 rfl) hp (fun _ => ?_) hp.1
  refine s_mov (.inl rfl) (hc.to 9 rfl) (v := 0x800) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 10 rfl) (v := 2) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine hand_ok ⟨rfl, rfl, nofun⟩ ⟨(hc 11 none rfl).1, rfl, rfl, ⟨name, path, rfl, by show Cpu.Has s₁.mem _ _; rw [m₁]; exact hpath⟩, fun a q' hr => ?_⟩
  obtain ⟨s₂, rfl, -, hv, -⟩ := res_ok (hc.call 11 rfl) hr
  have test : ∀ {E : X86.Ends} {d}, (a ≠ 0 → ∀ s, (M.X E [] [] [] d).Sf M.quit s) → (a = 0 → ∀ s, (M.X E [] [] [] d).Sf (i + 14) s) → (M.X E [] [] [] d).Sf (i + 12) s₂ := fun h1 h2 => by
    refine s_cmp (.inr rfl) (hc.to 12 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    replace hz : st.zf = decide (a.toNat = 0) := by rw [hz, hv]
    refine s_jcc (hc.to 13 rfl) (fun hj => ?_) fun hj => ?_
    · replace hj : (!st.zf) = true := hj
      exact h1 (fun h => by rw [hz, h] at hj; cases hj) _
    · replace hj : (!st.zf) = false := hj
      refine h2 (BitVec.eq_of_toNat_eq ?_) _
      by_cases h : a.toNat = 0
      · exact h
      · rw [hz, decide_eq_false h] at hj; cases hj
  split
  · next h => exact test (d := (hR [] .killed nofun : R ⟨[], [], .killed⟩)) (fun h' => absurd h h') fun _ s => go _ rfl
  · next h => exact test (E := X86.One.Still [] fun _ => False) (d := ⟨rfl, rfl, nofun⟩) (fun _ => quit) fun h' => absurd h' h

theorem begin_ok (h : M.Whole ops fs es) : ∃ i b, M.pc i = M.e.entry ∧ M.Items i (enterItems i b M.quit) ∧ ∀ s, s.pc = M.pc (i + 14) →
    Safe M.img M.e (Before M.img M.e (Good M.D.P ops es)) ⟨s, [], [], []⟩ := by
  obtain ⟨S, W, U, F, cover, h⟩ := h
  have hM := h.ok
  have hS := h.starts
  refine ⟨S.entry, S.b, hS.entry, hS.enter, fun s hp => ?_⟩
  let E := Goer M (Good M.D.P ops es) 2 0 {}
  have quit : ∀ x, x ≠ .code 0 → E.run ⟨[], [], x⟩ := good_dead _
  refine safe_then (R := Good M.D.P ops es) (H := E.hand) ?_ fun q d h => hand_ok (E := Before M.img M.e (Good M.D.P ops es)) d h.2
  have q := hS.stack
  have q1 := hM.room; have q2 := hM.high; have q3 := hM.size
  have q4 : M.sp = M.K.top + 8 := rfl
  have hA := plain_clear hM
  refine Ctx.Sf.here (X := M.X E [] [] [] (quit _ nofun)) ?_ hp
  refine enter_start hM hS.enter quit fun s => ?_
  refine boot_ok (E := E) hM hA nofun quit hS.ok (by omega) hS.low hS.areas (fun gs' u fr => ?_) fun gs' s' hg hs => ?_
  · refine ⟨fun a x y => ?_, fun c hc => ?_⟩
    · have := fr ⟨M.K.bot, S.stackLen, false⟩ (by simp [Im.areas]) (a.toNat - M.K.bot) (by show _ < S.stackLen; omega)
      rw [show (BitVec.ofNat 64 M.K.bot).plus (a.toNat - M.K.bot) = a by
        apply BitVec.eq_of_toNat_eq
        have hn : (BitVec.ofNat 64 M.K.bot).toNat = M.K.bot := num (by omega)
        rw [toNat_plus (by omega), hn]; omega] at this
      rw [this]; rfl
    · have := fr pageArea (by simp [Im.areas]) c hc
      exact (congrArg Option.isSome (show u (AREA.plus c) = some 0 from this)).trans rfl
  refine wind_ok hM hA hs hS.ticks fun s' hs => ?_
  refine save_ok hM (plain_cell hM) hs (hS.zero.to 0 rfl) (o := .i 0) (a := 0) ⟨by decide, rfl⟩ (by decide) fun s₀ hs₀ _ => ?_
  have hl := hS.load
  refine s_mov (.inl rfl) (hl.to 0 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hl.to 1 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hl.to 2 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hl.to 3 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hl.to 4 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine lone_ok (m := fun _ _ => 0) (n := 0) (st := 0) (fd := 0) (g := {}) h hg (fun h => absurd rfl h) (fun _ _ _ => rfl) ?_ ⟨rfl, rfl, rfl, by decide, by decide, .inl rfl, nofun, fun _ => ⟨rfl, rfl⟩⟩ ?_ (by decide)
    fun rs m' s' d _ hb hs hk => help_ok h hg hb hs hk
  · exact ((((hs₀.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)
  · simp only [AskRegs, V_nat, reduceCtorEq, ↓reduceIte]
    decide

theorem start_ok (h : M.Whole ops fs es) : X86.One.Starts M.img M.e (Good M.D.P ops es) := by
  obtain ⟨i, b, h1, h2, h3⟩ := begin_ok h
  exact fun args s hl => ⟨_, fun _ h => h, open_ok (fun _ _ hx => .inl ⟨rfl, hx⟩) h.ok h2 hl h1 h3⟩

/-- Every run of the image is good and ends. -/
theorem machine_ok (h : M.Whole ops fs es) : (∀ x, Cpu.Performs M.img x → Good M.D.P ops es x) ∧ Cpu.Ends M.img :=
  One.sound (fun _ _ hx => .inl ⟨rfl, hx⟩) h.ok.elf (start_ok h)

end Soulgem.C
