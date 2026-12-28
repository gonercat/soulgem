import Soulgem.Image.Steps

namespace Soulgem.C

open X86 X86.Ops
open R (Mem Col wr)

/-- `fetch o w`: under `lim` input bytes from `o` into the text column; answers as `pread64`. -/
def fetchItems (stop text lim : Nat) : List Item :=
  [some (.cmp 64 (.r .rsi) (.i lim)), some (.jcc .ae stop), some (.mov 64 .r10 (.r .rdi)), some (.mov 64 .rdx (.r .rsi)),
   some (.big .rsi text), some (.mov 32 .rdi (.i 0)), some (.mov 32 .rax (.i 17)), none, some .ret]

/-- `put i v`: the column at `base` with stride `x`; cell `i % 2^32` gets the low bits of `v`. -/
def putItems (base : Nat) (w x : Nat) : List Item :=
  [some (.mov 32 .rdi (.r .rdi)), some (.big .rax base), some (.st w (.m ⟨.rax, some (.rdi, x), 0⟩) (.r .rsi)), some .ret]

structure Im.Loader (M : Im) (es : List Col) (t u no lim : Nat) (stop : Cpu.Word) (T : Region) : Prop where
  stop : T.stop = stop
  start : T.V (M.pc t) 0
  code : ∀ a d, T.V a d → ∃ i len fall goto, X86.Checked M.img M.e T a d i len fall goto
  puts : ∀ a, T.E a → a = M.pc u ∨ a = M.pc no ∨ a = M.pc M.quit ∨ ∃ c ∉ es, ∃ j x, a = M.pc j ∧ M.Items j (putItems (M.L.pl c 0) (wd c) x) ∧ M.L.step c = (x / 8)
  fetch : M.Items u (fetchItems M.quit (M.L.pl .tx 0) lim)
  no : M.Items no (exitAt no 1)
  lim : lim < 2 ^ 31

variable {M : Im} {E : Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m : Mem} {s : Cpu.State} {A : Cpu.Mem → Prop} {I : Mem → Prop}

def Im.Load (M : Im) (E : Ends) (gs : List Range) (out : Bytes) (I : Mem → Prop) (A : Cpu.Mem → Prop) (p : Proc) : Prop :=
  ∃ rs d, Held (M.G (M.X E gs rs out d)) I A p

theorem _root_.Soulgem.X86.Rets.word {K : Stack} {T : Region} {u : Cpu.Mem} {r : Nat} (h : Rets K T u r) : ∃ a, X86.word u r a := by
  cases h with | last h => exact ⟨_, h⟩ | frame _ _ h => exact ⟨_, h⟩

theorem back_meets (hM : M.Ok) (hg : M.Guards gs) {T : Region} {J : Proc → Prop} {s s' : Cpu.State} {rs' : List ReadEv} {d' : E.run ⟨rs', out, .killed⟩} {n' : Nat}
    (h : Inv M.K T J ⟨s, gs, rs, out⟩ 0) (hc : M.Items j [some .ret]) (hsp : V s' .rsp = V s .rsp)
    (same : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → s'.mem a = s.mem a)
    (held : ∀ s'' : Cpu.State, s''.mem = s'.mem → J ⟨s'', gs, rs', out⟩)
    (ih : ∀ p, X86.Out M.K T J p → Safe M.img M.e E n p) (hn : n' ≤ n) : (M.X E gs rs' out d').Sf (n' + 1) j s' := by
  have hr : Rets M.K T s.mem (V s .rsp) := h.rets
  have hb : M.K.bot ≤ V s .rsp := h.bot
  have hro := hM.room; have hhi := hM.high; have hlh := hM.L.bound .tx 0 (by decide)
  have hq := hr.le
  have go : ∀ a, X86.word s.mem (V s .rsp) a → (∀ s'' : Cpu.State, s''.pc = a → s''.mem = s'.mem → V s'' .rsp = V s .rsp + 8 → X86.Out M.K T J ⟨s'', gs, rs', out⟩) →
      (M.X E gs rs' out d').Sf (n' + 1) j s' := by
    intro a hwd k
    have hwd' := hwd.congr (m' := s'.mem) (by omega) fun b x y => same b (by omega) (by omega)
    rw [← hsp, X86.word, reg_nat] at hwd'
    refine s_ret (hc.to 0 rfl) hwd' fun _ => Safe.mono hn (ih _ (k { put s' .rsp (s'.get .rsp + 8) s'.flags with pc := a } rfl rfl ?_))
    show V (put s' .rsp (s'.get .rsp + 8) s'.flags) .rsp = _
    rw [V_put, if_pos rfl, BitVec.toNat_add]
    have : (s'.get .rsp).toNat = V s .rsp := hsp
    show (_ + 8) % 2 ^ 64 = _
    omega
  generalize hqq : V s .rsp = q at hr
  cases hr with
  | last hl => exact go _ (hqq ▸ hl) fun s'' e e' _ => .stop e (held s'' e')
  | @frame _ dd a hb' hdm hlw hv ht' =>
    have hle := ht'.le
    refine go _ (hqq ▸ hlw) fun s'' e' e hsp' => .at dd (.inl (by show T.V s''.pc dd; rw [e']; exact hv))
      ⟨?_, ?_, hdm, hg.mem, fun a x y => by show (s''.mem a).isSome; rw [e, same a x (by omega)]; exact h.known a x y, held s'' e⟩
    · show Rets M.K T s''.mem (V s'' .rsp + dd)
      rw [hsp', hqq, e]
      exact ht'.congr hM.K fun b x y => same b (by omega) y
    · show _ ≤ V s'' .rsp + dd
      omega

theorem fetch_meets (hM : M.Ok) (h1 : M.L.step .tx = 1) (hg : M.Guards gs) (hA : ∀ X, Far (M.G X) A) (quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    {T : Region} {u lim : Nat} (hc : M.Items u (fetchItems M.quit (M.L.pl .tx 0) lim)) (hl : lim < 2 ^ 31)
    (hI : ∀ m bs, I m → bs.length < lim → I (fill m 0 bs)) (ih : ∀ p, X86.Out M.K T (M.Load E gs out I A) p → Safe M.img M.e E n p)
    (p : Proc) (hp : p.pc = M.pc u) (h : Inv M.K T (M.Load E gs out I A) p 0) : Safe M.img M.e E (n + 1) p := by
  obtain ⟨rs, d, hh⟩ := h.held
  obtain ⟨s, gs', rs', out'⟩ := p
  obtain ⟨⟨m, hi, hm⟩, far, -, e1, e2, e3⟩ := hh
  cases e1; cases e2; cases e3
  have hr : Rets M.K T s.mem (V s .rsp) := h.rets
  have hb : M.K.bot ≤ V s .rsp := h.bot
  have hro := hM.room; have hhi := hM.high
  have htx := hM.L.bound .tx 0 (by decide)
  refine Ctx.Sf.here (X := M.X E gs rs out d) ?_ hp
  refine Ctx.Sf.mono (n := n + 1 + 7) ?_ (by omega)
  refine s_cmp (.inr rfl) (hc.to 0 rfl) (a := .r .rsi) (u := V s .rsi) (Nat.mod_eq_of_lt (s.get .rsi).isLt) nofun
    (b := .i lim) (v := lim) ⟨hl, rfl⟩ (s.get .rsi).isLt (Nat.lt_trans hl (by decide)) fun st _ hcf => ?_
  refine s_jcc (hc.to 1 rfl) (fun _ => quit_ok (quit _) hM.quit _ _) fun hj => ?_
  have hw : V s .rsi < lim := by
    have hj : (!st.cf) = false := hj
    rw [hcf] at hj; simpa using hj
  have reg : ∀ (s : Cpu.State) (r : Gpr), Opd.val 64 s (V s r) (.r r) := fun s r => Nat.mod_eq_of_lt (s.get r).isLt
  refine s_mov (.inr rfl) (hc.to 2 rfl) (reg _ .rdi) (fun st2 => ?_) (s.get .rdi).isLt
  refine s_mov (.inr rfl) (hc.to 3 rfl) (reg _ .rsi) (fun st3 => ?_) (BitVec.isLt _)
  refine s_big (hc.to 4 rfl) fun st4 => ?_
  refine s_mov (.inl rfl) (hc.to 5 rfl) (v := 0) ⟨by decide, rfl⟩ (fun st5 => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 6 rfl) (v := 17) ⟨by decide, rfl⟩ (fun st6 => ?_) (by decide)
  have back : ∀ (n' : Nat) (rs' : List ReadEv) (bs : Bytes) (s' : Cpu.State), n' ≤ n → bs.length ≤ V s .rsi → Holds M.L (fill m 0 bs) s'.mem →
      (∀ a : Addr, ¬ (M.L.lo ≤ a.toNat ∧ a.toNat < M.L.hi) → s'.mem a = s.mem a) → V s' .rsp = V s .rsp →
      (M.X E gs rs' out (quit _ _ nofun)).Sf (n' + 1) (u + 8) s' := fun n' rs' bs s' hn hbl hm' hoff hsp =>
    back_meets hM hg h (Im.Items.app (a := (fetchItems M.quit (M.L.pl .tx 0) lim).take 8) hc).2 hsp (fun a _ y => hoff a (by omega)) (fun s'' e =>
      ⟨rs', quit _ _ nofun, ⟨⟨fill m 0 bs, hI _ _ hi (by omega), show Holds _ _ s''.mem from e ▸ hm'⟩,
        hA (M.X E gs rs out d) _ _ (fun a _ y => by show s''.mem a = _; rw [e]; exact hoff a y) far,
        fun a x y => by show (s''.mem a).isSome; rw [e, hoff a (by have y : a.toNat < M.K.top := y; omega)]; exact h.known a x y, rfl, rfl, rfl⟩⟩) ih hn
  refine Ctx.Sf.mono (n := n + 1) ?_ (by omega)
  refine read_ok (i := u + 7) (p := 0) (w := V s .rsi) (o := V s .rdi) (m := m) hM h1 hm (hc.call 7 rfl) quit (by omega) ?_ ?_ ?_ ?_ ?_
    (fun got rest s' hlen hm' hb' _ hreg => ?_) (fun bs s' hlen hm' hb' _ hreg => ?_)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (s.get .rdi).isLt
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (s.get .rsi).isLt
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by omega)
  · refine back n _ (got ++ rest) s' (Nat.le_refl n) (by rw [List.length_append]; exact hlen) hm' hb' ((hreg .rsp nofun nofun nofun).trans ?_)
    simp only [V_put, reduceCtorEq, ↓reduceIte]; rfl
  · refine back n _ bs s' (Nat.le_refl n) hlen hm' hb' ((hreg .rsp nofun nofun nofun).trans ?_)
    simp only [V_put, reduceCtorEq, ↓reduceIte]; rfl

theorem put_meets (hM : M.Ok) (hg : M.Guards gs) (hA : ∀ X, Far (M.G X) A) {T : Region} {u : Nat} {c : Col} {x : Nat} (hc : M.Items u (putItems (M.L.pl c 0) (wd c) x))
    (hw : M.L.step c = (x / 8)) (hI : ∀ m i v, I m → I (wr m c i v)) (ih : ∀ p, X86.Out M.K T (M.Load E gs out I A) p → Safe M.img M.e E n p)
    (p : Proc) (hp : p.pc = M.pc u) (h : Inv M.K T (M.Load E gs out I A) p 0) : Safe M.img M.e E (n + 1) p := by
  obtain ⟨rs, d, hh⟩ := h.held
  obtain ⟨s, gs', rs', out'⟩ := p
  obtain ⟨⟨m, hi, hm⟩, far, -, e1, e2, e3⟩ := hh
  cases e1; cases e2; cases e3
  have hr : Rets M.K T s.mem (V s .rsp) := h.rets
  have hb : M.K.bot ≤ V s .rsp := h.bot
  have hq := hr.le
  have hm : Holds M.L m s.mem := hm
  have hG : (M.G (M.X E gs rs out d)).Ok := hM.G hg
  obtain ⟨ra, hra⟩ : ∃ a, X86.word s.mem (V s .rsp) a := hr.word
  let B : Act := ⟨V s .rsp, s.get, s.mem, ra⟩
  have hB : B.Ok (M.G (M.X E gs rs out d)) := ⟨hb, hq, hra⟩
  have hR : Rel (M.G (M.X E gs rs out d)) B 0 [] m (fun _ _ => 0) s := ⟨rfl, nofun, hm, fun _ _ _ => rfl, h.known⟩
  have hR := hR.cell hG hB (fs' := []) (c := c) (i := V s .rdi) (v := V s .rsi) nofun
  obtain ⟨-, -, hm', ho, kn⟩ := hR
  have hx : V s .rdi % 2 ^ 32 < cells c := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1
  have sz := (size_wd c).1
  have adr : ∀ st st', (⟨.rax, some (.rdi, x), 0⟩ : Ad).at (Ops.put (Ops.put s .rdi (.ofNat 64 (V s .rdi % 2 ^ 32)) st) .rax (.ofNat 64 (M.L.pl c 0)) st') = .ofNat 64 (M.L.pl c (V s .rdi % 2 ^ 32)) := fun st st' => by
    simp only [Ad.at, get_put, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1; simp only [Lay.pl, hw, Nat.add_zero, Nat.zero_mul, Nat.mul_comm]
  refine Ctx.Sf.here (X := M.X E gs rs out d) ?_ hp
  refine Ctx.Sf.mono (n := n + 4) ?_ (by omega)
  refine s_mov (.inl rfl) (hc.to 0 rfl) (v := V s .rdi % 2 ^ 32) rfl (fun st => ?_) (Nat.mod_lt _ (by decide))
  refine s_big (hc.to 1 rfl) fun st' => ?_
  refine s_st (fit_wd c) (hc.to 2 rfl) (congrArg some (adr st st')) (v := V s .rsi % 2 ^ (wd c)) (by simp only [Opd.val, V_put, reduceCtorEq, ↓reduceIte]) fun _ => ?_
  rw [Nat.mod_mod, ← sz]
  refine back_meets hM hg h (Im.Items.app (a := (putItems (M.L.pl c 0) (wd c) x).take 3) hc).2 ?_ (fun a x y => ?_) (fun s'' e => ?_) ih (Nat.le_refl n)
  · exact (V_put (st := st')).trans (V_put (st := st))
  · obtain ⟨c1, -⟩ := hM.L.bound c _ hx
    have c2 := (hM.L.bound c _ hx).2
    have := hM.room; have := hM.high
    exact poke_other (by rw [num (by omega)]; omega) (by rw [num (by omega)]; omega)
  · exact ⟨rs, d, ⟨⟨_, hI _ _ _ hi, show Holds _ _ s''.mem from e ▸ hm'⟩, hA (M.X E gs rs out d) _ _ (fun a x y => by show s''.mem a = _; rw [e]; exact ho a (Nat.le_trans hq x) y) far,
      fun a x y => by show (s''.mem a).isSome; rw [e]; exact kn a x y, rfl, rfl, rfl⟩⟩

theorem loader_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) (hi : I m) {es : List Col} {t u no lim : Nat} {T : Region}
    (hc : M.Items i [some (.call t), some (.big .rsp M.sp)]) (hT : M.Loader es t u no lim (M.pc (i + 1)) T)
    (ends : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (hf : ∀ m bs, I m → bs.length < lim → I (fill m 0 bs))
    (hI : ∀ c ∉ es, ∀ m i v, I m → I (wr m c i v))
    (k : ∀ rs' m' s', I m' → Stand M A m' s' → (M.X E gs rs' out (ends _ _ nofun)).Sf n (i + 2) s') : (M.X E gs rs out d).Sf n i s := by
  have quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩ := ends
  let E' : Ends := ⟨E.run, fun p => p.pc = M.pc (i + 1) ∧ M.Load E gs out I (M.Over A) p⟩
  haveI := (inferInstance : M.Away E).may
  haveI : M.Away E' := hM.away (E := E) (gs := gs) (d := d) (hc.to 1 rfl)
  suffices h : (M.X E' gs rs out d).Sf n i s from safe_then (E' := E') (E := E) (fun _ h => h) h fun l hl q _ ⟨h, rs', d', ⟨m', hi', hm⟩, far, kn, h1, h2, h3⟩ => by
    obtain ⟨u, gs', rs'', out'⟩ := q
    cases h1; cases h2; cases h3
    refine Ctx.Sf.here (X := M.X E gs rs' out d') ?_ h
    exact leave_ok (E := E) (i := i + 1) (d := d') hM (hc.to 1 rfl) hm far kn fun s' h => (k _ m' s' hi' h).mono hl
  refine enter_ok hM hA hg hs (hc.to 0 rfl) hT.stop hT.start (J := M.Load E' gs out I (M.Over A))
    (fun p h => ⟨rs, d, let ⟨_, e, h⟩ := h.mem; ⟨m, hi, e ▸ h⟩, h.far, h.kn, h.gs, h.rs, h.out⟩) ?_
  refine X86.isolated_safe hM.K (fun p p' a1 a2 a3 a4 a5 ⟨rs, d, h⟩ => ⟨rs, d, held_stable (hM.G hg) hM.size (hA.over hM _) p p' a1 a2 a3 a4 a5 h⟩)
    (fun p ⟨rs, d, h⟩ => by obtain ⟨s, gs, rs, out⟩ := p; cases h.rs; cases h.out; exact d) hT.code (fun n ih p he h => ?_) (fun n p hp h => ?_)
  · rcases hT.puts _ he with hu | hu | hu | ⟨c, hce, j, x, hu, hj, hw⟩
    · exact fetch_meets (E := E') hM h1 hg (hA.over hM) quit hT.fetch hT.lim hf ih p hu h
    · obtain ⟨rs', d', h⟩ := h.held
      obtain ⟨s', gs', rs'', out'⟩ := p
      cases h.gs; cases h.rs; cases h.out
      exact (exit_ok (E := E') (d := d') hT.no (by decide) nofun (ends _ _ nofun) (n + 1) s').here hu
    · obtain ⟨rs', d', h⟩ := h.held
      obtain ⟨s', gs', rs'', out'⟩ := p
      cases h.gs; cases h.rs; cases h.out
      exact (exit_ok (E := E') (d := d') hM.quit (by decide) nofun (ends _ _ nofun) (n + 1) s').here hu
    · exact put_meets (E := E') hM hg (hA.over hM) hj hw (hI c hce) ih p hu h
  · cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨rs, d, h⟩ := h
      exact ⟨by unfold Proc.killed; rw [h.rs, h.out]; exact d, .inl ⟨hp.trans hT.stop, rs, d, h.mem, h.far, h.kn, h.gs, h.rs, h.out⟩⟩

end Soulgem.C
