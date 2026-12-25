import Soulgem.Image.Steps

namespace Soulgem.C

open X86 X86.Ops
open R (Mem Col wr)

/-- `fetch o w`: under `lim` input bytes from `o` into the text column; answers as `pread64`. -/
def fetchItems (stop text lim : Nat) : List Item :=
  [some (.cmp .W64 (.r .rsi) (.i lim)), some (.jcc .ae stop), some (.mov .W64 .r10 (.r .rdi)), some (.mov .W64 .rdx (.r .rsi)),
   some (.big .rsi text), some (.mov .W32 .rdi (.i 0)), some (.mov .W32 .rax (.i 17)), none, some .ret]

/-- `put i v`: the column at `base` with stride `x`; cell `i % 2^32` gets the low bits of `v`. -/
def putItems (base : Nat) (w x : Width) : List Item :=
  [some (.mov .W32 .rdi (.r .rdi)), some (.big .rax base), some (.st w (.m ⟨.rax, some (.rdi, x), 0⟩) (.r .rsi)), some .ret]

structure Im.Loader (M : Im) (es : List Col) (t u no lim : Nat) (stop : Int64) (T : Region) : Prop where
  stop : T.stop = stop
  start : T.V (M.pc t) 0
  code : ∀ a d, T.V a d → ∃ c fall goto, X86.Checked M.img M.e T a d c fall goto
  puts : ∀ a, T.E a → a = M.pc u ∨ a = M.pc no ∨ a = M.pc M.quit ∨ ∃ c ∉ es, ∃ j x, a = M.pc j ∧ M.Items j (putItems (M.L.pl c 0) (wd c) x) ∧ M.L.step c = x.bytes
  fetch : M.Items u (fetchItems M.quit (M.L.pl .tx 0) lim)
  no : M.Items no (exitAt no 1)
  lim : lim < 2 ^ 31

variable {M : Im} {E : Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m : Mem} {s : MachineData} {A : DataMem → Prop} {I : Mem → Prop}

def Im.Load (M : Im) (E : Ends) (gs : List Range) (out : Bytes) (I : Mem → Prop) (A : DataMem → Prop) (p : Proc) : Prop :=
  ∃ rs d, Held (M.G (M.X E gs rs out d)) I A p

theorem _root_.Soulgem.X86.Rets.word {K : Stack} {T : Region} {u : DataMem} {r : Nat} (h : Rets K T u r) : ∃ a, X86.word u r = some a := by
  cases h with | last h => exact ⟨_, h⟩ | frame _ _ h => exact ⟨_, h⟩

theorem back_meets (hM : M.Ok) (hg : M.Guards gs) {T : Region} {J : Proc → Prop} {pc : Int64} {s s' : MachineData} {rs' : List ReadEv} {d' : E.run ⟨rs', out, .killed⟩} {n' : Nat}
    (h : Inv M.K T J ⟨s, pc, gs, rs, out⟩ 0) (hc : M.Items j [some .ret]) (hsp : V s' .rsp = V s .rsp)
    (same : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → s'.dmem[a]? = s.dmem[a]?)
    (held : ∀ s'' pc, s''.dmem = s'.dmem → J ⟨s'', pc, gs, rs', out⟩)
    (ih : ∀ p, X86.Out M.K T J p → Safe M.img M.e (fun _ => True) E n p) (hn : n' ≤ n) : (M.X E gs rs' out d').Sf (n' + 1) j s' := by
  have hr : Rets M.K T s.dmem (V s .rsp) := h.rets
  have hb : M.K.bot ≤ V s .rsp := h.bot
  have hro := hM.room; have hhi := hM.high; have hlh := hM.L.bound .tx 0 (by decide)
  have hq := hr.le
  have go : ∀ a, X86.word s.dmem (V s .rsp) = some a → (∀ s'' : MachineData, s''.dmem = s'.dmem → V s'' .rsp = V s .rsp + 8 → X86.Out M.K T J ⟨s'', a, gs, rs', out⟩) →
      (M.X E gs rs' out d').Sf (n' + 1) j s' := by
    intro a hwd k
    have hwd' : X86.word s'.dmem (V s' .rsp) = some a := by
      rw [hsp, X86.word_congr (by omega) fun b x y => same b (by omega) (by omega)]; exact hwd
    refine s_ret (hc.to 0 rfl) (by have := has_word hwd'; rwa [show BitVec.ofNat 64 (V s' .rsp) = s'.regs.get64 .rsp by show BitVec.ofNat 64 (s'.regs.get64 .rsp).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this) fun st => ?_
    refine Safe.mono hn (ih _ (k _ rfl ?_))
    rw [V_put, ite_eq_left rfl, BitVec.toNat_add]
    have : (s'.regs.get64 .rsp).toNat = V s .rsp := hsp
    show (_ + 8) % 2 ^ 64 = _
    omega
  generalize hqq : V s .rsp = q at hr
  cases hr with
  | last hl => exact go _ (hqq ▸ hl) fun s'' e _ => .stop rfl (held s'' _ e)
  | @frame _ dd a hb' hdm hlw hv ht' =>
    have hle := ht'.le
    refine go _ (hqq ▸ hlw) fun s'' e hsp' => .at dd (.inl hv) ⟨?_, ?_, hdm, hg.mem, fun a x y => by show s''.dmem[a]?.isSome; rw [e, same a x (by omega)]; exact h.known a x y, held s'' _ e⟩
    · show Rets M.K T s''.dmem (V s'' .rsp + dd)
      rw [hsp', hqq, e]
      exact ht'.congr hM.K fun b x y => same b (by omega) y
    · show _ ≤ V s'' .rsp + dd
      omega

theorem fetch_meets (hM : M.Ok) (h1 : M.L.step .tx = 1) (hg : M.Guards gs) (hA : ∀ X, Far (M.G X) A) (quit : ∀ rs x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩)
    {T : Region} {u lim : Nat} (hc : M.Items u (fetchItems M.quit (M.L.pl .tx 0) lim)) (hl : lim < 2 ^ 31)
    (hI : ∀ m bs, I m → bs.length < lim → I (fill m 0 bs)) (ih : ∀ p, X86.Out M.K T (M.Load E gs out I A) p → Safe M.img M.e (fun _ => True) E n p)
    (p : Proc) (hp : p.pc = M.pc u) (h : Inv M.K T (M.Load E gs out I A) p 0) : Safe M.img M.e (fun _ => True) E (n + 1) p := by
  obtain ⟨rs, d, hh⟩ := h.held
  obtain ⟨s, pc, gs', rs', out'⟩ := p
  obtain ⟨⟨m, hi, hm⟩, far, -, e1, e2, e3⟩ := hh
  cases hp; cases e1; cases e2; cases e3
  have hr : Rets M.K T s.dmem (V s .rsp) := h.rets
  have hb : M.K.bot ≤ V s .rsp := h.bot
  have hro := hM.room; have hhi := hM.high
  have htx := hM.L.bound .tx 0 (by decide)
  show (M.X E gs rs out d).Sf (n + 1) u s
  refine Ctx.Sf.mono (n := n + 1 + 7) ?_ (by omega)
  refine s_cmp (.inr rfl) (hc.to 0 rfl) (a := .r .rsi) (u := V s .rsi) (Nat.mod_eq_of_lt (s.regs.get64 .rsi).isLt) nofun
    (b := .i lim) (v := lim) ⟨hl, rfl⟩ (s.regs.get64 .rsi).isLt (Nat.lt_trans hl (by decide)) fun st _ hcf => ?_
  refine s_jcc (hc.to 1 rfl) (fun _ => quit_ok (quit _) hM.quit _ _) fun hj => ?_
  have hw : V s .rsi < lim := by
    have hj : (!st.cf) = false := hj
    rw [hcf] at hj; simpa using hj
  have reg : ∀ (s : MachineData) (r : Reg64), Opd.val .W64 s (V s r) (.r r) := fun s r => Nat.mod_eq_of_lt (s.regs.get64 r).isLt
  refine s_mov (.inr rfl) (hc.to 2 rfl) (reg _ .rdi) (fun st2 => ?_) (s.regs.get64 .rdi).isLt
  refine s_mov (.inr rfl) (hc.to 3 rfl) (reg _ .rsi) (fun st3 => ?_) (BitVec.isLt _)
  refine s_big (hc.to 4 rfl) fun st4 => ?_
  refine s_mov (.inl rfl) (hc.to 5 rfl) (v := 0) ⟨by decide, rfl⟩ (fun st5 => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 6 rfl) (v := 17) ⟨by decide, rfl⟩ (fun st6 => ?_) (by decide)
  have back : ∀ (n' : Nat) (rs' : List ReadEv) (bs : Bytes) (s' : MachineData), n' ≤ n → bs.length ≤ V s .rsi → Holds M.L (fill m 0 bs) s'.dmem →
      (∀ a : Addr, ¬ (M.L.lo ≤ a.toNat ∧ a.toNat < M.L.hi) → s'.dmem[a]? = s.dmem[a]?) → V s' .rsp = V s .rsp →
      (M.X E gs rs' out (quit _ _ (.inl rfl))).Sf (n' + 1) (u + 8) s' := fun n' rs' bs s' hn hbl hm' hoff hsp =>
    back_meets hM hg h (Im.Items.app (a := (fetchItems M.quit (M.L.pl .tx 0) lim).take 8) hc).2 hsp (fun a _ y => hoff a (by omega)) (fun s'' pc e =>
      ⟨rs', quit _ _ (.inl rfl), ⟨⟨fill m 0 bs, hI _ _ hi (by omega), show Holds _ _ s''.dmem from e ▸ hm'⟩,
        hA (M.X E gs rs out d) _ _ (fun a _ y => by show s''.dmem[a]? = _; rw [e]; exact hoff a y) far,
        fun a x y => by show s''.dmem[a]?.isSome; rw [e, hoff a (by have y : a.toNat < M.K.top := y; omega)]; exact h.known a x y, rfl, rfl, rfl⟩⟩) ih hn
  refine Ctx.Sf.mono (n := n + 1) ?_ (by omega)
  refine read_ok (i := u + 7) (p := 0) (w := V s .rsi) (o := V s .rdi) (m := m) hM h1 hm (fun k it hk => ?_) quit (by omega) ?_ ?_ ?_ ?_ ?_
    (fun got rest s' hlen hm' hb' _ hreg => ?_) (fun bs s' hlen hm' hb' _ hreg => ?_)
  · cases k with
    | zero => exact hc 7 it hk
    | succ k => cases hk
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (s.regs.get64 .rdi).isLt
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (s.regs.get64 .rsi).isLt
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by omega)
  · refine back n _ (got ++ rest) s' (Nat.le_refl n) (by rw [List.length_append]; exact hlen) hm' hb' ((hreg .rsp nofun nofun nofun).trans ?_)
    simp only [V_put, reduceCtorEq, ↓reduceIte]; rfl
  · refine back n _ bs s' (Nat.le_refl n) hlen hm' hb' ((hreg .rsp nofun nofun nofun).trans ?_)
    simp only [V_put, reduceCtorEq, ↓reduceIte]; rfl

theorem put_meets (hM : M.Ok) (hg : M.Guards gs) (hA : ∀ X, Far (M.G X) A) {T : Region} {u : Nat} {c : Col} {x : Width} (hc : M.Items u (putItems (M.L.pl c 0) (wd c) x))
    (hw : M.L.step c = x.bytes) (hI : ∀ m i v, I m → I (wr m c i v)) (ih : ∀ p, X86.Out M.K T (M.Load E gs out I A) p → Safe M.img M.e (fun _ => True) E n p)
    (p : Proc) (hp : p.pc = M.pc u) (h : Inv M.K T (M.Load E gs out I A) p 0) : Safe M.img M.e (fun _ => True) E (n + 1) p := by
  obtain ⟨rs, d, hh⟩ := h.held
  obtain ⟨s, pc, gs', rs', out'⟩ := p
  obtain ⟨⟨m, hi, hm⟩, far, -, e1, e2, e3⟩ := hh
  cases hp; cases e1; cases e2; cases e3
  have hr : Rets M.K T s.dmem (V s .rsp) := h.rets
  have hb : M.K.bot ≤ V s .rsp := h.bot
  have hq := hr.le
  have hm : Holds M.L m s.dmem := hm
  have hG : (M.G (M.X E gs rs out d)).Ok := hM.G hg
  obtain ⟨ra, hra⟩ : ∃ a, X86.word s.dmem (V s .rsp) = some a := hr.word
  let B : Act := ⟨V s .rsp, s.regs.get64, s.dmem, ra⟩
  have hB : B.Ok (M.G (M.X E gs rs out d)) := ⟨hb, hq, has_word hra⟩
  have hR : Rel (M.G (M.X E gs rs out d)) B 0 [] m (fun _ _ => 0) s := ⟨rfl, nofun, hm, fun _ _ _ => rfl, h.known⟩
  have hR := hR.cell hG hB (fs' := []) (c := c) (i := V s .rdi) (v := V s .rsi) nofun
  obtain ⟨-, -, hm', ho, kn⟩ := hR
  have hx : V s .rdi % 2 ^ 32 < cells c := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1
  have sz := (size_wd c).1
  have adr : ∀ st st', (⟨.rax, some (.rdi, x), 0⟩ : Ad).at (Ops.put (Ops.put s .rdi (.ofNat 64 (V s .rdi % 2 ^ 32)) st) .rax (.ofNat 64 (M.L.pl c 0)) st') = .ofNat 64 (M.L.pl c (V s .rdi % 2 ^ 32)) := fun st st' => by
    simp only [Ad.at, Ops.put, get_set, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1; simp only [Lay.pl, hw, Nat.add_zero, Nat.zero_mul, Nat.mul_comm]
  show (M.X E gs rs out d).Sf (n + 1) u s
  refine Ctx.Sf.mono (n := n + 4) ?_ (by omega)
  refine s_mov (.inl rfl) (hc.to 0 rfl) (v := V s .rdi % 2 ^ 32) rfl (fun st => ?_) (Nat.mod_lt _ (by decide))
  refine s_big (hc.to 1 rfl) fun st' => ?_
  refine s_st (fit_wd c) (hc.to 2 rfl) (congrArg some (adr st st')) (v := V s .rsi % 2 ^ (wd c).bits) (by simp only [Opd.val, V_put, reduceCtorEq, ↓reduceIte]) (fun h => absurd ?_ h) ?_
  · have := hm c _ hx
    unfold Has at this; show (Mem.loadInt s.dmem _ _).isSome; rw [this]; rfl
  rw [← sz]
  refine back_meets hM hg h (Im.Items.app (a := (putItems (M.L.pl c 0) (wd c) x).take 3) hc).2 ?_ (fun a x y => ?_) (fun s'' pc e => ?_) ih (Nat.le_refl n)
  · show (((s.regs.set64 .rdi _).set64 .rax _).get64 .rsp).toNat = _
    rw [get_set, get_set]; rfl
  · obtain ⟨c1, -⟩ := hM.L.bound c _ hx
    have c2 := (hM.L.bound c _ hx).2
    have := hM.room; have := hM.high
    exact stored_other (by rw [num (by omega)]; omega) (by rw [num (by omega)]; omega)
  · exact ⟨rs, d, ⟨⟨_, hI _ _ _ hi, show Holds _ _ s''.dmem from e ▸ hm'⟩, hA (M.X E gs rs out d) _ _ (fun a x y => by show s''.dmem[a]? = _; rw [e]; exact ho a (Nat.le_trans hq x) y) far,
      fun a x y => by show s''.dmem[a]?.isSome; rw [e]; exact kn a x y, rfl, rfl, rfl⟩⟩

theorem loader_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) (hi : I m) {es : List Col} {t u no lim : Nat} {T : Region}
    (hc : M.Items i [some (.call t), some (.big .rsp M.sp)]) (hT : M.Loader es t u no lim (M.pc (i + 1)) T)
    (ends : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (hf : ∀ m bs, I m → bs.length < lim → I (fill m 0 bs))
    (hI : ∀ c ∉ es, ∀ m i v, I m → I (wr m c i v))
    (k : ∀ rs' m' s', I m' → Stand M A m' s' → (M.X E gs rs' out (ends _ _ nofun)).Sf n (i + 2) s') : (M.X E gs rs out d).Sf n i s := by
  have quit : ∀ rs x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩ := fun rs x h => ends rs x (by rcases h with rfl | rfl <;> nofun)
  let E' : Ends := ⟨E.run, fun p => p.pc = M.pc (i + 1) ∧ M.Load E gs out I (M.Over A) p⟩
  haveI := (inferInstance : M.Away E).may
  haveI : M.Away E' := hM.away (E := E) (gs := gs) (d := d) (hc.to 1 rfl)
  suffices h : (M.X E' gs rs out d).Sf n i s from safe_then (E' := E') (E := E) (fun _ h => h) h fun l hl q ⟨h, rs', d', ⟨m', hi', hm⟩, far, kn, h1, h2, h3⟩ => by
    obtain ⟨u, pc, gs', rs'', out'⟩ := q
    cases h1; cases h2; cases h3
    obtain rfl : pc = _ := h
    exact leave_ok (E := E) (i := i + 1) (d := d') hM (hc.to 1 rfl) hm far kn fun s' h => (k _ m' s' hi' h).mono hl
  refine enter_ok hM hA hg hs (hc.to 0 rfl) hT.stop hT.start (J := M.Load E' gs out I (M.Over A))
    (fun p h => ⟨rs, d, let ⟨_, e, h⟩ := h.mem; ⟨m, hi, e ▸ h⟩, h.far, h.kn, h.gs, h.rs, h.out⟩) ?_
  refine X86.isolated_safe hM.K (fun p p' a1 a2 a3 a4 a5 ⟨rs, d, h⟩ => ⟨rs, d, held_stable (hM.G hg) hM.size (hA.over hM _) p p' a1 a2 a3 a4 a5 h⟩)
    (fun p ⟨rs, d, h⟩ => by obtain ⟨s, pc, gs, rs, out⟩ := p; cases h.rs; cases h.out; exact d) hT.code (fun n ih p he h => ?_) (fun n p hp h => ?_)
  · rcases hT.puts _ he with hu | hu | hu | ⟨c, hce, j, x, hu, hj, hw⟩
    · exact fetch_meets (E := E') hM h1 hg (hA.over hM) quit hT.fetch hT.lim hf ih p hu h
    · obtain ⟨rs', d', h⟩ := h.held
      obtain ⟨s', pc, gs', rs'', out'⟩ := p
      cases hu; cases h.gs; cases h.rs; cases h.out
      exact exit_ok (E := E') (d := d') hT.no (by decide) nofun (ends _ _ nofun) (n + 1) s'
    · obtain ⟨rs', d', h⟩ := h.held
      obtain ⟨s', pc, gs', rs'', out'⟩ := p
      cases hu; cases h.gs; cases h.rs; cases h.out
      exact exit_ok (E := E') (d := d') hM.quit (by decide) nofun (ends _ _ nofun) (n + 1) s'
    · exact put_meets (E := E') hM hg (hA.over hM) hj hw (hI c hce) ih p hu h
  · cases n with
    | zero => trivial
    | succ n => exact .inl ⟨hp.trans hT.stop, let ⟨rs, d, h⟩ := h; ⟨rs, d, h.mem, h.far, h.kn, h.gs, h.rs, h.out⟩⟩

end Soulgem.C
