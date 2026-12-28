import Soulgem.Image.Workers

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Alone Boss Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA area_nat)

variable {M : Im} {gs : List Range} {rs : List ReadEv}
variable {i j c : Nat} {m m₀ mg : Mem} {s s' : Cpu.State} {u u' : Cpu.Mem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn] {D : Nat → List ReadEv → Prop} {K : Nat → Heard → Proc → Prop} {b lo kids lim top X r w back : Nat}

/-- What is asked behind the workers: `k` groups are done, their reads are `l`. -/
def After (M : Im) (S : ShellAt) (ops : List Fn) (gs : List Range) (rs : List ReadEv) (m₀ : Mem) (G : Nat) (Rn : Run → Prop) : Prop :=
  ∀ k ≤ G, ∀ m l, (∀ c, c ≠ .tx → m c = m₀ c) → (k = 0 ∨ Parts (Share M.D.P ops m₀) 0 k l) →
    ∀ l' s' m', Did M.D.P ops m (upTo (rd m₀ .cu (16384 + k)) (rd m₀ .cu (16384 + G) - rd m₀ .cu (16384 + k))) l' m' → Stand M M.Idle m' s' →
      Safe M.img M.e Rn ⟨{ s' with pc := M.pc S.after }, gs, rs ++ l ++ l', []⟩

theorem parts_shift {l : List ReadEv} (hk : b ≤ kids) (h : Parts (fun i => D (i - b)) b kids l) : Parts D 0 (kids - b) l := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨fun i => L (b + i), fun r => (h1 r).trans ⟨fun ⟨i, a, c, h⟩ => ⟨i - b, Nat.zero_le _, by omega, by dsimp only; rwa [show b + (i - b) = i by omega]⟩, fun ⟨i, _, c, h⟩ => ⟨b + i, by omega, by omega, h⟩⟩,
    fun i _ hi => ?_⟩
  have := h2 (b + i) (by omega) (by omega)
  dsimp only at this
  rwa [show b + i - b = i by omega] at this

/-- The workers that do the groups, `b` helpers before them. -/
theorem work_turns (h : Crewed M S W ops c back cover gs) (hp : Glue.Planned mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) (hb : b ≤ 8) {t : Nat} :
    Turns M S c gs (fun i => Share M.D.P ops m₀ (i - b)) (Alone M.img M.e Rn t) rs m₀ b b (b + G) G := by
  have eG : Glue.GROUPS = 118 := rfl
  have few := hp.few
  refine ⟨Nat.le_refl _, by omega, fun n lim r w s h1 h2 hs => kid_ok (g := n - b) h.ok h.text h.guard h.works h.shell hs.stand hs.rbx hs.other hs.first hs.r12 (by omega) (by omega) (by omega)
    (planned_le hp (Nat.le_succ _) (by omega)) (planned_lt hp (by omega)), fun kids g m s v gb h1 hk h2 h3 hv em hs r12 r15 ra _ => ?_⟩
  have cont : ∀ k, v = k + 1 → k ≤ G → (k = 0 ∨ k = kids - b ∧ ∀ i, b ≤ i → i < kids → UInt8.ofNat i ∈ g.heard) → Boss M.img M.e _ (Alone M.img M.e Rn t) rs kids g ⟨{ s with pc := M.pc (c + 72) }, gs, rs, []⟩ :=
    fun k ek hk' hc => .mk ⟨rfl, rfl, nofun⟩ (.inl ⟨gb ▸ h3, h2.imp And.left id, fun l hl => .of_safe (rest_ok h hp dead em hs hk' (ra.trans ek) r15 (ha k hk' m l em (hc.imp id fun ⟨e, a⟩ => by
      rw [e]; exact parts_shift h1 (by rw [gb] at hl; exact hl a))))⟩)
  rcases hv with rfl | ⟨rfl, all⟩
  · exact cont 0 rfl (Nat.zero_le _) (.inl rfl)
  · exact cont (kids - b) rfl (by omega) (.inr ⟨rfl, all⟩)

/-- The bytes heard stand at the start of `tx`; without a pipe there are none, and no worker. -/
theorem covered_ok (h : Crewed M S W ops c back cover gs) (ht : Turns M S c gs D K rs m₀ b lo top X) {g : Heard} (gb : g.base = b)
    (h2 : g.pipe = none ∧ X ≠ GATHER ∨ g.High) (hb : b ≤ kids) (hk : kids ≤ top) (hl : g.heard.length ≤ 256) (em : ∀ c, c ≠ .tx → m c = m₀ c) (tx : ∀ j, (hj : j < g.heard.length) → m .tx j = g.heard[j].toNat)
    (hs : Stand M M.Idle m s) (rb : V s .rbx = 2 ^ 46) (h40 : Has s.mem (AREA.plus 40) 8 b) (hw : ∀ r w, g.pipe = some (r, w) → Has s.mem (AREA.plus 0) 4 r ∧ Has s.mem (AREA.plus 4) 4 w) (r12 : V s .r12 = kids) (r13 : V s .r13 = g.heard.length) (r15 : V s .r15 = X) :
    Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc (c + 65) }, gs, rs, []⟩ := by
  have hc := h.crews.items
  have hM := h.ok
  have few := ht.few
  refine seg (fun j s => j = c + 72 ∧ (∃ m, (∀ c, c ≠ .tx → m c = m₀ c) ∧ Stand M M.Idle m s) ∧ V s .r12 = kids ∧ V s .r15 = X ∧
    (V s .rax = 1 ∨ V s .rax = kids - b + 1 ∧ ∀ i, b ≤ i → i < kids → UInt8.ofNat i ∈ g.heard) ∧ (∀ i, b ≤ i → i < kids → UInt8.ofNat i ∈ g.heard ∨ UInt8.ofNat (i + 128) ∈ g.heard) ∧
    ∀ r w, g.pipe = some (r, w) → Has s.mem (AREA.plus 0) 4 r ∧ Has s.mem (AREA.plus 4) 4 w) ?_ ?_
  · refine s_mov (.inr rfl) (hc.to 65 rfl) (v := b) (page_val rb h40 rfl) (fun _ => ?_) (by show b < 2 ^ 64; omega)
    refine s_shi (hc.to 66 rfl) (by decide) fun _ => ?_
    refine s_bin (hc.to 67 rfl) (reg_val _ .r12) fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 68 rfl) (reg_val _ .r13) (fun _ => ?_) (BitVec.isLt _)
    refine conv_ok hM (side_clear hM) h.guard ((((hs.put (by decide)).put (by decide)).put (by decide)).put (by decide)).side h.crews.cover (hc.to 69 rfl) [b * 256 + kids, g.heard.length] rfl (fun _ => ?_) (fun _ => ?_) still_quit
      fun m₂ l₂ s₂ e₂ hs₂ x₂ k₂ => ?_
    · simp only [V_shl, V_add, V_nat, reduceCtorEq, ↓reduceIte, r12, List.getD_cons_zero]; omega
    · simp only [V_shl, V_add, V_nat, reduceCtorEq, ↓reduceIte, r13, List.getD_cons_succ, List.getD_cons_zero]; omega
    rw [h.crews.pcover] at e₂
    obtain ⟨same, cov⟩ := Glue.cover_ok hb (by omega) e₂
    have told : ∀ v < 256, (∃ j < g.heard.length, rd m .tx j = v) → UInt8.ofNat v ∈ g.heard := fun v _ ⟨j, h1, h2⟩ => by
      rw [R.rd, show j % 2 ^ 32 = j by omega, tx j h1] at h2
      have : UInt8.ofNat v = g.heard[j] := by
        rw [← h2, show g.heard[j].toNat % Col.size .tx = g.heard[j].toNat from Nat.mod_eq_of_lt (UInt8.toNat_lt _), UInt8.ofNat_toNat]
      exact this ▸ List.getElem_mem h1
    refine s_cmp (.inr rfl) (hc.to 70 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 71 rfl) (fun _ => exit_ok h.shell.one (by decide) nofun (show (Still rs _).run ⟨rs, [], .code 1⟩ from ⟨rfl, rfl, nofun⟩) _) fun hj => ?_
    have hj : st.zf = false := hj
    rw [hz, x₂] at hj
    obtain ⟨all, from'⟩ := cov (by simpa using hj)
    refine pt_ok (rest_pc h) ⟨rfl, ⟨m₂, fun c hc => (same c hc).trans (em c hc), (hs₂.plain hs.far.1.2).flags⟩, ?_, ?_, ?_, fun i h1 hi => ?_, fun r w e => ⟨(hw r w e).1.page (by decide) hs₂.far.1.2, (hw r w e).2.page (by decide) hs₂.far.1.2⟩⟩
    · exact k₂.1.trans (by simp only [V_shl, V_add, V_nat, reduceCtorEq, ↓reduceIte]; exact r12)
    · exact k₂.2.2.2.trans (by simp only [V_shl, V_add, V_nat, reduceCtorEq, ↓reduceIte]; exact r15)
    · exact from'.imp (fun e => x₂.trans e) fun ⟨e, all⟩ => ⟨x₂.trans e, fun i h1 hi => told i (by omega) (all i h1 hi)⟩
    · obtain ⟨j, h1, h2⟩ := all i h1 hi
      exact h2.imp (fun h2 => told i (by omega) ⟨j, h1, h2⟩) fun h2 => told (i + 128) (by omega) ⟨j, h1, h2⟩
  · rintro _ s ⟨rfl, ⟨m, em, hs⟩, r12, r15, hv, hall, hw⟩
    exact ht.go kids g m s _ gb hb hk h2 hall hv em hs r12 r15 rfl hw

theorem Beside.has {s s' : Cpu.State} (hM : M.Ok) (h : Beside M.L s s') {c w v : Nat} (hc : c + w ≤ 4096) (hv : Has s.mem (AREA.plus c) w v) : Has s'.mem (AREA.plus c) w v :=
  hv.congr fun k hk => by
    have := hM.high
    rw [plus_plus]; exact h _ (by rw [area_nat (by omega)]; omega)

theorem heard_ok (h : Crewed M S W ops c back cover gs) (ht : Turns M S c gs D K rs m₀ b lo top X) {g : Heard} (gb : g.base = b)
    (h2 : g.High) (hb : b ≤ kids) (hk : kids ≤ top) (hf : g.pipe = some (r, w)) (hsaid : g.said = 1) (hs : Mid M m₀ b kids lim X r w s) (ra : V s .rax = 1) :
    Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc (c + 55) }, gs, rs, []⟩ := by
  have hc := h.crews.items
  have hM := h.ok
  have hS := h.shell
  have few := ht.few
  have r4 := hs.one.1
  have sys : M.Items (c + 61) [none] := hc.call 61 rfl
  refine seg (fun j s => j = c + 61 ∧ Stand M M.Idle m₀ s ∧ (V s .rbx = 2 ^ 46 ∧ Has s.mem (AREA.plus 40) 8 b ∧ Has s.mem (AREA.plus 0) 4 r ∧ Has s.mem (AREA.plus 4) 4 w) ∧ V s .r12 = kids ∧ V s .r15 = X ∧ V s .rax = 0 ∧ V s .rdi = r ∧ V s .rsi = M.L.pl .tx 0 ∧ V s .rdx = 256) ?_ ?_
  · have hh := hM.high; have htx := hM.L.bound .tx 0 (by decide)
    refine s_cmp (.inr rfl) (hc.to 55 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 56 rfl) (fun _ => quit_ok still_quit hM.quit _) fun _ => ?_
    refine s_mov (.inl rfl) (hc.to 57 rfl) (v := r) (page_val hs.rbx hs.one rfl) (fun _ => ?_) (by show r < 2 ^ 32; omega)
    refine s_big (hc.to 58 rfl) fun _ => ?_
    refine s_mov (.inl rfl) (hc.to 59 rfl) (v := 256) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hc.to 60 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine pt_ok (hM.call_pc sys) ⟨rfl, ((((hs.stand.flags.put (by decide)).put (by decide)).put (by decide)).put (by decide)), ⟨?_, hs.first, hs.one, hs.other⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
    · exact hs.rbx
    · exact hs.r12
    · exact hs.r15
    · omega
    · omega
  · rintro _ s ⟨rfl, hs, ⟨rb, h40, h0, h4⟩, r12, r15, a1, a2, a3, a4⟩
    refine call_boss sys ?_
    obtain ⟨t1, t2⟩ := text_ok (p := 0) (w := 256) hM h.text hs.mem (by decide) a4 a3
    have a4' : (s.get .rdx).toNat = 256 := a4
    refine .hear a1 hf a2 hsaid t1 (fun got rest q' hl hq => ?_) fun u a q' hq he => ?_
    · have hl : got.length + rest.length ≤ 256 := a4' ▸ hl
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have t3 := t2 (got ++ rest) (by rw [List.length_append]; exact hl)
      have bes : Beside M.L s s' := fun a ha => (congrFun b1 a).trans (t3.2 a ha)
      have hs' := hs.beside hM (idle_clear hM) (s' := s') (b1 ▸ t3.1) bes (b3 _ nofun nofun nofun)
      have b2 : V s' .rax = got.length := b2.trans (num (by omega))
      refine seg (fun j s => j = c + 65 ∧ Stand M M.Idle (fill m₀ 0 (got ++ rest)) s ∧ (V s .rbx = 2 ^ 46 ∧ Has s.mem (AREA.plus 40) 8 b ∧ Has s.mem (AREA.plus 0) 4 r ∧ Has s.mem (AREA.plus 4) 4 w) ∧ V s .r12 = kids ∧ V s .r13 = got.length ∧ V s .r15 = X) ?_ ?_
      · refine s_cmp (.inr rfl) (hc.to 62 rfl) (reg_val _ .rax) nofun (b := .i 257) (v := 257) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
        refine s_jcc (hc.to 63 rfl) (fun _ => quit_ok still_quit hM.quit _) fun _ => ?_
        refine s_mov (.inr rfl) (hc.to 64 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
        refine pt_ok (cover_pc h) ⟨rfl, hs'.flags.put (by decide), ⟨?_, bes.has hM (by decide) h40, bes.has hM (by decide) h0, bes.has hM (by decide) h4⟩, ?_, ?_, ?_⟩ <;> simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
        · exact (b3 .rbx nofun nofun nofun).trans rb
        · exact (b3 .r12 nofun nofun nofun).trans r12
        · rw [b2]; exact Nat.mod_eq_of_lt (by omega)
        · exact (b3 .r15 nofun nofun nofun).trans r15
      · rintro _ s ⟨rfl, hs, ⟨rb, h40, h0, h4⟩, r12, r13, r15⟩
        refine covered_ok h ht gb (.inr ⟨r, w, hf, by obtain ⟨_, _, e, x, _⟩ := h2; cases hf.symm.trans e; exact x, by obtain ⟨_, _, e, _, x⟩ := h2; cases hf.symm.trans e; exact x⟩) hb hk
          (by show got.length ≤ 256; omega) (fun c hc => funext fun j => fill_other hc j) (fun j hj => ?_) hs rb h40 (fun _ _ e => by cases hf.symm.trans e; exact ⟨h0, h4⟩) r12 r13 r15
        have hj : j < got.length := hj
        rw [fill, ite_eq_left ⟨rfl, Nat.zero_le _, by rw [List.length_append]; omega⟩, Nat.sub_zero, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]; rfl
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      refine seg (fun _ _ => False) ?_ fun _ _ h => h.elim
      refine s_cmp (.inr rfl) (hc.to 62 rfl) (reg_val _ .rax) nofun (b := .i 257) (v := 257) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ hcf => ?_
      refine s_jcc (hc.to 63 rfl) (fun _ => quit_ok still_quit hM.quit _) fun hj => ?_
      have hj : (!st.cf) = false := hj
      have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      rw [hcf, b2] at hj
      have : a.toNat < 257 := by simpa using hj
      omega

theorem said_ok (h : Crewed M S W ops c back cover gs) (ht : Turns M S c gs D K rs m₀ b lo top X)
    {g : Heard} (gb : g.base = b) (gp : g.pipe = some (r, w)) (gd : g.said = 0) (h2 : 2 ≤ r ∧ 2 ≤ w) (hb : b ≤ kids) (hk : kids ≤ top) (hs : Mid M m₀ b kids lim X r w s) (a1 : V s .rax = 1) (a2 : V s .rdi = w) (a3 : V s .rdx = 1)
    (a4 : Cpu.Has s.mem (s.get .rsi) [UInt8.ofNat SELF]) : Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc (c + 54) }, gs, rs, []⟩ := by
  have hc := h.crews.items
  have sys : M.Items (c + 54) [none] := hc.call 54 rfl
  refine call_boss sys ?_
  have keep : ∀ {s'}, s'.mem = s.mem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) → Mid M m₀ b kids lim X r w s' := fun e k => hs.regs e fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact k _ nofun nofun nofun
  refine .say a1 gp h2.2 a2 a3 gd a4 rfl (fun q' hq => ?_) fun a q' hq he => ?_
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    exact heard_ok h ht (g := { g with said := 1 }) gb ⟨r, w, gp, h2⟩ hb hk gp rfl (keep b1 b3) b2
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    refine seg (fun _ _ => False) ?_ fun _ _ h => h.elim
    refine s_cmp (.inr rfl) (hc.to 55 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 56 rfl) (fun _ => quit_ok still_quit h.ok.quit _) fun hj => ?_
    have hj : (!st.zf) = false := hj
    rw [hz, b2] at hj
    have : a.toNat = 1 := by simpa using hj
    rcases he with rfl | he
    · simp at this
    · have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      omega

theorem turns_ok (h : Crewed M S W ops c back cover gs) (ht : Turns M S c gs D K rs m₀ b lo top X) {g : Heard} (gb : g.base = b) (gp : g.pipe = some (r, w)) (gd : g.said = 0) (h2 : 2 ≤ r ∧ 2 ≤ w) :
    ∀ v kids lim s, (lim - kids) * 2 ^ 65 + V s .r13 + V s .rbp = v → lo ≤ kids → kids ≤ lim → lim ≤ top → Mid M m₀ b kids lim X r w s → Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc (c + 16) }, gs, rs, []⟩ := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
  intro kids lim s hv hb hk hl hs
  have hc := h.crews.items
  have hM := h.ok
  have few := ht.few
  have keep : ∀ {s s' : Cpu.State}, Mid M m₀ b kids lim X r w s → s'.mem = s.mem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) → Mid M m₀ b kids lim X r w s' := fun hs e k => hs.regs e fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact k _ nofun nofun nofun
  have back : ∀ {j s'} (kids' lim' : Nat), lo ≤ kids' → kids' ≤ lim' → lim' ≤ top →
      (∀ Q, (∀ s, Mid M m₀ b kids' lim' X r w s → (lim' - kids') * 2 ^ 65 + V s .r13 + V s .rbp < v → Q (c + 16) s) → (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf j s') →
      Boss M.img M.e D K rs kids' g ⟨{ s' with pc := M.pc j }, gs, rs, []⟩ := fun kids' lim' h0 h1 h2 run =>
    seg (fun j s => j = c + 16 ∧ Mid M m₀ b kids' lim' X r w s ∧ (lim' - kids') * 2 ^ 65 + V s .r13 + V s .rbp < v) (run _ fun _ h h' => ⟨rfl, h, h'⟩) fun _ s ⟨e, hs, h'⟩ => e ▸ ih _ h' kids' lim' s rfl h0 h1 h2 hs
  refine seg (Turn M m₀ c b kids lim X r w (V s .r13) (V s .rbp)) (turn_run h hs rfl rfl) ?_
  generalize V s .r13 = x at hv
  generalize V s .rbp = y at hv
  rintro _ s ⟨hs, h13, ⟨rfl, lt, a1⟩ | ⟨rfl, x0, hbp, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4⟩⟩
  · have sys : M.Items (c + 21) [none] := hc.call 21 rfl
    refine call_boss sys ?_
    refine .fork a1 gp h2.1 h2.2 (by omega) (fun q' hq => ?_) (fun a q' hq h0 he => ?_) fun a q' hq he => ?_
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      haveI : M.Away (Working M.img M.e D w kids) := hM.away_call (R := (Working M.img M.e D w kids).run) fun _ h => h.at_
      show (M.X (Working M.img M.e D w kids) gs [] [] rfl).Sf (c + 22) s'
      refine s_cmp (.inr rfl) (hc.to 22 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 23 rfl) (fun _ => ?_) fun hj => ?_
      · have hs' := hs'.regs (s' := { s' with flags := st }) rfl fun _ _ => rfl
        exact ht.kid kids lim r w _ hb (by omega) hs'
      · have hj : st.zf = false := hj
        rw [hz, b2] at hj
        simp at hj
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      have he : ¬ 2 ^ 64 - 4095 ≤ a.toNat := he
      refine back (kids + 1) lim (by omega) lt hl fun Q hQ => ?_
      refine s_cmp (.inr rfl) (hc.to 22 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 23 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : st.zf = true := hj
        rw [hz, b2] at hj
        exact absurd (BitVec.eq_of_toNat_eq (of_decide_eq_true hj)) h0
      refine s_big (hc.to 24 rfl) fun _ => ?_
      refine s_cmp (.inr rfl) (hc.to 25 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
      refine s_jcc (hc.to 26 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : (!st.cf) = true := hj
        rw [hcf] at hj
        simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_true', decide_eq_false_iff_not] at hj
        omega
      refine s_bin (hc.to 27 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
      refine s_bin (hc.to 28 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
      have e12 := hs'.r12
      refine s_jmp (hc.to 29 rfl) ?_
      refine poke_ok hM (idle_paged hM) (c := KIDS + 8 * kids) ((((hs'.stand.flags.put (by decide)).flags).put (by decide)).put (by decide)) (hc.to 79 rfl) (by simp only [KIDS]; omega) ?_ fun s₁ q₁ hs₁ _ o₁ => ?_
      · refine BitVec.eq_of_toNat_eq ?_
        have rb := hs'.rbx
        rw [area_nat (by simp only [KIDS]; omega)]
        show (_ + _ * BitVec.ofNat 64 (64 / 8) + BitVec.ofNat 64 (KIDS - 8)).toNat = _
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        have x1 : ∀ {r : Gpr} {s : Cpu.State}, (s.get r).toNat = V s r := rfl
        simp only [x1, V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte, KIDS, rb, e12]
        omega
      refine s_jmp (hc.to 80 rfl) (pt_ok (again_pc h) (hQ _ ⟨hs₁, ?_, ?_, ?_, ?_, o₁ 0 4 r (by decide) (.inl (by simp only [KIDS]; omega)) hs'.one, o₁ 4 4 w (by decide) (.inl (by simp only [KIDS]; omega)) hs'.other,
        o₁ 40 8 b (by decide) (.inl (by simp only [KIDS]; omega)) hs'.first⟩ ?_)) <;> simp only [q₁]
      rotate_right
      · have b13 := (b3 .r13 nofun nofun nofun).trans h13
        have b1 := BitVec.isLt (s'.get .rbp)
        have b1 : V s' .rbp < 2 ^ 64 := b1
        simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
        have : (V s' .r13 + 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
        omega
      all_goals simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
      · exact hs'.rbx
      · omega
      · exact hs'.r14
      · exact hs'.r15
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      have ha := a.isLt
      refine back kids kids hb (Nat.le_refl _) (by omega) fun Q hQ => ?_
      refine s_cmp (.inr rfl) (hc.to 22 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 23 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : st.zf = true := hj
        rw [hz, b2] at hj
        have := of_decide_eq_true hj
        omega
      refine s_big (hc.to 24 rfl) fun _ => ?_
      refine s_cmp (.inr rfl) (hc.to 25 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
      refine s_jcc (hc.to 26 rfl) (fun _ => ?_) fun hj => ?_
      · refine s_mov (.inr rfl) (hc.to 45 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
        refine s_jmp (hc.to 46 rfl) (pt_ok (again_pc h) (hQ _ ?_ ?_))
        rotate_left
        · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
          have : V s' .r13 < 2 ^ 64 := BitVec.isLt _
          have : V s' .rbp < 2 ^ 64 := BitVec.isLt _
          omega
        have e12 := hs'.r12
        refine ⟨((hs'.stand.flags.put (by decide)).flags).put (by decide), ?_, ?_, ?_, ?_, hs'.one, hs'.other, hs'.first⟩ <;>
          simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
        · exact hs'.rbx
        · omega
        · omega
        · exact hs'.r15
      · have hj : (!st.cf) = false := hj
        rw [hcf] at hj
        simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_false', decide_eq_true_eq] at hj
        omega
  · have sys : M.Items (c + 37) [none] := hc.call 37 rfl
    refine call_boss sys ?_
    refine .wait a1 (BitVec.eq_of_toNat_eq a2) (BitVec.eq_of_toNat_eq a3) (BitVec.eq_of_toNat_eq a4) (BitVec.eq_of_toNat_eq a5) fun a q' hq => ?_
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    have hs' := keep hs b1 b3
    have b13 := (b3 .r13 nofun nofun nofun).trans h13
    have bbp := (b3 .rbp nofun nofun nofun).trans hbp
    have := x0
    have yl : y < 2 ^ 64 := hbp ▸ BitVec.isLt _
    have xl : x < 2 ^ 64 := h13 ▸ BitVec.isLt _
    refine back kids lim hb hk hl fun Q hQ => ?_
    refine s_big (hc.to 38 rfl) fun _ => ?_
    refine s_cmp (.inr rfl) (hc.to 39 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st _ _ => ?_
    have none : ∀ s₁ : Cpu.State, s₁.mem = s'.mem → (∀ r, r ≠ .rcx → r ≠ .rdx → V s₁ r = V s' r) → (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf (c + 43) s₁ := fun s₁ e k => by
      refine s_mov (.inl rfl) (hc.to 43 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_jmp (hc.to 44 rfl) (pt_ok (again_pc h) (hQ _ (hs'.regs e fun r hr => (V_ne (by rintro rfl; simp at hr)).trans (k r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr))) ?_))
      simp only [V_nat, reduceCtorEq, ↓reduceIte, k .rbp nofun nofun, bbp]; omega
    refine s_jcc (hc.to 40 rfl) (fun _ => none _ rfl fun _ _ h => V_ne h) fun _ => ?_
    refine s_mov (.inl rfl) (hc.to 41 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => s_jmp (hc.to 42 rfl) ?_) (by decide)
    refine seek_ok hc fun s₁ e k => ?_
    replace k : ∀ r, r ≠ .rcx → r ≠ .rdx → V s₁ r = V s' r := fun r h1 h2 => (k r h1 h2).trans ((V_ne h1).trans (V_ne h2))
    have k5 : ∀ r ∈ [Gpr.rsp, .rbx, .r12, .r14, .r15], V s₁ r = V s' r := fun r hr => k r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)
    have k13 := (k .r13 nofun nofun).trans b13
    have kbp := (k .rbp nofun nofun).trans bbp
    constructor
    · refine s_bin (hc.to 88 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
      exact s_jmp (hc.to 89 rfl) (pt_ok (again_pc h) (hQ _ (hs'.regs e fun r hr => (V_ne (by rintro rfl; simp at hr)).trans (k5 r hr)) (by simp only [V_flags, V_sub, V_nat, reduceCtorEq, ↓reduceIte, k13, kbp]; omega)))
    · refine s_cmp (.inr rfl) (hc.to 90 rfl) (reg_val _ .rbp) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 91 rfl) (fun _ => none _ e k) fun hj => ?_
      have hj : st.zf = false := hj
      rw [hz, kbp] at hj
      have y0 : y ≠ 0 := by simpa using hj
      refine s_bin (hc.to 92 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
      exact s_jmp (hc.to 93 rfl) (pt_ok (again_pc h) (hQ _ (hs'.regs e fun r hr => (V_ne (by rintro rfl; simp at hr)).trans (k5 r hr)) (by simp only [V_flags, V_sub, V_nat, reduceCtorEq, ↓reduceIte, k13, kbp]; omega)))
  · exact said_ok h ht gb gp gd h2 (Nat.le_trans ht.base hb) (Nat.le_trans hk hl) hs a1 a2 a3 a4

/-- From the call that makes the pipe. -/
theorem pipe_ok {no : Nat} (hM : M.Ok) (hc : M.Items i (pipeItems M.quit no)) (h1 : M.pc M.D.back ≠ M.pc (i + 12)) (h2 : M.pc M.D.back ≠ M.pc no) {g : Heard} (gp : g.pipe = none) (hs : Stand M M.Idle m s)
    (rb : V s .rbx = 2 ^ 46) (ra : V s .rax = 22) (rd : V s .rdi = 2 ^ 46)
    (yes : ∀ r w s', 2 ≤ r ∧ 2 ≤ w → Stand M M.Idle m s' → Has s'.mem (AREA.plus 0) 4 r → Has s'.mem (AREA.plus 4) 4 w → (∀ c w v, 8 ≤ c → c + w ≤ 4096 → Has s.mem (AREA.plus c) w v → Has s'.mem (AREA.plus c) w v) →
      (∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → V s' q = V s q) → Boss M.img M.e D K rs 0 { g with pipe := some (r, w) } ⟨{ s' with pc := M.pc (i + 12) }, gs, rs, []⟩)
    (fails : ∀ s', Stand M M.Idle m s' → (∀ c w v, 8 ≤ c → c + w ≤ 4096 → Has s.mem (AREA.plus c) w v → Has s'.mem (AREA.plus c) w v) →
      (∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → V s' q = V s q) → Boss M.img M.e D K rs 0 g ⟨{ s' with pc := M.pc no }, gs, rs, []⟩) :
    Boss M.img M.e D K rs 0 g ⟨{ s with pc := M.pc (i + 3) }, gs, rs, []⟩ := by
  have sys : M.Items (i + 3) [none] := hc.call 3 rfl
  refine call_boss sys ?_
  have hA : s.get .rdi = AREA := BitVec.eq_of_toNat_eq (rd.trans (by decide))
  have qh := hM.high; have qr := hM.room; have qt := hM.text
  refine .pipe rfl ra gp ⟨fun i hi => ?_, fun i hi ⟨j, hj, e⟩ => ?_⟩ (fun bs q' hb hq => ?_) fun a bs q' hb hq he => ?_
  · show (s.mem ((s.get .rdi).plus i)).isSome; rw [hA]; exact hs.far.1.2 i (by omega)
  · replace e : (s.get .rdi).plus i = _ := e
    rw [hA] at e
    have h1 := congrArg BitVec.toNat e
    obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
    have hj : j < M.e.size := hj
    have q3 := hM.sp_nat; have q4 := hM.size
    have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
    rw [area_nat (by omega), h2] at h1
    omega
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    obtain ⟨hs', c0, c4, ck⟩ := hs.page_write hM hb (b1.trans (congrArg (Cpu.fill s.mem · bs) hA)) (b3 .rsp nofun nofun nofun)
    have l0 := c0.1; have l4 := c4.1
    have rb' := (b3 .rbx nofun nofun nofun).trans rb
    refine seg (fun j t => j = i + 12 ∧ (2 ≤ Cpu.le (bs.take 4) ∧ 2 ≤ Cpu.le (bs.drop 4)) ∧ Stand M M.Idle m t ∧ t.mem = s'.mem ∧ ∀ q, q ≠ .rax → V t q = V s' q) ?_
      fun _ t ⟨e, h2, ht, hm, hr⟩ => e ▸ yes _ _ t h2 ht (hm ▸ c0) (hm ▸ c4) (fun c w v a b h => hm ▸ ck c w v a b h) fun q q1 q2 q3 => (hr q q1).trans (b3 q q1 q2 q3)
    refine s_cmp (.inr rfl) (hc.to 4 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 5 rfl) (fun hj => ?_) fun _ => ?_
    · have hj : (!st.zf) = true := hj
      rw [hz, b2] at hj
      simp at hj
    refine s_mov (.inl rfl) (hc.to 6 rfl) (v := Cpu.le (bs.take 4)) (page_val rb' c0 rfl) (fun _ => ?_) (by show _ < 2 ^ 32; omega)
    refine s_cmp (.inr rfl) (hc.to 7 rfl) (reg_val _ .rax) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ hcf => ?_
    refine s_jcc (hc.to 8 rfl) (fun _ => quit_ok still_quit hM.quit _) fun hj => ?_
    have hj : st.cf = false := hj
    rw [hcf] at hj
    simp only [V_nat, ↓reduceIte, decide_eq_false_iff_not] at hj
    refine s_mov (.inl rfl) (hc.to 9 rfl) (v := Cpu.le (bs.drop 4)) (page_val (by simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact rb') c4 rfl) (fun _ => ?_) (by show _ < 2 ^ 32; omega)
    refine s_cmp (.inr rfl) (hc.to 10 rfl) (reg_val _ .rax) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ hcf => ?_
    refine s_jcc (hc.to 11 rfl) (fun _ => quit_ok still_quit hM.quit _) fun hj' => ?_
    have hj' : st.cf = false := hj'
    rw [hcf] at hj'
    simp only [V_nat, ↓reduceIte, decide_eq_false_iff_not] at hj'
    exact pt_ok h1 ⟨rfl, ⟨by omega, by omega⟩, (((hs'.flags.put (by decide)).flags).put (by decide)).flags, rfl, fun q h => by simp only [V_flags, V_nat, h, ↓reduceIte]⟩
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    obtain ⟨hs', -, -, ck⟩ := hs.page_write hM hb (b1.trans (congrArg (Cpu.fill s.mem · bs) hA)) (b3 .rsp nofun nofun nofun)
    have he : 2 ^ 64 - 4095 ≤ a.toNat := he
    refine seg (fun j t => j = no ∧ Stand M M.Idle m t ∧ t.mem = s'.mem ∧ ∀ q, V t q = V s' q) ?_
      fun _ t ⟨e, ht, hm, hr⟩ => e ▸ fails t ht (fun c w v a b h => hm ▸ ck c w v a b h) fun q q1 q2 q3 => (hr q).trans (b3 q q1 q2 q3)
    refine s_cmp (.inr rfl) (hc.to 4 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 5 rfl) (fun _ => pt_ok h2 ⟨rfl, hs'.flags, rfl, fun _ => rfl⟩) fun hj => ?_
    have hj : (!st.zf) = false := hj
    rw [hz, b2] at hj
    have : a.toNat = 0 := by simpa using hj
    omega

theorem Im.Items.pipe {no k : Nat} {a z : List Item} (hc : M.Items c (a ++ pipeItems M.quit no ++ z)) (hk : a.length = k) : M.Items (c + k) (pipeItems M.quit no) := hk ▸ (Im.Items.app (Im.Items.app hc).1).2

theorem crew_boss (h : Crewed M S W ops c back cover gs) (ht : Turns M S c gs D K rs m₀ 0 0 top X) (hX : X ≠ GATHER) {g : Heard} (gb : g.base = 0) (gp : g.pipe = none) (gd : g.said = 0) (gh : g.heard = []) (hs : Stand M M.Idle m₀ s)
    (rb : V s .rbx = 2 ^ 46) (h40 : Has s.mem (AREA.plus 40) 8 0) (r12 : V s .r12 = 0) (r13 : V s .r13 = 0) (r14 : V s .r14 = top) (r15 : V s .r15 = X) (ra : V s .rax = 22) (rd : V s .rdi = 2 ^ 46) :
    Boss M.img M.e D K rs 0 g ⟨{ s with pc := M.pc (c + 7) }, gs, rs, []⟩ := by
  have hc : M.Items (c + 4) (pipeItems M.quit (c + 65)) := by
    have := h.crews.items
    simp only [ShellAt.crewItems, List.append_assoc] at this
    exact Im.Items.pipe (a := [_, _, _, _]) (by simp only [List.append_assoc]; exact this) rfl
  refine pipe_ok h.ok hc (again_pc h) (cover_pc h) gp hs rb ra rd (fun r w s' h2 hs' c0 c4 ck k => ?_) fun s' hs' ck k => ?_
  · exact turns_ok h ht (g := { g with pipe := some (r, w) }) gb rfl gd h2 _ 0 top s' rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
      ⟨hs', (k .rbx nofun nofun nofun).trans rb, (k .r12 nofun nofun nofun).trans r12, (k .r14 nofun nofun nofun).trans r14, (k .r15 nofun nofun nofun).trans r15, c0, c4, ck _ _ _ (by decide) (by decide) h40⟩
  · exact covered_ok h ht gb (.inl ⟨gp, hX⟩) (Nat.zero_le _) (Nat.zero_le _) (by simp [gh]) (fun _ _ => rfl) (by simp [gh]) hs' ((k .rbx nofun nofun nofun).trans rb) (ck _ _ _ (by decide) (by decide) h40)
      (fun _ _ e => nomatch gp.symm.trans e) ((k .r12 nofun nofun nofun).trans r12) (by simp [gh, (k .r13 nofun nofun nofun).trans r13]) ((k .r15 nofun nofun nofun).trans r15)

end Soulgem.C
