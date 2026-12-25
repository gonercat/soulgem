import Soulgem.Image.Workers

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA)

variable {M : Im} {gs : List Range} {rs : List ReadEv}
variable {n i j c : Nat} {m m₀ mg : Mem} {s s' : MachineData} {u u' : DataMem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {T : Region} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn] {kids lim r w : Nat}

def After (M : Im) (S : ShellAt) (ops : List Fn) (gs : List Range) (rs : List ReadEv) (m₀ : Mem) (G : Nat) (Rn : Run → Prop) : Prop :=
  ∀ kids ≤ G, ∀ m l, (∀ c, c ≠ .tx → m c = m₀ c) → Parts (Share M.D.P ops m₀) kids l →
    ∀ n l' s' m', Did M.D.P ops m (upTo (rd m₀ .cu (1024 + kids)) (rd m₀ .cu (1024 + G) - rd m₀ .cu (1024 + kids))) l' m' → Stand M M.Idle m' s' →
      Safe M.img M.e (fun _ => True) Rn n ⟨s', M.pc S.after, gs, rs ++ l ++ l', []⟩

abbrev Bossy (M : Im) (ops : List Fn) (m₀ : Mem) (Rn : Run → Prop) := Boss M.img M.e (fun _ => True) Rn (Share M.D.P ops m₀)

theorem alone_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) {g : Heard}
    (h1 : ∀ i < kids, UInt8.ofNat i ∈ g.heard) (h2 : g.pipe = none ∨ g.High) (em : ∀ c, c ≠ .tx → m c = m₀ c) (hs : Stand M M.Idle m s) (hk : kids ≤ G)
    (r12 : V s .r12 = kids) (r15 : V s .r15 = G) : Bossy M ops m₀ Rn n kids g ⟨s, M.pc (c + 69), gs, rs, []⟩ := by
  cases n with
  | zero => exact .zero
  | succ n => exact .go h1 h2 trivial fun l hl => rest_ok h dead em hs hk r12 r15 (ha kids hk m l em hl)

theorem heard_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) {g : Heard}
    (h2 : g.High) (hk : kids ≤ G) (hf : g.pipe = some (r, w)) (hsaid : g.said = 1) (hs : Mid M m₀ kids lim G r w s) (ra : V s .rax = 1) :
    Bossy M ops m₀ Rn n kids g ⟨s, M.pc (c + 55), gs, rs, []⟩ := by
  have hc := h.crews.items
  have hM := h.ok
  have hS := h.shell
  have eG : Glue.GROUPS = 254 := rfl
  have few := h.plan.few
  have r4 := hs.one.lt
  have sys : M.Items (c + 61) [none] := fun k it hk => by
    cases k with
    | zero => exact hc 61 it hk
    | succ k => cases hk
  refine seg (fun j s => j = c + 61 ∧ Stand M M.Idle m₀ s ∧ V s .r12 = kids ∧ V s .r15 = G ∧ V s .rax = 0 ∧ V s .rdi = r ∧ V s .rsi = M.L.pl .tx 0 ∧ V s .rdx = 256) (fun n => ?_) ?_
  · have hh := hM.high; have htx := hM.L.bound .tx 0 (by decide)
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 55 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 56 rfl) (fun _ => quit_ok still_quit hM.quit _ _) fun _ => ?_
    refine s_mov (.inl rfl) (hc.to 57 rfl) (v := r) (page_val hs.rbx hs.one rfl) (fun _ => ?_) (by show r < 2 ^ 32; omega)
    refine s_big (hc.to 58 rfl) fun _ => ?_
    refine s_mov (.inl rfl) (hc.to 59 rfl) (v := 256) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hc.to 60 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine pt_ok (hM.call_pc sys) ⟨rfl, ((((hs.stand.flags.put (by decide)).put (by decide)).put (by decide)).put (by decide)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
    · exact hs.r12
    · exact hs.r15
    · omega
    · omega
  · rintro m hm _ s ⟨rfl, hs, r12, r15, a1, a2, a3, a4⟩
    cases m with
    | zero => exact .zero
    | succ m =>
    obtain ⟨t1, t2⟩ := text_ok hM h.text hs (w := 256) (by decide) a3 a4
    have a4' : s.regs.rdx.toNat = 256 := a4
    refine .hear (sys 0 none rfl).1 trivial a1 hf a2 hsaid t1 (fun got rest q' hl hq => ?_) fun u a q' hq he => ?_
    · have hl : got.length + rest.length ≤ 256 := a4' ▸ hl
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := t2 (got ++ rest) s' (by rw [List.length_append]; exact hl) b1 (b3 _ nofun nofun nofun)
      have b2 : V s' .rax = got.length := b2.trans (num (by omega))
      refine seg (fun j s => j = c + 69 ∧ Stand M M.Idle (fill m₀ 0 (got ++ rest)) s ∧ V s .r12 = kids ∧ V s .r15 = G ∧ ∀ i < kids, UInt8.ofNat i ∈ got) (fun n => ?_) ?_
      · refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1) ?_ (by omega)
        refine s_cmp (.inr rfl) (hc.to 62 rfl) (reg_val _ .rax) nofun (b := .i 257) (v := 257) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
        refine s_jcc (hc.to 63 rfl) (fun _ => quit_ok still_quit hM.quit _ _) fun _ => ?_
        refine s_mov (.inr rfl) (hc.to 64 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
        refine s_mov (.inr rfl) (hc.to 65 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
        have q12 := (b3 .r12 nofun nofun nofun).trans r12
        refine conv_ok hM (side_clear hM) h.guard ((hs'.flags.put (by decide)).put (by decide)).side h.crews.cover (hc.to 66 rfl) [kids, got.length] rfl (fun _ => ?_) (fun _ => ?_) still_quit
          fun m₂ l₂ s₂ e₂ hs₂ x₂ k₂ => ?_
        · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, q12]; exact Nat.mod_eq_of_lt (by omega)
        · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2]; exact Nat.mod_eq_of_lt (by omega)
        rw [h.crews.pcover] at e₂
        obtain ⟨rfl, cov⟩ := Glue.cover_ok e₂
        refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
        refine s_cmp (.inr rfl) (hc.to 67 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
        refine s_jcc (hc.to 68 rfl) (fun _ => exit_ok hS.one (by decide) nofun (show (Still rs _).run ⟨rs, [], .code 1⟩ from ⟨rfl, rfl, nofun⟩) _ _) fun hj => ?_
        have hj : st.zf = false := hj
        rw [hz, x₂] at hj
        refine pt_ok (rest_pc h) ⟨rfl, (hs₂.plain hs'.far.1.2).flags, ?_, ?_, fun i hi => ?_⟩
        · exact k₂.1.trans (by simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, q12])
        · exact k₂.2.2.2.trans (by simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact (b3 .r15 nofun nofun nofun).trans r15)
        · obtain ⟨j, h1, h2⟩ := cov (by simpa using hj) i hi
          have hv : fill m₀ 0 (got ++ rest) .tx j = got[j].toNat := by
            rw [fill, ite_eq_left ⟨rfl, Nat.zero_le _, by rw [List.length_append]; omega⟩, Nat.sub_zero, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]; rfl
          rw [R.rd, show j % 2 ^ 32 = j by omega, hv] at h2
          have : UInt8.ofNat i = got[j] := by
            rw [← h2, show got[j].toNat % Col.size .tx = got[j].toNat from Nat.mod_eq_of_lt (UInt8.toNat_lt _), UInt8.ofNat_toNat]
          exact this ▸ List.getElem_mem h1
      · rintro k _ _ s ⟨rfl, hs, r12, r15, hall⟩
        exact alone_ok h dead ha hall (.inr ⟨r, w, hf, by obtain ⟨_, _, e, x, _⟩ := h2; cases hf.symm.trans e; exact x, by obtain ⟨_, _, e, _, x⟩ := h2; cases hf.symm.trans e; exact x⟩)
          (fun c hc => funext fun j => fill_other hc j) hs hk r12 r15
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      refine seg (fun _ _ => False) (fun n => ?_) fun _ _ _ _ h => h.elim
      refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
      refine s_cmp (.inr rfl) (hc.to 62 rfl) (reg_val _ .rax) nofun (b := .i 257) (v := 257) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ hcf => ?_
      refine s_jcc (hc.to 63 rfl) (fun _ => quit_ok still_quit hM.quit _ _) fun hj => ?_
      have hj : (!st.cf) = false := hj
      have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      rw [hcf, b2] at hj
      have : a.toNat < 257 := by simpa using hj
      omega

theorem said_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn)
    (h2 : 2 ≤ r ∧ 2 ≤ w) (hk : kids ≤ G) (hs : Mid M m₀ kids lim G r w s) (a1 : V s .rax = 1) (a2 : V s .rdi = w) (a3 : V s .rdx = 1)
    (a4 : s.dmem.loadBytes s.regs.rsi.toBitVec 1 = some [UInt8.ofNat SELF]) : Bossy M ops m₀ Rn n kids { pipe := some (r, w) } ⟨s, M.pc (c + 54), gs, rs, []⟩ := by
  have hc := h.crews.items
  have sys : M.Items (c + 54) [none] := fun k it hk => by
    cases k with
    | zero => exact hc 54 it hk
    | succ k => cases hk
  cases n with
  | zero => exact .zero
  | succ n =>
  have keep : ∀ {s'}, s'.dmem = s.dmem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) → Mid M m₀ kids lim G r w s' := fun e k => hs.regs e fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact k _ nofun nofun nofun
  refine .say (sys 0 none rfl).1 trivial a1 rfl h2.2 a2 a3 rfl a4 rfl (fun q' hq => ?_) fun a q' hq he => ?_
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    exact heard_ok h dead ha ⟨r, w, rfl, h2⟩ hk rfl rfl (keep b1 b3) b2
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    refine seg (fun _ _ => False) (fun n => ?_) fun _ _ _ _ h => h.elim
    refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 55 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 56 rfl) (fun _ => quit_ok still_quit h.ok.quit _ _) fun hj => ?_
    have hj : (!st.zf) = false := hj
    rw [hz, b2] at hj
    have : a.toNat = 1 := by simpa using hj
    rcases he with rfl | he
    · simp at this
    · have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      omega

theorem turns_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) (h2 : 2 ≤ r ∧ 2 ≤ w) :
    ∀ n kids lim s, kids ≤ lim → lim ≤ G → Mid M m₀ kids lim G r w s → Bossy M ops m₀ Rn n kids { pipe := some (r, w) } ⟨s, M.pc (c + 16), gs, rs, []⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro kids lim s hk hl hs
  have hc := h.crews.items
  have hM := h.ok
  have few := h.plan.few
  have eG : Glue.GROUPS = 254 := rfl
  have keep : ∀ {s s' : MachineData}, Mid M m₀ kids lim G r w s → s'.dmem = s.dmem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) → Mid M m₀ kids lim G r w s' := fun hs e k => hs.regs e fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact k _ nofun nofun nofun
  have back : ∀ {k j s'} (kids' lim' : Nat), k < n → kids' ≤ lim' → lim' ≤ G → (∀ n Q, (∀ s, Mid M m₀ kids' lim' G r w s → Q (c + 16) s) → (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf n j s') →
      Bossy M ops m₀ Rn k kids' { pipe := some (r, w) } ⟨s', M.pc j, gs, rs, []⟩ := fun kids' lim' hk h1 h2 run =>
    seg (fun j s => j = c + 16 ∧ Mid M m₀ kids' lim' G r w s) (fun n => run n _ fun _ h => ⟨rfl, h⟩) fun m hm _ s ⟨e, hs⟩ => e ▸ ih m (by omega) kids' lim' s h1 h2 hs
  refine seg (Turn M m₀ c kids lim G r w) (fun n => turn_run h hs) ?_
  rintro k hkn _ s ⟨hs, ⟨rfl, lt, a1⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4⟩⟩
  · have sys : M.Items (c + 21) [none] := fun k it hk => by
      cases k with
      | zero => exact hc 21 it hk
      | succ k => cases hk
    cases k with
    | zero => exact .zero
    | succ k =>
    refine .fork (sys 0 none rfl).1 trivial a1 rfl h2.1 h2.2 (by omega) (fun q' hq n => ?_) (fun a q' hq h0 he => ?_) fun a q' hq he => ?_
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      haveI : M.Away (Working M.img M.e (fun _ => True) (Share M.D.P ops m₀) w kids) := hM.away_call (R := (Working M.img M.e (fun _ => True) (Share M.D.P ops m₀) w kids).run) fun _ h => h.at_
      show (M.X (Working M.img M.e (fun _ => True) (Share M.D.P ops m₀) w kids) gs [] [] rfl).Sf n (c + 22) s'
      refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
      refine s_cmp (.inr rfl) (hc.to 22 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 23 rfl) (fun _ => ?_) fun hj => ?_
      · have hs' := hs'.regs (s' := { s' with status := st }) rfl fun _ _ => rfl
        exact kid_ok hM h.text h.guard h.works h.shell hs'.stand hs'.rbx hs'.other hs'.r12 (by omega) (planned_le h.plan (Nat.le_succ _) (by omega)) (planned_lt h.plan (by omega))
      · have hj : st.zf = false := hj
        rw [hz, b2] at hj
        simp at hj
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      have he : ¬ 2 ^ 64 - 4095 ≤ a.toNat := he
      refine back (kids + 1) lim (by omega) lt hl fun n Q hQ => ?_
      refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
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
      refine s_jmp (hc.to 29 rfl) (pt_ok (again_pc h) (hQ _ ?_))
      have e12 := hs'.r12
      refine ⟨(((hs'.stand.flags.put (by decide)).flags).put (by decide)).put (by decide), ?_, ?_, ?_, ?_, hs'.one, hs'.other⟩ <;>
        simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
      · exact hs'.rbx
      · omega
      · exact hs'.r14
      · exact hs'.r15
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      have ha := a.isLt
      refine back kids kids (by omega) (Nat.le_refl _) (by omega) fun n Q hQ => ?_
      refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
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
        refine s_jmp (hc.to 46 rfl) (pt_ok (again_pc h) (hQ _ ?_))
        have e12 := hs'.r12
        refine ⟨((hs'.stand.flags.put (by decide)).flags).put (by decide), ?_, ?_, ?_, ?_, hs'.one, hs'.other⟩ <;>
          simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
        · exact hs'.rbx
        · omega
        · omega
        · exact hs'.r15
      · have hj : (!st.cf) = false := hj
        rw [hcf] at hj
        simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_false', decide_eq_true_eq] at hj
        omega
  · have sys : M.Items (c + 37) [none] := fun k it hk => by
      cases k with
      | zero => exact hc 37 it hk
      | succ k => cases hk
    cases k with
    | zero => exact .zero
    | succ k =>
    have wd : ∀ {x : UInt64} {v : Nat}, x.toNat = v → v < 2 ^ 64 → x = UInt64.ofNat v := fun {x v} h hv => UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv])
    refine .wait (sys 0 none rfl).1 trivial a1 (wd a2 (by decide)) (wd a3 (by decide)) (wd a4 (by decide)) (wd a5 (by decide)) fun a q' hq => ?_
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    have hs' := keep hs b1 b3
    refine back kids lim (by omega) hk hl fun n Q hQ => ?_
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_big (hc.to 38 rfl) fun _ => ?_
    refine s_cmp (.inr rfl) (hc.to 39 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st _ _ => ?_
    refine s_jcc (hc.to 40 rfl) (fun _ => ?_) fun _ => ?_
    · refine s_mov (.inl rfl) (hc.to 43 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      exact s_jmp (hc.to 44 rfl) (pt_ok (again_pc h) (hQ _ (hs'.regs rfl (by rg))))
    · refine s_bin (hc.to 41 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
      exact s_jmp (hc.to 42 rfl) (pt_ok (again_pc h) (hQ _ (hs'.regs rfl (by rg))))
  · exact said_ok h dead ha h2 (Nat.le_trans hk hl) hs a1 a2 a3 a4

theorem crew_boss (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) (hs : Stand M M.Idle m₀ s)
    (rb : V s .rbx = 2 ^ 46) (r12 : V s .r12 = 0) (r14 : V s .r14 = G) (r15 : V s .r15 = G) (ra : V s .rax = 22) (rd : V s .rdi = 2 ^ 46) :
    Bossy M ops m₀ Rn n 0 {} ⟨s, M.pc (c + 7), gs, rs, []⟩ := by
  have hc := h.crews.items
  have hM := h.ok
  have sys : M.Items (c + 7) [none] := fun k it hk => by
    cases k with
    | zero => exact hc 7 it hk
    | succ k => cases hk
  cases n with
  | zero => exact .zero
  | succ n =>
  have hA : s.regs.rdi.toBitVec = AREA := BitVec.eq_of_toNat_eq (rd.trans (by decide))
  have qh := hM.high; have qr := hM.room; have qt := hM.text
  refine .pipe (sys 0 none rfl).1 trivial ra rfl ⟨fun i hi => ?_, fun i hi ⟨j, hj, e⟩ => ?_⟩ (fun bs q' hb hq => ?_) fun a bs q' hb hq he => ?_
  · rw [show (⟨s, M.pc (c + 7), gs, rs, []⟩ : Proc).data.regs.rdi.toBitVec = AREA from hA]; exact hs.far.1.2 i (by omega)
  · rw [show (⟨s, M.pc (c + 7), gs, rs, []⟩ : Proc).data.regs.rdi.toBitVec = AREA from hA] at e
    have h1 := congrArg BitVec.toNat e
    obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
    have hj : j < M.e.size := hj
    have q3 := hM.sp_nat; have q4 := hM.size
    have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
    rw [page_nat (by omega), h2] at h1
    omega
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    obtain ⟨hs', c0, c4⟩ := hs.page_write hM hb (b1.trans (by rw [← hA])) (b3 .rsp nofun nofun nofun)
    have l0 := c0.lt; have l4 := c4.lt
    refine seg (fun j s => j = c + 16 ∧ 2 ≤ Cpu.le (bs.take 4) ∧ 2 ≤ Cpu.le (bs.drop 4) ∧ Mid M m₀ 0 G G (Cpu.le (bs.take 4)) (Cpu.le (bs.drop 4)) s) (fun n => ?_)
      fun m _ _ s ⟨e, h1, h2, hs⟩ => e ▸ turns_ok h dead ha ⟨h1, h2⟩ m 0 G s (Nat.zero_le _) (Nat.le_refl _) hs
    have rb' := (b3 .rbx nofun nofun nofun).trans rb
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 8 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 9 rfl) (fun hj => ?_) fun _ => ?_
    · have hj : (!st.zf) = true := hj
      rw [hz, b2] at hj
      simp at hj
    refine s_mov (.inl rfl) (hc.to 10 rfl) (v := Cpu.le (bs.take 4)) (page_val rb' c0 rfl) (fun _ => ?_) (by show _ < 2 ^ 32; omega)
    refine s_cmp (.inr rfl) (hc.to 11 rfl) (reg_val _ .rax) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ hcf => ?_
    refine s_jcc (hc.to 12 rfl) (fun _ => quit_ok still_quit hM.quit _ _) fun hj => ?_
    have hj : st.cf = false := hj
    rw [hcf] at hj
    simp only [V_nat, ↓reduceIte, decide_eq_false_iff_not] at hj
    refine s_mov (.inl rfl) (hc.to 13 rfl) (v := Cpu.le (bs.drop 4)) (page_val (by simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact rb') c4 rfl) (fun _ => ?_) (by show _ < 2 ^ 32; omega)
    refine s_cmp (.inr rfl) (hc.to 14 rfl) (reg_val _ .rax) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ hcf => ?_
    refine s_jcc (hc.to 15 rfl) (fun _ => quit_ok still_quit hM.quit _ _) fun hj' => ?_
    have hj' : st.cf = false := hj'
    rw [hcf] at hj'
    simp only [V_nat, ↓reduceIte, decide_eq_false_iff_not] at hj'
    refine pt_ok (again_pc h) ⟨rfl, by omega, by omega, (((hs'.flags.put (by decide)).flags).put (by decide)).flags, ?_, ?_, ?_, ?_, c0, c4⟩ <;>
      simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
    · exact rb'
    · exact (b3 .r12 nofun nofun nofun).trans r12
    · exact (b3 .r14 nofun nofun nofun).trans r14
    · exact (b3 .r15 nofun nofun nofun).trans r15
  · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    obtain ⟨hs', -, -⟩ := hs.page_write hM hb (b1.trans (by rw [← hA])) (b3 .rsp nofun nofun nofun)
    have he : 2 ^ 64 - 4095 ≤ a.toNat := he
    refine seg (fun j s => j = c + 69 ∧ Stand M M.Idle m₀ s ∧ V s .r12 = 0 ∧ V s .r15 = G) (fun n => ?_)
      fun m _ _ s ⟨e, hs, h1, h2⟩ => e ▸ alone_ok h dead ha nofun (.inl rfl) (fun _ _ => rfl) hs (Nat.zero_le _) h1 h2
    refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 8 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 9 rfl) (fun _ => pt_ok (rest_pc h) ⟨rfl, hs'.flags, (b3 .r12 nofun nofun nofun).trans r12, (b3 .r15 nofun nofun nofun).trans r15⟩) fun hj => ?_
    have hj : (!st.zf) = false := hj
    rw [hz, b2] at hj
    have : a.toNat = 0 := by simpa using hj
    omega

end Soulgem.C
