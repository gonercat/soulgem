import Soulgem.Image.Workers

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA area_nat)

variable {M : Im} {gs : List Range} {rs : List ReadEv}
variable {n i j c : Nat} {m m₀ mg : Mem} {s s' : Cpu.State} {u u' : Cpu.Mem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {T : Region} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn] {kids lim r w : Nat}

def After (M : Im) (S : ShellAt) (ops : List Fn) (gs : List Range) (rs : List ReadEv) (m₀ : Mem) (G : Nat) (Rn : Run → Prop) : Prop :=
  ∀ kids ≤ G, ∀ m l, (∀ c, c ≠ .tx → m c = m₀ c) → Parts (Share M.D.P ops m₀) kids l →
    ∀ n l' s' m', Did M.D.P ops m (upTo (rd m₀ .cu (16384 + kids)) (rd m₀ .cu (16384 + G) - rd m₀ .cu (16384 + kids))) l' m' → Stand M M.Idle m' s' →
      Safe M.img M.e Rn n ⟨{ s' with pc := M.pc S.after }, gs, rs ++ l ++ l', []⟩

abbrev Bossy (M : Im) (ops : List Fn) (m₀ : Mem) (Rn : Run → Prop) (rs : List ReadEv) := Boss M.img M.e Rn (Share M.D.P ops m₀) rs

theorem alone_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) {g : Heard}
    (h1 : ∀ i < kids, UInt8.ofNat i ∈ g.heard) (h2 : g.pipe = none ∨ g.High) (em : ∀ c, c ≠ .tx → m c = m₀ c) (hs : Stand M M.Idle m s) (hk : kids ≤ G)
    (r12 : V s .r12 = kids) (r15 : V s .r15 = G) : Bossy M ops m₀ Rn rs n kids g ⟨{ s with pc := M.pc (c + 69) }, gs, rs, []⟩ := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨⟨rfl, rfl, nofun⟩, .inl ⟨h1, h2, fun l hl => rest_ok h dead em hs hk r12 r15 (ha kids hk m l em hl)⟩⟩

theorem heard_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (ha : After M S ops gs rs m₀ G Rn) {g : Heard}
    (h2 : g.High) (hk : kids ≤ G) (hf : g.pipe = some (r, w)) (hsaid : g.said = 1) (hs : Mid M m₀ kids lim G r w s) (ra : V s .rax = 1) :
    Bossy M ops m₀ Rn rs n kids g ⟨{ s with pc := M.pc (c + 55) }, gs, rs, []⟩ := by
  have hc := h.crews.items
  have hM := h.ok
  have hS := h.shell
  have eG : Glue.GROUPS = 254 := rfl
  have few := h.plan.few
  have r4 := hs.one.1
  have sys : M.Items (c + 61) [none] := hc.call 61 rfl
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
    refine call_boss sys fun m _ => ?_
    obtain ⟨t1, t2⟩ := text_ok (p := 0) (w := 256) hM h.text hs.mem (by decide) a4 a3
    have a4' : (s.get .rdx).toNat = 256 := a4
    refine .hear a1 hf a2 hsaid t1 (fun got rest q' hl hq => ?_) fun u a q' hq he => ?_
    · have hl : got.length + rest.length ≤ 256 := a4' ▸ hl
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have t3 := t2 (got ++ rest) (by rw [List.length_append]; exact hl)
      have hs' := hs.beside hM (idle_clear hM) (s' := s') (b1 ▸ t3.1) (fun a ha => (congrFun b1 a).trans (t3.2 a ha)) (b3 _ nofun nofun nofun)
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
    (a4 : Cpu.Has s.mem (s.get .rsi) [UInt8.ofNat SELF]) : Bossy M ops m₀ Rn rs n kids { pipe := some (r, w) } ⟨{ s with pc := M.pc (c + 54) }, gs, rs, []⟩ := by
  have hc := h.crews.items
  have sys : M.Items (c + 54) [none] := hc.call 54 rfl
  refine call_boss sys fun n _ => ?_
  have keep : ∀ {s'}, s'.mem = s.mem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) → Mid M m₀ kids lim G r w s' := fun e k => hs.regs e fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact k _ nofun nofun nofun
  refine .say a1 rfl h2.2 a2 a3 rfl a4 rfl (fun q' hq => ?_) fun a q' hq he => ?_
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
    ∀ n kids lim s, kids ≤ lim → lim ≤ G → Mid M m₀ kids lim G r w s → Bossy M ops m₀ Rn rs n kids { pipe := some (r, w) } ⟨{ s with pc := M.pc (c + 16) }, gs, rs, []⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro kids lim s hk hl hs
  have hc := h.crews.items
  have hM := h.ok
  have few := h.plan.few
  have eG : Glue.GROUPS = 254 := rfl
  have keep : ∀ {s s' : Cpu.State}, Mid M m₀ kids lim G r w s → s'.mem = s.mem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) → Mid M m₀ kids lim G r w s' := fun hs e k => hs.regs e fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact k _ nofun nofun nofun
  have back : ∀ {k j s'} (kids' lim' : Nat), k < n → kids' ≤ lim' → lim' ≤ G → (∀ n Q, (∀ s, Mid M m₀ kids' lim' G r w s → Q (c + 16) s) → (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf n j s') →
      Bossy M ops m₀ Rn rs k kids' { pipe := some (r, w) } ⟨{ s' with pc := M.pc j }, gs, rs, []⟩ := fun kids' lim' hk h1 h2 run =>
    seg (fun j s => j = c + 16 ∧ Mid M m₀ kids' lim' G r w s) (fun n => run n _ fun _ h => ⟨rfl, h⟩) fun m hm _ s ⟨e, hs⟩ => e ▸ ih m (by omega) kids' lim' s h1 h2 hs
  refine seg (Turn M m₀ c kids lim G r w) (fun n => turn_run h hs) ?_
  rintro k hkn _ s ⟨hs, ⟨rfl, lt, a1⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4⟩⟩
  · have sys : M.Items (c + 21) [none] := hc.call 21 rfl
    refine call_boss sys fun k _ => ?_
    refine .fork a1 rfl h2.1 h2.2 (by omega) (fun q' hq n => ?_) (fun a q' hq h0 he => ?_) fun a q' hq he => ?_
    · obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
      have hs' := keep hs b1 b3
      haveI : M.Away (Working M.img M.e (Share M.D.P ops m₀) w kids) := hM.away_call (R := (Working M.img M.e (Share M.D.P ops m₀) w kids).run) fun _ h => h.at_
      show (M.X (Working M.img M.e (Share M.D.P ops m₀) w kids) gs [] [] rfl).Sf n (c + 22) s'
      refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
      refine s_cmp (.inr rfl) (hc.to 22 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 23 rfl) (fun _ => ?_) fun hj => ?_
      · have hs' := hs'.regs (s' := { s' with flags := st }) rfl fun _ _ => rfl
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
  · have sys : M.Items (c + 37) [none] := hc.call 37 rfl
    refine call_boss sys fun k _ => ?_
    refine .wait a1 (BitVec.eq_of_toNat_eq a2) (BitVec.eq_of_toNat_eq a3) (BitVec.eq_of_toNat_eq a4) (BitVec.eq_of_toNat_eq a5) fun a q' hq => ?_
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
    Bossy M ops m₀ Rn rs n 0 {} ⟨{ s with pc := M.pc (c + 7) }, gs, rs, []⟩ := by
  have hc := h.crews.items
  have hM := h.ok
  have sys : M.Items (c + 7) [none] := hc.call 7 rfl
  refine call_boss sys fun n _ => ?_
  have hA : s.get .rdi = AREA := BitVec.eq_of_toNat_eq (rd.trans (by decide))
  have qh := hM.high; have qr := hM.room; have qt := hM.text
  refine .pipe rfl ra rfl ⟨fun i hi => ?_, fun i hi ⟨j, hj, e⟩ => ?_⟩ (fun bs q' hb hq => ?_) fun a bs q' hb hq he => ?_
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
    obtain ⟨hs', c0, c4⟩ := hs.page_write hM hb (b1.trans (congrArg (Cpu.fill s.mem · bs) hA)) (b3 .rsp nofun nofun nofun)
    have l0 := c0.1; have l4 := c4.1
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
    obtain ⟨hs', -, -⟩ := hs.page_write hM hb (b1.trans (congrArg (Cpu.fill s.mem · bs) hA)) (b3 .rsp nofun nofun nofun)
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
