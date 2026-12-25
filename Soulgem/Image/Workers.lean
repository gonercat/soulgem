import Soulgem.Image.Shell

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA)

variable {M : Im} {gs : List Range} {rs : List ReadEv}
variable {n i j c : Nat} {m m₀ mg : Mem} {s s' : MachineData} {u u' : DataMem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {T : Region} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn]

theorem planned_le (h : Glue.Planned mg m₀ G) {i j : Nat} (hij : i ≤ j) (hj : j ≤ G) : rd m₀ .cu (1024 + i) ≤ rd m₀ .cu (1024 + j) := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h' : i = j + 1
    · rw [h']
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h.up j (by omega)))

theorem planned_lt (h : Glue.Planned mg m₀ G) {i : Nat} (hi : i ≤ G) : rd m₀ .cu (1024 + i) ≤ Glue.ROW := by
  have := planned_le h hi (Nat.le_refl G)
  have := h.row; have := h.high; omega

structure Crewed (M : Im) (S : ShellAt) (W : WorkAt) (ops : List Fn) (T : Region) (c : Nat) (cover : FnI) (gs : List Range) (mg m₀ : Mem) (G : Nat) : Prop where
  ok : M.Ok
  text : M.L.step .tx = 1
  guard : M.Guards gs
  works : M.Works W ops T
  shell : M.Shell S W
  crews : M.Crews S c cover
  plan : Glue.Planned mg m₀ G

/-- `kids` workers were started, at most `lim` will be. -/
structure Mid (M : Im) (m : Mem) (kids lim G r w : Nat) (s : MachineData) : Prop where
  stand : Stand M M.Idle m s
  rbx : V s .rbx = 2 ^ 46
  r12 : V s .r12 = kids
  r14 : V s .r14 = lim
  r15 : V s .r15 = G
  one : Has s.dmem (AREA.plus 0) 4 r
  other : Has s.dmem (AREA.plus 4) 4 w

variable {kids lim r w : Nat}

theorem Mid.regs (h : Mid M m kids lim G r w s) (hm : s'.dmem = s.dmem) (e : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r14, .r15], V s' r = V s r) : Mid M m kids lim G r w s' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  exact ⟨⟨e.1.trans h.stand.sp, hm ▸ h.stand.mem, hm ▸ h.stand.kn, hm ▸ h.stand.far⟩, e.2.1.trans h.rbx, e.2.2.1.trans h.r12, e.2.2.2.1.trans h.r14, e.2.2.2.2.trans h.r15,
    hm ▸ h.one, hm ▸ h.other⟩

macro "rg" : tactic => `(tactic| (intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with h | h | h | h | h <;> subst h <;>
  simp only [V_flags, V_add, V_sub, V_nat, reduceCtorEq, ↓reduceIte]))

def Turn (M : Im) (m : Mem) (c kids lim G r w : Nat) (j : Nat) (s : MachineData) : Prop :=
  Mid M m kids lim G r w s ∧ ((j = c + 21 ∧ kids < lim ∧ V s .rax = 57) ∨
    (j = c + 37 ∧ V s .rax = 61 ∧ V s .rdi = 2 ^ 64 - 1 ∧ V s .rsi = 0 ∧ V s .rdx = 0 ∧ V s .r10 = 0) ∨
    (j = c + 54 ∧ V s .rax = 1 ∧ V s .rdi = w ∧ V s .rdx = 1 ∧ s.dmem.loadBytes s.regs.rsi.toBitVec 1 = some [UInt8.ofNat SELF]))

theorem turn_run (h : Crewed M S W ops T c cover gs mg m₀ G) (hs : Mid M m kids lim G r w s) :
    (M.X (Still rs (Pt M gs rs (Turn M m c kids lim G r w))) gs rs [] ⟨rfl, rfl, nofun⟩).Sf n (c + 16) s := by
  have hc := h.crews.items
  have hM := h.ok
  have wait : ∀ n s, Mid M m kids lim G r w s → (M.X (Still rs (Pt M gs rs (Turn M m c kids lim G r w))) gs rs [] ⟨rfl, rfl, nofun⟩).Sf n (c + 30) s := fun n s hs => by
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 30 rfl) (reg_val _ .r13) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
    refine s_jcc (hc.to 31 rfl) (fun _ => ?_) fun _ => ?_
    · refine Ctx.Sf.mono (n := n + 5 + 1) ?_ (by omega)
      refine s_mov (.inl rfl) (hc.to 47 rfl) (v := SELF) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine say_ok hM (idle_paged hM) (i := c + 48) (v := SELF) (w := w) (hs.stand.flags.put (by decide)) (fun k it hk => ?_) ?_ ?_ (by decide) hs.other fun s' hs' a1 a2 a3 a4 kr kp => ?_
      · have hk' : k < 7 := by have := (List.getElem?_eq_some_iff.mp hk).1; simpa [sayItems] using this
        have := hc (48 + k) it (by
          unfold ShellAt.crewItems
          rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa [sayItems] using hk')]
          simpa using hk)
        rwa [← Nat.add_assoc] at this
      · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact hs.rbx
      · simp only [V_nat, ↓reduceIte]; rfl
      · have e := fun r hr => kr r hr
        simp only [V_flags, V_nat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, reduceCtorEq, ↓reduceIte] at e
        exact pt_ok (hM.call_pc fun k it hk => by
          cases k with
          | zero => exact hc 54 it hk
          | succ k => cases hk) ⟨⟨hs', e.1.trans hs.rbx, e.2.1.trans hs.r12, e.2.2.2.1.trans hs.r14, e.2.2.2.2.trans hs.r15, kp _ _ _ (by decide) hs.one, kp _ _ _ (by decide) hs.other⟩,
            .inr (.inr ⟨rfl, a1, a2, a3, a4⟩)⟩
    · refine s_big (hc.to 32 rfl) fun _ => ?_
      refine s_mov (.inl rfl) (hc.to 33 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_mov (.inl rfl) (hc.to 34 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_mov (.inl rfl) (hc.to 35 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_mov (.inl rfl) (hc.to 36 rfl) (v := 61) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine pt_ok (hM.call_pc fun k it hk => ?_) ⟨hs.regs rfl (by rg), .inr (.inl ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩)⟩
      · cases k with
        | zero => exact hc 37 it hk
        | succ k => cases hk
      all_goals simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine s_cmp (.inr rfl) (hc.to 16 rfl) (reg_val _ .r12) nofun (b := .r .r14) (reg_val _ .r14) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
  rw [hs.r12, hs.r14] at hcf
  refine s_jcc (hc.to 17 rfl) (fun _ => wait _ _ (hs.regs rfl fun _ _ => rfl)) fun hj => ?_
  have hj : (!st.cf) = false := hj
  have lt : kids < lim := by rw [hcf] at hj; simpa using hj
  refine s_cmp (.inr rfl) (hc.to 18 rfl) (reg_val _ .r13) nofun (b := .i LIVE) (v := LIVE) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
  refine s_jcc (hc.to 19 rfl) (fun _ => wait _ _ (hs.regs rfl fun _ _ => rfl)) fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 20 rfl) (v := 57) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine pt_ok (hM.call_pc fun k it hk => ?_) ⟨hs.regs rfl (by rg), .inl ⟨rfl, lt, ?_⟩⟩
  · cases k with
    | zero => exact hc 21 it hk
    | succ k => cases hk
  · simp only [V_nat, ↓reduceIte]

theorem still_quit {H : Proc → Prop} (x : Exit) (h : x = .killed ∨ x = .code 2) : (Still rs H).run ⟨rs, [], x⟩ := ⟨rfl, rfl, by rcases h with rfl | rfl <;> nofun⟩

theorem again_pc (h : Crewed M S W ops T c cover gs mg m₀ G) : M.pc M.D.back ≠ M.pc (c + 16) :=
  h.ok.pc_ne (h.crews.items.to 16 rfl) fun _ _ _ _ => by simp [I.dec, ins]

theorem rest_pc (h : Crewed M S W ops T c cover gs mg m₀ G) : M.pc M.D.back ≠ M.pc (c + 69) :=
  h.ok.pc_ne (h.crews.items.to 69 rfl) fun _ _ _ _ => by simp [I.dec, ins]

theorem rest_ok (h : Crewed M S W ops T c cover gs mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) {before l : List ReadEv}
    (em : ∀ c, c ≠ .tx → m c = m₀ c) (hs : Stand M M.Idle m s) (hk : kids ≤ G) (r12 : V s .r12 = kids) (r15 : V s .r15 = G)
    (after : ∀ n l' s' m', Did M.D.P ops m (upTo (rd m₀ .cu (1024 + kids)) (rd m₀ .cu (1024 + G) - rd m₀ .cu (1024 + kids))) l' m' → Stand M M.Idle m' s' →
      Safe M.img M.e (fun _ => True) Rn n ⟨s', M.pc S.after, gs, before ++ l ++ l', []⟩) :
    Safe M.img M.e (fun _ => True) Rn n ⟨s, M.pc (c + 69), gs, before ++ l, []⟩ := by
  have hM := h.ok
  have hc := h.crews.items
  have hS := h.shell
  have eG : Glue.GROUPS = 254 := rfl
  have eS : SELF = 255 := rfl
  have few := h.plan.few
  have cu : ∀ i, rd m .cu i = rd m₀ .cu i := fun i => by unfold rd; rw [em .cu nofun]
  have quit : ∀ rs x, x = .killed ∨ x = .code 2 → (Rn : X86.Ends).run ⟨rs, [], x⟩ := fun rs x hx => dead rs x (by rcases hx with rfl | rfl <;> nofun)
  show (M.X Rn gs (before ++ l) [] (quit _ _ (.inl rfl))).Sf n (c + 69) s
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1) ?_ (by omega)
  refine s_big (hc.to 69 rfl) fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 70 rfl) (v := SELF) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_jmp (hc.to 71 rfl) ?_
  refine head_ok (g := kids) (g' := G) (v := SELF) hM h.guard hS ((hs.put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ (by omega) (by omega) (quit _) fun s₁ hs₁ c16 c24 c32 _ => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]
  · simp only [V_nat, ↓reduceIte]; rfl
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, r12]
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, r15]
  rw [cu] at c16 c24
  rw [← hS.spanj]
  have up := planned_le h.plan hk (Nat.le_refl G)
  refine Eq.mp (by rw [List.append_nil]) (span_ok (E := Rn) (base := before ++ l) hM h.text h.guard h.works (hS.spanj ▸ hS.span) (hS.take.trans hS.spanj.symm) quit (planned_lt h.plan (Nat.le_refl G)) (pg := s₁.dmem)
    (fun n rs s m hs hf => ?_) (fun n l s m _ hd hs hf rb => ?_) up n 0 [] m s₁ (by omega) .nil hs₁ (fun _ _ _ _ _ h => h) c16 c24)
  · have hc := hS.no
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_big (hc.to 0 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 1 rfl) (v := SELF) (page_val (by simp only [V_nat, ↓reduceIte]) (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by decide)
    refine s_cmp (.inr rfl) (hc.to 2 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 3 rfl) (fun _ => exit_ok (E := Rn) hS.one (by decide) nofun (dead _ _ nofun) _ _) fun hj => ?_
    have hj : st.zf = false := hj
    rw [hz] at hj
    simp only [V_nat, ↓reduceIte] at hj
    exact absurd hj (by decide)
  · have hc := hS.fin
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1) ?_ (by omega)
    refine s_mov (.inr rfl) (hc.to 0 rfl) (v := SELF) (page_val rb (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by decide)
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun _ => after _ l _ m hd ((hs.put (by decide)).flags)) fun hj => ?_
    have hj : st.zf = false := hj
    rw [hz] at hj
    simp only [V_nat, ↓reduceIte] at hj
    exact absurd hj (by decide)

end Soulgem.C
