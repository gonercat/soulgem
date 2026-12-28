import Soulgem.Image.Shell

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA)

variable {M : Im} {gs : List Range} {rs : List ReadEv}
variable {i j c : Nat} {m m₀ mg : Mem} {s s' : Cpu.State} {u u' : Cpu.Mem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn] {D : Nat → List ReadEv → Prop} {K : Nat → Heard → Proc → Prop}

theorem planned_le (h : Glue.Planned mg m₀ G) {i j : Nat} (hij : i ≤ j) (hj : j ≤ G) : rd m₀ .cu (16384 + i) ≤ rd m₀ .cu (16384 + j) := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h' : i = j + 1
    · rw [h']
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h.up j (by omega)))

theorem planned_lt (h : Glue.Planned mg m₀ G) {i : Nat} (hi : i ≤ G) : rd m₀ .cu (16384 + i) ≤ Glue.ROW := by
  have := planned_le h hi (Nat.le_refl G)
  have := h.row; have := h.high; omega

structure Crewed (M : Im) (S : ShellAt) (W : WorkAt) (ops : List Fn) (c back : Nat) (cover : FnI) (gs : List Range) : Prop where
  ok : M.Ok
  text : M.L.step .tx = 1
  guard : M.Guards gs
  works : M.Works W ops
  shell : M.Shell S W
  crews : M.Crews S c back cover

/-- The crew's numbers begin with `b`; the next one is `kids`, and all are below `lim`. `X`: the groups, or `GATHER`. -/
structure Mid (M : Im) (m : Mem) (b kids lim X r w : Nat) (s : Cpu.State) : Prop where
  stand : Stand M M.Idle m s
  rbx : V s .rbx = 2 ^ 46
  r12 : V s .r12 = kids
  r14 : V s .r14 = lim
  r15 : V s .r15 = X
  one : Has s.mem (AREA.plus 0) 4 r
  other : Has s.mem (AREA.plus 4) 4 w
  first : Has s.mem (AREA.plus 40) 8 b

variable {b kids lim top X r w back : Nat}

theorem Mid.regs (h : Mid M m b kids lim X r w s) (hm : s'.mem = s.mem) (e : ∀ r ∈ [Gpr.rsp, .rbx, .r12, .r14, .r15], V s' r = V s r) : Mid M m b kids lim X r w s' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  exact ⟨⟨e.1.trans h.stand.sp, hm ▸ h.stand.mem, hm ▸ h.stand.kn, hm ▸ h.stand.far⟩, e.2.1.trans h.rbx, e.2.2.1.trans h.r12, e.2.2.2.1.trans h.r14, e.2.2.2.2.trans h.r15,
    hm ▸ h.one, hm ▸ h.other, hm ▸ h.first⟩

/-- What a crew does with its workers from `lo` on, `kid`, and when all have said their byte, `go`: then `rax` is 1, or no worker lacked room. -/
structure Turns (M : Im) (S : ShellAt) (c : Nat) (gs : List Range) (D : Nat → List ReadEv → Prop) (K : Nat → Heard → Proc → Prop) (rs : List ReadEv) (m₀ : Mem) (b lo top X : Nat) : Prop where
  base : b ≤ lo
  few : top ≤ 126
  kid : ∀ n lim r w s, lo ≤ n → n < top → Mid M m₀ b n lim X r w s → Safe M.img M.e (Working M.img M.e D w n) ⟨{ s with pc := M.pc S.kid }, gs, [], []⟩
  go : ∀ kids g m s v, g.base = b → b ≤ kids → kids ≤ top → g.pipe = none ∧ X ≠ GATHER ∨ g.High → (∀ i, b ≤ i → i < kids → UInt8.ofNat i ∈ g.heard ∨ UInt8.ofNat (i + 128) ∈ g.heard) →
    v = 1 ∨ v = kids - b + 1 ∧ (∀ i, b ≤ i → i < kids → UInt8.ofNat i ∈ g.heard) → (∀ c, c ≠ .tx → m c = m₀ c) → Stand M M.Idle m s → V s .r12 = kids → V s .r15 = X → V s .rax = v →
    (∀ r w, g.pipe = some (r, w) → Has s.mem (AREA.plus 0) 4 r ∧ Has s.mem (AREA.plus 4) 4 w) → Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc (c + 72) }, gs, rs, []⟩

macro "rg" : tactic => `(tactic| (intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with h | h | h | h | h <;> subst h <;>
  simp only [V_flags, V_add, V_sub, V_nat, reduceCtorEq, ↓reduceIte]))

def Turn (M : Im) (m : Mem) (c b kids lim X r w x y : Nat) (j : Nat) (s : Cpu.State) : Prop :=
  Mid M m b kids lim X r w s ∧ V s .r13 = x ∧ ((j = c + 21 ∧ kids < lim ∧ V s .rax = 57) ∨
    (j = c + 37 ∧ x ≠ 0 ∧ V s .rbp = y ∧ V s .rax = 61 ∧ V s .rdi = 2 ^ 64 - 1 ∧ V s .rsi = 0 ∧ V s .rdx = 0 ∧ V s .r10 = 0) ∨
    (j = c + 54 ∧ V s .rax = 1 ∧ V s .rdi = w ∧ V s .rdx = 1 ∧ Cpu.Has s.mem (s.get .rsi) [UInt8.ofNat SELF]))

theorem turn_run (h : Crewed M S W ops c back cover gs) (hs : Mid M m b kids lim X r w s) {x y : Nat} (h13 : V s .r13 = x) (hbp : V s .rbp = y) :
    (M.X (Still rs (Pt M gs rs (Turn M m c b kids lim X r w x y))) gs rs [] ⟨rfl, rfl, nofun⟩).Sf (c + 16) s := by
  have hc := h.crews.items
  have hM := h.ok
  have wait : ∀ s, Mid M m b kids lim X r w s → V s .r13 = x → V s .rbp = y → (M.X (Still rs (Pt M gs rs (Turn M m c b kids lim X r w x y))) gs rs [] ⟨rfl, rfl, nofun⟩).Sf (c + 30) s := fun s hs h13 hbp => by
    refine s_cmp (.inr rfl) (hc.to 30 rfl) (reg_val _ .r13) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 31 rfl) (fun _ => ?_) fun hj => ?_
    · refine s_mov (.inl rfl) (hc.to 47 rfl) (v := SELF) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine say_ok hM (idle_paged hM) (i := c + 48) (v := SELF) (w := w) (hs.stand.flags.put (by decide)) (fun k it hk => ?_) ?_ ?_ (by decide) hs.other fun s' hs' a1 a2 a3 a4 kr kp => ?_
      · have hk' : k < 7 := by have := (List.getElem?_eq_some_iff.mp hk).1; simpa [sayItems] using this
        have := hc (48 + k) it (by
          rw [← hk]
          match k, hk' with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl)
        rwa [← Nat.add_assoc] at this
      · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact hs.rbx
      · simp only [V_nat, ↓reduceIte]; rfl
      · have e := fun r hr => kr r hr
        simp only [V_flags, V_nat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, reduceCtorEq, ↓reduceIte] at e
        exact pt_ok (hM.call_pc (hc.call 54 rfl)) ⟨⟨hs', e.1.trans hs.rbx, e.2.1.trans hs.r12, e.2.2.2.1.trans hs.r14, e.2.2.2.2.trans hs.r15, kp _ _ _ (by decide) (by decide) hs.one, kp _ _ _ (by decide) (by decide) hs.other, kp _ _ _ (by decide) (by decide) hs.first⟩, e.2.2.1.trans h13,
            .inr (.inr ⟨rfl, a1, a2, a3, a4⟩)⟩
    · have x0 : x ≠ 0 := by
        have hj : st.zf = false := hj
        rw [hz, h13] at hj; simpa using hj
      refine s_big (hc.to 32 rfl) fun _ => ?_
      refine s_mov (.inl rfl) (hc.to 33 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_mov (.inl rfl) (hc.to 34 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_mov (.inl rfl) (hc.to 35 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_mov (.inl rfl) (hc.to 36 rfl) (v := 61) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine pt_ok (hM.call_pc (hc.call 37 rfl)) ⟨hs.regs rfl (by rg), ?_, .inr (.inl ⟨rfl, x0, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
      all_goals simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
      · exact h13
      · exact hbp
  refine s_cmp (.inr rfl) (hc.to 16 rfl) (reg_val _ .r12) nofun (b := .r .r14) (reg_val _ .r14) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
  rw [hs.r12, hs.r14] at hcf
  refine s_jcc (hc.to 17 rfl) (fun _ => wait _ (hs.regs rfl fun _ _ => rfl) h13 hbp) fun hj => ?_
  have hj : (!st.cf) = false := hj
  have lt : kids < lim := by rw [hcf] at hj; simpa using hj
  refine s_cmp (.inr rfl) (hc.to 18 rfl) (reg_val _ .r13) nofun (b := .i LIVE) (v := LIVE) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
  refine s_jcc (hc.to 19 rfl) (fun _ => wait _ (hs.regs rfl fun _ _ => rfl) h13 hbp) fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 20 rfl) (v := 57) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine pt_ok (hM.call_pc (hc.call 21 rfl)) ⟨hs.regs rfl (by rg), ?_, .inl ⟨rfl, lt, ?_⟩⟩ <;> simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
  exact h13

/-- Is `rax` the number of a worker? -/
theorem seek_ok {E : X86.Ends} [M.Away E] {out : Bytes} {d : E.run ⟨rs, out, .killed⟩} (hc : M.Items c (S.crewItems c M.quit (M.L.pl .tx 0) back cover))
    (k : ∀ s' : Cpu.State, s'.mem = s.mem → (∀ r, r ≠ .rcx → r ≠ .rdx → V s' r = V s r) → (M.X E gs rs out d).Sf (c + 88) s' ∧ (M.X E gs rs out d).Sf (c + 90) s') : (M.X E gs rs out d).Sf (c + 81) s := by
  generalize hn : V s .r12 - V s .rcx = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
  refine s_cmp (.inr rfl) (hc.to 81 rfl) (reg_val _ .rcx) nofun (b := .r .r12) (reg_val _ .r12) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
  refine s_jcc (hc.to 82 rfl) (fun _ => And.right (k _ rfl fun _ _ _ => rfl)) fun hj => ?_
  have hj : (!st.cf) = false := hj
  have lt : V s .rcx < V s .r12 := by rw [hcf] at hj; simpa using hj
  have b := BitVec.isLt (s.get .r12)
  have b : V s .r12 < 2 ^ 64 := b
  refine s_peek (hc.to 83 rfl) fun _ _ => ?_
  refine s_cmp (.inr rfl) (hc.to 84 rfl) (reg_val _ .rdx) nofun (b := .r .rax) (reg_val _ .rax) (BitVec.isLt _) (BitVec.isLt _) fun _ _ _ => ?_
  refine s_jcc (hc.to 85 rfl) (fun _ => And.left (k _ rfl fun _ _ h => V_ne h)) fun _ => ?_
  refine s_bin (hc.to 86 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => s_jmp (hc.to 87 rfl) ?_
  refine ih _ ?_ (fun s' e h => k s' e fun r h1 h2 => (h r h1 h2).trans ((V_ne h1).trans (V_ne h2))) rfl
  simp only [V_flags, V_add, V_ne (show Gpr.r12 ≠ .rcx by decide), V_ne (show Gpr.r12 ≠ .rdx by decide), V_ne (show Gpr.rcx ≠ .rdx by decide), ↓reduceIte]
  omega

theorem still_quit {H : Proc → Prop} (x : Exit) (h : x ≠ .code 0) : (Still rs H).run ⟨rs, [], x⟩ := ⟨rfl, rfl, h⟩

theorem again_pc (h : Crewed M S W ops c back cover gs) : M.pc M.D.back ≠ M.pc (c + 16) :=
  h.ok.pc_ne (h.crews.items.to 16 rfl) fun _ _ => by simp [I.ins]

theorem cover_pc (h : Crewed M S W ops c back cover gs) : M.pc M.D.back ≠ M.pc (c + 65) :=
  h.ok.pc_ne (h.crews.items.to 65 rfl) fun _ _ => by simp [I.ins]

theorem rest_pc (h : Crewed M S W ops c back cover gs) : M.pc M.D.back ≠ M.pc (c + 72) :=
  h.ok.pc_ne (h.crews.items.to 72 rfl) fun _ _ => by simp [I.ins]

theorem rest_ok (h : Crewed M S W ops c back cover gs) (hp : Glue.Planned mg m₀ G) (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) {before l : List ReadEv}
    (em : ∀ c, c ≠ .tx → m c = m₀ c) (hs : Stand M M.Idle m s) (hk : kids ≤ G) (ra : V s .rax = kids + 1) (r15 : V s .r15 = G)
    (after : ∀ l' s' m', Did M.D.P ops m (upTo (rd m₀ .cu (16384 + kids)) (rd m₀ .cu (16384 + G) - rd m₀ .cu (16384 + kids))) l' m' → Stand M M.Idle m' s' →
      Safe M.img M.e Rn ⟨{ s' with pc := M.pc S.after }, gs, before ++ l ++ l', []⟩) :
    Safe M.img M.e Rn ⟨{ s with pc := M.pc (c + 72) }, gs, before ++ l, []⟩ := by
  have hM := h.ok
  have hc := h.crews.items
  have hS := h.shell
  have eG : Glue.GROUPS = 118 := rfl
  have eS : SELF = 255 := rfl
  have few := hp.few
  have cu : ∀ i, rd m .cu i = rd m₀ .cu i := fun i => by unfold rd; rw [em .cu nofun]
  have quit : ∀ rs x, x ≠ .code 0 → (Rn : X86.Ends).run ⟨rs, [], x⟩ := dead
  show (M.X Rn gs (before ++ l) [] (quit _ _ nofun)).Sf (c + 72) s
  have eX : GATHER = 65536 := rfl
  refine s_cmp (.inr rfl) (hc.to 72 rfl) (reg_val _ .r15) nofun (b := .i GATHER) (v := GATHER) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  refine s_jcc (hc.to 73 rfl) (fun hj => ?_) fun _ => ?_
  · have hj : st.zf = true := hj
    rw [hz, r15] at hj; simp only [decide_eq_true_eq] at hj; omega
  refine s_bin (hc.to 74 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_mov (.inr rfl) (hc.to 75 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_big (hc.to 76 rfl) fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 77 rfl) (v := SELF) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_jmp (hc.to 78 rfl) ?_
  refine head_ok (g := kids) (g' := G) (v := SELF) hM h.guard hS ((((hs.flags.put (by decide)).put (by decide)).put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ (by omega) (by omega) (quit _) fun s₁ hs₁ c16 c24 c32 _ => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]
  · simp only [V_nat, ↓reduceIte]; rfl
  · simp only [V_flags, V_sub, V_nat, reduceCtorEq, ↓reduceIte, ra]; omega
  · simp only [V_flags, V_sub, V_nat, reduceCtorEq, ↓reduceIte, r15]
  rw [cu] at c16 c24
  rw [← hS.spanj]
  have up := planned_le hp hk (Nat.le_refl G)
  refine Eq.mp (by rw [List.append_nil]) (span_ok (E := Rn) (base := before ++ l) hM h.text h.guard h.works (hS.spanj ▸ hS.span) (hS.take.trans hS.spanj.symm) quit (planned_lt hp (Nat.le_refl G)) (pg := s₁.mem)
    (fun rs s m hs hf => ?_) (fun l s m _ hd hs hf rb => ?_) up _ 0 [] m s₁ rfl (by omega) .nil hs₁ (fun _ _ _ _ _ h => h) c16 c24)
  · have hc := hS.no
    rw [← hS.noj]
    refine s_mov (.inr rfl) (hc.to 0 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
    refine s_big (hc.to 1 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 2 rfl) (v := SELF) (page_val (by simp only [V_nat, ↓reduceIte]) (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by decide)
    refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rdi) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
    refine s_jcc (hc.to 4 rfl) (fun _ => ?_) fun _ => ?_
    · refine s_cmp (.inr rfl) (hc.to 9 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 10 rfl) (fun _ => exit_ok (E := Rn) hS.two (by decide) nofun (dead _ _ nofun) _) fun hj => ?_
      have hj : st.zf = false := hj
      rw [hz] at hj
      simp only [V_flags, V_nat, ↓reduceIte] at hj
      exact absurd hj (by decide)
    · refine s_cmp (.inr rfl) (hc.to 5 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 6 rfl) (fun _ => exit_ok (E := Rn) hS.one (by decide) nofun (dead _ _ nofun) _) fun hj => ?_
      have hj : st.zf = false := hj
      rw [hz] at hj
      simp only [V_flags, V_nat, ↓reduceIte] at hj
      exact absurd hj (by decide)
  · have hc := hS.fin
    refine s_mov (.inr rfl) (hc.to 0 rfl) (v := SELF) (page_val rb (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by decide)
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun _ => after l _ m hd ((hs.put (by decide)).flags)) fun hj => ?_
    have hj : st.zf = false := hj
    rw [hz] at hj
    simp only [V_nat, ↓reduceIte] at hj
    exact absurd hj (by decide)

end Soulgem.C
