import Soulgem.Compiler.Step
import Soulgem.Compiler.Ev

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {m : Mem} {ls : Nat → Loc} {s : MachineData} {D : Prg} {N : Nat} {st st' : St}

def Go (G : Glob) (A : Act) (N : Nat) (l : List St) (m : Mem) (ls : Nat → Loc) : Prop :=
  ∀ st ∈ l, ∀ s, Rel G A st.dep st.fs m ls s → Owe G N st s

theorem gain_ok {c : Cnd} {b : Bool} {v : Nat} (h : c.holds m (ls v) ↔ b = true) : ∀ f ∈ gain v c b, f.Ok A m ls s := by
  intro f hf
  unfold gain at hf
  split at hf
  · cases List.mem_singleton.mp hf; exact (h.mpr rfl).symm
  · cases List.mem_singleton.mp hf
    exact fun e => absurd (h.mp e) (by decide)
  · cases List.mem_singleton.mp hf
    refine Nat.lt_of_lt_of_le (h.mpr rfl) ?_
    show Exp.eval m (ls v) (.lit _) ≤ 2 ^ _
    unfold Exp.eval
    split
    · next e => exact Nat.le_of_eq e
    · exact Nat.le_of_lt Nat.lt_log2_self
  · cases hf

theorem leaves_ok {c : Cnd} {d b : Bool} {cc : CC} {f : StatusFlags} {l : Loc} {x y : Nat} (h : leaves c d cc = some b)
    (hz : f.zf = decide (x = y)) (hc : (∃ a b, c = .lt a b) → f.cf = decide (x < y))
    (hxy : ∀ a b, c = .eq a b ∨ c = .lt a b → if d then x = a.eval m l ∧ y = b.eval m l else x = b.eval m l ∧ y = a.eval m l) :
    c.holds m l ↔ cc.code.interp f = b := by
  unfold leaves at h
  split at h <;> split at h <;> try cases h
  all_goals try split at h
  all_goals try cases h
  all_goals
    have hxy := hxy _ _ (by first | exact .inl rfl | exact .inr rfl)
    try have hc := hc ⟨_, _, rfl⟩
    try cases d
    all_goals simp only [Bool.false_eq_true, ite_true, ite_false] at hxy
    all_goals try contradiction
    all_goals
      obtain ⟨rfl, rfl⟩ := hxy
      simp only [Cnd.holds, CC.code, CondCode.interp, hz, hc]
      simp <;> omega

theorem go_ok (hD : D.Ok G) {c : Cnd} {cc : CC} {t v : Nat} {b : Bool} (hj : D.code (st.i + 1) = some (.jcc cc t))
    (hl : c.holds m (ls v) ↔ cc.code.interp s.status = b) (hr : Rel G A st.dep st.fs m ls s)
    (ky : c.holds m (ls v) → Go G A N (Two.of b ⟨t, true, st.dep, (gain v c b).appK st.fs⟩ ⟨st.i + 2, true, st.dep, (gain v c (!b)).appK st.fs⟩).1 m ls)
    (kn : ¬ c.holds m (ls v) → Go G A N (Two.of b ⟨t, true, st.dep, (gain v c b).appK st.fs⟩ ⟨st.i + 2, true, st.dep, (gain v c (!b)).appK st.fs⟩).2 m ls) :
    G.X.Sf (N + 1) (st.i + 1) s := by
  refine s_jcc (hD.code _ _ hj) (fun h => ?_) fun h => ?_ <;> rw [h] at hl
  · have hr' := hr.more (gain_ok (A := A) (s := s) (b := b) (by rw [hl]; exact eq_comm))
    cases b with
    | true => exact (ky (hl.mpr rfl) _ (.head _) _ hr').sf rfl
    | false => exact (kn (fun e => by cases hl.mp e) _ (.head _) _ hr').sf rfl
  · have hr' := hr.more (gain_ok (A := A) (s := s) (b := !b) (by rw [hl]; cases b <;> decide))
    cases b with
    | true => exact (kn (fun e => by cases hl.mp e) _ (.head _) _ hr').sf rfl
    | false => exact (ky (hl.mpr rfl) _ (.head _) _ hr').sf rfl

variable (hG : G.Ok) (hA : A.Ok G)
include hG hA

omit hA in
theorem land_ok (hD : D.Ok G) (h : Owe G N (st.land D.code) s) : Owe G N st s := by
  unfold St.land at h
  split at h
  · next t hc => exact .of (s_jmp (hD.code _ _ hc) (h.sf rfl))
  · exact h

omit hA in
theorem Go.land (hD : D.Ok G) {l : List St} (h : Go G A N (l.map (St.land D.code)) m ls) : Go G A N l m ls := fun st hst s hr =>
  land_ok hG hD (h _ (List.mem_map_of_mem hst) s (by unfold St.land; split <;> exact hr))

theorem stp_ok (hD : D.Ok G) {hs : List Val} (h : stp D.L D.code hs st = some st') (hr : Rel G A st.dep st.fs m ls s)
    (k : ∀ s', Rel G A st'.dep st'.fs m ls s' → Owe G N st' s') : Owe G N st s := by
  obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact step_ok hG hA hD h1 hr (Go.land hG hD (l := [t]) (fun st hst => by cases List.mem_singleton.mp hst; exact k) t (.head _))

theorem stps_ok (hD : D.Ok G) {l : List (List Val)} {st : St} {s : MachineData} (h : stps D.L D.code l st = some st')
    (hr : Rel G A st.dep st.fs m ls s) (k : ∀ s', Rel G A st'.dep st'.fs m ls s' → Owe G N st' s') : Owe G N st s := by
  induction l generalizing st s with
  | nil => cases h; exact k s hr
  | cons a l ih =>
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact stp_ok hG hA hD h1 hr fun s' hr' => ih h2 hr'

theorem branch_ok (hD : D.Ok G) {v : Nat} {c : Cnd} {r : Two} (h : branch D.L D.code v c st = some r)
    (hr : Rel G A st.dep st.fs m ls s) (ky : c.holds m (ls v) → Go G A N r.1 m ls)
    (kn : ¬ c.holds m (ls v) → Go G A N r.2 m ls) : Owe G N st s := by
  have hlt := r0_lt hG hA
  unfold branch at h
  split at h
  · next cc t hj =>
    simp only at h
    split at h
    · next w p q a b hc hab =>
      split at h
      · cases h
      · next hi =>
        rw [not_or, Classical.not_not] at hi
        obtain ⟨hi, hw⟩ := hi
        have hi : ∀ n, p ≠ .i n := fun n e => hi (by rw [e]; rfl)
        have hc' : ∀ a' b', c = .eq a' b' ∨ c = .lt a' b' → a' = a ∧ b' = b := by
          rintro a' b' (rfl | rfl) <;> cases hab <;> exact ⟨rfl, rfl⟩
        have fin : ∀ {x y : Nat} {d : Bool}, p.val w s x ∧ x < 2 ^ w.bits → q.val w s y ∧ y < 2 ^ w.bits →
            (if d then x = a.eval m (ls v) ∧ y = b.eval m (ls v) else x = b.eval m (ls v) ∧ y = a.eval m (ls v)) →
            ((leaves c d cc).map fun b => Two.of b ⟨t, true, st.dep, (gain v c b).appK st.fs⟩
              ⟨st.i + 2, true, st.dep, (gain v c (!b)).appK st.fs⟩) = some r → Owe G N st s := by
          intro x y d hx hy hd h
          obtain ⟨b, hl, rfl⟩ := Option.map_eq_some_iff.mp h
          refine .of (Ctx.Sf.mono (n := N + 1 + 1) (s_cmp hw (hD.code _ _ hc) hx.1 hi hy.1 hx.2 hy.2 fun f h1 h2 => ?_) (by omega))
          refine go_ok hD hj (leaves_ok hl h1 (fun _ => h2) fun a' b' h => ?_) hr.flags ky kn
          obtain ⟨rfl, rfl⟩ := hc' a' b' h; exact hd
        rw [hD.L] at h
        split at h
        · next ho => rw [Bool.and_eq_true] at ho; exact fin (d := true) (opH_ok hw hlt ho.1 hr) (opH_ok hw hlt ho.2 hr) ⟨rfl, rfl⟩ h
        · split at h
          · next ho => rw [Bool.and_eq_true] at ho; exact fin (d := false) (opH_ok hw hlt ho.1 hr) (opH_ok hw hlt ho.2 hr) ⟨rfl, rfl⟩ h
          · cases h
    · next p q a b hc hab =>
      split at h
      · next ho =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at ho
        obtain ⟨rfl, ho⟩ := ho
        split at h
        · next a' b' =>
          cases hab
          obtain ⟨b, hl, rfl⟩ := Option.map_eq_some_iff.mp h
          have key : ∃ y, q.val .W64 s y ∧ (s.regs.get64 p &&& .ofNat 64 y = 0 ↔ a.eval m (ls v) = 0) := by
            unfold testH at ho
            rw [Bool.or_eq_true] at ho
            rcases ho with ho | ho
            · rw [Bool.and_eq_true, decide_eq_true_eq] at ho
              obtain ⟨rfl, ho⟩ := ho
              have ho : V s p = _ := has_ok ho hr.fs
              refine ⟨V s p, Nat.mod_eq_of_lt (V_lt p), ?_⟩
              rw [ofV, BitVec.and_self, ← show V s p = a.eval m (ls v) from ho, ← BitVec.toNat_inj]; rfl
            · split at ho
              · next k x =>
                rw [Bool.and_eq_true, Bool.and_eq_true] at ho
                obtain ⟨⟨-, h1⟩, h2⟩ := ho
                have h1 : V s p = _ := has_ok h1 hr.fs
                rw [hD.L] at h2
                obtain ⟨h2, h3⟩ := opH_ok (.inr rfl) hlt h2 hr
                refine ⟨_, h2, ?_⟩
                rw [← BitVec.toNat_inj, BitVec.toNat_and, num h3]
                change V s p &&& _ = 0 ↔ _
                rw [h1]
                exact iff_of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod _ _))
              · cases ho
          obtain ⟨y, hy, hk⟩ := key
          refine .of (Ctx.Sf.mono (n := N + 1 + 1) (s_test (hD.code _ _ hc) hy fun f h1 => ?_) (by omega))
          refine go_ok hD hj (leaves_ok (x := a.eval m (ls v)) (y := 0) hl (h1.trans (decide_eq_decide.mpr hk)) (fun h => ?_) fun a' b' h => ?_)
            hr.flags ky kn
          · obtain ⟨_, _, h⟩ := h; cases h
          · rcases h with h | h <;> cases h
            exact ⟨rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

omit hG hA in
theorem cst_ok {v n : Nat} {e : Exp} (h : cst st.fs v e = some n) (H : ∀ f ∈ st.fs, f.Ok A m ls s) : e.eval m (ls v) = n := by
  unfold cst at h
  split at h
  · cases h; rfl
  · obtain ⟨f, hf, h⟩ := List.exists_of_findK h
    split at h
    · split at h
      · next hh => cases h; obtain ⟨rfl, rfl⟩ := hh; exact (H _ hf).symm
      · cases h
    · cases h

omit hG hA in
theorem St.le_ok {a b : St} (h : a.le b = true) (hr : Rel G A a.dep a.fs m ls s) :
    Rel G A b.dep b.fs m ls s ∧ (Owe G N b s → Owe G N a s) := by
  simp only [St.le, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨{ hr with sp := h3 ▸ hr.sp, fs := fun f hf => ?_ }, fun ho => ?_⟩
  · have := List.allK_eq_true.mp h4 f hf
    split at this
    · exact has_ok this hr.fs
    · exact hr.fs _ (anyF.mp this)
  · unfold Owe at *
    rw [h1]
    refine ho.mono ?_
    rcases h2 with h2 | h2 <;> simp only [h2, Bool.false_eq_true, ite_true, ite_false] <;> split <;> omega

omit hG hA in
theorem zipM_ok {α β γ : Type} {f : α → β → Option (List γ)} : ∀ {as : List α} {bs : List β} {r : List γ}, zipM f as bs = some r →
    ∀ b ∈ bs, ∃ a x, f a b = some x ∧ ∀ y ∈ x, y ∈ r := by
  intro as
  induction as with
  | nil => intro bs r h b hb; cases bs with | nil => cases hb | cons => cases h
  | cons a as ih =>
    intro bs r h b hb
    cases bs with
    | nil => cases h
    | cons b' bs =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, x, hx, fun y hy => List.mem_append_left _ hy⟩
      · obtain ⟨a, x, h1, h2⟩ := ih hr b hb
        exact ⟨a, x, h1, fun y hy => List.mem_append_right _ (h2 y hy)⟩

omit hG hA in
theorem joinM_ok {α γ : Type} {f : α → St → Option (List γ)} : ∀ {l : List (St × α)} {r : List γ}, joinM f l = some r →
    ∀ b ∈ l, ∃ x, f b.2 b.1 = some x ∧ ∀ y ∈ x, y ∈ r := by
  intro l
  induction l with
  | nil => intro r h b hb; cases hb
  | cons a l ih =>
    intro r h b hb
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, hx, fun y hy => List.mem_append_left _ hy⟩
    · obtain ⟨x, h1, h2⟩ := ih hr b hb
      exact ⟨x, h1, fun y hy => List.mem_append_right _ (h2 y hy)⟩

omit hG hA in
theorem cover_ok {α : Type} {l : List (St × α)} {a : St} (h : cover l a = true) : ∃ b ∈ l, a.le b.1 = true := List.anyK_eq_true.mp h

theorem chkC_ok (hD : D.Ok G) {v : Nat} : ∀ {n : Nat} {c : Cnd} {h : HC} {st : St} {r : Two} {s : MachineData},
    chkC D.L D.code v n c h st = some r → Rel G A st.dep st.fs m ls s → (c.holds m (ls v) → Go G A N r.1 m ls) →
    (¬ c.holds m (ls v) → Go G A N r.2 m ls) → Owe G N st s := by
  intro n
  induction n with
  | zero => intro c h st r s e; simp [chkC] at e
  | succ n ih =>
    have many : ∀ {c : Cnd} {g : List HC} {j : List (St × HC)} {l : List St} {q : Two},
        many (chkC D.L D.code v n c) g j l = some q → (c.holds m (ls v) → Go G A N q.1 m ls) →
        (¬ c.holds m (ls v) → Go G A N q.2 m ls) → Go G A N l m ls := by
      intro c g j l q e ky kn st hst s hr
      unfold Soulgem.C.many at e
      simp only at e
      obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.mp e
      clear e
      have one : ∀ {a : HC} {b : St} {x : List Two}, ((chkC D.L D.code v n c a b).map fun r => [r]) = some x → (∀ y ∈ x, y ∈ r) →
          ∀ s, Rel G A b.dep b.fs m ls s → Owe G N b s := by
        intro a b x h1 h2 s hr
        obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
        have h2 := h2 y (.head _)
        exact ih h3 hr (fun h st hst => ky h st (List.mem_flatMap.mpr ⟨y, h2, hst⟩)) fun h st hst => kn h st (List.mem_flatMap.mpr ⟨y, h2, hst⟩)
      split at e1
      · obtain ⟨a, x, h1, h2⟩ := zipM_ok e1 st hst
        exact one h1 h2 s hr
      · split at e1
        · next hc =>
          obtain ⟨b, hb, hle⟩ := cover_ok (List.allK_eq_true.mp hc st hst)
          obtain ⟨x, h1, h2⟩ := joinM_ok e1 b hb
          have := St.le_ok (N := N) hle hr
          exact this.2 (one h1 h2 s this.1)
        · cases e1
    intro c h st r s e hr ky kn
    have neg : ∀ {c h}, (chkC D.L D.code v n c h st).map (fun r => (r.2, r.1)) = some r → (¬ c.holds m (ls v) → Go G A N r.1 m ls) →
        (¬ ¬ c.holds m (ls v) → Go G A N r.2 m ls) → Owe G N st s := by
      intro c h e ky kn
      obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ih h1 hr (fun h => kn fun h' => h' h) fun h => ky h
    cases h with
    | i hs h =>
      have e : (stp D.L D.code hs st).bind (chkC D.L D.code v n c h) = some r := by cases c <;> simpa only [chkC] using e
      obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.mp e
      exact stp_ok hG hA hD h1 hr fun s' hr' => ih h2 hr' ky kn
    | br =>
      cases c with
      | not c => simp only [chkC] at e; exact neg e ky kn
      | _ =>
        simp only [chkC] at e
        obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.mp e
        exact branch_ok hG hA hD e1 hr (fun h => .land hG hD (ky h)) fun h => .land hG hD (kn h)
    | known =>
      cases c with
      | not c => simp only [chkC] at e; exact neg e ky kn
      | eq a b =>
        simp only [chkC] at e
        split at e
        · next x y hx hy =>
          have hx := cst_ok hx hr.fs; have hy := cst_ok hy hr.fs
          cases e
          by_cases h : x = y
          · rw [ite_eq_left h] at ky; exact ky (hx.trans (h.trans hy.symm)) _ (.head _) _ hr
          · rw [ite_eq_right h] at kn; exact kn (fun e => h (hx.symm.trans (Eq.trans e hy))) _ (.head _) _ hr
        · cases e
      | lt a b =>
        simp only [chkC] at e
        split at e
        · next x y hx hy =>
          have hx := cst_ok hx hr.fs; have hy := cst_ok hy hr.fs
          cases e
          have he : (Cnd.lt a b).holds m (ls v) ↔ x < y := by rw [← hx, ← hy]; rfl
          by_cases h : x < y
          · rw [ite_eq_left h] at ky; exact ky (he.mpr h) _ (.head _) _ hr
          · rw [ite_eq_right h] at kn; exact kn (fun e => h (he.mp e)) _ (.head _) _ hr
        · cases e
      | _ => simp [chkC] at e
    | two a g j =>
      cases c with
      | not c => simp only [chkC] at e; exact neg e ky kn
      | and a b =>
        simp only [chkC] at e
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨q, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
        exact ih h1 hr (fun h => many h3 (fun h' => ky ⟨h, h'⟩) fun h' st hst => kn (fun x => h' x.2) st (List.mem_append_right _ hst))
          fun h st hst => kn (fun x => h x.1) st (List.mem_append_left _ hst)
      | or a b =>
        simp only [chkC] at e
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨q, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
        exact ih h1 hr (fun h st hst => ky (.inl h) st (List.mem_append_left _ hst))
          fun h => many h3 (fun h' st hst => ky (.inr h') st (List.mem_append_right _ hst)) fun h' => kn fun x => x.elim h h'
      | _ => simp [chkC] at e

end Soulgem.C
