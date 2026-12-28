module

public import Soulgem.Checker.Infer.HeadOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {X : Fn → Stmt} {k sp : Nat} {m m₀ : Mem} {G G₀ : Ghost}
  {ss : Tree} {s g J q : Nat} {E₂ : Nat → Nat} {Q : Mem → Loc → Prop} {l : Loc}

def Stmt.keeps (x : Nat) : Stmt → Bool := all fun
  | set y _ | call y _ _ => y != x
  | _ => true

theorem keeps_exec {P : Fn → Stmt} {x : Nat} (n : Nat) (s : Stmt) (h : s.keeps x = true) (m : Mem) (l : Loc) :
    ∀ m' l', s.exec P n m l = .go m' l' → l' x = l x := by
  have ne {y v} {l' : Loc} (h : (y != x) = true) (e : l' x = l x) : R.set l' y v x = l x := (ite_eq_right (Ne.symm (bne_iff_ne.mp h))).trans e
  have := wp_all (P := P) (I := fun _ => True) (n := n) (m := m) (J := fun _ l' => l' x = l x) ne (fun _ e => e)
    (fun _ _ => fun _ h e => wp_call fun _ _ => wp_mono wp_top fun _ _ _ => ne h e) (fun _ _ => trivial) h rfl
  intro m' l' e
  unfold wp at this
  rwa [e] at this

theorem wp_frame {P : Fn → Stmt} {I : Mem → Prop} {s : Stmt}
    (hs : wp P I k s (fun m' l' => (∀ x, s.keeps x = true → l' x = l x) → Q m' l') m l) : wp P I k s Q m l := by
  have := fun x h => keeps_exec (P := P) (x := x) k s h m l
  unfold wp at *
  cases e : s.exec P k m l with
  | go m' l' => rw [e] at hs; exact hs fun x h => this x h m' l' e
  | stop | none => rwa [e] at hs

def Past (Y : Nat → Named B → Tree → List Tree → Prop) (i : Nat) (P : Nat → Named B → Tree → Prop) : Prop :=
  ∀ N W h as, Y N W h as → P N W (h.apps (as.take i))

variable {Y : Nat → Named B → Tree → List Tree → Prop} {i : Nat}

theorem past_lasts {F : Nat} : Lasts B F fun _ _ P => Past Y i P := fun _ _ h h' N W f as y => h' N W _ (h N W f as y)

structure Here (Y : Nat → Named B → Tree → List Tree → Prop) (i sp : Nat) (m : Mem) (G : Ghost) (l : Loc) (s g J q : Nat)
    (E₂ : Nat → Nat) (ss : Tree) : Prop where
  l7 : l 7 = s
  l8 : l 8 = g
  l9 : l 9 = J
  l10 : l 10 = q
  mode : q = 2 ∨ q = 1
  le : sp ≤ g
  term : G.term s = some ss
  frame : TyFrame m G g ss.reads E₂ J
  got : Past Y i fun N => FnAt m G N ss E₂ J q

theorem Here.locals {l' : Loc} (h : Here Y i sp m G l s g J q E₂ ss) (e : l' 7 = l 7 ∧ l' 8 = l 8 ∧ l' 9 = l 9 ∧ l' 10 = l 10) :
    Here Y i sp m G l' s g J q E₂ ss :=
  { h with l7 := e.1.trans h.l7, l8 := e.2.1.trans h.l8, l9 := e.2.2.1.trans h.l9, l10 := e.2.2.2.trans h.l10 }

theorem Here.step {m' : Mem} {G' : Ghost} (h : Here Y i sp m G l s g J q E₂ ss) (hI : Inv m G B)
    (S : SI m G B m' G' border g) : Here Y i sp m' G' l s g J q E₂ ss :=
  { h with term := S.step.grow.ghost.term ▸ h.term, frame := h.frame.step S (Nat.le_refl g)
           got := past_lasts.fnAt S hI h.frame h.got }

theorem node_mode (T : TermOk m G s ss) (N : NodeX m G s ss) (hq : q = 2 ∨ q = 1) (h : rd m .nd s / 2 ^ 62 = q) :
    ∃ D C, ss = (if q = 2 then .pi D C else .lam D C) ∧ G.term (argOf (rd m .nd s)) = some C := by
  rcases hq with rfl | rfl
  · obtain ⟨D, C, e, -, h⟩ := node_pi T N h; exact ⟨D, C, e, h⟩
  · obtain ⟨D, C, e, -, h⟩ := node_lam T N h; exact ⟨D, C, e, h⟩

variable (O : Outs0 B X)
include O

theorem openHere_wp (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m G B) (hs : border ≤ sp) (A : Here Y i sp m G l s g J q E₂ ss)
    (hQ : ∀ m' G' s g J q E₂ D C l', SI m G B m' G' border sp → Here Y i sp m' G' l' s g J q E₂ (if q = 2 then .pi D C else .lam D C) →
      rd m' .nd s / 2 ^ 62 = q → Q m' l') :
    wp (IP X) (fun _ => True) k openHere Q m l := by
  have le := Nat.le_refl border
  have hg := Nat.le_trans hs A.le
  refine wp_when (fun _ => wp_seq ?_) fun h => ?_
  · refine typeAt_wp O ht le past_lasts hI A.l7 A.l8 A.l9 A.l10 (by decide) A.mode A.term A.frame A.got ?_
    intro m₂ G₂ r l₂ S₂ i₂ g₂ e12 e₂
    refine openFn_wp O le past_lasts S₂.step.inv e12 ((e₂ 8 (by decide)).trans A.l8) i₂ (by decide) (by decide) hg A.frame.hi g₂ ?_
    intro m₃ G₃ s₃ g₃ J₃ q₃ E₃ D C l₃ S₃ lt U a7 a8 a9 a10 _
    exact hQ m₃ G₃ s₃ g₃ J₃ q₃ E₃ D C l₃ (.trans (.refl hI _ _) (S₂.trans S₃ le (Nat.le_refl g)) le A.le)
      ⟨a7, a8, a9, a10, U.mode, Nat.le_of_lt (Nat.lt_of_le_of_lt A.le lt), U.term, U.frame, U.got⟩ U.node
  · evloc [A.l7, A.l10, Classical.not_not] at h
    obtain ⟨-, N⟩ := (O.hosts.get hI.tabs).term s ss A.term
    obtain ⟨D, C, rfl, -⟩ := node_mode (hI.terms s ss A.term) N A.mode h
    exact hQ m G s g J q E₂ D C l (.refl hI _ _) A h

omit O in
theorem apps_take_succ {h : Tree} {as : List Tree} (hi : i < as.length) :
    h.apps (as.take (i + 1)) = .app (h.apps (as.take i)) as[i] := by
  rw [List.take_succ_eq_append_getElem hi, Tree.apps_append]; rfl

theorem bindArg_wp {y : Nat} {D C : Tree} (hI : Inv m G B) (hs : border ≤ sp)
    (A : Here Y i sp m G l s g J q E₂ (if q = 2 then .pi D C else .lam D C)) (hn : rd m .nd s / 2 ^ 62 = q) (l14 : l 14 = y) (iy : Is m y)
    (ha : ∀ N W h as, Y N W h as → ∃ hi : i < as.length, Fill m G W y as[i] ∧ W.Sat as[i] ∧ as[i].Below N ∧
      ∀ D' C', Cl m G D E₂ J W D' → Std N q W (h.apps (as.take i)) (if q = 2 then .pi D' C' else .lam D' C') → W.HasType as[i] D')
    (hQ : ∀ m' G' s' g' l', SI m G B m' G' border sp → Here Y (i + 1) sp m' G' l' s' g' J q (pushN y E₂) C → Q m' l') :
    wp (IP X) (fun _ => True) k bindArg Q m l := by
  obtain ⟨l7, l8, l9, l10, mode, hle, term, F, got⟩ := A
  have lo := F.lo
  have hi := F.hi
  have rf := Nat.le_refl g
  obtain ⟨-, N⟩ := (O.hosts.get hI.tabs).term s _ term
  have hC : G.term (argOf (rd m .nd s)) = some C := by
    obtain ⟨D', C', e, h⟩ := node_mode (hI.terms s _ term) N mode hn
    rcases mode with rfl | rfl <;> cases e <;> exact h
  have rd1 : ∀ i, D.reads i → (if q = 2 then Tree.pi D C else .lam D C).reads i := fun i h => by split <;> exact .inl h
  have rd2 : ∀ i, C.reads (i + 1) → (if q = 2 then Tree.pi D C else .lam D C).reads i := fun i h => by split <;> exact .inr h
  refine wp_seq (wp_need fun h30 => ?_)
  evloc at h30
  rw [l8] at h30
  obtain ⟨E', h5, h5'⟩ := F.frame.top
  have e1 : (g + 2 ^ 64 - 1) % 2 ^ 64 = g - 1 := by omega
  have e2 : (g + 1) % 2 ^ 64 = g + 1 := by omega
  have y32 := hI.lt32 iy
  refine wp_seq (call_eq (fun j _ => scope_call O hI h5 y32 j) (by simp only [scopeOf]; evloc; rw [l8, e1, l14]) ?_)
  rintro m₄ r ⟨G₄, S₄, r32, h6⟩
  have S₄ := S₄ border g
  obtain ⟨S₅, F₅⟩ := (F.step S₄ rf).bindF (M' := C.reads) S₄.step.inv r32 y32 h6 h5'
    (fun _ => S₄.step.grow.is iy) rd2 h30 (Nat.le_refl border)
  refine wp_seq (wp_store ?_)
  simp only [cell]
  evloc
  rw [l8, l14, (cell_eval r32 y32).1]
  have S₄₅ := S₄.trans S₅ (Nat.le_refl _) rf
  have K := S₄₅.step.grow
  have nd := K.fixed .nd (by simp) s
  refine wp_seq (wp_set (wp_set (hQ _ G₄ (argOf (rd m .nd s)) (g + 1) _ (.trans (.refl hI _ _) S₄₅ (Nat.le_refl _) hle)
    ⟨?_, ?_, ?_, ?_, mode, by omega, K.ghost.term ▸ hC, F₅, ?_⟩)))
  · simp only [argE]; evloc; rw [l7, nd]; rfl
  · evloc; rw [l8, e2]
  · evloc; exact l9
  · evloc; exact l10
  · intro N W h as hY
    obtain ⟨hi, f, sa, ba, h1⟩ := ha N W h as hY
    obtain ⟨S, ⟨ps, us, σ, hJ, hσ, hfl, rfl⟩, h2⟩ := got N W h as hY
    have ca := f.closed
    have h2' : Std N q W (h.apps (as.take i)) (((if q = 2 then Tree.pi D C else .lam D C).instL ps us).close σ 0) := h2
    rw [apps_take_succ hi]
    refine ⟨_, ⟨ps, us, Tree.push as[i] σ, K.ghost.inst hJ, closed_push ca hσ, fun j hj => ?_, rfl⟩,
      step_mode mode hσ ca ca (.refl _) sa ba h2' fun D' e _ _ _ => ?_⟩
    · cases j with
      | zero => exact f.fwd K hI.vals iy
      | succ j => exact (hfl j (rd2 j hj)).fwd K hI.vals (F.frame.is j (rd2 j hj))
    · refine h1 D' ((C.instL ps us).close σ 1) ⟨ps, us, σ, hJ, hσ, fun i hi => hfl i (rd1 i hi), e⟩ ?_
      rcases mode with rfl | rfl
      · subst e; exact h2'
      · subst e; exact h2'

def ArgsOf (Y : Nat → Named B → Tree → List Tree → Prop) (m : Mem) (G : Ghost) (w : Nat) : Prop :=
  ∀ N W h as, Y N W h as → as.length = cnt m w ∧ (∀ j (hj : j < as.length), Fill m G W (arg m w j) as[j]) ∧
    W.Good (h.apps as) ∧ (h.apps as).Below N

omit O in
theorem arg_std {N : Nat} {W : Named B} {h D C : Tree} {as : List Tree} (hi : i < as.length) (g : W.Good (h.apps as))
    (hq : q = 2 ∨ q = 1) (hs : Std N q W (h.apps (as.take i)) (if q = 2 then .pi D C else .lam D C)) : W.HasType as[i] D := by
  refine arg_typed hs hq ?_
  rw [← apps_take_succ hi]
  rw [← List.take_append_drop (i + 1) as, Tree.apps_append] at g
  exact g.head.2

theorem pastArgs_wp {w v : Nat} (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m G B) (hs : border ≤ sp)
    (hv : v = 0 ∨ v = 11) (lv : l v = w) (iw : Is m w) (A : Here Y 0 sp m G l s g J q E₂ ss) (hY : ArgsOf Y m G w)
    (hQ : ∀ m' G' s g J q E₂ ss l', SI m G B m' G' border sp → Here Y (cnt m w) sp m' G' l' s g J q E₂ ss → Q m' l') :
    wp (IP X) (fun _ => True) k (pastArgs v) Q m l := by
  have lc : cnt m w < 4096 := Nat.mod_lt _ (by decide)
  have ec : ∀ l' : Loc, l' v = w → (cntE &v).eval m l' = cnt m w := fun l' h => by
    evloc [cntE, h]; rfl
  have v32 : rd m .vc w < 2 ^ 32 := rd_lt m .vc _
  have hv5 : v ≠ 5 := by omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_loop (J := fun m' l' => ∃ G' i s g J q E₂ ss, i ≤ cnt m w ∧
    SI m G B m' G' border sp ∧ Here Y i sp m' G' l' s g J q E₂ ss ∧ l' 3 = i ∧ l' 5 = cnt m w ∧ l' 6 = rd m .vc w) ?_ ?_ ?_))))))
  · refine ⟨G, 0, s, g, J, q, E₂, ss, Nat.zero_le _, .refl hI _ _, A.locals ⟨rfl, rfl, rfl, rfl⟩, by evloc, by evloc; exact ec _ lv,
      by evloc; rw [ite_eq_right hv5, lv]⟩
  · rintro k' hk m₁ l₁ ⟨G₁, i, s₁, g₁, J₁, q₁, E₁, ss₁, hi, S₁, A₁, l3, l5, l6⟩ h
    evloc at h
    rw [l3, l5] at h
    have I₁ := S₁.step.inv
    refine wp_seq (wp_frame (openHere_wp O (fun j hj => ht j (Nat.lt_of_lt_of_le hj hk)) I₁ hs A₁ ?_))
    intro m₂ G₂ s₂ g₂ J₂ q₂ E₂ D C l₂ S₂ A₂ n₂ e₂
    have S₁₂ := S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)
    have K := S₁₂.step.grow
    have I₂ := S₂.step.inv
    refine wp_seq (arg_eval (v := w) ?_ ?_ ?_ ?_)
    · rw [e₂ 5 rfl, l5, K.cnt iw]
    · rw [e₂ 6 rfl, l6, K.vc iw]
    · rw [e₂ 3 rfl, l3, K.vc iw]; omega
    rw [e₂ 3 rfl, l3, K.argOf iw (hI.vals w iw) h]
    have ia := ((hI.vals w iw).args i h).1
    refine wp_seq (wp_frame (bindArg_wp O (y := arg m w i) I₂ hs (A₂.locals ⟨rfl, rfl, rfl, rfl⟩) n₂ (by evloc) (K.is ia) ?_ ?_))
    · intro N W h' as hy
      obtain ⟨h1, h2, h3, h4⟩ := hY N W h' as hy
      have hi' : i < as.length := h1 ▸ h
      have mem := List.getElem_mem hi'
      exact ⟨hi', (h2 i hi').fwd K hI.vals ia, (h3.args _ mem).1, (below_apps h4).2 _ mem, fun D' C' _ hs => arg_std hi' h3 A₂.mode hs⟩
    · intro m₃ G₃ s₃ g₃ l₃ S₃ A₃ e₃
      have e3 : l₃ 3 = i := by rw [e₃ 3 rfl]; evloc; rw [e₂ 3 rfl, l3]
      refine wp_set ⟨G₃, i + 1, s₃, g₃, J₂, q₂, _, C, h, S₁₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _), A₃.locals ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
      · evloc; rw [e3]; omega
      · evloc; rw [e₃ 5 rfl]; evloc; rw [e₂ 5 rfl, l5]
      · evloc; rw [e₃ 6 rfl]; evloc; rw [e₂ 6 rfl, l6]
  · rintro m₁ l₁ ⟨G₁, i, s₁, g₁, J₁, q₁, E₁, ss₁, hi, S₁, A₁, l3, l5, l6⟩ h
    evloc at h
    rw [l3, l5] at h
    obtain rfl : i = cnt m w := by omega
    exact hQ m₁ G₁ s₁ g₁ J₁ q₁ E₁ ss₁ l₁ S₁ A₁

theorem headConst_wp {a lx top : Exp} {av lv : Nat} {nm : Name} {us : List RawLevel} (hI : Inv m G B) (hs : border ≤ sp)
    (hcon : G.con av lv = some (nm, us)) (a31 : av < 2 ^ 31) (lv32 : lv < 2 ^ 32)
    (ea : ∀ m' G' l', Grow m G m' G' → (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 15 → l' x = l x) → a.eval m' l' = av)
    (el : lx.eval m l = lv)
    (et : ∀ m' l', (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 15 → l' x = l x) → top.eval m' l' = sp)
    (hY : ∀ N W h as, Y N W h as → h = .const nm us ∧ W.GoodE h)
    (hQ : ∀ m' G' s g J q E₂ ss l', SI m G B m' G' border sp → Here Y 0 sp m' G' l' s g J q E₂ ss → Q m' l') :
    wp (IP X) (fun _ => True) k (headConst a lx top) Q m l := by
  have rf := Nat.le_refl sp
  have le := Nat.le_refl border
  refine wp_seq (call_eq (fun j _ => ((O.help j).conty m G av lv nm us hI hcon a31 lv32).apart O.spares)
    (by simp only [List.map_cons, List.map_nil, ea m G l (.refl m G) fun _ _ _ _ _ _ => rfl, el]) ?_)
  rintro m₄ J ⟨⟨G₄, cps, A, S₄, J32, hJ, hl, hty, hA, hcl⟩, a₄⟩
  have S₄ := SI.all (F := border) (sp := sp) S₄ a₄
  refine wp_seq (wp_set (wp_seq (call_eq (fun j _ => ((O.outside j).instkey m₄ G₄ J S₄.step.inv (by rw [hJ]; rfl)).apart O.spares)
    (by evloc) ?_)))
  rintro m₅ j ⟨⟨G₅, E', S₅, hj⟩, a₅⟩
  have S₅ := SI.all (F := border) (sp := sp) S₅ a₅
  have I₅ := S₅.step.inv
  have j32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt (I₅.hist _ _ hj).2.1 I₅.ser
  have loc : ∀ (l' : Loc), (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 15 → l' x = l x) → top.eval m₅ l' = sp := et m₅
  refine wp_seq (wp_need fun h30 => wp_seq (wp_store (wp_seq (wp_set (wp_set ?_)))))
  simp only [Cnd.holds] at h30
  rw [loc _ fun x h1 h2 h3 h4 h5 => by simp only [set, h1, h3, h5, ite_false]] at h30
  evloc at h30
  rw [loc _ fun x h1 h2 h3 h4 h5 => by simp only [set, h1, h3, h5, ite_false]]
  simp only [cell]
  evloc
  have z32 : 0 < 2 ^ 32 := by decide
  rw [(cell_eval j32 z32).1]
  have S₆ : SI m₅ G₅ B (wr m₅ .cx sp (j * 2 ^ 32 + 0)) G₅ border sp := cx_SI I₅ hs (by omega) (.inr rf)
  have T := S₄.trans (S₅.trans S₆ le rf) le rf
  have K := (S₅.trans S₆ le rf).step.grow
  have top' : rd (wr m₅ .cx sp (j * 2 ^ 32 + 0)) .cx sp = j * 2 ^ 32 + 0 := by
    rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt (cell_eval j32 z32).2.2.2
  have F : TyFrame (wr m₅ .cx sp (j * 2 ^ 32 + 0)) G₅ (sp + 1) A.reads E' J :=
    ⟨⟨Nat.succ_pos _, fun i hi => absurd hi (hcl i), E', by
      rw [Nat.add_sub_cancel, top', (cell_back z32).1]; exact hj, fun _ _ => rfl⟩, fun i hi => absurd hi (hcl i), J32,
      Nat.lt_succ_of_le hs, by omega⟩
  refine hQ _ G₅ (rd m₄ .ct (rd m₄ .ci av)) (sp + 1) J 2 E' A _ T ⟨?_, ?_, ?_, ?_, .inl rfl, Nat.le_succ sp, K.ghost.term ▸ hA, F, ?_⟩
  · evloc
    rw [ea m₄ G₄ _ S₄.step.grow fun x h1 h2 h3 h4 h5 => by simp only [set, h3, ite_false]]
  · evloc
    rw [et _ _ fun x h1 h2 h3 h4 h5 => by simp only [set, h1, h3, h5, ite_false]]; omega
  · evloc
  · evloc
  · intro N W h as y
    obtain ⟨rfl, sh, el⟩ := hY N W h as y
    obtain ⟨h1, h2⟩ := O.const nm cps A us hty
    exact FnAt.const h1 (h2 W.toWorld sh el) hcl (K.ghost.inst hJ) sh

theorem typeHere_wp (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m G B) (A : Here Y i sp m G l s g J q E₂ ss)
    (hQ : ∀ m' G' r l', SI m G B m' G' border sp → Is m' r → (∀ N W h as, Y N W h as → HasTy m' G' N r W (h.apps (as.take i))) →
      l' 12 = r → Q m' l') :
    wp (IP X) (fun _ => True) k (typeAt 12 7 8 9 10) Q m l :=
  typeAt_wp O ht (Nat.le_refl border) past_lasts hI A.l7 A.l8 A.l9 A.l10 (by decide) A.mode A.term A.frame A.got
    fun m' G' r l' S i g e _ => hQ m' G' r l' (.trans (.refl hI _ _) S (Nat.le_refl _) A.le) i g e

end Soulgem.R
