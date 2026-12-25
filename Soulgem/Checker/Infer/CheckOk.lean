module

public import Soulgem.Checker.Infer.ExactOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k n I F sp g J : Nat} {m m' : Mem} {G G' : Ghost}
  {E E₂ τ : Nat → Nat} {tt ss A b : Tree} {W : Named B} {t v r D a : Nat} {Q : Mem → Loc → Prop} {l : Loc}

theorem PairOk.fwd (K : Grow m G m' G') (V : Vals m G) (ha : Is m a) (hr : Is m r) (h : PairOk m G B a r) :
    PairOk m' G' B a r := (PairOk.move K V ha hr).mpr h

theorem owed_step (S : SI m G B m' G' F sp) (hI : Inv m G B) (ha : Is m a) (hr : Is m r)
    (h : Owed m G B → PairOk m G B a r) (o : Owed m' G' B) : PairOk m' G' B a r :=
  (h (o.back S.step.grow hI.vals S.pairs)).fwd S.step.grow hI.vals ha hr

section
variable (O : Outs0 B X)
include O

theorem whnfS_wp {v top : Nat} (hI : Inv m G B) (hD : Is m D) (e : l v = D) (e' : l top = sp) (hs : border ≤ sp)
    (hsp : sp ≤ 2 ^ 31) (hF : F ≤ sp) (hQ : ∀ m' G' r, SI m G B m' G' F sp → (kind m D = 11 → r = D) →
      Ok (B := B) m' G' (fun W s => Fill m' G' W D s) r → Q m' (set l v r)) :
    wp (IP X) (fun _ => True) k (whnfS v (&top)) Q m l := by
  refine wp_seq (call_eq (fun j _ => whnf_call O hI hD hs hsp hF j) (by simp [Exp.eval, e, e']) ?_)
  rintro m₁ r ⟨G₁, S₁, h⟩
  refine wp_need fun h0 => ?_
  evloc at h0
  obtain ⟨h1, h2⟩ := h h0
  exact hQ m₁ G₁ r S₁ h1 h2

theorem enterAt_wp {v s g j q : Nat} (hI : Inv m G B) (hD : Is m D) (e : l v = D) (e' : l g = sp)
    (hq : q = 2 ∨ q = 1) (d : v ≠ s ∧ v ≠ j ∧ g ≠ s ∧ g ≠ j ∧ s ≠ j ∧ s ≠ g) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (hF : F ≤ sp) (hQ : ∀ m' G' A b g', SI m G B m' G' F sp →
      G'.term (rd m .va D) = some (if q = 2 then .pi A b else .lam A b) →
      TyFrame m' G' g' (if q = 2 then Tree.pi A b else .lam A b).reads (cap m (if q = 2 then .pi A b else .lam A b) D) (rd m .vb D) → sp < g' → rd m' .nd (rd m .va D) / 2 ^ 62 = q →
      (∀ (W : Named B) T, Fill m G W D T → Cl m' G' (if q = 2 then .pi A b else .lam A b) (cap m (if q = 2 then .pi A b else .lam A b) D) (rd m .vb D) W T) →
      Q m' (set (set (set l s (rd m .va D)) j (rd m .vb D)) g g')) :
    wp (IP X) (fun _ => True) k (enterAt v s g j (q + 5)) Q m l := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  refine wp_seq (wp_must fun hk => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))
  evloc [isKind, e] at hk
  have hk' : kind m D = 6 ∨ kind m D = 7 := by unfold kind; omega
  have V := hI.vals D hD
  obtain ⟨tt, x, ht, hi, hp⟩ : ∃ tt x, G.term (rd m .va D) = some tt ∧ G.inst (rd m .vb D) = some x ∧
      ∀ i, tt.reads i → varsBelow tt i < cnt m D := by
    cases V.shape with
    | clo _ h2 h3 h4 => exact ⟨_, _, h2, h3, h4⟩
    | _ => omega
  have hc : ∀ i, tt.reads i → Is m (cap m tt D i) := fun i hi => (V.args _ (hp i hi)).1
  refine call_eq (fun i _ => ((O.inside i).enter m G D tt sp hI hD hk' ht hsp).apart O.spares)
    (by simp [Exp.eval, set, e, e', d1, d2, d3, d4]) ?_
  rintro m₁ g' ⟨⟨G₁, S, h1, h2, f, h3⟩, ap⟩
  have S₁ : SI m G B m₁ G₁ F sp := .high S ap hF
  have T := S₁.step.inv.terms _ _ (S.grow.ghost.term ▸ ht)
  obtain ⟨-, N⟩ := (O.hosts.get S₁.step.inv.tabs).term _ _ (S.grow.ghost.term ▸ ht)
  refine wp_need fun hn => ?_
  evloc [e, d5, d6] at hn
  obtain ⟨A, b, rfl⟩ : ∃ A b, tt = if q = 2 then .pi A b else .lam A b := by
    rcases hq with rfl | rfl
    · obtain ⟨A, b, h, -⟩ := node_pi T N hn; exact ⟨A, b, h⟩
    · obtain ⟨A, b, h, -⟩ := node_lam T N hn; exact ⟨A, b, h⟩
  have := hQ m₁ G₁ A b g' S₁ (S.grow.ghost.term ▸ ht) ⟨f, fun i hi => by have := h3 i hi; omega, rd_lt .., by omega, by omega⟩ h1 hn ?_
  · simpa only [set, e, d1, d2, ite_true, ite_false, Exp.eval] using this
  · intro W T h
    cases h with
    | clo ρ _ a2 a3 a4 a5 =>
      rw [ht] at a2; cases a2
      exact ⟨_, _, ρ, S.grow.ghost.inst a3, a4, fun i hi => (a5 i hi).fwd S.grow hI.vals (hc i hi), rfl⟩
    | _ => omega

theorem openPi_wp {v s g j : Nat} (hI : Inv m G B) (hD : Is m D) (e : l v = D) (e' : l g = sp)
    (d : v ≠ s ∧ v ≠ j ∧ g ≠ s ∧ g ≠ j ∧ s ≠ j ∧ s ≠ g) (dv : g ≠ v) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (hF : F ≤ sp) (hQ : ∀ m' G' A b g' r s' J E₂, SI m G B m' G' F sp → G'.term s' = some (.pi A b) →
      TyFrame m' G' g' (Tree.pi A b).reads E₂ J → sp < g' → rd m' .nd s' / 2 ^ 62 = 2 →
      (∀ (W : Named B) T, Fill m G W D T → W.Good T → ∃ T', Cl m' G' (.pi A b) E₂ J W T' ∧ W.Red T T') →
      Q m' (set (set (set (set l v r) s s') j J) g g')) :
    wp (IP X) (fun _ => True) k (openPi v s g j) Q m l := by
  refine wp_seq (whnfS_wp O hI hD e e' hs hsp hF fun m₁ G₁ r S₁ _ h₁ => ?_)
  refine enterAt_wp O (q := 2) (D := r) (sp := sp) (F := F) S₁.step.inv h₁.1 (by simp [set]) (by simp [set, dv, e']) (.inl rfl) d hs hsp hF ?_
  intro m₂ G₂ A b g' S₂ h1 h2 h3 hn h4
  refine hQ m₂ G₂ A b g' r _ _ _ (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)) h1 h2 h3 hn fun W T h5 h6 => ?_
  obtain ⟨T', h7, h8⟩ := h₁.2 W T (h5.fwd S₁.step.grow hI.vals hD) h6
  exact ⟨T', h4 W T' h7, h8⟩

end

theorem find_wp {x key ix : Nat} (hI : Inv m G B) (H : Hosts B) (l2 : l 2 = D) (l5 : l 5 = key) (l10 : l 10 = ix) (l13 : l 13 = x)
    (h1 : RowOk m G B x key D → Q m (set (set l 11 0) 11 1)) (h0 : Q m (set l 11 0)) :
    wp (IP X) (fun _ => True) k checkP.find Q m l := by
  have R := H.get hI.tabs
  refine wp_seq (wp_set (wp_when (fun ⟨a1, a2, a3⟩ => wp_set (h1 ?_)) fun _ => h0))
  evloc at a1
  evloc at a2
  evloc at a3
  have := (R.kept (l 10)).2
  rwa [a1, a2, a3, l13, l2, l5] at this

variable (O : Outs B X)
include O

theorem against_wp (ih : ∀ j < k, Infers B (IP X) j) {te w Fe se ge Je : Exp} {x y s : Nat} (hI : Inv m G B) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I) (hss : G.term s = some ss)
    (f : TyFrame m G g ss.reads E₂ J) (e0 : se.eval m l = s ∧ ge.eval m l = g ∧ Je.eval m l = J)
    (e1 : ∀ m' D, rd m' .nd t = rd m .nd t → te.eval m' (set l x D) = t ∧ w.eval m' (set l x D) = rd m .nd t ∧
      Fe.eval m' (set l x D) = n + 1 ∧ ge.eval m' (set l x D) = g)
    (hQ : ∀ m' G' D r, SI m G B m' G' (n + 1) g → Got m' G' B n E τ I tt (fun N => HasAll N (Cl m' G' ss E₂ J)) →
      Q m' (set (set l x D) y r)) : wp (IP X) (fun _ => True) k (against te w Fe se ge Je x y) Q m l := by
  have le := Nat.le_refl (n + 1)
  have hF := c.lt
  have hF' := hF
  unfold border at hF'
  have lo := f.lo
  have T := hI.terms t _ ht
  obtain ⟨at0, N⟩ := (O.hosts.get hI.tabs).term t tt ht
  refine wp_seq (call_eq (fun j _ => evalT_call O.toOuts0 hI hss f (Nat.le_of_lt hF) j) (by
    simp only [List.map_cons, List.map_nil, e0.1, e0.2.1, e0.2.2]) ?_)
  rintro m₁ D ⟨G₁, S₁, h₁⟩
  have c₁ := c.step S₁ le
  obtain ⟨a1, a2, a3, a4⟩ := e1 m₁ D (S₁.step.grow.fixed .nd (by simp) t)
  have fin : ∀ m₂ G₂ r, SI m₁ G₁ B m₂ G₂ (n + 1) g → Got m₂ G₂ B n E τ I tt (fun N => HasAll N fun W T => Fill m₂ G₂ W D T) →
      Q m₂ (set (set l x D) y r) := fun m₂ G₂ r S₂ g₂ => by
    have h₂ := h₁.stepT (f.step S₁ (Nat.le_refl _)) S₂ S₁.step.inv
    exact hQ m₂ G₂ D r (S₁.trans S₂ le (Nat.le_refl _)) ⟨g₂.1, fun N hN => (g₂.2 N hN).imp fun _ W s h => h.red fun T h1 h2 => h₂.2 W T h1 h2⟩
  refine wp_ite (fun h2 => ?_) fun _ => ?_
  · evloc [isVar, a2] at h2
    obtain rfl := node_var T h2
    have hi := hr _ rfl
    obtain ⟨-, i1⟩ := c₁.is _ hi
    refine call_eq (fun j hj => (ih j hj).owe m₁ G₁ (τ (idxOf (rd m .nd t))) D S₁.step.inv i1 h₁.1) ?_ ?_
    · have := c₁.ty _ hi
      have h31 : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
      evloc [varTy, idxE, a2, a3]
      rw [show ((n + 1 + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - rd m .nd t / 2 ^ 27 % 2 ^ 31) % 2 ^ 64 = n - idxOf (rd m .nd t) by
        unfold idxOf at *; omega, this]
    · rintro m₂ r ⟨S₂, p⟩
      have S₂ := S₂ (n + 1) g
      exact fin m₂ G₁ r S₂ ⟨Stat.bvar _ (c₁.step S₂ le).inst, fun N _ => jd_var.imp fun o W s h => h.check (p o)⟩
  · refine call_eq (fun j hj => (ih j hj).check m₁ G₁ t tt n E τ I D g S₁.step.inv (S₁.step.grow.ghost.term ▸ ht) hr
      (S₁.me.trans hme) c₁ h₁.1 (Nat.le_of_lt lo) f.hi) (by
        simp only [List.map_cons, List.map_nil, a1, a3, a4]; evloc) ?_
    rintro m₂ r ⟨G₂, S₂, g₂⟩
    exact fin m₂ G₂ r S₂ g₂

theorem checkin_ok (ih : ∀ j < k, Infers B (IP X) j) : CheckinSpec B (IP X) k := by
  intro m G t tt n E τ I s ss g E₂ J hI ht hr hme c hss f
  have le := Nat.le_refl (n + 1)
  have hF := c.lt
  have hF' := hF
  unfold border at hF'
  have lo := f.lo
  have T := hI.terms t _ ht
  obtain ⟨at0, N⟩ := (O.hosts.get hI.tabs).term t tt ht
  refine wp_seq (wp_set (wp_ite (fun h => ?_) fun h => ?_))
  · evloc at h
    obtain ⟨A, b, rfl, hA, hb⟩ := node_lam T N h
    have rA : ∀ i, A.reads i → i < n := fun i hi => hr i (.inl hi)
    have rb : ∀ i, b.reads i → i < n + 1 := fun i hi => by
      cases i with
      | zero => omega
      | succ i => exact Nat.succ_lt_succ (hr i (.inr hi))
    refine wp_seq (wp_mono (Q' := fun m₁ l => ∃ G₁ s₁ g₁ J₁ E₁ Dt Ct, SI m G B m₁ G₁ (n + 1) g ∧
      G₁.term s₁ = some (.pi Dt Ct) ∧ TyFrame m₁ G₁ g₁ (Tree.pi Dt Ct).reads E₁ J₁ ∧ g ≤ g₁ ∧ rd m₁ .nd s₁ / 2 ^ 62 = 2 ∧
      (∀ (W : Named B) T, Cl m G ss E₂ J W T → W.Good T → ∃ T', Cl m₁ G₁ (.pi Dt Ct) E₁ J₁ W T' ∧ W.Red T T') ∧
      l 0 = t ∧ l 1 = n + 1 ∧ l 2 = s₁ ∧ l 3 = g₁ ∧ l 4 = J₁ ∧ l 5 = rd m .nd t) ?_ ?_)
    · refine wp_when (fun _ => ?_) fun h2 => ?_
      · refine wp_seq (call_eq (fun j _ => evalT_call O.toOuts0 hI hss f (Nat.le_of_lt hF) j) (by evloc) ?_)
        rintro m₁ D ⟨G₁, S₁, h₁⟩
        refine openPi_wp O.toOuts0 (D := D) (sp := g) (F := n + 1) S₁.step.inv h₁.1 (by evloc) (by evloc) (by decide) (by decide) (Nat.le_of_lt lo) f.hi
          (by omega) ?_
        intro m₂ G₂ Dt Ct g₂ r s₂ J₂ E' S₂ h1 h2 h3 hn h4
        refine ⟨G₂, s₂, g₂, J₂, E', Dt, Ct, S₁.trans S₂ le (Nat.le_refl _), h1, h2, Nat.le_of_lt h3, hn, fun W T h5 h6 => ?_,
          by evloc, by evloc, by evloc, by evloc, by evloc, by evloc⟩
        obtain ⟨T₁, h7, h8⟩ := h₁.2 W T (h5.fwd S₁.step.grow hI.vals f.frame.is) h6
        obtain ⟨T₂, h9, h10⟩ := h4 W T₁ h7 (h8.good h6)
        exact ⟨T₂, h9, h8.trans h10⟩
      · simp only [isPi, Cnd.holds, Classical.not_not] at h2
        evloc at h2
        obtain ⟨-, N'⟩ := (O.hosts.get hI.tabs).term s ss hss
        obtain ⟨Dt, Ct, rfl, -⟩ := node_pi (hI.terms s _ hss) N' h2
        exact ⟨G, s, g, J, E₂, Dt, Ct, .refl hI _ _, hss, f, Nat.le_refl _, h2, fun W T h _ => ⟨T, h, .refl _⟩,
          by evloc, by evloc, by evloc, by evloc, by evloc, by evloc⟩
    rintro m₁ l ⟨G₁, s₁, g₁, J₁, E₁, Dt, Ct, S₁, hs₁, f₁, hg, hn₁, hred, l0, l1, l2, l3, l4, l5⟩
    have I₁ := S₁.step.inv
    have c₁ := c.step S₁ le
    have t₁ := S₁.step.grow.ghost.term
    have me₁ := S₁.me.trans hme
    have lo₁ := f₁.lo
    have hi₁ := f₁.hi
    obtain ⟨-, N₁⟩ := (O.hosts.get I₁.tabs).term s₁ _ hs₁
    obtain ⟨Dt', Ct', e, hDt, hCt⟩ := node_pi (tt := .pi Dt Ct) (I₁.terms s₁ _ hs₁) N₁ hn₁
    cases e
    refine wp_seq (wp_set ?_)
    refine wp_seq (call_eq (fun j hj => (ih j hj).sort m₁ G₁ _ A n E τ I g₁ I₁ (t₁ ▸ hA) trivial rA me₁ c₁
      (Nat.le_of_lt lo₁) hi₁) (by simp only [fnE]; evloc; rw [l1, l3, l5]; rfl) ?_)
    rintro m₂ x ⟨G₂, S₂, i₂, g₂⟩
    have T₂ := S₁.trans S₂ le hg
    have c₂ := c.step T₂ le
    have t₂ := T₂.step.grow.ghost.term
    refine wp_seq (call_eq (fun j hj => (ih j hj).pushvar m₂ G₂ _ A n E τ I g₁ S₂.step.inv (t₂ ▸ hA) rA (T₂.me.trans hme) c₂
      (Nat.le_of_lt lo₁) hi₁) (by simp only [fnE]; evloc; rw [l1, l3, l5]; rfl) ?_)
    rintro m₃ y ⟨G₃, D, S₃, i₃, d₃, v₃, h₃, c₃⟩
    have T₃ := T₂.trans S₃ le hg
    have t₁₃ := (S₂.step.grow.ghost.trans S₃.step.grow.ghost).term
    have f₃ := (f₁.step S₂ (Nat.le_refl _)).step S₃ (Nat.le_refl _)
    refine wp_seq (call_eq (fun j _ => evalT_call O.toOuts0 S₃.step.inv (t₁₃ ▸ hDt) (f₃.mono fun i hi => .inl hi) (Nat.le_of_lt c₃.lt) j)
      (by simp only [fnE]; evloc; rw [l2, l3, l4]; rfl) ?_)
    rintro m₄ D₂ ⟨G₄, S₄, h₄⟩
    have K₄ := S₄.step.grow
    have d₄ := K₄.is d₃
    refine wp_seq (call_eq (fun j hj => (ih j hj).owe m₄ G₄ D D₂ S₄.step.inv d₄ h₄.1)
      (by evloc; rw [K₄.va i₃, v₃.2.1]) ?_)
    rintro m₅ _ ⟨S₅, p₅⟩
    have S₅ := S₅ (n + 1 + 1) g₁
    have K₅ := S₅.step.grow
    refine wp_seq (wp_need fun h30 => ?_)
    evloc at h30
    rw [l3] at h30
    have f₅ := (f₃.step S₄ (Nat.le_refl _)).step S₅ (Nat.le_refl _)
    obtain ⟨E', h5, h5'⟩ := f₅.frame.top
    have i₅ := K₅.is (K₄.is i₃)
    have y32 := S₅.step.inv.lt32 i₅
    have e1 : (g₁ + 2 ^ 64 - 1) % 2 ^ 64 = g₁ - 1 := by omega
    have e2 : (g₁ + 1) % 2 ^ 64 = g₁ + 1 := by omega
    have e3 : (n + 1 + 1) % 2 ^ 64 = n + 1 + 1 := by omega
    refine wp_seq (call_eq (fun j _ => scope_call O.toOuts0 S₅.step.inv h5 y32 j) (by
      simp only [scopeOf]; evloc; rw [l3, e1]) ?_)
    rintro m₆ r ⟨G₆, S₆, r32, h6⟩
    have S₆ := S₆ (n + 1 + 1) g₁
    obtain ⟨S₇, f₇⟩ := (f₅.step S₆ (Nat.le_refl _)).bind (n := n + 1) (M' := Ct.reads) S₆.step.inv r32 y32 h6 h5'
      (fun _ => S₆.step.grow.is i₅) (fun i hi => .inr hi) h30 c₃.lt
    refine wp_seq (wp_store ?_)
    simp only [cell]
    evloc
    rw [l3, (cell_eval r32 y32).1]
    have rf := Nat.le_refl g₁
    have l2' := Nat.le_refl (n + 1 + 1)
    have S₅₇ := S₆.trans S₇ l2' rf
    have S₃₇ := S₄.trans (S₅.trans S₅₇ l2' rf) l2' rf
    have T₇ := T₃.trans (S₃₇.mono (Nat.le_succ _)) le hg
    have t₇ := T₇.step.grow.ghost.term
    have t₁₇ := (S₂.trans (S₃.trans (S₃₇.mono (Nat.le_succ _)) le rf) le rf).step.grow.ghost.term
    refine call_eq (fun j hj => (ih j hj).checkin _ G₆ _ b (n + 1) _ _ I _ Ct (g₁ + 1) _ J₁ S₇.step.inv (t₇ ▸ hb) rb
      (T₇.me.trans hme) (c₃.step S₃₇ l2') (t₁₇ ▸ hCt) f₇) (by simp only [argE]; evloc; rw [l1, l2, l3, l4, l5, e2, e3]; rfl) ?_
    rintro m₈ _ ⟨G₈, S₈, g₈⟩
    have S₅₈ := S₅₇.trans S₈ l2' (Nat.le_succ _)
    have S₄₈ := S₅.trans S₅₈ l2' rf
    have S₃₈ := S₄.trans S₄₈ l2' rf
    have S₂₈ := S₃.trans (S₃₈.mono (Nat.le_succ _)) le rf
    have S₁₈ := S₂.trans S₂₈ le rf
    have S₀₈ := S₁.trans S₁₈ le hg
    have K := S₃₈.step.grow
    have gA := g₂.sort S₂₈ S₂.step.inv c₂ rA i₂
    refine ⟨G₈, S₀₈, Stat.lam gA.1 g₈.1, fun N hN => (jd_checklam hN at0 (gA.2 N hN) (h₃.step S₃₈ S₃.step.inv (c₂.step S₃ le) rA)
      ⟨(K.kind i₃).trans v₃.1, (K.va i₃).trans v₃.2.1, (K.vb i₃).trans v₃.2.2⟩
      (h₄.stepT ((f₃.step S₄ rf).mono fun i hi => .inl hi) S₄₈ S₄.step.inv)
      (owed_step S₅₈ S₅.step.inv (K₅.is d₄) (K₅.is h₄.1) p₅) (g₈.2 _ (Nat.le_refl _))).imp fun _ W s h => h.red fun T h1 h2 => ?_⟩
    obtain ⟨T', h7, h8⟩ := hred W T (f.back S₀₈ hI h1) h2
    exact ⟨T', h7.fwd S₁₈.step.grow I₁.vals f₁.frame.is, h8⟩
  · exact against_wp O ih hI ht hr hme c hss f ⟨by evloc, by evloc, by evloc⟩ (fun _ _ _ => ⟨by evloc, by evloc, by evloc, by evloc⟩)
      fun m₂ G₂ _ _ S₂ g₂ => ⟨G₂, S₂, g₂⟩

theorem go_wp (ih : ∀ j < k, Infers B (IP X) j) (hI : Inv m G B) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I) (hD : Is m D) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = D) (l3 : l 3 = sp)
    (hQ : ∀ m' G' l', SI m G B m' G' (n + 1) sp → (Got m' G' B n E τ I tt fun N => HasAll N fun W T => Fill m' G' W D T) →
      l' 13 = l 13 → l' 5 = l 5 → l' 10 = l 10 → l' 12 = D → Q m' l') : wp (IP X) (fun _ => True) k checkP.go Q m l := by
  have le := Nat.le_refl (n + 1)
  have hF := c.lt
  unfold border at hF hs
  refine wp_seq (wp_set (wp_seq (openPi_wp O.toOuts0 (D := D) (sp := sp) (F := n + 1) hI hD (by evloc; exact l2) (by evloc; exact l3)
    (by decide) (by decide) hs hsp (by omega) ?_)))
  intro m₁ G₁ Dt Ct g r s J E' S₁ h1 f h3 _ h4
  refine call_eq (fun j hj => (ih j hj).checkin m₁ G₁ t tt n E τ I s _ g E' J S₁.step.inv (S₁.step.grow.ghost.term ▸ ht) hr
    (S₁.me.trans hme) (c.step S₁ le) h1 f) (by evloc; rw [l0, l1]) ?_
  rintro m₂ _ ⟨G₂, S₂, g₂⟩
  have S := S₁.trans S₂ le (Nat.le_of_lt h3)
  refine hQ m₂ G₂ _ S ⟨g₂.1, fun N hN => (g₂.2 N hN).imp fun _ W s h => h.red fun T h5 h6 => ?_⟩ (by evloc) (by evloc) (by evloc)
    (by evloc; exact l2)
  obtain ⟨T', h7, h8⟩ := h4 W T (h5.back S.step.grow hI.vals hD) h6
  exact ⟨T', h7.fwd S₂.step.grow S₁.step.inv.vals f.frame.is, h8⟩

theorem gokeep_wp (ih : ∀ j < k, Infers B (IP X) j) {x key : Nat} (hI : Inv m G B) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I) (hD : Is m D) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (hx : x < 2 ^ 32) (hk : (G.hist key).isSome) (R : ∀ m' G', SI m G B m' G' (n + 1) sp →
      (Got m' G' B n E τ I tt fun N => HasAll N fun W T => Fill m' G' W D T) → RowOk m' G' B x key D)
    (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = D) (l3 : l 3 = sp) (l5 : l 5 = key) (l13 : l 13 = x)
    (h : l 11 ≠ 0 → Got m G B n E τ I tt fun N => HasAll N fun W T => Fill m G W D T) :
    wp (IP X) (fun _ => True) k (when (&11 ≐ #0) (checkP.go ;; keepRow 10 13 5 12)) (fun m' _ => ∃ G', SI m G B m' G' (n + 1) sp ∧
      Got m' G' B n E τ I tt fun N => HasAll N fun W T => Fill m' G' W D T) m l := by
  refine wp_when (fun _ => wp_seq (go_wp O ih hI ht hr hme c hD hs hsp l0 l1 l2 l3 ?_)) fun h1 => ⟨G, .refl hI _ _, h h1⟩
  intro m₂ G₂ l' S g₂ e13 e5 _ e12
  have I₂ := S.step.inv
  have D₂ := S.step.grow.is hD
  obtain ⟨_, hk⟩ := Option.isSome_iff_exists.mp hk
  have kl := (I₂.hist _ _ (S.step.grow.ghost.hist hk)).2.1
  refine wp_seq (wp_need fun _ => wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))) <;> evloc
  rw [e13, e5, e12, l5, l13]
  have S₃ := kept_SI O.hosts I₂ (i := l' 10) (F := n + 1) (sp := sp) hx kl (I₂.lt32 D₂) (R _ _ S g₂)
  exact ⟨G₂, S.trans S₃ (Nat.le_refl _) (Nat.le_refl _), g₂.step S₃ I₂ (c.step S (Nat.le_refl _)) hr
    fun _ _ _ h T a => h T (a.back S₃.step.grow I₂.vals D₂)⟩

theorem checkrow_wp (ih : ∀ j < k, Infers B (IP X) j) {key : Nat} (hI : Inv m G B) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I) (hD : Is m D) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (h : rd m .nd t / 2 ^ 62 = 1) (h0 : rd m .mk t % 2 ^ 31 ≠ 0) (K : TyKey m G t tt key n E τ I)
    (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = D) (l3 : l 3 = sp) (l5 : l 5 = key) :
    wp (IP X) (fun _ => True) k checkP.row (fun m' _ => ∃ G', SI m G B m' G' (n + 1) sp ∧
      Got m' G' B n E τ I tt fun N => HasAll N fun W T => Fill m' G' W D T) m l := by
  have le := Nat.le_refl (n + 1)
  have ls := Nat.le_refl sp
  have t31 := (hI.terms t _ ht).id
  obtain ⟨at0, -⟩ := (O.hosts.get hI.tabs).term t tt ht
  have row : ∀ m' G', SI m G B m' G' (n + 1) sp → (RowOk m' G' B t key D ↔ Is m' D ∧ Got m' G' B n E τ I tt
      fun N => HasAll N fun W T => Fill m' G' W D T) := fun m' G' S => by
    have g := S.step.grow
    have := (K.step g).row (r := D) S.step.inv (g.ghost.term ▸ ht) at0 (c.step S le) hr
    rwa [RowQ, g.fixed .mk (by simp) t, ite_eq_right h0, RowP.all (g.fixed .nd (by simp) t ▸ h)] at this
  have hk : (G.hist key).isSome := by obtain ⟨_, _, hk, -⟩ := id K; rw [hk]; rfl
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => m' = m ∧ (l' 11 ≠ 0 → Got m G B n E τ I tt
    fun N => HasAll N fun W T => Fill m G W D T) ∧ l' 0 = t ∧ l' 1 = n + 1 ∧ l' 2 = D ∧ l' 3 = sp ∧ l' 5 = key ∧ l' 13 = t)
    (find_wp hI O.hosts (D := D) (key := key) (x := t) (by evloc; exact l2) (by evloc; exact l5) rfl (by evloc; exact l0)
      (fun h => ⟨rfl, fun _ => ((row m G (.refl hI _ _)).mp h).2, by evloc; exact ⟨l0, l1, l2, l3, l5, l0⟩⟩)
      ⟨rfl, fun h => absurd rfl h, by evloc; exact ⟨l0, l1, l2, l3, l5, l0⟩⟩) ?_)))))
  rintro _ l ⟨rfl, hit, l0, l1, l2, l3, l5, l13⟩
  refine wp_seq (wp_when (fun _ => ?_) fun _ => gokeep_wp O ih hI ht hr hme c hD hs hsp (Nat.lt_trans t31 (by decide)) hk
    (fun m' G' S g => (row m' G' S).mpr ⟨S.step.grow.is hD, g⟩) l0 l1 l2 l3 l5 l13 hit)
  refine wp_seq (call_eq (fun j _ => exact_ok O.toOuts0 hI ht hr c (k := j)) (by evloc; rw [l0, l1]) ?_)
  rintro m₁ key' ⟨G₁, S₁, K₁⟩
  have S := S₁ (n + 1) sp
  have g := S.step.grow
  have I₁ := S.step.inv
  have hD₁ := g.is hD
  have row : ∀ m' G', SI m₁ G₁ B m' G' (n + 1) sp → (RowOk m' G' B (t + 2 ^ 31) key' D ↔ Is m' D ∧ Got m' G' B n E τ I tt
      fun N => HasAll N fun W T => Fill m' G' W D T) := fun m' G' S' => by
    have T := S.trans S' le ls
    have g := T.step.grow
    have := (K₁.step S'.step.grow).row (r := D) S'.step.inv (g.ghost.term ▸ ht) (c.step T le) hr
    rwa [RowP.all (g.fixed .nd (by simp) t ▸ h)] at this
  have hk' : (G₁.hist key').isSome := by obtain ⟨_, hk⟩ := id K₁; rw [hk]; rfl
  have e : (t + 2 ^ 31) % 2 ^ 64 = t + 2 ^ 31 := by omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_mono (Q' := fun m' l' => m' = m₁ ∧ (l' 11 ≠ 0 → Got m₁ G₁ B n E τ I tt
    fun N => HasAll N fun W T => Fill m₁ G₁ W D T) ∧ l' 0 = t ∧ l' 1 = n + 1 ∧ l' 2 = D ∧ l' 3 = sp ∧ l' 5 = key' ∧ l' 13 = t + 2 ^ 31)
    (find_wp I₁ O.hosts (D := D) (key := key') (x := t + 2 ^ 31) (by evloc; exact l2) (by evloc) rfl (by evloc; rw [l0, e])
      (fun h => ⟨rfl, fun _ => ((row m₁ G₁ (.refl I₁ _ _)).mp h).2, by evloc; rw [l0, e]; exact ⟨rfl, l1, l2, l3, trivial, rfl⟩⟩)
      ⟨rfl, fun h => absurd rfl h, by evloc; rw [l0, e]; exact ⟨rfl, l1, l2, l3, trivial, rfl⟩⟩) ?_))))
  rintro _ l ⟨rfl, hit, l0, l1, l2, l3, l5, l13⟩
  refine wp_mono (gokeep_wp O ih I₁ (g.ghost.term ▸ ht) hr (S.me.trans hme) (c.step S le) hD₁ hs hsp (by omega) hk'
    (fun m' G' S' g' => (row m' G' S').mpr ⟨S'.step.grow.is hD₁, g'⟩) l0 l1 l2 l3 l5 l13 hit) ?_
  exact fun _ _ ⟨G₂, S₂, g₂⟩ => ⟨G₂, S.trans S₂ le ls, g₂⟩

theorem check_ok (ih : ∀ j < k, Infers B (IP X) j) : CheckSpec B (IP X) k := by
  intro m G t tt n E τ I D sp hI ht hr hme c hD hs hsp
  have le := Nat.le_refl (n + 1)
  have ls := Nat.le_refl sp
  have hF := c.lt
  have hF' := hF
  unfold border at hF'
  have T := hI.terms t _ ht
  obtain ⟨at0, N⟩ := (O.hosts.get hI.tabs).term t tt ht
  refine wp_seq (wp_set (wp_ite (fun h => ?_) fun _ => wp_ite (fun h => ?_) fun _ => ?_))
  · have h := h.1
    evloc at h
    refine wp_ite (fun _ => ?_) fun h0 => ?_
    · exact go_wp O ih hI ht hr hme c hD hs hsp (by evloc) (by evloc) (by evloc) (by evloc) fun _ G' _ S g _ _ _ _ => ⟨G', S, g⟩
    simp only [closedE] at h0
    evloc at h0
    refine wp_seq (key_wp O.toOuts0 hI ht hr hme c (by evloc) (by evloc) fun m₁ G₁ k₁ S₁ K => ?_)
    have S := S₁ (n + 1) sp
    have g := S.step.grow
    exact wp_mono (checkrow_wp O ih S.step.inv (g.ghost.term ▸ ht) hr (S.me.trans hme) (c.step S le) (g.is hD) hs hsp
      (g.fixed .nd (by simp) t ▸ h) (g.fixed .mk (by simp) t ▸ h0) K (by evloc) (by evloc) (by evloc) (by evloc) (by evloc))
      fun _ _ ⟨G', S', h'⟩ => ⟨G', S.trans S' le ls, h'⟩
  · evloc at h
    obtain ⟨A, v, b, rfl, hA, hv, hb⟩ := node_letE T N h
    refine wp_seq (partE_wp (t := t) (by evloc) (by decide) (wp_seq (partE_wp (t := t) (by evloc) (by decide)
      (wp_seq (partE_wp (t := t) (by evloc) (by decide) (wp_seq ?_))))))
    evloc
    refine call_eq (fun j hj => (ih j hj).letv m G _ _ A v n E τ I sp hI hA hv (fun i hi => hr i (.inl hi))
      (fun i hi => hr i (.inr (.inl hi))) hme c hs hsp) (by evloc; rfl) ?_
    rintro m₁ _ ⟨G₁, y, D₁, x, S₁, i₁, i₂, g₁, h₁, g₂, h₂, c₁⟩
    have e3 : (n + 1 + 1) % 2 ^ 64 = n + 1 + 1 := by omega
    have I₁ := S₁.step.inv
    have cn := c.step S₁ le
    refine call_eq (fun j hj => (ih j hj).check m₁ G₁ _ b (n + 1) _ _ I D sp I₁ (S₁.step.grow.ghost.term ▸ hb)
      (fun i hi => by
        cases i with
        | zero => omega
        | succ i => exact Nat.succ_lt_succ (hr i (.inr (.inr hi)))) (S₁.me.trans hme) c₁ (S₁.step.grow.is hD) hs hsp)
      (by evloc; rw [e3]; rfl) ?_
    rintro m₂ _ ⟨G₂, S₂, g₃⟩
    have S₂' := S₂.mono (Nat.le_succ (n + 1))
    have rA : ∀ i, A.reads i → i < n := fun i hi => hr i (.inl hi)
    have rv : ∀ i, v.reads i → i < n := fun i hi => hr i (.inr (.inl hi))
    have gA := g₁.sort S₂' I₁ cn rA i₂
    have gv : Got m₂ G₂ B n E τ I v (fun N => HasAll N fun W T => Fill m₂ G₂ W D₁ T) := g₂.step S₂' I₁ cn rv fun _ W s h => h.sub fun T hT => hT.back S₂.step.grow I₁.vals i₁
    refine ⟨G₂, S₁.trans S₂' le ls, Stat.letE gA.1 gv.1 g₃.1, fun N hN => (jd_let at0 (gA.2 N hN) (h₁.step S₂' I₁ cn rA) (gv.2 N hN)
      (h₂.step S₂' I₁ cn rv) (g₃.2 N (Nat.le_succ_of_le hN))).imp fun _ W s h => ?_⟩
    obtain ⟨A', v', b', rfl, h1, h2, h3⟩ := h
    exact h3.letE h1 h2
  · refine wp_seq (call_eq (fun j hj => (ih j hj).infer m G t tt n E τ I sp hI ht trivial hr hme c hs hsp) (by evloc) ?_)
    rintro m₁ r ⟨G₁, S₁, i₁, g₁⟩
    have D₁ := S₁.step.grow.is hD
    refine call_eq (fun j hj => (ih j hj).owe m₁ G₁ r D S₁.step.inv i₁ D₁) (by evloc) ?_
    rintro m₂ _ ⟨S₂, p⟩
    have S₂ := S₂ (n + 1) sp
    have g₂ := g₁.ty S₂ S₁.step.inv (c.step S₁ le) hr i₁
    exact ⟨G₁, S₁.trans S₂ le ls, g₂.1, fun N hN => (g₂.2 N hN).imp fun o W s h => h.check (p o)⟩

end Soulgem.R
