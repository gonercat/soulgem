module

public import Soulgem.Checker.Infer.CheckOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k n I J F sp g s₀ q : Nat} {m m' : Mem} {G G' : Ghost}
  {E E₂ τ : Nat → Nat} {tt ss A : Tree} {W : Named B} {t v r D : Nat} {Q : Mem → Loc → Prop} {l : Loc}

theorem close_none (ρ : Nat → Tree) (t : Tree) (h : ∀ j, ¬ t.reads j) : t.close ρ 0 = t :=
  Tree.close_closed ρ t 0 fun i hi => absurd hi (h i)

theorem FnAt.const {c : Name} {us : List RawLevel} {cps : List Name} (h : Supp B (.const c us) (A.instL cps us))
    (ht : W.HasType (.const c us) (A.instL cps us)) (hr : ∀ i, ¬ A.reads i) (hJ : G.inst J = some (cps, us)) (hs : W.Sat (.const c us)) :
    FnAt m G n A E₂ J 2 W (.const c us) := by
  have at0 : (A.instL cps us).atoms = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    have := h.atoms hx; simp [Tree.atoms] at this
  refine ⟨A.instL cps us, ⟨cps, us, fun _ => .sort .zero, hJ, fun _ _ h => h, fun i hi => absurd hi (hr i), ?_⟩, h.sat hs,
    below_of_atoms at0, by rwa [ite_eq_left rfl]⟩
  exact (close_none _ _ fun j hj => hr j ((Tree.reads_instL _ _ _ _).mp hj)).symm

theorem jd_const {c : Name} {us vs ls : List RawLevel} {ps cps : List Name} (law : ConstLaw B) (hi : G.inst I = some (ps, ls))
    (hv : List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs) (hc : Φ.typeOf c = some (cps, A)) (hl : vs.length = cps.length)
    (hr : ∀ i, ¬ A.reads i) (hJ : G.inst J = some (cps, vs)) :
    Jd m G B n E τ I (.const c us) (FnAt m G n A E₂ J 2) := by
  intro o ps' us' hi' W ρ he hs
  cases hi.symm.trans hi'
  obtain ⟨h1, h2⟩ := law c cps A vs hc hl
  have hs' : W.Sat (.const c vs) := hs
  obtain ⟨T, hT, sT, bT, h⟩ := FnAt.const (m := m) (n := n) (E₂ := E₂) h1 (h2 W.toWorld hs') hr hJ hs'
  rw [ite_eq_left rfl] at h
  obtain ⟨t', A', e1, e2, h3⟩ := h
  have e : W.tr (.const c (us.map (·.subst ps ls))) = W.tr (.const c vs) := by
    have : (us.map (·.subst ps ls)).map (·.eval W.lv) = vs.map (·.eval W.lv) := by
      clear hs hs' e1 e2 h2 h1 hl hJ hc hT
      generalize us.map (·.subst ps ls) = vs' at hv ⊢
      induction hv with
      | nil => rfl
      | cons h _ ih => simp [h W.lv, ih]
    simp only [World.tr, go]
    exact congrArg (fun us => ((trConst B W.env W.place c us).map (·.wkClosed))) this
  exact ⟨T, hT, sT, bT, by rw [ite_eq_left rfl]; exact ⟨t', A', e.trans e1, e2, h3⟩⟩

theorem jd_lamHead (hat : tt.atoms = ∅) (h : Jd m G B n E τ I tt fun W s => W.IsTyped s)
    (hv : Ok (B := B) m G (Cl m G tt E I) v) (hc : ∀ (W : Named B) T, Fill m G W v T → Cl m' G' ss E₂ J W T) :
    Jd m G B n E τ I tt (FnAt m' G' n ss E₂ J 1) := by
  intro o ps us hi W ρ he hs
  have p := h o ps us hi W ρ he hs
  obtain ⟨u, h1, h2⟩ := he.eval hi hv ⟨hs, p⟩
  obtain ⟨s', S, e, h3⟩ := p
  obtain ⟨u', e3, h5⟩ := h2.here hs _ _ e h3
  exact ⟨u, hc W u h1, h2.1.sat hs, (he.below hat).supp h2.1, by
    rw [ite_eq_right (by decide)]; exact ⟨s', u', S, e, e3, h5.left, h5.right⟩⟩

theorem HasTy.fnAt {s : Tree} (h : HasTy m G n r W s) (hq : if q = 2 then kind m r ≠ 11 else kind m r = 11)
    (hc : ∀ T, Fill m G W (if q = 2 then r else rd m .va r) T → Cl m' G' ss E₂ J W T) : FnAt m' G' n ss E₂ J q W s := by
  by_cases e : q = 2
  · subst e
    rw [ite_eq_left rfl] at hq hc
    obtain ⟨T, h1, h2, h3, h4⟩ := h.fill hq
    exact ⟨T, hc T h1, h2, h3, by rwa [ite_eq_left rfl]⟩
  · rw [ite_eq_right e] at hq hc
    rcases h with ⟨T, h1, -⟩ | ⟨-, u, h3, h5, h6, h7⟩
    · exact absurd hq h1.kind_ne
    · exact ⟨u, hc u h3, h5, h6, by rw [ite_eq_right e]; exact h7⟩

theorem Got.fnAt (S : SI m G B m' G' F sp) (hI : Inv m G B) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n)
    (f : TyFrame m G g ss.reads E₂ J) (h : Got m G B n E τ I tt fun N => FnAt m G N ss E₂ J q) :
    Got m' G' B n E τ I tt fun N => FnAt m' G' N ss E₂ J q :=
  h.step S hI c hr fun _ _ _ ⟨T, h1, h2⟩ => ⟨T, h1.fwd S.step.grow hI.vals f.frame.is, h2⟩

def Lasts (B : Blocks Φ) [Stat B] [Tabs B] (F : Nat) (U : Mem → Ghost → (Nat → Named B → Tree → Prop) → Prop) : Prop :=
  ∀ {m m' G G' sp P P'}, SI m G B m' G' F sp → Inv m G B → U m G P → (∀ N W s, P N W s → P' N W s) → U m' G' P'

theorem got_lasts (hr : ∀ i, tt.reads i → i < n) :
    Lasts B (n + 1) fun m G P => CtxOk m G n E τ I ∧ Got m G B n E τ I tt P := fun S hI h hP =>
  ⟨h.1.step S (Nat.le_refl _), h.2.step S hI h.1 hr hP⟩

variable {U : Mem → Ghost → (Nat → Named B → Tree → Prop) → Prop}

theorem Lasts.fnAt (L : Lasts B F U) (S : SI m G B m' G' F sp) (hI : Inv m G B) (f : TyFrame m G g ss.reads E₂ J)
    (h : U m G fun N => FnAt m G N ss E₂ J q) : U m' G' fun N => FnAt m' G' N ss E₂ J q :=
  L S hI h fun _ _ _ ⟨T, h1, h2⟩ => ⟨T, h1.fwd S.step.grow hI.vals f.frame.is, h2⟩

theorem FnAt.result {f : Tree} (h : FnAt m G n ss E₂ J q W f) (hq : q = 2 ∨ q = 1)
    (hv : Ok (B := B) m G (Cl m G ss E₂ J) v) (hr : if q = 1 then TypeOfOk m G B v r else r = v) : HasTy m G n r W f := by
  obtain ⟨S, hS, h⟩ := h
  rcases hq with rfl | rfl
  · simp only [Std, ite_true, show (2 : Nat) ≠ 1 by decide, ite_false] at h hr
    subst hr
    obtain ⟨hs, hb, h⟩ := h
    obtain ⟨u, h1, h2⟩ := hv.2 W S hS (h.good hs)
    exact .inl ⟨u, h1, h2.1.sat hs, hb.supp h2.1, h.red hs h2⟩
  · simp only [Std, ite_true, show (1 : Nat) ≠ 2 by decide, ite_false] at h hr
    obtain ⟨hs, hb, h⟩ := h
    obtain ⟨_, S', T, -, e2, -, h4⟩ := id h
    obtain ⟨u, h1, h2⟩ := hv.2 W S hS ⟨hs, _, _, e2, h4⟩
    have h5 := World.SameTy.of_red ⟨hs, _, _, e2, h4⟩ h2
    obtain ⟨_, u', X, -, e3, -, hu⟩ := id h5
    exact (hr W n u h1 ⟨h2.1.sat hs, _, _, e3, hu⟩ (hb.supp h2.1)).same (h.trans h5)

structure Due (U : Mem → Ghost → (Nat → Named B → Tree → Prop) → Prop) (m : Mem) (G : Ghost) (s g J q : Nat)
    (E₂ : Nat → Nat) (A b : Tree) : Prop where
  mode : q = 2 ∨ q = 1
  term : G.term s = some (if q = 2 then .pi A b else .lam A b)
  node : rd m .nd s / 2 ^ 62 = q
  frame : TyFrame m G g (if q = 2 then Tree.pi A b else .lam A b).reads E₂ J
  got : U m G fun N => FnAt m G N (if q = 2 then .pi A b else .lam A b) E₂ J q

variable (O : Outs0 B X)
include O

theorem typeAt_wp {v s g' j q' : Nat} (ht : ∀ j < k, TypeofSpec B (IP X) j) (hF : F ≤ border) (L : Lasts B F U)
    (hI : Inv m G B) (es : l s = s₀) (eg : l g' = g) (ej : l j = J) (eq : l q' = q)
    (d : g' ≠ v ∧ q' ≠ v) (hq : q = 2 ∨ q = 1) (hs : G.term s₀ = some ss) (f : TyFrame m G g ss.reads E₂ J)
    (hf : U m G fun N => FnAt m G N ss E₂ J q)
    (hQ : ∀ m' G' r l', SI m G B m' G' F g → Is m' r → (U m' G' fun N => HasTy m' G' N r) →
      l' v = r → (∀ x, x ≠ v → l' x = l x) → Q m' l') :
    wp (IP X) (fun _ => True) k (typeAt v s g' j q') Q m l := by
  have lo := f.lo
  refine wp_seq (call_eq (fun i _ => evalT_call O hI hs f hF i) (by evloc [es, eg, ej]) ?_)
  rintro m₁ u ⟨G₁, S₁, h₁⟩
  have I₁ := S₁.step.inv
  have f₁ := f.step S₁ (Nat.le_refl _)
  have g₁ := L.fnAt S₁ hI f hf
  refine wp_when (fun h => ?_) fun h => ?_ <;> evloc [d, eq] at h
  · refine wp_seq (call_eq (fun i hi => typeof_call O (ht i hi) I₁ h₁.1 (Nat.le_of_lt lo) f.hi (F := F) (by omega))
      (by evloc [d, eg]) ?_)
    rintro m₂ r ⟨G₂, S₂, h₂⟩
    refine wp_need fun h0 => ?_
    evloc at h0
    obtain ⟨i₂, h₂⟩ := h₂ h0
    have g₂ := L.fnAt S₂ I₁ f₁ g₁
    have h₃ := h₁.stepT f₁ S₂ I₁
    refine hQ m₂ G₂ r _ (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)) i₂ (L (.refl S₂.step.inv F g) S₂.step.inv g₂ fun _ _ _ p => p.result hq
      h₃ (by rw [ite_eq_left h]; exact h₂)) (by simp only [set, ite_true]) fun x hx => by simp only [set, hx, ite_false]
  · exact hQ m₁ G₁ u _ S₁ h₁.1 (L (.refl I₁ F g) I₁ g₁ fun _ _ _ p => p.result hq h₁ (by rw [ite_eq_right h])) (by simp only [set, ite_true])
      fun x hx => by simp only [set, hx, ite_false]

theorem openFn_wp {v s g' j q' : Nat} (hF : F ≤ border) (L : Lasts B F U) (hI : Inv m G B) (ev : l v = D) (eg : l g' = g) (hD : Is m D)
    (d : v ≠ s ∧ v ≠ j ∧ g' ≠ s ∧ g' ≠ j ∧ s ≠ j ∧ s ≠ g') (d' : g' ≠ v ∧ g' ≠ q' ∧ v ≠ q' ∧ q' ≠ s ∧ q' ≠ j ∧ q' ≠ g' ∧ j ≠ g')
    (hs : border ≤ g) (hsp : g ≤ 2 ^ 31) (hf : U m G fun N => HasTy m G N D)
    (hQ : ∀ m' G' s₁ g₁ J₁ q₁ E₁ A b l', SI m G B m' G' F g → g < g₁ → Due U m' G' s₁ g₁ J₁ q₁ E₁ A b →
      l' s = s₁ → l' g' = g₁ → l' j = J₁ → l' q' = q₁ → (∀ x, x ≠ v → x ≠ s → x ≠ g' → x ≠ j → x ≠ q' → l' x = l x) → Q m' l') :
    wp (IP X) (fun _ => True) k (openFn v s g' j q') Q m l := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := d'
  refine wp_seq (whnfS_wp O hI hD ev eg hs hsp (F := F) (by omega) fun m₁ G₁ r S₁ h1 h₁ => ?_)
  have I₁ := S₁.step.inv
  have g₁ : U m₁ G₁ fun N => HasTy m₁ G₁ N r := L S₁ hI hf fun _ _ _ h =>
    (h.fwd S₁.step.grow hI.vals hD).whnf (fun hk => h1 ((S₁.step.grow.kind hD).symm.trans hk)) h₁
  have fin : ∀ (q₁ w : Nat), q₁ = 2 ∨ q₁ = 1 → (if q₁ = 2 then kind m₁ r ≠ 11 else kind m₁ r = 11) →
      w = (if q₁ = 2 then r else rd m₁ .va r) → Is m₁ w → ∀ l₁ : Loc, l₁ v = w → l₁ g' = g → l₁ q' = q₁ →
      (∀ x, x ≠ v → x ≠ q' → l₁ x = l x) → wp (IP X) (fun _ => True) k (enterAt v s g' j (q₁ + 5)) Q m₁ l₁ := by
    intro q₁ w hq hk hw iw l₁ e1 e2 e3 e4
    refine enterAt_wp O (sp := g) (F := F) I₁ iw e1 e2 hq d hs hsp (by omega) fun m₂ G₂ A b g₂ S₂ t₂ f₂ lt n₂ hc => ?_
    refine hQ m₂ G₂ _ g₂ _ q₁ _ A b _ (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)) lt ⟨hq, t₂, n₂, f₂, ?_⟩ ?_ ?_ ?_ ?_ ?_
    · exact L S₂ I₁ g₁ fun _ W _ h => h.fnAt hk fun T hT => hc W T (hw ▸ hT)
    · simp only [set, d.2.2.2.2.1, d.2.2.2.2.2, ite_true, ite_false]
    · simp only [set, ite_true]
    · simp only [set, d7, ite_true, ite_false]
    · simp only [set, d4, d5, d6, ite_false, e3]
    · intro x a1 a2 a3 a4 a5
      simp only [set, a2, a3, a4, ite_false, e4 x a1 a5]
  refine wp_ite (fun h => wp_seq (wp_set (wp_seq (wp_set ?_)))) fun h => wp_seq (wp_set ?_) <;>
    evloc [isKind] at h
  · have iv : Is m₁ (rd m₁ .va r) := by
      have hk : kind m₁ r = 11 := h
      cases (I₁.vals r h₁.1).shape <;> first | assumption | omega
    refine fin 1 _ (.inr rfl) h (ite_eq_right (by decide)).symm iv _ ?_ ?_ ?_ ?_
    · evloc [d3]
    · simp only [set, d1, d2, ite_false, eg]
    · evloc [Ne.symm d3]
    · intro x a b; simp only [set, a, b, ite_false]
  · refine fin 2 _ (.inl rfl) h rfl h₁.1 _ ?_ ?_ ?_ ?_
    · simp only [set, d3, ite_true, ite_false]
    · simp only [set, d1, d2, ite_false, eg]
    · evloc
    · intro x a b; simp only [set, a, b, ite_false]

end Soulgem.R
