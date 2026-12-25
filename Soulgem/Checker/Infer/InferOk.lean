module

public import Soulgem.Checker.Infer.ExactOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k n I F sp : Nat} {m m' : Mem} {G G' : Ghost}
  {E τ : Nat → Nat} {tt e : Tree} {W : Named B} {t v r T i : Nat} {S : Name}

theorem jd_val (hat : tt.atoms = ∅) (h : Jd m G B n E τ I tt fun W s => W.IsTyped s) (hv : Ok (B := B) m G (Cl m G tt E I) v)
    (ht : TypeOfOk m G B v r) : Jd m G B n E τ I tt (HasTy m G n r) := by
  intro o ps us hi W ρ he hs
  have p := h o ps us hi W ρ he hs
  obtain ⟨u, h1, h2⟩ := he.eval hi hv ⟨hs, p⟩
  have h3 := World.SameTy.of_red ⟨hs, p⟩ h2
  obtain ⟨_, u', X, -, e, -, hu⟩ := id h3
  exact (ht W n u h1 ⟨h2.1.sat hs, u', X, e, hu⟩ ((he.below hat).supp h2.1)).same h3

theorem rd32 {b : Prop} [Decidable b] (i : Nat) : rd m (if b then .jt else .jw) i < 2 ^ 32 := by
  split <;> exact rd_lt m _ _

theorem jd_proj (hat : e.atoms = ∅) (h : Jd m G B n E τ I e (HasTy m G n T)) (hv : Ok (B := B) m G (Cl m G e E I) v)
    (hp : ∀ (W : Named B) n s, (∃ u, Fill m G W v u ∧ W.Red s u) → HasTy m G n T W s → W.Sat s → s.Below n →
      HasTy m G n r W (.proj S i s)) : Jd m G B n E τ I (.proj S i e) (HasTy m G n r) := by
  intro o ps us hi W ρ he hs
  have hs' : W.Sat ((e.instL ps us).close ρ 0) := ⟨fun c hc => hs.1 c (.inr hc), hs.2⟩
  have he' : EnvOk m G W n E τ e.reads ρ := he
  have p := h o ps us hi W ρ he' hs'
  exact hp W n _ (he'.eval hi hv ⟨hs', p.typed⟩) p hs' (he'.below hat)

theorem jd_atom (h : ∀ w : World B, w.Sat tt → w.IsTyped tt) (hc : (∃ l, tt = .sort l) ∨ ∃ l, tt = .lit l) :
    Jd m G B n E τ I tt fun W s => W.IsTyped s := by
  rcases hc with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · intro _ ps us _ W ρ _ _
    exact ⟨_, _, rfl, .sortDF⟩
  · exact fun _ _ _ _ W _ _ hs => h W.toWorld hs

theorem often_wp {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (hQ : ∀ m' l', (∀ F sp, SI m G B m' G F sp) → (∀ z, z ≠ 6 → z ≠ 7 → l' z = l z) → Q m' l') :
    wp (IP X) (fun _ => True) k typedP.often Q m l := by
  have hv := hI.vsp
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun _ => wp_seq (wp_set (wp_seq ?_))) fun _ => wp_set ?_))))
  · refine wp_ite (fun _ => wp_set ?_) fun _ => wp_set ?_ <;> refine wp_when (fun _ => wp_store ?_) fun _ => ?_
    all_goals first
      | exact hQ _ _ (fun F sp => st_SI hI (by simp only [oftenE, gap]; evloc; omega) (by simp only [oftenE, gap]; evloc; omega))
          fun z h h' => by simp only [set, h, h', ite_false]
      | exact hQ _ _ (fun F sp => .refl hI F sp) fun z h h' => by simp only [set, h, h', ite_false]
  · exact hQ _ _ (fun F sp => .refl hI F sp) fun z h h' => by simp only [set, h, h', ite_false]

variable (O : Outs B X)
include O

theorem few_wp (ih : ∀ j < k, Infers B (IP X) j) {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (ht : G.term t = some tt)
    (h : rd m .nd t < 2 ^ 62 ∨ rd m .nd t / 2 ^ 58 = 50) (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I)
    (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = sp)
    (hQ : ∀ m' G' r l', SI m G B m' G' (n + 1) sp → Is m' r → (Got m' G' B n E τ I tt fun N => HasTy m' G' N r) →
      l' 9 = r → (∀ z < 5, l' z = l z) → Q m' l') : wp (IP X) (fun _ => True) k typedP.few Q m l := by
  have le := Nat.le_refl (n + 1)
  have ls := Nat.le_refl sp
  have t31 := (hI.terms t _ ht).id
  have h1 : rd m .nd t / 2 ^ 62 ≠ 1 := by omega
  refine wp_seq (call_eq (fun j _ => exact_ok O.toOuts0 hI ht hr c (k := j)) (by evloc; rw [l0, l1]) ?_)
  rintro m₁ key ⟨G₁, S₁, K₁⟩
  have S := S₁ (n + 1) sp
  have I₁ := S.step.inv
  have row : ∀ m' G' r, SI m₁ G₁ B m' G' (n + 1) sp → (RowOk m' G' B (t + 2 ^ 31) key r ↔ Is m' r ∧ Got m' G' B n E τ I tt
      fun N => HasTy m' G' N r) := fun m' G' r S' => by
    have T := S.trans S' le ls
    have g := T.step.grow
    have := (K₁.step S'.step.grow).row (r := r) S'.step.inv (g.ghost.term ▸ ht) (c.step T le) hr
    rwa [RowP.ty (g.fixed .nd (by simp) t ▸ h1)] at this
  have e : (t + 2 ^ 31) % 2 ^ 64 = t + 2 ^ 31 := by omega
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  evloc
  rw [l0, e]
  generalize (_ : Nat) / 2 ^ 48 = ix
  refine wp_ite (fun ⟨a1, a2⟩ => wp_set ?_) fun _ => ?_
  · evloc at a1
    evloc at a2
    have := ((O.hosts.get I₁.tabs).kept ix).2
    rw [a1, a2] at this
    obtain ⟨i₁, g₁⟩ := (row m₁ G₁ _ (.refl I₁ _ _)).mp this
    evloc
    exact hQ m₁ G₁ _ _ S i₁ g₁ (by evloc) fun z hz => by simp only [set]; repeat rw [ite_eq_right (by omega)]
  · refine wp_seq (call_eq (fun j hj => (ih j hj).inferapp m₁ G₁ t tt n E τ I sp I₁ (S.step.grow.ghost.term ▸ ht)
      (by show rd m₁ .nd t < _ ∨ rd m₁ .nd t / _ = _; rw [S.step.grow.fixed .nd (by simp) t]; exact h) hr (S.me.trans hme) (c.step S le) hs hsp) (by evloc; rw [l0, l1, l2]) ?_)
    rintro m₂ r ⟨G₂, S₂, i₂, g₂⟩
    have I₂ := S₂.step.inv
    have kl : key ≤ ser m₂ := by obtain ⟨_, hk⟩ := K₁.step S₂.step.grow; exact (I₂.hist _ _ hk).2.1
    refine wp_seq (wp_need fun _ => wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))) <;> evloc
    have S₃ := kept_SI O.hosts I₂ (i := ix) (F := n + 1) (sp := sp) (show t + 2 ^ 31 < 2 ^ 32 by omega) kl (I₂.lt32 i₂)
      ((row m₂ G₂ r S₂).mpr ⟨i₂, g₂⟩)
    exact hQ _ G₂ r _ ((S.trans S₂ le ls).trans S₃ le ls) (S₃.step.grow.is i₂) (g₂.ty S₃ I₂ (c.step (S.trans S₂ le ls) le) hr i₂) (by evloc)
      fun z hz => by simp only [set]; repeat rw [ite_eq_right (by omega)]

theorem lamTy_wp {x y sp : Nat} {Q : Mem → Loc → Prop} {l : Loc} (ih : ∀ j < k, Infers B (IP X) j) (hI : Inv m G B) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = sp) (d : 0 ≠ y ∧ 1 ≠ y ∧ 2 ≠ y)
    (hQ : ∀ m' G' r l', SI m G B m' G' (n + 1) sp → Is m' r → (Got m' G' B n E τ I tt fun N => HasTy m' G' N r) →
      l' x = r → (∀ z, z ≠ x → z ≠ y → l' z = l z) → Q m' l') : wp (IP X) (fun _ => True) k (lamTy x y) Q m l := by
  have le := Nat.le_refl (n + 1)
  have ls := Nat.le_refl sp
  have hF' := c.lt
  unfold border at hF' hs
  obtain ⟨at0, -⟩ := (O.hosts.get hI.tabs).term t tt ht
  refine wp_seq (call_eq (fun j hj => (ih j hj).lamok m G t tt n E τ I sp hI ht hr hme c hs hsp) (by evloc [l0, l1, l2]) ?_)
  rintro m₁ _ ⟨G₁, S₁, g₁, -⟩
  have c₁ := c.step S₁ le
  refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 S₁.step.inv (S₁.step.grow.ghost.term ▸ ht) hr c₁ hs hsp j)
    (by simp only [me]; evloc [l0, l1, l2, d.1, d.2.1, d.2.2]; rw [S₁.me, hme]) ?_)
  rintro m₂ v ⟨G₂, S₂, h₂⟩
  refine wp_seq (call_eq (fun j _ => typeof_call O.toOuts0 (O.typeof j) S₂.step.inv h₂.1 hs hsp (F := n + 1) (by omega))
    (by evloc [l2, d.2.2]) ?_)
  rintro m₃ r ⟨G₃, S₃, h₃⟩
  refine wp_need fun h0 => ?_
  evloc at h0
  obtain ⟨h4, h5⟩ := h₃ h0
  have g₃ : Got m₃ G₃ B n E τ I tt fun _ W s => W.IsTyped s := g₁.step (S₂.trans S₃ le ls) S₁.step.inv c₁ hr fun _ _ _ => id
  exact hQ m₃ G₃ r _ ((S₁.trans S₂ le ls).trans S₃ le ls) h4
    ⟨g₃.1, fun N hN => jd_val at0 (g₃.2 N hN) (h₂.step S₃ S₂.step.inv (c₁.step S₂ le) hr) h5⟩ (by simp only [set, ite_true])
    fun z h h' => by simp only [set, h, h', ite_false]

theorem infer_ok (ih : ∀ j < k, Infers B (IP X) j) : InferSpec B (IP X) k := by
  intro m G t tt n E τ I sp hI ht _ hr hme c hs hsp
  have le := Nat.le_refl (n + 1)
  have ls := Nat.le_refl sp
  have hF := c.lt
  have hF' := hF
  unfold border at hF'
  have T := hI.terms t _ ht
  have t31 := T.id
  obtain ⟨at0, N⟩ := (O.hosts.get hI.tabs).term t tt ht
  have en : (n + 1 + 2 ^ 64 - 1) % 2 ^ 64 = n := by omega
  refine wp_seq (wp_set (wp_ite (fun h => ?_) fun h48 => wp_ite (fun h => ?_) fun h62 => ?_))
  · simp only [isVar] at h
    evloc at h
    obtain rfl := node_var T h
    have hi := hr _ rfl
    have h31 : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    refine wp_set ?_
    simp only [varTy, idxE]; evloc
    rw [show ((n + 1 + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - rd m .nd t / 2 ^ 27 % 2 ^ 31) % 2 ^ 64 = n - idxOf (rd m .nd t) by
      unfold idxOf at *; omega, c.ty _ hi]
    exact ⟨G, .refl hI _ _, (c.is _ hi).2, Stat.bvar _ c.inst, fun N _ => jd_var⟩
  · exact lamTy_wp O ih hI ht hr hme c hs hsp (by evloc) (by evloc) (by evloc) (by decide) fun m₁ G₁ r l' S₁ i₁ g₁ e _ =>
      ⟨G₁, S₁, by rw [e]; exact i₁, by rw [e]; exact g₁⟩
  simp only [isVar] at h48
  evloc at h48
  simp only [closedE] at h62
  evloc at h62
  replace h62 : rd m .nd t / 2 ^ 62 = 1 → rd m .mk t % 2 ^ 31 = 0 := fun a => Classical.not_not.mp fun b => h62 ⟨a, b⟩
  refine wp_seq (key_wp O.toOuts0 hI ht hr hme c (by evloc) (by evloc) fun m₁ G₁ key S₁ K => ?_)
  generalize hl : set (set _ 4 _) 5 key = l
  have l0 : l 0 = t := by rw [← hl]; evloc
  have l1 : l 1 = n + 1 := by rw [← hl]; evloc
  have l2 : l 2 = sp := by rw [← hl]; evloc
  have l5 : l 5 = key := by rw [← hl]; evloc
  have I₁ := (S₁ 0 0).step.inv
  have g₁ := (S₁ 0 0).step.grow
  have ht₁ : G₁.term t = some tt := g₁.ghost.term ▸ ht
  have c₁ := c.step (S₁ (n + 1) 0) le
  have nd₁ := g₁.fixed .nd (by simp) t
  have lam₁ : rd m₁ .nd t / 2 ^ 62 = 1 → rd m₁ .mk t % 2 ^ 31 = 0 := by rw [nd₁, g₁.fixed .mk (by simp) t]; exact h62
  have R := O.hosts.get I₁.tabs
  have hit : ∀ r, RowOk m₁ G₁ B t key r → ∃ G', SI m G B m₁ G' (n + 1) sp ∧ Is m₁ r ∧
      Got m₁ G' B n E τ I tt fun N => HasTy m₁ G' N r := fun r h =>
    ⟨G₁, S₁ _ _, by
      have h := (K.row I₁ ht₁ at0 c₁ hr).mp h
      rwa [RowQ.ty lam₁] at h⟩
  have go : ∀ l' : Loc, l' 0 = t → l' 1 = n + 1 → l' 2 = sp → l' 5 = key →
      wp (IP X) (fun _ => True) k (.call 0 .typed [&0, &1, &2, &5, &6]) (fun m' l => ∃ G', SI m G B m' G' (n + 1) sp ∧ Is m' (l 0) ∧
        Got m' G' B n E τ I tt fun N => HasTy m' G' N (l 0)) m₁ l' := fun l' e0 e1 e2 e5 =>
    call_eq (fun j hj => (ih j hj).typed m₁ G₁ t tt n E τ I sp key (l' 6) I₁ ht₁ (nd₁ ▸ h48) lam₁ hr
      ((S₁ 0 0).me.trans hme) c₁ hs hsp K) (by evloc [e0, e1, e2, e5])
      fun m₂ r ⟨G₂, S₂, h⟩ => ⟨G₂, (S₁ _ _).trans S₂ le ls, h⟩
  refine wp_seq (wp_set ?_)
  generalize Exp.eval m₁ l (.shr 48 (.mul (cell &0 &5) #k1)) = ix
  refine wp_ite (fun ⟨h1, h2⟩ => wp_set ?_) fun _ => go _ (by evloc; exact l0) (by evloc; exact l1) (by evloc; exact l2) (by evloc; exact l5)
  evloc at h1
  evloc at h2
  evloc
  have := (R.kept ix).2
  rw [h1, h2, l0, l5] at this
  exact hit _ this

theorem typed_ok (ih : ∀ j < k, Infers B (IP X) j) : TypedSpec B (IP X) k := by
  intro m G t tt n E τ I sp key row hI ht h48 h62 hr hme c hs hsp K
  have le := Nat.le_refl (n + 1)
  have ls := Nat.le_refl sp
  have hF := c.lt
  have hF' := hF
  unfold border at hF'
  have T := hI.terms t _ ht
  have t31 := T.id
  obtain ⟨at0, N⟩ := (O.hosts.get hI.tabs).term t tt ht
  have e1 : (n + 1 + 1) % 2 ^ 64 = n + 1 + 1 := by omega
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₁ l => ∃ G₁ r, SI m G B m₁ G₁ (n + 1) sp ∧ Is m₁ r ∧
    (Got m₁ G₁ B n E τ I tt fun N => HasTy m₁ G₁ N r) ∧ l 0 = t ∧ l 3 = key ∧ l 4 = row ∧ l 9 = r) ?_ ?_)))
  · refine wp_ite (fun h => ?_) fun h => wp_ite (fun h1 => ?_) fun h1 => wp_ite (fun h2 => ?_) fun h2 => wp_ite (fun h3 => ?_) fun h3 => wp_ite (fun h4 => ?_) fun h4 => ?_
    · simp only [Cnd.holds] at h
      evloc at h
      refine wp_seq (often_wp hI fun m₀ l' S₀ e₀ => ?_)
      have S₀ := S₀ (n + 1) sp
      have h : rd m₀ .nd t < 2 ^ 62 ∨ rd m₀ .nd t / 2 ^ 58 = 50 := by rw [S₀.step.grow.fixed .nd (by simp) t]; exact h.imp (fun h => by omega) id
      have ht₀ : G.term t = some tt := ht
      have l0 := e₀ 0 (by decide) (by decide)
      have l1 := e₀ 1 (by decide) (by decide)
      have l2 := e₀ 2 (by decide) (by decide)
      have l3 := e₀ 3 (by decide) (by decide)
      have l4 := e₀ 4 (by decide) (by decide)
      evloc at l0 l1 l2 l3 l4
      refine wp_ite (fun _ => few_wp O ih S₀.step.inv ht₀ h hr (S₀.me.trans hme) (c.step S₀ le) hs hsp l0 l1 l2
        fun m₁ G₁ r l'' S₁ i₁ g₁ e e' => ⟨G₁, r, S₀.trans S₁ le ls, i₁, g₁, (e' 0 (by decide)).trans l0, (e' 3 (by decide)).trans l3,
          (e' 4 (by decide)).trans l4, e⟩) fun _ => ?_
      refine call_eq (fun j hj => (ih j hj).inferapp m₀ G t tt n E τ I sp S₀.step.inv ht₀ h hr (S₀.me.trans hme) (c.step S₀ le) hs hsp)
        (by evloc; rw [l0, l1, l2]) ?_
      rintro m₁ r ⟨G₁, S₁, i₁, g₁⟩
      exact ⟨G₁, r, S₀.trans S₁ le ls, i₁, g₁, by evloc; exact l0, by evloc; exact l3, by evloc; exact l4, by evloc⟩
    · exact lamTy_wp O ih hI ht hr hme c hs hsp (by evloc) (by evloc) (by evloc) (by decide) fun m₁ G₁ r l' S₁ i₁ g₁ e e' =>
        ⟨G₁, r, S₁, i₁, g₁, (e' 0 (by decide) (by decide)).trans (by evloc), (e' 3 (by decide) (by decide)).trans (by evloc),
          (e' 4 (by decide) (by decide)).trans (by evloc), e⟩
    · simp only [isPi] at h2
      evloc at h2
      obtain ⟨A, b, rfl, hA, hb⟩ := node_pi T N h2
      have rA : ∀ i, A.reads i → i < n := fun i hi => hr i (.inl hi)
      have rb : ∀ i, b.reads i → i < n + 1 := fun i hi => by
        cases i with
        | zero => omega
        | succ i => exact Nat.succ_lt_succ (hr i (.inr hi))
      refine wp_seq (call_eq (fun j hj => (ih j hj).sort m G _ A n E τ I sp hI hA trivial rA hme c hs hsp)
        (by simp only [fnE]; evloc; rfl) ?_)
      rintro m₁ x ⟨G₁, S₁, i₁, g₁⟩
      have c₁ := c.step S₁ le
      have t₁ := S₁.step.grow.ghost.term
      refine wp_seq (call_eq (fun j hj => (ih j hj).pushvar m₁ G₁ _ A n E τ I sp S₁.step.inv (t₁ ▸ hA) rA (S₁.me.trans hme) c₁ hs hsp)
        (by simp only [fnE]; evloc; rfl) ?_)
      rintro m₂ y ⟨G₂, D, S₂, i₂, d₂, v₂, h₂, c₂⟩
      have T₂ := S₁.trans S₂ le ls
      have t₂ := T₂.step.grow.ghost.term
      refine wp_seq (call_eq (fun j hj => (ih j hj).sort m₂ G₂ _ b (n + 1) _ _ I sp T₂.step.inv (t₂ ▸ hb) trivial rb
        (T₂.me.trans hme) c₂ hs hsp) (by simp only [argE]; evloc; rw [e1]; rfl) ?_)
      rintro m₃ z ⟨G₃, S₃, i₃, g₃⟩
      have S₃' := S₃.mono (Nat.le_succ _)
      have K₃ := S₃.step.grow
      have U₂ := S₂.trans S₃' le ls
      have x₃ := U₂.step.grow.is i₁
      refine call_eq (fun j _ => (O.imax j m₃ G₃ x z S₃.step.inv x₃ i₃).apart O.spares) (by evloc) ?_
      rintro m₄ r ⟨⟨G₄, S₄, i₄, h₄⟩, a₄⟩
      have S₄ : ∀ F sp, SI m₃ G₃ B m₄ G₄ F sp := fun F sp => .all S₄ a₄
      have U₃ := S₃.trans (S₄ _ _) (Nat.le_refl _) ls
      have U₃' := U₃.mono (Nat.le_succ _)
      have K₃₄ := U₃.step.grow
      have gA := g₁.sort (S₂.trans U₃' le ls) S₁.step.inv c₁ rA i₁
      have gb := g₃.sort (S₄ 0 0) S₃.step.inv (c₂.step S₃ (Nat.le_refl _)) rb i₃
      exact ⟨G₄, r, S₁.trans (S₂.trans U₃' le ls) le ls, i₄, ⟨Stat.pi gA.1 gb.1, fun N hN => jd_pi hN at0 (gA.2 N hN)
        (h₂.step U₃' T₂.step.inv (c.step T₂ le) rA)
        ⟨(K₃₄.kind i₂).trans v₂.1, (K₃₄.va i₂).trans v₂.2.1, (K₃₄.vb i₂).trans v₂.2.2⟩ (gb.2 _ (Nat.le_refl _)) h₄⟩,
        by evloc, by evloc, by evloc, by evloc⟩
    · evloc at h3
      obtain ⟨A, v, b, rfl, hA, hv, hb⟩ := node_letE T N h3
      refine wp_seq (partE_wp (t := t) (by evloc) (by decide) (wp_seq (partE_wp (t := t) (by evloc) (by decide)
        (wp_seq (partE_wp (t := t) (by evloc) (by decide) (wp_seq ?_))))))
      evloc
      have rA : ∀ i, A.reads i → i < n := fun i hi => hr i (.inl hi)
      have rv : ∀ i, v.reads i → i < n := fun i hi => hr i (.inr (.inl hi))
      refine call_eq (fun j hj => (ih j hj).letv m G _ _ A v n E τ I sp hI hA hv rA rv hme c hs hsp) (by evloc; rfl) ?_
      rintro m₁ _ ⟨G₁, y, D₁, x, S₁, i₁, i₂, g₁, h₁, g₂, h₂, c₁⟩
      have I₁ := S₁.step.inv
      have cn := c.step S₁ le
      refine call_eq (fun j hj => (ih j hj).infer m₁ G₁ _ b (n + 1) _ _ I sp I₁ (S₁.step.grow.ghost.term ▸ hb) trivial
        (fun i hi => by
          cases i with
          | zero => omega
          | succ i => exact Nat.succ_lt_succ (hr i (.inr (.inr hi)))) (S₁.me.trans hme) c₁ hs hsp)
        (by evloc; rw [e1]; rfl) ?_
      rintro m₂ r ⟨G₂, S₂, i₃, g₃⟩
      have S₂' := S₂.mono (Nat.le_succ (n + 1))
      have gA := g₁.sort S₂' I₁ cn rA i₂
      have gv : Got m₂ G₂ B n E τ I v (fun N => HasAll N fun W T => Fill m₂ G₂ W D₁ T) := g₂.step S₂' I₁ cn rv
        fun _ W s h => h.sub fun T hT => hT.back S₂.step.grow I₁.vals i₁
      refine ⟨G₂, r, S₁.trans S₂' le ls, i₃, ⟨Stat.letE gA.1 gv.1 g₃.1, fun N hN => (jd_let at0 (gA.2 N hN)
        (h₁.step S₂' I₁ cn rA) (gv.2 N hN) (h₂.step S₂' I₁ cn rv) (g₃.2 N (Nat.le_succ_of_le hN))).imp fun _ W s h => ?_⟩,
        by evloc, by evloc, by evloc, by evloc⟩
      obtain ⟨A', v', b', rfl, h1, h2, h3⟩ := h
      exact h3.letE h1 h2
    · evloc at h4
      obtain ⟨S, i, e, rfl, he⟩ : ∃ S i e, tt = .proj S i e ∧
          G.term (rd m (if t < 2 ^ 30 then .jt else .jw) (idxOf (rd m .nd t) * 3 + 2)) = some e := by
        cases N with
        | proj _ h => exact ⟨_, _, _, rfl, h⟩
        | _ => omega
      have re : ∀ i, e.reads i → i < n := hr
      refine wp_seq (partE_wp (t := t) (by evloc) (by decide) (wp_seq ?_))
      evloc
      refine call_eq (fun j hj => (ih j hj).infer m G _ e n E τ I sp hI he trivial re hme c hs hsp) (by evloc) ?_
      rintro m₁ T₁ ⟨G₁, S₁, i₁, g₁⟩
      have c₁ := c.step S₁ le
      have ht₁ : G₁.term t = some (.proj S i e) := S₁.step.grow.ghost.term ▸ ht
      have nd₁ := S₁.step.grow.fixed .nd (by simp) t
      refine wp_seq (call_eq (fun j _ => (O.help j).see m₁ G₁ t _ I S₁.step.inv ht₁ (S₁.me.trans hme) c₁.inst (by rw [nd₁]; omega))
        (by evloc) ?_)
      rintro m₂ _ ⟨G₂, S₂, h₂⟩
      have S₂ := S₂ (n + 1) sp
      have T₂ := S₁.trans S₂ le ls
      have c₂ := c.step T₂ le
      have g₂ := g₁.ty S₂ S₁.step.inv c₁ re i₁
      have i₂ := S₂.step.grow.is i₁
      have he₂ : G₂.term _ = some e := T₂.step.grow.ghost.term ▸ he
      refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 S₂.step.inv he₂ re c₂ hs hsp j)
        (by simp only [me]; evloc; rw [T₂.me, hme]) ?_)
      rintro m₃ v ⟨G₃, S₃, h₃⟩
      have T₃ := T₂.trans S₃ le ls
      have i₃ := S₃.step.grow.is i₂
      have nd₃ := T₃.step.grow.fixed .nd (by simp) t
      obtain ⟨p1, p2⟩ : G₃.name (pcell m₃ t 0) = some S ∧ pcell m₃ t 1 = i := by
        cases (S₃.step.inv.terms t _ (T₃.step.grow.ghost.term ▸ ht)).node with
        | proj _ h1 h2 => exact ⟨h1, h2⟩
      unfold pcell at p1 p2
      rw [nd₃] at p1 p2
      refine wp_seq (partE_wp (t := t) (by evloc) (by decide) (wp_seq (partE_wp (t := t) (by evloc) (by decide) ?_)))
      evloc
      refine call_eq (fun j _ => (O.projty j m₃ G₃ _ S i v T₁ sp S₃.step.inv p1 (rd32 _) (p2 ▸ rd32 _) h₃.1 i₃
        hs hsp).apart O.spares) (by evloc; rw [p2]) ?_
      rintro m₄ r ⟨⟨G₄, S₄, i₄, h₄⟩, a₄⟩
      have S₄ : SI m₃ G₃ B m₄ G₄ (n + 1) sp := .high S₄ a₄ (by omega)
      have S₂₄ := S₃.trans S₄ le ls
      have g₄ := g₂.ty S₂₄ S₂.step.inv c₂ re i₂
      exact ⟨G₄, r, T₃.trans S₄ le ls, i₄, ⟨S₂₄.seen _ _ (h₂ fun _ _ _ h => by cases h; exact S₂.seen _ _ g₁.1), fun N hN =>
        jd_proj at0 (g₄.2 N hN) (h₃.step S₄ S₃.step.inv (c₂.step S₃ le) re) h₄⟩, by evloc, by evloc, by evloc, by evloc⟩
    · evloc at h
      evloc at h1
      simp only [isPi] at h2
      evloc at h2
      evloc at h3
      evloc at h4
      have hk : rd m .nd t / 2 ^ 58 = 49 ∨ 52 < rd m .nd t / 2 ^ 58 ∧ rd m .nd t / 2 ^ 62 = 3 := by
        have := rd_lt m .nd t
        have : Col.size .nd = 2 ^ 64 := rfl
        omega
      have hc : (∃ l, tt = .sort l) ∨ ∃ l, tt = .lit l := by
        cases N with
        | sort => exact .inl ⟨_, rfl⟩
        | lit => exact .inr ⟨_, rfl⟩
        | _ => omega
      refine wp_seq (call_eq (fun j _ => (O.help j).see m G t _ I hI ht hme c.inst (by omega)) (by evloc) ?_)
      rintro m₁ _ ⟨G₁, S₁, h₁⟩
      have S₁ := S₁ (n + 1) sp
      have c₁ := c.step S₁ le
      have s₁ := h₁ fun _ _ _ e => by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases e
      refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 S₁.step.inv (S₁.step.grow.ghost.term ▸ ht) hr c₁ hs hsp j)
        (by simp only [me]; evloc; rw [S₁.me, hme]) ?_)
      rintro m₂ v ⟨G₂, S₂, h₂⟩
      refine wp_seq (call_eq (fun j _ => typeof_call O.toOuts0 (O.typeof j) S₂.step.inv h₂.1 hs hsp (F := n + 1) (by omega)) (by evloc) ?_)
      rintro m₃ r ⟨G₃, S₃, h₃⟩
      refine wp_need fun h0 => ?_
      evloc at h0
      obtain ⟨h5, h6⟩ := h₃ h0
      have S₂₃ := S₂.trans S₃ le ls
      have at' : ∀ w : World B, w.Sat tt → w.IsTyped tt := fun w hw => by
        rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨_, _, rfl, .sortDF⟩
        · exact O.lit s₁ w hw
      exact ⟨G₃, r, S₁.trans S₂₃ le ls, h5, ⟨S₂₃.seen _ _ s₁, fun N _ => jd_val at0 (jd_atom at' hc)
        (h₂.step S₃ S₂.step.inv (c₁.step S₂ le) hr) h6⟩, by evloc, by evloc, by evloc, by evloc⟩
  rintro m₁ l ⟨G₁, r, S₁, i₁, g₁, l0, l3, l4, l9⟩
  have I₁ := S₁.step.inv
  have c₁ := c.step S₁ le
  have K₁ := K.step S₁.step.grow
  have ht₁ : G₁.term t = some tt := S₁.step.grow.ghost.term ▸ ht
  have R := (K₁.row I₁ ht₁ at0 c₁ hr).mpr (by
    rw [RowQ.ty (by rw [S₁.step.grow.fixed .nd (by simp) t, S₁.step.grow.fixed .mk (by simp) t]; exact h62)]; exact ⟨i₁, g₁⟩)
  have kl : key ≤ ser m₁ := by obtain ⟨_, _, h, _⟩ := K₁; exact (I₁.hist _ _ h).2.1
  have r32 := I₁.lt32 i₁
  have fin : ∀ m₂, SI m₁ G₁ B m₂ G₁ (n + 1) sp → ∃ G', SI m G B m₂ G' (n + 1) sp ∧ Is m₂ r ∧
      Got m₂ G' B n E τ I tt fun N => HasTy m₂ G' N r := fun m₂ S₂ =>
    ⟨G₁, S₁.trans S₂ le ls, S₂.step.grow.is i₁, g₁.ty S₂ I₁ c₁ hr i₁⟩
  refine wp_seq (wp_seq (wp_need fun _ => wp_seq (wp_store (wp_seq (wp_store (wp_store (wp_set ?_))))))) <;> evloc
  rw [l0, l3, l4, l9]
  exact fin _ (kept_SI O.hosts I₁ (idx32 t31) kl r32 R)

end Soulgem.R
