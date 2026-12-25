module

public import Soulgem.Checker.Blocks.BlkTypes

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

def Targets (T : Nat → Option Tree) (b : Nat → Nat) (K : Nat) : Prop := ∀ s < b (K + 3), ∀ c < b (b (K + 4) + 16 * s + 3),
  let c := b (b (K + 4) + 16 * s + 4) + 16 * c
  tmAt T (b (c + 3)) = (Tree.bvar (b c + (b (K + 3) - 1 - s))).apps (argsOf (b (b (K + 4) + 16 * s + 1)) (tmAt T (b (c + 3))))

theorem GroupSays.targets {T : Nat → Option Tree} {q d K r u : Nat} {Γ : List Tree} (h : GroupSays B ps us I T b q d (b (K + 3)) (b (K + 4)) r u Γ m G) :
    Targets T b K := by
  cases d with
  | zero => exact h.elim
  | succ d => exact fun s hs c hc => (h s hs c hc).target.1

theorem GroupSays.apart {T : Nat → Option Tree} {q d nt p r u g : Nat} {Γ : List Tree} (h : GroupSays B ps us I T b q d nt p r u (Γ ++ boundAt T b nt p) m G)
    (hr : ∀ s < nt, b (r + Γ.length + s) = codeOf (g + 1) s) : ∀ s < nt, ∀ c < b (p + 16 * s + 3), ∀ i < b (b (p + 16 * s + 4) + 16 * c),
    TypesUnread T b i nt (b (b (b (p + 16 * s + 4) + 16 * c + 2) + i)) := by
  intro s hs c hc i hi
  cases d with
  | zero => exact h.elim
  | succ d =>
  have C := h s hs c hc
  dsimp only at C
  generalize b (p + 16 * s + 4) + 16 * c = c at *
  have F := C.forms i hi
  have hl : (teleAt T b (b (c + 1)) (b c)).length = b c := by simp [teleAt]
  have hk : (Γ ++ boundAt T b nt p ++ ((teleAt T b (b (c + 1)) (b c)).map Prod.fst).take i).length = Γ.length + nt + i := by
    simp only [List.length_append, List.length_take, List.length_map, hl, boundAt_length]; omega
  have two : ∀ y, Γ.length ≤ y → y < Γ.length + nt → 2 ≤ b (b (c + 4) + y) := fun y h1 h2 => by
    rw [C.outer y (by simp only [List.length_append, boundAt_length]; omega), show r + y = r + Γ.length + (y - Γ.length) by omega, hr _ (by omega), codeOf]
    omega
  have low : ∀ {e j t}, e ≤ 2 → OnlyAt b (Γ.length + nt + i) (b (c + 4)) e (Γ.length + nt + i + j) t → ∀ x, i + j ≤ x → x < i + j + nt → ¬ t.reads x := by
    intro e j t he h x h1 h2
    have := h (Γ.length + nt + i + j - 1 - x) (by omega) (Nat.le_trans he (two _ (by omega) (by omega)))
    rwa [show Γ.length + nt + i + j - 1 - (Γ.length + nt + i + j - 1 - x) = x by omega] at this
  have hE := F.kind
  have hP := fun j hj => (F.pis j hj).1.2
  rw [hk] at hE hP
  refine ⟨fun j hj => low (by decide) (hP j hj), fun h0 a ha => low (Nat.le_refl _) ?_⟩
  unfold EndSays at hE
  generalize b (b (b (c + 2) + i) + 4) = x at *
  match x with
  | 0 => exact absurd rfl h0
  | 1 => exact hE.2.2.2.2.1 a ha
  | x + 2 => exact hE.1.2.2.1 a ha

def RecordShows (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (q : Nat) (T : Nat → Option Tree)
    (P : Fn → Stmt) (rec : Stmt) : Prop :=
  ∀ (n : Nat) (m : Mem) (G : Ghost) (l : Loc) (As : List Tree) (K g : Nat) (Q : Mem → Loc → Prop), In B ps us I b As m G → G.term = T →
    l 0 = K → l 4 = q → l 5 = b (q + 7) + 16 * g → K < 2 ^ 32 → g < b (q + 6) → b K = b (b (q + 7) + 16 * g) →
    b (K + 1) = b (b (q + 7) + 16 * g + 1) → b (K + 3) = b (b (q + 7) + 16 * g + 3) →
    (∀ l', (∀ y < 8, l' y = l y) → (Targets T b K → RecordOk Φ ps us (instAt T b K)) →
      HeadsOk Φ ps us (instAt T b K) (fun s => tmAt T (b (b (K + 6) + s))) (fun s => b (b (K + 4) + 16 * s + 1)) (lvAt T (b (q + 5))) → Q m l') →
    wp P (fun _ => True) n rec Q m l

def GroupCalls (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (q : Nat) (T : Nat → Option Tree)
    (d : Nat) (P : Fn → Stmt) (n : Nat) : Prop :=
  ∀ m G Γ nt p r u, In B ps us I b Γ.reverse m G → G.term = T → nt < 2 ^ 32 → p < 2 ^ 32 → r < 2 ^ 32 →
    Runs P n .bgroup ([nt, p, r, u, Γ.length, q]) m fun m' x => x = Γ.length ∧ Ends B ps us I b m G Γ.reverse (GroupSays B ps us I T b q d nt p r u Γ) m'

theorem wp_place (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} {q K g r d : Nat} {rec : Stmt}
    (hR : RecordShows B ps us I b q G.term P rec) (D : ∀ k < n, GroupCalls B ps us I b q G.term d P k)
    (h : In B ps us I b Γ.reverse m G) (h0 : l 0 = K) (h1 : l 1 = g) (h2 : l 2 = Γ.length) (h3 : l 3 = r) (h4 : l 4 = q)
    (hK : K < 2 ^ 32) (hg : g < 2 ^ 32) (hr : r < 2 ^ 32) (hq : q < 2 ^ 32) :
    wp P (fun _ => True) n (bplaceP rec) (fun m' l' => l' 0 = Γ.length ∧ Ends B ps us I b m G Γ.reverse (PlaceDeep B ps us I G.term b q d r Γ K g) m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  have ad : ∀ x i, x < 2 ^ 41 → i < 16 → (x + i) % 2 ^ 64 = x + i := fun x i _ _ => by omega
  have q1 := b32 (q + 1); have q3 := b32 (q + 3); have q7 := b32 (q + 7)
  obtain ⟨J, hJ⟩ : ∃ J, J = b (q + 7) + 16 * g := ⟨_, rfl⟩
  have e5 : (nth (at' (&4) 7) (&1)).eval m l = J := by
    simp only [Exp.eval, h4, h1, h.bs, ad q 7 (by omega) (by decide)]; omega
  have e6 : (at' (&4) 1 ⊞ at' (&4) 3).eval m (set l 5 J) = b (q + 1) + b (q + 3) := by
    simp only [Exp.eval, set, h4, h.bs, ad q 1 (by omega) (by decide), ad q 3 (by omega) (by decide), Nat.reduceEqDiff, ite_false]; omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hc => wp_seq (wp_set (wp_seq ?_)))))))
  rw [e5, e6] at hc ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  have aK := fun i hi => ad K i (by omega) hi
  have aJ := fun i hi => ad J i (by omega) hi
  simp only [Cnd.holds, Exp.eval, set, h0, h1, h2, h4, h.bs, aK, aJ, ad q 6 (by omega) (by decide), Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at c1 c2 c3 c4 c5 c6 c7 c8
  have e7 : (&2 ⊟ &6 : Exp).eval m (set (set l 5 J) 6 (b (q + 1) + b (q + 3))) = Γ.length - (b (q + 1) + b (q + 3)) := by
    simp only [Exp.eval, set, h2, Nat.reduceEqDiff, ite_true, ite_false]; omega
  rw [e7]
  generalize hl₀ : set (set (set l 5 J) 6 (b (q + 1) + b (q + 3))) 7 (Γ.length - (b (q + 1) + b (q + 3))) = l₀
  have L : l₀ 0 = K ∧ l₀ 1 = g ∧ l₀ 2 = Γ.length ∧ l₀ 3 = r ∧ l₀ 4 = q ∧ l₀ 5 = J ∧ l₀ 6 = b (q + 1) + b (q + 3) ∧
      l₀ 7 = Γ.length - (b (q + 1) + b (q + 3)) := by
    subst hl₀; simp [set, h0, h1, h2, h3, h4]
  clear hl₀ h0 h1 h2 h3 h4 e5 e6 e7
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := L
  refine wp_close N h.inv h.bs h.me h.inst a0 a2 a3 a4 a5 a6 a7 (by omega) (by omega) (by omega) hK hr hq (by omega) fun l₁ V₁ hparams => wp_seq ?_
  refine wp_alike N h.inv h.bs (K := K) (J := J) (by rw [V₁ 0 (by decide), a0]) (by rw [V₁ 5 (by decide), a5]) (V₁ 7 (by decide)) hK (by omega) c4
    fun l₂ V₂ hforms => wp_seq ?_
  rw [a7] at hforms
  have W₂ : ∀ y < 8, l₂ y = l₀ y := fun y hy => (V₂ y hy).trans (V₁ y hy)
  refine hR n m G l₂ Γ.reverse K g _ h rfl ((W₂ 0 (by decide)).trans a0) ((W₂ 4 (by decide)).trans a4) (by rw [W₂ 5 (by decide), a5, hJ]) hK c1
    (by rw [c2, hJ]) (by rw [c3, hJ]) (by rw [c4, hJ]) fun l₃ V₃ hrec hheads => wp_seq ?_
  have W₃ : ∀ y < 8, l₃ y = l₀ y := fun y hy => (V₃ y hy).trans (W₂ y hy)
  have k6 := b32 (K + 6)
  refine wp_bstep T C hO hP hb hbS h (by simp [Exp.eval, W₃, a2]) fun m₁ As' fs hd' E => ?_
  simp only [Exp.eval, h.bs, W₃ 0 (by decide), a0, aK, Nat.reduceLT] at hd'
  have e0 : b (K + 6) % 2 ^ 64 = b (K + 6) := by omega
  cases hd' with
  | eq _ _ _ _ _ h => omega
  | @typed _ _ _ _ A t1 t2 =>
  obtain ⟨G₁, S₁, i₁, f₁⟩ := E
  have T₁ := S₁.step.grow.ghost.term
  have f₁ := f₁ _ List.mem_cons_self
  have typed : Lies (tmAt G.term (b (b (K + 6)))) Γ.length ∧ (Owed m₁ G₁ B → TypedIn B ps us Γ (tmAt G.term (b (b (K + 6))))) ∧
      Sees B m₁ G₁ I (tmAt G.term (b (b (K + 6)))) := by
    rw [show tmAt G.term (b (b (K + 6))) = A by simp [tmAt, t1]]
    exact ⟨by simpa using t2, fun o => by simpa [Found1.Holds] using f₁.1 o, f₁.2 A (by simp [Found1.terms])⟩
  have k5 := b32 (K + 5); have k3 := b32 (K + 3); have k4 := b32 (K + 4)
  have W₄ : ∀ y < 8, set l₃ 13 Γ.reverse.length y = l₀ y := fun y hy => by simp [set, show y ≠ 13 by omega, W₃ y hy]
  generalize set l₃ 13 Γ.reverse.length = l₃' at W₄ ⊢
  refine wp_seq (wp_same (k := Γ.length) (r := r) (r' := b (K + 5)) i₁.bs ?_ ?_ ?_ (by omega) hr k5 fun v houter => wp_seq ?_)
  · intro l' h'; simp [Exp.eval, h' 2 (by decide), W₄, a2]
  · intro l' h'; simp [Exp.eval, h' 0 (by decide), W₄, a0, aK, i₁.bs]
  · intro l' h'; simp [Exp.eval, h' 3 (by decide), W₄, a3]
  refine wp_upto (k := b (K + 3)) (fun j l' => (∀ y < 8, l' y = l₀ y) ∧ ∀ s < j, b (b (K + 5) + Γ.length + s) = codeOf (g + 1) s)
    ⟨fun y hy => by simp only [set, show y ≠ 8 by omega, ite_false]; exact W₄ y hy, by simp⟩ (by omega) ?_ ?_ ?_
  · rintro j l' ⟨V, _⟩ _; simp [Exp.eval, V, a0, aK, i₁.bs]
  · rintro k _ j hj l' ⟨V, hh⟩ ij
    refine wp_need fun h' => ⟨rfl, ij, fun y hy => by simp [set, show y ≠ 8 by omega, V y hy], fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · exact hh s hs
    simp only [Cnd.holds, Exp.eval, V 0 (by decide), V 1 (by decide), V 2 (by decide), a0, a1, a2, aK, ij, i₁.bs, Nat.reduceLT] at h'
    rw [show ((b (K + 5) + Γ.length) % 2 ^ 64 + s) % 2 ^ 64 = b (K + 5) + Γ.length + s by omega] at h'
    rw [h', codeOf]; omega
  rintro l₄ ⟨V₄, hinner⟩ -
  refine wp_seq (wp_set (wp_seq ?_))
  have e13 : (&2 : Exp).eval m₁ l₄ = Γ.length := by simp [Exp.eval, V₄, a2]
  rw [e13]
  have still : ∀ {i x v}, x < 8 → l₀ x = K → i < 16 → b (K + i) = v → Holds3 b (set l₄ 13 Γ.length) ([8, 9, 10, 13]) (at' (&x) i) v := by
    intro i x v hx hxK hi hv m' l' hb' h'
    have : x ∉ [8, 9, 10, 13] := by simp; omega
    simp only [Exp.eval, h' x this, set, show x ≠ 13 by omega, ite_false, V₄ x hx, hxK, aK i hi, hb', hv]
  refine wp_types N T C hO hP hb hbS i₁ (nt := b (K + 3)) (p := b (K + 4)) (r := r) (still (by decide) a0 (by decide) rfl)
    (still (by decide) a0 (by decide) rfl) (fun m' l' _ h' => by simp [Exp.eval, h' 3 (by decide), set, V₄, a3])
    (by simp [set, V₄, a2]) (by simp [set]) k3 k4 hr fun m₂ l₅ V₅ a13 E₂ => ?_
  rw [T₁] at E₂
  obtain ⟨G₂, S₂, i₂, htypes⟩ := E₂
  have T₂ := S₂.step.grow.ghost.term.trans T₁
  have W₆ : ∀ y < 8, l₅ y = l₀ y := fun y hy => by
    rw [V₅ y (by simp; omega)]; simp [set, show y ≠ 13 by omega, V₄ y hy]
  have hlen : (Γ ++ boundAt G.term b (b (K + 3)) (b (K + 4))).length = Γ.length + b (K + 3) := by simp [boundAt_length]
  refine wp_seq (call_of (R := fun m' x => x = Γ.length + b (K + 3) ∧ Ends B ps us I b m₂ G₂ (Γ ++ boundAt G.term b (b (K + 3)) (b (K + 4))).reverse
    (GroupSays B ps us I G.term b q d (b (K + 3)) (b (K + 4)) (b (K + 5)) noBound (Γ ++ boundAt G.term b (b (K + 3)) (b (K + 4)))) m') (fun k hk => ?_) ?_)
  · have := D k hk m₂ G₂ _ (b (K + 3)) (b (K + 4)) (b (K + 5)) noBound i₂ T₂ k3 k4 k5
    rw [hlen] at this
    simpa [Exp.eval, W₆, a0, a4, a13, i₂.bs, aK] using this
  rintro m₃ x ⟨rfl, G₃, S₃, i₃, hgroup⟩
  refine wp_back T C hO hP hb hbS i₃ (by simp [Exp.eval, set, boundAt_length]) (by simp [Exp.eval, set, W₆, a2]) ?_
  rintro m₄ ⟨G₄, S₄, i₄, -⟩
  have S₂₃ := S₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _)
  have S₃₄ := S₃.trans S₄ (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨by simp [set], G₄, (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)).trans S₃₄ (Nat.le_refl _) (Nat.le_refl _), i₄, ?_⟩
  have typed' := (Stays.and (Stays.pure _) (Stays.and (Stays.owed _) (Stays.sees _ _))) i₁.inv (S₂.trans S₃₄ (Nat.le_refl _) (Nat.le_refl _)) typed
  have types' := fun s hs => TypeOk.stays _ _ _ _ _ i₂.inv S₃₄ (htypes s hs)
  subst hJ
  exact {
    inst := ⟨c1, c2, c3, c4⟩
    record := hrec hgroup.targets
    heads := hheads
    typed := ⟨Nat.pos_of_ne_zero c5, typed'⟩
    params := hparams
    own := fun s hs => ⟨(types' s hs).1, (types' s hs).2.1, by rw [boundAt_take (Nat.le_of_lt hs)]; exact (types' s hs).2.2⟩
    small := c6
    above := by omega
    forms := by
      rcases hforms with ⟨rfl, h0⟩ | h
      · rw [h0, liftForms_zero]
      · simp only [instAt, ← c4]
        exact h.forms (hgroup.apart hinner)
    outer := houter
    inner := hinner
    group := GroupSays.stays _ _ _ _ _ _ i₃.inv S₄ hgroup }

theorem place_group (N : Naming) [CmpHost N B] (T : Terms B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hF : P .bform = bformP) (hG : P .bgroup = bgroupP) {rec : Stmt} (hL : P .bplace = bplaceP rec) (hb : Spares P S ([.bs]) ([]))
    (hbS : Fn.bstep ∈ S) {q : Nat} (hq : q < 2 ^ 32) {T₀ : Nat → Option Tree} (hR : RecordShows B ps us I b q T₀ P rec) : ∀ (n : Nat), (∀ k < n, StepCalls B P k) →
    PlaceCalls B ps us I b q T₀ (PlaceDeep B ps us I T₀ b q n) P n ∧ GroupCalls B ps us I b q T₀ (n + 1) P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C
    refine ⟨fun m G Γ K g r h ht hK hg hr => ?_, fun m G Γ nt p r u h ht hnt hp hr => ?_⟩ <;> subst ht <;> unfold Runs
    · rw [hL]
      exact wp_place N T C hO hP hb hbS hR (fun k hk m' G' Γ' nt p r u h' ht' hnt hp hr =>
        wp_mono ((ih k hk fun i hi => C i (by omega)).2 m' G' Γ' nt p r u h' ht' hnt hp hr) fun _ _ ⟨e, G₁, S₁, i₁, h₁⟩ =>
          ⟨e, G₁, S₁, i₁, GroupSays.leads (fun _ _ h => h) _ _ hk _ _ _ _ _ h₁⟩) h rfl rfl rfl rfl rfl hK hg hr hq
    · rw [hG]
      exact wp_group N T C hO hP hF hb hbS (fun k hk m' G' Γ' K g r h' ht' hK hg hr =>
        wp_mono ((ih k hk fun i hi => C i (by omega)).1 m' G' Γ' K g r h' ht' hK hg hr) fun _ _ ⟨e, G₁, S₁, i₁, h₁⟩ =>
          ⟨e, G₁, S₁, i₁, PlaceDeep.mono (Nat.le_of_lt hk) h₁⟩) h rfl rfl rfl rfl rfl rfl hnt hp hq hr

end Soulgem.R.Blk
