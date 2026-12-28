module

public import Soulgem.Checker.Blocks.BlkBlock
public import Soulgem.Checker.Blocks.BlkLink

@[expose] public section

namespace Soulgem.R.Blk

def after (t : Tree) : Nat → Tree
  | 0 => t
  | j + 1 => piCod (after t j)

def domOf (t : Tree) (j : Nat) : Tree := piDom (after t j)

theorem after_doms {t : Tree} : ∀ {k : Nat}, (∀ j < k, ∃ c, after t j = .pi (domOf t j) c) →
    t = ((List.range k).map (domOf t)).foldr .pi (after t k)
  | 0, _ => rfl
  | k + 1, h => by
    obtain ⟨c, hc⟩ := h k (Nat.lt_succ_self _)
    rw [List.range_succ, List.map_append, List.foldr_append]
    conv => lhs; rw [after_doms (k := k) fun j hj => h j (Nat.lt_succ_of_lt hj)]
    congr 1
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, after, hc, piCod]

theorem after_foldr : ∀ (Ds : List Tree) (x : Tree), after (Ds.foldr .pi x) Ds.length = x ∧
    ∀ j (h : j < Ds.length), after (Ds.foldr .pi x) j = .pi Ds[j] ((Ds.drop (j + 1)).foldr .pi x) := by
  have shift (A c : Tree) : ∀ j, after (.pi A c) (j + 1) = after c j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [after, ih, after]
  intro Ds
  induction Ds with
  | nil => exact fun x => ⟨rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | cons A Ds ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih x
    refine ⟨by rw [List.foldr_cons, List.length_cons, shift, h1], fun j h => ?_⟩
    cases j with
    | zero => rfl
    | succ j => rw [List.foldr_cons, shift, h2 j (by simpa using h)]; rfl

/-- `&t` starts with `k` function types whose domains equal the binders in the table at `a`; `&t` becomes the rest. `i`,
`w` and `x` are clobbered. -/
def slowP (t i w x : Nat) (d k a : Exp) : Stmt :=
  .call x .bstep ([#0, d, #0, #0, #0]) ;; i ≔ #0 ;; .loop (&i ≺ k) (w ≔ L .nd (&t) ;; need (.shr 62 (&w) ≐ #2) ;;
    when (.not (fnE (&w) ≐ L .bs (a ⊞ .shl 1 (&i)))) (.call x .bstep ([#4, &i, fnE (&w), L .bs (a ⊞ .shl 1 (&i) ⊞ #1), L .bs (a ⊞ .shl 1 (&i))])) ;;
    .call x .bstep ([#1, &i, L .bs (a ⊞ .shl 1 (&i)), L .bs (a ⊞ .shl 1 (&i) ⊞ #1), #noBound]) ;; t ≔ argE (&w) ;; i ≔ &i ⊞ #1)

/-- `&t` does not start with `n` function types in front of a sort. `i` and `w` are clobbered. -/
def hiddenP (t i w : Nat) (n : Exp) : Stmt :=
  i ≔ #0 ;; w ≔ L .nd (&t) ;; .loop (&i ≺ n ⋏ .shr 62 (&w) ≐ #2) (t ≔ argE (&w) ;; w ≔ L .nd (&t) ;; i ≔ &i ⊞ #1) ;;
    need (&i ≺ n ⋎ .not (.shr 58 (&w) ≐ #49))

/-- The parameters of the block `&0` are bound; `&14` must have exactly these if `f` is 0. -/
def parsP (f : Exp) : Stmt :=
  .ite (f ≐ #0) (domsP 14 15 16 (at' (&0) 1) (at' (&0) 2)) (slowP 14 15 16 17 (&2) (at' (&0) 1) (at' (&0) 2))

def ownCtorP : Stmt :=
  10 ≔ nth (at' (&9) 4) (&8) ;; 11 ≔ at' (&10) 12 ;; need (gcE (&11) 5 ≐ L .bs (&0)) ;; 14 ≔ gcE (&11) 6 ;; parsP (at' (&10) 14) ;;
  14 ≔ at' (&10) 7 ;; domsP 14 15 16 (L .bs (&10)) (at' (&10) 1) ;; need (&14 ≐ at' (&10) 3)

def ownTypeP : Stmt :=
  9 ≔ nth (at' (&0) 4) (&7) ;; 11 ≔ at' (&9) 11 ;; need (gcE (&11) 5 ≐ L .bs (&0)) ;; 14 ≔ gcE (&11) 6 ;; parsP (at' (&9) 15) ;;
  when (.not (&14 ≐ L .bs (&9))) (.call 17 .bstep ([#4, &2, &14, at' (&9) 8, L .bs (&9)]) ;; hiddenP 14 15 16 (at' (&9) 1))

def ownP : Stmt :=
  9 ≔ at' (&0) 4 ;; need (at' (&9) 15 ≐ #0 ⋏ gcE (at' (&9) 11) 8 ≐ at' (&0) 1) ;; upto 7 (at' (&0) 3) (ownTypeP ;; upto 8 (at' (&9) 3) ownCtorP)

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

def Equal (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (Γ : List Tree) (t u : Tree) (v : RawLevel)
    (m : Mem) (G : Ghost) : Prop :=
  SortedAt B ps us I Γ t v m G ∧ (Due B m G I → EqIn (Need.worlds B) ps us Γ t u) ∧ SortedAt B ps us I Γ u v m G

theorem Equal.stays (Γ : List Tree) (t u : Tree) (v : RawLevel) : Stays B (Equal B ps us I Γ t u v) :=
  Stays.and (SortedAt.stays _ _ _) (Stays.and (Stays.owed _) (SortedAt.stays _ _ _))

theorem wp_equal (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G) {x : Nat} {d t u s : Exp}
    (hd : d.eval m l = Γ.length) {Q : Mem → Loc → Prop}
    (hQ : ∀ m', Ends B ps us I b m G Γ.reverse
      (Equal B ps us I Γ (tmAt G.term (t.eval m l)) (tmAt G.term (u.eval m l)) (lvAt G.term (s.eval m l))) m' → Q m' (set l x Γ.length)) :
    wp P (fun _ => True) n (.call x .bstep ([#4, d, t, s, u])) Q m l := by
  refine wp_bstep T C hO hP hb hbS h (by simp [hd]) fun m' As' fs hd' E => ?_
  simp only [Exp.eval] at hd'
  cases hd' with
  | @eq _ _ _ _ _ A A' v t1 t2 t3 t4 t5 _ =>
    rw [List.length_reverse]
    refine hQ _ ?_
    obtain ⟨G', S', h5, h6⟩ := E
    have h7 := h6 (.sort _ _ _) List.mem_cons_self
    have h9 := h6 (.sort _ _ _) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h8 := h6 (.eq _ _ _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [show tmAt G.term (t.eval m l) = A by simp [tmAt, t1], show tmAt G.term (u.eval m l) = A' by simp [tmAt, t4],
      show lvAt G.term (s.eval m l) = v by simp [lvAt, t3]]
    exact ⟨G', S', h5, ⟨by simpa using t2, fun o => by simpa [Found1.Holds] using h7.1 o, h7.2 _ (by simp [Found1.terms])⟩,
      fun o => by simpa [Found1.Holds] using h8.1 o,
      by simpa using t5, fun o => by simpa [Found1.Holds] using h9.1 o, h9.2 _ (by simp [Found1.terms])⟩

def DomOk (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (a : Nat) (t : Tree) (j : Nat)
    (m : Mem) (G : Ghost) : Prop :=
  (∃ c, after t j = .pi (domOf t j) c) ∧ (domOf t j = tmAt T (b (a + 2 * j)) ∨
    Equal B ps us I ((teleAt T b a j).map Prod.fst) (domOf t j) (tmAt T (b (a + 2 * j))) (lvAt T (b (a + 2 * j + 1))) m G)

theorem DomOk.stays (T : Nat → Option Tree) (a : Nat) (t : Tree) (j : Nat) : Stays B (DomOk B ps us I T b a t j) := by
  intro _ _ _ _ _ _ hI Y h
  exact ⟨h.1, h.2.imp_right (Equal.stays _ _ _ _ hI Y)⟩

theorem wp_slow (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G) {t i w x : Nat} {ed ek ea : Exp} {k a : Nat} {u : Tree}
    (hn : [t, i, w, x].Nodup) (hu : G.term (l t) = some u) (hd : ed.eval m l = Γ.length)
    (h1 : ∀ m' l', (∀ j, rd m' .bs j = b j) → (∀ y, y ∉ [t, i, w, x] → l' y = l y) → ek.eval m' l' = k)
    (h2 : ∀ m' l', (∀ j, rd m' .bs j = b j) → (∀ y, y ∉ [t, i, w, x] → l' y = l y) → ea.eval m' l' = a) (ha : a + 2 * k < 2 ^ 40) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ y, y ∉ [t, i, w, x] → l' y = l y) → G.term (l' t) = some (after u k) →
      Ends B ps us I b m G ((teleAt G.term b a k).map Prod.fst).reverse (fun m' G' => ∀ j < k, DomOk B ps us I G.term b a u j m' G') m' → Q m' l') :
    wp P (fun _ => True) n (slowP t i w x ed ek ea) Q m l := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := hn
  have key : ∀ {l' : Loc} {v y : Nat}, (∀ z, z ∉ [t, i, w, x] → l' z = l z) → y ∈ [t, i, w, x] → ∀ z, z ∉ [t, i, w, x] → set l' y v z = l z := by
    intro l' v y h hy z hz
    have e : z ≠ y := by rintro rfl; exact hz hy
    simp only [set, e, ite_false]; exact h z hz
  refine wp_seq (wp_back (Γ := ([])) (Δ := Γ) T C hO hP hb hbS h (by simpa using hd) rfl fun m₀ E₀ => ?_)
  obtain ⟨G₀, S₀, i₀, -⟩ := E₀
  have T₀ := S₀.step.grow.ghost.term
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G₀) (i := i) (N := k)
    (As := fun j => ((teleAt G.term b a j).map Prod.fst).reverse)
    (V := fun l' => (∀ y, y ∉ [t, i, w, x] → l' y = l y) ∧ G.term (l' t) = some (after u (l' i)))
    (C := DomOk B ps us I G.term b a u) (DomOk.stays _ _ _) i₀ (by simp [set, Exp.eval]) ⟨key (key (fun _ _ => rfl) (by simp)) (by simp), ?_⟩ ?_ ?_ ?_))
  · simp only [set, Exp.eval, ite_true, a1, a3, ite_false]; exact hu
  · intro m' G' l' j h' V hi _
    simp only [Cnd.holds, h1 m' l' h'.bs V.1, Exp.eval, hi]
  · intro k' hk' m₁ G₁ l₁ j hj i₁ T₁ ⟨V, ht⟩ hi
    rw [hi] at ht
    have T₁ := T₁.trans T₀
    have at' : ∀ {m' : Mem} {l' : Loc}, (∀ j, rd m' .bs j = b j) → (∀ y, y ∉ [t, i, w, x] → l' y = l y) → l' i = j →
        (L .bs (ea ⊞ .shl 1 (&i))).eval m' l' = b (a + 2 * j) ∧ (L .bs (ea ⊞ .shl 1 (&i) ⊞ #1)).eval m' l' = b (a + 2 * j + 1) := by
      intro m' l' hm hl hi
      simp only [Exp.eval, h2 m' l' hm hl, hi, hm]
      exact ⟨congrArg b (by omega), congrArg b (by omega)⟩
    refine wp_seq (wp_set (wp_seq (wp_need fun hw => ?_)))
    have hw : rd m₁ .nd (l₁ t) / 2 ^ 62 = 2 := by simpa [Cnd.holds, Exp.eval, set] using hw
    obtain ⟨A, c, hx, hA, hc⟩ := pi_node N i₁.inv (T₁ ▸ ht) hw
    rw [T₁] at hA hc
    have V₁ := key (v := rd m₁ .nd (l₁ t)) (y := w) V (by simp)
    have ew : (L .nd (&t)).eval m₁ l₁ = rd m₁ .nd (l₁ t) := rfl
    rw [ew]
    have z1 : set l₁ w (rd m₁ .nd (l₁ t)) i = j ∧ set l₁ w (rd m₁ .nd (l₁ t)) w = rd m₁ .nd (l₁ t) ∧ set l₁ w (rd m₁ .nd (l₁ t)) t = l₁ t := by
      simp [set, a4, a2, hi]
    generalize set l₁ w (rd m₁ .nd (l₁ t)) = l₂ at V₁ z1
    obtain ⟨z1, z2, z3⟩ := z1
    have ef : ∀ {m'}, (fnE (&w)).eval m' l₂ = rd m₁ .nd (l₁ t) / 2 ^ 31 % 2 ^ 31 := by intro m'; simp only [fnE, Exp.eval, z2]
    have hdom : domOf u j = A := by rw [domOf, hx]; rfl
    have hcod : after u (j + 1) = c := by rw [after, hx]; rfl
    have fin : ∀ {m₂ G₂} {l₃ : Loc}, SI m₁ G₁ B m₂ G₂ 1 border → In B ps us I b ((teleAt G.term b a j).map Prod.fst).reverse m₂ G₂ →
        DomOk B ps us I G.term b a u j m₂ G₂ → (∀ y, y ≠ x → l₃ y = l₂ y) →
        wp P (fun _ => True) k' (.call x .bstep ([#1, &i, L .bs (ea ⊞ .shl 1 (&i)), L .bs (ea ⊞ .shl 1 (&i) ⊞ #1), #noBound]) ;; t ≔ argE (&w) ;; i ≔ &i ⊞ #1)
          (fun m' l' => Ends B ps us I b m₁ G₁ ((teleAt G.term b a (j + 1)).map Prod.fst).reverse (DomOk B ps us I G.term b a u j) m' ∧
            ((∀ y, y ∉ [t, i, w, x] → l' y = l y) ∧ G.term (l' t) = some (after u (l' i))) ∧ l' i = j + 1) m₂ l₃ := by
      intro m₂ G₂ l₃ S₂ i₂ D L
      have V₃ : ∀ y, y ∉ [t, i, w, x] → l₃ y = l y := fun y hy => (L y fun e => hy (by simp [e])).trans (V₁ y hy)
      have y1 : l₃ i = j := (L i a5).trans z1
      have y2 : l₃ w = rd m₁ .nd (l₁ t) := (L w a6).trans z2
      obtain ⟨c1, c2⟩ := at' i₂.bs V₃ y1
      refine wp_seq (wp_bstep T (fun i hi => C i (by omega)) hO hP hb hbS i₂ (by simp [Exp.eval, y1, teleAt_length]) fun m₃ As' fs hd' E => ?_)
      simp only [c1, c2] at hd'
      simp only [Exp.eval] at hd'
      have T₂ := S₂.step.grow.ghost.term.trans T₁
      rw [T₂] at hd'
      obtain ⟨A', hAs, hA'⟩ : ∃ A', As' = A' :: ((teleAt G.term b a j).map Prod.fst).reverse ∧ G.term (b (a + 2 * j)) = some A' := by
        cases hd' with
        | bind t1 => exact ⟨_, rfl, t1⟩
        | bound t1 => exact ⟨_, rfl, t1⟩
        | eq _ _ _ _ _ h => omega
      have e : A' :: ((teleAt G.term b a j).map Prod.fst).reverse = ((teleAt G.term b a (j + 1)).map Prod.fst).reverse := by
        simp [teleAt, List.range_succ, tmAt, hA']
      subst hAs
      obtain ⟨G₃, S₃, i₃, D₃, -⟩ := Ends.trans (DomOk.stays _ _ _ _) S₂ i₂.inv D E
      refine wp_seq (wp_set (wp_set ⟨⟨G₃, S₃, e ▸ i₃, D₃⟩, ⟨key (key (key V₃ (by simp)) (by simp)) (by simp), ?_⟩, ?_⟩))
      · simp only [set, Exp.eval, argE, ite_true, a1, Ne.symm a1, a2, a3, a5, a6, Ne.symm a4, ite_false, y1, y2]
        rw [show (j + 1) % 2 ^ 64 = j + 1 by omega, hcod]; exact hc
      · simp only [set, Exp.eval, ite_true, Ne.symm a1, a5, ite_false, y1]; omega
    refine wp_seq (wp_when (fun hne => ?_) fun he => ?_)
    · have hAd : (&i : Exp).eval m₁ l₂ = ((teleAt G.term b a j).map Prod.fst).length := by simp [Exp.eval, z1, teleAt_length]
      refine wp_equal T (fun i hi => C i (by omega)) hO hP hb hbS i₁ hAd fun m₂ E => ?_
      obtain ⟨c1, c2⟩ := at' i₁.bs V₁ z1
      rw [T₁, ef, c1, c2] at E
      obtain ⟨G₂, S₂, i₂, q⟩ := E
      refine fin S₂ i₂ ⟨⟨c, by rw [hx, hdom]⟩, .inr ?_⟩ fun y hy => by simp [set, hy]
      rw [show tmAt G.term (rd m₁ .nd (l₁ t) / 2 ^ 31 % 2 ^ 31) = domOf u j by simp [tmAt, hA, hdom]] at q
      exact q
    · obtain ⟨c1, c2⟩ := at' i₁.bs V₁ z1
      have he : rd m₁ .nd (l₁ t) / 2 ^ 31 % 2 ^ 31 = b (a + 2 * j) := by
        have := Classical.not_not.mp he
        simpa only [Cnd.holds, ef, c1] using this
      exact fin (SI.refl i₁.inv _ _) i₁ ⟨⟨c, by rw [hx, hdom]⟩, .inl (by rw [hdom, ← he]; simp [tmAt, hA])⟩ fun _ _ => rfl
  · rintro m' l' ⟨G', S', i', D⟩ ⟨V, ht⟩ hi
    rw [hi] at ht
    exact hQ m' l' V ht ⟨G', S₀.trans S' (Nat.le_refl _) (Nat.le_refl _), i', D⟩

omit [Stat B] [Need B] in
theorem wp_hidden (N : Naming) [CmpHost N B] (hI : Inv m G B) {t i w k : Nat} {ek : Exp} {u : Tree} (hn : [t, i, w].Nodup) (hu : G.term (l t) = some u)
    (h1 : Off m l ([t, i, w]) ek k) (hk : k < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ l', (∀ y, y ∉ [t, i, w] → l' y = l y) → (∀ g v, u.cut k ≠ some (g, .sort v)) → Q m l') :
    wp P (fun _ => True) n (hiddenP t i w ek) Q m l := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨a1, a2⟩, a3⟩ := hn
  have key : ∀ {l' : Loc} {v y : Nat}, (∀ z, z ∉ [t, i, w] → l' z = l z) → y ∈ [t, i, w] → ∀ z, z ∉ [t, i, w] → set l' y v z = l z := by
    intro l' v y h hy z hz
    have e : z ≠ y := by rintro rfl; exact hz hy
    simp only [set, e, ite_false]; exact h z hz
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ (∀ y, y ∉ [t, i, w] → l' y = l y) ∧ l' i ≤ k ∧ l' w = rd m .nd (l' t) ∧
    ∃ x, G.term (l' t) = some x ∧ ∀ g v, u.cut k = some (g, .sort v) → ∃ g', x.cut (k - l' i) = some (g', .sort v)) ?_ ?_ ?_)))))
  · refine ⟨rfl, key (key (fun _ _ => rfl) (by simp)) (by simp), ?_, ?_, u, ?_, ?_⟩
    · simp [set, a3, Exp.eval]
    · simp [set, a1, a2, Exp.eval]
    · simp [set, a1, a2, hu]
    · intro g v h; exact ⟨g, by simpa [set, a3, Exp.eval] using h⟩
  · rintro k' _ _ l' ⟨rfl, V, b1, b2, x, b3, b4⟩ ⟨c1, c2⟩
    simp only [Cnd.holds, h1 l' V, Exp.eval, b2] at c1 c2
    obtain ⟨A, c, rfl, _, hc⟩ := pi_node N hI b3 c2
    refine wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨rfl, key (key (key V (by simp)) (by simp)) (by simp), ?_, ?_, c, ?_, ?_⟩))))
    · simp only [set, Exp.eval, ite_true, a3, Ne.symm a1, ite_false]; omega
    · simp [set, a1, a2, Ne.symm a3, Exp.eval]
    · simp only [set, Exp.eval, argE, ite_true, a1, a2, ite_false, b2]; exact hc
    · intro g v h
      obtain ⟨g', h2⟩ := b4 g v h
      rw [show k - l' i = (k - (l' i + 1)) + 1 by omega] at h2
      obtain ⟨y, h3, h4⟩ := Option.map_eq_some_iff.mp h2
      refine ⟨y.1, ?_⟩
      simp only [set, Exp.eval, ite_true, a3, Ne.symm a1, ite_false]
      rw [show (l' i + 1) % 2 ^ 64 = l' i + 1 by omega, h3, ← (Prod.mk.inj h4).2]
  · rintro m' l' ⟨em, V, b1, b2, x, b3, b4⟩ hc
    rw [em] at hc ⊢
    refine wp_need fun hh => hQ l' V fun g v h => ?_
    obtain ⟨g', h2⟩ := b4 g v h
    by_cases e : l' i < k
    · rw [show k - l' i = (k - (l' i + 1)) + 1 by omega] at h2
      cases x with
      | pi A c =>
        have : rd m .nd (l' t) / 2 ^ 62 = 2 := by cases (hI.terms _ _ b3).node; assumption
        exact hc ⟨by simpa only [Cnd.holds, h1 l' V, Exp.eval] using e, by simpa only [Cnd.holds, Exp.eval, b2] using this⟩
      | _ => cases h2
    · rw [show k - l' i = 0 by omega] at h2
      cases h2
      have : rd m .nd (l' t) / 2 ^ 58 = 49 := by cases (hI.terms _ _ b3).node; assumption
      rcases hh with hh | hh
      · exact e (by simpa only [Cnd.holds, h1 l' V, Exp.eval] using hh)
      · exact hh (by simpa only [Cnd.holds, Exp.eval, b2] using this)

def ParsOk (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (q f : Nat) (t : Tree)
    (m : Mem) (G : Ghost) : Prop :=
  (f = 0 → ∀ j < b (q + 1), domOf t j = tmAt T (b (b (q + 2) + 2 * j))) ∧ ∀ j < b (q + 1), DomOk B ps us I T b (b (q + 2)) t j m G

theorem ParsOk.stays (T : Nat → Option Tree) (q f : Nat) (t : Tree) : Stays B (ParsOk B ps us I T b q f t) := by
  intro _ _ _ _ _ _ hI Y h
  exact ⟨h.1, fun j hj => DomOk.stays _ _ _ _ hI Y (h.2 j hj)⟩

section
variable {M : Mem} {f : File} (N : Naming) [CmpHost N B] [H : FileHost B M f] (T : Terms B) (C : ∀ k < n, StepCalls B P k)
  (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {q : Nat} {Q : Mem → Loc → Prop}
include N H T C hO hP hb hbS

theorem wp_pars (h : In B ps us I b (paramsAt G.term b q).reverse m G) (hq : q < 2 ^ 32) (h0 : l 0 = q) (h2 : l 2 = b (q + 1)) {u : Tree}
    (hu : G.term (l 14) = some u) {e : Exp} {fv : Nat} (he : e.eval m l = fv)
    (hQ : ∀ m' l', (∀ y, y ∉ [14, 15, 16, 17] → l' y = l y) → G.term (l' 14) = some (after u (b (q + 1))) →
      Ends B ps us I b m G (paramsAt G.term b q).reverse (ParsOk B ps us I G.term b q fv u) m' → Q m' l') :
    wp P (fun _ => True) n (parsP e) Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have b1 := b32 (q + 1); have b2 := b32 (q + 2)
  have a0 : ∀ {m' : Mem} {l' : Loc}, (∀ i, rd m' .bs i = b i) → l' 0 = q → ∀ i < 16, (at' (&0) i).eval m' l' = b (q + i) := fun hm hl i hi =>
    ev_at hm (ev_loc hl) (by omega) hi
  refine wp_ite (fun _ => ?_) fun hf => ?_
  · refine wp_doms N h.inv h.bs hu (by simp) (fun l' V => a0 h.bs ((V 0 (by simp)).trans h0) 1 (by decide))
      (fun l' V => a0 h.bs ((V 0 (by simp)).trans h0) 2 (by decide)) b1 b2 fun l' x V hx hux => ?_
    have nD : ((teleAt G.term b (b (q + 2)) (b (q + 1))).map Prod.fst).length = b (q + 1) := by simp [teleAt_length]
    obtain ⟨g1, g2⟩ := after_foldr ((teleAt G.term b (b (q + 2)) (b (q + 1))).map Prod.fst) x
    rw [← hux] at g1 g2
    rw [nD] at g1
    have g3 : ∀ j < b (q + 1), (∃ c, after u j = .pi (domOf u j) c) ∧ domOf u j = tmAt G.term (b (b (q + 2) + 2 * j)) := fun j hj => by
      have := g2 j (by rw [nD]; exact hj)
      refine ⟨⟨_, by rw [domOf, this]; rfl⟩, by rw [domOf, this]; simp [piDom, teleAt]⟩
    exact hQ m l' (fun y hy => V y (by simp at hy ⊢; omega)) (by rw [g1]; exact hx)
      ⟨G, SI.refl h.inv _ _, h, fun _ j hj => (g3 j hj).2, fun j hj => ⟨(g3 j hj).1, .inl (g3 j hj).2⟩⟩
  · refine wp_slow N T C hO hP hb hbS h (k := b (q + 1)) (a := b (q + 2)) (by simp) hu (by simp [Exp.eval, h2, paramsAt, teleAt_length])
      (fun m' l' hm V => a0 hm ((V 0 (by simp)).trans h0) 1 (by decide)) (fun m' l' hm V => a0 hm ((V 0 (by simp)).trans h0) 2 (by decide)) (by omega)
      fun m' l' V hx ⟨G', S', i', D⟩ => hQ m' l' V hx ⟨G', S', i', fun h0 => absurd (he.trans h0) hf, D⟩

def TypeOwn (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (q s : Nat)
    (m : Mem) (G : Ghost) : Prop :=
  let p := b (q + 4) + 16 * s
  let t := treeOf M (gcAt M (typeRow b (b (q + 4)) s) 6)
  gcAt M (typeRow b (b (q + 4)) s) 5 = b q ∧ ParsOk B ps us I T b q (b (p + 15)) t m G ∧
    (after t (b (q + 1)) = tmAt T (b p) ∨ (∀ g v, (after t (b (q + 1))).cut (b (p + 1)) ≠ some (g, .sort v)) ∧
      Equal B ps us I (paramsAt T b q) (after t (b (q + 1))) (tmAt T (b p)) (lvAt T (b (p + 8))) m G)

def CtorOwn (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (q s c : Nat)
    (m : Mem) (G : Ghost) : Prop :=
  let x := b (b (q + 4) + 16 * s + 4) + 16 * c
  gcAt M (ctorRow b (b (q + 4)) s c) 5 = b q ∧
    tmAt T (b (x + 7)) = ((teleAt T b (b (x + 1)) (b x)).map Prod.fst).foldr .pi (tmAt T (b (x + 3))) ∧
    ParsOk B ps us I T b q (b (x + 14)) (treeOf M (gcAt M (ctorRow b (b (q + 4)) s c) 6)) m G

omit N [CmpHost N B] H T C hO hP hb hbS in
theorem TypeOwn.stays (T : Nat → Option Tree) (s : Nat) : Stays B (TypeOwn B ps us I T b M q s) := by
  intro _ _ _ _ _ _ hI Y h
  exact ⟨h.1, ParsOk.stays _ _ _ _ hI Y h.2.1, h.2.2.imp_right fun x => ⟨x.1, Equal.stays _ _ _ _ hI Y x.2⟩⟩

omit N [CmpHost N B] H T C hO hP hb hbS in
theorem CtorOwn.stays (T : Nat → Option Tree) (s c : Nat) : Stays B (CtorOwn B ps us I T b M q s c) := by
  intro _ _ _ _ _ _ hI Y h
  exact ⟨h.1, h.2.1, ParsOk.stays _ _ _ _ hI Y h.2.2⟩

theorem wp_ownCtor (h : In B ps us I b (paramsAt G.term b q).reverse m G) (hq : q < 2 ^ 32) (h0 : l 0 = q) (h2 : l 2 = b (q + 1)) {s c : Nat}
    (h8 : l 8 = c) (h9 : l 9 = b (q + 4) + 16 * s) (hs : s < 2 ^ 32) (hc : c < 2 ^ 32) (hw : SharedTerm M (gcAt M (ctorRow b (b (q + 4)) s c) 6))
    (hG : (G.term (b (b (b (q + 4) + 16 * s + 4) + 16 * c + 7))).isSome)
    (hQ : ∀ m' l', (∀ y < 10, l' y = l y) → Ends B ps us I b m G (paramsAt G.term b q).reverse (CtorOwn B ps us I G.term b M q s c) m' → Q m' l') :
    wp P (fun _ => True) n ownCtorP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells h.inv.tabs .gc (by decide) _
  have b4 := b32 (q + 4); have b44 := b32 (b (q + 4) + 16 * s + 4)
  obtain ⟨x, hx⟩ : ∃ x, x = b (b (q + 4) + 16 * s + 4) + 16 * c := ⟨_, rfl⟩
  have e10 : (nth (at' (&9) 4) (&8)).eval m l = x := hx ▸ ev_nth (ev_at h.bs (ev_loc h9) (by omega) (by decide)) (ev_loc h8) b44 hc
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hn => wp_seq (wp_set (wp_seq ?_)))))))
  rw [e10] at hn ⊢
  have e11 : (at' (&10) 12).eval m (set l 10 x) = ctorRow b (b (q + 4)) s c := by
    rw [ctorRow, ← hx]; exact ev_at h.bs (ev_loc (by simp [set])) (by omega) (by decide)
  rw [e11] at hn ⊢
  have V : ∀ y < 10, set (set l 10 x) 11 (ctorRow b (b (q + 4)) s c) y = l y := fun y hy => by simp [set, show y ≠ 10 ∧ y ≠ 11 by omega]
  have z10 : set (set l 10 x) 11 (ctorRow b (b (q + 4)) s c) 10 = x := by simp [set]
  have z11 : set (set l 10 x) 11 (ctorRow b (b (q + 4)) s c) 11 = ctorRow b (b (q + 4)) s c := by simp [set]
  generalize set (set l 10 x) 11 (ctorRow b (b (q + 4)) s c) = l₂ at V z10 z11 hn
  simp only [Cnd.holds, gcE_eval, ev_loc z11, gc, ev_cell h.bs (ev_loc ((V 0 (by decide)).trans h0))] at hn
  have e14 : (gcE (&11) 6).eval m l₂ = gcAt M (ctorRow b (b (q + 4)) s c) 6 := by rw [gcE_eval, ev_loc z11, gc]
  rw [e14]
  refine wp_pars N T C hO hP hb hbS h hq (by simp [set, V, h0]) (by simp [set, V, h2]) (u := treeOf M (gcAt M (ctorRow b (b (q + 4)) s c) 6))
    (by simpa [set] using H.term h.inv.tabs hw) (ev_at (x := x) (i := 14) h.bs (ev_loc (by simp [set, z10])) (by omega) (by decide)) fun m' l' V' _ E => ?_
  obtain ⟨G', S', i', D⟩ := E
  have T' := S'.step.grow.ghost.term
  have w10 : l' 10 = x := by rw [V' 10 (by simp)]; simp [set, z10]
  have W : ∀ y < 10, l' y = l y := fun y hy => by rw [V' y (by simp; omega)]; simp [set, show y ≠ 14 by omega, V y hy]
  have ax : ∀ {l₅ : Loc}, l₅ 10 = x → ∀ i < 16, (at' (&10) i).eval m' l₅ = b (x + i) := fun h i hi => ev_at i'.bs (ev_loc h) (by omega) hi
  refine wp_seq (wp_set (wp_seq ?_))
  rw [ax w10 7 (by decide)]
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hG
  rw [← hx] at hg
  refine wp_doms N i'.inv i'.bs (u := g) (k := b x) (a := b (x + 1)) (by rw [T']; simpa [set] using hg) (by simp)
    (fun l₅ V₅ => ev_cell i'.bs (ev_loc ((V₅ 10 (by simp)).trans (by simp [set, w10])))) (fun l₅ V₅ => ax ((V₅ 10 (by simp)).trans (by simp [set, w10])) 1 (by decide))
    (b32 _) (b32 _) fun l₅ y V₅ hy hgy => wp_need fun he => hQ m' l₅ (fun z hz => ?_) ⟨G', S', i', hn, ?_, hx ▸ D⟩
  · rw [V₅ z (by simp; omega)]; simp [set, show z ≠ 14 by omega, W z hz]
  · have he : l₅ 14 = b (x + 3) := (show l₅ 14 = (at' (&10) 3).eval m' l₅ from he).trans (ax ((V₅ 10 (by simp)).trans (by simp [set, w10])) 3 (by decide))
    rw [he, T'] at hy
    rw [T'] at hgy
    rw [← hx]
    simp only [tmAt, hg, hy, Option.getD_some]; exact hgy

theorem wp_ownType (h : In B ps us I b (paramsAt G.term b q).reverse m G) (hq : q < 2 ^ 32) (h0 : l 0 = q) (h2 : l 2 = b (q + 1)) {s : Nat}
    (h7 : l 7 = s) (hs : s < 2 ^ 32) (hw : SharedTerm M (gcAt M (typeRow b (b (q + 4)) s) 6))
    (hQ : ∀ m' l', (∀ y < 9, l' y = l y) → l' 9 = b (q + 4) + 16 * s →
      Ends B ps us I b m G (paramsAt G.term b q).reverse (TypeOwn B ps us I G.term b M q s) m' → Q m' l') :
    wp P (fun _ => True) n ownTypeP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells h.inv.tabs .gc (by decide) _
  have b4 := b32 (q + 4)
  obtain ⟨x, hx⟩ : ∃ x, x = b (q + 4) + 16 * s := ⟨_, rfl⟩
  have e9 : (nth (at' (&0) 4) (&7)).eval m l = x := hx ▸ ev_nth (ev_at h.bs (ev_loc h0) (by omega) (by decide)) (ev_loc h7) b4 hs
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hn => wp_seq (wp_set (wp_seq ?_)))))))
  rw [e9] at hn ⊢
  have e11 : (at' (&9) 11).eval m (set l 9 x) = typeRow b (b (q + 4)) s := by
    rw [typeRow, ← hx]; exact ev_at h.bs (ev_loc (by simp [set])) (by omega) (by decide)
  rw [e11] at hn ⊢
  have V : ∀ y < 9, set (set l 9 x) 11 (typeRow b (b (q + 4)) s) y = l y := fun y hy => by simp [set, show y ≠ 9 ∧ y ≠ 11 by omega]
  have z9 : set (set l 9 x) 11 (typeRow b (b (q + 4)) s) 9 = x := by simp [set]
  have z11 : set (set l 9 x) 11 (typeRow b (b (q + 4)) s) 11 = typeRow b (b (q + 4)) s := by simp [set]
  generalize set (set l 9 x) 11 (typeRow b (b (q + 4)) s) = l₂ at V z9 z11 hn
  simp only [Cnd.holds, gcE_eval, ev_loc z11, gc, ev_cell h.bs (ev_loc ((V 0 (by decide)).trans h0))] at hn
  have e14 : (gcE (&11) 6).eval m l₂ = gcAt M (typeRow b (b (q + 4)) s) 6 := by rw [gcE_eval, ev_loc z11, gc]
  rw [e14]
  obtain ⟨t, ht⟩ : ∃ t, t = treeOf M (gcAt M (typeRow b (b (q + 4)) s) 6) := ⟨_, rfl⟩
  refine wp_pars N T C hO hP hb hbS h hq (by simp [set, V, h0]) (by simp [set, V, h2]) (u := t)
    (by simpa [set, ht] using H.term h.inv.tabs hw) (ev_at (x := x) (i := 15) h.bs (ev_loc (by simp [set, z9])) (by omega) (by decide)) fun m₃ l₃ V₃ hr E => ?_
  obtain ⟨G₃, S₃, i₃, D⟩ := E
  have T₃ := S₃.step.grow.ghost.term
  have w9 : l₃ 9 = x := by rw [V₃ 9 (by simp)]; simp [set, z9]
  have W : ∀ y < 9, l₃ y = l y := fun y hy => by rw [V₃ y (by simp; omega)]; simp [set, show y ≠ 14 by omega, V y hy]
  have e0 : ∀ {l' : Loc}, l' 9 = x → (L .bs (&9)).eval m₃ l' = b x := fun h => ev_cell i₃.bs (ev_loc h)
  refine wp_when (fun _ => wp_seq ?_) fun he => ?_
  · have hd : (&2 : Exp).eval m₃ l₃ = (paramsAt G.term b q).length := by simp [Exp.eval, W, h2, paramsAt, teleAt_length]
    refine wp_equal T C hO hP hb hbS i₃ hd fun m₄ E => ?_
    rw [T₃, e0 w9, ev_at i₃.bs (ev_loc w9) (by omega) (show 8 < 16 by decide)] at E
    obtain ⟨G₄, S₄, i₄, D, F⟩ := Ends.trans (ParsOk.stays _ _ _ _) S₃ i₃.inv D E
    have T₄ := S₄.step.grow.ghost.term
    have hr₄ : G₄.term (set l₃ 17 (paramsAt G.term b q).length 14) = some (after t (b (q + 1))) := by rw [T₄]; simpa [set] using hr
    refine wp_hidden N i₄.inv (by simp) hr₄ (k := b (x + 1)) (fun l' V' => ev_at i₄.bs (ev_loc ((V' 9 (by simp)).trans (by simp [set, w9]))) (by omega) (by decide))
      (b32 _) fun l₅ V₅ hh => ?_
    refine hQ m₄ l₅ (fun y hy => ?_) ?_ ⟨G₄, S₄, i₄, hn, by rw [← ht, ← hx]; exact D, .inr ?_⟩
    · rw [V₅ y (by simp; omega)]; simp [set, show y ≠ 17 by omega, W y hy]
    · rw [V₅ 9 (by simp)]; simp [set, w9, hx]
    · rw [← ht, ← hx]
      refine ⟨hh, ?_⟩
      rwa [show tmAt G.term ((&14 : Exp).eval m₃ l₃) = after t (b (q + 1)) by simp [tmAt, Exp.eval, hr]] at F
  · have he : l₃ 14 = b x := by have := Classical.not_not.mp he; exact (show l₃ 14 = (L .bs (&9)).eval m₃ l₃ from this).trans (e0 w9)
    refine hQ m₃ l₃ W (w9.trans hx) ⟨G₃, S₃, i₃, hn, by rw [← ht, ← hx]; exact D, .inl ?_⟩
    rw [← ht, ← hx, ← he]; simp [tmAt, hr]

structure OwnOk (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (q : Nat)
    (m : Mem) (G : Ghost) : Prop where
  first : b (b (q + 4) + 15) = 0 ∧ gcAt M (typeRow b (b (q + 4)) 0) 8 = b (q + 1)
  type : ∀ s < b (q + 3), TypeOwn B ps us I T b M q s m G
  ctor : ∀ s < b (q + 3), ∀ c < ctorCount b (b (q + 4)) s, CtorOwn B ps us I T b M q s c m G

omit N [CmpHost N B] H T C hO hP hb hbS in
theorem OwnOk.stays (T : Nat → Option Tree) : Stays B (OwnOk B ps us I T b M q) := by
  intro _ _ _ _ _ _ hI Y h
  exact ⟨h.first, fun s hs => TypeOwn.stays _ _ hI Y (h.type s hs), fun s hs c hc => CtorOwn.stays _ _ _ hI Y (h.ctor s hs c hc)⟩

theorem wp_own (h : In B ps us I b (paramsAt G.term b q).reverse m G) (hq : q < 2 ^ 32) (h0 : l 0 = q) (h2 : l 2 = b (q + 1))
    (ht : ∀ s < b (q + 3), SharedTerm M (gcAt M (typeRow b (b (q + 4)) s) 6))
    (hc : ∀ s < b (q + 3), ∀ c < ctorCount b (b (q + 4)) s, SharedTerm M (gcAt M (ctorRow b (b (q + 4)) s c) 6) ∧
      (G.term (b (b (b (q + 4) + 16 * s + 4) + 16 * c + 7))).isSome)
    (hQ : ∀ m' l', (∀ y < 7, l' y = l y) → Ends B ps us I b m G (paramsAt G.term b q).reverse (OwnOk B ps us I G.term b M q) m' → Q m' l') :
    wp P (fun _ => True) n ownP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells h.inv.tabs .gc (by decide) _
  have b3 := b32 (q + 3); have b4 := b32 (q + 4)
  have a0 : ∀ {m' : Mem} {l' : Loc}, (∀ i, rd m' .bs i = b i) → l' 0 = q → ∀ i < 16, (at' (&0) i).eval m' l' = b (q + i) := fun hm hl i hi =>
    ev_at hm (ev_loc hl) (by omega) hi
  have low := @low7 l
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨f1, f2⟩ => ?_)))
  rw [a0 h.bs h0 4 (by decide)] at f1 f2 ⊢
  have a9 : ∀ i < 16, (at' (&9) i).eval m (set l 9 (b (q + 4))) = b (b (q + 4) + i) := fun i hi => ev_at h.bs (ev_loc (by simp [set])) (by omega) hi
  simp only [Cnd.holds, gcE_eval, a9 15 (by decide), a9 11 (by decide), gc, a0 h.bs (show set l 9 (b (q + 4)) 0 = q by simp [set, h0]) 1 (by decide)] at f1 f2
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 7) (N := b (q + 3)) (As := fun _ => (paramsAt G.term b q).reverse)
    (V := fun l' => ∀ y < 7, l' y = l y)
    (C := fun s m G' => TypeOwn B ps us I G.term b M q s m G' ∧ ∀ c < ctorCount b (b (q + 4)) s, CtorOwn B ps us I G.term b M q s c m G')
    (fun s => by intro _ _ _ _ _ _ hI Y h; exact ⟨TypeOwn.stays _ _ hI Y h.1, fun c hc => CtorOwn.stays _ _ _ hI Y (h.2 c hc)⟩) h (by simp [set, Exp.eval])
    (low (Nat.le_refl _) (low (by decide) fun _ _ => rfl)) ?_ ?_ fun m' l' ⟨G', S', i', D⟩ V _ =>
      hQ m' l' V ⟨G', S', i', ⟨f1, f2⟩, fun s hs => (D s hs).1, fun s hs => (D s hs).2⟩))
  · intro m' G' l' s h' V hi _
    simp only [Cnd.holds, a0 h'.bs ((V 0 (by decide)).trans h0) 3 (by decide), ev_loc hi]
  · intro k hk m₁ G₁ l₁ s hs i₁ T₁ V hi
    refine wp_seq (wp_seq (wp_ownType N T (fun i hi => C i (by omega)) hO hP hb hbS (s := s) (T₁ ▸ i₁) hq ((V 0 (by decide)).trans h0) ((V 2 (by decide)).trans h2) hi
      (by omega) (ht s hs) fun m₂ l₂ V₂ z9 E => ?_))
    rw [T₁] at E
    obtain ⟨G₂, S₂, i₂, D₂⟩ := E
    have T₂ := S₂.step.grow.ghost.term.trans T₁
    have c32 : ctorCount b (b (q + 4)) s < 2 ^ 32 := b32 _
    refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G₂) (i := 8) (N := ctorCount b (b (q + 4)) s)
      (As := fun _ => (paramsAt G.term b q).reverse) (V := fun l' => (∀ y < 8, l' y = l₂ y) ∧ l' 9 = b (q + 4) + 16 * s)
      (C := CtorOwn B ps us I G.term b M q s) (CtorOwn.stays _ _) i₂ (by simp [set, Exp.eval])
      ⟨fun y hy => by simp [set, show y ≠ 8 by omega], by simp [set, z9]⟩ ?_ ?_ fun m' l' E V' _ => ?_))
    · intro m' G' l' c h' V' hi _
      simp only [Cnd.holds, ev_at h'.bs (ev_loc V'.2) (by omega) (show 3 < 16 by decide), ev_loc hi]; rfl
    · intro k' hk' m₃ G₃ l₃ c hc' i₃ T₃ ⟨V₃, y9⟩ e8
      have T₃ := T₃.trans T₂
      have V₃' : ∀ y < 7, l₃ y = l y := fun y hy => (V₃ y (by omega)).trans ((V₂ y (by omega)).trans (V y hy))
      refine wp_seq (wp_ownCtor N T (fun i hi => C i (by omega)) hO hP hb hbS (s := s) (c := c) (T₃ ▸ i₃) hq ((V₃' 0 (by decide)).trans h0)
        ((V₃' 2 (by decide)).trans h2) e8 y9 (by omega) (by omega) (hc s hs c hc').1 (T₃ ▸ (hc s hs c hc').2) fun m₄ l₄ V₄ E => ?_)
      rw [T₃] at E
      refine wp_set ⟨E, ⟨fun y hy => ?_, ?_⟩, ?_⟩
      · simp only [set, show y ≠ 8 by omega, ite_false]; exact (V₄ y (by omega)).trans (V₃ y hy)
      · simp [set, V₄, y9]
      · simp only [set, Exp.eval, ite_true, V₄ 8 (by decide), e8]; omega
    · refine wp_set ⟨Ends.trans (TypeOwn.stays _ _) S₂ i₂.inv D₂ E, fun y hy => ?_, ?_⟩
      · simp only [set, show y ≠ 7 by omega, ite_false]; exact (V'.1 y (by omega)).trans ((V₂ y (by omega)).trans (V y hy))
      · simp only [set, Exp.eval, ite_true, V'.1 7 (by decide), V₂ 7 (by decide), hi]; omega

end

end Soulgem.R.Blk
