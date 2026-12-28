module

public import Soulgem.Checker.Blocks.RecField

@[expose] public section

namespace Soulgem

theorem Tree.reads_bdd (t : Tree) : ∃ n, ∀ i, t.reads i → i < n := by
  induction t with
  | bvar i => exact ⟨i + 1, fun j h => by cases h; omega⟩
  | atom | sort | const | lit => exact ⟨0, fun _ h => h.elim⟩
  | proj _ _ _ ih => exact ih
  | app _ _ h1 h2 =>
    obtain ⟨n, h1⟩ := h1; obtain ⟨n', h2⟩ := h2
    exact ⟨n + n', fun i h => by rcases h with h | h <;> [have := h1 i h; have := h2 i h] <;> omega⟩
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    obtain ⟨n, h1⟩ := h1; obtain ⟨n', h2⟩ := h2
    exact ⟨n + n', fun i h => by rcases h with h | h <;> [have := h1 i h; have := h2 _ h] <;> omega⟩
  | letE _ _ _ h1 h2 h3 =>
    obtain ⟨n, h1⟩ := h1; obtain ⟨n', h2⟩ := h2; obtain ⟨n'', h3⟩ := h3
    exact ⟨n + n' + n'', fun i h => by rcases h with h | h | h <;> [have := h1 i h; have := h2 i h; have := h3 _ h] <;> omega⟩

theorem Tree.apps_inj {f f' : Tree} : ∀ {as as' : List Tree}, as.length = as'.length → f.apps as = f'.apps as' → f = f' ∧ as = as'
  | [], [], _, h => ⟨h, rfl⟩
  | a :: as, a' :: as', hl, h => by
    obtain ⟨h1, h2⟩ := apps_inj (f := .app f a) (f' := .app f' a') (Nat.succ.inj hl) h
    cases h1; exact ⟨rfl, by rw [h2]⟩

namespace R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

structure GroupKnown (Φ : Table) (G : Ghost) (S : DSkel) (rb : RawBlock) (ps : List Name) (g w cv n : Nat) : Prop where
  count : (S.groupAt Φ rb (selfLevels rb.params) S.np g).params.length = n
  head : ∃ a, G.term w = some ((Tree.const a (S.groupAt Φ rb (selfLevels rb.params) S.np g).levels).apps (S.groupAt Φ rb (selfLevels rb.params) S.np g).params)
  const : ∃ a T, G.term cv = some (.const a (S.groupAt Φ rb (selfLevels rb.params) S.np g).levels) ∧ Φ.typeOf a = some ((S.record Φ rb g).params, T)
  ne : cv ≠ 2 ^ 31
  levels : ((Tree.const .anonymous (S.groupAt Φ rb (selfLevels rb.params) S.np g).levels).apps (S.groupAt Φ rb (selfLevels rb.params) S.np g).params).levelsIn ps

def atGroup (S : DSkel) (Φ : Table) (rb : RawBlock) (g : Nat) (c : Name) : Tree :=
  (Tree.const c (S.groupAt Φ rb (selfLevels rb.params) S.np g).levels).apps (S.groupAt Φ rb (selfLevels rb.params) S.np g).params

section
variable {S : DSkel} {rb : RawBlock} {ps : List Name} {g w cv n : Nat} (K : GroupKnown Φ G S rb ps g w cv n)
include K

theorem GroupKnown.levels_at (c : Name) : (atGroup S Φ rb g c).levelsIn ps := by
  obtain ⟨h1, h2⟩ := Tree.levelsIn_args K.levels
  have : ∀ {as : List Tree} {t : Tree}, t.levelsIn ps → (∀ a ∈ as, a.levelsIn ps) → (t.apps as).levelsIn ps := by
    intro as; induction as with
    | nil => exact fun h _ => h
    | cons a as ih => exact fun h h' => ih (Bool.and_eq_true_iff.mpr ⟨h, h' a List.mem_cons_self⟩) fun x hx => h' x (List.mem_cons_of_mem _ hx)
  exact this h1 h2

theorem GroupKnown.level (D : Nat) : ∀ u ∈ (S.groupAt Φ rb (selfLevels rb.params) D g).levels, u.levelsIn ps := by
  have h1 := (Tree.levelsIn_args K.levels).1
  rw [(DSkel.groupAt_levels (S := S) (Φ := Φ) (b := rb) (ls := selfLevels rb.params) D S.np g).1]
  simpa only [Tree.levelsIn, List.all_eq_true] using h1

theorem GroupKnown.lifted {N : Naming} {e E s : Nat} {w' : Tree} {f : Frm} {c : Name} {t : Tree} (h : FrameIs N Φ m G e w' 0 s 0 (2 ^ 31) ps f)
    (hN : ∀ {us}, N.own ps us → Whole ps us) (hw : w'.levelsIn ps) (hS : S.InstsOK Φ rb) (hE : S.np + s = E) (r : RowIs Φ m G e 0 (atGroup S Φ rb g c) t) :
    Written (Ann Φ) ps ((Tree.const c (S.groupAt Φ rb (selfLevels rb.params) E g).levels).apps (S.groupAt Φ rb (selfLevels rb.params) E g).params) t := by
  obtain ⟨n', hn⟩ := (atGroup S Φ rb g c).reads_bdd
  have := (h.up hN hw (List.Subset.refl ps) n').lift ⟨K.levels_at c, hn⟩ r
  have e1 := S.groupAt_lift (Φ := Φ) (b := rb) (ls := selfLevels rb.params) hS (Nat.le_refl _) s g
  rw [hE] at e1
  rw [atGroup, Tree.lift_apps, ← e1, ← (DSkel.groupAt_levels (S := S) (Φ := Φ) (b := rb) (ls := selfLevels rb.params) E S.np g).1] at this
  exact this

end

def sameArgsP (x : Nat) (t u n : Exp) : Stmt :=
  x + 1 ≔ t ;; x + 2 ≔ u ;; upto x n (need (L .nd &(x + 1) ≺ #(2 ^ 62) ⋏ L .nd &(x + 2) ≺ #(2 ^ 62) ⋏ argE (L .nd &(x + 1)) ≐ argE (L .nd &(x + 2))) ;;
    x + 1 ≔ fnE (L .nd &(x + 1)) ;; x + 2 ≔ fnE (L .nd &(x + 2)))

omit [Stat B] [Need B] in
theorem Shows.sameArgs (hI : Inv m G B) {x n : Nat} {et eu en : Exp} {T U : Tree} (hk : k ≤ x) (hT : G.term (et.eval m l) = some T)
    (hU : ∀ l', Below (x + 1) l l' → G.term (eu.eval m l') = some U) (hn : Val m x l en n) (n32 : n < 2 ^ 32)
    (h : ∀ l' (t u : Tree) (as : List Tree), Below x l l' → G.term (l' (x + 1)) = some t → as.length = n → T = t.apps as → U = u.apps as → Shows P m k s l' F) :
    Shows P m k (sameArgsP x et eu en ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_upto (k := n) (fun j l' => Below x l l' ∧ ∃ t u as, G.term (l' (x + 1)) = some t ∧
    G.term (l' (x + 2)) = some u ∧ as.length = j ∧ T = Tree.apps t as ∧ U = Tree.apps u as) ?_ (by omega) (fun j l' h _ => hn l' h.1) ?_ ?_)))))
  · have u0 := hU _ (.set (l := l) (x := x + 1) (v := et.eval m l) (Nat.le_refl _))
    refine ⟨.trans (.set (by omega)) (.trans (.set (by omega)) (.set (Nat.le_refl _))), T, U, [], ?_, ?_, rfl, rfl, rfl⟩
    · simpa [set] using hT
    · simpa [set] using u0
  · rintro _ - j hj l' ⟨L, t, u, as, h1, h2, h3, h4, h5⟩ hi
    refine wp_seq (wp_need fun ⟨g1, g2, g3⟩ => ?_)
    obtain ⟨t', a, rfl, a1, a2⟩ := app_of hI h1 g1
    obtain ⟨u', a', rfl, a3, a4⟩ := app_of hI h2 g2
    have g3 : argOf (rd m .nd (l' (x + 1))) = argOf (rd m .nd (l' (x + 2))) := g3
    rw [g3, a4] at a2; cases a2
    refine wp_seq (wp_set (wp_set ⟨rfl, ?_, ?_, t', u', a :: as, ?_, ?_, by simp [h3], h4, h5⟩))
    · simp only [set, show x ≠ x + 1 by omega, show x ≠ x + 2 by omega, ite_false]; exact hi
    · exact L.trans (.trans (.set (by omega)) (.trans (.set (by omega)) (.set (Nat.le_refl _))))
    · simp only [set, show x + 1 ≠ x by omega, show x + 1 ≠ x + 2 by omega, ite_false, ite_true, fnE, Exp.eval]; exact a1
    · simp only [set, show x + 2 ≠ x by omega, show x + 2 ≠ x + 1 by omega, ite_false, ite_true, fnE, Exp.eval]; exact a3
  · rintro l' ⟨L, t, u, as, h1, h2, h3, h4, h5⟩ -
    refine wp_mono (h l' t u as L h1 h3 h4 h5 fu) ?_
    rintro _ l2 ⟨rfl, L2, w⟩
    exact ⟨rfl, (L.mono hk).trans (L2.mono (by omega)), w⟩

def atGroupP (x : Nat) (a W CV n : Exp) (s : Stmt) : Stmt :=
  hint x ;; termP (&x) ;; sameArgsP (x + 1) (&x) W n ;; constP (&(x + 2)) a (.low 27 (L .nd CV)) ;; s

omit [Stat B] [Need B] in
theorem atGroupP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {S : DSkel} {rb : RawBlock} {ps : List Name} {x g w cv n a : Nat} {c : Name} {ea eW eC en : Exp}
    (K : GroupKnown Φ G S rb ps g w cv n) (hx : x + 3 ≤ 99) (ha : Val m x l ea a) (hc : G.name a = some c) (hW : Val m x l eW w) (hC : Val m x l eC cv)
    (hn : Val m x l en n) (n32 : n < 2 ^ 32) (h : ∀ l', Below x l l' → G.term (l' x) = some (atGroup S Φ rb g c) → Shows P m (x + 1) s l' F) :
    Shows P m x (atGroupP x ea eW eC en s) l F := by
  refine .hint (x := x) (Nat.le_refl _) (by omega) fun v _ l1 L1 e1 => .term N hI fun u hu => ?_
  obtain ⟨a₀, hw⟩ := K.head
  have up : ∀ {e : Exp} {w : Nat}, Val m x l e w → Val m (x + 1) l1 e w := fun h => (h.on L1 (Nat.le_refl _)).up (Nat.le_succ _)
  refine .sameArgs hI (Nat.le_refl _) hu (fun l' L => by rw [up hW l' (L.mono (Nat.le_succ _))]; exact hw) (up hn) n32 fun l2 t u' as L2 h1 h2 h3 h4 => ?_
  have L12 := L1.trans (L2.mono (Nat.le_succ x))
  refine .seq (constP_ok N hI rfl (ha l2 L12) (p := rd m .nd cv % 2 ^ 27) (by simp only [Exp.eval, hC l2 L12])) fun l3 L3 ⟨c', us, h5, h6, h7⟩ => ?_
  obtain ⟨a₁, T, hv, -⟩ := K.const
  have hl : G.list (rd m .nd cv % 2 ^ 27) = some (S.groupAt Φ rb (selfLevels rb.params) S.np g).levels := by
    cases (hI.terms _ _ hv).node with | const _ _ h => exact h
  have h5 : G.term (l2 (x + 1 + 1)) = some (.const c' us) := h5
  rw [h1] at h5; cases h5
  cases hc.symm.trans h6
  cases hl.symm.trans h7
  obtain ⟨-, rfl⟩ := Tree.apps_inj (by rw [K.count, h2]) h4
  refine h l3 (L12.trans (L3.mono (by omega))) ?_
  rw [L3 x (by omega), L2 x (by omega)]
  exact hu.trans (congrArg some h3)

end R.Blk

end Soulgem
