module

public import Soulgem.Checker.Blocks.BlkSee

/-! A term with parts stands after its parts, so a property of the other terms' constants extends to all constants. -/

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {e e' : Exp}
  {F : Prop} {s : Stmt} {f : Tree → Set Name} {X : Name → Prop}

structure Collects (f : Tree → Set Name) : Prop where
  app : ∀ a b, f (.app a b) ⊆ f a ∪ f b
  lam : ∀ a b, f (.lam a b) ⊆ f a ∪ f b
  pi : ∀ a b, f (.pi a b) ⊆ f a ∪ f b
  letE : ∀ a v b, f (.letE a v b) ⊆ f a ∪ f v ∪ f b
  proj : ∀ S i a, f (.proj S i a) ⊆ f (.const S ([])) ∪ f a

theorem names_collects : Collects Tree.names := by
  constructor <;> intros <;> simp [Tree.names]

theorem consts_collects (Φ : Table) : Collects (Tree.consts Φ) := by
  constructor <;> intros <;> simp [Tree.consts]

def Before (f : Tree → Set Name) (X : Name → Prop) (T : Nat → Option Tree) (b : Nat → Nat) (o i : Nat) : Prop :=
  ∀ p < i, ∀ u, T (b (o + 4 * p)) = some u → ∀ a ∈ f u, X a

def StepAt (f : Tree → Set Name) (X : Name → Prop) (T : Nat → Option Tree) (b : Nat → Nat) (o i : Nat) : Prop :=
  ∃ tt, T (b (o + 4 * i)) = some tt ∧ (Before f X T b o i → ∀ a ∈ f tt, X a)

theorem before_of_steps {T : Nat → Option Tree} {o n : Nat} (H : ∀ j < n, StepAt f X T b o j) : Before f X T b o n := by
  intro j hj
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro u hu
    obtain ⟨t', h1, h2⟩ := H j hj
    cases hu.symm.trans h1
    exact h2 fun p hp => ih p hp (by omega)

def partC (x : Nat) (o : Exp) (i : Nat) (a : Exp) : Cnd := at' (&(x + 1)) i ≺ &x ⋏ L .bs (o ⊞ .shl 2 (at' (&(x + 1)) i)) ≐ a

def listP (x : Nat) (n o : Exp) (cs : Stmt) (pc : Exp → Cnd) (ls : Stmt) : Stmt :=
  forP x n (x + 1 ≔ o ⊞ .shl 2 (&x) ;; x + 2 ≔ L .bs (&(x + 1)) ;;
    need (&(x + 2) ≺ #(2 ^ 31) ⋏ keptE (&(x + 2)) ⋏ .not (L .nd (&(x + 2)) ≐ #0)) ;; x + 3 ≔ L .nd (&(x + 2)) ;;
    .ite (&(x + 3) ≺ #(3 * 2 ^ 62)) (need (partC x o 1 (fnE (&(x + 3))) ⋏ partC x o 2 (argE (&(x + 3))))) (
    .ite (.shr 58 (&(x + 3)) ≐ #50) cs (
    .ite (.shr 58 (&(x + 3)) ≐ #51)
      (cellOf .lt .wt (&(x + 2)) (&(x + 3)) 0 (x + 4) ;; cellOf .lt .wt (&(x + 2)) (&(x + 3)) 1 (x + 5) ;; cellOf .lt .wt (&(x + 2)) (&(x + 3)) 2 (x + 6) ;;
        need (partC x o 1 (&(x + 4)) ⋏ partC x o 2 (&(x + 5)) ⋏ partC x o 3 (&(x + 6)))) (
    .ite (.shr 58 (&(x + 3)) ≐ #52)
      (cellOf .jt .jw (&(x + 2)) (&(x + 3)) 0 (x + 4) ;; cellOf .jt .jw (&(x + 2)) (&(x + 3)) 2 (x + 5) ;;
        need (pc (&(x + 4)) ⋏ partC x o 1 (&(x + 5)))) ls))))

structure Entry (m : Mem) (b : Nat → Nat) (l : Loc) (x o i t : Nat) (l' : Loc) : Prop where
  below : Below x l l'
  ix : l' x = i
  at_ : l' (x + 1) = o + 4 * i
  tm : l' (x + 2) = t
  nd : l' (x + 3) = rd m .nd t
  cell : t = b (o + 4 * i)

theorem Entry.on {o i t : Nat} {l₁ l₂ : Loc} (h : Entry m b l x o i t l₁) (L : Below (x + 4) l₁ l₂) : Entry m b l x o i t l₂ where
  below := h.below.trans (L.mono (by omega))
  ix := (L _ (by omega)).trans h.ix
  at_ := (L _ (by omega)).trans h.at_
  tm := (L _ (by omega)).trans h.tm
  nd := (L _ (by omega)).trans h.nd
  cell := h.cell

omit [Tabs B] in
theorem Shows.cellOf {c c' : Col} {i t : Nat} (hy : k ≤ y) (hi : i < 3) (h1 : e.eval m l = t) (h2 : e'.eval m l = rd m .nd t)
    (h : ∀ l', Below y l l' → l' y = rd m (if t < 2 ^ 30 then c else c') (idxOf (rd m .nd t) * 3 + i) → Shows P m (y + 1) s l' F) :
    Shows P m k (Blk.cellOf c c' e e' i y ;; s) l F := by
  have ad : ∀ d, (L d (.mul (idxE e') #3 ⊞ #i)).eval m l = rd m d (idxOf (rd m .nd t) * 3 + i) := fun d => by
    have h' : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have h3 : (idxE e').eval m l = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, h2]; rfl
    simp only [Exp.eval] at h3 ⊢
    rw [h3]; congr 1; omega
  intro n
  have fin : ∀ d, d = (if t < 2 ^ 30 then c else c') → wp P (fun _ => True) n (y ≔ L d (.mul (idxE e') #3 ⊞ #i))
      (fun m' l' => wp P (fun _ => True) n s (fun m' l' => m' = m ∧ Below k l l' ∧ F) m' l') m l := fun d hd => by
    refine wp_set (wp_mono (h _ (.set (Nat.le_refl _)) (by rw [← hd]; simp only [set, ite_true, ad]) n) ?_)
    rintro m' l' ⟨rfl, h1, h2⟩
    exact ⟨rfl, .trans (.set hy) (h1.mono (by omega)), h2⟩
  refine wp_seq (wp_ite (fun g => fin _ ?_) fun g => fin _ ?_)
  · have g : e.eval m l < 2 ^ 30 := g
    rw [h1] at g; rw [ite_eq_left g]
  · have g : ¬ e.eval m l < 2 ^ 30 := g
    rw [h1] at g; rw [ite_eq_right g]

omit [Tabs B] in
theorem partC_ok (hb : ∀ i, rd m .bs i = b i) {eo a : Exp} {o i c : Nat} (h2 : eo.eval m l = o) (e0 : l x = i) (e1 : l (x + 1) = o + 4 * i)
    (ho : o < 2 ^ 32) (hi : i < 2 ^ 32) (hc : c < 16) (h : (partC x eo c a).holds m l) : ∃ p < i, b (o + 4 * p) = a.eval m l := by
  obtain ⟨g1, g2⟩ := h
  simp only [Cnd.holds, Exp.eval, e0, e1, h2, hb] at g1 g2
  refine ⟨_, g1, ?_⟩
  rw [← g2]
  generalize b ((o + 4 * i + c) % 2 ^ 64) = p at *
  congr 1; omega

theorem listP_ok (N : Naming) [CmpHost N B] (hf : Collects f) (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {en eo : Exp} {n o : Nat}
    {cs ls : Stmt} {pc : Exp → Cnd} (h1 : Val m x l en n) (h2 : Val m x l eo o) (hn : n < 2 ^ 32) (ho : o < 2 ^ 32)
    (hc : ∀ i < n, ∀ t l' S us, Entry m b l x o i t l' → G.term t = some (.const S us) → G.name (idxOf (rd m .nd t)) = some S →
      Shows P m (x + 4) cs l' (Before f X G.term b o i → ∀ a ∈ f (.const S us), X a))
    (hp : ∀ i < n, ∀ t l' e S, Entry m b l x o i t l' → (pc e).holds m l' → G.name (e.eval m l') = some S →
      Before f X G.term b o i → ∀ a ∈ f (.const S ([])), X a)
    (hl : ∀ i < n, ∀ t l' tt, Entry m b l x o i t l' → G.term t = some tt → 48 ≤ rd m .nd t / 2 ^ 58 → rd m .nd t / 2 ^ 58 ≠ 50 →
      rd m .nd t / 2 ^ 58 ≠ 51 → rd m .nd t / 2 ^ 58 ≠ 52 → Shows P m (x + 4) ls l' (Before f X G.term b o i → ∀ a ∈ f tt, X a)) :
    Shows P m x (listP x en eo cs pc ls) l (∀ i < n, StepAt f X G.term b o i) := by
  refine .all (Nat.le_refl _) h1 (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 =>
    .need' fun ⟨g1, g2, g3⟩ => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  have hi' : i < 2 ^ 32 := by omega
  have e2 : l2 (x + 1) = o + 4 * i := by
    rw [e2]; have := h2 l1 L1; simp only [Exp.eval, e1] at this ⊢; rw [this]; omega
  have e3 : l3 (x + 2) = b (o + 4 * i) := by rw [e3]; simp only [Exp.eval, e2, hb]
  obtain ⟨t, ht⟩ : ∃ t, t = b (o + 4 * i) := ⟨_, rfl⟩
  rw [← ht] at e3
  have e4 : l4 (x + 3) = rd m .nd t := by rw [e4]; simp only [Exp.eval, e3]
  obtain ⟨tt, hu⟩ := CmpHost.used N hI.tabs g1 (keptE_ok g2) g3
  replace hu : G.term t = some tt := e3 ▸ hu
  have node := (hI.terms _ _ hu).node
  have Z : Entry m b l x o i t l4 := ⟨L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans (L4.mono (by omega)))),
    (L4 _ (by omega)).trans ((L3 _ (by omega)).trans ((L2 _ (by omega)).trans e1)), (L4 _ (by omega)).trans ((L3 _ (by omega)).trans e2),
    (L4 _ (by omega)).trans e3, e4, ht⟩
  have prt : ∀ {l' a c u}, Entry m b l x o i t l' → (partC x eo c a).holds m l' → c < 16 → G.term (a.eval m l') = some u →
      Before f X G.term b o i → ∀ a ∈ f u, X a := fun R h hc hu H => by
    obtain ⟨p, hp, e⟩ := partC_ok hb (h2 _ R.below) R.ix R.at_ ho hi' hc h
    exact H p hp _ (e ▸ hu)
  have fin : ∀ {s l'}, Shows P m (x + 4) s l' (Before f X G.term b o i → ∀ a ∈ f tt, X a) → Shows P m (x + 4) s l' (StepAt f X G.term b o i) :=
    fun h => h.weaken fun h => ⟨tt, ht ▸ hu, h⟩
  refine .ite (fun c1 => fin (.need fun ⟨p1, p2⟩ => ?_)) fun c1 => .ite (fun c2 => fin ?_) fun c2 => .ite (fun c3 => fin ?_) fun c3 =>
    .ite (fun c4 => fin ?_) fun c4 => fin ?_
  all_goals simp only [Cnd.holds, Exp.eval, e4] at c1
  all_goals try simp only [Cnd.holds, Exp.eval, e4] at c2
  all_goals try simp only [Cnd.holds, Exp.eval, e4] at c3
  all_goals try simp only [Cnd.holds, Exp.eval, e4] at c4
  · have q1 : (fnE (&(x + 3))).eval m l4 = fnOf (rd m .nd t) := by simp only [fnE, Exp.eval, e4]; rfl
    have q2 : (argE (&(x + 3))).eval m l4 = argOf (rd m .nd t) := by simp only [argE, Exp.eval, e4]; rfl
    have two : ∀ {g a : Tree}, G.term (fnOf (rd m .nd t)) = some g → G.term (argOf (rd m .nd t)) = some a → f tt ⊆ f g ∪ f a →
        Before f X G.term b o i → ∀ a ∈ f tt, X a := fun hg ha hs H S hS => (hs hS).elim (prt Z p1 (by decide) (q1 ▸ hg) H S) (prt Z p2 (by decide) (q2 ▸ ha) H S)
    cases node with
    | app _ hg ha => exact two hg ha (hf.app _ _)
    | lam _ ha => exact two (CmpHost.dom N hI.tabs (.inl hu)) ha (hf.lam _ _)
    | pi _ ha => exact two (CmpHost.dom N hI.tabs (.inr hu)) ha (hf.pi _ _)
    | _ => omega
  · cases node with
    | const _ hn _ => exact hc i hi t l4 _ _ Z hu hn
    | _ => omega
  · obtain ⟨A, v, d, rfl, hv, hb'⟩ : ∃ A v d, tt = .letE A v d ∧ G.term (part m t 1) = some v ∧ G.term (part m t 2) = some d := by
      cases node with
      | letE _ h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩
      | _ => omega
    have hA := CmpHost.letE N hI.tabs hu
    refine .cellOf (Nat.le_refl _) (by decide) Z.tm e4 fun l5 L5 e5 => .cellOf (Nat.le_refl _) (by decide) (Z.on L5).tm (Z.on L5).nd fun l6 L6 e6 => ?_
    have Z6 := (Z.on L5).on (L6.mono (by omega))
    refine .cellOf (Nat.le_refl _) (by decide) Z6.tm Z6.nd fun l7 L7 e7 => .need fun ⟨p1, p2, p3⟩ => ?_
    have Z7 := Z6.on (L7.mono (by omega))
    have f1 : l7 (x + 4) = part m t 0 := (L7 _ (by omega)).trans ((L6 _ (by omega)).trans e5)
    have f2 : l7 (x + 5) = part m t 1 := (L7 _ (by omega)).trans e6
    have f3 : l7 (x + 6) = part m t 2 := e7
    intro H S hS
    rcases hf.letE _ _ _ hS with (hS | hS) | hS
    · exact prt Z7 p1 (by decide) (show G.term (l7 (x + 4)) = _ from f1 ▸ hA) H S hS
    · exact prt Z7 p2 (by decide) (show G.term (l7 (x + 5)) = _ from f2 ▸ hv) H S hS
    · exact prt Z7 p3 (by decide) (show G.term (l7 (x + 6)) = _ from f3 ▸ hb') H S hS
  · obtain ⟨S', i', d, rfl, hn, hd'⟩ : ∃ S i d, tt = .proj S i d ∧ G.name (pcell m t 0) = some S ∧ G.term (pcell m t 2) = some d := by
      cases node with
      | proj _ h1 _ h2 => exact ⟨_, _, _, rfl, h1, h2⟩
      | _ => omega
    refine .cellOf (Nat.le_refl _) (by decide) Z.tm e4 fun l5 L5 e5 => .cellOf (Nat.le_refl _) (by decide) (Z.on L5).tm (Z.on L5).nd fun l6 L6 e6 =>
      .need fun ⟨p1, p2⟩ => ?_
    have Z6 := (Z.on L5).on (L6.mono (by omega))
    have f1 : l6 (x + 4) = pcell m t 0 := (L6 _ (by omega)).trans e5
    intro H S hS
    rcases hf.proj _ _ _ hS with hS | hS
    · exact hp i hi t l6 _ _ Z6 p1 (show G.name (l6 (x + 4)) = _ from f1 ▸ hn) H S hS
    · exact prt Z6 p2 (by decide) (show G.term (l6 (x + 5)) = _ from (show l6 (x + 5) = pcell m t 2 from e6) ▸ hd') H S hS
  · exact hl i hi t l4 tt Z hu (by omega) c2 c3 c4

end Soulgem.R.Blk
