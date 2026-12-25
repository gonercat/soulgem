module

public import Soulgem.Checker.Blocks.BlkCont
public import Soulgem.Checker.Blocks.BlkShow
public import Soulgem.Theory.Blocks.Nests

@[expose] public section

namespace Soulgem

open Metalean

namespace Spelt

theorem put {t u : Tree} (h : Spelt t u) (W : Nat → Tree) (d : Nat) : Spelt (t.put W d) (u.put W d) := by
  induction h generalizing d with
  | refl => exact .refl _
  | app _ _ h1 h2 => exact .app (h1 d) (h2 d)
  | lam _ _ h1 h2 => exact .lam (h1 d) (h2 _)
  | pi _ _ h1 h2 => exact .pi (h1 d) (h2 _)
  | sort h => exact .sort h
  | const h => exact .const h
  | proj _ h => exact .proj (h d)
  | letE _ _ _ h1 h2 h3 => exact .letE (h1 d) (h2 d) (h3 _)

end Spelt

theorem LevelEq.subst {ps : List Name} {us vs : List RawLevel} (h : List.Forall₂ LevelEq us vs) (l : RawLevel) :
    LevelEq (l.subst ps us) (l.subst ps vs) := by
  have hl := h.length_eq
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih => intro _ lv; simp only [RawLevel.subst, RawLevel.eval, ih lv]
  | max a b h1 h2 | imax a b h1 h2 => intro _ lv; simp only [RawLevel.subst, RawLevel.eval, h1 lv, h2 lv]
  | param n =>
    intro _ lv
    simp only [RawLevel.subst, List.getD_eq_getElem?_getD]
    generalize ps.idxOf n = i
    by_cases hi : i < us.length
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)]
      exact (List.forall₂_iff_get.mp h).2 i hi (hl ▸ hi) lv
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem Tree.instL_spelt {ps : List Name} {us vs : List RawLevel} (h : List.Forall₂ LevelEq us vs) : ∀ t : Tree, Spelt (t.instL ps us) (t.instL ps vs)
  | .atom .. | .bvar _ | .lit _ => .refl _
  | .sort l => .sort (LevelEq.subst h l)
  | .const c ls => .const fun lv => by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun l _ => LevelEq.subst h l lv
  | .app f a => .app (instL_spelt h f) (instL_spelt h a)
  | .lam a b => .lam (instL_spelt h a) (instL_spelt h b)
  | .pi a b => .pi (instL_spelt h a) (instL_spelt h b)
  | .letE a v b => .letE (instL_spelt h a) (instL_spelt h v) (instL_spelt h b)
  | .proj _ _ e => .proj (instL_spelt h e)

theorem Tree.put_congr {W W' : Nat → Tree} : ∀ {t : Tree} {d : Nat}, (∀ i, t.reads (i + d) → W i = W' i) → t.put W d = t.put W' d
  | .atom .., _, _ | .sort _, _, _ | .const .., _, _ | .lit _, _, _ => rfl
  | .bvar i, d, h => by
    simp only [put]; split
    · rfl
    · rw [h (i - d) (show i = i - d + d by omega)]
  | .app f a, d, h => by simp only [put]; rw [put_congr fun i hi => h i (.inl hi), put_congr fun i hi => h i (.inr hi)]
  | .lam a b, d, h | .pi a b, d, h => by simp only [put]; rw [put_congr fun i hi => h i (.inl hi), put_congr fun i hi => h i (.inr hi)]
  | .letE a v b, d, h => by
    simp only [put]; rw [put_congr fun i hi => h i (.inl hi), put_congr fun i hi => h i (.inr (.inl hi)), put_congr fun i hi => h i (.inr (.inr hi))]
  | .proj _ _ e, d, h => by simp only [put]; rw [put_congr (t := e) h]

end Soulgem

namespace Soulgem.R.Blk

open Metalean

def rowP (p g t e : Exp) : Stmt := need (p ≺ C 160 ⋏ L .xg p ≐ cell g t ⋏ L .xe p ≐ .shl 32 e ⊞ #1)

/-- `&t` is applied to the first `k` terms of the table at `a`; `&t` becomes the head. `i` and `w` are clobbered. -/
def unappP (t i w : Nat) (k a : Exp) : Stmt :=
  upto i k (w ≔ L .nd (&t) ;; need (&w ≺ #(2 ^ 62) ⋏ argE (&w) ≐ L .bs (a ⊞ (k ⊟ #1 ⊟ &i))) ;; t ≔ fnE (&w))

/-- `&t` is a chain of `k` function types with the domains of the telescope at `a`; `&t` becomes its end. -/
def domsP (t i w : Nat) (k a : Exp) : Stmt :=
  upto i k (w ≔ L .nd (&t) ;; need (.shr 62 (&w) ≐ #2 ⋏ fnE (&w) ≐ L .bs (a ⊞ .shl 1 (&i))) ;; t ≔ argE (&w))

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {b : Nat → Nat}

theorem set_off {l l' : Loc} {S : List Nat} (h : ∀ z, z ∉ S → l' z = l z) {y : Nat} (hy : y ∈ S) (v : Nat) : ∀ z, z ∉ S → set l' y v z = l z := by
  intro z hz
  have e : z ≠ y := by rintro rfl; exact hz hy
  simp only [set, e, ite_false]; exact h z hz

theorem wp_row (N : Naming) [CmpHost N B] (hI : Inv m G B) {ep eg et ee : Exp} (hg : eg.eval m l < 2 ^ 32) (ht : et.eval m l < 2 ^ 32)
    (he : ee.eval m l < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ g t f, G.term (eg.eval m l) = some g → G.term (et.eval m l) = some t → FrmAt m G (ee.eval m l) f →
      Spelt ((g.instL f.ps f.us).put f.at_ 0) (t.instL f.ps₀ f.us₀) → Q m l) : wp P (fun _ => True) n (rowP ep eg et ee) Q m l := by
  refine wp_need fun ⟨h1, h2, h3⟩ => ?_
  simp only [Cnd.holds, Exp.eval, cell] at h1 h2 h3
  obtain ⟨-, g, t, f, e1, e2, e3, e4, -⟩ := (CmpHost.rows (N := N) hI.tabs).row _ h1
  generalize ep.eval m l = p at *
  rw [show rd m .xg p / 2 ^ 32 = eg.eval m l by omega] at e1
  rw [show rd m .xg p % 2 ^ 32 = et.eval m l by omega] at e2
  generalize rd m .xe p = w at *
  rw [show w / 2 ^ 32 = ee.eval m l by omega] at e3
  rw [show w % 4 = 1 by omega, show w / 4 % 2 ^ 15 = 0 by omega, show w / 2 ^ 17 % 2 ^ 15 = 0 by omega] at e4
  have := e4.rel
  simp only [Frm.gen, ite_true, EqUpTo] at this
  exact hQ g t f e1 e2 e3 this

theorem wp_head (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {t i w k a : Nat} {ek ea : Exp} {u : Tree} (hu : G.term (l t) = some u)
    (hd : [t, i, w].Nodup) (h1 : Off m l ([t, i, w]) ek k) (h2 : Off m l ([t, i, w]) ea a) (hk : k < 2 ^ 32) (ha : a < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ l' x, (∀ y, y ∉ [t, i, w] → l' y = l y) → G.term (l' t) = some x → u = x.apps ((List.range k).map fun j => tmAt G.term (b (a + j))) → Q m l') :
    wp P (fun _ => True) n (unappP t i w ek ea) Q m l := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨a1, a2⟩, a3⟩ := hd
  refine wp_upto (k := k) (fun j l' => (∀ y, y ∉ [t, i, w] → l' y = l y) ∧ ∃ x, G.term (l' t) = some x ∧
      u = x.apps (((List.range k).map fun j => tmAt G.term (b (a + j))).drop (k - j)))
    ⟨set_off (fun _ _ => rfl) (by simp) 0, u, by simp [set, a1, hu], by rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]; rfl⟩ (by omega) (fun j l' h _ => h1 l' h.1) ?_
    fun l' ⟨V, x, hx, e⟩ _ => hQ l' x V hx (by simpa using e)
  rintro k' _ j hj l' ⟨V, x, hx, e⟩ ij
  refine wp_seq (wp_set (wp_seq (wp_need fun h => wp_set ?_)))
  obtain ⟨g1, g2⟩ := h
  have K := set_off V (y := w) (by simp) (rd m .nd (l' t))
  have aj := Nat.lt_of_le_of_lt (Nat.le_add_right a (k - 1 - j)) (show a + (k - 1 - j) < 2 ^ 64 by omega)
  have e1 : ((k + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - j) % 2 ^ 64 = k - 1 - j := by omega
  have e2 : (a + (k - 1 - j)) % 2 ^ 64 = a + (k - 1 - j) := by omega
  simp only [Cnd.holds, Exp.eval, argE, h1 _ K, h2 _ K] at g1 g2
  simp only [set, ite_true, a3, ite_false, ij, hb, e1, e2] at g1 g2
  obtain ⟨f, c, rfl⟩ : ∃ f a, x = .app f a := by
    cases (hI.terms _ _ hx).node <;> first | exact ⟨_, _, rfl⟩ | omega
  obtain ⟨hf, hc⟩ : G.term (fnOf (rd m .nd (l' t))) = some f ∧ G.term (argOf (rd m .nd (l' t))) = some c := by
    cases (hI.terms _ _ hx).node with | app _ h1 h2 => exact ⟨h1, h2⟩
  have hc : G.term (rd m .nd (l' t) % 2 ^ 31) = some c := hc
  rw [g2] at hc
  refine ⟨rfl, by simp [set, Ne.symm a1, a3, ij], set_off (set_off K (by simp) _) (by simp) _, f, ?_, ?_⟩
  · simp only [set, a1, ite_false, ite_true, fnE, Exp.eval]; exact hf
  · rw [e, show k - j = (k - (j + 1)) + 1 by omega]
    conv => rhs; rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show k - (j + 1) = k - 1 - j by omega, show tmAt G.term (b (a + (k - 1 - j))) = c by simp [tmAt, hc]]
    rfl

theorem wp_doms (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {t i w k a : Nat} {ek ea : Exp} {u : Tree} (hu : G.term (l t) = some u)
    (hd : [t, i, w].Nodup) (h1 : Off m l ([t, i, w]) ek k) (h2 : Off m l ([t, i, w]) ea a) (hk : k < 2 ^ 32) (ha : a < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ l' x, (∀ y, y ∉ [t, i, w] → l' y = l y) → G.term (l' t) = some x → u = ((teleAt G.term b a k).map Prod.fst).foldr .pi x → Q m l') :
    wp P (fun _ => True) n (domsP t i w ek ea) Q m l := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨a1, a2⟩, a3⟩ := hd
  refine wp_upto (k := k) (fun j l' => (∀ y, y ∉ [t, i, w] → l' y = l y) ∧ ∃ x, G.term (l' t) = some x ∧
      u = ((teleAt G.term b a j).map Prod.fst).foldr .pi x)
    ⟨set_off (fun _ _ => rfl) (by simp) 0, u, by simp [set, a1, hu], by simp [teleAt]⟩ (by omega) (fun j l' h _ => h1 l' h.1) ?_
    fun l' ⟨V, x, hx, e⟩ _ => hQ l' x V hx e
  rintro k' _ j hj l' ⟨V, x, hx, e⟩ ij
  refine wp_seq (wp_set (wp_seq (wp_need fun h => wp_set ?_)))
  obtain ⟨g1, g2⟩ := h
  have K := set_off V (y := w) (by simp) (rd m .nd (l' t))
  have e2 : (a + j * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = a + 2 * j := by omega
  simp only [Cnd.holds, Exp.eval, fnE, h2 _ K] at g1 g2
  simp only [set, ite_true, a3, ite_false, ij, hb, e2] at g1 g2
  obtain ⟨A, c, rfl⟩ : ∃ f a, x = .pi f a := by
    cases (hI.terms _ _ hx).node <;> first | exact ⟨_, _, rfl⟩ | omega
  obtain ⟨hf, hc⟩ : G.term (fnOf (rd m .nd (l' t))) = some A ∧ G.term (argOf (rd m .nd (l' t))) = some c := by
    exact ⟨CmpHost.dom N hI.tabs (.inr hx), by cases (hI.terms _ _ hx).node; assumption⟩
  have hf : G.term (rd m .nd (l' t) / 2 ^ 31 % 2 ^ 31) = some A := hf
  rw [g2] at hf
  refine ⟨rfl, by simp [set, Ne.symm a1, a3, ij], set_off (set_off K (by simp) _) (by simp) _, c, ?_, ?_⟩
  · simp only [set, a1, ite_false, ite_true, argE, Exp.eval]; exact hc
  · rw [e, teleAt, teleAt, List.range_succ]
    simp [tmAt, hf]

theorem off_of {k v : Nat} {e : Exp} (h : ∀ l', Below k l l' → e.eval m l' = v) : Off m l ([k, k + 1, k + 2]) e v :=
  fun l' h' => h l' fun y hy => h' y (by simp; omega)

theorem Shows.need' {k : Nat} {c : Cnd} {t : Stmt} {F : Prop} (h : c.holds m l → Shows P m k t l F) : Shows P m k (Soulgem.R.need c ;; t) l F :=
  fun n => wp_seq (wp_need fun hc => h hc n)

theorem Shows.set' {k x : Nat} {e : Exp} {t : Stmt} {F : Prop} (hx : k ≤ x) (h : ∀ l', Below k l l' → l' x = e.eval m l → Shows P m k t l' F) :
    Shows P m k (x ≔ e ;; t) l F := by
  refine fun n => wp_seq (wp_set (wp_mono (h (set l x (e.eval m l)) (.set hx) (by simp [set]) n) ?_))
  rintro m' l' ⟨rfl, h1, h2⟩
  exact ⟨rfl, Below.trans (.set hx) h1, h2⟩

theorem Shows.row {k : Nat} (N : Naming) [CmpHost N B] (hI : Inv m G B) {ep eg et ee : Exp} {a c e : Nat} (hg : eg.eval m l = a) (ht : et.eval m l = c)
    (he : ee.eval m l = e) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (h32 : e < 2 ^ 32) {F : Prop}
    (h : ∀ f, FrmAt m G e f → (G.term c).isSome → Spelt (((tmAt G.term a).instL f.ps f.us).put f.at_ 0) ((tmAt G.term c).instL f.ps₀ f.us₀) → F) :
    Shows P m k (rowP ep eg et ee) l F := by
  subst hg ht he
  refine fun n => wp_row N hI ha hc h32 fun g t f h1 h2 h3 h4 => ⟨rfl, .refl _ _, h f h3 (by simp [h2]) ?_⟩
  simpa [tmAt, h1, h2] using h4

theorem Shows.head (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {k x N a : Nat} {ek ea : Exp} {u : Tree} {t : Stmt} {F : Prop} (hx : k ≤ x)
    (hu : G.term (l x) = some u) (h1 : ∀ l', Below x l l' → ek.eval m l' = N) (h2 : ∀ l', Below x l l' → ea.eval m l' = a)
    (hN : N < 2 ^ 32) (ha : a < 2 ^ 32) (h : ∀ l' e, Below x l l' → G.term (l' x) = some e →
      u = e.apps ((List.range N).map fun j => tmAt G.term (b (a + j))) → Shows P m x t l' F) :
    Shows P m k (unappP x (x + 1) (x + 2) ek ea ;; t) l F := by
  refine fun n => wp_seq (wp_head hI hb hu (by simp) (off_of h1) (off_of h2) hN ha fun l' e V he hue => ?_)
  have L : Below x l l' := fun y hy => V y (by simp; omega)
  exact wp_mono (h l' e L he hue n) fun _ _ ⟨a1, a2, a3⟩ => ⟨a1, (L.trans a2).mono hx, a3⟩

theorem Shows.doms (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {k x c a : Nat} {ek ea : Exp} {u : Tree} {t : Stmt} {F : Prop}
    (hx : k ≤ x) (hu : G.term (l x) = some u) (h1 : ∀ l', Below x l l' → ek.eval m l' = c) (h2 : ∀ l', Below x l l' → ea.eval m l' = a)
    (hc : c < 2 ^ 32) (ha : a < 2 ^ 32) (h : ∀ l' e, Below x l l' → G.term (l' x) = some e →
      u = ((teleAt G.term b a c).map Prod.fst).foldr .pi e → Shows P m x t l' F) :
    Shows P m k (domsP x (x + 1) (x + 2) ek ea ;; t) l F := by
  refine fun n => wp_seq (wp_doms N hI hb hu (by simp) (off_of h1) (off_of h2) hc ha fun l' e V he hue => ?_)
  have L : Below x l l' := fun y hy => V y (by simp; omega)
  exact wp_mono (h l' e L he hue n) fun _ _ ⟨a1, a2, a3⟩ => ⟨a1, (L.trans a2).mono hx, a3⟩

end Soulgem.R.Blk
