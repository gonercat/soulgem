module

public import Soulgem.Checker.Blocks.BlkHere
public import Soulgem.Checker.Blocks.BlkLink
public import Soulgem.Checker.Blocks.PutOwn

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {e e' : Exp} {v v' : Nat} {F : Prop} {s : Stmt}

def Val (m : Mem) (x : Nat) (l : Loc) (e : Exp) (v : Nat) : Prop := ∀ l', Below x l l' → e.eval m l' = v

namespace Val

theorem now (h : Val m x l e v) : e.eval m l = v := h l (.refl _ _)
theorem on (h : Val m x l e v) (L : Below y l l') (hx : x ≤ y) : Val m y l' e v := fun _ L' => h _ ((L.mono hx).trans (L'.mono hx))
theorem up (h : Val m x l e v) (hx : x ≤ y) : Val m y l e v := h.on (.refl _ _) hx
theorem loc (h : l y = v) (hy : y < x) : Val m x l (&y) v := fun _ L => (L y hy).trans h
theorem lit : Val m x l (#v) v := fun _ _ => rfl
theorem col (h : Val m x l e v) (c : Col) : Val m x l (L c e) (rd m c v) := fun _ L => by simp only [Exp.eval, h _ L]
theorem add (h : Val m x l e v) (h' : Val m x l e' v') (hv : v + v' < 2 ^ 64) : Val m x l (e ⊞ e') (v + v') := fun _ L => by
  simp only [Exp.eval, h _ L, h' _ L, Nat.mod_eq_of_lt hv]
theorem cell (h : Val m x l e v) (hb : ∀ i, rd m .bs i = b i) : Val m x l (L .bs e) (b v) := hb v ▸ h.col .bs
theorem at_ (h : Val m x l e v) (hb : ∀ i, rd m .bs i = b i) (hv : v < 2 ^ 41) (i : Nat) (hi : i < 16 := by decide) : Val m x l (at' e i) (b (v + i)) :=
  (h.add lit (by omega)).cell hb
theorem nth (h : Val m x l e v) (h' : Val m x l e' v') (hv : v < 2 ^ 32) (hv' : v' < 2 ^ 32) : Val m x l (Blk.nth e e') (v + 16 * v') := fun _ L => by
  simp only [Exp.eval, h _ L, h' _ L]; omega
theorem gc (h : Val m x l e v) (i : Nat) : Val m x l (gcE e i) (gcAt m v i) := fun _ L => by rw [gcE_eval, h _ L]
theorem back (h : Val m x l e v) (h' : Val m x l e' v') (hv : v < 2 ^ 32) (hv' : v' < v) : Val m x l (e ⊟ #1 ⊟ e') (v - 1 - v') := fun _ L => by
  simp only [Exp.eval, h _ L, h' _ L]; omega

end Val

def nodeE (t : Exp) (k : Nat) : Cnd := t ≺ #(2 ^ 31) ⋏ keptE t ⋏ .shr 58 (L .nd t) ≐ #k

variable {B : Blocks Φ} [Tabs B]

theorem nodeE_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {t : Nat} (ht : e.eval m l = t) (hk : k ≠ 0) (h : (nodeE e k).holds m l) :
    ∃ tt, G.term t = some tt ∧ rd m .nd t / 2 ^ 58 = k := by
  subst ht
  obtain ⟨h1, h2, h3⟩ := h
  have h3 : rd m .nd (e.eval m l) / 2 ^ 58 = k := h3
  obtain ⟨tt, h4⟩ := CmpHost.used N hI.tabs h1 (keptE_ok h2) fun h => by rw [h] at h3; omega
  exact ⟨tt, h4, h3⟩

def constP (t a p : Exp) : Stmt := need (nodeE t 50 ⋏ idxE (L .nd t) ≐ a ⋏ .low 27 (L .nd t) ≐ p)

def ConstAt (G : Ghost) (t a p : Nat) : Prop := ∃ c us, G.term t = some (.const c us) ∧ G.name a = some c ∧ G.list p = some us

theorem constP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {et ea ep : Exp} {t a p : Nat} (h1 : et.eval m l = t) (h2 : ea.eval m l = a)
    (h3 : ep.eval m l = p) : Shows P m k (constP et ea ep) l (ConstAt G t a p) := by
  refine .need fun ⟨g1, g2, g3⟩ => ?_
  obtain ⟨tt, h4, h5⟩ := nodeE_ok N hI h1 (by decide) g1
  have g2 : idxOf (rd m .nd (et.eval m l)) = ea.eval m l := g2
  have g3 : rd m .nd (et.eval m l) % 2 ^ 27 = ep.eval m l := g3
  rw [h1, h2] at g2; rw [h1, h3] at g3
  cases (hI.terms _ _ h4).node with
  | const _ h6 h7 => exact ⟨_, _, h4, g2 ▸ h6, g3 ▸ h7⟩
  | _ => omega

def belowE (t d : Exp) : Cnd := wideE (L .mk t) ⋏ .not (d ≺ rangeE (L .mk t)) ⋎ .not (wideE (L .mk t)) ⋏ (.not (d ≺ #30) ⋎ .shrv (.low 30 (L .mk t)) d ≐ #0)

theorem belowE_ok (hI : Inv m G B) {et ed : Exp} {t d : Nat} {tt : Tree} (h1 : et.eval m l = t) (h2 : ed.eval m l = d) (ht : G.term t = some tt)
    (h : (belowE et ed).holds m l) : ∀ i, tt.reads i → i < d := by
  subst h1 h2
  intro i hi
  have T := hI.terms _ _ ht
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Cnd.holds, Exp.eval, wideE, rangeE, Classical.not_not] at h1 h2
  · have hw := wide_iff.mp h1
    have := (T.wide hw _ hi).1
    rw [rng_wide hw] at this
    omega
  · obtain ⟨h3, h4⟩ := (T.mask (bit_zero h1) _).mp hi
    refine Nat.lt_of_not_le fun hd => ?_
    rcases h2 with h2 | h2
    · omega
    generalize ed.eval m l = d at *
    rw [Nat.mod_eq_of_lt (show d < 64 by omega)] at h2
    have h5 : (rd m .mk (et.eval m l) % 2 ^ 30).testBit i = true := by rw [Nat.testBit_mod_two_pow, h4]; simpa using h3
    have h6 := Nat.ge_two_pow_of_testBit h5
    have h7 : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hd
    have h8 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos d)).mp h2
    omega

theorem Val.item {o j : Nat} (h : Val m x l e o) (h' : Val m x l e' j) (ho : o < 2 ^ 32) (hj : j < 2 ^ 32) :
    Val m x l (L .dw (e ⊞ #1 ⊞ e')) (rd m .dw (o + 1 + j)) := ((h.add .lit (by omega)).add h' (by omega)).col .dw

class ContHost (B : Blocks Φ) [Tabs B] (M : outParam Mem) : Prop where
  atoms : ∀ {m G t tt}, Tabs.holds B m G → G.term t = some tt → tt.atoms = ∅
  type : ∀ {m G a c}, Tabs.holds B m G → G.name a = some c → rd m .ci a ≠ 0 → ∃ ps A, Φ.typeOf c = some (ps, A) ∧
    G.term (rd m .ct (rd m .ci a)) = some A
  sibling : ∀ {m G a c i j}, Tabs.holds B m G → G.name a = some c → i < rd m .gl 146 → gdAt m i 1 < rd m .ci a → rd m .ci a ≤ gdAt m (i + 1) 1 →
    gdAt m i 1 ≤ j → j < gdAt m (i + 1) 1 → rd m .ci (gcAt m j 0) ≠ 0 → ∃ c', G.name (gcAt m j 0) = some c' ∧ Φ.home c' = Φ.home c
  list : ∀ {m G p us}, Tabs.holds B m G → G.list p = some us → rd m .dw p = us.length ∧ ∀ i < us.length, let i' := rd m .dw (p + 1 + i)
    i' ≠ 0 → rd m .rl i' / 2 ^ 62 = 1 → us[i]? = some (.param (nameOf M (fnOf (rd m .rl i'))))
  old : ∀ {m G a c j}, Tabs.holds B m G → G.name a = some c → rd m .ci a ≠ 0 → rd m .ci a ≤ j → j < constCount M →
    (Φ.decl (nameOf M (gcAt M j 0))).isSome → Φ.home c ≠ nameOf M (gcAt M j 0)

def levelsP (x : Nat) (p o : Exp) : Stmt :=
  need (L .dw p ≐ L .dw o) ;; forP x (L .dw o) (x + 1 ≔ L .dw (p ⊞ #1 ⊞ &x) ;;
    need (.not (&(x + 1) ≐ #0) ⋏ .shr 62 (L .rl (&(x + 1))) ≐ #1 ⋏ fnE (L .rl (&(x + 1))) ≐ L .dw (o ⊞ #1 ⊞ &x)))

theorem levelsP_ok {M : Mem} [H : ContHost B M] (hT : Tabs.holds B m G) (hd : ∀ i, rd m .dw i = rd M .dw i) {p o : Nat} (h : Val m x l e p)
    (h' : Val m x l e' o) (hp : p < 2 ^ 32) (ho : o < 2 ^ 32) :
    Shows P m x (levelsP x e e') l (∀ us, G.list p = some us → us = (namesOf M o).map .param) := by
  have h32 : rd m .dw o < 2 ^ 32 := rd_lt m .dw o
  refine Shows.weaken (F := rd m .dw p = rd m .dw o ∧ ∀ j < rd m .dw o, rd m .dw (p + 1 + j) ≠ 0 ∧ rd m .rl (rd m .dw (p + 1 + j)) / 2 ^ 62 = 1 ∧
    fnOf (rd m .rl (rd m .dw (p + 1 + j))) = rd m .dw (o + 1 + j)) (.both (.need fun g => ?_) fun l1 L1 _ => ?_) ?_
  · have g : _ = _ := g
    rwa [(h.col .dw).now, (h'.col .dw).now] at g
  · refine .all (Nat.le_refl _) ((h'.on L1 (Nat.le_refl _)).col .dw) (by omega) fun j hj l2 L2 e2 => ?_
    have L := L1.trans L2
    have hj' : Val m (x + 1) l2 (&x) j := .loc e2 (by omega)
    refine .let_ (Nat.le_refl _) fun l3 L3 e3 => .need fun ⟨g1, g2, g3⟩ => ?_
    rw [((h.on L (Nat.le_refl _)).up (Nat.le_succ x)).item hj' hp (by omega) |>.now] at e3
    have a := (((h'.on L (Nat.le_refl _)).up (Nat.le_succ x)).item hj' ho (by omega)).on L3 (Nat.le_refl _) |>.now
    have g1 : ¬ l3 (x + 1) = 0 := g1
    have g2 : rd m .rl (l3 (x + 1)) / 2 ^ 62 = 1 := g2
    have g3 : fnOf (rd m .rl (l3 (x + 1))) = _ := g3
    rw [a] at g3
    rw [e3] at g1 g2 g3
    exact ⟨g1, g2, g3⟩
  · rintro ⟨h1, h2⟩ us hu
    obtain ⟨h3, h4⟩ := H.list hT hu
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < us.length
    · obtain ⟨g1, g2, g3⟩ := h2 i (by omega)
      rw [h4 i hi g1 g2, g3, namesOf, items, ← hd, ← h1, h3]
      simp [List.getElem?_range hi, hd]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [namesOf, items, ← hd, ← h1, h3]; omega)]

def dropP (x : Nat) (t n : Exp) : Stmt := x ≔ t ;; upto (x + 1) n (x + 2 ≔ L .nd (&x) ;; need (.shr 62 (&(x + 2)) ≐ #2) ;; x ≔ argE (&(x + 2)))

theorem cut_facts : ∀ {n : Nat} {t g u : Tree}, t.cut n = some (g, u) → (t.atoms = ∅ → u.atoms = ∅) ∧
    ∀ d, (∀ i, t.reads i → i < d) → ∀ i, u.reads i → i < d + n
  | 0, t, g, u, h => by cases h; exact ⟨id, fun _ => id⟩
  | n + 1, .pi A c, g, u, h => by
    obtain ⟨⟨g', u'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    obtain ⟨h3, h4⟩ := cut_facts h1
    refine ⟨fun ha => h3 (Set.union_empty_iff.mp ha).2, fun d hd i hi => ?_⟩
    have := h4 (d + 1) (Tree.low_body hd) i hi
    omega
  | n + 1, .atom .., _, _, h | n + 1, .bvar _, _, _, h | n + 1, .sort _, _, _, h | n + 1, .const .., _, _, h | n + 1, .app .., _, _, h
  | n + 1, .lam .., _, _, h | n + 1, .letE .., _, _, h | n + 1, .proj .., _, _, h | n + 1, .lit _, _, _, h => nomatch h

theorem Shows.drop (hI : Inv m G B) {t n : Nat} {u : Tree} (hk : k ≤ x) (h1 : e.eval m l = t) (hu : G.term t = some u) (h2 : Val m x l e' n) (hn : n < 2 ^ 32)
    (h : ∀ l' c g, Below x l l' → G.term (l' x) = some c → u.cut n = some (g, c) → Shows P m (x + 1) s l' F) : Shows P m k (dropP x e e' ;; s) l F := by
  refine fun fuel => wp_seq (wp_seq (wp_set (wp_upto (k := n) (fun j l' => Below x l l' ∧ ∃ c, G.term (l' x) = some c ∧
      ∀ r y z, c.cut r = some (y, z) → ∃ y', u.cut (j + r) = some (y', z)) ?_ (by omega) (fun j l' h _ => h2 l' h.1) ?_ ?_)))
  · refine ⟨.trans (.set (Nat.le_refl _)) (.set (by omega)), u, by simp [set, h1, hu], fun r y z h => ⟨y, by rwa [Nat.zero_add]⟩⟩
  · rintro _ - j hj l' ⟨L, c, hc, ih⟩ hi
    refine wp_seq (wp_set (wp_seq (wp_need fun g => wp_set ?_)))
    have g : rd m .nd (l' x) / 2 ^ 62 = 2 := by simpa [Cnd.holds, Exp.eval, set] using g
    obtain ⟨A, d, rfl⟩ : ∃ A d, c = .pi A d := by cases (hI.terms _ _ hc).node <;> first | exact ⟨_, _, rfl⟩ | omega
    have hd : G.term (argOf (rd m .nd (l' x))) = some d := by cases (hI.terms _ _ hc).node; assumption
    refine ⟨rfl, by simp [set, hi], L.trans (.trans (.set (by omega)) (.trans (.set (Nat.le_refl _)) (.set (by omega)))), d, ?_, fun r y z h => ?_⟩
    · simpa [set, Exp.eval, argE, argOf] using hd
    · obtain ⟨y', h'⟩ := ih (r + 1) (.pi A y) z (by simp [Tree.cut, h])
      exact ⟨y', by rw [show j + 1 + r = j + (r + 1) by omega]; exact h'⟩
  · rintro l' ⟨L, c, hc, ih⟩ -
    obtain ⟨y, hy⟩ := ih 0 _ c rfl
    refine wp_mono (h l' c y L hc hy fuel) ?_
    rintro m' l'' ⟨rfl, L', h'⟩
    exact ⟨rfl, (L.trans (L'.mono (Nat.le_succ x))).mono hk, h'⟩

end Soulgem.R.Blk
