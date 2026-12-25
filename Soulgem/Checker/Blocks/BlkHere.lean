module

public import Soulgem.Checker.Blocks.BlkArgs

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {ps : List Name} {us : List RawLevel} {T : Nat → Option Tree} {b : Nat → Nat}

class NameHost (N : Naming) (B : Blocks Φ) [Tabs B] : Prop where
  params : ∀ {m G a c qs A}, Tabs.holds B m G → G.name a = some c → rd m .ci a ≠ 0 → Φ.typeOf c = some (qs, A) →
    N.at_ m (rd m .cl (rd m .ci a)) = qs

structure Puts (f : Frm) (ps : List Name) (us : List RawLevel) (qs : List Name) (ls : List RawLevel) (w : Tree) (k sh mv : Nat) : Prop where
  w : f.w = w
  k : f.k = k
  sh : f.sh = sh
  mv : f.mv = mv
  ps₀ : f.ps₀ = ps
  us₀ : f.us₀ = us
  names : f.ps = qs
  levels : List.Forall₂ LevelEq (ls.map (·.subst ps us)) f.us

def frameG (w c e k sh mv : Exp) : Stmt :=
  need (.not (c ≐ #0) ⋏ e ≺ C 161 ⋏ L .we (.shl 3 e) ≐ w ⋏ L .we (.shl 3 e ⊞ #1) ≐ k ⋏ L .we (.shl 3 e ⊞ #2) ≐ sh ⋏
    L .we (.shl 3 e ⊞ #4) ≐ me ⋏ L .we (.shl 3 e ⊞ #5) ≐ c ⋏ L .we (.shl 3 e ⊞ #7) ≐ mv)

def frameP (e k sh mv : Exp) : Stmt := frameG (L .bs (at' (&0) 6)) (L .bs (&5)) e k sh mv

def recP : Stmt :=
  8 ≔ at' (&0) 9 ;; 9 ≔ at' (&0) 10 ;; frameP (&8) (at' (&0) 1) #0 #0 ;; frameP (&9) (at' (&0) 1) (at' (&0) 3) (.shl 16 (at' (&0) 3)) ;;
  forP 10 (at' (&0) 3) (11 ≔ nth (at' (&0) 4) (&10) ;; 12 ≔ nth (at' (&5) 4) (&10) ;;
    need (at' (&11) 1 ≐ at' (&12) 1 ⋏ at' (&11) 3 ≐ at' (&12) 3) ;; rowP (at' (&11) 9) (at' (&12) 12) (L .bs (&11)) (&8) ;;
    (13 ≔ L .bs (at' (&0) 6 ⊞ &10) ;; need (&13 ≺ #(2 ^ 31) ⋏ keptE (&13) ⋏ .not (L .nd (&13) ≐ #0)) ;; unappP 13 14 15 (at' (&0) 1) (at' (&0) 2) ;; need (&13 ≐ at' (&12) 13)) ;;
    forP 13 (at' (&11) 3) (14 ≔ nth (at' (&11) 4) (&13) ;; 15 ≔ nth (at' (&12) 4) (&13) ;; rowP (at' (&14) 10) (at' (&15) 7) (at' (&14) 6) (&9) ;;
      16 ≔ at' (&14) 6 ;; domsP 16 17 18 (L .bs (&14)) (at' (&14) 1) ;; need (&16 ≐ at' (&14) 3)))

def paramsOf (T : Nat → Option Tree) (b : Nat → Nat) (K : Nat) : List Tree := (List.range (b (K + 1))).map fun i => tmAt T (b (b (K + 2) + i))

def RowAt (T : Nat → Option Tree) (f : Frm) (x y : Nat) : Prop := Spelt (((tmAt T (b x)).instL f.ps f.us).put f.at_ 0) ((tmAt T (b y)).instL f.ps₀ f.us₀)

structure TypeHere (T : Nat → Option Tree) (b : Nat → Nat) (f f' : Frm) (K J s : Nat) : Prop where
  indices : b (b (K + 4) + 16 * s + 1) = b (b (J + 4) + 16 * s + 1)
  nctors : b (b (K + 4) + 16 * s + 3) = b (b (J + 4) + 16 * s + 3)
  row : RowAt (b := b) T f (b (J + 4) + 16 * s + 12) (b (K + 4) + 16 * s)
  head : (T (b (b (J + 4) + 16 * s + 13))).isSome → tmAt T (b (b (K + 6) + s)) = (tmAt T (b (b (J + 4) + 16 * s + 13))).apps (paramsOf T b K)
  ctors : ∀ c < b (b (K + 4) + 16 * s + 3), let k := b (b (K + 4) + 16 * s + 4) + 16 * c
    RowAt (b := b) T f' (b (b (J + 4) + 16 * s + 4) + 16 * c + 7) (k + 6) ∧
      tmAt T (b (k + 6)) = ((teleAt T b (b (k + 1)) (b k)).map Prod.fst).foldr .pi (tmAt T (b (k + 3)))

theorem record_here {J K : Nat} {v : RawLevel} {c : Name} {ls : List RawLevel} {r : RawBlock} (C : ContOk Φ ps us T b J v c ls r)
    (h0 : b K = b J) (h1 : b (K + 1) = b (J + 1)) (h3 : b (K + 3) = b (J + 3)) {f f' : Frm}
    (F : Puts f ps us r.params ls (tmAt T (b (b (K + 6)))) (b (K + 1)) 0 0)
    (F' : Puts f' ps us r.params ls (tmAt T (b (b (K + 6)))) (b (K + 1)) (b (K + 3)) (b (K + 3) * 2 ^ 16))
    (H : ∀ s < b (K + 3), TypeHere T b f f' K J s) :
    (Targets T b K → RecordOk Φ ps us (instAt T b K)) ∧
      HeadsOk Φ ps us (instAt T b K) (fun s => tmAt T (b (b (K + 6) + s))) (fun s => b (b (K + 4) + 16 * s + 1)) v := by
  have hh : (instAt T b K).head = c ∧ (instAt T b K).levels = ls := by simp [instAt, h0, C.head]
  have lt : ∀ {s : Nat} {t : IndType}, r.types[s]? = some t → s < b (K + 3) := fun h => by
    rw [h3, ← C.ntypes]; exact (List.getElem?_eq_some_iff.mp h).1
  have pl : (paramsOf T b K).length = b (K + 1) := by simp [paramsOf]
  have hX : ∀ {s : Nat} {t : IndType}, r.types[s]? = some t → tmAt T (b (b (K + 6) + s)) = (Tree.const t.name ls).apps (paramsOf T b K) := fun {s t} h => by
    have h13 := (C.type s t h).2.2.1
    rw [(H s (lt h)).head (by rw [h13]; rfl)]; exact congrArg (Tree.apps · _) (by simp [tmAt, h13])
  obtain ⟨s₀, t₀, f₀, l₀, k1, k2, k3⟩ := C.sort
  have pos : 0 < r.types.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp k1).1
  have hw := hX (List.getElem?_eq_getElem pos)
  rw [Nat.add_zero] at hw
  refine ⟨fun hT => ⟨r, hh.1 ▸ C.decl, ?_, ?_, ?_, ?_, ?_⟩, r, hh.1 ▸ C.decl, ?_, ?_, ?_⟩
  · simp [instAt, C.nparams, h1]
  · simp [instAt, ownAt, C.ntypes, h3]
  · intro t ht
    obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
    exact (C.type s t hs).2.2.2.2.2.2
  · intro s t A hs hA
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := C.type s t hs
    have hs' := lt hs
    obtain rfl : tmAt T (b (b (K + 4) + 16 * s)) = A := by simpa [instAt, ownAt, List.getElem?_range hs'] using hA
    refine ⟨a5, fun i hi => by simpa [instAt, h1, ← C.nparams] using a6 i hi, ?_⟩
    have e := (H s hs').row
    rw [RowAt, show tmAt T (b (b (J + 4) + 16 * s + 12)) = r.rest t.type by simp [tmAt, a4], F.names, F.ps₀, F.us₀] at e
    rw [a1, hh.2]
    exact putAt_of F.levels (fun i hi => at_params (F.w.trans hw) (F.k.trans pl.symm) F.sh F.mv F.ps₀ F.us₀
      (by rw [pl, h1, ← C.nparams]; exact a6 i hi)) e
  · intro s t i k hs hk
    obtain ⟨a1, a2, G, a3, a4, a5⟩ := C.ctor s t i k hs hk
    have hs' := lt hs
    have hi : i < b (b (K + 4) + 16 * s + 3) := (H s hs').nctors ▸ a2
    obtain ⟨e, e'⟩ := (H s hs').ctors i hi
    have ow : (instAt T b K).group.own.length = b (K + 3) := by simp [instAt, ownAt]
    have pp : (instAt T b K).params = paramsOf T b K := rfl
    refine ⟨G, ctorAt T b (b (b (K + 4) + 16 * s + 1)) (b (b (K + 4) + 16 * s + 4) + 16 * i), a4, ?_, fun j hj => ?_, ?_⟩
    · simp [instAt, eachCtor, List.getElem?_range hs', List.getElem?_range hi]
    · rw [ow, pp, pl, h1, h3, ← C.ntypes, ← C.nparams]; exact a5 j hj
    rw [RowAt, show tmAt T (b (b (b (J + 4) + 16 * s + 4) + 16 * i + 7)) = G by simp [tmAt, a3], F'.names, F'.ps₀, F'.us₀, e', hT s hs' i hi] at e
    rw [a1, hh.2, ow, pp]
    have fl : (ctorAt T b (b (b (K + 4) + 16 * s + 1)) (b (b (K + 4) + 16 * s + 4) + 16 * i)).fields.length =
      b (b (b (K + 4) + 16 * s + 4) + 16 * i) := by simp [ctorAt, teleAt]
    rw [fl]
    refine putAt_of F'.levels (fun j hj => at_types (F'.w.trans hw) (F'.k.trans pl.symm) F'.sh F'.mv F'.ps₀ F'.us₀ ?_) e
    rw [pl, h1, h3, ← C.ntypes, ← C.nparams]; exact a5 j hj
  · rw [hh.2]; exact C.levels
  · intro s t hs
    exact ⟨by rw [hh.2]; exact hX hs, ((H s (lt hs)).indices).trans (C.type s t hs).2.1.symm⟩
  · exact ⟨s₀, t₀, f₀, l₀, k1, k2, by rw [hh.2]; exact k3⟩

variable {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}

theorem Shows.frameG (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    {n w j E k sh mv : Nat} {c : Name} {ls : List RawLevel} {r : RawBlock} (hh : G.term j = some (.const c ls)) (hs : ∃ A, Φ.typeOf c = some (r.params, A))
    {ew ec ek ee es em : Exp} (h0 : ew.eval m l = w) (h5 : ec.eval m l = j) (he : ee.eval m l = E) (h1 : ek.eval m l = k) (h2 : es.eval m l = sh)
    (h3 : em.eval m l = mv) (hE : E < 2 ^ 32) :
    Shows P m n (Blk.frameG ew ec ee ek es em) l (∃ f, FrmAt m G E f ∧ Puts f ps us r.params ls (tmAt G.term w) k sh mv) := by
  refine .need fun ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ => ?_
  have e0 : E * 2 ^ 3 % 2 ^ 64 = 8 * E := by omega
  have ad : ∀ i < 16, (8 * E + i) % 2 ^ 64 = 8 * E + i := fun i hi => by omega
  simp only [Cnd.holds, Exp.eval, me, he, h0, h5, h1, h2, h3, h9, e0, ad _ (by decide : 1 < 16), ad _ (by decide : 2 < 16), ad _ (by decide : 4 < 16),
    ad _ (by decide : 5 < 16), ad _ (by decide : 7 < 16)] at g0 g1 g2 g3 g4 g5 g6 g7
  obtain ⟨f, F, -, -, F'⟩ := (CmpHost.rows (N := N) hI.tabs).frm E g1
  have c5 : fcell m E 5 = j := g6
  have f0 := F.inst₀
  rw [show fcell m E 4 = I from g5, hi] at f0
  cases f0' : f with
  | mk w k' sh' ps' us' ps₀ us₀ mv' =>
  subst f0'
  cases f0
  rw [c5] at F'
  obtain ⟨F', -⟩ | ⟨-, a3, c', ls', a4, a5, a6, a7⟩ := F'
  · exact absurd F' g0
  rw [hh] at a4; cases a4
  have nm : G.name (idxOf (rd m .nd j)) = some c := by cases (hI.terms _ _ hh).node with | const _ h _ => exact h
  obtain ⟨A, hA⟩ := hs
  refine ⟨_, F, ?_, F.k.symm.trans g3, F.sh.symm.trans g4, F.mv.symm.trans g7, rfl, rfl, a5.trans (NameHost.params (N := N) hI.tabs nm a3 hA), a7⟩
  have := F.w
  rw [show fcell m E 0 = _ from g2] at this
  simp [tmAt, this]

theorem Shows.frame (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    {n K J E k sh mv : Nat} {c : Name} {ls : List RawLevel} {r : RawBlock} (hh : G.term (b J) = some (.const c ls)) (hs : ∃ A, Φ.typeOf c = some (r.params, A))
    (hK : K < 2 ^ 32) (h0 : l 0 = K) (h5 : l 5 = J) {e ek es em : Exp} (he : e.eval m l = E) (h1 : ek.eval m l = k) (h2 : es.eval m l = sh)
    (h3 : em.eval m l = mv) (hE : E < 2 ^ 32) :
    Shows P m n (frameP e ek es em) l (∃ f, FrmAt m G E f ∧ Puts f ps us r.params ls (tmAt G.term (b (b (K + 6)))) k sh mv) := by
  have a0 : (K + 6) % 2 ^ 64 = K + 6 := by omega
  exact .frameG N hI h9 hi hh hs (by simp only [Exp.eval, h0, hb, a0]) (by simp only [Exp.eval, h5, hb]) he h1 h2 h3 hE

theorem ev_loc {x v : Nat} (h : l x = v) : (&x).eval m l = v := h

theorem ev_at (hb : ∀ i, rd m .bs i = b i) {e : Exp} {x i : Nat} (h : e.eval m l = x) (hx : x < 2 ^ 41) (hi : i < 16) : (at' e i).eval m l = b (x + i) := by
  simp only [Exp.eval, h, hb]; congr 1; omega

theorem ev_add (hb : ∀ i, rd m .bs i = b i) {e e' : Exp} {x y : Nat} (h : e.eval m l = x) (h' : e'.eval m l = y) (hx : x < 2 ^ 41) (hy : y < 2 ^ 41) :
    (L .bs (e ⊞ e')).eval m l = b (x + y) := by
  simp only [Exp.eval, h, h', hb]; congr 1; omega

theorem ev_cell (hb : ∀ i, rd m .bs i = b i) {e : Exp} {x : Nat} (h : e.eval m l = x) : (L .bs e).eval m l = b x := by
  simp only [Exp.eval, h, hb]

theorem ev_nth {e e' : Exp} {x y : Nat} (h : e.eval m l = x) (h' : e'.eval m l = y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (nth e e').eval m l = x + 16 * y := by
  simp only [Exp.eval, h, h']; omega

theorem recP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    {K J : Nat} {c : Name} {ls : List RawLevel} {r : RawBlock} (hh : G.term (b J) = some (.const c ls)) (hs : ∃ A, Φ.typeOf c = some (r.params, A))
    (hK : K < 2 ^ 32) (hJ : J < 2 ^ 41) (h0 : l 0 = K) (h5 : l 5 = J) :
    Shows P m 8 recP l (∃ f f', Puts f ps us r.params ls (tmAt G.term (b (b (K + 6)))) (b (K + 1)) 0 0 ∧
      Puts f' ps us r.params ls (tmAt G.term (b (b (K + 6)))) (b (K + 1)) (b (K + 3)) (b (K + 3) * 2 ^ 16) ∧
        ∀ s < b (K + 3), TypeHere G.term b f f' K J s) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have cK : ∀ {l' : Loc}, l' 0 = K → ∀ i < 16, (at' (&0) i).eval m l' = b (K + i) := fun h i hi => ev_at hb h (by omega) hi
  refine .let_ (by decide) fun l1 L1 e1 => .let_ (by decide) fun l2 L2 e2 => ?_
  rw [cK h0 _ (by decide)] at e1
  have z1 : l1 0 = K := (L1 0 (by decide)).trans h0
  rw [cK z1 _ (by decide)] at e2
  have z2 : l2 0 = K := (L2 0 (by decide)).trans z1
  have y2 : l2 5 = J := (L2 5 (by decide)).trans ((L1 5 (by decide)).trans h5)
  have x2 : l2 8 = b (K + 9) := (L2 8 (by decide)).trans e1
  refine .seq (Shows.frame N hI hb h9 hi hh hs hK z2 y2 x2 (cK z2 1 (by decide)) rfl rfl (b32 _)) fun l3 L3 ⟨f, F, H⟩ => ?_
  have z3 : l3 0 = K := (L3 0 (by decide)).trans z2
  have y3 : l3 5 = J := (L3 5 (by decide)).trans y2
  refine .seq (Shows.frame N hI hb h9 hi hh hs hK z3 y3 ((L3 9 (by decide)).trans e2) (cK z3 1 (by decide)) (cK z3 3 (by decide))
    (mv := b (K + 3) * 2 ^ 16) ?_ (b32 _)) fun l4 L4 ⟨f', F', H'⟩ => ?_
  · have := b32 (K + 3)
    change (at' (&0) 3).eval m l3 * 2 ^ 16 % 2 ^ 64 = _
    rw [cK z3 3 (by decide)]; omega
  have L34 := L3.trans L4
  refine (Shows.all (N := b (K + 3)) (C := fun s => TypeHere G.term b f f' K J s) (by decide) (fun l' L => cK ((L 0 (by decide)).trans ((L4 0 (by decide)).trans z3)) 3 (by decide))
    (by have := b32 (K + 3); omega) fun s hs' l5 L5 e5 => ?_).weaken fun h => ⟨f, f', H, H', h⟩
  have L5 := L34.trans (L5.mono (by decide))
  have s32 : s < 2 ^ 32 := by have := b32 (K + 3); omega
  have z5 : l5 0 = K := (L5 0 (by decide)).trans z2
  have y5 : l5 5 = J := (L5 5 (by decide)).trans y2
  refine .let_ (by decide) fun l6 L6 e6 => .let_ (by decide) fun l7 L7 e7 => ?_
  have z6 : l6 0 = K := (L6 0 (by decide)).trans z5
  rw [ev_nth (cK z5 4 (by decide)) (show Exp.eval m l5 (&10) = s from e5) (b32 _) s32] at e6
  rw [ev_nth (ev_at hb (show Exp.eval m l6 (&5) = J from (L6 5 (by decide)).trans y5) hJ (by decide)) (show Exp.eval m l6 (&10) = s from (L6 10 (by decide)).trans e5) (b32 _) s32] at e7
  obtain ⟨p, hp⟩ : ∃ p, p = b (K + 4) + 16 * s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b (J + 4) + 16 * s := ⟨_, rfl⟩
  have p40 : p < 2 ^ 40 := by have := b32 (K + 4); omega
  have q40 : q < 2 ^ 40 := by have := b32 (J + 4); omega
  rw [← hp] at e6; rw [← hq] at e7
  have L7' : Below 10 l2 l7 := L5.trans ((L6.mono (by decide)).trans (L7.mono (by decide)))
  have R : ∀ {l'}, Below 13 l7 l' → l' 0 = K ∧ l' 8 = b (K + 9) ∧ l' 9 = b (K + 10) ∧ l' 10 = s ∧ l' 11 = p ∧ l' 12 = q := fun {l'} L =>
    ⟨(L 0 (by decide)).trans ((L7' 0 (by decide)).trans z2), (L 8 (by decide)).trans ((L7' 8 (by decide)).trans x2),
      (L 9 (by decide)).trans ((L7' 9 (by decide)).trans e2), (L 10 (by decide)).trans ((L7 10 (by decide)).trans ((L6 10 (by decide)).trans e5)),
      (L 11 (by decide)).trans ((L7 11 (by decide)).trans e6), (L 12 (by decide)).trans e7⟩
  have cp : ∀ {l'}, Below 13 l7 l' → ∀ i < 16, (at' (&11) i).eval m l' = b (p + i) := fun L i hi => ev_at hb (R L).2.2.2.2.1 (by omega) hi
  have cq : ∀ {l'}, Below 13 l7 l' → ∀ i < 16, (at' (&12) i).eval m l' = b (q + i) := fun L i hi => ev_at hb (R L).2.2.2.2.2 (by omega) hi
  refine .seq (F := b (p + 1) = b (q + 1) ∧ b (p + 3) = b (q + 3)) (.need fun ⟨g1, g2⟩ => ?_) fun l8 L8 ⟨g1, g2⟩ => ?_
  · simp only [Cnd.holds, cp (.refl _ _) _ (by decide : 1 < 16), cp (.refl _ _) _ (by decide : 3 < 16), cq (.refl _ _) _ (by decide : 1 < 16),
      cq (.refl _ _) _ (by decide : 3 < 16)] at g1 g2
    exact ⟨g1, g2⟩
  refine .seq (F := RowAt (b := b) G.term f (q + 12) p) (.row N hI (cq L8 12 (by decide)) (ev_cell hb (ev_loc (R L8).2.2.2.2.1)) (ev_loc (R L8).2.1)
    (b32 _) (b32 _) (b32 _) fun g hg _ h => F.inj hg ▸ h) fun l9 L9 g3 => ?_
  have L9 := L8.trans L9
  have k1 := b32 (K + 1); have k2 := b32 (K + 2); have k6 := b32 (K + 6)
  refine .seq (F := (G.term (b (q + 13))).isSome → tmAt G.term (b (b (K + 6) + s)) = (tmAt G.term (b (q + 13))).apps (paramsOf G.term b K)) (k := 13)
    ?_ fun l10 L10 g4 => ?_
  · refine .set' (Nat.le_refl _) fun l' L e => .need' fun ⟨h1, h2, h3⟩ => ?_
    obtain ⟨u, hu⟩ := CmpHost.used N hI.tabs h1 (keptE_ok h2) h3
    have hu : G.term (l' 13) = some u := hu
    rw [ev_add hb (cK (R L9).1 6 (by decide)) (show Exp.eval m l9 (&10) = s from (R L9).2.2.2.1) (by omega) (by omega)] at e
    have L' := L9.trans L
    refine .head hI hb (Nat.le_refl _) hu
      (fun x h => cK (R (L'.trans h)).1 1 (by decide)) (fun x h => cK (R (L'.trans h)).1 2 (by decide)) k1 k2 fun x t h ht hut => .need fun hc _ => ?_
    simp only [Cnd.holds, cq (L'.trans h) 13 (by decide)] at hc
    have hc : x 13 = b (q + 13) := hc
    rw [e] at hu
    rw [hc] at ht
    simp only [tmAt, hu, ht, Option.getD_some, hut, paramsOf]
  have L10 := L9.trans L10
  refine (Shows.all (N := b (p + 3)) (C := fun c => let k := b (p + 4) + 16 * c
    RowAt (b := b) G.term f' (b (q + 4) + 16 * c + 7) (k + 6) ∧
      tmAt G.term (b (k + 6)) = ((teleAt G.term b (b (k + 1)) (b k)).map Prod.fst).foldr .pi (tmAt G.term (b (k + 3)))) (Nat.le_refl _)
    (fun l' L => cp (L10.trans L) 3 (by decide)) (by have := b32 (p + 3); omega) fun c hc l11 L11 e11 => ?_).weaken fun h => ?_
  · have L11 := L10.trans L11
    have c32 : c < 2 ^ 32 := by have := b32 (p + 3); omega
    refine .let_ (by decide) fun l12 L12 e12 => .let_ (by decide) fun l13 L13 e13 => ?_
    have L12' := L11.trans (L12.mono (by decide))
    rw [ev_nth (cp L11 4 (by decide)) (show Exp.eval m l11 (&13) = c from e11) (b32 _) c32] at e12
    rw [ev_nth (cq L12' 4 (by decide)) (show Exp.eval m l12 (&13) = c from (L12 13 (by decide)).trans e11) (b32 _) c32] at e13
    obtain ⟨k, hk⟩ : ∃ k, k = b (p + 4) + 16 * c := ⟨_, rfl⟩
    have k40 : k < 2 ^ 40 := by have := b32 (p + 4); omega
    have j40 : b (q + 4) + 16 * c < 2 ^ 40 := by have := b32 (q + 4); omega
    have L13' := L12'.trans (L13.mono (by decide))
    have e12 := (L13 14 (by decide)).trans e12
    rw [← hk] at e12
    simp only [← hk]
    refine (Shows.seq (F := (G.term (b (k + 6))).isSome ∧ RowAt (b := b) G.term f' (b (q + 4) + 16 * c + 7) (k + 6))
      (.row N hI (ev_at hb (ev_loc e13) (by omega) (by decide)) (ev_at hb (ev_loc e12) (by omega) (by decide)) (ev_loc (R L13').2.2.1)
      (b32 _) (b32 _) (b32 _) fun g hg h1 h => ⟨h1, F'.inj hg ▸ h⟩) fun l14 L14 ⟨g6, g5⟩ => ?_)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp g6
    refine Shows.lower (k := 16) (.set' (Nat.le_refl _) fun l15 L15 e15 => ?_) (by decide)
    have ck : ∀ {l'}, Below 16 l15 l' → ∀ i < 16, (at' (&14) i).eval m l' = b (k + i) := fun L i hi =>
      ev_at hb ((L 14 (by decide)).trans ((L15 14 (by decide)).trans ((L14 14 (by decide)).trans e12))) (by omega) hi
    rw [ev_at hb (ev_loc ((L14 14 (by decide)).trans e12)) (by omega) (by decide)] at e15
    refine .doms N hI hb (Nat.le_refl _) (e15 ▸ hu) (fun x h => ev_cell hb ((h 14 (by decide)).trans ((L15 14 (by decide)).trans ((L14 14 (by decide)).trans e12))))
      (fun x h => ck h 1 (by decide)) (b32 _) (b32 _) fun x t h ht hut => .need fun hc => ⟨g5, ?_⟩
    simp only [Cnd.holds, ck h 3 (by decide)] at hc
    have hc : x 16 = b (k + 3) := hc
    rw [hc] at ht
    simp only [tmAt, hu, ht, Option.getD_some, hut]
  · subst hp hq
    exact { indices := g1, nctors := g2, row := g3, head := g4, ctors := h }

theorem recP_shows [Stat B] [Need B] (N : Naming) [CmpHost N B] [NameHost N B] {q : Nat}
    (C : ∀ g < b (q + 6), ∃ c ls r, ContOk Φ ps us T b (b (q + 7) + 16 * g) (lvAt T (b (q + 5))) c ls r) : RecordShows B ps us I b q T P recP := by
  rintro n m G l As K g Q h rfl h0 - h5 hK hg e0 e1 e3 hQ
  obtain ⟨c, ls, r, hC⟩ := C g hg
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have := b32 (q + 7); have := b32 (q + 6)
  refine wp_mono (recP_ok N h.inv h.bs h.me h.inst hC.head hC.stated hK (by omega) h0 h5 n) ?_
  rintro m' l' ⟨rfl, L, f, f', F, F', H⟩
  exact hQ l' L (record_here hC e0 e1 e3 F F' H).1 (record_here hC e0 e1 e3 F F' H).2

end Soulgem.R.Blk
