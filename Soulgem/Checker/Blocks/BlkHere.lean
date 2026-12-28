module

public import Soulgem.Checker.Blocks.BlkArgs

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {ps : List Name} {us : List RawLevel} {T : Nat → Option Tree} {b : Nat → Nat}

class NameHost (N : Naming) (B : Judge Φ) [Tabs B] : Prop where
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
  need (.not (c ≐ #(2 ^ 31)) ⋏ e ≺ C 161 ⋏ L .we (.shl 3 e) ≐ w ⋏ L .we (.shl 3 e ⊞ #1) ≐ k ⋏ L .we (.shl 3 e ⊞ #2) ≐ sh ⋏
    L .we (.shl 3 e ⊞ #4) ≐ me ⋏ L .we (.shl 3 e ⊞ #5) ≐ c ⋏ L .we (.shl 3 e ⊞ #7) ≐ mv)

def frameP (e k sh mv : Exp) : Stmt := frameG (L .bs (at' (&0) 6)) (L .bs (&0)) e k sh mv

def recP : Stmt :=
  8 ≔ at' (&0) 9 ;; 9 ≔ at' (&0) 10 ;; frameP (&8) (at' (&0) 1) #0 #0 ;; frameP (&9) (at' (&0) 1) (at' (&0) 3) (.shl 16 (at' (&0) 3)) ;;
  forP 10 (at' (&0) 3) (11 ≔ nth (at' (&0) 4) (&10) ;; rowP (at' (&11) 9) (at' (&11) 12) (L .bs (&11)) (&8) ;;
    forP 12 (at' (&11) 3) (13 ≔ nth (at' (&11) 4) (&12) ;; rowP (at' (&13) 10) (at' (&13) 7) (at' (&13) 6) (&9) ;;
      14 ≔ at' (&13) 6 ;; domsP 14 15 16 (L .bs (&13)) (at' (&13) 1) ;; need (&14 ≐ at' (&13) 3)))

/-- Locals as in `bplaceP`; 0 is the listed container. -/
def bcontP : Stmt :=
  need (at' (&0) 3 ≺ #(2 ^ 16)) ;; .call 13 .bplace [&0, &1, &2, &3, &4] ;; recP ;;
  sameP 8 (&2) (at' (&0) 5) (&3) ;; upto 8 (at' (&0) 3) (need (L .bs (at' (&0) 5 ⊞ &2 ⊞ &8) ≐ .shl 16 (&1 ⊞ #2) ⊞ &8)) ;;
  13 ≔ &2 ;; typesP (at' (&0) 3) (at' (&0) 4) (&3) ;;
  .call 13 .bgroup [at' (&0) 3, at' (&0) 4, at' (&0) 5, #noBound, &13, &4] ;; .call 0 .bstep [#0, &13, &2, #0, #0]

def paramsOf (T : Nat → Option Tree) (b : Nat → Nat) (K : Nat) : List Tree := (List.range (b (K + 1))).map fun i => tmAt T (b (b (K + 2) + i))

def RowAt (T : Nat → Option Tree) (f : Frm) (x y : Nat) : Prop := Spelt (((tmAt T (b x)).instL f.ps f.us).put f.at_ 0) ((tmAt T (b y)).instL f.ps₀ f.us₀)

structure TypeHere (T : Nat → Option Tree) (b : Nat → Nat) (f f' : Frm) (K s : Nat) : Prop where
  row : RowAt (b := b) T f (b (K + 4) + 16 * s + 12) (b (K + 4) + 16 * s)
  ctors : ∀ c < b (b (K + 4) + 16 * s + 3), let k := b (b (K + 4) + 16 * s + 4) + 16 * c
    RowAt (b := b) T f' (k + 7) (k + 6) ∧ tmAt T (b (k + 6)) = ((teleAt T b (b (k + 1)) (b k)).map Prod.fst).foldr .pi (tmAt T (b (k + 3)))

def Targets (T : Nat → Option Tree) (b : Nat → Nat) (K : Nat) : Prop := ∀ s < b (K + 3), ∀ c < b (b (K + 4) + 16 * s + 3),
  let c := b (b (K + 4) + 16 * s + 4) + 16 * c
  tmAt T (b (c + 3)) = (Tree.bvar (b c + (b (K + 3) - 1 - s))).apps (argsOf (b (b (K + 4) + 16 * s + 1)) (tmAt T (b (c + 3))))

section
variable {J K : Nat} {v : RawLevel} {c : Name} {ls : List RawLevel} {r : RawBlock}

theorem heads_here (C : ContOk Φ ps us T b J v c ls r) (h0 : b K = b J) (h3 : b (K + 3) = b (J + 3))
    (H : ∀ s < b (K + 3), (T (b (b (J + 4) + 16 * s + 13))).isSome →
      tmAt T (b (b (K + 6) + s)) = (tmAt T (b (b (J + 4) + 16 * s + 13))).apps (paramsOf T b K)) :
    HeadsOk Φ ps us (instAt T b K) (fun s => tmAt T (b (b (K + 6) + s))) (fun s => b (b (J + 4) + 16 * s + 1)) v := by
  have hh : (instAt T b K).head = c ∧ (instAt T b K).levels = ls := by simp [instAt, h0, C.head]
  obtain ⟨s₀, t₀, f₀, l₀, k1, k2, k3⟩ := C.sort
  refine ⟨r, hh.1 ▸ C.decl, by rw [hh.2]; exact C.levels, by simp [instAt, ownAt, C.ntypes, h3], fun s t hs => ?_, s₀, t₀, f₀, l₀, k1, k2, by rw [hh.2]; exact k3⟩
  have h13 := (C.type s t hs).2.2.1
  refine ⟨?_, (C.type s t hs).2.1.symm⟩
  rw [hh.2]
  refine (H s ?_ (by rw [h13]; rfl)).trans (congrArg (Tree.apps · _) (by simp [tmAt, h13]))
  rw [h3, ← C.ntypes]; exact (List.getElem?_eq_some_iff.mp hs).1

theorem record_here (C : ContOk Φ ps us T b K v c ls r) {nx : Nat → Nat}
    (HH : HeadsOk Φ ps us (instAt T b K) (fun s => tmAt T (b (b (K + 6) + s))) nx v) {f f' : Frm}
    (F : Puts f ps us r.params ls (tmAt T (b (b (K + 6)))) (b (K + 1)) 0 0)
    (F' : Puts f' ps us r.params ls (tmAt T (b (b (K + 6)))) (b (K + 1)) (b (K + 3)) (b (K + 3) * 2 ^ 16))
    (H : ∀ s < b (K + 3), TypeHere T b f f' K s) (hT : Targets T b K) : RecordOk Φ ps us (instAt T b K) := by
  have hh : (instAt T b K).head = c ∧ (instAt T b K).levels = ls := by simp [instAt, C.head]
  have lt : ∀ {s : Nat} {t : IndType}, r.types[s]? = some t → s < b (K + 3) := fun h => by
    rw [← C.ntypes]; exact (List.getElem?_eq_some_iff.mp h).1
  have pl : (paramsOf T b K).length = b (K + 1) := by simp [paramsOf]
  have hX : ∀ {s : Nat} {t : IndType}, r.types[s]? = some t → tmAt T (b (b (K + 6) + s)) = (Tree.const t.name ls).apps (paramsOf T b K) := fun {s t} h => by
    obtain ⟨r', e, -, -, X, -⟩ := HH
    cases (hh.1 ▸ C.decl).symm.trans e
    exact hh.2 ▸ (X s t h).1
  obtain ⟨s₀, t₀, f₀, l₀, k1, k2, k3⟩ := C.sort
  have pos : 0 < r.types.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp k1).1
  have hw := hX (List.getElem?_eq_getElem pos)
  rw [Nat.add_zero] at hw
  refine ⟨r, hh.1 ▸ C.decl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [instAt, C.nparams]
  · simp [instAt, ownAt, C.ntypes]
  · intro t ht
    obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
    exact (C.type s t hs).2.2.2.2.2.2
  · intro s t A hs hA
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := C.type s t hs
    have hs' := lt hs
    obtain rfl : tmAt T (b (b (K + 4) + 16 * s)) = A := by simpa [instAt, ownAt, List.getElem?_range hs'] using hA
    refine ⟨a5, fun i hi => by simpa [instAt, ← C.nparams] using a6 i hi, ?_⟩
    have e := (H s hs').row
    rw [RowAt, show tmAt T (b (b (K + 4) + 16 * s + 12)) = r.rest t.type by simp [tmAt, a4], F.names, F.ps₀, F.us₀] at e
    rw [a1, hh.2]
    exact putAt_of F.levels (fun i hi => at_params (F.w.trans hw) (F.k.trans pl.symm) F.sh F.mv F.ps₀ F.us₀
      (by rw [pl, ← C.nparams]; exact a6 i hi)) e
  · intro s t i k hs hk
    obtain ⟨a1, hi, G, a3, a4, a5⟩ := C.ctor s t i k hs hk
    have hs' := lt hs
    obtain ⟨e, e'⟩ := (H s hs').ctors i hi
    have ow : (instAt T b K).group.own.length = b (K + 3) := by simp [instAt, ownAt]
    have pp : (instAt T b K).params = paramsOf T b K := rfl
    refine ⟨G, ctorAt T b (b (b (K + 4) + 16 * s + 1)) (b (b (K + 4) + 16 * s + 4) + 16 * i), a4, ?_, fun j hj => ?_, ?_⟩
    · simp [instAt, eachCtor, List.getElem?_range hs', List.getElem?_range hi]
    · rw [ow, pp, pl, ← C.ntypes, ← C.nparams]; exact a5 j hj
    rw [RowAt, show tmAt T (b (b (b (K + 4) + 16 * s + 4) + 16 * i + 7)) = G by simp [tmAt, a3], F'.names, F'.ps₀, F'.us₀, e', hT s hs' i hi] at e
    rw [a1, hh.2, ow, pp]
    have fl : (ctorAt T b (b (b (K + 4) + 16 * s + 1)) (b (b (K + 4) + 16 * s + 4) + 16 * i)).fields.length =
      b (b (b (K + 4) + 16 * s + 4) + 16 * i) := by simp [ctorAt, teleAt]
    rw [fl]
    refine putAt_of F'.levels (fun j hj => at_types (F'.w.trans hw) (F'.k.trans pl.symm) F'.sh F'.mv F'.ps₀ F'.us₀ ?_) e
    rw [pl, ← C.ntypes, ← C.nparams]; exact a5 j hj

end

variable {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}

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
    {n K E k sh mv : Nat} {c : Name} {ls : List RawLevel} {r : RawBlock} (hh : G.term (b K) = some (.const c ls)) (hs : ∃ A, Φ.typeOf c = some (r.params, A))
    (hK : K < 2 ^ 32) (h0 : l 0 = K) {e ek es em : Exp} (he : e.eval m l = E) (h1 : ek.eval m l = k) (h2 : es.eval m l = sh)
    (h3 : em.eval m l = mv) (hE : E < 2 ^ 32) :
    Shows P m n (frameP e ek es em) l (∃ f, FrmAt m G E f ∧ Puts f ps us r.params ls (tmAt G.term (b (b (K + 6)))) k sh mv) := by
  have a0 : (K + 6) % 2 ^ 64 = K + 6 := by omega
  exact .frameG N hI h9 hi hh hs (by simp only [Exp.eval, h0, hb, a0]) (by simp only [Exp.eval, h0, hb]) he h1 h2 h3 hE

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

theorem Shows.term (N : Naming) [CmpHost N B] (hI : Inv m G B) {k : Nat} {e : Exp} {t : Stmt} {F : Prop} (h : ∀ u, G.term (e.eval m l) = some u → Shows P m k t l F) :
    Shows P m k (termP e ;; t) l F :=
  .need' fun ⟨h1, h2, h3⟩ => have ⟨u, hu⟩ := CmpHost.used N hI.tabs h1 (keptE_ok h2) h3; h u hu

theorem headsP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {K J : Nat} (hK : K < 2 ^ 32) (hJ : J < 2 ^ 41)
    (h0 : l 0 = K) (h5 : l 5 = J) :
    Shows P m 10 headsP l (∀ s < b (K + 3), (G.term (b (b (J + 4) + 16 * s + 13))).isSome →
      tmAt G.term (b (b (K + 6) + s)) = (tmAt G.term (b (b (J + 4) + 16 * s + 13))).apps (paramsOf G.term b K)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have k1 := b32 (K + 1); have k2 := b32 (K + 2); have k3 := b32 (K + 3); have k6 := b32 (K + 6); have j4 := b32 (J + 4)
  have cK : ∀ {l'}, Below 10 l l' → ∀ i < 16, (at' (&0) i).eval m l' = b (K + i) := fun L i hi => ev_at hb (ev_loc ((L 0 (by decide)).trans h0)) (by omega) hi
  refine .all (Nat.le_refl _) (fun l' L => cK L 3 (by decide)) (by omega) fun s hs l1 L1 e1 => ?_
  refine .let_ (by decide) fun l2 L2 e2 => .set' (Nat.le_refl _) fun l3 L3 e3 => .term N hI fun u hu => ?_
  have L3' := L1.trans ((L2.mono (by decide)).trans (L3.mono (by decide)))
  rw [ev_nth (ev_at hb (ev_loc ((L1 5 (by decide)).trans h5)) hJ (by decide)) (ev_loc e1) j4 (by omega)] at e2
  rw [ev_add hb (cK (L1.trans (L2.mono (by decide))) 6 (by decide)) (ev_loc ((L2 10 (by decide)).trans e1)) (by omega) (by omega)] at e3
  have hu : G.term (l3 13) = some u := hu
  refine .head hI hb (Nat.le_refl _) hu (fun x h => cK (L3'.trans (h.mono (by decide))) 1 (by decide)) (fun x h => cK (L3'.trans (h.mono (by decide))) 2 (by decide)) k1 k2
    fun x t h ht hut => .need fun hc hj => ?_
  simp only [Cnd.holds, ev_at hb (ev_loc ((h 12 (by decide)).trans ((L3 12 (by decide)).trans e2))) (by omega) (by decide : 13 < 16)] at hc
  have hc : x 13 = _ := hc
  rw [e3] at hu
  rw [hc] at ht
  simp only [tmAt, hu, ht, Option.getD_some, hut, paramsOf]

theorem recP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    {K : Nat} {c : Name} {ls : List RawLevel} {r : RawBlock} (hh : G.term (b K) = some (.const c ls)) (hs : ∃ A, Φ.typeOf c = some (r.params, A))
    (hK : K < 2 ^ 32) (h0 : l 0 = K) :
    Shows P m 8 recP l (∃ f f', Puts f ps us r.params ls (tmAt G.term (b (b (K + 6)))) (b (K + 1)) 0 0 ∧
      Puts f' ps us r.params ls (tmAt G.term (b (b (K + 6)))) (b (K + 1)) (b (K + 3)) (b (K + 3) * 2 ^ 16) ∧
        ∀ s < b (K + 3), TypeHere G.term b f f' K s) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have cK : ∀ {l' : Loc}, l' 0 = K → ∀ i < 16, (at' (&0) i).eval m l' = b (K + i) := fun h i hi => ev_at hb h (by omega) hi
  have k3 := b32 (K + 3); have k4 := b32 (K + 4)
  refine .let_ (by decide) fun l1 L1 e1 => .let_ (by decide) fun l2 L2 e2 => ?_
  rw [cK h0 _ (by decide)] at e1
  have z1 : l1 0 = K := (L1 0 (by decide)).trans h0
  rw [cK z1 _ (by decide)] at e2
  have z2 : l2 0 = K := (L2 0 (by decide)).trans z1
  refine .seq (Shows.frame N hI hb h9 hi hh hs hK z2 ((L2 8 (by decide)).trans e1) (cK z2 1 (by decide)) rfl rfl (b32 _)) fun l3 L3 ⟨f, F, H⟩ => ?_
  have z3 : l3 0 = K := (L3 0 (by decide)).trans z2
  refine .seq (Shows.frame N hI hb h9 hi hh hs hK z3 ((L3 9 (by decide)).trans e2) (cK z3 1 (by decide)) (cK z3 3 (by decide))
    (mv := b (K + 3) * 2 ^ 16) ?_ (b32 _)) fun l4 L4 ⟨f', F', H'⟩ => ?_
  · change (at' (&0) 3).eval m l3 * 2 ^ 16 % 2 ^ 64 = _
    rw [cK z3 3 (by decide)]; omega
  have L34 := L3.trans L4
  refine (Shows.all (N := b (K + 3)) (C := fun s => TypeHere G.term b f f' K s) (by decide) (fun l' L => cK ((L 0 (by decide)).trans ((L4 0 (by decide)).trans z3)) 3 (by decide))
    (by omega) fun s hs' l5 L5 e5 => ?_).weaken fun h => ⟨f, f', H, H', h⟩
  have L5 := L34.trans (L5.mono (by decide))
  refine .let_ (by decide) fun l6 L6 e6 => ?_
  rw [ev_nth (cK ((L5 0 (by decide)).trans z2) 4 (by decide)) (ev_loc e5) k4 (by omega)] at e6
  obtain ⟨p, hp⟩ : ∃ p, p = b (K + 4) + 16 * s := ⟨_, rfl⟩
  rw [← hp] at e6
  have L6' := L5.trans (L6.mono (by decide))
  have x8 : ∀ {l'}, Below 12 l6 l' → l' 8 = b (K + 9) := fun L => (L 8 (by decide)).trans ((L6' 8 (by decide)).trans ((L2 8 (by decide)).trans e1))
  have x9 : ∀ {l'}, Below 12 l6 l' → l' 9 = b (K + 10) := fun L => (L 9 (by decide)).trans ((L6' 9 (by decide)).trans e2)
  have cp : ∀ {l'}, Below 12 l6 l' → ∀ i < 16, (at' (&11) i).eval m l' = b (p + i) := fun L i hi => ev_at hb (ev_loc ((L 11 (by decide)).trans e6)) (by omega) hi
  refine .seq (F := RowAt (b := b) G.term f (p + 12) p) (k := 12) (.row N hI (cp (.refl _ _) 12 (by decide)) (ev_cell hb (ev_loc e6)) (ev_loc (x8 (.refl _ _)))
    (b32 _) (b32 _) (b32 _) fun g hg _ h => F.inj hg ▸ h) fun l7 L7 g3 => ?_
  have p3 := b32 (p + 3); have p4 := b32 (p + 4)
  refine (Shows.all (N := b (p + 3)) (C := fun c => let k := b (p + 4) + 16 * c
    RowAt (b := b) G.term f' (k + 7) (k + 6) ∧ tmAt G.term (b (k + 6)) = ((teleAt G.term b (b (k + 1)) (b k)).map Prod.fst).foldr .pi (tmAt G.term (b (k + 3))))
    (Nat.le_refl _) (fun l' L => cp (L7.trans L) 3 (by decide)) (by omega) fun c hc l8 L8 e8 => ?_).weaken fun h => ?_
  · have L8 := L7.trans L8
    refine .let_ (Nat.le_refl _) fun l9 L9 e9 => ?_
    rw [ev_nth (cp L8 4 (by decide)) (ev_loc e8) p4 (by omega)] at e9
    obtain ⟨k, hk⟩ : ∃ k, k = b (p + 4) + 16 * c := ⟨_, rfl⟩
    rw [← hk] at e9
    simp only [← hk]
    have ck : ∀ {l'}, Below 14 l9 l' → ∀ i < 16, (at' (&13) i).eval m l' = b (k + i) := fun L i hi => ev_at hb (ev_loc ((L 13 (by decide)).trans e9)) (by omega) hi
    refine (Shows.seq (F := (G.term (b (k + 6))).isSome ∧ RowAt (b := b) G.term f' (k + 7) (k + 6))
      (.row N hI (ck (.refl _ _) 7 (by decide)) (ck (.refl _ _) 6 (by decide)) (ev_loc (x9 (L8.trans (L9.mono (by decide)))))
      (b32 _) (b32 _) (b32 _) fun g hg h1 h => ⟨h1, F'.inj hg ▸ h⟩) fun l10 L10 ⟨g6, g5⟩ => ?_)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp g6
    refine .set' (Nat.le_refl _) fun l11 L11 e11 => ?_
    rw [ck L10 6 (by decide)] at e11
    have L11 := L10.trans L11
    refine .doms N hI hb (Nat.le_refl _) (e11 ▸ hu) (fun x h => ev_cell hb (ev_loc (((L11.trans h) 13 (by decide)).trans e9)))
      (fun x h => ck (L11.trans h) 1 (by decide)) (b32 _) (b32 _) fun x t h ht hut => .need fun hc => ⟨g5, ?_⟩
    simp only [Cnd.holds, ck (L11.trans h) 3 (by decide)] at hc
    have hc : x 14 = b (k + 3) := hc
    rw [hc] at ht
    simp only [tmAt, hu, ht, Option.getD_some, hut]
  · subst hp
    exact { row := g3, ctors := h }

end Soulgem.R.Blk
