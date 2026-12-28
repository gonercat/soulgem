module

public import Soulgem.Checker.Blocks.RecEnv
public import Soulgem.Theory.Blocks.Stored

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

def motiveHeadP : Stmt :=
  formClassP 39 (&19) (&30) ;; need (.shr 58 (L .nd (&37)) ≐ #48 ⋏ idxE (L .nd (&37)) ⊞ (&1 ⊞ &39 ⊞ #1) ≐ &1 ⊞ &2 ⊞ &20 ⊞ L .bs (&19) ⊞ &29 ⊞ L .bs (&30))

omit [Stat B] [Need B] in
theorem motiveHeadP_ok {N : Naming} (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat}
    {c f mi j : Nat} {hd : Tree} (E : Env N Φ m G S rb ps b kk l) (h19 : l 19 = c) (c32 : c < 2 ^ 41) (h20 : l 20 = mi) (hmi : mi < (S.minors Φ rb).length)
    (h29 : l 29 = j) (hj : j < 2 ^ 32) (h30 : l 30 = f) (f32 : f < 2 ^ 32) (hm : Blk.formClass b (b (c + 4)) f ∈ S.classes Φ rb) (h37 : G.term (l 37) = some hd) :
    Shows P m 39 motiveHeadP l (Written (Ann Φ) ps
      (S.motiveVar Φ rb (S.np + (S.classes Φ rb).length + mi + b c + j + b f) (Blk.formClass b (b (c + 4)) f)) hd) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have hnb : S.nbefore Φ rb = S.np + (S.classes Φ rb).length + (S.minors Φ rb).length := rfl
  have f1 := E.few.1
  have n1 := E.np; have n2 := E.nc
  have ix := List.idxOf_lt_length_of_mem hm
  refine .formClass E hb (by decide) (.loc h19 (by decide)) c32 (.loc h30 (by decide)) (by omega) hm fun l8 L8 e39 => .lower (k := 40) (.need fun ⟨g3, g4⟩ => ?_) (by decide)
  have q37 : l8 37 = l 37 := L8 37 (by decide)
  have g3 : rd m .nd (l8 37) / 2 ^ 58 = 48 := g3
  rw [q37] at g3
  obtain rfl := var_of hI h37 g3
  have i32 : idxOf (rd m .nd (l 37)) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have bf := b32 f
  have bc := b32 c
  have e0 : rd m .bs (l8 19) = b c := by rw [L8 19 (by decide), h19]; exact hb c
  have e0' : rd m .bs (l8 30) = b f := by rw [L8 30 (by decide), h30]; exact hb f
  simp only [Cnd.holds, Exp.eval, idxE, e0, e0', L8 1 (by decide), L8 2 (by decide), L8 20 (by decide), L8 29 (by decide), q37, h29, e39, n1, n2, h20,
    show ∀ w, w / 2 ^ 27 % 2 ^ 31 = idxOf w from fun _ => rfl] at g4
  rw [DSkel.motiveVar, show S.np + (S.classes Φ rb).length + mi + b c + j + b f - 1 - (S.np + (S.classes Φ rb).idxOf (Blk.formClass b (b (c + 4)) f)) =
    idxOf (rd m .nd (l 37)) by omega]
  exact .refl rfl

def minorEndP : Stmt :=
  need (L .nd (&28) ≺ #(2 ^ 62) ⋏ &29 ≺ #(2 ^ 16)) ;; hint 30 ;;
  need (frameIs (&30) (&12) (&14) (&2 ⊞ &20 ⊞ (L .bs (&19) ⊞ &29)) (.shl 16 (L .bs (&19)) ⊞ &29) (&13) (&4)) ;;
  args2P 31 (&26) (fnE (L .nd (&28))) (&30) #0 (&16) ;;
  need (.shr 58 (L .nd (&32)) ≐ #48 ⋏ idxE (L .nd (&32)) ⊞ (&1 ⊞ &17 ⊞ #1) ≐ &1 ⊞ &2 ⊞ &20 ⊞ L .bs (&19) ⊞ &29) ;;
  varArgsP 34 (argE (L .nd (&28))) (&29) (L .bs (&19)) ;; atGroupP 36 (gcE (at' (&19) 12) 0) (&12) (&13) (&14) (hint 40 ;;
  need (frameIs (&40) (&12) #0 (&2 ⊞ &20 ⊞ (L .bs (&19) ⊞ &29)) #0 #(2 ^ 31) (&4)) ;; nextRow (&36) (&35) (&40) #0)

omit [Stat B] [Need B] in
theorem minorEndP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat}
    {ci c mi n : Nat} {q : Ctor} {e gR : Tree} (E : Env N Φ m G S rb ps b kk l) (K : CtorKnown Φ m G S rb b (l 14) kk ci c q) (h19 : l 19 = c) (c32 : c < 2 ^ 41)
    (h20 : l 20 = mi) (hmi : mi < (S.minors Φ rb).length) (h28 : G.term (l 28) = some e) (h26 : G.term (l 26) = some gR) (h29 : l 29 = n) :
    let D := S.np + (S.classes Φ rb).length + mi
    Shows P m 30 minorEndP l (∃ (e₂ : Nat) (X : Tree) (as as' : List Tree) (h : Tree), gR = X.apps as ∧ as.length = (S.typeAt Φ rb kk).nindices ∧
      List.Forall₂ (RowIs Φ m G e₂ 0) as as' ∧
      Gives Φ m G ps e₂ q.params (S.groupAt Φ rb (selfLevels rb.params) D kk.1).levels ((S.groupAt Φ rb (selfLevels rb.params) D kk.1).params.length + b c)
        (fun i => if i < b c then .bvar (i + n) else (argsAt (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params (i - b c)).lift (b c + n) 0) ∧
      Written (Ann Φ) ps ((Tree.const q.name (S.groupAt Φ rb (selfLevels rb.params) D kk.1).levels).apps (S.groupAt Φ rb (selfLevels rb.params) (D + b c + n) kk.1).params) h ∧
      e = .app ((S.motiveVar Φ rb (D + b c + n) kk).apps as') (h.apps (downTo n (b c)))) := by
  intro D
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have nf32 := b32 c
  obtain ⟨f1, f2, f3, f4⟩ := E.few
  have hnb : S.nbefore Φ rb = S.np + (S.classes Φ rb).length + (S.minors Φ rb).length := rfl
  have hix := List.idxOf_lt_length_of_mem E.mem
  have v : ∀ i < 30, Val m 30 l (&i) (l i) := fun i hi => .loc rfl hi
  have v19 : Val m 30 l (&19) c := .loc h19 (by omega)
  have vnf : Val m 30 l (L .bs (&19)) (b c) := v19.cell hb
  have n1 := E.np; have n2 := E.nc; have n5 := E.nidx; have n6 := E.idx
  have hD : D = S.np + (S.classes Φ rb).length + mi := rfl
  clear_value D
  generalize hNC : (S.classes Φ rb).length = NC at *
  refine .need' fun ⟨g3, g4⟩ => ?_
  obtain ⟨tf, ta, rfl, a1, a2⟩ := app_of hI h28 g3
  have g4 : n < 2 ^ 16 := h29 ▸ g4
  refine .hint (Nat.le_refl _) (by decide) fun e₂ e₂32 l7 L7 r7 => .need' fun g5 => ?_
  have e0 : (L .bs (&19)).eval m l7 = b c := vnf l7 L7
  have q7 : ∀ y < 30, l7 y = l y := L7
  have g₂ := E.target N hI (D := D) (nf := b c) (h' := n) (L7.mono (by decide)) (by omega) K.params g4 r7
    (by simp only [Exp.eval] at e0 ⊢; simp only [e0, q7 2 (by decide), q7 20 (by decide), q7 29 (by decide), h29, n2, h20]; omega)
    (by simp only [Exp.eval] at e0 ⊢; simp only [e0, q7 29 (by decide), h29]; omega) g5
  have up7 : ∀ {e : Exp} {w : Nat}, Val m 30 l e w → Val m 31 l7 e w := fun h => (h.on L7 (Nat.le_refl _)).up (by decide)
  refine .args2 N hI (Nat.le_refl _) (by decide) (T := tf) (Tg := gR) (n := (S.typeAt Φ rb kk).nindices) (dv := 0)
    (by simp only [fnE, Exp.eval, q7 28 (by decide)]; exact a1) (fun l' L => by show G.term (l' 26) = _; rw [L 26 (by decide), q7 26 (by decide)]; exact h26)
    (Val.loc (y := 30) r7 (by decide)) e₂32 (fun _ _ => rfl) (n5 ▸ up7 (v 16 (by decide))) (by omega) fun l9 as as' X t0 L9 h9 h10 n11 e3 e4 R2 => ?_
  have L09 := L7.trans (L9.mono (by decide))
  refine .need' fun ⟨g6, g7⟩ => ?_
  obtain rfl := var_of hI h10 g6
  have e0 : (L .bs (&19)).eval m l9 = b c := vnf l9 L09
  have g7 : idxOf (rd m .nd (l9 32)) + (S.np + (S.classes Φ rb).idxOf kk + 1) = D + b c + n := by
    have i32 : idxOf (rd m .nd (l9 32)) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    simp only [Cnd.holds, Exp.eval, idxE] at e0 g7
    simp only [e0, L09 1 (by decide), L09 2 (by decide), L09 17 (by decide), L09 20 (by decide), L09 29 (by decide), h29, n1, n2, h20, n6,
      show ∀ w, w / 2 ^ 27 % 2 ^ 31 = idxOf w from fun _ => rfl] at g7
    omega
  have up9 : ∀ {e : Exp} {w : Nat}, Val m 30 l e w → Val m 34 l9 e w := fun h => (h.on L09 (Nat.le_refl _)).up (by decide)
  refine .varArgs hI (Nat.le_refl _) (T := ta) (b := n) (n := b c) (by simp only [argE, Exp.eval, L09 28 (by decide)]; exact a2)
    (h29 ▸ up9 (v 29 (by decide))) (up9 vnf) (by omega) fun l10 h L10 h11 e5 => ?_
  have L010 := L09.trans (L10.mono (by decide))
  have up10 : ∀ {e : Exp} {w : Nat}, Val m 30 l e w → Val m 36 l10 e w := fun h => (h.on L010 (Nat.le_refl _)).up (by decide)
  refine atGroupP_ok N hI E.group (by decide) (up10 ((v19.at_ hb c32 12).gc 0)) K.name (up10 (v 12 (by decide))) (up10 (v 13 (by decide))) (up10 (v 14 (by decide))) f4
    fun l11 L11 h12 => .lower (k := 40) (.hint (Nat.le_refl _) (by decide) fun e₃ e₃32 l12 L12 r12 => .need' fun g8 => ?_) (by decide)
  have L012 := L010.trans ((L11.mono (by decide)).trans (L12.mono (by decide)))
  have e0 : (L .bs (&19)).eval m l12 = b c := vnf l12 L012
  have p36 : l12 36 = l11 36 := L12 36 (by decide)
  have p35 : l12 35 = l10 35 := (L12 35 (by decide)).trans (L11 35 (by decide))
  refine ((Shows.nextRow (k := 41) (g := &36) (t := &35) (e := &40) (d := #0) (gv := l11 36) (tv := l10 35) (dv := 0) N hI (by decide) p36 p35 r12 rfl
    (Nat.lt_trans (hI.terms _ _ h12).id (by decide)) (Nat.lt_trans (hI.terms _ _ h11).id (by decide)) e₃32).lower (by decide)).weaken fun ⟨gg, tt, f, s1, s2, s3, s4⟩ => ?_
  rw [h12] at s1; rw [h11] at s2; cases s1; cases s2
  have hh := E.lifted N hI (L012.mono (by decide)) (D := D + b c + n) D (by omega) r12
    (by simp only [Exp.eval] at e0 ⊢; simp only [e0, L012 2 (by decide), L012 20 (by decide), L012 29 (by decide), h29, n2, h20]; omega)
    g8 ⟨f, s3, s4⟩
  refine ⟨e₂, X, as, as', h, e3, n11, R2, g₂, hh, ?_⟩
  rw [e4, e5, DSkel.motiveVar, show D + b c + n - 1 - (S.np + (S.classes Φ rb).idxOf kk) = idxOf (rd m .nd (l9 32)) by omega]

def minorP (t : Exp) : Stmt :=
  dropP 22 (gcE (at' (&19) 12) 6) (&14) ;; hint 23 ;; need (frameIs (&23) (&12) (&14) (&2 ⊞ &20) #0 (&13) (&4)) ;;
  tele2P 24 2 (&22) t (&23) (L .bs (&19)) ;; hypsUpP 27 (&19) (&25) (L .bs (&19)) (&2 ⊞ &20 ⊞ L .bs (&19) ⊟ &15) (&12) (&4) motiveHeadP ;;
  minorEndP

omit [Stat B] [Need B] in
theorem minorP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat}
    {ci c mi : Nat} {q : Ctor} {et : Exp} {T : Tree} (E : Env N Φ m G S rb ps b kk l) (K : CtorKnown Φ m G S rb b (l 14) kk ci c q) (h19 : l 19 = c) (c32 : c < 2 ^ 41)
    (h20 : l 20 = mi) (hmi : mi < (S.minors Φ rb).length) (hcl : ∀ i < b c, (formAt G.term b (b (c + 4)) (b (b (c + 2) + i))).ClassIn (· ∈ S.classes Φ rb))
    {tv : Nat} (ht : Val m 22 l et tv) (hT : G.term tv = some T) :
    Shows P m 22 (minorP et) l (Written (Ann Φ) ps (S.minorAt Φ rb (selfLevels rb.params) mi kk ci) T) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have nf32 := b32 c
  obtain ⟨f1, f2, f3, f4⟩ := E.few
  have hnb : S.nbefore Φ rb = S.np + (S.classes Φ rb).length + (S.minors Φ rb).length := rfl
  have hix := List.idxOf_lt_length_of_mem E.mem
  have C := E.group
  obtain ⟨a₀, tW⟩ := C.head
  have v : ∀ i < 22, Val m 22 l (&i) (l i) := fun i hi => .loc rfl hi
  have v19 : Val m 22 l (&19) c := .loc h19 (by omega)
  have vnf : Val m 22 l (L .bs (&19)) (b c) := v19.cell hb
  have n1 := E.np; have n2 := E.nc; have n4 := E.ntypes
  generalize hNC : (S.classes Φ rb).length = NC at *
  generalize hD : S.np + NC + mi = D at *
  refine .drop hI (Nat.le_refl _) ((v19.at_ hb c32 12).gc 6).now K.type (v 14 (by decide)) f4 fun l1 R g L1 r1 cut => ?_
  have hR : (S.record Φ rb kk.1).rest q.type = R := by rw [RawBlock.rest, K.nparams, cut]; rfl
  refine .hint (Nat.le_refl _) (by decide) fun e₁ e₁32 l2 L2 r2 => .need' fun g2 => ?_
  have L02 := L1.trans (L2.mono (Nat.le_succ _))
  have g₁ := E.rest N hI (D := D) (L02.mono (by decide)) (by omega) K.params r2 (by simp only [Exp.eval, L02 2 (by decide), L02 20 (by decide), n2, h20]; omega) g2
  have q22 : l2 22 = l1 22 := L2 22 (by decide)
  have up2 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 24 l2 e w := fun h => (h.on L02 (Nat.le_refl _)).up (by decide)
  refine .tele2 N hI (Nat.le_refl _) (by decide) (.inr rfl) (T := T) (Tg := R) ((up2 ht).now ▸ hT) (fun l' L => by
    show G.term (l' 22) = _; rw [L 22 (by decide), q22]; exact r1) (Val.loc (y := 23) r2 (by decide)) e₁32 (up2 vnf) (by omega) fun l3 ds ds' gR tR L3 h1 h2 d1 d2 e1 e2 R1 => ?_
  have L03 := L02.trans (L3.mono (by decide))
  have up3 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 27 l3 e w := fun h => (h.on L03 (Nat.le_refl _)).up (by decide)
  have q25 : Val m 27 l3 (&25) (l3 25) := .loc rfl (by decide)
  refine .hypsUp (S := S) (rb := rb) (ps := ps) (kk := kk) (ci := ci) (c := c) (a := D) (sv := NC + mi + b c - S.ntypes Φ rb kk.1)
    (H := fun D k is x => .app ((S.motiveVar Φ rb D k).apps is) x) (Hd := fun D k => S.motiveVar Φ rb D k) N hI hb (by decide) (et := &25) (T := tR) h2 K.fields
    (up3 v19) c32 (up3 vnf) (by omega) (fun l' L => ?_) (by omega) (by omega) (up3 (v 12 (by decide))) tW (C.levels_at a₀) (up3 (v 4 (by decide))) E.names E.own E.sub
    (fun _ _ _ _ => rfl) (Nat.le_refl _) (fun i hi j hj l' hd Lh e29 e30 h4 h37 => ?_) fun l6 e hs' L6 h6 e29 eT Hy => ?_
  · have q : ∀ y < 22, l' y = l y := fun y hy => (L y (by omega)).trans (L03 y (by omega))
    have e0 := up3 vnf l' L
    simp only [Exp.eval] at e0 ⊢
    simp only [e0, q 2 (by decide), q 20 (by decide), q 15 (by decide), n2, h20, n4]
    omega
  · have L07 : Below 22 l l' := L03.trans (Lh.mono (by decide))
    have hm := hcl i hi
    rw [formAt_rec h4] at hm
    rw [← hD, ← hNC]
    exact (motiveHeadP_ok hI hb (E.below (L07.mono (by decide))) ((L07 19 (by decide)).trans h19) c32 ((L07 20 (by decide)).trans h20) hmi e29 (by omega) e30 (b32 _)
      (classIn_foldr hm) h37)
  have L06 := L03.trans (L6.mono (by decide))
  refine (Shows.lower ((minorEndP_ok N hI hb (E.below (L06.mono (by decide))) ((L06 14 (by decide)).symm ▸ K) ((L06 19 (by decide)).trans h19) c32
    ((L06 20 (by decide)).trans h20) hmi h6 ((L6 26 (by decide)).symm ▸ h1) e29)) (by decide)).weaken ?_
  rintro ⟨e₂, X, as, as', h, rfl, n11, R2, g₂, hh, rfl⟩
  rw [hNC, hD] at g₂ hh eT
  have Hl := Hy.1
  rw [e2, eT]
  rw [e1] at hR
  have fit : FitIn q.params (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params.length (chain .pi ds (X.apps as)) := by
    rw [E.count (by omega), ← hR]; exact K.fit
  have hX : DSkel.restIn (S.groupAt Φ rb (selfLevels rb.params) D kk.1) q.params q.type =
      ((chain .pi ds (X.apps as)).instL q.params (S.groupAt Φ rb (selfLevels rb.params) D kk.1).levels).put
        (argsAt (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params) 0 := by rw [DSkel.restIn, DSkel.groupAt_block, hR]
  rw [← d1] at g₂ Hy hh ⊢
  rw [Hl] at g₂ hh ⊢
  subst hD hNC
  exact minor_meets (vs' := []) (n₂ := 0) (ls := selfLevels rb.params) (k := kk) (mi := mi) (ci := ci) K.get g₁ fit hX R1 (d1.trans d2.symm) (d1.trans K.nf.symm) n11 g₂
    (fun t => by have := Tree.lift_put_at (W := argsAt (S.groupAt Φ rb (selfLevels rb.params) (S.np + (S.classes Φ rb).length + mi) kk.1).params) ds.length
                   (S.recFields kk ci).length (t.instL q.params (S.groupAt Φ rb (selfLevels rb.params) (S.np + (S.classes Φ rb).length + mi) kk.1).levels) 0
                 rwa [Nat.zero_add] at this) R2 Hy hh

end Soulgem.R.Blk
