module

public import Soulgem.Checker.Blocks.RecEnv
public import Soulgem.Checker.Blocks.RecNum

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

def ruleHeadP (R lr : Exp) : Stmt :=
  formClassP 41 (&19) (&32) ;; varArgsP 42 (&39) (L .bs (&19) ⊞ L .bs (&32)) (&3) ;; need (lr ≺ #(2 ^ 27)) ;;
    constP (&43) (gcE (L .bs (R ⊞ .shl 4 (&41) ⊞ #2)) 0) lr

def ruleP (t Z R lr : Exp) : Stmt :=
  dropP 22 (gcE (at' (&19) 12) 6) (&14) ;; alongP 23 1 t Z (&3) ;; hint 25 ;; need (frameIs (&25) (&12) (&14) (&3 ⊟ &1) #0 (&13) (&4)) ;;
  tele2P 26 1 (&22) (&24) (&25) (L .bs (&19)) ;;
  hypsDownP 29 (&19) (&27) (L .bs (&19)) (&3 ⊞ L .bs (&19) ⊟ &1 ⊟ &15) (&12) (&4) (ruleHeadP R lr) ;;
  varArgsP 32 (&30) #0 (L .bs (&19)) ;;
  need (.shr 58 (L .nd (&33)) ≐ #48 ⋏ idxE (L .nd (&33)) ⊞ (&1 ⊞ &2 ⊞ &20 ⊞ #1) ≐ &3 ⊞ L .bs (&19))

omit [Stat B] [Need B] in
theorem ruleP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat}
    {ci c : Nat} {q : Ctor} {et eZ eR el : Exp} {T : Tree} {u : RawLevel} (E : Env N Φ m G S rb ps b kk l) (K : CtorKnown Φ m G S rb b (l 14) kk ci c q)
    (h19 : l 19 = c) (c32 : c < 2 ^ 41) (h20 : l 20 = (S.minors Φ rb).idxOf (kk, ci)) (hmi : (kk, ci) ∈ S.minors Φ rb)
    (hcl : ∀ i < b c, (formAt G.term b (b (c + 4)) (b (b (c + 2) + i))).ClassIn (· ∈ S.classes Φ rb))
    {tv Z Rv lv : Nat} (ht : Val m 22 l et tv) (hT : G.term tv = some T) (hZ : Val m 22 l eZ Z) (Z32 : Z < 2 ^ 32)
    (hR : Val m 22 l eR Rv) (R32 : Rv < 2 ^ 32) (names : ∀ k ∈ S.classes Φ rb, G.name (gcAt m (recRow b Rv ((S.classes Φ rb).idxOf k)) 0) = some (S.recNameAt Φ rb k))
    (hl : Val m 22 l el lv) (hlv : lv < 2 ^ 27 → ∀ us, G.list lv = some us → us = ps.map .param)
    (hB : ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps (S.before Φ rb (selfLevels rb.params) u .lam g) (chain .lam (termsAt G.term b Z (S.nbefore Φ rb)) t)) :
    Shows P m 22 (ruleP et eZ eR el) l (Written (Ann Φ) ps (S.ruleTerm Φ rb (selfLevels rb.params) u (S.recNameAt Φ rb) (ps.map .param) kk ci) T) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have nf32 := b32 c
  obtain ⟨f1, f2, f3, f4⟩ := E.few
  have hnb : S.nbefore Φ rb = S.np + (S.classes Φ rb).length + (S.minors Φ rb).length := rfl
  have hix : (S.minors Φ rb).idxOf (kk, ci) < (S.minors Φ rb).length := List.idxOf_lt_length_of_mem hmi
  have C := E.group
  obtain ⟨a₀, tW⟩ := C.head
  have v : ∀ i < 22, Val m 22 l (&i) (l i) := fun i hi => .loc rfl hi
  have v19 : Val m 22 l (&19) c := .loc h19 (by omega)
  have vnf : Val m 22 l (L .bs (&19)) (b c) := v19.cell hb
  have n1 := E.np; have n2 := E.nc; have n3 := E.nb; have n4 := E.ntypes
  generalize hD : S.nbefore Φ rb = D at *
  have hnp : S.np ≤ D := by omega
  have pl := E.count hnp
  refine .drop hI (Nat.le_refl _) ((v19.at_ hb c32 12).gc (m := m) 6).now K.type (v 14 (by decide)) f4 fun l1 R g L1 r1 cut => ?_
  have hR' : (S.record Φ rb kk.1).rest q.type = R := by rw [RawBlock.rest, K.nparams, cut]; rfl
  have up1 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 23 l1 e w := fun h => (h.on L1 (Nat.le_refl _)).up (by decide)
  refine .along N hI hb (Nat.le_refl _) (.inl rfl) (T := T) ((up1 ht).now ▸ hT) (up1 hZ) (up1 (n3 ▸ v 3 (by decide))) (by omega) fun l2 T1 L2 h2 e1 => ?_
  refine .hint (Nat.le_refl _) (by decide) fun e₁ e₁32 l3 L3 r3 => .need' fun g2 => ?_
  have L03 : Below 22 l l3 := L1.trans ((L2.mono (by decide)).trans (L3.mono (by decide)))
  have up3 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 26 l3 e w := fun h => (h.on L03 (Nat.le_refl _)).up (by decide)
  have g₁ := E.rest N hI (L03.mono (by decide)) hnp K.params r3 (by simp only [Exp.eval, L03 1 (by decide), L03 3 (by decide), n1, n3]; omega) g2
  have q22 : l3 22 = l1 22 := (L3 22 (by decide)).trans (L2 22 (by decide))
  have q24 : l3 24 = l2 24 := L3 24 (by decide)
  refine .tele2 N hI (Nat.le_refl _) (by decide) (.inl rfl) (T := T1) (Tg := R) (show G.term (l3 24) = _ from q24 ▸ h2) (fun l' L => by
    show G.term (l' 22) = _; rw [L 22 (by decide), q22]; exact r1) (Val.loc (y := 25) r3 (by decide)) e₁32 (up3 vnf) (by omega) fun l4 ds ds' gR tR L4 h3 h4 d1 d2 e2 e3 R1 => ?_
  have L04 := L03.trans (L4.mono (by decide))
  have up4 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 29 l4 e w := fun h => (h.on L04 (Nat.le_refl _)).up (by decide)
  refine .hypsDown (S := S) (rb := rb) (ps := ps) (kk := kk) (ci := ci) (c := c) (a := D) (sv := D + b c - S.np - S.ntypes Φ rb kk.1)
    (H := fun D' k is x => .app ((Tree.const (S.recNameAt Φ rb k) (ps.map .param)).apps (varsAt D' 0 D ++ is)) x)
    (Hd := fun D' k => (Tree.const (S.recNameAt Φ rb k) (ps.map .param)).apps (varsAt D' 0 D)) N hI hb (by decide) (et := &27) (T := tR) h4 K.fields
    (up4 v19) c32 (up4 vnf) (by omega) (fun l' L => ?_) (by omega) hnp (up4 (v 12 (by decide))) tW (C.levels_at a₀) (up4 (v 4 (by decide))) E.names E.own E.sub
    (fun _ _ _ _ => by rw [Tree.apps_concat]) (Nat.le_refl _) (fun i hi l' hd Lh e32 h4' h39 => ?_) fun l6 e hs' L6 h6 eT Hy => ?_
  · have e0 := up4 vnf l' L
    have q : ∀ y < 22, l' y = l y := fun y hy => (L y (by omega)).trans (L04 y (by omega))
    simp only [Exp.eval] at e0 ⊢
    simp only [e0, q 1 (by decide), q 3 (by decide), q 15 (by decide), n1, n3, n4]
    omega
  · have L07 : Below 22 l l' := L04.trans (Lh.mono (by decide))
    have hm := hcl i hi
    rw [formAt_rec h4'] at hm
    have hm := classIn_foldr hm
    generalize hf : b (b (c + 2) + i) = f at *
    have f32 : f < 2 ^ 32 := hf ▸ b32 _
    have bf := b32 f
    have ix := List.idxOf_lt_length_of_mem hm
    refine .formClass (E.below (L07.mono (by decide))) hb (by decide) ((v19.on L07 (Nat.le_refl _)).up (by decide)) c32 (.loc (y := 32) e32 (by decide)) (by omega) hm
      fun l8 L8 e41 => ?_
    have L08 := L07.trans (L8.mono (by decide))
    have up8 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 42 l8 e w := fun h => (h.on L08 (Nat.le_refl _)).up (by decide)
    have v32 : Val m 42 l8 (&32) f := .loc ((L8 32 (by decide)).trans e32) (by decide)
    refine .varArgs hI (Nat.le_refl _) (T := hd) (b := b c + b f) (n := D) (show G.term (l8 39) = _ from (L8 39 (by decide)) ▸ h39)
      ((up8 vnf).add (v32.cell hb) (by omega)) (up8 (n3 ▸ v 3 (by decide))) (by omega) fun l9 h0 L9 h9 e9 => ?_
    have L09 := L08.trans (L9.mono (by decide))
    have vR : (L .bs (eR ⊞ .shl 4 (&41) ⊞ #2) : Exp).eval m l9 = recRow b Rv ((S.classes Φ rb).idxOf (Blk.formClass b (b (c + 4)) f)) := by
      have := hR l9 L09
      have e41 : l9 41 = _ := (L9 41 (by decide)).trans e41
      simp only [Exp.eval, this, e41, hb, recRow]
      congr 1; omega
    refine .lower (k := 44) (.need' fun g27 => ?_) (by decide)
    have g27 : lv < 2 ^ 27 := (hl l9 L09) ▸ g27
    refine (constP_ok (a := gcAt m (recRow b Rv ((S.classes Φ rb).idxOf (Blk.formClass b (b (c + 4)) f))) 0) N hI rfl (by rw [gcE_eval, vR]) (hl l9 L09)).weaken ?_
    rintro ⟨c', us, h5, h7, h8⟩
    have h5 : G.term (l9 43) = _ := h5
    rw [h9] at h5; cases h5
    rw [names _ hm] at h7; cases h7
    obtain rfl := hlv g27 us h8
    rw [e9, ← downTo_varsAt (D := D + b c + b f) (a := 0) (n := D) (by omega), show D + b c + b f - (0 + D) = b c + b f by omega]
    refine .vars (.refl ?_) ..
    simp [Tree.levelsIn, RawLevel.levelsIn]
  have L06 := L04.trans (L6.mono (by decide))
  have up6 : ∀ {e : Exp} {w : Nat}, Val m 22 l e w → Val m 32 l6 e w := fun h => (h.on L06 (Nat.le_refl _)).up (by decide)
  refine .varArgs hI (Nat.le_refl _) (et := &30) (T := e) (b := 0) (n := b c) h6 (fun _ _ => rfl) (up6 vnf) (by omega) fun l7 h0 L7 h7 e7 => ?_
  have L07 := L06.trans (L7.mono (by decide))
  refine (Shows.need fun ⟨g3, g4⟩ => ?_).lower (k := 34) (by decide)
  obtain rfl := var_of hI h7 g3
  have e0 : (L .bs (&19)).eval m l7 = b c := vnf l7 L07
  have i32 : idxOf (rd m .nd (l7 33)) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have g4 : idxOf (rd m .nd (l7 33)) + (S.np + (S.classes Φ rb).length + (S.minors Φ rb).idxOf (kk, ci) + 1) = D + b c := by
    simp only [Cnd.holds, Exp.eval, idxE] at e0 g4
    simp only [e0, L07 1 (by decide), L07 2 (by decide), L07 3 (by decide), L07 20 (by decide), n1, n2, n3, h20,
      show ∀ w, w / 2 ^ 27 % 2 ^ 31 = idxOf w from fun _ => rfl] at g4
    omega
  rw [e2] at hR'
  have fit : FitIn q.params (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params.length (chain .pi ds gR) := by rw [pl, ← hR']; exact K.fit
  have hX : DSkel.restIn (S.groupAt Φ rb (selfLevels rb.params) D kk.1) q.params q.type =
      ((chain .pi ds gR).instL q.params (S.groupAt Φ rb (selfLevels rb.params) D kk.1).levels).put
        (argsAt (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params) 0 := by rw [DSkel.restIn, DSkel.groupAt_block, hR']
  rw [← d1] at Hy g4 e7
  subst hD
  have := rule_meets (ls := selfLevels rb.params) (u := u) (k := kk) (ci := ci) K.get g₁ fit hX R1 (d1.trans d2.symm) (d1.trans K.nf.symm) Hy hB
  rw [e1, show T1 = _ from e3, eT, e7, ← Tree.apps_concat]
  rwa [show S.minorVar Φ rb (S.nbefore Φ rb + ds.length) (kk, ci) = .bvar (idxOf (rd m .nd (l7 33))) by rw [DSkel.minorVar]; congr 1; omega] at this

def rulesP (V C Mo Z R lr : Exp) : Stmt :=
  forP 18 (gcE V 7) (19 ≔ C ⊞ .shl 4 (&18) ;; 20 ≔ Mo ⊞ &18 ;; ruleP (grE (gcE V 4 ⊞ &18) 2) Z R lr)

omit [Stat B] [Need B] in
theorem rulesP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat}
    {eV eC eM eZ eR el : Exp} {u : RawLevel} (E : Env N Φ m G S rb ps b kk l) {q : Nat → Ctor} {T : Nat → Tree} {V Cv mo Z Rv lv : Nat}
    (hV : Val m 18 l eV V) (hC : Val m 18 l eC Cv) (C32 : Cv < 2 ^ 32) (hM : Val m 18 l eM mo) (M32 : mo < 2 ^ 32)
    (K : ∀ ci < gcAt m V 7, CtorKnown Φ m G S rb b (l 14) kk ci (Cv + 16 * ci) (q ci) ∧ mo + ci = (S.minors Φ rb).idxOf (kk, ci) ∧ (kk, ci) ∈ S.minors Φ rb ∧
      ∀ i < b (Cv + 16 * ci), (formAt G.term b (b (Cv + 16 * ci + 4)) (b (b (Cv + 16 * ci + 2) + i))).ClassIn (· ∈ S.classes Φ rb))
    (hT : ∀ ci < gcAt m V 7, G.term (grAt m (gcAt m V 4 + ci) 2) = some (T ci)) (hZ : Val m 18 l eZ Z) (Z32 : Z < 2 ^ 32)
    (hR : Val m 18 l eR Rv) (R32 : Rv < 2 ^ 32) (names : ∀ k ∈ S.classes Φ rb, G.name (gcAt m (recRow b Rv ((S.classes Φ rb).idxOf k)) 0) = some (S.recNameAt Φ rb k))
    (hl : Val m 18 l el lv) (hlv : lv < 2 ^ 27 → ∀ us, G.list lv = some us → us = ps.map .param)
    (hB : ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps (S.before Φ rb (selfLevels rb.params) u .lam g) (chain .lam (termsAt G.term b Z (S.nbefore Φ rb)) t)) :
    Shows P m 18 (rulesP eV eC eM eZ eR el) l (∀ ci < gcAt m V 7,
      Written (Ann Φ) ps (S.ruleTerm Φ rb (selfLevels rb.params) u (S.recNameAt Φ rb) (ps.map .param) kk ci) (T ci)) := by
  have n32 : ∀ i, gcAt m V i < 2 ^ 32 := fun i => rd_lt m .gc _
  refine .all (Nat.le_refl _) (hV.gc 7) (by have := n32 7; omega) fun ci hci l1 L1 e1 => ?_
  obtain ⟨K1, K2, K3, K4⟩ := K ci hci
  have h7 := n32 7
  refine .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => Shows.lower (k := 22) ?_ (by decide)
  have L02 : Below 18 l l2 := L1.trans (L2.mono (by decide))
  have L03 : Below 18 l l3 := L02.trans (L3.mono (by decide))
  have up : ∀ {e : Exp} {w : Nat}, Val m 18 l e w → Val m 22 l3 e w := fun h => (h.on L03 (Nat.le_refl _)).up (by decide)
  have q18 : l3 18 = ci := (L3 18 (by decide)).trans ((L2 18 (by decide)).trans e1)
  have q19 : l3 19 = Cv + 16 * ci := by
    rw [L3 19 (by decide), e2]; simp only [Exp.eval, hC l1 L1, e1]; omega
  have q20 : l3 20 = (S.minors Φ rb).idxOf (kk, ci) := by
    rw [e3, ← K2]; simp only [Exp.eval, hM l2 L02, L2 18 (by decide), e1]; omega
  refine ruleP_ok N hI hb (E.below L03) (L03 14 (by decide) ▸ K1) q19 (by omega) q20 K3 K4 (tv := grAt m (gcAt m V 4 + ci) 2) (fun l' L => ?_) (hT ci hci)
    (up hZ) Z32 (up hR) R32 names (up hl) hlv hB
  have h4 := n32 4
  rw [grE_eval]; congr 1
  have := (up hV).gc 4 l' L
  simp only [Exp.eval, this, L 18 (by decide), q18]; omega

section
variable {M : Mem} {f : File} [H : FileHost B M f] {q : Nat} {rb : RawBlock} (hI : Inv m G B) (hL : Linked Φ M G.term b q rb) (hH : HeadSays M b q)
  (hr : RecsAt b M rb (b (q + 9)) (b (q + 10)))
include H hI hL hH hr

omit [Stat B] [Need B] in
theorem rec_names {k : Nat × Nat} (hk : k ∈ (skelAt G.term b q).classes Φ rb) :
    G.name (gcAt m (recRow b (b (q + 10)) (((skelAt G.term b q).classes Φ rb).idxOf k)) 0) = some ((skelAt G.term b q).recNameAt Φ rb k) := by
  have cells := H.cells hI.tabs
  have h1 := (recFacts hL hH hr hk).2.name
  obtain ⟨g1, g2⟩ := hL.mem_classes hk
  have hi : ((skelAt G.term b q).classes Φ rb).idxOf k = offAt b q k.1 + k.2 :=
    (counts hL hH).class_idx (by simpa [skelAt] using g1) g2
  have hlt : offAt b q k.1 + k.2 < b (q + 9) := by rw [← hi, ← classes_length hL hH]; exact List.idxOf_lt_length_of_mem hk
  rw [hi, ← h1, show gcAt m _ 0 = gcAt M _ 0 from cells .gc (by decide) _]
  exact H.name hI.tabs (hr.wf _ hlt).name

omit [Stat B] [Need B] in
theorem rulesP_says (N : Naming) [CmpHost N B] [NameHost N B] (hb : ∀ i, rd m .bs i = b i) {ps : List Name} {kk : Nat × Nat}
    {eV eC eM eZ eR el : Exp} {u : RawLevel} (E : Env N Φ m G (skelAt G.term b q) rb ps b kk l) {Z lv : Nat} {cq : Nat → Ctor}
    (hV : Val m 18 l eV (recRow b (b (q + 10)) (offAt b q kk.1 + kk.2))) (hC : Val m 18 l eC (b (groupTypes b q kk.1 + 16 * kk.2 + 4)))
    (hM : Val m 18 l eM (moAt b q (offAt b q kk.1 + kk.2)))
    (K : ∀ ci < ctorCount b (groupTypes b q kk.1) kk.2, let c := b (groupTypes b q kk.1 + 16 * kk.2 + 4) + 16 * ci
      CtorKnown Φ m G (skelAt G.term b q) rb b (l 14) kk ci c (cq ci) ∧
      ∀ i < b c, (formAt G.term b (b (c + 4)) (b (b (c + 2) + i))).ClassIn (· ∈ (skelAt G.term b q).classes Φ rb))
    (hZ : Val m 18 l eZ Z) (Z32 : Z < 2 ^ 32) (hR : Val m 18 l eR (b (q + 10))) (hl : Val m 18 l el lv) (hlv : lv < 2 ^ 27 → ∀ us, G.list lv = some us → us = ps.map .param)
    (hB : ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps ((skelAt G.term b q).before Φ rb (selfLevels rb.params) u .lam g)
      (chain .lam (termsAt G.term b Z ((skelAt G.term b q).nbefore Φ rb)) t)) :
    Shows P m 18 (rulesP eV eC eM eZ eR el) l (∀ (c : Nat) ρ, (recAt M b q kk).rules[c]? = some ρ → Written (Ann Φ) ps
      ((skelAt G.term b q).ruleTerm Φ rb (selfLevels rb.params) u ((skelAt G.term b q).recNameAt Φ rb) (ps.map .param) kk c) ρ.rhs) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have cells := H.cells hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => cells .gc (by decide) _
  have gr : ∀ j i, grAt m j i = grAt M j i := fun j i => cells .gr (by decide) _
  obtain ⟨g1, g2⟩ := hL.mem_classes E.mem
  have g1' : kk.1 ≤ (skelAt G.term b q).insts.length := by simpa [skelAt] using g1
  have cn := counts hL hH
  have hi := cn.class_idx g1' g2
  have hlt : offAt b q kk.1 + kk.2 < b (q + 9) := by rw [← hi, ← classes_length hL hH]; exact List.idxOf_lt_length_of_mem E.mem
  have W := hr.wf _ hlt
  have hn := (hH.recs kk.1 g1 kk.2 g2).nums.2.2.2.2
  generalize hVe : recRow b (b (q + 10)) (offAt b q kk.1 + kk.2) = V at *
  have le : ∀ ci < gcAt m V 7, ci < ctorCount b (groupTypes b q kk.1) kk.2 := fun ci h => by
    rw [gc] at h; rcases hn with e | e
    · exact e ▸ h
    · omega
  refine (rulesP_ok N hI hb E (q := cq) (T := fun ci => treeOf M (grAt M (gcAt M V 4 + ci) 2)) hV hC (b32 _) hM (b32 _) (fun ci h => ?_) (fun ci h => ?_)
    hZ Z32 hR (b32 _) (fun k hk => rec_names (f := f) hI hL hH hr hk) hl hlv hB).weaken fun W2 c ρ hc => ?_
  · obtain ⟨k1, k2⟩ := K ci (le ci h)
    exact ⟨k1, (cn.minor_idx g1' g2 (le ci h)).symm, List.mem_of_getElem? (cn.minor_at g1' g2 (le ci h)), k2⟩
  · rw [gc, gr]; exact H.term hI.tabs (W.rules ci (gc _ _ ▸ h)).2
  · have e : (recAt M b q kk).rules = (List.range (gcAt M V 7)).map fun i => ruleOf M (gcAt M V 4 + i) := by rw [recAt, recOf, hVe]
    rw [e, List.getElem?_map] at hc
    obtain ⟨i, h1, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
    rw [List.length_range] at h2
    rw [List.getElem_range] at h3
    subst h3
    exact W2 c (gc _ _ ▸ h2)

end

end Soulgem.R.Blk
