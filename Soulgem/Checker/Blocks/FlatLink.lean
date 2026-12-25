module

public import Soulgem.Checker.Blocks.FlatTools
public import Soulgem.Checker.Blocks.BlkConts

/-! A second block without containers, linked to a block with them: it has a type for each class, and its types and constructors are the stored
ones. Record of the link (cell 20 of the block): 0 the second block, 1 the table of what its types stand for, 2 the frame that puts them,
3 the containers, 16 cells each; 10 the table of levels, 11 its length, 12 its entry for one, 13 the numbers of levels, 14 how many,
15 the pairs of a term with marks and the term without, 16 how many, 17 what the levels become in them.
Record of a container: 0 the arguments with marks, 1 the arguments, 2 the rows to them from the listed parameters, 3 their pairs, 4 the frame of 0,
6 what the levels become, 7 the entries of the levels that are put, 8 their numbers, 9 the pairs of a stored term and the term at these levels, 10 how many.
A constructor of the second block has in 7 the stored term at the arguments, in 9 and 10 the rows to it, in 12 the stored term at the levels, in 13 its pair, in 14 its own term with the marks,
if there are any, and in 15 the pair of this with the term in 6; a type has in 9 the row from the listed type. -/

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {fl : File} {T : Nat → Option Tree}

theorem cls_pis (A : Nat → Tree) (φ : DForm) : ∀ L : List Nat, (L.foldr (fun j φ => .pi (A j) φ) φ).cls = φ.cls
  | [] => rfl
  | _ :: L => cls_pis A φ L

theorem formAt_cls (T : Nat → Option Tree) (b : Nat → Nat) (r f : Nat) : (formAt T b r f).cls =
    match b (f + 4) with | 0 => none | 1 => some (classOf (b (r + b (f + 5)))) | _ => some (b (f + 5) + 1, b (f + 6)) := by
  unfold formAt
  rw [cls_pis]
  split <;> simp_all [DForm.cls]

def classC (q o g s v : Exp) : Cnd := g ≺ at' q 6 ⊞ #1 ⋏ v ≐ L .bs (o ⊞ g) ⊞ s ⋏ v ≺ L .bs (o ⊞ g ⊞ #1)

def sameFormP (x : Nat) (q o c c' : Exp) : Stmt :=
  let v := .low 16 (L .bs (at' c' 4 ⊞ at' (&(x + 1)) 5))
  .ite (at' (&x) 4 ≐ #0) (need (at' (&(x + 1)) 4 ≐ #0)) (.ite (at' (&x) 4 ≐ #1)
    (x + 2 ≔ L .bs (at' c 4 ⊞ at' (&x) 5) ;; need (at' (&(x + 1)) 4 ≐ #1 ⋏ classC q o (.shr 16 (&(x + 2)) ⊟ #1) (.low 16 (&(x + 2))) v))
    (need (at' (&(x + 1)) 4 ≐ #1 ⋏ classC q o (at' (&x) 5 ⊞ #1) (at' (&x) 6) v)))

def FormLink (T : Nat → Option Tree) (b : Nat → Nat) (q c c' f f' : Nat) : Prop :=
  (formAt T b (b (c + 4)) f).cls = none ∧ b (f' + 4) = 0 ∨ ∃ g s, (formAt T b (b (c + 4)) f).cls = some (g, s) ∧ b (f' + 4) = 1 ∧ g ≤ b (q + 6) ∧
    b (b (c' + 4) + b (f' + 5)) % 2 ^ 16 = offAt b q g + s ∧ offAt b q g + s < offAt b q (g + 1)

section
variable (hb : ∀ i, rd m .bs i = b i)
include hb

theorem classC_ok {eq eo eg es ev : Exp} {q g s v : Nat} (h1 : (at' eq 6).eval m l = b (q + 6)) (h2 : eo.eval m l = b (q + 17)) (h3 : eg.eval m l = g) (h4 : es.eval m l = s)
    (h5 : ev.eval m l = v) (hs : s < 2 ^ 32) (h : (classC eq eo eg es ev).holds m l) : g ≤ b (q + 6) ∧ v = offAt b q g + s ∧ v < offAt b q (g + 1) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨g1, g2, g3⟩ := h
  have q6 := b32 (q + 6); have q17 := b32 (q + 17)
  simp only [Exp.eval] at h1
  simp only [Cnd.holds, Exp.eval, h1, h2, h3, h4, h5, hb] at g1 g2 g3
  have g1 : g ≤ b (q + 6) := by omega
  rw [show (b (q + 17) + g) % 2 ^ 64 = b (q + 17) + g by omega] at g2 g3
  rw [show (b (q + 17) + g + 1) % 2 ^ 64 = b (q + 17) + (g + 1) by omega] at g3
  have := b32 (b (q + 17) + g)
  exact ⟨g1, by rw [g2]; exact Nat.mod_eq_of_lt (by omega), g3⟩

omit [Tabs B] in
theorem sameFormP_ok {eq eo ec ec' : Exp} {q c c' f f' : Nat} (vq : Val m (x + 2) l eq q) (vo : Val m (x + 2) l eo (b (q + 17))) (vc : Val m (x + 2) l ec c)
    (vc' : Val m (x + 2) l ec' c') (hf : l x = f) (hf' : l (x + 1) = f') (q41 : q < 2 ^ 41) (c41 : c < 2 ^ 41) (c41' : c' < 2 ^ 41) (f41 : f < 2 ^ 41) (f41' : f' < 2 ^ 41) :
    Shows P m (x + 2) (sameFormP x eq eo ec ec') l (FormLink T b q c c' f f') := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have vf : Val m (x + 2) l (&x) f := .loc hf (by omega)
  have vf' : Val m (x + 2) l (&(x + 1)) f' := .loc hf' (by omega)
  have a := b32 (c' + 4); have a' := b32 (f' + 5); have a1 := b32 (c + 4); have a2 := b32 (f + 5)
  have vv : Val m (x + 2) l (.low 16 (L .bs (at' ec' 4 ⊞ at' (&(x + 1)) 5))) (b (b (c' + 4) + b (f' + 5)) % 2 ^ 16) := fun l' L' => by
    have := (((vc'.at_ hb c41' 4).add (vf'.at_ hb f41' 5) (by omega)).cell hb) l' L'
    show Exp.eval m l' (L .bs _) % 2 ^ 16 = _
    rw [this]
  have k0 := (vf.at_ hb f41 4).now
  have k' := (vf'.at_ hb f41' 4)
  unfold FormLink
  rw [formAt_cls]
  refine .ite (fun h => .need fun h' => .inl ?_) fun h => .ite (fun h1 => .let_ (Nat.le_refl _) fun l1 L1 e1 => .need fun ⟨g0, g⟩ => .inr ?_) fun h1 => .need fun ⟨g0, g⟩ => .inr ?_
  · have h : _ = 0 := h
    rw [k0] at h; rw [h]
    exact ⟨rfl, k'.now.symm.trans h'⟩
  · have h1 : _ = 1 := h1
    rw [k0] at h1; rw [h1]
    have e1 := e1.trans (((vc.at_ hb c41 4).add (vf.at_ hb f41 5) (by omega)).cell hb).now
    have ka := b32 (b (c + 4) + b (f + 5))
    generalize b (b (c + 4) + b (f + 5)) = u at *
    obtain ⟨g1, g2, g3⟩ := classC_ok hb (g := (u / 2 ^ 16 + 2 ^ 64 - 1) % 2 ^ 64) (s := u % 2 ^ 16) ((vq.at_ hb q41 6).on L1 (Nat.le_refl _)).now (vo.on L1 (Nat.le_refl _)).now
      (by simp only [Exp.eval, e1]) (by simp only [Exp.eval, e1]) (vv.on L1 (Nat.le_refl _)).now (by omega) g
    have q6 := b32 (q + 6)
    have e : (u / 2 ^ 16 + 2 ^ 64 - 1) % 2 ^ 64 = u / 2 ^ 16 - 1 := by omega
    rw [e] at g1 g2 g3
    exact ⟨_, _, rfl, (k'.on L1 (Nat.le_refl _)).now.symm.trans g0, g1, g2, g2 ▸ g3⟩
  · have a3 := b32 (f + 6)
    obtain ⟨g1, g2, g3⟩ := classC_ok hb (vq.at_ hb q41 6).now vo.now ((vf.at_ hb f41 5).add .lit (by omega)).now (vf.at_ hb f41 6).now vv.now a3 g
    have h : ¬ _ = 0 := h
    have h1 : ¬ _ = 1 := h1
    rw [k0] at h h1
    refine ⟨_, _, ?_, k'.now.symm.trans g0, g1, g2, g2 ▸ g3⟩
    split
    · next e => exact absurd e h
    · next e => exact absurd e h1
    · rfl

end

def ctorLinkP (x : Nat) (q o c c' : Exp) : Stmt :=
  need (L .bs c ≐ L .bs c' ⋏ usedC (at' c' 6)) ;; x ≔ at' c' 6 ;; domsP x (x + 1) (x + 2) (L .bs c') (at' c' 1) ;; need (&x ≐ at' c' 3) ;;
    forP x (L .bs c) (x + 1 ≔ L .bs (at' c 2 ⊞ &x) ;; x + 2 ≔ L .bs (at' c' 2 ⊞ &x) ;; sameFormP (x + 1) q o c c')

structure CtorLink (T : Nat → Option Tree) (b : Nat → Nat) (q c c' : Nat) : Prop where
  count : b c = b c'
  term : (T (b (c' + 6))).isSome
  whole : tmAt T (b (c' + 6)) = ((teleAt T b (b (c' + 1)) (b c')).map Prod.fst).foldr .pi (tmAt T (b (c' + 3)))
  forms : ∀ i < b c, FormLink T b q c c' (b (b (c + 2) + i)) (b (b (c' + 2) + i))

theorem ctorLinkP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {eq eo ec ec' : Exp} {q c c' : Nat} (vq : Val m x l eq q)
    (vo : Val m x l eo (b (q + 17))) (vc : Val m x l ec c) (vc' : Val m x l ec' c') (q41 : q < 2 ^ 41) (c41 : c < 2 ^ 41) (c41' : c' < 2 ^ 41) :
    Shows P m x (ctorLinkP x eq eo ec ec') l (CtorLink G.term b q c c') := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .need' fun ⟨g1, g2⟩ => ?_
  have g1 : _ = _ := g1
  rw [(vc.cell hb).now, (vc'.cell hb).now] at g1
  obtain ⟨u, hu⟩ := usedC_ok N hI (vc'.at_ hb c41' 6).now g2
  refine .set' (Nat.le_refl _) fun l1 L1 e1 => ?_
  have e1 := e1.trans (vc'.at_ hb c41' 6).now
  refine .doms N hI hb (Nat.le_refl _) (e1 ▸ hu) ((vc'.cell hb).on L1 (Nat.le_refl _)) ((vc'.at_ hb c41' 1).on L1 (Nat.le_refl _)) (b32 _) (b32 _) fun l2 t L2 h2 h3 => ?_
  have L2 := L1.trans L2
  refine .need' fun g3 => ?_
  have g3 : l2 x = _ := g3
  rw [((vc'.at_ hb c41' 3).on L2 (Nat.le_refl _)).now] at g3
  refine Shows.weaken (F := ∀ i < b c, FormLink G.term b q c c' (b (b (c + 2) + i)) (b (b (c' + 2) + i))) ?_ fun h => ⟨g1, by rw [hu]; rfl, by simp only [tmAt, hu, Option.getD_some, ← g3, h2, h3], h⟩
  have c32 := b32 c; have c2 := b32 (c + 2); have c2' := b32 (c' + 2)
  refine .all (Nat.le_refl _) ((vc.cell hb).on L2 (Nat.le_refl _)) (by omega) fun i hi l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => ?_
  have L3' := L2.trans L3
  have e4 := e4.trans (((((vc.at_ hb c41 2).on L3' (Nat.le_refl _)).up (Nat.le_succ _)).add (.loc e3 (by omega)) (by omega)).cell hb).now
  have L4' := L3'.trans (L4.mono (Nat.le_succ _))
  have e5 := e5.trans (((((vc'.at_ hb c41' 2).on L4' (Nat.le_refl _)).up (by omega : x ≤ x + 1 + 1)).add (.loc ((L4 x (by omega)).trans e3) (by omega)) (by omega)).cell hb).now
  have L5' := L4'.trans (L5.mono (by omega))
  have up : ∀ {e v}, Val m x l e v → Val m (x + 1 + 2) l5 e v := fun h => (h.on L5' (Nat.le_refl _)).up (by omega)
  exact .lower (sameFormP_ok (x := x + 1) hb (up vq) (up vo) (up vc) (up vc') ((L5 (x + 1) (by omega)).trans e4) e5 q41 c41 c41' (Nat.lt_trans (b32 _) (by decide))
    (Nat.lt_trans (b32 _) (by decide))) (by omega)

theorem puts_raw (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {eE en et ez : Exp} {E z np nt : Nat} (h0 : Val m x l eE E)
    (h1 : Val m x l ez z) (h2 : Val m x l en np) (h3 : Val m x l et nt) (hE : E < 2 ^ 32) (hz : z + np < 2 ^ 32) (ht : nt < 2 ^ 32) :
    Shows P m x (putsP x eE et ez en) l (∃ f, FrmAt m G E f ∧ f.raw = typesPut G.term b (z + np) nt) :=
  (putsP_ok N hI hb h0 h1 h2 h3 hE hz ht).weaken fun ⟨f, F, ⟨g, hw⟩, hk, hs, hm⟩ => ⟨f, F, raw_puts (T := G.term) (b := b) hw hk hs hm⟩

def RestAt (M : Mem) (n j : Nat) (u : Tree) : Prop := ∃ g, (treeOf M (gcAt M j 6)).cut n = some (g, u)

theorem rest_drop [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {s : Stmt} {F : Prop} {ec en : Exp} {c n : Nat} (vc : Val m x l ec c) (vn : Val m x l en n)
    (c41 : c < 2 ^ 41) (hn : n < 2 ^ 32) (W : CtorWf M (b (c + 12)))
    (h : ∀ l' u, Below x l l' → G.term (l' x) = some u → RestAt M n (b (c + 12)) u → Shows P m (x + 1) s l' F) :
    Shows P m x (dropP x (gcE (at' ec 12) 6) en ;; s) l F := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  exact .drop hI (Nat.le_refl _) (((vc.at_ hb c41 12).gc 6).now.trans (gc _ _)) (H.term hI.tabs W.type) vn hn fun l' u g L hu cut => h l' u L hu ⟨g, cut⟩

abbrev ctorCell (b : Nat → Nat) (p i : Nat) : Nat := b (p + 4) + 16 * i

def pairRowC (z k i t t' : Exp) : Cnd := i ≺ k ⋏ L .bs (z ⊞ .shl 3 i) ≐ t ⋏ at' (z ⊞ .shl 3 i) 1 ≐ t'

theorem pairRowC_ok (hb : ∀ i, rd m .bs i = b i) {R : Tree → Tree → Prop} {z k i t t' : Nat} {ez ek ei et et' : Exp} (h1 : ez.eval m l = z) (h2 : ek.eval m l = k) (h3 : ei.eval m l = i)
    (h4 : et.eval m l = t) (h5 : et'.eval m l = t') (z32 : z < 2 ^ 32) (k32 : k < 2 ^ 32) (h : (pairRowC ez ek ei et et').holds m l) (M : MapOk T b z R k)
    {u u' : Tree} (hu : T t = some u) (hu' : T t' = some u') : R u u' := by
  obtain ⟨g1, g2, g3⟩ := h
  have g1 : _ < _ := g1
  rw [h3, h2] at g1
  simp only [Cnd.holds, Exp.eval, h1, h3, h4, h5, hb] at g2 g3
  rw [show (z + i * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 = z + 8 * i by omega] at g2 g3
  rw [show (z + 8 * i + 1) % 2 ^ 64 = z + 8 * i + 1 by omega] at g3
  exact M i g1 u u' (by rw [rowAt, g2]; exact hu) (by rw [rowAt, g3]; exact hu')

def Unmarks (r : Name) (u' u : Tree) : Prop := u' = u ∨ Moves (some r) ([]) ([]) u' u

def rootAt (b : Nat → Nat) (k c' : Nat) : Nat := if k = 0 then b (c' + 6) else b (c' + 14)

def ctorRootP (c' w mt mk t : Exp) : Stmt :=
  .ite (mk ≐ #0) (need (rawC (at' c' 9) (at' c' 6) t w))
    (need (rawC (at' c' 9) (at' c' 14) t w ⋏ (at' c' 14 ≐ at' c' 6 ⋎ pairRowC mt mk (at' c' 15) (at' c' 14) (at' c' 6))))

def RootOk (T : Nat → Option Tree) (b : Nat → Nat) (r : Name) (k c' : Nat) (W : Nat → Tree) (v : Tree) : Prop :=
  (T (rootAt b k c')).isSome ∧ Unmarks r (tmAt T (rootAt b k c')) (tmAt T (b (c' + 6))) ∧ (tmAt T (rootAt b k c')).put W 0 = v

theorem ctorRootP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {ec' ew et ek e : Exp} {c' w t k v : Nat} {f : Frm} {r : Name} (vc' : Val m x l ec' c')
    (vw : Val m x l ew w) (F : FrmAt m G w f) (vt : Val m x l et t) (vk : Val m x l ek k) (c41' : c' < 2 ^ 41) (w32 : w < 2 ^ 32) (t32 : t < 2 ^ 32) (k32 : k < 2 ^ 32)
    (MT : MapOk G.term b t (Moves (some r) ([]) ([])) k) (hv : e.eval m l = v) (v32 : v < 2 ^ 32) (h6 : (G.term (b (c' + 6))).isSome) {u : Tree} (hu : G.term v = some u) :
    Shows P m x (ctorRootP ec' ew et ek e) l (RootOk G.term b r k c' f.raw u) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .ite (fun h => .need fun g => ?_) fun h => .need fun ⟨g, g'⟩ => ?_
  · have h : k = 0 := vk.now.symm.trans h
    obtain ⟨D, v', h1, h2, h3⟩ := rawC_ok N hI (vc'.at_ hb c41' 6).now hv vw.now (b32 _) v32 w32 F g
    cases hu.symm.trans h2
    rw [RootOk, rootAt, ite_eq_left h]
    exact ⟨h6, .inl rfl, by rw [tmAt, h1]; exact h3⟩
  · have h : k ≠ 0 := fun e => h (vk.now.trans e)
    obtain ⟨D, v', h1, h2, h3⟩ := rawC_ok N hI (vc'.at_ hb c41' 14).now hv vw.now (b32 _) v32 w32 F g
    cases hu.symm.trans h2
    obtain ⟨D', h4⟩ := Option.isSome_iff_exists.mp h6
    rw [RootOk, rootAt, ite_eq_right h, tmAt, h1, tmAt, h4]
    refine ⟨rfl, ?_, h3⟩
    rcases g' with g' | g'
    · have g' : _ = _ := g'
      rw [(vc'.at_ hb c41' 14).now, (vc'.at_ hb c41' 6).now] at g'
      rw [g'] at h1
      exact .inl (Option.some.inj (h1.symm.trans h4))
    · exact .inr (pairRowC_ok hb vt.now vk.now (vc'.at_ hb c41' 15).now (vc'.at_ hb c41' 14).now (vc'.at_ hb c41' 6).now t32 k32 g' MT h1 h4)

def ownLinkP (x : Nat) (q o w mt mk : Exp) : Stmt :=
  let p := &x; let p' := &(x + 1)
  need (L .bs p' ≐ L .bs p ⋏ at' p' 1 ≐ at' p 1 ⋏ at' p' 3 ≐ at' p 3) ;;
    forP (x + 2) (at' p 3) (x + 3 ≔ nth (at' p 4) (&(x + 2)) ;; x + 4 ≔ nth (at' p' 4) (&(x + 2)) ;; ctorLinkP (x + 5) q o (&(x + 3)) (&(x + 4)) ;;
      dropP (x + 5) (gcE (at' (&(x + 3)) 12) 6) (at' q 1) ;;
      .ite (mk ≐ #0) (ctorRootP (&(x + 4)) w mt mk (&(x + 5)))
        (need (usedC (at' (&(x + 4)) 7) ⋏ pairRowC mt mk (at' (&(x + 4)) 13) (at' (&(x + 4)) 7) (&(x + 5))) ;; ctorRootP (&(x + 4)) w mt mk (at' (&(x + 4)) 7)))

structure OwnLink (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (r : Name) (k q p p' : Nat) (W : Nat → Tree) : Prop where
  same : b p' = b p
  nums : b (p' + 1) = b (p + 1) ∧ b (p' + 3) = b (p + 3)
  ctors : ∀ i < b (p + 3), CtorLink T b q (ctorCell b p i) (ctorCell b p' i) ∧
    ∃ u v, RestAt M (b (q + 1)) (b (ctorCell b p i + 12)) u ∧ RootOk T b r k (ctorCell b p' i) W v ∧ Unmarks r v u

theorem ownLinkP_ok (N : Naming) [CmpHost N B] [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {eq eo ew et ek : Exp} {q p p' w t k : Nat} {f : Frm} {r : Name}
    (vq : Val m (x + 2) l eq q) (vo : Val m (x + 2) l eo (b (q + 17))) (vw : Val m (x + 2) l ew w) (w32 : w < 2 ^ 32) (F : FrmAt m G w f) (vt : Val m (x + 2) l et t)
    (vk : Val m (x + 2) l ek k) (t32 : t < 2 ^ 32) (k32 : k < 2 ^ 32) (MT : MapOk G.term b t (Moves (some r) ([]) ([])) k) (hp : l x = p) (hp' : l (x + 1) = p')
    (q32 : q < 2 ^ 32) (p41 : p < 2 ^ 40) (p41' : p' < 2 ^ 40) (W : ∀ i < b (p + 3), CtorWf M (b (ctorCell b p i + 12))) :
    Shows P m (x + 2) (ownLinkP x eq eo ew et ek) l (OwnLink G.term b M r k q p p' f.raw) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have vp : Val m (x + 2) l (&x) p := .loc hp (by omega)
  have vp' : Val m (x + 2) l (&(x + 1)) p' := .loc hp' (by omega)
  refine .need' fun ⟨g1, g2, g3⟩ => ?_
  have g1 : _ = _ := g1
  have g2 : _ = _ := g2
  have g3 : _ = _ := g3
  rw [(vp.cell hb).now, (vp'.cell hb).now] at g1
  rw [(vp.at_ hb (by omega) 1).now, (vp'.at_ hb (by omega) 1).now] at g2
  rw [(vp.at_ hb (by omega) 3).now, (vp'.at_ hb (by omega) 3).now] at g3
  refine Shows.weaken (F := ∀ i < b (p + 3), CtorLink G.term b q (ctorCell b p i) (ctorCell b p' i) ∧
    ∃ u v, RestAt M (b (q + 1)) (b (ctorCell b p i + 12)) u ∧ RootOk G.term b r k (ctorCell b p' i) f.raw v ∧ Unmarks r v u) ?_ fun h => ⟨g1, ⟨g2, g3⟩, h⟩
  have c1 := b32 (p + 3); have c2 := b32 (p + 4); have c3 := b32 (p' + 4)
  refine .all (Nat.le_refl _) (vp.at_ hb (by omega) 3) (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => ?_
  have e2 := e2.trans ((((vp.at_ hb (by omega) 4).on L1 (Nat.le_refl _)).up (Nat.le_succ _)).nth (.loc e1 (by omega)) c2 (by omega)).now
  have L2' := L1.trans (L2.mono (Nat.le_succ _))
  have e3 := e3.trans ((((vp'.at_ hb (by omega) 4).on L2' (Nat.le_refl _)).up (by omega : x + 2 ≤ x + 2 + 1 + 1)).nth (.loc ((L2 (x + 2) (by omega)).trans e1) (by omega)) c3 (by omega)).now
  have L3' := L2'.trans (L3.mono (by omega))
  have e2 := (L3 (x + 3) (by omega)).trans e2
  have up : ∀ {e v}, Val m (x + 2) l e v → Val m (x + 5) l3 e v := fun h => (h.on L3' (Nat.le_refl _)).up (by omega)
  have vc : Val m (x + 5) l3 (&(x + 3)) (ctorCell b p i) := .loc e2 (by omega)
  have vc' : Val m (x + 5) l3 (&(x + 4)) (ctorCell b p' i) := .loc e3 (by omega)
  have a1 : ctorCell b p i < 2 ^ 41 := by unfold ctorCell; omega
  have a2 : ctorCell b p' i < 2 ^ 41 := by unfold ctorCell; omega
  refine .lower (.both (ctorLinkP_ok N hI hb (up vq) (up vo) vc vc' (by omega) a1 a2) fun l4 L4 K => ?_) (by omega)
  refine rest_drop hI hb (vc.on L4 (Nat.le_refl _)) (((up vq).at_ hb (by omega) 1).on L4 (Nat.le_refl _)) a1 (b32 _) (W i hi) fun l5 u L5 hu hr => ?_
  have L5 := L4.trans L5
  have on : ∀ {e v}, Val m (x + 5) l3 e v → Val m (x + 5) l5 e v := fun h => h.on L5 (Nat.le_refl _)
  refine .ite (fun _ => ?_) fun _ => .need' fun ⟨g1, g2⟩ => ?_
  · exact (ctorRootP_ok N hI hb ((on vc').up (Nat.le_succ _)) ((on (up vw)).up (Nat.le_succ _)) F ((on (up vt)).up (Nat.le_succ _)) ((on (up vk)).up (Nat.le_succ _)) a2 w32 t32 k32 MT (show (&(x + 5) : Exp).eval m l5 = _ from rfl)
      (Nat.lt_trans (hI.terms _ _ hu).id (by decide)) K.term hu).weaken fun h => ⟨u, u, hr, h, .inl rfl⟩
  · have e7 := ((on vc').at_ hb a2 7).now
    obtain ⟨v, hv⟩ := usedC_ok N hI e7 g1
    have := pairRowC_ok hb (on (up vt)).now (on (up vk)).now ((on vc').at_ hb a2 13).now e7 rfl t32 k32 g2 MT hv hu
    exact (ctorRootP_ok N hI hb ((on vc').up (Nat.le_succ _)) ((on (up vw)).up (Nat.le_succ _)) F ((on (up vt)).up (Nat.le_succ _)) ((on (up vk)).up (Nat.le_succ _)) a2 w32 t32 k32 MT e7
      (b32 _) K.term hv).weaken fun h => ⟨u, v, hr, h, .inr this⟩

def contLinkP (x : Nat) (q o w j y v z' mt mk : Exp) : Stmt :=
  let p := &x; let p' := &(x + 1); let z := x + 2
  need (at' p' 1 ≐ at' p 1 ⋏ at' p' 3 ≐ at' p 3) ;;
    z ≔ v ;; need (usedC (&z)) ;; unappP z (z + 1) (z + 2) (at' j 1) (L .bs y) ;; need (&z ≐ at' p 13) ;;
    need (rawC (at' p' 9) (L .bs p) (L .bs p') z') ;;
    forP z (at' p 3) (x + 3 ≔ nth (at' p 4) (&z) ;; x + 4 ≔ nth (at' p' 4) (&z) ;; ctorLinkP (x + 5) q o (&(x + 3)) (&(x + 4)) ;;
      dropP (x + 5) (gcE (at' (&(x + 3)) 12) 6) (at' j 1) ;; need (pairRowC (at' y 9) (at' y 10) (at' (&(x + 4)) 13) (&(x + 5)) (at' (&(x + 4)) 12) ⋏
        rawC (at' (&(x + 4)) 10) (at' (&(x + 4)) 12) (at' (&(x + 4)) 7) (at' y 4)) ;; ctorRootP (&(x + 4)) w mt mk (at' (&(x + 4)) 7))

structure ContLink (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (r : Name) (k q np a p p' v : Nat) (qs : List Name) (ls : List RawLevel) (W Z A' : Nat → Tree) : Prop where
  nums : b (p' + 1) = b (p + 1) ∧ b (p' + 3) = b (p + 3)
  head : ∃ c, T (b (p + 13)) = some c ∧ tmAt T v = c.apps ((List.range np).map fun i => tmAt T (b (a + i)))
  type : tmAt T (b p') = (tmAt T (b p)).put Z 0
  ctors : ∀ i < b (p + 3), CtorLink T b q (ctorCell b p i) (ctorCell b p' i) ∧
    ∃ u, RestAt M np (b (ctorCell b p i + 12)) u ∧ RootOk T b r k (ctorCell b p' i) W ((u.putL qs ls).put A' 0)

theorem contLinkP_ok (N : Naming) [CmpHost N B] [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {eq eo ew ej ey ev ez et ek : Exp}
    {q J p p' w Y v z t k : Nat} {r : Name} {fw f f' : Frm} {qs : List Name} {ls : List RawLevel} (vq : Val m (x + 2) l eq q) (vo : Val m (x + 2) l eo (b (q + 17))) (vw : Val m (x + 2) l ew w)
    (w32 : w < 2 ^ 32) (Fw : FrmAt m G w fw) (vj : Val m (x + 2) l ej J) (vy : Val m (x + 2) l ey Y) (vv : Val m (x + 2) l ev v)
    (vz : Val m (x + 2) l ez z) (z32 : z < 2 ^ 32) (F : FrmAt m G z f) (F' : FrmAt m G (b (Y + 4)) f') (hp : l x = p) (hp' : l (x + 1) = p') (q32 : q < 2 ^ 32) (J41 : J < 2 ^ 41) (Y41 : Y < 2 ^ 41) (p41 : p < 2 ^ 40) (p41' : p' < 2 ^ 40)
    (W : ∀ i < b (p + 3), CtorWf M (b (ctorCell b p i + 12))) (vt : Val m (x + 2) l et t) (vk : Val m (x + 2) l ek k) (t32 : t < 2 ^ 32) (k32 : k < 2 ^ 32)
    (MM : MapOk G.term b t (Moves (some r) ([]) ([])) k) : Shows P m (x + 2) (contLinkP x eq eo ew ej ey ev ez et ek) l
      (MapOk G.term b (b (Y + 9)) (Moves none qs ls) (b (Y + 10)) → ContLink G.term b M r k q (b (J + 1)) (b Y) p p' v qs ls fw.raw f.raw f'.raw) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have vp : Val m (x + 2) l (&x) p := .loc hp (by omega)
  have vp' : Val m (x + 2) l (&(x + 1)) p' := .loc hp' (by omega)
  refine .need' fun ⟨g2, g3⟩ => ?_
  have g2 : _ = _ := g2
  have g3 : _ = _ := g3
  rw [(vp.at_ hb (by omega) 1).now, (vp'.at_ hb (by omega) 1).now] at g2
  rw [(vp.at_ hb (by omega) 3).now, (vp'.at_ hb (by omega) 3).now] at g3
  refine .set' (Nat.le_refl _) fun l1 L1 e1 => .need' fun g4 => ?_
  have e1 := e1.trans vv.now
  obtain ⟨X, hX⟩ := usedC_ok N hI (show (&(x + 2)).eval m l1 = v from e1) g4
  refine .head hI hb (Nat.le_refl _) (e1 ▸ hX) ((vj.at_ hb J41 1).on L1 (Nat.le_refl _)) ((vy.cell hb).on L1 (Nat.le_refl _)) (b32 _) (b32 _) fun l2 c L2 h4 h5 => .need' fun g6 => ?_
  have L2 := L1.trans L2
  have g6 : l2 (x + 2) = _ := g6
  rw [((vp.at_ hb (by omega) 13).on L2 (Nat.le_refl _)).now] at g6
  refine .need' fun g8 => ?_
  obtain ⟨R, A, h7, h8, h9⟩ := rawC_ok N hI ((vp.cell hb).on L2 (Nat.le_refl _)).now ((vp'.cell hb).on L2 (Nat.le_refl _)).now (vz.on L2 (Nat.le_refl _)).now
    (b32 _) (b32 _) z32 F g8
  have ty : tmAt G.term (b p') = (tmAt G.term (b p)).put f.raw 0 := by rw [tmAt, tmAt, h7, h8, Option.getD_some, Option.getD_some, h9]
  refine Shows.weaken (F := ∀ i < b (p + 3), MapOk G.term b (b (Y + 9)) (Moves none qs ls) (b (Y + 10)) → CtorLink G.term b q (ctorCell b p i) (ctorCell b p' i) ∧
      ∃ u, RestAt M (b (J + 1)) (b (ctorCell b p i + 12)) u ∧ RootOk G.term b r k (ctorCell b p' i) fw.raw ((u.putL qs ls).put f'.raw 0)) ?_
    fun h MT => ⟨⟨g2, g3⟩, ⟨c, g6 ▸ h4, by rw [tmAt, hX, Option.getD_some, h5]⟩, ty, fun i hi => h i hi MT⟩
  have c1 := b32 (p + 3); have c2 := b32 (p + 4); have c3 := b32 (p' + 4)
  refine .all (Nat.le_refl _) ((vp.at_ hb (by omega) 3).on L2 (Nat.le_refl _)) (by omega) fun i hi l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => ?_
  have L4' := L2.trans L4
  have e5 := e5.trans ((((vp.at_ hb (by omega) 4).on L4' (Nat.le_refl _)).up (Nat.le_succ _)).nth (.loc e4 (by omega)) c2 (by omega)).now
  have L5' := L4'.trans (L5.mono (Nat.le_succ _))
  have e6 := e6.trans ((((vp'.at_ hb (by omega) 4).on L5' (Nat.le_refl _)).up (by omega : x + 2 ≤ x + 2 + 1 + 1)).nth (.loc ((L5 (x + 2) (by omega)).trans e4) (by omega)) c3 (by omega)).now
  have L6' := L5'.trans (L6.mono (by omega))
  have e5 := (L6 (x + 3) (by omega)).trans e5
  have up : ∀ {e v}, Val m (x + 2) l e v → Val m (x + 5) l6 e v := fun h => (h.on L6' (Nat.le_refl _)).up (by omega)
  have vc : Val m (x + 5) l6 (&(x + 3)) (ctorCell b p i) := .loc e5 (by omega)
  have vc' : Val m (x + 5) l6 (&(x + 4)) (ctorCell b p' i) := .loc e6 (by omega)
  have a1 : ctorCell b p i < 2 ^ 41 := by unfold ctorCell; omega
  have a2 : ctorCell b p' i < 2 ^ 41 := by unfold ctorCell; omega
  refine .lower ((Shows.both (F' := MapOk G.term b (b (Y + 9)) (Moves none qs ls) (b (Y + 10)) → ∃ u, RestAt M (b (J + 1)) (b (ctorCell b p i + 12)) u ∧
    RootOk G.term b r k (ctorCell b p' i) fw.raw ((u.putL qs ls).put f'.raw 0)) (ctorLinkP_ok N hI hb (up vq) (up vo) vc vc' (by omega) a1 a2) fun l7 L7 K => ?_).weaken
      fun h MT => ⟨h.1, h.2 MT⟩) (by omega)
  refine rest_drop hI hb (vc.on L7 (Nat.le_refl _)) (((up vj).at_ hb J41 1).on L7 (Nat.le_refl _)) a1 (b32 _) (W i hi) fun l8 u L8 hu hr => .need' fun ⟨k1, k2⟩ => ?_
  have L8 := L7.trans L8
  have on : ∀ {e v}, Val m (x + 5) l6 e v → e.eval m l8 = v := fun h => (h.on L8 (Nat.le_refl _)).now
  have on' : ∀ {e v}, Val m (x + 5) l6 e v → Val m (x + 5 + 1) l8 e v := fun h => (h.on L8 (Nat.le_refl _)).up (Nat.le_succ _)
  obtain ⟨R', v', q1, q2, q3⟩ := rawC_ok N hI (on (vc'.at_ hb a2 12)) (on (vc'.at_ hb a2 7)) (on ((up vy).at_ hb Y41 4)) (b32 _) (b32 _) (b32 _) F' k2
  refine (ctorRootP_ok N hI hb (on' vc') (on' (up vw)) Fw (on' (up vt)) (on' (up vk)) a2 w32 t32 k32 MM (on (vc'.at_ hb a2 7)) (b32 _) K.term q2).weaken fun h MT => ⟨u, hr, ?_⟩
  have := pairRowC_ok hb (on ((up vy).at_ hb Y41 9)) (on ((up vy).at_ hb Y41 10)) rfl rfl (on (vc'.at_ hb a2 12)) (b32 _) (b32 _) k1 MT hu q1
  rw [← q3, this.1] at h
  exact h

end Soulgem.R.Blk
