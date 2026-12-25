module

public import Soulgem.Checker.Blocks.RecFrame
public import Soulgem.Theory.Blocks.MinorOpen
public import Soulgem.Theory.Blocks.Conds

@[expose] public section

namespace Soulgem

open Metalean

variable {A : Name → Nat → Prop} {ps : List Name}

theorem Tree.levelsIn_of_apps : ∀ {as : List Tree} {g : Tree}, (g.apps as).levelsIn ps → g.levelsIn ps ∧ ∀ a ∈ as, a.levelsIn ps
  | [], _, h => ⟨h, nofun⟩
  | a :: as, g, h => by
    obtain ⟨h1, h2⟩ := levelsIn_of_apps (g := .app g a) h
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨h3, List.forall_mem_cons.mpr ⟨h4, h2⟩⟩

theorem Tree.put_up (s : Nat) (t : Tree) (d : Nat) : t.put (fun i => .bvar (i + s)) d = t.lift s d := by
  induction t generalizing d with
  | bvar i =>
    simp only [put, lift]
    split
    · rfl
    · simp only [Nat.not_lt_zero, ite_false]; congr 1; omega
  | atom | sort | const | lit => rfl
  | _ => simp only [put, lift, *]

namespace DSkel

variable {S : DSkel} {Φ : Table} {b : RawBlock} {ls : List RawLevel} {u : RawLevel}

theorem groupAt_levels (D D' g : Nat) : (S.groupAt Φ b ls D g).levels = (S.groupAt Φ b ls D' g).levels ∧
    (S.groupAt Φ b ls D g).block = (S.groupAt Φ b ls D' g).block := by
  cases g with
  | zero => exact ⟨rfl, rfl⟩
  | succ g => simp only [groupAt]; split <;> exact ⟨rfl, rfl⟩

theorem classAt_lift (h : S.InstsOK Φ b) {D : Nat} (hD : S.np ≤ D) (k : Nat × Nat) (is : List Tree) :
    S.classAt Φ b ls D k is = ((S.classAt Φ b ls S.np k ([])).lift (D - S.np) 0).apps is := by
  have e := S.groupAt_lift (Φ := Φ) (b := b) (ls := ls) h (Nat.le_refl _) (D - S.np) k.1
  rw [Nat.add_sub_cancel' hD] at e
  rw [classAt, classAt]
  dsimp only
  rw [List.append_nil, Tree.lift_apps, ← e, Tree.apps_concat, (groupAt_levels (Φ := Φ) (b := b) (ls := ls) D S.np k.1).1]
  rfl

theorem before_meets {c : Tree → Tree → Tree} (hc : IsBinder c) {TB : List Tree} {g t : Tree}
    (hl : TB.length = S.nbefore Φ b)
    (hp : ∀ {g t}, Written A ps g t →
      Written A ps (((b.types.getD 0 default).type.instL (b.types.getD 0 default).params ls).atEnd c S.np fun _ => g) (R.Blk.chain c (TB.take S.np) t))
    (hm : ∀ (j : Nat) k a, (S.classes Φ b)[j]? = some k → TB[S.np + j]? = some a → Written A ps (S.motiveAt Φ b ls u j k) a)
    (hn : ∀ (m : Nat) k i a, (S.minors Φ b)[m]? = some (k, i) → TB[S.np + (S.classes Φ b).length + m]? = some a →
      Written A ps (S.minorAt Φ b ls m k i) a)
    (h : Written A ps g t) : Written A ps (S.before Φ b ls u c g) (R.Blk.chain c TB t) := by
  have e : TB = TB.take S.np ++ ((TB.drop S.np).take (S.classes Φ b).length ++ (TB.drop S.np).drop (S.classes Φ b).length) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [nbefore] at hl
  rw [e, R.Blk.chain, List.foldr_append, List.foldr_append]
  refine hp (Written.foldr hc (Written.foldr hc h ?_ ?_) ?_ ?_)
  · simp only [List.length_map, List.length_zipIdx, List.length_drop]; omega
  · intro m a a' h1 h2
    rw [List.getElem?_map, List.getElem?_zipIdx] at h1
    obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨⟨k, i⟩, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
    rw [List.getElem?_drop, List.getElem?_drop] at h2
    rw [Nat.zero_add]
    exact hn m k i a' h4 (by rw [Nat.add_assoc]; exact h2)
  · simp only [List.length_map, List.length_zipIdx, List.length_take, List.length_drop]; omega
  · intro j a a' h1 h2
    rw [List.getElem?_map, List.getElem?_zipIdx] at h1
    obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨k, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
    have hj := (List.getElem?_eq_some_iff.mp h4).1
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at h2
    rw [Nat.zero_add]
    exact hm j k a' h4 h2

end DSkel

namespace R.Blk

variable {Φ : Table} {m : Mem} {G : Ghost} {ps qs : List Name} {vs : List RawLevel} {W : Nat → Tree} {e n d : Nat} {g r : Tree} {ds ds' : List Tree}

def Gives (Φ : Table) (m : Mem) (G : Ghost) (ps : List Name) (e : Nat) (qs : List Name) (vs : List RawLevel) (n : Nat) (W : Nat → Tree) : Prop :=
  ∃ f, FrmAt m G e f ∧ f.Turns (Ann Φ) ps qs vs n W

def FitIn (qs : List Name) (n : Nat) (g : Tree) : Prop := g.levelsIn qs ∧ ∀ i, g.reads i → i < n

theorem FitIn.apps {as : List Tree} (h : FitIn qs n (g.apps as)) : FitIn qs n g ∧ ∀ a ∈ as, FitIn qs n a :=
  have ⟨h1, h2⟩ := Tree.levelsIn_of_apps h.1
  ⟨⟨h1, fun i hi => h.2 i (Tree.mem_reads_apps as g (.inl hi))⟩, fun a ha => ⟨h2 a ha, fun i hi => h.2 i (Tree.mem_reads_apps as g (.inr ⟨a, ha, hi⟩))⟩⟩

theorem FitIn.chain (h : FitIn qs n (chain .pi ds r)) : FitIn qs (n + ds.length) r := ⟨(Tree.levelsIn_chain (.inl rfl) h.1).2, (Tree.reads_chain (.inl rfl) h.2).2⟩

namespace Gives

variable {t : Tree} (h : Gives Φ m G ps e qs vs n W)
include h

theorem row (hg : FitIn qs (n + d) g) (r : RowIs Φ m G e d g t) : Written (Ann Φ) ps ((g.instL qs vs).put W d) t := by
  obtain ⟨f, F, T⟩ := h
  obtain ⟨f', F', r⟩ := r
  cases F'.inj F
  exact T r hg.1 hg.2

theorem rows {as as' : List Tree} (hg : ∀ a ∈ as, FitIn qs (n + d) a) (r : List.Forall₂ (RowIs Φ m G e d) as as') :
    List.Forall₂ (Written (Ann Φ) ps) (as.map fun a => (a.instL qs vs).put W d) as' := by
  induction r with
  | nil => exact .nil
  | cons r _ ih => exact .cons (h.row (hg _ List.mem_cons_self) r) (ih fun a ha => hg a (List.mem_cons_of_mem _ ha))

theorem tele {c : Tree → Tree → Tree} {q : Tree → Tree} (hg : FitIn qs n (chain .pi ds r)) (hr : Rows2 Φ m G e ds ds') (hn : ds.length = ds'.length)
    (hc : IsBinder c) (he : Written (Ann Φ) ps (q ((r.instL qs vs).put W ds.length)) t) :
    Written (Ann Φ) ps ((((chain .pi ds r).instL qs vs).put W 0).atEnd c ds.length q) (chain c ds' t) := by
  obtain ⟨f, F, T⟩ := h
  exact hr.tele hc F T hg.1 hg.2 hn he

end Gives

theorem _root_.Soulgem.Written.apps₂ {as as' : List Tree} {g t : Tree} (h : Written (Ann Φ) ps g t) (ha : List.Forall₂ (Written (Ann Φ) ps) as as') :
    Written (Ann Φ) ps (g.apps as) (t.apps as') := by
  induction ha generalizing g t with
  | nil => exact h
  | cons h1 _ ih => exact ih (h.app h1)

theorem _root_.Soulgem.Written.vars {g t : Tree} (h : Written (Ann Φ) ps g t) (a n : Nat) : Written (Ann Φ) ps (g.apps (downTo a n)) (t.apps (downTo a n)) :=
  h.apps_same fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

variable {N : Naming} {S : DSkel} {b : RawBlock} {w : Tree} {D s cv : Nat} {f : Frm}

theorem FrameIs.up (h : FrameIs N Φ m G e w 0 s 0 0 ps f) (hN : ∀ {us}, N.own ps us → Whole ps us) (hw : w.levelsIn ps) (hs : qs ⊆ ps) (n : Nat) :
    Gives Φ m G ps e qs (selfLevels qs) n fun i => .bvar (i + s) :=
  ⟨f, h.at_, h.turns_own hN hs hw fun f' _ hk h' hv i _ => (raw_up hk hv).trans (by rw [h'])⟩

theorem up_eq (g : Tree) (d : Nat) : (g.instL ps (selfLevels ps)).put (fun i => .bvar (i + s)) d = g.lift s d := by rw [Tree.instL_self, Tree.put_up]

theorem Gives.lift {t : Tree} (h : Gives Φ m G ps e qs (selfLevels qs) n fun i => .bvar (i + s)) (hg : FitIn qs n g) (r : RowIs Φ m G e 0 g t) :
    Written (Ann Φ) ps (g.lift s 0) t := up_eq (ps := qs) g 0 ▸ h.row (d := 0) hg r

section
variable {X₀ : Tree} {gr : Nat} {a : Name} {T : Tree}

theorem FrameIs.rest (h : FrameIs N Φ m G e (X₀.apps (S.groupAt Φ b (selfLevels b.params) S.np gr).params)
      (S.groupAt Φ b (selfLevels b.params) S.np gr).params.length (D - S.np) 0 cv ps f)
    (hN : ∀ {us}, N.own ps us → Whole ps us) (hS : S.InstsOK Φ b) (hD : S.np ≤ D) (hc : cv ≠ 0)
    (h1 : G.term cv = some (.const a (S.groupAt Φ b (selfLevels b.params) D gr).levels)) (h2 : Φ.typeOf a = some (qs, T))
    (hl : ∀ u ∈ (S.groupAt Φ b (selfLevels b.params) D gr).levels, u.levelsIn ps)
    (hw : (X₀.apps (S.groupAt Φ b (selfLevels b.params) S.np gr).params).levelsIn ps) :
    Gives Φ m G ps e qs (S.groupAt Φ b (selfLevels b.params) D gr).levels (S.groupAt Φ b (selfLevels b.params) D gr).params.length
      (argsAt (S.groupAt Φ b (selfLevels b.params) D gr).params) := by
  have e1 := S.groupAt_lift (Φ := Φ) (b := b) (ls := selfLevels b.params) hS (Nat.le_refl _) (D - S.np) gr
  rw [Nat.add_sub_cancel' hD] at e1
  refine ⟨f, h.at_, h.turns_const hN hc h1 h2 hl hw fun f' hw' hk hs hv i hi => ?_⟩
  rw [e1, List.length_map] at hi
  rw [raw_args hw' hk hv hi, hs, e1]

theorem raw_apps_cut {f : Frm} {X : Tree} {P : List Tree} (hw : f.w = X.apps P) (hk : f.k = P.length) {i : Nat} (hi : i < P.length) :
    f.raw (f.cut + i) = argsAt (P.map (·.lift f.sh 0)) i := by
  have h1 : P.reverse[i]? = some (P.reverse[i]'(by simpa using hi)) := List.getElem?_eq_getElem _
  rw [argsAt_lift _ hi]
  simp only [Frm.raw, Frm.place, show ¬ f.cut + i < f.cut by omega, ite_false, Nat.add_sub_cancel_left, hk, hw, ite_eq_left hi]
  rw [Tree.argR_apps _ _ h1, argsAt, h1]; rfl

theorem FrameIs.target {nf h' : Nat} (h : FrameIs N Φ m G e (X₀.apps (S.groupAt Φ b (selfLevels b.params) S.np gr).params)
      (S.groupAt Φ b (selfLevels b.params) S.np gr).params.length (D - S.np + (nf + h')) (nf * 2 ^ 16 + h') cv ps f)
    (hh : h' < 2 ^ 16) (hN : ∀ {us}, N.own ps us → Whole ps us) (hS : S.InstsOK Φ b) (hD : S.np ≤ D) (hc : cv ≠ 0)
    (h1 : G.term cv = some (.const a (S.groupAt Φ b (selfLevels b.params) D gr).levels)) (h2 : Φ.typeOf a = some (qs, T))
    (hl : ∀ u ∈ (S.groupAt Φ b (selfLevels b.params) D gr).levels, u.levelsIn ps)
    (hw : (X₀.apps (S.groupAt Φ b (selfLevels b.params) S.np gr).params).levelsIn ps) :
    Gives Φ m G ps e qs (S.groupAt Φ b (selfLevels b.params) D gr).levels ((S.groupAt Φ b (selfLevels b.params) D gr).params.length + nf)
      fun i => if i < nf then .bvar (i + h') else (argsAt (S.groupAt Φ b (selfLevels b.params) D gr).params (i - nf)).lift (nf + h') 0 := by
  have e1 := S.groupAt_lift (Φ := Φ) (b := b) (ls := selfLevels b.params) hS (Nat.le_refl _) (D - S.np) gr
  rw [Nat.add_sub_cancel' hD] at e1
  refine ⟨f, h.at_, h.turns_const hN hc h1 h2 hl hw fun f' hw' hk hs hv i hi => ?_⟩
  rw [e1, List.length_map] at hi
  have c1 : f'.cut = nf := by rw [Frm.cut, hv]; omega
  have c2 : f'.gap = h' := by rw [Frm.gap, hv]; omega
  split
  · rename_i h3; rw [Frm.raw, Frm.place, c1, c2, ite_eq_left h3]
  · rename_i h3
    have h4 : i - nf < (S.groupAt Φ b (selfLevels b.params) S.np gr).params.length := by omega
    have e2 := raw_apps_cut hw' hk h4
    rw [c1, show nf + (i - nf) = i by omega] at e2
    rw [e2, e1, argsAt_lift _ h4, argsAt_lift _ h4, Tree.lift_lift, hs]

end

theorem FrameIs.form {i a gr : Nat} (h : FrameIs N Φ m G e w 0 s (i * 2 ^ 16 + (D - (a + i))) 0 ps f)
    (hN : ∀ {us}, N.own ps us → Whole ps us) (hw : w.levelsIn ps) (hp : b.params ⊆ ps) (hD : a + i ≤ D) (h16 : D - (a + i) < 2 ^ 16) (hn : S.np ≤ D)
    (hs : s + S.ntypes Φ b gr = D - S.np) (n : Nat) :
    ∃ W, Gives Φ m G ps e b.params (selfLevels b.params) n W ∧ ∀ {d : Nat} {t : Tree}, (∀ j, t.reads (d + j) → FormReads S (S.ntypes Φ b gr) i j) →
      (t.instL b.params (selfLevels b.params)).put (S.formVar Φ b D a gr i) d = (t.instL b.params (selfLevels b.params)).put W d := by
  refine ⟨f.raw, ⟨f, h.at_, h.turns_own hN hp hw fun f' h1 h2 h3 h4 j _ => ?_⟩, fun {d t} ht => Tree.put_congr fun j hj => ?_⟩
  · simp only [Frm.raw, Frm.place, Frm.cut, Frm.gap, h1, h2, h3, h4, h.w, h.k, h.sh, h.mv]
  · have h5 := ht j (Nat.add_comm d j ▸ Tree.reads_instL'.mp hj)
    refine DSkel.formVar_eq h.k ?_ ?_ hD ?_ hn ?_
    · rw [Frm.cut, h.mv]; omega
    · rw [Frm.gap, h.mv]; omega
    · rw [h.sh, Nat.add_assoc]; exact hs
    · simp only [FormReads, DSkel.ntypes] at h5; omega

section
variable {ls : List RawLevel} {u : RawLevel} {k : Nat × Nat} {j : Nat} {h : Tree}

theorem class_meets (hS : S.InstsOK Φ b) (hD : S.np ≤ D) (hh : Written (Ann Φ) ps ((S.classAt Φ b ls S.np k ([])).lift (D + n - S.np) 0) h) :
    Written (Ann Φ) ps (S.classAt Φ b ls (D + n) k (varsAt (D + n) D n)) (h.apps (downTo 0 n)) := by
  rw [S.classAt_lift hS (by omega), ← downTo_varsAt (by omega), Nat.sub_self]
  exact hh.vars ..

theorem motive_meets (hS : S.InstsOK Φ b) (hu : (Tree.sort u).levelsIn ps) (F : Gives Φ m G ps e qs vs n W) (hg : FitIn qs n (chain .pi ds r))
    (hX : S.typeIn Φ b ls (S.np + j) k (S.typeAt Φ b k) = ((chain .pi ds r).instL qs vs).put W 0) (hr : Rows2 Φ m G e ds ds') (hn : ds.length = ds'.length)
    (hi : ds.length = (S.typeAt Φ b k).nindices) (hh : Written (Ann Φ) ps ((S.classAt Φ b ls S.np k ([])).lift (S.np + j + ds.length - S.np) 0) h) :
    Written (Ann Φ) ps (S.motiveAt Φ b ls u j k) (chain .pi ds' (.pi (h.apps (downTo 0 ds.length)) (.sort u))) := by
  rw [DSkel.motiveAt]
  dsimp only
  rw [← hi, hX]
  exact F.tele hg hr hn (.inl rfl) (.bnd (.inl rfl) (class_meets hS (Nat.le_add_right ..) hh) (.refl hu))

theorem end_meets (hS : S.InstsOK Φ b) (hD : S.np ≤ S.nbefore Φ b) {TB : List Tree} (F : Gives Φ m G ps e qs vs n W) (hg : FitIn qs n (chain .pi ds r))
    (hX : S.typeIn Φ b ls (S.nbefore Φ b) k (S.typeAt Φ b k) = ((chain .pi ds r).instL qs vs).put W 0) (hr : Rows2 Φ m G e ds ds') (hn : ds.length = ds'.length)
    (hi : ds.length = (S.typeAt Φ b k).nindices) (hh : Written (Ann Φ) ps ((S.classAt Φ b ls S.np k ([])).lift (S.nbefore Φ b + ds.length - S.np) 0) h)
    (hB : ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps (S.before Φ b ls u .pi g) (R.Blk.chain .pi TB t)) :
    Written (Ann Φ) ps (S.recType Φ b ls u k) (R.Blk.chain .pi TB (R.Blk.chain .pi ds' (.pi (h.apps (downTo 0 ds.length))
      (.app ((S.motiveVar Φ b (S.nbefore Φ b + ds.length + 1) k).apps (downTo 1 ds.length)) (.bvar 0))))) := by
  rw [DSkel.recType]
  dsimp only
  rw [← hi, hX]
  refine hB (F.tele hg hr hn (.inl rfl) (.bnd (.inl rfl) (class_meets hS hD hh) ?_))
  rw [← downTo_varsAt (D := S.nbefore Φ b + ds.length + 1) (a := S.nbefore Φ b) (n := ds.length) (by omega),
    show S.nbefore Φ b + ds.length + 1 - (S.nbefore Φ b + ds.length) = 1 by omega]
  exact .app (.vars (.refl rfl) ..) (.refl rfl)

end

section
variable {ls : List RawLevel} {u : RawLevel} {k : Nat × Nat} {a gr i : Nat} {c : Tree → Tree → Tree}

theorem hyp_meets (hc : IsBinder c) {H : Nat → Nat × Nat → List Tree → Tree → Tree} {Hd : Nat → Tree} {k' : Nat × Nat}
    (hH : ∀ D is x, H D k' is x = .app ((Hd D).apps is) x) {As Bs is is' : List Tree} (F : Gives Φ m G ps e b.params ls n W)
    (hW : ∀ {d : Nat} {t : Tree}, (∀ j, t.reads (d + j) → FormReads S (S.ntypes Φ b gr) i j) →
      (t.instL b.params ls).put (S.formVar Φ b D a gr i) d = (t.instL b.params ls).put W d)
    (hR : (As.foldr DForm.pi (.recur k' is)).ReadsIn (FormReads S (S.ntypes Φ b gr) i) 0) (hA : ∀ (j : Nat) A, As[j]? = some A → FitIn b.params (n + j) A)
    (hI : ∀ x ∈ is, FitIn b.params (n + As.length) x) (rA : Rows2 Φ m G e As Bs) (hn : As.length = Bs.length) (rI : List.Forall₂ (RowIs Φ m G e As.length) is is')
    {hd : Tree} (hh : Written (Ann Φ) ps (Hd (D + As.length)) hd) :
    Written (Ann Φ) ps (S.hypAt Φ b ls c H D a gr i 0 (As.foldr .pi (.recur k' is)))
      (R.Blk.chain c Bs (.app (hd.apps is') ((Tree.bvar (D + As.length - 1 - (a + i))).apps (downTo 0 As.length)))) := by
  have at0 {d x : Nat} (h : d + x < d ∨ FormReads S (S.ntypes Φ b gr) i (d + x - d)) : FormReads S (S.ntypes Φ b gr) i x := by
    rw [Nat.add_sub_cancel_left] at h; exact h.resolve_left (by omega)
  have key : ∀ (As : List Tree) d, (As.foldr DForm.pi (.recur k' is)).ReadsIn (FormReads S (S.ntypes Φ b gr) i) d →
      (∀ (j : Nat) A, As[j]? = some A → ∀ x, A.reads (d + j + x) → FormReads S (S.ntypes Φ b gr) i x) ∧
        ∀ y ∈ is, ∀ x, y.reads (d + As.length + x) → FormReads S (S.ntypes Φ b gr) i x := by
    intro As
    induction As with
    | nil => exact fun d h => ⟨nofun, fun y hy x hx => at0 ((h y hy).2 _ hx)⟩
    | cons A As ih =>
      intro d h
      obtain ⟨h1, h2⟩ := ih (d + 1) h.2.2
      refine ⟨fun j B hB => ?_, fun y hy x hx => h2 y hy x (by rwa [List.length_cons, show d + (As.length + 1) = d + 1 + As.length by omega] at hx)⟩
      cases j with
      | zero => cases hB; exact fun x hx => at0 (h.2.1 _ hx)
      | succ j => exact fun x hx => h1 j B hB x (by rwa [show d + (j + 1) = d + 1 + j by omega] at hx)
  obtain ⟨k1, k2⟩ := key As 0 hR
  rw [DSkel.hypAt_foldr, hH, Nat.zero_add]
  refine Written.foldr hc (.app (.apps₂ hh ?_) ?_) (by simpa using hn) fun j x y h1 h2 => ?_
  · rw [List.map_congr_left fun x hx => hW fun j hj => k2 x hx j (by rwa [Nat.zero_add])]
    exact F.rows hI rI
  · rw [← downTo_varsAt (D := D + As.length) (a := D) (n := As.length) (Nat.le_refl _), Nat.sub_self]
    exact .vars (.refl rfl) ..
  · rw [List.getElem?_mapIdx] at h1
    obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    rw [Nat.zero_add, hW fun z hz => k1 j x h3 z (by rwa [Nat.zero_add])]
    exact F.row (hA j x h3) (by obtain ⟨f, r1, r2⟩ := rA j x y h3 h2; exact ⟨f, r1, r2⟩)

theorem minor_meets {mi ci e₂ n₂ : Nat} {q : Ctor} (hq : (S.ctorsAt Φ b k).getD ci default = q) {vs' : List RawLevel} {W₂ : Nat → Tree} {X h : Tree} {as as' hs' : List Tree}
    (F : Gives Φ m G ps e qs vs n W) (hg : FitIn qs n (R.Blk.chain .pi ds (X.apps as)))
    (hX : DSkel.restIn (S.groupAt Φ b ls (S.np + (S.classes Φ b).length + mi) k.1) q.params q.type = ((R.Blk.chain .pi ds (X.apps as)).instL qs vs).put W 0)
    (hr : Rows2 Φ m G e ds ds') (hn : ds.length = ds'.length) (hf : ds.length = q.nfields) (ha : as.length = (S.typeAt Φ b k).nindices)
    (F₂ : Gives Φ m G ps e₂ qs vs (n + ds.length) W₂)
    (hW : ∀ t : Tree, ((t.instL qs vs).put W ds.length).lift (S.recFields k ci).length 0 = (t.instL qs vs).put W₂ 0)
    (ra : List.Forall₂ (RowIs Φ m G e₂ 0) as as')
    (hy : hs'.length = (S.recFields k ci).length ∧ ∀ (j : Nat) x y, (S.recFields k ci)[j]? = some x → hs'[j]? = some y →
      Written (Ann Φ) ps (S.hypAt Φ b ls .pi (fun D k is x => .app ((S.motiveVar Φ b D k).apps is) x) (S.np + (S.classes Φ b).length + mi + ds.length + j)
        (S.np + (S.classes Φ b).length + mi) k.1 x.2 0 x.1) y)
    (hh : let E := S.np + (S.classes Φ b).length + mi + ds.length + (S.recFields k ci).length
      Written (Ann Φ) ps ((Tree.const q.name (S.groupAt Φ b ls (S.np + (S.classes Φ b).length + mi) k.1).levels).apps (S.groupAt Φ b ls E k.1).params) h) :
    Written (Ann Φ) ps (S.minorAt Φ b ls mi k ci) (R.Blk.chain .pi ds' (R.Blk.chain .pi hs'
      (.app ((S.motiveVar Φ b (S.np + (S.classes Φ b).length + mi + ds.length + (S.recFields k ci).length) k).apps as')
        (h.apps (downTo (S.recFields k ci).length ds.length))))) := by
  subst hq
  rw [DSkel.minorAt]
  dsimp only
  rw [hX, ← hf, ← ha]
  refine F.tele hg hr hn (.inl rfl) (Written.foldr (.inl rfl) (.app (.apps₂ (.refl rfl) ?_) ?_) (by simp [hy.1]) fun j x y h1 h2 => ?_)
  · rw [Tree.instL_applied, Tree.put_apps, List.map_map]
    have e1 := Tree.lastArgs_apps ((X.instL qs vs).put W ds.length) ([]) (as.map ((·.put W ds.length) ∘ (·.instL qs vs)))
    rw [List.nil_append, List.length_map] at e1
    rw [e1, List.map_map]
    refine (List.map_congr_left (g := fun a => (a.instL qs vs).put W₂ 0) fun a _ => hW a) ▸ F₂.rows (fun a ha' => hg.chain.apps.2 a ha') ra
  · rw [Tree.apps_concat, ← downTo_varsAt (by omega),
      show ∀ x y z : Nat, x + y + z - (x + y) = z from fun x y z => by omega]
    exact hh.vars ..
  · rw [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add] at h1
    obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨x, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
    exact hy.2 j x y h4 h2

theorem rule_meets {ci : Nat} {q : Ctor} (hq : (S.ctorsAt Φ b k).getD ci default = q) {hs' TB : List Tree} {rn : Nat × Nat → Name} {lr : List RawLevel}
    (F : Gives Φ m G ps e qs vs n W) (hg : FitIn qs n (R.Blk.chain .pi ds r))
    (hX : DSkel.restIn (S.groupAt Φ b ls (S.nbefore Φ b) k.1) q.params q.type = ((R.Blk.chain .pi ds r).instL qs vs).put W 0)
    (hr : Rows2 Φ m G e ds ds') (hn : ds.length = ds'.length) (hf : ds.length = q.nfields)
    (hy : hs'.length = (S.recFields k ci).length ∧ ∀ (j : Nat) x y, (S.recFields k ci)[j]? = some x → hs'[j]? = some y →
      Written (Ann Φ) ps (S.hypAt Φ b ls .lam (fun D' k is x => .app ((Tree.const (rn k) lr).apps (varsAt D' 0 (S.nbefore Φ b) ++ is)) x)
        (S.nbefore Φ b + ds.length) (S.nbefore Φ b) k.1 x.2 0 x.1) y)
    (hB : ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps (S.before Φ b ls u .lam g) (R.Blk.chain .lam TB t)) :
    Written (Ann Φ) ps (S.ruleTerm Φ b ls u rn lr k ci) (R.Blk.chain .lam TB (R.Blk.chain .lam ds'
      ((S.minorVar Φ b (S.nbefore Φ b + ds.length) (k, ci)).apps (downTo 0 ds.length ++ hs')))) := by
  subst hq
  rw [DSkel.ruleTerm]
  dsimp only
  rw [hX, ← hf]
  refine hB (F.tele hg hr hn (.inr rfl) ?_)
  rw [Tree.apps_concat, Tree.apps_concat, ← downTo_varsAt (Nat.le_refl _), Nat.sub_self]
  refine Written.apps (.vars (.refl rfl) ..) (by simp [hy.1]) fun j x y h1 h2 => ?_
  obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ h1)
  exact hy.2 j x y h3 h2

end

end R.Blk

end Soulgem
