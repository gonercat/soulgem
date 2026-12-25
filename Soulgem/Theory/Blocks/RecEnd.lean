module

public import Soulgem.Theory.Blocks.TopOpen

/-! The generated types of recursors and their rules meet the conditions on a record. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ls : List RawLevel} {ι : IndSig}

namespace DSkel

variable (S : DSkel) {b : RawBlock} (h : RecordsOK S Φ b) (hf : FormsOK S Φ b) (hs : Sizes S Φ b ι) (hl : ls.length = b.params.length) (u : RawLevel)

theorem front_eq (Φ : Table) (b : RawBlock) : nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length ++ (nv S.np (S.classes Φ b).length ++ nv 0 S.np) =
    nv 0 (S.nbefore Φ b) := by rw [nv_zero_add, nv_zero_add, nbefore]

theorem front_atom {y : Nat × Tree} {N D : Nat} (hy : N ≤ y.1) (hD : D ≤ N) {t : Tree} (ht : t ∈ atomsOf (nv 0 D)) : y ∉ t.atoms := fun h => by
  have := (nv_low_zero D).mem ht h
  simp at this; omega

theorem front_getD {y : Nat × Tree} {N D i : Nat} (hy : N ≤ y.1) (hD : D ≤ N) : y ∉ ((atomsOf (nv 0 D)).getD i (.sort .zero)).atoms := fun h => by
  have := (nv_low_zero D).getD h
  simp at this; omega

theorem params_front (n : Nat) : ParamAtoms (nv 0 (S.np + n)) (atomsOf (nv 0 S.np)) := by rw [← nv_zero_add]; exact S.params_nv.append _

include h hf hs hl in
theorem recSyn {ds : List Tree} (hd : ParamDoms b S.np ls ds) {A : Name → Nat → Prop} (k : ι.Cls)
    (hA : ∀ m, ¬ A (S.typeAt Φ b (clsNo k)).name m) :
    RecSyn (S.open_ (b := b)) Φ b A k ls (nv 0 S.np) (nv S.np (S.classes Φ b).length) (nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length)
      (openDoms ([]) ds) (openDoms (nv 0 S.np) (S.motives Φ b ls u)) (openDoms (nv 0 (S.np + (S.classes Φ b).length)) (S.minorDoms Φ b ls))
      (S.recType Φ b ls u (clsNo k)) := by
  have hkn : clsNo k = (grpNo k.1, k.2.val) := clsNo_eq k.1 k.2
  have hkm : clsNo k ∈ S.classes Φ b := by rw [← hs.classes]; exact List.mem_map_of_mem (ι.mem_classes k)
  have hg : (clsNo k).1 = grpNo k.1 := by rw [hkn]
  obtain ⟨t, ht⟩ := S.class_of hkm
  have ht2 : (S.record Φ b (grpNo k.1)).types[k.2.val]? = some t := by rw [hkn] at ht; exact ht
  have hty := S.typeAt_eq ht
  have hni : ι.ar k = t.nindices := by rw [hs.nindices, hty]
  have hpi : IsBinder .pi := .inl rfl
  let D := S.nbefore Φ b
  have hD : D = S.np + ((S.classes Φ b).length + (S.minors Φ b).length) := Nat.add_assoc _ _ _
  have hidx := List.idxOf_lt_length_of_mem hkm
  let E := D + t.nindices
  let X : Tree := .app ((S.motiveVar Φ b (E + 1) (clsNo k)).apps (varsAt (E + 1) D t.nindices)) (.bvar 0)
  let B : Tree := .pi (S.classAt Φ b ls E (clsNo k) (varsAt E D t.nindices)) X
  let R : Tree := (S.typeIn Φ b ls D (clsNo k) t).atEnd .pi t.nindices fun _ => B
  have hX : X.atoms = ∅ := by
    simp only [X, Tree.atoms, Set.union_empty]
    exact Tree.atoms_apps_nil rfl varsAt_atoms
  have hB : B.atoms = ∅ := by
    simp only [B, Tree.atoms, hX, Set.union_empty]
    exact S.classAt_atoms h.toInstsOK varsAt_atoms
  have hR : S.recType Φ b ls u (clsNo k) = S.before Φ b ls u .pi R := by simp only [recType, hty]; rfl
  have hP := S.params_front ((S.classes Φ b).length + (S.minors Φ b).length)
  rw [← hD] at hP
  obtain ⟨r1, ds', r2, r3⟩ := S.indices_open h hl (nv_low_zero D) (Ds := atomsOf (nv 0 S.np)) (by simp) hP (by simp; omega) hkm ht hB
  rw [nv_length] at r1 r2 r3
  have hBn : B.Num (fun _ => True) (D + t.nindices) := by
    refine .binder hpi (S.classAt_num (by omega) (fun _ _ => trivial) h.toInstsOK (.varsAt (Nat.le_refl _) fun _ _ => trivial)) (.app (.apps ?_ ?_) ?_)
    · rintro j rfl; exact ⟨by omega, trivial⟩
    · exact .varsAt (by omega) fun _ _ => trivial
    · rintro j rfl; exact ⟨by omega, trivial⟩
  have hRn := S.indices_num (ls := ls) (by omega) (fun _ _ => trivial) (fun _ _ => trivial) h hl hkm ht hpi hBn
  have h1 := S.before_open h hf hs hl u hd hpi r1 hRn
  rw [hR]
  let xs := nv D t.nindices
  let y : Nat × Tree := (E, .sort .zero)
  have hτ : xs ++ nv 0 D = nv 0 E := nv_zero_add _ _
  have hyτ : y :: nv 0 E = nv 0 (E + 1) := by simp [nv, y]
  have hyxs : y :: xs = nv D (t.nindices + 1) := by simp [nv, y, xs, E]
  have hbf : atomsOf (nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length ++ (nv S.np (S.classes Φ b).length ++ nv 0 S.np)) = atomsOf (nv 0 D) :=
    congrArg atomsOf (S.front_eq Φ b)
  have hc := S.classAt_opn h.toInstsOK (ls := ls) (σ := nv 0 D) (τ := xs) (Ds := atomsOf (nv 0 S.np)) (by simp) hP (by simp; omega) ht (nv_length _ _)
  rw [nv_length] at hc
  refine ⟨_, t, h1, S.group_type h.toInstsOK ht2 (by simp) S.params_nv, by rw [← hty]; exact hA, ?_⟩
  rw [hg] at hc
  refine ⟨by rw [hni]; exact r3, xs, ds', X.close (atomAt (xs ++ nv 0 D)) 1, y, ?_, by rw [nv_length, hni], by rw [hyxs]; exact nv_nodup _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hc]; exact r2
  · exact fun x hx => S.fresh_param h.toInstsOK (nv_low_zero D) (by simp) hP (by simp; omega) _ (by rw [nv_length]; exact (nv_mem hx).1)
  · intro hy
    have := (nv_low_zero E).close hX (d := 1) (by rw [← hτ]; exact hy)
    simp [y] at this
  · intro x hx hy
    rw [(nv_mem hx).2.2] at hy; exact hy
  · intro x hx
    rw [hyxs] at hx
    rw [Soulgem.motiveAt, hbf]
    exact front_getD (nv_mem hx).1 (Nat.le_refl _)
  · rw [Tree.inst_opn, hτ, hyτ]
    have e1 : (varsAt (E + 1) D t.nindices).map (·.opn (nv 0 (E + 1))) = atomsOf xs := by
      have := opn_varsAt (σ := nv 0 (E + 1)) (a := D) (k := t.nindices) (by simp [E]; try omega)
      rw [nv_length] at this
      rw [this, ← hyτ, ← hτ, ← List.cons_append, atomsOf_append, List.drop_left' (by simp), show atomsOf (y :: xs) = atomsOf xs ++ atomsOf ([y]) from
        atomsOf_append ([y]) xs, List.take_left' (by simp [xs])]
    have e2 : (S.motiveVar Φ b (E + 1) (clsNo k)).opn (nv 0 (E + 1)) = Soulgem.motiveAt ι (atomsOf (nv 0 D)) k := by
      have := opn_bvar (σ := nv 0 (E + 1)) (a := S.np + (S.classes Φ b).idxOf (clsNo k)) (by simp; omega)
      rw [nv_length] at this
      rw [motiveVar, this, Soulgem.motiveAt, hs.nparams, ← hs.classIdx, show nv 0 (E + 1) = nv D (t.nindices + 1) ++ nv 0 D from by rw [nv_zero_add, ← Nat.add_assoc],
        atomsOf_left (by simp; omega)]
    have e3 : (Tree.bvar 0).opn (nv 0 (E + 1)) = .atom y.1 y.2 := by rw [← hyτ]; rfl
    rw [hbf, onMotive, show X.opn (nv 0 (E + 1)) = .app (((S.motiveVar Φ b (E + 1) (clsNo k)).apps (varsAt (E + 1) D t.nindices)).opn (nv 0 (E + 1)))
      ((Tree.bvar 0).opn (nv 0 (E + 1))) from rfl, Tree.opn_apps, e1, e2, e3]
  · intro x hx hx'
    rw [S.front_eq] at hx'
    have h8 := (nv_mem hx).1
    have h9 := (nv_mem hx').2.1
    omega

include h hf hs hl in
theorem ruleSyn {ds : List Tree} (hd : ParamDoms b S.np ls ds) (k : ι.Cls) (c : Fin ((ι.sigOf k.1).nctors k.2)) (rn : Nat × Nat → Name)
    (lr : List RawLevel) {q : Ctor} (hq0 : (S.ctorsAt Φ b (clsNo k))[c.val]? = some q) :
    RuleSyn (S.open_ (b := b)) Φ b k c ls (nv 0 S.np) (nv S.np (S.classes Φ b).length) (nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length)
      (openDoms ([]) ds) (openDoms (nv 0 S.np) (S.motives Φ b ls u)) (openDoms (nv 0 (S.np + (S.classes Φ b).length)) (S.minorDoms Φ b ls))
      rn lr q.name (S.ruleTerm Φ b ls u rn lr (clsNo k) c.val) := by
  have hkn : clsNo k = (grpNo k.1, k.2.val) := clsNo_eq k.1 k.2
  have hkm : clsNo k ∈ S.classes Φ b := by rw [← hs.classes]; exact List.mem_map_of_mem (ι.mem_classes k)
  have hg : (clsNo k).1 = grpNo k.1 := by rw [hkn]
  obtain ⟨t, ht⟩ := S.class_of hkm
  have ht2 : (S.record Φ b (grpNo k.1)).types[k.2.val]? = some t := by rw [hkn] at ht; exact ht
  have hty := S.typeAt_eq ht
  have hq : ((S.record Φ b (grpNo k.1)).ctorsOf t.name)[c.val]? = some q := by rw [ctorsAt, hty, hg] at hq0; exact hq0
  have hqd : (S.ctorsAt Φ b (clsNo k)).getD c.val default = q := by rw [List.getD_eq_getElem?_getD, hq0]; rfl
  have hnf : (ι.sigOf k.1).nfields k.2 c = q.nfields := by rw [hs.nfields, hqd]
  have hlam : IsBinder .lam := .inr rfl
  have ht' := List.mem_of_getElem? ht2
  have hq' := List.mem_of_getElem? hq
  let D := S.nbefore Φ b
  have hD : D = S.np + ((S.classes Φ b).length + (S.minors Φ b).length) := Nat.add_assoc _ _ _
  let E := D + q.nfields
  let g := grpNo k.1
  let kk := clsNo k
  have hmin := hs.minorIdx ⟨k, c⟩
  have hmin' : (S.minors Φ b).idxOf (kk, c.val) < (S.minors Φ b).length := by
    rw [show (kk, c.val) = minNo (⟨k, c⟩ : ι.Minor) from rfl, hmin, hs.nminors]; exact (ι.minorPos _).isLt
  have hP := S.params_front ((S.classes Φ b).length + (S.minors Φ b).length)
  rw [← hD] at hP
  have hDl : (atomsOf (nv 0 S.np)).length = S.np := by simp
  have hDn : S.np ≤ (nv 0 D).length := by simp; omega
  obtain ⟨f, r, h1, -, -, -, h5⟩ := S.result_open h hl (σ := nv 0 D) hDl hP hDn g ht' hq'
  rw [nv_length] at h1
  obtain ⟨K, Tys, k1, k2, k3, k4, k5⟩ := S.canon_open h hf hkm hq0
  let H : Nat → Nat × Nat → List Tree → Tree → Tree := fun D' k is x => .app ((Tree.const (rn k) lr).apps (varsAt D' 0 D ++ is)) x
  let F : DForm → Nat → Tree := fun φ f => S.hypAt Φ b ls .lam H E D g f 0 φ
  let L := S.recFields kk c.val
  let B : Tree := (S.minorVar Φ b E (kk, c.val)).apps (varsAt E D q.nfields ++ L.map fun x => F x.1 x.2)
  let R : Tree := (restIn (S.groupAt Φ b ls D g) q.params q.type).atEnd .lam q.nfields fun _ => B
  have hR : S.ruleTerm Φ b ls u rn lr kk c.val = S.before Φ b ls u .lam R := by simp only [ruleTerm, kk, hqd, hg]; rfl
  have hLm {x} (hx : x ∈ L) : x.2 < q.nfields ∧ (S.formsAt kk c.val)[x.2]? = some x.1 := by
    have := S.recFields_mem hx
    exact ⟨by rw [← k3]; exact (List.getElem?_eq_some_iff.mp this).1, this⟩
  have hHa : ∀ e k is x, (∀ t ∈ is, t.atoms = ∅) → x.atoms = ∅ → (H e k is x).atoms = ∅ := fun e k is x h1 h2 => by
    simp only [H, Tree.atoms, h2, Set.union_empty]
    exact Tree.atoms_apps_nil rfl fun t ht => (List.mem_append.mp ht).elim (varsAt_atoms t) (h1 t)
  have hB : B.atoms = ∅ := Tree.atoms_apps_nil rfl fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact varsAt_atoms a ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact S.hypAt_atoms hlam hHa x.1 (k5 _ _ (hLm hx).2).2.1
  have hBn : B.Num (fun _ => True) E := by
    refine .apps (fun j => ?_) fun a ha => ?_
    · rintro rfl; exact ⟨by omega, trivial⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact Tree.Num.varsAt (Nat.le_refl _) (fun _ _ => trivial) a ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have h6 := k5 _ _ (hLm hx).2
        have h7 := (hLm hx).1
        have h8 := h6.2.1
        rw [hg] at h8
        exact S.hypAt_num (D := E) (by omega) (fun _ _ => trivial) (fun _ _ => trivial) hlam (by omega) (fun _ _ => trivial)
          (fun e k is x _ his hx => .app (.apps (f := Tree.const (rn k) lr) (fun _ h => False.elim h) fun a ha => (List.mem_append.mp ha).elim
            (Tree.Num.varsAt (by omega) (fun _ _ => trivial) a) (his a)) hx) _ h8 h6.2.2.2
  obtain ⟨m1, ds', m2, m3, -⟩ := Tree.tele_open hlam h1 (S.restIn_atoms h.toInstsOK g ((h.record g).ctor t ht' q hq').1) (g := fun _ => B) hB (nv_low_zero D)
  rw [nv_length, nv_zero_add] at m2 m3
  have p1 := S.before_open h hf hs hl u hd hlam m1 (S.fields_num (by omega) (fun _ _ => trivial) (fun _ _ => trivial) h hl g ht' hq' hlam fun _ _ => hBn)
  have hbf : atomsOf (nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length ++ (nv S.np (S.classes Φ b).length ++ nv 0 S.np)) = atomsOf (nv 0 D) :=
    congrArg atomsOf (S.front_eq Φ b)
  have hty2 := S.group_type h.toInstsOK (ls := ls) ht2 hDl S.params_nv
  have hbl := S.group_block h.toInstsOK (ls := ls) g hDl S.params_nv
  have hEl : (nv 0 E).length = E := nv_length _ _
  rw [hR]
  refine ⟨R.opn (nv 0 D), t, q, nv D q.nfields, openDoms (nv 0 D) ds', r.opn (nv 0 E), B.opn (nv 0 E),
    K.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) (S.formsAt kk c.val), fun f => ((S.formsAt kk c.val)[f.val]?).bind fun φ => φ.ifRec ((F φ f.val).opn (nv 0 E)), p1, hty2, ?_⟩
  dsimp only
  rw [hbf]
  refine ⟨by rw [hbl]; exact hq, rfl, ?_, m2, by rw [nv_length, hnf], nv_nodup _ _, ?_, ?_, by rw [show k.2.val = (clsNo k).2 by rw [hkn]]; exact k4,
    S.fields_nodup K Tys _, S.forms_levels fun f φ hφ => (k5 f φ hφ).2.2.1, ?_⟩
  · have := S.ctorAt_opn h hl (σ := nv 0 D) hDl hP hDn g ht' hq'
    rw [nv_length] at this
    rw [← this]; exact m3
  · exact fun x hx t ht => front_atom (nv_mem hx).1 (Nat.le_refl _) ht
  · have e1 : (S.minorVar Φ b E (kk, c.val)).opn (nv 0 E) = Soulgem.minorAt ι (atomsOf (nv 0 D)) ⟨k, c⟩ := by
      have := opn_bvar (σ := nv 0 E) (a := S.np + (S.classes Φ b).length + (S.minors Φ b).idxOf (kk, c.val)) (by simp; omega)
      rw [nv_length] at this
      rw [minorVar, this, Soulgem.minorAt, hs.nparams, ← hs.nmotives, ← hmin, ← nv_zero_add, atomsOf_left (by simp; omega)]
      rfl
    have e2 : (varsAt E D q.nfields).map (·.opn (nv 0 E)) = atomsOf (nv D q.nfields) := by
      have := opn_new (σ := nv 0 D) (τ := nv D q.nfields)
      rwa [nv_zero_add, nv_length, nv_length, nv_length] at this
    rw [Tree.opn_apps, List.map_append, e1, e2, List.map_map]
    rw [recFields_eq (fun φ f => (F φ f).opn (nv 0 E)) (S.formsAt kk c.val) (by rw [k3, hnf])]
    rfl
  · intro f φ x hφ hx
    have hf1 : f.val < q.nfields := by rw [← hnf]; exact f.isLt
    have hψ : (S.formsAt kk c.val)[f.val]? = some ((S.formsAt kk c.val)[f.val]'(by rw [k3]; exact hf1)) := List.getElem?_eq_getElem _
    obtain ⟨c1, c2, -, c4⟩ := k5 _ _ hψ
    rw [show (S.formsAt kk c.val)[f.val]? = _ from hψ, Option.bind_some]
    have hT : Tys.length = S.ntypes Φ b g := by rw [k1, hg]
    rw [hg] at c2
    have hP' : ParamAtoms (nv 0 E) (atomsOf (nv 0 S.np)) := by rw [← nv_zero_add]; exact hP.append _
    have h9 := S.field_hyp (Φ := Φ) (ls := ls) hlam (H := H) (G := fun k is x => .app ((Tree.const (rn k) lr).apps (atomsOf (nv 0 D) ++ is)) x)
      (S' := {y | ∃ t ∈ atomsOf (nv 0 D), y ∈ t.atoms}) (g := g) (a := D) (xf := atomsOf (nv D q.nfields)) hT
      (by rw [k3, k2]) (nv_low_zero E) hDl hP' (by simp; omega) (by rw [nv_length, k2])
      (fun j hj => by
        rw [k2] at hj
        rw [← nv_zero_add, atomsOf_append, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), atomsOf_length, nv_length,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa using hj)]
        rfl)
      (fun y ⟨t, ht, hy⟩ => by have := (nv_low_zero D).mem ht hy; simp at this ⊢; omega) hHa (U := (· ∈ S.classes Φ b)) (fun ys k is x _ => by
        have e := opn_varsAt (σ := ys ++ nv 0 E) (a := 0) (k := D) (by simp; omega)
        rw [show (ys ++ nv 0 E).length = E + ys.length by simp; omega, List.drop_zero, atomsOf_append, ← nv_zero_add D q.nfields, atomsOf_append,
          List.append_assoc, List.take_left' (by simp)] at e
        rw [nv_length]
        simp only [H]
        rw [show ∀ a b : Tree, (Tree.app a b).opn (ys ++ nv 0 E) = .app (a.opn (ys ++ nv 0 E)) (b.opn (ys ++ nv 0 E)) from fun _ _ => rfl, Tree.opn_apps,
          List.map_append]
        rw [nv_zero_add] at e
        rw [e]; rfl)
      hψ c1 c2 c4 hφ hx
    rw [nv_length] at h9
    exact h9

end DSkel

end Soulgem
