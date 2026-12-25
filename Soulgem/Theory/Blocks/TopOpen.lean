module

public import Soulgem.Theory.Blocks.TopNum

/-! The parameters, motives and minor premises in front of a generated recursor type or rule, opened. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ls : List RawLevel} {ι : IndSig}

theorem Tree.opn_nil {t : Tree} (h : t.Closed) : t.opn ([]) = t := close_closed _ t 0 fun j hj => absurd hj (h j)

theorem Tree.fill_none {ps : List Name} (t : Tree) (d : Nat) : t.fill ps ls (fun _ => none) ([]) d = t.instL ps ls := by
  induction t generalizing d <;> simp_all [fill, instL]

theorem nv_zero_add (a k : Nat) : nv a k ++ nv 0 a = nv 0 (a + k) := by rw [nv_add, Nat.zero_add]

theorem nv_low_zero (D : Nat) : Tree.Low (nv 0 D) := by simpa using nv_low Tree.Low.nil D

theorem openDoms_nv {a : Nat} {ds : List Tree} {i : Nat} (h : i < ds.length) :
    (openDoms (nv 0 a) ds)[ds.length - 1 - i]? = some (ds[i].opn (nv 0 (a + i))) := by
  rw [openDoms_get h, nv_length, nv_zero_add]

theorem openDoms_mem {a : Nat} {ds : List Tree} {d : Tree} (h : d ∈ openDoms (nv 0 a) ds) : ∃ (i : Nat) (hi : i < ds.length), d = ds[i].opn (nv 0 (a + i)) := by
  simp only [openDoms, List.mem_reverse, List.mem_map] at h
  obtain ⟨⟨A, i⟩, hx, rfl⟩ := h
  have := List.mem_zipIdx' hx
  refine ⟨i, this.1, ?_⟩
  simp only [nv_length, nv_zero_add]
  exact congrArg (Tree.opn (nv 0 (a + i))) this.2

namespace DSkel

variable (S : DSkel) {b : RawBlock}

def motives (Φ : Table) (b : RawBlock) (ls : List RawLevel) (u : RawLevel) : List Tree :=
  (S.classes Φ b).zipIdx.map fun x => S.motiveAt Φ b ls u x.2 x.1

def minorDoms (Φ : Table) (b : RawBlock) (ls : List RawLevel) : List Tree :=
  (S.minors Φ b).zipIdx.map fun x => S.minorAt Φ b ls x.2 x.1.1 x.1.2

@[simp] theorem motives_length (u) : (S.motives Φ b ls u).length = (S.classes Φ b).length := by simp [motives]
@[simp] theorem minorDoms_length : (S.minorDoms Φ b ls).length = (S.minors Φ b).length := by simp [minorDoms]

theorem class_of {k} (h : k ∈ S.classes Φ b) : ∃ t, (S.record Φ b k.1).types[k.2]? = some t := by
  simp only [classes, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨g, -, s, h2, rfl⟩ := h
  exact ⟨_, List.getElem?_eq_getElem h2⟩

theorem minor_of {m} (h : m ∈ S.minors Φ b) : m.1 ∈ S.classes Φ b ∧ ∃ t q, (S.record Φ b m.1.1).types[m.1.2]? = some t ∧
    ((S.record Φ b m.1.1).ctorsOf t.name)[m.2]? = some q := by
  simp only [minors, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨k, h1, c, h2, rfl⟩ := h
  obtain ⟨t, ht⟩ := S.class_of h1
  rw [ctorsAt, S.typeAt_eq ht] at h2
  exact ⟨h1, t, _, ht, List.getElem?_eq_getElem h2⟩

structure ParamDoms (b : RawBlock) (np : Nat) (ls : List RawLevel) (ds : List Tree) : Prop where
  length : ds.length = np
  before : ∀ c B, (((b.types.getD 0 default).type.instL (b.types.getD 0 default).params ls).atEnd c np fun _ => B) = ds.foldr c B
  atoms : ∀ A ∈ ds, A.atoms = ∅
  num : ∀ (i : Nat) (h : i < ds.length), ds[i].Num (fun _ => True) (0 + i)
  syn : ParamsSyn b np ls (nv 0 np) (openDoms ([]) ds)

theorem paramDoms (hh : HeadOK S Φ b) : ∃ ds, ParamDoms b S.np ls ds := by
  obtain ⟨t, x, h1, h2, h3⟩ := hh.params
  obtain ⟨ds₀, h4, h5, -⟩ := Tree.cut_foldr (f := x.1) (r := x.2) h2
  have h6 : x = (ds₀.foldr .pi (.sort .zero), x.2) := by
    have := Tree.foldr_cut ds₀ x.2
    rw [h4, ← h5, h2] at this
    exact (Option.some.inj this)
  have h7 := Tree.cut_instL (ps := t.params) (ls := ls) (f := x.1) (r := x.2) h2
  obtain ⟨ds, h8, h9, h10⟩ := Tree.cut_foldr h7
  have hx : x.1.instL t.params ls = ds.foldr .pi (.sort .zero) := by
    have := Tree.foldr_cut ds (x.2.instL t.params ls)
    rw [h8, ← h9, h7] at this
    exact congrArg Prod.fst (Option.some.inj this)
  have ht : (t.type.instL t.params ls).atoms = ∅ := (Tree.instL_atoms _).trans
    (hh.closed ⟨t.name, t.params, t.type⟩ (by
      simp only [RawBlock.members, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨t, List.mem_of_getElem? h1, rfl⟩)))
  have hn : (t.type.instL t.params ls).Num (fun _ => True) 0 := fun i hi => absurd ((Tree.instL_reads _ i).mp hi) (h3 i)
  rw [h9] at ht hn
  have hpi : IsBinder .pi := .inl rfl
  have ha := (hpi.foldr_atoms.mp ht).1
  have hu := (Tree.Num.unfoldr (fun _ _ => trivial) hn).1
  have e : b.types.getD 0 default = t := by rw [List.getD_eq_getElem?_getD, h1]; rfl
  refine ⟨ds, h8, fun c B => by rw [e]; exact h10 c _, ha, hu, ?_⟩
  have h11 : (ds.foldr Tree.pi (.sort .zero)).atoms = ∅ := hpi.foldr_atoms.mpr ⟨ha, rfl⟩
  have h12 := Peel.foldr hpi (σ := []) .nil ds h11
  rw [Tree.opn_nil (Tree.Num.foldr (P := fun _ => True) (r := .sort .zero) hpi hu fun _ h => False.elim h).closed, h8] at h12
  exact ⟨t, x.1, x.2, _, h1, h2, by rw [Tree.fill_none, hx]; exact h12⟩

theorem before_eq {ds : List Tree} (hd : ParamDoms b S.np ls ds) (u : RawLevel) (c) (r : Tree) :
    S.before Φ b ls u c r = ds.foldr c ((S.motives Φ b ls u).foldr c ((S.minorDoms Φ b ls).foldr c r)) := hd.before c _

section

variable (h : RecordsOK S Φ b) (hf : FormsOK S Φ b) (hs : Sizes S Φ b ι) (hl : ls.length = b.params.length) (u : RawLevel)

theorem params_nv : ParamAtoms (nv 0 S.np) (atomsOf (nv 0 S.np)) := fun _ _ h => h

include h hl in
theorem motives_get {i : Nat} (hi : i < (S.motives Φ b ls u).length) : ∃ k t, (S.classes Φ b)[i]? = some k ∧ k ∈ S.classes Φ b ∧
    (S.record Φ b k.1).types[k.2]? = some t ∧ (S.motives Φ b ls u)[i] = S.motiveAt Φ b ls u i k := by
  have h1 : i < (S.classes Φ b).length := by simpa using hi
  obtain ⟨t, ht⟩ := S.class_of (List.getElem_mem h1)
  exact ⟨_, t, List.getElem?_eq_getElem h1, List.getElem_mem h1, ht, by simp [motives]⟩

include h hl in
theorem motives_num {P : Nat → Prop} {i : Nat} (hi : i < (S.motives Φ b ls u).length) (hp : ∀ p < S.np, P p) (hP : ∀ n, S.np + i ≤ n → P n) :
    (S.motives Φ b ls u)[i].atoms = ∅ ∧ (S.motives Φ b ls u)[i].Num P (S.np + i) := by
  obtain ⟨k, t, -, hk, ht, e⟩ := S.motives_get h hl u hi
  rw [e]
  refine ⟨(S.motiveAt_opn h hl u (nv_low_zero (S.np + i)) (Ds := atomsOf (nv 0 S.np)) (by simp) ?_ (by simp) hk ht).1, S.motiveAt_num h hl u hp hP hk ht⟩
  rw [← nv_zero_add]; exact S.params_nv.append _

theorem minorDoms_get {i : Nat} (hi : i < (S.minorDoms Φ b ls).length) : ∃ m t q, (S.minors Φ b)[i]? = some m ∧ m.1 ∈ S.classes Φ b ∧
    (S.record Φ b m.1.1).types[m.1.2]? = some t ∧ ((S.record Φ b m.1.1).ctorsOf t.name)[m.2]? = some q ∧
    (S.minorDoms Φ b ls)[i] = S.minorAt Φ b ls i m.1 m.2 := by
  have h1 : i < (S.minors Φ b).length := by simpa using hi
  obtain ⟨hk, t, q, ht, hq⟩ := S.minor_of (List.getElem_mem h1)
  exact ⟨_, t, q, List.getElem?_eq_getElem h1, hk, ht, hq, by simp [minorDoms]⟩

def motiveOf (Φ : Table) (b : RawBlock) (k : Nat × Nat) : Tree :=
  (atomsOf (nv S.np (S.classes Φ b).length)).getD ((S.classes Φ b).idxOf k) (.sort .zero)

theorem motiveOf_eq {k} (hk : k ∈ S.classes Φ b) (n : Nat) :
    (atomsOf (nv 0 (S.np + (S.classes Φ b).length + n))).getD (S.np + (S.classes Φ b).idxOf k) (.sort .zero) = S.motiveOf Φ b k := by
  have := List.idxOf_lt_length_of_mem hk
  rw [← nv_zero_add, ← nv_zero_add, atomsOf_left (by simp; omega), atomsOf_append, motiveOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), atomsOf_length, nv_length, Nat.add_sub_cancel_left]

def motiveVars (Φ : Table) (b : RawBlock) : Set (Nat × Tree) :=
  {y | ∃ x ∈ nv S.np (S.classes Φ b).length, y ∈ (Tree.atom x.1 x.2).atoms}

include h hf hs hl in
theorem minorDoms_at {i : Nat} (hi : i < (S.minorDoms Φ b ls).length) : ∃ (k : ι.Cls) (c : Fin ((ι.sigOf k.1).nctors k.2)) (t : IndType) (q : Ctor),
    (S.minors Φ b)[i]? = some (clsNo k, c.val) ∧ (S.record Φ b (grpNo k.1)).types[k.2.val]? = some t ∧
    ((S.record Φ b (grpNo k.1)).ctorsOf t.name)[c.val]? = some q ∧ (S.minorDoms Φ b ls)[i].atoms = ∅ ∧
    SameCut q.nfields ((S.minorDoms Φ b ls)[i].opn (nv 0 (S.np + (S.classes Φ b).length + i)))
      (((S.open_ (b := b)).group Φ b ls (atomsOf (nv 0 S.np)) (grpNo k.1)).ctorAt q) ∧
    MinorSyn (S.open_ (b := b)) ls (atomsOf (nv 0 S.np)) (S.motiveOf Φ b) (S.motiveVars Φ b) k c t.name q.name
      ((S.open_ (b := b)).group Φ b ls (atomsOf (nv 0 S.np)) (grpNo k.1)).levels
      ((S.open_ (b := b)).group Φ b ls (atomsOf (nv 0 S.np)) (grpNo k.1)).params
      (((S.open_ (b := b)).group Φ b ls (atomsOf (nv 0 S.np)) (grpNo k.1)).ctorAt q)
      ((S.minorDoms Φ b ls)[i].opn (nv 0 (S.np + (S.classes Φ b).length + i))) := by
  have hi' : i < ι.nminors := by rw [← hs.nminors]; simpa using hi
  have hm := hs.minor_get ⟨i, hi'⟩
  obtain ⟨m, t, q, h1, h2, h3, h4, h5⟩ := S.minorDoms_get hi
  rw [hm] at h1
  cases h1
  let M := ι.minors[i]
  have hkn : clsNo M.1 = (grpNo M.1.1, M.1.2.val) := clsNo_eq M.1.1 M.1.2
  have h3 : (S.record Φ b (clsNo M.1).1).types[(clsNo M.1).2]? = some t := h3
  have h4 : ((S.record Φ b (clsNo M.1).1).ctorsOf t.name)[M.2.val]? = some q := h4
  rw [hkn] at h3 h4
  refine ⟨M.1, M.2, t, q, hm, h3, h4, ?_⟩
  rw [h5]
  exact S.minorAt_opn (C := S.motiveOf Φ b) (S' := S.motiveVars Φ b) h hf hs hl (nv_low_zero _) (by simp) (by rw [← nv_zero_add, ← nv_zero_add]; exact (S.params_nv.append _).append _)
    (by simp) (fun k hk => S.motiveOf_eq hk i) (fun y ⟨x, hx, hy⟩ => by
      obtain ⟨-, h7, h8⟩ := nv_mem hx
      rw [show y = x from hy.elim id fun h => by rw [h8] at h; exact h.elim]
      simp; omega) M.1 M.2 h3 h4

include h hf hs hl in
theorem before_open {ds : List Tree} (hd : ParamDoms b S.np ls ds) {c} (hc : IsBinder c) {r : Tree} (hr : r.atoms = ∅)
    (hn : r.Num (fun _ => True) (S.nbefore Φ b)) :
    TopPeel c (S.before Φ b ls u c r) (nv 0 S.np) (nv S.np (S.classes Φ b).length) (nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length)
      (openDoms ([]) ds) (openDoms (nv 0 S.np) (S.motives Φ b ls u)) (openDoms (nv 0 (S.np + (S.classes Φ b).length)) (S.minorDoms Φ b ls))
      (r.opn (nv 0 (S.nbefore Φ b))) := by
  have a3 : ((S.minorDoms Φ b ls).foldr c r).atoms = ∅ := hc.foldr_atoms.mpr ⟨fun A hA => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    obtain ⟨_, _, _, _, -, -, -, h1, -⟩ := S.minorDoms_at h hf hs hl hi
    exact h1, hr⟩
  have a2 : ((S.motives Φ b ls u).foldr c ((S.minorDoms Φ b ls).foldr c r)).atoms = ∅ := hc.foldr_atoms.mpr ⟨fun A hA => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    exact (S.motives_num h hl u (P := fun _ => True) hi (fun _ _ => trivial) fun _ _ => trivial).1, a3⟩
  have a1 : (S.before Φ b ls u c r).atoms = ∅ := by rw [S.before_eq hd]; exact hc.foldr_atoms.mpr ⟨hd.atoms, a2⟩
  have hcl : (S.before Φ b ls u c r).Num (fun _ => True) 0 := by
    rw [S.before_eq hd]
    refine .foldr hc hd.num (.foldr hc (fun i hi => ?_) (.foldr hc (fun i hi => ?_) ?_))
    · rw [hd.length, Nat.zero_add]
      exact (S.motives_num h hl u hi (fun _ _ => trivial) fun _ _ => trivial).2
    · rw [hd.length, Nat.zero_add, motives_length]
      obtain ⟨m, t, q, -, h2, h3, h4, h5⟩ := S.minorDoms_get hi
      rw [h5]
      exact S.minorAt_num h hf hl (fun _ _ => trivial) (fun _ _ => trivial) h2 h3 h4
    · rw [hd.length, Nat.zero_add, motives_length, minorDoms_length]; exact hn
  have p1 := Peel.foldr hc (σ := []) .nil ds (r := (S.motives Φ b ls u).foldr c ((S.minorDoms Φ b ls).foldr c r)) (by rw [← S.before_eq hd]; exact a1)
  rw [← S.before_eq hd, Tree.opn_nil hcl.closed, hd.length, List.append_nil, List.length_nil] at p1
  have p2 := Peel.foldr hc (nv_low_zero S.np) (S.motives Φ b ls u) a2
  rw [nv_length, motives_length, nv_zero_add] at p2
  have p3 := Peel.foldr hc (nv_low_zero (S.np + (S.classes Φ b).length)) (S.minorDoms Φ b ls) a3
  rw [nv_length, minorDoms_length, nv_zero_add] at p3
  exact ⟨_, _, p1, p2, p3⟩

theorem group_type {k : ι.Cls} {t : IndType} (h : S.InstsOK Φ b) (ht : (S.record Φ b (grpNo k.1)).types[k.2.val]? = some t) {Ds : List Tree}
    (hDl : Ds.length = S.np) (hDs : ParamAtoms (nv 0 S.np) Ds) : (S.open_ (b := b)).typeOf Φ b ls Ds k t := by
  rw [Skel.typeOf, ← S.groupAt_opn h (ls := ls) hDl hDs (by simp)]
  rw [GroupAt.opn, S.groupAt_block]; exact ht

theorem group_block (h : S.InstsOK Φ b) (g : Nat) {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms (nv 0 S.np) Ds) :
    ((S.open_ (b := b)).group Φ b ls Ds g).block = S.record Φ b g := by
  rw [← S.groupAt_opn h (ls := ls) hDl hDs (by simp), GroupAt.opn, S.groupAt_block]

include h hf hs hl in
theorem topSyn {ds : List Tree} (hd : ParamDoms b S.np ls ds) (A : Name → Nat → Prop) :
    TopSyn (S.open_ (b := b)) Φ b A ι ls u (S.motiveOf Φ b) (nv 0 S.np) (nv S.np (S.classes Φ b).length)
      (nv (S.np + (S.classes Φ b).length) (S.minors Φ b).length)
      (openDoms ([]) ds) (openDoms (nv 0 S.np) (S.motives Φ b ls u)) (openDoms (nv 0 (S.np + (S.classes Φ b).length)) (S.minorDoms Φ b ls)) where
  motive k := by
    rw [motiveOf, hs.classIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hs.nmotives])]; rfl
  nodup := by rw [nv_zero_add, nv_zero_add]; exact nv_nodup _ _
  nP := by simp [hs.nparams]
  nC := by simp [hs.nmotives]
  nM := by simp [hs.nminors]
  freshC := by
    intro d hd x hx hx'
    obtain ⟨i, hi, rfl⟩ := openDoms_mem hd
    obtain ⟨h1, h2⟩ := S.motives_num h hl u (P := fun n => n < S.np ∨ S.np + i ≤ n) hi (fun _ h => .inl h) fun _ h => .inr h
    have := h2.opn h1 hx'
    have := (nv_mem hx).1
    omega
  freshM := by
    intro d hd x hx hx'
    obtain ⟨i, hi, rfl⟩ := openDoms_mem hd
    obtain ⟨_, _, _, _, -, -, -, h1, -⟩ := S.minorDoms_at h hf hs hl hi
    obtain ⟨m, t, q, -, h2, h3, h4, h5⟩ := S.minorDoms_get hi
    have h6 := S.minorAt_num h hf hl (m := i) (P := fun n => n < S.np + (S.classes Φ b).length ∨ S.np + (S.classes Φ b).length + i ≤ n) (fun _ h => .inl h)
      (fun _ h => .inr h) h2 h3 h4
    rw [← h5] at h6
    have := h6.opn h1 hx'
    have := (nv_mem hx).1
    omega
  motives i := by
    have hi : i.val < (S.motives Φ b ls u).length := by rw [motives_length, hs.nmotives]; exact i.isLt
    obtain ⟨k, t, h1, hk, h2, h3⟩ := S.motives_get h hl u hi
    rw [hs.class_get i] at h1
    cases h1
    have hkn := clsNo_eq ι.classes[i.val].1 ι.classes[i.val].2
    have h2' : (S.record Φ b (grpNo ι.classes[i.val].1)).types[ι.classes[i.val].2.val]? = some t := by
      have := h2; rwa [show clsNo ι.classes[i.val] = _ from hkn] at this
    have h4 := (S.motiveAt_opn h hl u (nv_low_zero (S.np + i.val)) (j := i.val) (Ds := atomsOf (nv 0 S.np)) (by simp)
      (by rw [← nv_zero_add]; exact S.params_nv.append _) (by simp) hk h2).2
    have h5 := openDoms_nv (a := S.np) hi
    rw [motives_length, hs.nmotives, h3] at h5
    refine ⟨_, t, _, h5, S.group_type h.toInstsOK h2' (by simp) S.params_nv, ?_, .refl _⟩
    rw [hs.nindices, S.typeAt_eq h2]
    rwa [show (clsNo ι.classes[i.val]).1 = grpNo ι.classes[i.val].1 by rw [show clsNo ι.classes[i.val] = _ from hkn]] at h4
  minors i := by
    have hi : i.val < (S.minorDoms Φ b ls).length := by rw [minorDoms_length, hs.nminors]; exact i.isLt
    obtain ⟨k, c, t, q, h1, h2, h3, -, h5, h6⟩ := S.minorDoms_at h hf hs hl hi
    rw [hs.minor_get i] at h1
    have h1 : ι.minors[i.val] = ⟨k, c⟩ := minNo_inj (Option.some.inj h1)
    have h7 := openDoms_nv (a := S.np + (S.classes Φ b).length) hi
    rw [minorDoms_length, hs.nminors] at h7
    rw [h1]
    refine ⟨_, t, q, _, h7, S.group_type h.toInstsOK h2 (by simp) S.params_nv, ?_, ?_, h6, .refl _⟩
    · rw [S.group_block h.toInstsOK _ (by simp) S.params_nv]; exact h3
    · have h0 : (S.record Φ b (clsNo k).1).types[(clsNo k).2]? = some t := by rw [clsNo_eq k.1 k.2]; exact h2
      have h8 : (S.ctorsAt Φ b (clsNo k)).getD c.val default = q := by
        rw [ctorsAt, S.typeAt_eq h0, List.getD_eq_getElem?_getD, show (clsNo k).1 = grpNo k.1 by rw [clsNo_eq k.1 k.2], h3]; rfl
      dsimp only
      rw [hs.nfields k c, h8]; exact h5
  params := by rw [hs.nparams]; exact hd.syn

end

end DSkel

end Soulgem
