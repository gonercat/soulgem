module

public import Soulgem.Theory.Blocks.Conds

/-! Stored types of a group, opened: their indices and fields, and the result of a constructor. The motives. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel}

theorem RawLevel.subst_params {ps : List Name} (hn : ps.Nodup) {ls : List RawLevel} (hl : ls.length = ps.length) :
    (ps.map RawLevel.param).map (·.subst ps ls) = ls := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have h3 : i < ps.length := by simpa using h1
  simp [subst, hn.idxOf_getElem i h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

namespace Tree

theorem cut_instL {k : Nat} : ∀ {t f r : Tree}, t.cut k = some (f, r) → (t.instL ps ls).cut k = some (f.instL ps ls, r.instL ps ls) := by
  induction k with
  | zero => intro t f r h; cases h; rfl
  | succ k ih =>
    intro t f r h
    cases t with
    | pi A b =>
      simp only [cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      simp only [instL, cut, ih (f := x.1) (r := x.2) h1, Option.map_some]
    | _ => cases h

theorem cut_put (W : Nat → Tree) {k : Nat} : ∀ {t f r : Tree} {d : Nat}, t.cut k = some (f, r) → (t.put W d).cut k = some (f.put W d, r.put W (d + k)) := by
  induction k with
  | zero => intro t f r d h; cases h; rfl
  | succ k ih =>
    intro t f r d h
    cases t with
    | pi A b =>
      simp only [cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      simp only [put, cut, ih (f := x.1) (r := x.2) h1, Option.map_some]
      rw [Nat.add_right_comm, Nat.add_assoc]
    | _ => cases h

theorem instL_applied (as : List Tree) : ∀ f : Tree, (f.apps as).instL ps ls = (f.instL ps ls).apps (as.map (·.instL ps ls)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

theorem put_apps (W : Nat → Tree) (d : Nat) (as : List Tree) : ∀ f : Tree, (f.apps as).put W d = (f.put W d).apps (as.map (·.put W d)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

theorem argR_apps (f : Tree) (as : List Tree) : ∀ {j : Nat} {a}, as.reverse[j]? = some a → (f.apps as).argR j = a := by
  induction as using List.reverseRecOn with
  | nil => intro j a h; simp at h
  | append_singleton as x ih =>
    intro j a h
    rw [apps, List.foldl_append]
    cases j with
    | zero => simpa [argR] using h
    | succ j => exact ih (by simpa using h)

theorem lastArgs_apps (f : Tree) (xs as : List Tree) : (f.apps (xs ++ as)).lastArgs as.length = as := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < as.length
  · simp only [lastArgs, List.getElem?_map, List.getElem?_range h, Option.map_some]
    rw [argR_apps (a := as[i])]
    · exact (List.getElem?_eq_getElem h).symm
    · rw [List.reverse_append, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega),
        show as.length - 1 - (as.length - 1 - i) = i by omega]
      exact List.getElem?_eq_getElem h
  · rw [List.getElem?_eq_none (by simp [lastArgs]; omega), List.getElem?_eq_none (by omega)]

theorem cut_atoms_rest {k : Nat} {t f r : Tree} (h : t.cut k = some (f, r)) (ht : t.atoms = ∅) : r.atoms = ∅ := by
  obtain ⟨ds, -, rfl, -⟩ := cut_foldr h
  exact ((show IsBinder .pi from .inl rfl).foldr_atoms.mp ht).2

theorem opn_lift {σ τ : List (Nat × Tree)} (t : Tree) : (t.lift τ.length 0).opn (τ ++ σ) = t.opn σ := by
  rw [opn, close_lift, opn]
  congr 1
  funext i
  simp [atomAt, List.getElem?_append_right]

theorem tele_open {c : Tree → Tree → Tree} (hc : IsBinder c) {n : Nat} {t f r : Tree} (h : t.cut n = some (f, r)) (ht : t.atoms = ∅)
    {g : Tree → Tree} (hg : (g r).atoms = ∅) {σ : List (Nat × Tree)} (hσ : Low σ) :
    (t.atEnd c n g).atoms = ∅ ∧
    ∃ ds : List Tree, Peel c ((t.atEnd c n g).opn σ) (nv σ.length n) (openDoms σ ds) ((g r).opn (nv σ.length n ++ σ)) ∧
      Peel .pi (t.opn σ) (nv σ.length n) (openDoms σ ds) (r.opn (nv σ.length n ++ σ)) ∧
      SameCut n ((t.atEnd .pi n g).opn σ) (t.opn σ) := by
  obtain ⟨ds, rfl, rfl, h2⟩ := cut_foldr h
  have h3 := (show IsBinder .pi from .inl rfl).foldr_atoms.mp ht
  have h4 := hc.foldr_atoms.mpr ⟨h3.1, hg⟩
  refine ⟨by rw [h2]; exact h4, ds, ?_, Peel.foldr (.inl rfl) hσ ds ht, ?_⟩
  · rw [h2]; exact Peel.foldr hc hσ ds h4
  · rw [h2]; exact .foldr σ ds _ _

end Tree

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem groupAt_atoms (h : S.InstsOK Φ b) {D : Nat} (g : Nat) : ∀ t ∈ (S.groupAt Φ b ls D g).params, t.atoms = ∅ := by
  cases g with
  | zero => exact varsAt_atoms
  | succ g =>
    rw [groupAt]
    cases hJ : S.insts[g]? with
    | none => exact varsAt_atoms
    | some J =>
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      refine Tree.put_atoms (fun i => ?_) _ ((Tree.instL_atoms t).trans (h.params J (List.mem_of_getElem? hJ) t ht).1) _
      unfold baseAt
      split
      · exact Tree.atoms_apps_nil rfl varsAt_atoms
      · unfold argsAt
        cases h : (varsAt D 0 S.np).reverse[i - b.types.length]? with
        | none => rfl
        | some t => exact varsAt_atoms t (List.mem_reverse.mp (List.mem_of_getElem? h))

theorem groupAt_block {D : Nat} (g : Nat) : (S.groupAt Φ b ls D g).block = S.record Φ b g := by
  cases g with
  | zero => rfl
  | succ g => rw [groupAt, record]; cases S.insts[g]? <;> rfl

theorem groupAt_size (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {D : Nat} (g : Nat) :
    (S.groupAt Φ b ls D g).params.length = (S.record Φ b g).nparams ∧ (S.groupAt Φ b ls D g).levels.length = (S.record Φ b g).params.length := by
  have h0 : (varsAt D 0 S.np).length = b.nparams := by simp [varsAt, h.nparams]
  cases g with
  | zero => exact ⟨h0, hl⟩
  | succ g =>
    rw [groupAt, record]
    cases hJ : S.insts[g]? with
    | none => exact ⟨h0, hl⟩
    | some J => simpa using h.inst g J hJ

theorem typeAt_opn (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np)
    (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length) (g : Nat) {t : IndType} (ht : t ∈ (S.record Φ b g).types) :
    (restIn (S.groupAt Φ b ls σ.length g) t.params t.type).opn σ = ((S.open_ (b := b)).group Φ b ls Ds g).typeAt t := by
  have h1 := (h.record g).type t ht
  rw [restIn_opn, GroupAt.typeAt, S.groupAt_opn h.toInstsOK hDl hDs hD]
  · rw [groupAt_block, (S.groupAt_size h hl g).1]
  · rw [groupAt_block]; exact h1.1
  · rw [groupAt_block, (S.groupAt_size h hl g).1]; exact h1.2

theorem ctorAt_opn (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np)
    (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length) (g : Nat) {t : IndType} (ht : t ∈ (S.record Φ b g).types) {q : Ctor}
    (hq : q ∈ (S.record Φ b g).ctorsOf t.name) :
    (restIn (S.groupAt Φ b ls σ.length g) q.params q.type).opn σ = ((S.open_ (b := b)).group Φ b ls Ds g).ctorAt q := by
  have h1 := (h.record g).ctor t ht q hq
  rw [restIn_opn, GroupAt.ctorAt, S.groupAt_opn h.toInstsOK hDl hDs hD]
  · rw [groupAt_block, (S.groupAt_size h hl g).1]
  · rw [groupAt_block]; exact h1.1
  · rw [groupAt_block, (S.groupAt_size h hl g).1]; exact h1.2.1

theorem argsAt_atoms {ts : List Tree} (h : ∀ t ∈ ts, t.atoms = ∅) (i : Nat) : (argsAt ts i).atoms = ∅ := by
  unfold argsAt
  cases h1 : ts.reverse[i]? with
  | none => rfl
  | some t => exact h t (List.mem_reverse.mp (List.mem_of_getElem? h1))

theorem restIn_atoms (h : S.InstsOK Φ b) {D : Nat} (g : Nat) {qs : List Name} {t : Tree} (ht : ((S.record Φ b g).rest t).atoms = ∅) :
    (restIn (S.groupAt Φ b ls D g) qs t).atoms = ∅ := by
  rw [restIn, groupAt_block]
  exact Tree.put_atoms (argsAt_atoms (S.groupAt_atoms h g)) _ ((Tree.instL_atoms _).trans ht) _

theorem _root_.Soulgem.ParamAtoms.append {σ : List (Nat × Tree)} {Ds : List Tree} (h : ParamAtoms σ Ds) (τ : List (Nat × Tree)) : ParamAtoms (τ ++ σ) Ds := fun p D hp => by
  rw [atomsOf_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (h p D hp)).1]
  exact h p D hp

theorem classAt_opn (h : S.InstsOK Φ b) {σ τ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds)
    (hD : S.np ≤ σ.length) {k : Nat × Nat} {t : IndType} (ht : (S.record Φ b k.1).types[k.2]? = some t) {n : Nat} (hn : τ.length = n) :
    (S.classAt Φ b ls (σ.length + n) k (varsAt (σ.length + n) σ.length n)).opn (τ ++ σ) =
      (Tree.const t.name ((S.open_ (b := b)).group Φ b ls Ds k.1).levels).apps (((S.open_ (b := b)).group Φ b ls Ds k.1).params ++ atomsOf τ) := by
  subst hn
  have h1 := S.groupAt_opn h (ls := ls) hDl (hDs.append τ) (by simp; omega) k.1
  have e : (τ ++ σ).length = σ.length + τ.length := by simp; omega
  rw [e] at h1
  have h2 := opn_new (σ := σ) (τ := τ)
  rw [e] at h2
  rw [classAt, Tree.opn_apps, List.map_append, h2, ← h1, typeAt, List.getD_eq_getElem?_getD, ht]
  rfl

theorem classAt_atoms (h : S.InstsOK Φ b) {D : Nat} {k : Nat × Nat} {is : List Tree} (his : ∀ t ∈ is, t.atoms = ∅) :
    (S.classAt Φ b ls D k is).atoms = ∅ :=
  Tree.atoms_apps_nil rfl fun t ht => (List.mem_append.mp ht).elim (S.groupAt_atoms h _ t) (his t)

theorem typeAt_eq {k : Nat × Nat} {t : IndType} (ht : (S.record Φ b k.1).types[k.2]? = some t) : S.typeAt Φ b k = t := by
  rw [typeAt, List.getD_eq_getElem?_getD, ht]; rfl

theorem typeRest_ok (h : RecordsOK S Φ b) {k : Nat × Nat} {t : IndType} (ht : (S.record Φ b k.1).types[k.2]? = some t) :
    (S.typeRest Φ b k t).atoms = ∅ := by
  unfold typeRest
  split
  · rw [List.getD_eq_getElem?_getD]
    cases h1 : S.own[k.2]? with
    | none => rfl
    | some A => exact (h.ownReads A (List.mem_of_getElem? h1)).1
  · exact ((h.record k.1).type t (List.mem_of_getElem? ht)).1

theorem typeIn_eq {D : Nat} (k : Nat × Nat) (t : IndType) :
    ∃ qs us W, S.typeIn Φ b ls D k t = ((S.typeRest Φ b k t).instL qs us).put W 0 ∧
      ((∀ t ∈ (S.groupAt Φ b ls D k.1).params, t.atoms = ∅) → ∀ i, (W i).atoms = ∅) := by
  unfold typeIn typeRest
  split
  · exact ⟨_, _, _, rfl, fun _ => argsAt_atoms varsAt_atoms⟩
  · rw [restIn, groupAt_block]
    exact ⟨_, _, _, rfl, argsAt_atoms⟩

theorem typeIn_opn (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np)
    (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length) {k : Nat × Nat} {t : IndType} (ht : (S.record Φ b k.1).types[k.2]? = some t) :
    (S.typeIn Φ b ls σ.length k t).opn σ = (S.open_ (b := b)).typeTree Φ b ls Ds k t := by
  unfold typeIn Skel.typeTree
  split
  · next h0 =>
    rw [h0] at ht
    have hs : k.2 < S.own.length := by rw [h.own]; exact (List.getElem?_eq_some_iff.mp ht).1
    have h1 := List.getElem?_eq_getElem hs
    obtain ⟨h2, h3⟩ := h.ownReads _ (List.getElem_mem hs)
    obtain ⟨x, h4, -, h5⟩ := S.own_opn h.toInstsOK (ls := ls) hDl hDs hD h1 h2 h3
    rw [h4, Option.getD_some, h5, List.getD_eq_getElem?_getD, h1, Option.getD_some]
  · exact S.typeAt_opn h hl hDl hDs hD k.1 (List.mem_of_getElem? ht)

theorem indices_open (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {σ : List (Nat × Tree)} (hσ : Tree.Low σ)
    {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length) {k : Nat × Nat} {t : IndType}
    (hk : k ∈ S.classes Φ b) (ht : (S.record Φ b k.1).types[k.2]? = some t) {B : Tree} (hB : B.atoms = ∅) :
    ((S.typeIn Φ b ls σ.length k t).atEnd .pi t.nindices fun _ => B).atoms = ∅ ∧
    ∃ ds, Peel .pi (((S.typeIn Φ b ls σ.length k t).atEnd .pi t.nindices fun _ => B).opn σ)
        (nv σ.length t.nindices) ds (B.opn (nv σ.length t.nindices ++ σ)) ∧
      SameCut t.nindices (((S.typeIn Φ b ls σ.length k t).atEnd .pi t.nindices fun _ => B).opn σ)
        ((S.open_ (b := b)).typeTree Φ b ls Ds k t) := by
  obtain ⟨x, hx⟩ := h.indices k hk t ht
  obtain ⟨qs, us, W, e, hW⟩ := S.typeIn_eq (Φ := Φ) (b := b) (ls := ls) (D := σ.length) k t
  have h2 := Tree.cut_put W (d := 0) (Tree.cut_instL (ps := qs) (ls := us) (f := x.1) (r := x.2) hx)
  have h6 : (S.typeIn Φ b ls σ.length k t).atoms = ∅ := by
    rw [e]; exact Tree.put_atoms (hW (S.groupAt_atoms h.toInstsOK _)) _ ((Tree.instL_atoms _).trans (S.typeRest_ok h ht)) _
  rw [← e] at h2
  obtain ⟨h3, ds, h4, -, h5⟩ := Tree.tele_open (c := .pi) (.inl rfl) h2 h6 (g := fun _ => B) hB hσ
  rw [← S.typeIn_opn h hl hDl hDs hD ht]
  exact ⟨h3, _, h4, h5⟩

theorem fresh_param (h : S.InstsOK Φ b) {σ : List (Nat × Tree)} (hσ : Tree.Low σ) {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds)
    (hD : S.np ≤ σ.length) (g : Nat) {y : Nat × Tree} (hy : σ.length ≤ y.1) : ∀ p ∈ ((S.open_ (b := b)).group Φ b ls Ds g).params, y ∉ p.atoms := by
  intro p hp hp'
  rw [← S.groupAt_opn h (ls := ls) hDl hDs hD g] at hp
  simp only [GroupAt.opn, List.mem_map] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  have := hσ.close (S.groupAt_atoms h g p hp) hp'
  omega

theorem motiveAt_opn (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) (u : RawLevel) {σ : List (Nat × Tree)} (hσ : Tree.Low σ)
    {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds) {j : Nat} (hj : σ.length = S.np + j) {k : Nat × Nat} {t : IndType}
    (hk : k ∈ S.classes Φ b) (ht : (S.record Φ b k.1).types[k.2]? = some t) : (S.motiveAt Φ b ls u j k).atoms = ∅ ∧
    MotiveSyn t.nindices u t.name ((S.open_ (b := b)).group Φ b ls Ds k.1).levels ((S.open_ (b := b)).group Φ b ls Ds k.1).params
      ((S.open_ (b := b)).typeTree Φ b ls Ds k t) ((S.motiveAt Φ b ls u j k).opn σ) := by
  have hD : S.np ≤ σ.length := by omega
  obtain ⟨h1, ds, h2, h3⟩ := S.indices_open h hl hσ hDl hDs hD hk ht
    (B := .pi (S.classAt Φ b ls (σ.length + t.nindices) k (varsAt (σ.length + t.nindices) σ.length t.nindices)) (.sort u)) (by
      rw [Tree.atoms, S.classAt_atoms h.toInstsOK varsAt_atoms]; simp [Tree.atoms])
  have hM : S.motiveAt Φ b ls u j k = (S.typeIn Φ b ls σ.length k t).atEnd .pi t.nindices fun _ =>
      .pi (S.classAt Φ b ls (σ.length + t.nindices) k (varsAt (σ.length + t.nindices) σ.length t.nindices)) (.sort u) := by
    simp only [motiveAt, S.typeAt_eq ht, ← hj]
  rw [hM]
  refine ⟨h1, ⟨h3, nv σ.length t.nindices, ds, ?_, nv_length _ _, nv_nodup _ _,
    fun y hy => S.fresh_param h.toInstsOK hσ hDl hDs hD k.1 (nv_mem hy).1⟩⟩
  rw [← S.classAt_opn h.toInstsOK (ls := ls) hDl hDs hD ht (nv_length σ.length t.nindices)]
  exact h2

end DSkel

end Soulgem
