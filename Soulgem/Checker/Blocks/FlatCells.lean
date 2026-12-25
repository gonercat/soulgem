module

public import Soulgem.Checker.Blocks.FlatProg
public import Soulgem.Checker.Blocks.RecNum
public import Soulgem.Checker.Blocks.FlatMutual

@[expose] public section

namespace Soulgem

open Metalean

theorem Tree.put_apps_map (W : Nat → Tree) (d : Nat) : ∀ (as : List Tree) (f : Tree), (f.apps as).put W d = (f.put W d).apps (as.map (·.put W d))
  | [], _ => rfl
  | a :: as, f => put_apps_map W d as (.app f a)

theorem Tree.names_put_of {W : Nat → Tree} {n : Name} {i : Nat} (hn : n ∈ (W i).names) : ∀ {t : Tree} {d : Nat}, t.reads (d + i) → n ∈ (t.put W d).names
  | .bvar j, d, h => by
    obtain rfl : j = d + i := h
    rw [put, ite_eq_right (by omega), names_lift, Nat.add_sub_cancel_left]; exact hn
  | .app _ _, _, h => h.imp (names_put_of hn) (names_put_of hn)
  | .lam _ _, _, h | .pi _ _, _, h => h.imp (names_put_of hn) fun h => names_put_of hn (by rwa [Nat.add_right_comm] at h)
  | .letE _ _ _, _, h => h.elim (fun h => .inl (.inl (names_put_of hn h))) fun h => h.elim (fun h => .inl (.inr (names_put_of hn h)))
      fun h => .inr (names_put_of hn (by rwa [Nat.add_right_comm] at h))
  | .proj _ _ _, _, h => .inr (names_put_of hn h)

theorem Tree.reads_putL {ps : List Name} {ls : List RawLevel} {t : Tree} : ∀ {i}, (t.putL ps ls).reads i ↔ t.reads i := by
  induction t with
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact or_congr h1 h2
  | letE _ _ _ h1 h2 h3 => exact or_congr h1 (or_congr h2 h3)
  | proj _ _ _ h => exact h
  | _ => exact Iff.rfl

theorem RawBlock.run_range {α : Type} {R : α → Nat → Nat → Prop} {f : Nat → α} {h : Nat → Nat} : ∀ {n i : Nat}, (∀ j < n, R (f (i + j)) (h (i + j)) (h (i + j + 1))) →
    Run R ((List.range' i n).map f) (h i) (h (i + n))
  | 0, _, _ => .nil
  | n + 1, i, H => by
    rw [List.range'_succ, List.map_cons, show i + (n + 1) = i + 1 + n by omega]
    exact .cons (H 0 (Nat.succ_pos _)) (run_range fun j hj => by have := H (j + 1) (by omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this)

namespace R.Blk

variable {Φ : Table} {M : Mem} {T : Nat → Option Tree} {b : Nat → Nat} {q X q' V : Nat} {r : RawBlock} {D : Set Name} {c n : Name} {us : List RawLevel}

def flatSkel (T : Nat → Option Tree) (b : Nat → Nat) (q' : Nat) : DSkel := { skelAt T b q' with eta := [] }

abbrev ownCell (b : Nat → Nat) (q p : Nat) : Nat := b (q + 4) + 16 * p

def rootTrees (T : Nat → Option Tree) (b : Nat → Nat) (k q' p : Nat) : List Tree :=
  (List.range (b (ownCell b q' p + 3))).map fun i => tmAt T (rootAt b k (ctorCell b (ownCell b q' p) i))

structure FlatTerms (T : Nat → Option Tree) (b : Nat → Nat) (q' : Nat) (ps : List Name) : Prop where
  types : ∀ p < b (q' + 3), (tmAt T (b (ownCell b q' p))).levelsIn ps
  ctors : ∀ p < b (q' + 3), ∀ i < b (ownCell b q' p + 3), let e := ctorCell b (ownCell b q' p) i
    (tmAt T (b (e + 6))).levelsIn ps ∧ tmAt T (b (e + 3)) = (Tree.bvar (b e + (b (q' + 3) - 1 - p))).apps (argsOf (b (ownCell b q' p + 1)) (tmAt T (b (e + 3))))

section
variable (L : Linked Φ M T b q r) (HH : HeadSays M b q)
include L HH

theorem class_cell {p g s : Nat} (h : ((skelAt T b q).classes Φ r)[p]? = some (g, s)) :
    g ≤ b (q + 6) ∧ s < groupCount b q g ∧ p = offAt b q g + s ∧ p < b (q + 9) := by
  have hm := List.mem_of_getElem? h
  obtain ⟨h1, h2⟩ := L.mem_classes hm
  have e : (skelAt T b q).insts.length = b (q + 6) := by simp [skelAt]
  refine ⟨h1, h2, (nodup_idx DSkel.classes_nodup h).symm.trans ((counts L HH).class_idx (e ▸ h1) h2), ?_⟩
  rw [← classes_length L HH]; exact (List.getElem?_eq_some_iff.mp h).1

theorem cell_class {g s : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) : ((skelAt T b q).classes Φ r)[offAt b q g + s]? = some (g, s) := by
  have e : (skelAt T b q).insts.length = b (q + 6) := by simp [skelAt]
  exact (counts L HH).class_at (e ▸ hg) hs

theorem first_off {g : Nat} (hg : g ≤ b (q + 6)) : (skelAt T b q).first Φ r g = offAt b q g := by
  have e : (skelAt T b q).insts.length = b (q + 6) := by simp [skelAt]
  have h0 := (L.record hg).pos
  have h1 := DSkel.class_get' (S := skelAt T b q) (Φ := Φ) (b := r) (g := g) (s := 0) (e ▸ hg) (by rw [(L.record hg).length]; exact h0)
  exact Nat.add_right_cancel ((nodup_idx DSkel.classes_nodup h1).symm.trans (nodup_idx DSkel.classes_nodup (cell_class L HH hg h0)))

end

section
variable {v : RawLevel} {κ : Nat → Option (Nat × Nat)} (L : Linked Φ M T b q r) (HH : HeadSays M b q) (Y : FlatSays Φ T b M n q X q' V κ)
  (C : ∀ g < b (q + 6), ∃ c qs ls, LevNames M b T (b (q + 7) + 16 * g) c qs ls ∧ qs.Nodup)
include L HH Y C

omit L in
theorem links {g s : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) : let t := groupTypes b q g + 16 * s; let p := ownCell b q' (offAt b q g + s)
    (b (p + 1) = b (t + 1) ∧ b (p + 3) = b (t + 3)) ∧ ∀ i < b (t + 3), CtorLink T b q (ctorCell b t i) (ctorCell b p i) := by
  cases g with
  | zero =>
    rw [HH.sums.zero.1, Nat.zero_add]
    obtain ⟨-, h1⟩ := Y.own s hs
    exact ⟨h1.nums, fun i hi => (h1.ctors i hi).1⟩
  | succ g =>
    obtain ⟨c, qs, ls, K, nd⟩ := C g hg
    have h1 := (Y.conts g hg c qs ls K).types nd
    exact ⟨(h1 s hs).nums, fun i hi => ((h1 s hs).ctors i hi).1⟩

omit L HH C in
theorem flat_len : (flatSkel T b q').own.length = b (q + 9) := by simp [flatSkel, skelAt, ownAt, Y.nums.2.2.2.1]

omit L HH C Y in
theorem flat_ctors {p : Nat} (hp : p < b (q' + 3)) : (flatSkel T b q').ctors[p]? = some ((List.range (b (ownCell b q' p + 3))).map fun i =>
    ctorAt T b (b (ownCell b q' p + 1)) (ctorCell b (ownCell b q' p) i)) := by
  simp [flatSkel, skelAt, eachCtor, hp]

omit C in
theorem class_lt {g s : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) : offAt b q g + s < b (q' + 3) := by
  rw [Y.nums.2.2.2.1]; exact (class_cell L HH (cell_class L HH hg hs)).2.2.2

theorem ctorTree_cell (Z : FlatTerms T b q' r.params) {g s i : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) (hi : i < b (ownCell b q' (offAt b q g + s) + 3)) :
    (flatSkel T b q').ctorTree (offAt b q g + s) (ctorAt T b (b (ownCell b q' (offAt b q g + s) + 1)) (ctorCell b (ownCell b q' (offAt b q g + s)) i)) =
      tmAt T (b (ctorCell b (ownCell b q' (offAt b q g + s)) i + 6)) := by
  have hp := class_lt L HH Y hg hs
  obtain ⟨h1, h2⟩ := links HH Y C hg hs
  rw [(h2 i (h1.2 ▸ hi)).whole, (Z.ctors _ hp i hi).2, DSkel.ctorTree, ctorAt_length, flat_len Y, Y.nums.2.2.2.1]
  rfl

omit L in
theorem roots {g s : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) : ∀ i < b (groupTypes b q g + 16 * s + 3), let a := rootAt b (b (X + 16)) (ctorCell b (ownCell b q' (offAt b q g + s)) i)
    (T a).isSome ∧ Unmarks n (tmAt T a) (tmAt T (b (ctorCell b (ownCell b q' (offAt b q g + s)) i + 6))) := by
  cases g with
  | zero =>
    rw [HH.sums.zero.1, Nat.zero_add]
    intro i hi
    obtain ⟨-, _, _, -, h, -⟩ := (Y.own s hs).2.ctors i hi
    exact ⟨h.1, h.2.1⟩
  | succ g =>
    obtain ⟨c, qs, ls, K, nd⟩ := C g hg
    intro i hi
    obtain ⟨-, _, -, h⟩ := (((Y.conts g hg c qs ls K).types nd s hs).ctors i hi)
    exact ⟨h.1, h.2.1⟩

theorem flat_scans (hκ : κ = (skelAt T b q).flatClass (flatSkel T b q') Φ r)  :
    ∃ N : Nat → Nat, N 0 = 0 ∧ N ((skelAt T b q).insts.length + 1) = (skelAt T b q).insts.length ∧ ∀ g ≤ (skelAt T b q).insts.length, g ≤ N g ∧
      RawBlock.Run (RawBlock.Run (RawBlock.Scans Φ.typeRecord ((skelAt T b q).flatClass (flatSkel T b q') Φ r) 0)) ((skelAt T b q).flatCtors Φ r (rootTrees T b (b (X + 16)) q') g) (N g) (N (g + 1)) := by
  have e : (skelAt T b q).insts.length = b (q + 6) := by simp [skelAt]
  obtain ⟨z1, z2, z3⟩ := Y.known
  rw [e, ← hκ]
  refine ⟨fun g => b (b (X + 7) + moAt b q (offAt b q g)), by dsimp only; rw [HH.sums.zero.1, HH.sums.zero.2]; exact z1, by dsimp only; rw [HH.total]; exact z2, fun g hg => ⟨?_, ?_⟩⟩
  · cases g with
    | zero => exact Nat.zero_le _
    | succ g => exact z3 g hg
  dsimp only
  rw [HH.sums.offs g hg, DSkel.flatCtors, (L.record hg).length, first_off L HH hg, List.range_eq_range']
  have := RawBlock.run_range (R := RawBlock.Run (RawBlock.Scans Φ.typeRecord κ 0)) (n := groupCount b q g) (i := 0) (h := fun s => b (b (X + 7) + moAt b q (offAt b q g + s)))
    (f := fun s => rootTrees T b (b (X + 16)) q' (offAt b q g + s)) fun s hs => ?_
  · simpa using this
  simp only [Nat.zero_add]
  have hp := class_lt L HH Y hg hs
  obtain ⟨h1, h2⟩ := links HH Y C hg hs
  rw [← Nat.add_assoc, HH.sums.mos g hg s hs, rootTrees, List.range_eq_range',
    show ctorCount b (groupTypes b q g) s = b (ownCell b q' (offAt b q g + s) + 3) from h1.2.symm]
  have := RawBlock.run_range (R := RawBlock.Scans Φ.typeRecord κ 0) (n := b (ownCell b q' (offAt b q g + s) + 3)) (i := 0) (h := fun i => b (b (X + 7) + (moAt b q (offAt b q g + s) + i)))
    (f := fun i => tmAt T (rootAt b (b (X + 16)) (ctorCell b (ownCell b q' (offAt b q g + s)) i))) fun i hi => ?_
  · simpa using this
  simp only [Nat.zero_add]
  obtain ⟨j, k1, k2, k3, k4, k5⟩ := Y.roots _ hp i hi
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (roots HH Y C hg hs i (h1.2 ▸ hi)).1
  have := (Y.scan j k1 t (by rw [k2]; exact ht)).1
  rw [k3, k4, k5] at this
  rw [tmAt, ht]
  exact this

theorem flat_forms {g s i : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) (hi : i < ctorCount b (groupTypes b q g) s) :
    ((skelAt T b q).formsAt (g, s) i).map DForm.cls = ((flatSkel T b q').formsAt (0, offAt b q g + s) i).map fun φ => φ.cls.bind fun x => ((skelAt T b q).classes Φ r)[x.2]? := by
  have hp := class_lt L HH Y hg hs
  obtain ⟨h1, h2⟩ := links HH Y C hg hs
  have K := h2 i hi
  rw [formsAt_get hg hs hi, show (flatSkel T b q').formsAt (0, offAt b q g + s) i = (skelAt T b q').formsAt (0, offAt b q g + s) i from rfl,
    formsAt_get (q := q') (Nat.zero_le _) hp (show i < b (ownCell b q' (offAt b q g + s) + 3) from h1.2 ▸ hi)]
  refine List.ext_getElem? fun j => ?_
  simp only [ctorForms, List.map_map, List.getElem?_map]
  by_cases hj : j < b (ctorCell b (groupTypes b q g + 16 * s) i)
  · have hj' : j < b (ctorCell b (ownCell b q' (offAt b q g + s)) i) := K.count ▸ hj
    rw [List.getElem?_range hj, show (List.range (b (b (groupTypes b q' 0 + 16 * (offAt b q g + s) + 4) + 16 * i)))[j]? = some j from List.getElem?_range hj']
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    rcases K.forms j hj with ⟨k1, k2⟩ | ⟨g', s', k1, k2, k3, k4, k5⟩
    · refine k1.trans ?_
      rw [formAt_cls]
      have k2 : b (b (b (b (groupTypes b q' 0 + 16 * (offAt b q g + s) + 4) + 16 * i + 2) + j) + 4) = 0 := k2
      rw [k2]; rfl
    · refine k1.trans ?_
      rw [formAt_cls]
      have k2 : b (b (b (b (groupTypes b q' 0 + 16 * (offAt b q g + s) + 4) + 16 * i + 2) + j) + 4) = 1 := k2
      rw [k2]
      have := HH.sums.offs g' k3
      exact ((congrArg (((skelAt T b q).classes Φ r)[·]?) k4).trans (cell_class L HH k3 (by omega))).symm
  · rw [List.getElem?_eq_none (by simpa using Nat.not_lt.mp hj), List.getElem?_eq_none (by
      have := K.count
      simp only [List.length_range]
      exact Nat.not_lt.mp (this ▸ hj))]
    rfl

omit L HH Y C in
def argsCell (T : Nat → Option Tree) (b : Nat → Nat) (q J : Nat) : List Tree :=
  (paramsOf T b J).map (·.put (typesPut T b (b (q + 14) + b (q + 1)) (b (q + 3))) 0)

def markArgs (T : Nat → Option Tree) (b : Nat → Nat) (q X g : Nat) : List Tree :=
  (List.range (b (b (q + 7) + 16 * g + 1))).map fun i => tmAt T (b (b (b (X + 3) + 16 * g) + i))

def markedNests (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (q X : Nat) (r : RawBlock) : List Nest :=
  ((skelAt T b q).nests Φ r).mapIdx fun g K => ⟨K.block, K.levels, markArgs T b q X g⟩

variable (hS : (skelAt T b q).Facts Φ D c r) (O : OwnTerms T b q r)
include hS O

omit HH Y C hS in
theorem own_put : typesPut T b (b (q + 14) + b (q + 1)) (b (q + 3)) = ownPut r.typeNames r.params r.nparams := by
  have e : r.typeNames.length = b (q + 3) := by rw [RawBlock.typeNames, List.length_map]; exact (L.record (Nat.zero_le _)).length
  have h := typesPut_own (T := T) (b := b) (Ss := r.typeNames) (qs := r.params) (np := r.nparams) (V := b (q + 14) + b (q + 1)) fun s hs => O s (e ▸ hs)
  rwa [e] at h

omit HH Y C in
theorem nest_cell {g : Nat} {c' : Name} {ls : List RawLevel} {r' : RawBlock} (hg : g < b (q + 6)) (K : ContOk Φ r.params us T b (b (q + 7) + 16 * g) v c' ls r') :
    ((skelAt T b q).nests Φ r)[g]? = some ⟨r', ls, argsCell T b q (b (q + 7) + 16 * g)⟩ := by
  rw [DSkel.nests, List.getElem?_map, inst_get hg, Option.map_some, ← hS.np_eq, ← own_put L O, (inst_const K.head).1, (inst_const K.head).2, recordOf, K.decl]
  rfl

omit HH Y C O hS in
theorem lev_names {g : Nat} {c' : Name} {ls : List RawLevel} {r' : RawBlock} (hg : g < b (q + 6)) (K : ContOk Φ r.params us T b (b (q + 7) + 16 * g) v c' ls r') :
    LevNames M b T (b (q + 7) + 16 * g) c' r'.params ls := by
  have h := L.record (g := g + 1) hg
  have e : (skelAt T b q).record Φ r (g + 1) = r' := by
    rw [DSkel.record, inst_get hg]
    dsimp only
    rw [(inst_const K.head).1, recordOf, K.decl]
  rw [e] at h
  exact ⟨K.head, (rows_params h).1, K.levels, (h.typeWf 0 h.pos).params⟩

end

theorem args_put {W n i : Nat} {as : List Tree} (h : as = (List.range n).map fun i => tmAt T (b (W + i))) (hi : i < n) : as.reverse.getD i (.sort .zero) = typesPut T b W n i := by
  subst h
  rw [typesPut, ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hi)]
  simp only [List.length_map, List.length_range, List.getElem?_map]
  rw [List.getElem?_range (by omega)]
  rfl

theorem nest_rest {K : Nest} {W n : Nat} {R : Tree} {qs : List Name} (h : K.args = (List.range n).map fun i => tmAt T (b (W + i))) (hr : ∀ i, (K.block.rest R).reads i → i < n) :
    K.rest qs R = ((K.block.rest R).putL qs K.levels).put (typesPut T b W n) 0 :=
  Tree.put_congr fun i hi => args_put h (hr i (Tree.reads_putL.mp hi))

structure FlatHyp (Φ : Table) (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q X q' V : Nat) (r : RawBlock) (D : Set Name) (c : Name) (us : List RawLevel) : Prop where
  link : Linked Φ M T b q r
  head : HeadSays M b q
  says : FlatSays Φ T b M r.mark q X q' V ((skelAt T b q).flatClass (flatSkel T b q') Φ r)
  conts : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us T b (b (q + 7) + 16 * g) (lvAt T (b (q + 5))) c ls r' ∧ r'.params.Nodup
  facts : (skelAt T b q).Facts Φ D c r
  records : RecordsOK (skelAt T b q) Φ r
  owns : OwnTerms T b q r
  nums : ∀ g ≤ b (q + 6), NumsOk b M (groupCell b q g)
  terms : FlatTerms T b q' r.params
  decl : Φ.decl c = some (.block r)
  fresh : c ∉ D

namespace FlatHyp

variable (H : FlatHyp Φ M T b q X q' V r D c us)
include H

theorem levs : ∀ g < b (q + 6), ∃ c qs ls, LevNames M b T (b (q + 7) + 16 * g) c qs ls ∧ qs.Nodup := fun g hg =>
  have ⟨_, _, _, h, nd⟩ := H.conts g hg; ⟨_, _, _, lev_names H.link hg h, nd⟩

omit H in
theorem group_cell {g : Nat} {K : Nest} (h : ((skelAt T b q).groups Φ r)[g]? = some K) : g ≤ b (q + 6) ∧ K.block = (skelAt T b q).record Φ r g := by
  obtain ⟨h1, h2⟩ := DSkel.groups_get h
  exact ⟨by simpa [skelAt] using h2, h1⟩

theorem cont {g : Nat} (hg : g < b (q + 6)) : ∃ c' ls r', ContOk Φ r.params us T b (b (q + 7) + 16 * g) (lvAt T (b (q + 5))) c' ls r' ∧
    ((skelAt T b q).nests Φ r)[g]? = some ⟨r', ls, argsCell T b q (b (q + 7) + 16 * g)⟩ ∧ (markedNests Φ T b q X r)[g]? = some ⟨r', ls, markArgs T b q X g⟩ ∧
    ContTabs T b r.mark (b (q + 7) + 16 * g) (b (X + 3) + 16 * g) r'.params ls (ownPut r.typeNames r.params r.nparams) ∧
    ∀ s < b (b (q + 7) + 16 * g + 3), ContLink T b M r.mark (b (X + 16)) q (b (b (q + 7) + 16 * g + 1)) (b (b (X + 3) + 16 * g)) (b (b (q + 7) + 16 * g + 4) + 16 * s) (b (q' + 4) + 16 * (offAt b q (g + 1) + s))
      (b (V + (offAt b q (g + 1) + s))) r'.params ls (typesPut T b V (b (q + 9))) (ownPut r.typeNames r.params r.nparams)
      (typesPut T b (b (b (X + 3) + 16 * g)) (b (b (q + 7) + 16 * g + 1))) := by
  obtain ⟨c', ls, r', C, nd⟩ := H.conts g hg
  have h1 := H.says.conts g hg _ _ _ (lev_names H.link hg C)
  have h2 := nest_cell H.link H.facts H.owns hg C
  exact ⟨c', ls, r', C, h2, by rw [markedNests, List.getElem?_mapIdx, h2]; rfl, own_put H.link H.owns ▸ h1.tabs, own_put H.link H.owns ▸ h1.types nd⟩

theorem mark_type {g s : Nat} {K : Nest} (hK : (markedNests Φ T b q X r)[g]? = some K) (hs : s < b (b (q + 7) + 16 * g + 3)) :
    g < b (q + 6) ∧ K.type s = tmAt T (b (V + (offAt b q (g + 1) + s))) := by
  have hg : g < b (q + 6) := by
    have := (List.getElem?_eq_some_iff.mp hK).1
    simpa [markedNests, DSkel.nests, skelAt] using this
  obtain ⟨c', ls, r', C, -, h1, -, h2⟩ := H.cont hg
  cases hK.symm.trans h1
  obtain ⟨d, k1, k2⟩ := (h2 s hs).head
  have hl : s < r'.types.length := C.ntypes ▸ hs
  cases k1.symm.trans (C.type s _ (List.getElem?_eq_getElem hl)).2.2.1
  have : r'.typeNames.getD s .anonymous = (r'.types[s]).name := by simp [RawBlock.typeNames, List.getD_eq_getElem?_getD, hl]
  refine ⟨hg, ?_⟩
  rw [k2, Nest.type, this]
  rfl

theorem flatPut_cells : (skelAt T b q).flatPut (flatSkel T b q') Φ r (markedNests Φ T b q X r) = typesPut T b V (b (q + 9)) := by
  have hl := flat_len H.says
  funext i
  unfold DSkel.flatPut typesPut
  rw [hl]
  split
  · next hi =>
    obtain ⟨⟨g, s⟩, h⟩ : ∃ k, ((skelAt T b q).classes Φ r)[b (q + 9) - 1 - i]? = some k := ⟨_, List.getElem?_eq_getElem (by rw [classes_length H.link H.head]; omega)⟩
    obtain ⟨h1, h2, h3, -⟩ := class_cell H.link H.head h
    rw [DSkel.standsFor, h, h3]
    cases g with
    | zero =>
      rw [H.head.sums.zero.1, Nat.zero_add, (H.says.own s h2).1, H.owns s h2]
    | succ g =>
      obtain ⟨c', ls, r', C, -, k, -⟩ := H.cont h1
      rw [← (H.mark_type k h2).2]
      simp only [k, Option.map_some, Option.getD_some]
  · rfl

theorem flat_types : ∀ (p g s : Nat) J A, ((skelAt T b q).classes Φ r)[p]? = some (g + 1, s) → (skelAt T b q).insts[g]? = some J → J.group.own[s]? = some A →
    (flatSkel T b q').own[p]? = some (A.put (ownPut r.typeNames r.params (skelAt T b q).np) 0) := by
  intro p g s J A h hJ hA
  obtain ⟨hg, h2, rfl, h4⟩ := class_cell H.link H.head h
  have hp : offAt b q (g + 1) + s < b (q' + 3) := by rw [H.says.nums.2.2.2.1]; exact h4
  obtain ⟨c', ls, r', C, -, -, -, h3⟩ := H.cont hg
  cases hJ.symm.trans (inst_get hg)
  have h2 : s < b (b (q + 7) + 16 * g + 3) := h2
  obtain rfl : tmAt T (b (b (b (q + 7) + 16 * g + 4) + 16 * s)) = A := by simpa [instAt, ownAt, List.getElem?_range h2] using hA
  rw [← H.facts.np_eq, ← (h3 s h2).type]
  simp [flatSkel, skelAt, ownAt, hp]

theorem ctor_cell {p g s i : Nat} {z : Ctor} {C : DCtor} (h : ((skelAt T b q).classes Φ r)[p]? = some (g, s)) (hz : ((skelAt T b q).ctorsAt Φ r (g, s))[i]? = some z)
    (hC : DGroup.ctor ⟨(flatSkel T b q').own, (flatSkel T b q').ctors⟩ p i = some C) : g ≤ b (q + 6) ∧ s < groupCount b q g ∧ p = offAt b q g + s ∧ i < ctorCount b (groupTypes b q g) s ∧
      ctorOf M (ctorRow b (groupTypes b q g) s i) = z ∧ ((skelAt T b q).record Φ r g).types[s]? = some (typeOf M (typeRow b (groupTypes b q g) s)) ∧
      (((skelAt T b q).record Φ r g).ctorsOf (typeOf M (typeRow b (groupTypes b q g) s)).name)[i]? = some z ∧
      C = ctorAt T b (b (ownCell b q' p + 1)) (ctorCell b (ownCell b q' p) i) ∧
      (flatSkel T b q').ctorTree p C = tmAt T (b (ctorCell b (ownCell b q' p) i + 6)) := by
  obtain ⟨hg, hs, rfl, -⟩ := class_cell H.link H.head h
  have hp := class_lt H.link H.head H.says hg hs
  obtain ⟨n1, n2⟩ := links H.head H.says H.levs hg hs
  rw [H.link.ctorsAt (List.mem_of_getElem? h)] at hz
  obtain ⟨hi, hz⟩ := List.getElem?_eq_some_iff.mp hz
  have hi : i < ctorCount b (groupTypes b q g) s := by simpa using hi
  have hz : ctorOf M (ctorRow b (groupTypes b q g) s i) = z := by simpa using hz
  have hi' : i < b (ownCell b q' (offAt b q g + s) + 3) := n1.2 ▸ hi
  have eC : C = ctorAt T b (b (ownCell b q' (offAt b q g + s) + 1)) (ctorCell b (ownCell b q' (offAt b q g + s)) i) := by
    simp only [DGroup.ctor, flat_ctors hp, Option.bind_some, List.getElem?_map, List.getElem?_range hi', Option.map_some, Option.some.injEq] at hC
    exact hC.symm
  refine ⟨hg, hs, rfl, hi, hz, (H.link.record hg).type_get hs, ?_, eC, ?_⟩
  · rw [(H.link.record hg).ctorsOf hs, List.getElem?_map, List.getElem?_range hi, Option.map_some, hz]
  · rw [eC, ctorTree_cell H.link H.head H.says H.levs H.terms hg hs hi']

theorem root_ctor {p g s i : Nat} {G : Tree} (h : ((skelAt T b q).classes Φ r)[p]? = some (g, s)) (hG : (rootTrees T b (b (X + 16)) q' p)[i]? = some G) :
    ∃ C, DGroup.ctor ⟨(flatSkel T b q').own, (flatSkel T b q').ctors⟩ p i = some C ∧ G = tmAt T (rootAt b (b (X + 16)) (ctorCell b (ownCell b q' p) i)) := by
  obtain ⟨hg, hs, rfl, -⟩ := class_cell H.link H.head h
  have hp := class_lt H.link H.head H.says hg hs
  have hi : i < b (ownCell b q' (offAt b q g + s) + 3) := by have := (List.getElem?_eq_some_iff.mp hG).1; simpa [rootTrees] using this
  refine ⟨_, by simp only [DGroup.ctor, flat_ctors hp, Option.bind_some, List.getElem?_map, List.getElem?_range hi, Option.map_some]; rfl, ?_⟩
  simpa [rootTrees, List.getElem?_range hi] using hG.symm

theorem flat_marked : ∀ (p : Nat) k, ((skelAt T b q).classes Φ r)[p]? = some k → (rootTrees T b (b (X + 16)) q' p).length = ((flatSkel T b q').ctorTrees p).length ∧
    ∀ (i : Nat) G G₀, (rootTrees T b (b (X + 16)) q' p)[i]? = some G → ((flatSkel T b q').ctorTrees p)[i]? = some G₀ → G = G₀ ∨ G.unmark r.mark = G₀ ∧ G.FreeFns r.mark := by
  rintro p ⟨g, s⟩ h
  obtain ⟨hg, hs, rfl, -⟩ := class_cell H.link H.head h
  have hp := class_lt H.link H.head H.says hg hs
  have e : (flatSkel T b q').ctorTrees (offAt b q g + s) = (List.range (b (ownCell b q' (offAt b q g + s) + 3))).map fun i =>
      (flatSkel T b q').ctorTree (offAt b q g + s) (ctorAt T b (b (ownCell b q' (offAt b q g + s) + 1)) (ctorCell b (ownCell b q' (offAt b q g + s)) i)) := by
    rw [DSkel.ctorTrees, List.getD_eq_getElem?_getD, flat_ctors hp, Option.getD_some, List.map_map]; rfl
  refine ⟨by simp [rootTrees, e], fun i G G₀ h1 h2 => ?_⟩
  have hi : i < b (ownCell b q' (offAt b q g + s) + 3) := by have := (List.getElem?_eq_some_iff.mp h1).1; simpa [rootTrees] using this
  simp only [rootTrees, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h1
  simp only [e, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h2
  rw [ctorTree_cell H.link H.head H.says H.levs H.terms hg hs hi] at h2
  subst h1 h2
  exact (roots H.head H.says H.levs hg hs i ((links H.head H.says H.levs hg hs).1.2 ▸ hi)).2.imp id fun h => ⟨((Tree.putL_nil _ _).symm.trans h.1.symm), h.2 _ rfl⟩

theorem flat_ctorsOK : ∀ (p : Nat) k (i : Nat) z C, ((skelAt T b q).classes Φ r)[p]? = some k → ((skelAt T b q).ctorsAt Φ r k)[i]? = some z →
    DGroup.ctor ⟨(flatSkel T b q').own, (flatSkel T b q').ctors⟩ p i = some C → C.fields.length = z.nfields ∧
      ((skelAt T b q).formsAt k i).map DForm.cls = ((flatSkel T b q').formsAt (0, p) i).map fun φ => φ.cls.bind fun x => ((skelAt T b q).classes Φ r)[x.2]? := by
  rintro p ⟨g, s⟩ i z C h hz hC
  obtain ⟨hg, hs, rfl, hi, hz, -, -, rfl, -⟩ := H.ctor_cell h hz hC
  refine ⟨?_, flat_forms H.link H.head H.says H.levs hg hs hi⟩
  rw [ctorAt_length, ← ((links H.head H.says H.levs hg hs).2 i hi).count, ← hz]
  have := H.nums g hg s (by cases g <;> exact hs)
  cases g <;> exact (this.2 i hi).1.symm

omit H in
theorem rest_cut {r' : RawBlock} {z : Ctor} {j n : Nat} {u : Tree} (hz : ctorOf M j = z) (hn : n = r'.nparams) (h : RestAt M n j u) : r'.rest z.type = u := by
  subst hn
  obtain ⟨x, hx⟩ := h
  have hx : z.type.cut r'.nparams = some (x, u) := hz ▸ hx
  rw [RawBlock.rest, hx]; rfl

theorem flat_own : ∀ (s i : Nat) z G, s < r.types.length → ((skelAt T b q).ctorsAt Φ r (0, s))[i]? = some z → (rootTrees T b (b (X + 16)) q' s)[i]? = some G →
    (G.put ((skelAt T b q).flatPut (flatSkel T b q') Φ r (markedNests Φ T b q X r)) 0).unmark r.mark = r.rest z.type := by
  intro s i z G hs hz hG
  have hs' : s < groupCount b q 0 := Nat.lt_of_lt_of_eq hs (H.link.record (Nat.zero_le _)).length
  have h := cell_class (T := T) H.link H.head (Nat.zero_le _) hs'
  rw [H.head.sums.zero.1, Nat.zero_add] at h
  obtain ⟨C, hC, rfl⟩ := H.root_ctor h hG
  obtain ⟨-, -, -, hi, hz, ht, hk, -, -⟩ := H.ctor_cell h hz hC
  obtain ⟨-, u, v, h2, ⟨-, -, e⟩, h3⟩ := (H.says.own s hs').2.ctors i hi
  have hnp : b (q + 1) = r.nparams := by rw [H.facts.np_eq]; simp [DSkel.np, skelAt, tele_len]
  have h4 := rest_cut (r' := r) hz hnp h2
  have h5 := H.facts.unmarked_own H.decl H.fresh ht hk
  rw [H.flatPut_cells, e, h4]
  rw [h4] at h5
  rcases h3 with h3 | h3
  · rw [h3]; exact Tree.unmark_self _ h5
  · rw [h3.1]; exact (Tree.putL_nil _ _).symm

theorem flat_texts : ∀ (p g s i : Nat) K z G, ((skelAt T b q).classes Φ r)[p]? = some (g + 1, s) → (markedNests Φ T b q X r)[g]? = some K → ((skelAt T b q).ctorsAt Φ r (g + 1, s))[i]? = some z →
    (rootTrees T b (b (X + 16)) q' p)[i]? = some G →
      K.rest z.params z.type = G.put ((skelAt T b q).flatPut (flatSkel T b q') Φ r (markedNests Φ T b q X r)) 0 := by
  intro p g s i K z G h hK hz hG
  obtain ⟨C, hC, rfl⟩ := H.root_ctor h hG
  obtain ⟨hg, hs, rfl, hi, hz, ht, hk, -, -⟩ := H.ctor_cell h hz hC
  obtain ⟨c', ls, r', C', hn, h1, A, h3⟩ := H.cont hg
  cases hK.symm.trans h1
  have hr : (skelAt T b q).record Φ r (g + 1) = r' := (DSkel.groups_get (g := g + 1) hn).1.symm
  rw [hr] at ht hk
  obtain ⟨-, u, h4, -, -, h5⟩ := (h3 s hs).ctors i hi
  have h6 := rest_cut (r' := r') hz C'.nparams.symm h4
  obtain ⟨-, low, -⟩ := (hr ▸ H.records.record (g + 1)).ctor _ (List.mem_of_getElem? ht) z (List.mem_of_getElem? hk)
  rw [H.flatPut_cells, (C'.ctor s _ i z ht hk).1]
  refine (nest_rest (K := ⟨r', ls, markArgs T b q X g⟩) rfl fun i hi => C'.nparams ▸ low i hi).trans ?_
  rw [show (⟨r', ls, markArgs T b q X g⟩ : Nest).block.rest z.type = u from h6]
  exact h5.symm

theorem flat_marks : List.Forall₂ (fun K' K => K'.block = K.block ∧ K'.levels = K.levels ∧ K'.args.map (·.unmark r.mark) = K.args) (markedNests Φ T b q X r) ((skelAt T b q).nests Φ r) := by
  refine List.forall₂_iff_get.mpr ⟨by simp [markedNests], fun g h1 h2 => ?_⟩
  have hg : g < b (q + 6) := by simpa [DSkel.nests, skelAt] using h2
  obtain ⟨c', ls, r', C, e1, e2, A, -⟩ := H.cont hg
  rw [List.get_eq_getElem, List.get_eq_getElem, Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans e2), Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans e1)]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [markArgs, argsCell, paramsOf, List.map_map, List.map_map, own_put H.link H.owns]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rcases (A.args i hi).1 with h | h
  · have := H.facts.unmarked_param H.decl H.fresh (List.mem_of_getElem? (inst_get hg)) (List.mem_map_of_mem (List.mem_range.mpr hi)) r.nparams
    simp only [Function.comp_apply]
    rw [h]
    exact Tree.unmark_self _ this
  · exact ((Tree.putL_nil _ _).symm.trans h.1.symm)

theorem flat_apart : (markedNests Φ T b q X r).Pairwise fun K K' => K.type 0 ≠ K'.type 0 := by
  refine List.pairwise_iff_getElem.mpr fun g h hg hh hlt => ?_
  have k : ∀ g < (markedNests Φ T b q X r).length, 0 < b (b (q + 7) + 16 * g + 3) := fun g hg =>
    (H.link.record (g := g + 1) (Nat.succ_le_of_lt (by simpa [markedNests, DSkel.nests, skelAt] using hg))).pos
  obtain ⟨g1, e1⟩ := H.mark_type (List.getElem?_eq_getElem hg) (k g hg)
  obtain ⟨g2, e2⟩ := H.mark_type (List.getElem?_eq_getElem hh) (k h hh)
  rw [e1, e2]
  exact H.says.apart g g1 h g2 hlt

theorem flat_named : ∀ K ∈ (skelAt T b q).nests Φ r, ∃ a ∈ K.args, ∃ n ∈ r.typeNames, n ∈ a.names := by
  intro K hK
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hK
  have g1 : g < b (q + 6) := (group_cell (g := g + 1) hg).1
  obtain ⟨c1, l1, r1, C1, e1, -⟩ := H.cont g1
  cases hg.symm.trans e1
  obtain ⟨a, ha, i, hi, hr⟩ := H.says.named g g1
  have hn : r.typeNames.length = b (q + 3) := by rw [RawBlock.typeNames, List.length_map]; exact (H.link.record (Nat.zero_le _)).length
  have hs : b (q + 3) - 1 - i < r.typeNames.length := by omega
  refine ⟨_, List.mem_map_of_mem ha, r.typeNames[b (q + 3) - 1 - i], List.getElem_mem hs, Tree.names_put_of (i := i) ?_ (by rwa [Nat.zero_add])⟩
  rw [typesPut, ite_eq_left hi, H.owns _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
  exact Tree.mem_names_apps.mpr (.inl rfl)

theorem flat : (skelAt T b q).Flat (flatSkel T b q') Φ r (markedNests Φ T b q X r) (rootTrees T b (b (X + 16)) q') where
  params := by have := H.says.nums; simp [flatSkel, skelAt, this.1, this.2.1]
  level := by have := H.says.nums; simp [flatSkel, skelAt, this.2.2.1]
  insts := by have := H.says.nums; simp [flatSkel, skelAt, this.2.2.2.2]
  eta s := by simp [flatSkel]
  count := by rw [flat_len H.says, classes_length H.link H.head]
  own s hs := by
    have hs : s < b (q + 3) := Nat.lt_of_lt_of_eq hs (H.link.record (Nat.zero_le _)).length
    have h1 := class_lt H.link H.head H.says (Nat.zero_le _) hs
    rw [H.head.sums.zero.1, Nat.zero_add] at h1
    simp [flatSkel, skelAt, ownAt, hs, h1, (H.says.own s hs).2.same]
  indices := by
    rintro p ⟨g, s⟩ h
    obtain ⟨hg, hs, rfl, -⟩ := class_cell H.link H.head h
    have hp := class_lt H.link H.head H.says hg hs
    refine ⟨teleAt T b (b (ownCell b q' (offAt b q g + s) + 2)) (b (ownCell b q' (offAt b q g + s) + 1)), by simp [flatSkel, skelAt, hp], ?_⟩
    rw [H.link.typeAt (List.mem_of_getElem? h), tele_len, (links H.head H.says H.levs hg hs).1.1]
    have := H.nums g hg s (by cases g <;> exact hs)
    cases g <;> exact this.1.symm
  nctors := by
    rintro p ⟨g, s⟩ h
    obtain ⟨hg, hs, rfl, -⟩ := class_cell H.link H.head h
    refine ⟨_, flat_ctors (class_lt H.link H.head H.says hg hs), ?_⟩
    rw [H.link.ctorsAt (List.mem_of_getElem? h), List.length_map, List.length_map, List.length_range, List.length_range]
    exact (links H.head H.says H.levs hg hs).1.2
  types := H.flat_types
  ctors := H.flat_ctorsOK
  marked := H.flat_marked
  ownTexts := H.flat_own
  texts := H.flat_texts
  scans := flat_scans H.link H.head H.says H.levs rfl
  marks := H.flat_marks
  apart := H.flat_apart
  named := H.flat_named

end FlatHyp

end R.Blk

end Soulgem
