module

public import Soulgem.Rules.Connect.Hyps

/-! **The recursors that the program generates are those of the rules.** -/

@[expose] public section

set_option autoImplicit false
attribute [-instance] Soulgem.instDecidableNodupName_soulgem

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term Laws
open Soulgem (RawLevel Tree RawBlock Table DSkel DForm GroupAt varsAt argsAt)

/-! ### Classes and minor premises in one order -/

theorem nodup_pairs {α : Type} {n : α → Nat} {l : List α} (h : l.Nodup) : (l.flatMap fun k => (List.range (n k)).map (k, ·)).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun k _ => List.pairwise_map.2 ((List.nodup_range (n := n k)).imp fun h e => h (Prod.mk.inj e).2), h.imp fun h x hx y hy e => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
  exact h (Prod.mk.inj e).1

theorem foldr_eq {d : Term → Term → Term} {Δ Δ' : Tele} {t t' : Term} (h : Δ = Δ') (h' : t = t') : Δ.foldr d t = Δ'.foldr d t' := by rw [h, h']

theorem idxOf_get {α : Type} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) {i : Nat} {a : α} (e : l[i]? = some a) : l.idxOf a = i := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact h.idxOf_getElem i h1

theorem ctor_list {β : Type} {nc : β → Nat} : ∀ {ks : List β} {fs : List Family} {n : Nat}, ks.length = fs.length →
    (∀ (j : Nat) k f, ks[j]? = some k → fs[j]? = some f → nc k = f.ctors.length) →
    ∃ l : List (β × Nat × Nat × Family × Ctor), (ks.flatMap fun k => (List.range (nc k)).map (k, ·)) = l.map (fun x => (x.1, x.2.1)) ∧
      ((fs.zipIdx n).flatMap fun (f, j) => f.ctors.map fun c => (j, f, c)) = l.map (·.2.2) ∧
      ∀ x ∈ l, ∃ i, x.2.2.1 = n + i ∧ ks[i]? = some x.1 ∧ fs[i]? = some x.2.2.2.1 ∧ x.2.2.2.1.ctors[x.2.1]? = some x.2.2.2.2
  | [], [], _, _, _ => ⟨[], rfl, rfl, nofun⟩
  | k :: ks, f :: fs, n, hl, h => by
    obtain ⟨l, h1, h2, h3⟩ := ctor_list (n := n + 1) (Nat.succ.inj hl) fun j k f hk hf => h (j + 1) k f hk hf
    refine ⟨(f.ctors.zipIdx.map fun x => (k, x.2, n, f, x.1)) ++ l, ?_, ?_, fun x hx => ?_⟩
    · rw [List.flatMap_cons, List.map_append, h1, h 0 k f rfl rfl]
      congr 1
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < f.ctors.length <;> simp [hi]
    · rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, h2]
      congr 1
      refine List.ext_getElem? fun i => ?_
      simp [List.getElem?_zipIdx, Option.map_map, Function.comp_def]
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨⟨C, c⟩, h4, rfl⟩ := List.mem_map.1 hx
        exact ⟨0, rfl, rfl, rfl, List.mk_mem_zipIdx_iff_getElem?.1 h4⟩
      · obtain ⟨i, h4, h5⟩ := h3 x hx
        exact ⟨i + 1, by omega, h5⟩

section

variable {S : DSkel} {Φ : Table} {b : RawBlock} {B : Block} {ps' : List Name} {ls : List RawLevel} {rest : List Level} {u : RawLevel}

theorem classes_nodup : (S.classes Φ b).Nodup := nodup_pairs List.nodup_range
theorem minors_nodup : (S.minors Φ b).Nodup := nodup_pairs classes_nodup

theorem tm_motiveVar {j : Nat} {k : Nat × Nat} (h : (S.classes Φ b)[j]? = some k) (D : Nat) : tm ps' (S.motiveVar Φ b D k) = .var (D - 1 - (S.np + j)) := by
  rw [DSkel.motiveVar, tm, idxOf_get classes_nodup h]

variable (F : Fits S Φ b B)
include F

theorem minors_eq : ∃ l : List ((Nat × Nat) × Nat × Nat × Family × Ctor), S.minors Φ b = l.map (fun x => (x.1, x.2.1)) ∧ B.allCtors = l.map (·.2.2) ∧
    ∀ x ∈ l, (S.classes Φ b)[x.2.2.1]? = some x.1 ∧ B.fams[x.2.2.1]? = some x.2.2.2.1 ∧ x.2.2.2.1.ctors[x.2.1]? = some x.2.2.2.2 := by
  obtain ⟨l, h1, h2, h3⟩ := ctor_list (nc := fun k => (S.ctorsAt Φ b k).length) (n := 0) F.nclasses fun j k f hk hf => (F.classes j k f hk hf).nctors
  refine ⟨l, h1, h2, fun x hx => ?_⟩
  obtain ⟨i, h4, h5⟩ := h3 x hx
  rw [h4, Nat.zero_add]; exact h5

variable (hl : ls.length = b.params.length) (hu : lv ps' u = B.motiveLevel.inst (ls.map (lv ps') ++ rest))

include hl
/-! ### Motives -/

include hu in
theorem motive_eq {j : Nat} {k : Nat × Nat} {f : Family} (h1 : (S.classes Φ b)[j]? = some k) (h2 : B.fams[j]? = some f) :
    tm ps' (S.motiveAt Φ b ls u j k) = (pis (Tele.shift f.indices j 0 ++ [apps ((f.at B f.name).shift (j + f.indices.length) 0) (vars f.indices.length 0)])
      (sort B.motiveLevel)).instL (ls.map (lv ps') ++ rest) := by
  have h := F.classes j k f h1 h2
  obtain ⟨X, hX⟩ := typeIn_mv (ps' := ps') (rest := rest) F hl (D := S.np + j) (by omega) h
  obtain ⟨t', -, -, h4⟩ := tm_atEnd hX
  have h5 := h4 (r := fun _ => .pi (S.classAt Φ b ls (S.np + j + f.indices.length) k (varsAt (S.np + j + f.indices.length) (S.np + j) f.indices.length)) (.sort u)) .pi
  rw [tele_shift_length, List.length_map] at h5
  rw [DSkel.motiveAt]
  dsimp only
  rw [h.nindices, h5, tm, class_mv (rest := rest) F hl (by omega) h, varsAt_vars (by omega), tm, hu, instL_pis, List.map_append, tele_shift_instL, pis_append,
    show S.np + j - S.np = j by omega]
  simp only [List.map_cons, List.map_nil, instL_apps, vars_instL, instL_shift, mv, pis, List.foldr, Term.instL]
  rw [show S.np + j + f.indices.length - S.np = j + f.indices.length by omega,
    show S.np + j + f.indices.length - (S.np + j) - f.indices.length = 0 by omega]

/-! ### Minor premises -/

omit F hl in
/-- The recursive fields, as the skeleton and as the rules list them. -/
theorem fields_eq {k : Nat × Nat} {f : Family} {c : Nat} {q : Soulgem.Ctor} {C : Ctor} (hC : CtorFits S Φ b B k f q (S.formsAt k c) C) :
    ∃ l : List (DForm × Nat × Tele × Nat × List Term), S.recFields k c = l.map (fun x => (x.1, x.2.1)) ∧ C.recs = l.map (·.2) ∧
      ∀ x ∈ l, x.2.1 < C.fields.length ∧ FormFits S Φ b (ntypes S Φ b k.1) x.2.1 0 x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  obtain ⟨l, h1, h2, h3⟩ := rec_pairs (n := 0) (S := S) (Φ := Φ) (b := b) hC.nforms fun p φ a hφ ha => by rw [Nat.zero_add]; exact hC.forms p φ a hφ ha
  exact ⟨l, h1, h2, fun x hx => by simpa using h3 x hx⟩

theorem minor_eq {m j c : Nat} {k : Nat × Nat} {f : Family} {C : Ctor} (h1 : (S.classes Φ b)[j]? = some k) (h2 : B.fams[j]? = some f) (h3 : f.ctors[c]? = some C) :
    tm ps' (S.minorAt Φ b ls m k c) = (B.minor m j f C).instL (ls.map (lv ps') ++ rest) := by
  have h := F.classes j k f h1 h2
  have hn := F.nclasses
  have hj : j < B.fams.length := (List.getElem?_eq_some_iff.1 h2).1
  have hq : (S.ctorsAt Φ b k)[c]? = some ((S.ctorsAt Φ b k).getD c default) := by
    have := (List.getElem?_eq_some_iff.1 h3).1
    rw [← h.nctors] at this
    simp [this]
  have hC := h.ctors c _ C hq h3
  rw [DSkel.minorAt]
  generalize (S.ctorsAt Φ b k).getD c default = q at hC
  dsimp only
  obtain ⟨l, h4, h5, h6⟩ := fields_eq hC
  have hr : (S.recFields k c).length = l.length := by rw [h4, List.length_map]
  obtain ⟨t', h7, ⟨g, h9⟩, h8⟩ := tm_atEnd (ctor_mv (ps' := ps') (rest := rest) F hl (D := S.np + (S.classes Φ b).length + m) (by omega) hC)
  have hK : (Tele.shift ((B.types C).map (·.instL (ls.map (lv ps') ++ rest))) (S.np + (S.classes Φ b).length + m - S.np) 0).length = q.nfields := by
    rw [tele_shift_length, List.length_map, Block.types, List.length_mapIdx, hC.nfields]
  rw [hK] at h8 h9
  have hh : t'.headed := by
    obtain ⟨x, e1, e2⟩ := hC.ends
    rw [DSkel.restIn, (group_mv (ps' := ps') (rest := rest) F hl (D := S.np + (S.classes Φ b).length + m) (by omega) k.1).2] at h9
    exact headed_cut e1 e2 h9
  rw [h8 .pi, tm_foldr .pi, Block.minor]
  dsimp only
  rw [instL_pis, List.map_append, pis_append, tele_shift_instL, hr, hn, hC.nfields, show S.np + B.fams.length + m - S.np = B.fams.length + m by omega]
  refine congrArg (pis _) ?_
  have hR : C.recs.length = l.length := by rw [h5, List.length_map]
  rw [hR]
  congr 1
  · -- the end
    rw [tm, tm_apps, tm_motiveVar h1, List.map_map, instL_apps, List.map_append, apps_append]
    have e1 : (t'.lastArgs f.indices.length).map (tm ps') = C.indices.map (mv (ls.map (lv ps') ++ rest) (B.fams.length + m) C.fields.length) := by
      have := tm_lastArgs hh h7
      rw [List.length_map, hC.nindices, hn, show S.np + B.fams.length + m - S.np = B.fams.length + m by omega] at this
      exact this
    have e2 : (t'.lastArgs f.indices.length).map (tm ps' ∘ fun x => x.lift l.length 0) =
        (C.indices.map (Block.move (B.fams.length + m) C.fields.length C.fields.length l.length 0)).map (·.instL (ls.map (lv ps') ++ rest)) := by
      rw [show (tm ps' ∘ fun x => x.lift l.length 0) = (Term.shift l.length 0) ∘ (tm ps') from funext fun x => tm_lift, ← List.map_map, e1]
      simp only [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, mv, Block.move, instL_shift, Nat.add_zero, Nat.sub_self, Nat.zero_add]
    rw [h.nindices, e2]
    have e3 : tm ps' ((Tree.const q.name (S.groupAt Φ b ls (S.np + B.fams.length + m) k.1).levels).apps
        ((S.groupAt Φ b ls (S.np + B.fams.length + m + C.fields.length + l.length) k.1).params ++
          varsAt (S.np + B.fams.length + m + C.fields.length + l.length) (S.np + B.fams.length + m) C.fields.length)) =
        (apps ((f.at B C.name).shift (B.fams.length + m + C.fields.length + l.length) 0) (vars C.fields.length l.length)).instL (ls.map (lv ps') ++ rest) := by
      have e4 := at_mv (ps' := ps') (rest := rest) F hl (D := S.np + B.fams.length + m + C.fields.length + l.length) (by omega) h C.name
      obtain ⟨⟨e5, -⟩, -⟩ := group_mv (ps' := ps') (rest := rest) F hl (D := S.np + B.fams.length + m + C.fields.length + l.length) (by omega) k.1
      obtain ⟨⟨e6, -⟩, -⟩ := group_mv (ps' := ps') (rest := rest) F hl (D := S.np + B.fams.length + m) (by omega) k.1
      rw [tm_apps] at e4 ⊢
      rw [List.map_append, apps_append, varsAt_vars (by omega), instL_apps, vars_instL, instL_shift, hC.name]
      have e7 : tm ps' (.const C.name (S.groupAt Φ b ls (S.np + B.fams.length + m) k.1).levels) =
          tm ps' (.const C.name (S.groupAt Φ b ls (S.np + B.fams.length + m + C.fields.length + l.length) k.1).levels) :=
        congrArg (Term.const _) (e6.trans e5.symm)
      rw [e7, e4, mv]
      congr 2 <;> omega
    rw [e3]
    simp only [List.map_cons, List.map_nil, apps, List.foldl, Term.instL]
    congr 3; omega
  · -- the hypotheses
    rw [h4, h5]
    refine List.ext_getElem? fun s => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_mapIdx, Option.map_map, Nat.zero_add]
    cases hx : l[s]? with
    | none => rfl
    | some x =>
      obtain ⟨φ, p, γ, j', is⟩ := x
      obtain ⟨h9, h10⟩ : p < C.fields.length ∧ FormFits S Φ b (ntypes S Φ b k.1) p 0 φ γ j' is := h6 _ (List.mem_of_getElem? hx)
      obtain ⟨k', ts, h11, h12, h13⟩ := hyp_mv (ps' := ps') (rest := rest) hl (X := B.fams.length + m) (K := C.fields.length) (s := s)
        (D := S.np + B.fams.length + m + C.fields.length + s) (a := S.np + B.fams.length + m) (by omega) (by omega) h9 .pi
        (fun D k is x => .app ((S.motiveVar Φ b D k).apps is) x) h10
      have hj' : j' < B.fams.length := hn ▸ (List.getElem?_eq_some_iff.1 h11).1
      simp only [Option.map_some, Function.comp_apply]
      refine congrArg some (h13.trans ?_)
      rw [instL_pis, mapIdx_instL]
      refine foldr_eq (by simp only [Nat.zero_add]) ?_
      rw [tm, tm_apps, tm_motiveVar h11, h12, tm_apps, varsAt_vars (by omega), instL_apps, List.map_append, apps_append]
      simp only [List.map_cons, List.map_nil, instL_apps, vars_instL, List.map_map, Function.comp_def, move_instL, Nat.zero_add, Term.instL, tm]
      simp only [apps, List.foldl]
      congr 3 <;> first | omega | (congr 1; omega)

/-! ### The recursors -/

include hu in
theorem before_eq {c : Tree → Tree → Tree} {d : Term → Term → Term} (hc : Bind c d) {r : Tree} :
    tm ps' (S.before Φ b ls u c r) = (B.recPrefix.map (·.instL (ls.map (lv ps') ++ rest))).foldr d (tm ps' r) := by
  obtain ⟨h1, h2, X, h3⟩ := F.params
  have h4 : tm ps' ((b.types.getD 0 default).type.instL b.params ls) = pis (B.params.map (·.instL (ls.map (lv ps') ++ rest))) (X.instL (ls.map (lv ps') ++ rest)) := by
    rw [tm_instL (rest := rest) hl h2, h3, instL_pis]
  obtain ⟨t', -, -, h5⟩ := tm_atEnd h4
  have h6 := h5 (r := fun _ => ((S.classes Φ b).zipIdx.map fun x => S.motiveAt Φ b ls u x.2 x.1).foldr c
      (((S.minors Φ b).zipIdx.map fun x => S.minorAt Φ b ls x.2 x.1.1 x.1.2).foldr c r)) hc
  rw [List.length_map, ← F.np] at h6
  rw [DSkel.before]
  dsimp only
  rw [h1]
  refine h6.trans ?_
  rw [tm_foldr hc, tm_foldr hc, Block.recPrefix, List.map_append, List.map_append, List.foldr_append, List.foldr_append]
  refine foldr_eq rfl (foldr_eq ?_ (foldr_eq ?_ rfl))
  rotate_left
  · obtain ⟨l, h7, h8, h9⟩ := minors_eq F
    rw [h7, Block.minors, h8]
    refine List.ext_getElem? fun s => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_mapIdx, Option.map_map, Nat.zero_add]
    cases hx : l[s]? with
    | none => rfl
    | some x =>
      obtain ⟨k, c', j, f, C⟩ := x
      obtain ⟨e1, e2, e3⟩ := h9 _ (List.mem_of_getElem? hx)
      exact congrArg some (minor_eq F hl e1 e2 e3)
  · rw [Block.motives]
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_mapIdx, Option.map_map, Nat.zero_add]
    cases hk : (S.classes Φ b)[j]? with
    | none =>
      rw [List.getElem?_eq_none (F.nclasses ▸ List.getElem?_eq_none_iff.1 hk)]; rfl
    | some k =>
      have hj : j < B.fams.length := F.nclasses ▸ (List.getElem?_eq_some_iff.1 hk).1
      rw [List.getElem?_eq_getElem hj]
      exact congrArg some (motive_eq F hl hu hk (List.getElem?_eq_getElem hj))

omit hl in
theorem nbefore_eq : S.nbefore Φ b = S.np + (B.fams.length + B.minors.length) := by
  obtain ⟨l, h7, h8, -⟩ := minors_eq F
  rw [DSkel.nbefore, F.nclasses, h7, Block.minors, h8]; simp [Nat.add_assoc]

include hu in
theorem recType_eq {j : Nat} {k : Nat × Nat} {f : Family} (h1 : (S.classes Φ b)[j]? = some k) (h2 : B.fams[j]? = some f) :
    tm ps' (S.recType Φ b ls u k) = (pis (B.recPrefix ++ Tele.shift f.indices (B.fams.length + B.minors.length) 0 ++
        [apps ((f.at B f.name).shift (B.fams.length + B.minors.length + f.indices.length) 0) (vars f.indices.length 0)])
      (apps (.var (1 + f.indices.length + B.minors.length + (B.fams.length - 1 - j))) (vars (f.indices.length + 1) 0))).instL (ls.map (lv ps') ++ rest) := by
  have h := F.classes j k f h1 h2
  have hj : j < B.fams.length := (List.getElem?_eq_some_iff.1 h2).1
  rw [DSkel.recType]
  dsimp only
  rw [before_eq (rest := rest) F hl hu .pi, nbefore_eq F, h.nindices]
  generalize hX : B.fams.length + B.minors.length = X
  obtain ⟨Y, hY⟩ := typeIn_mv (ps' := ps') (rest := rest) F hl (D := S.np + X) (by omega) h
  obtain ⟨t', -, -, h4⟩ := tm_atEnd hY
  have h5 := h4 (r := fun _ => .pi (S.classAt Φ b ls (S.np + X + f.indices.length) k (varsAt (S.np + X + f.indices.length) (S.np + X) f.indices.length))
    (.app ((S.motiveVar Φ b (S.np + X + f.indices.length + 1) k).apps (varsAt (S.np + X + f.indices.length + 1) (S.np + X) f.indices.length)) (.bvar 0))) .pi
  rw [tele_shift_length, List.length_map] at h5
  rw [h5, instL_pis, List.append_assoc, List.map_append, pis_append, List.map_append, pis_append, tele_shift_instL, show S.np + X - S.np = X by omega]
  refine congrArg (pis _) (congrArg (pis _) ?_)
  rw [tm, class_mv (rest := rest) F hl (by omega) h, varsAt_vars (by omega), tm, tm_apps, tm_motiveVar h1, varsAt_vars (by omega), Inj.vars_succ, instL_apps,
    List.map_append, vars_instL, apps_append]
  simp only [List.map_cons, List.map_nil, instL_apps, vars_instL, instL_shift, mv, pis, List.foldr, Term.instL, tm]
  simp only [apps, List.foldl]
  congr 3 <;> first | omega | (congr 1; omega) | (congr 2; omega)

include hu in
theorem rule_eq {i j c : Nat} {k : Nat × Nat} {f : Family} {C : Ctor} {rn : Nat × Nat → Name} {lr : List RawLevel}
    (h0 : (S.minors Φ b)[i]? = some (k, c)) (h1 : (S.classes Φ b)[j]? = some k) (h2 : B.fams[j]? = some f) (h3 : f.ctors[c]? = some C)
    (hi : i < B.minors.length) (hrn : ∀ (j : Nat) k, (S.classes Φ b)[j]? = some k → rn k = B.recName j)
    (hlr : lr.map (lv ps') = B.recLevels.map (·.inst (ls.map (lv ps') ++ rest))) :
    tm ps' (S.ruleTerm Φ b ls u rn lr k c) = (lams (B.recPrefix ++ Tele.shift (B.types C) (B.fams.length + B.minors.length) 0)
      (apps (.var (C.fields.length + (B.minors.length - 1 - i))) (vars C.fields.length 0 ++ C.recs.map fun (p, γ, j', is) =>
        lams (γ.mapIdx fun e A => Block.move (B.fams.length + B.minors.length) C.fields.length p 0 e A) <|
          apps (.const (B.recName j') B.recLevels) (vars (B.params.length + (B.fams.length + B.minors.length)) (γ.length + C.fields.length) ++
            (is.map (Block.move (B.fams.length + B.minors.length) C.fields.length p 0 γ.length) ++
              [apps (.var (γ.length + (C.fields.length - 1 - p))) (vars γ.length 0)]))))).instL (ls.map (lv ps') ++ rest) := by
  have h := F.classes j k f h1 h2
  have hq : (S.ctorsAt Φ b k)[c]? = some ((S.ctorsAt Φ b k).getD c default) := by
    have := (List.getElem?_eq_some_iff.1 h3).1
    rw [← h.nctors] at this
    simp [this]
  have hC := h.ctors c _ C hq h3
  rw [DSkel.ruleTerm]
  generalize (S.ctorsAt Φ b k).getD c default = q at hC
  dsimp only
  rw [before_eq (rest := rest) F hl hu .lam, nbefore_eq F]
  obtain ⟨l, h4, h5, h6⟩ := fields_eq hC
  have hm : tm ps' (S.minorVar Φ b (S.np + (B.fams.length + B.minors.length) + C.fields.length) (k, c)) = .var (C.fields.length + (B.minors.length - 1 - i)) := by
    rw [DSkel.minorVar, idxOf_get minors_nodup h0, tm, F.nclasses]; congr 1; omega
  have hX : B.fams.length + B.minors.length = B.fams.length + B.minors.length := rfl
  generalize B.fams.length + B.minors.length = X at *
  obtain ⟨t', -, -, h8⟩ := tm_atEnd (ctor_mv (ps' := ps') (rest := rest) F hl (D := S.np + X) (by omega) hC)
  have hK : (Tele.shift ((B.types C).map (·.instL (ls.map (lv ps') ++ rest))) (S.np + X - S.np) 0).length = q.nfields := by
    rw [tele_shift_length, List.length_map, Block.types, List.length_mapIdx, hC.nfields]
  rw [hK] at h8
  rw [h8 .lam, instL_lams, List.map_append, lams_append, tele_shift_instL, hC.nfields, show S.np + X - S.np = X by omega]
  refine congrArg (lams _) (congrArg (lams _) ?_)
  rw [tm_apps, hm, List.map_append, varsAt_vars (by omega), instL_apps, List.map_append, vars_instL, show S.np + X + C.fields.length - (S.np + X) - C.fields.length = 0 by omega]
  refine congrArg (apps _) (congrArg _ ?_)
  rw [h4, h5]
  simp only [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨φ, p, γ, j', is⟩ := x
  obtain ⟨h9, h10⟩ : p < C.fields.length ∧ FormFits S Φ b (ntypes S Φ b k.1) p 0 φ γ j' is := h6 _ hx
  obtain ⟨k', ts, h11, h12, h13⟩ := hyp_mv (ps' := ps') (rest := rest) hl (X := X) (K := C.fields.length) (s := 0)
    (D := S.np + X + C.fields.length) (a := S.np + X) (by omega) (by omega) h9 .lam
    (fun D' k is x => .app ((Tree.const (rn k) lr).apps (varsAt D' 0 (S.np + X) ++ is)) x) h10
  simp only [Function.comp_apply]
  refine h13.trans ?_
  rw [instL_lams, mapIdx_instL]
  refine foldr_eq (by simp only [Nat.zero_add]) ?_
  rw [tm, tm_apps, tm, hlr, List.map_append, h12, tm_apps, varsAt_vars (by omega), varsAt_vars (by omega), instL_apps, List.map_append, List.map_append, apps_append, apps_append,
    vars_instL, hrn _ _ h11, F.np]
  simp only [List.map_cons, List.map_nil, instL_apps, vars_instL, List.map_map, Function.comp_def, move_instL, Nat.zero_add, Term.instL, tm, apps_append]
  simp only [apps, List.foldl]
  congr 3 <;> first | omega | (congr 1; omega) | (congr 2; omega) | skip

end

end Port
