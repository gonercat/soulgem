module

public import Soulgem.Rules.Connect.Close
public import Soulgem.Rules.OwnTypedDef

/-! The flags of the block, from the tests that the program makes. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

/-! ### Levels -/

theorem own_at {ps : List Name} (ν : Nat → Nat) {l : RawLevel} (h : l.levelsIn ps) : l.at (ownValue ps ν) = (lv ps l).eval ν := by
  rw [lv_at]
  induction l with
  | zero => rfl
  | succ a ih => exact congrArg (· + 1) (ih h)
  | max a b h1 h2 | imax a b h1 h2 =>
    have h := Bool.and_eq_true_iff.mp h
    simp only [RawLevel.at, h1 h.1, h2 h.2]
  | param u => simp only [RawLevel.at, ownValue, ite_eq_left (show u ∈ ps by simpa [RawLevel.levelsIn] using h)]

theorem lv_zero {ps : List Name} {l : RawLevel} (h : l.levelsIn ps) : ZeroIn ps l ↔ (lv ps l).AlwaysProp :=
  forall_congr' fun ν => by rw [own_at ν h]

theorem lv_never {ps : List Name} {l : RawLevel} (h : l.levelsIn ps) (h1 : LeIn ps (.succ .zero) l) : (lv ps l).NeverProp := fun v h2 => by
  have h3 := h1 v
  rw [own_at v h, h2] at h3
  exact Nat.not_succ_le_zero 0 h3

theorem always_equiv {l l' : Level} (h : LevelsEquiv ([l]) ([l'])) (h1 : l'.AlwaysProp) : l.AlwaysProp := fun v => by
  have := h v
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
  rw [this, h1 v]

theorem sort_end {l l' : Level} : ∀ {Δ Θ : Tele}, (pis Δ (.sort l)).EqUpToLevels (pis Θ (.sort l')) → LevelsEquiv ([l]) ([l'])
  | [], [], h => h
  | [], B :: Θ, h => by simp [pis, EqUpToLevels] at h
  | A :: Δ, [], h => by simp [pis, EqUpToLevels] at h
  | A :: Δ, B :: Θ, h => sort_end (Δ := Δ) (Θ := Θ) h.2

theorem apps_var_ne {v : Nat} {l : List Term} (A b : Term) : apps (.var v) l ≠ .pi A b := fun e => by
  have := congrArg (fun t => t.spine.1) e
  rw [spine_apps] at this
  cases this

theorem apps_const_ne {n : Name} {ls : List Level} {l : List Term} (A b : Term) : apps (.const n ls) l ≠ .pi A b := fun e => by
  have := congrArg (fun t => t.spine.1) e
  rw [spine_apps] at this
  cases this

theorem foldr_put {W : Nat → Tree} {t : Tree} : ∀ {As : List Tree} {d : Nat}, (As.foldr .pi t).put W d = (As.mapIdx fun i A => A.put W (d + i)).foldr .pi (t.put W (d + As.length))
  | [], _ => rfl
  | A :: As, d => by
    simp only [List.foldr_cons, Tree.put, List.mapIdx_cons, List.length_cons, foldr_put (As := As), Nat.add_zero]
    simp only [Nat.add_assoc, Nat.add_comm 1]

theorem lits_put {W : Nat → Tree} {l : Literal} {t : Tree} : ∀ {d}, l ∈ (t.put W d).lits → l ∈ t.lits ∨ ∃ i, l ∈ (W i).lits := by
  have hl {d : Nat} {t : Tree} : ∀ e, (t.lift d e).lits = t.lits := by
    induction t with
    | bvar => intro e; simp only [Tree.lift]; split <;> rfl
    | _ => intro e; simp_all [Tree.lift, Tree.lits]
  induction t with
  | bvar => intro d h; simp only [Tree.put] at h; split at h
            · exact h.elim
            · rw [hl] at h; exact .inr ⟨_, h⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro d h; exact h.elim (fun h => (h1 h).imp_left .inl) (fun h => (h2 h).imp_left .inr)
  | letE _ _ _ h1 h2 h3 =>
    intro d h
    exact h.elim (·.elim (fun h => (h1 h).imp_left (.inl ∘ .inl)) fun h => (h2 h).imp_left (.inl ∘ .inr)) (fun h => (h3 h).imp_left .inr)
  | proj _ _ _ h1 => intro d h; exact h1 h
  | _ => exact fun h => .inl h

/-! ### Fields that are indices -/

theorem pis_body {X Y : Term} : ∀ {Δ Θ : Tele}, Δ.length = Θ.length → pis Δ X = pis Θ Y → X = Y
  | [], [], _, h => h
  | _ :: _, _ :: _, hl, h => pis_body (Nat.succ.inj hl) (Term.pi.inj h).2

theorem apps_inj' : ∀ {as bs : List Term} {f g : Term}, apps f as = apps g bs → as.length = bs.length → f = g ∧ as = bs
  | [], [], _, _, h, _ => ⟨h, rfl⟩
  | a :: as, b :: bs, f, g, h, hl => by
    obtain ⟨h1, h2⟩ := apps_inj' (as := as) (bs := bs) (f := .app f a) (g := .app g b) h (Nat.succ.inj hl)
    cases h1; exact ⟨rfl, h2 ▸ rfl⟩

/-- Only a variable bound here becomes one. -/
theorem ups_low {d w : Nat} {σ : Nat → Term} {t : Term} (hw : w < d) (h : t.subst (upn d σ) = .var w) : t = .var w := by
  cases t with
  | var v =>
    simp only [Term.subst, upn_eq] at h
    split at h
    · exact h
    · cases e : σ (v - d) <;> rw [e] at h <;> simp only [Term.shift, Nat.not_lt_zero, ite_false, Term.var.injEq, reduceCtorEq] at h
      omega
  | _ => cases h

theorem atoms_foldr {t : Tree} : ∀ {l : List Tree}, (l.foldr .pi t).atoms = ∅ → t.atoms = ∅
  | [], h => h
  | _ :: _, h => atoms_foldr (Set.union_empty_iff.1 h).2

theorem atoms_apps : ∀ {as : List Tree} {f : Tree}, (f.apps as).atoms = ∅ → ∀ a ∈ as, a.atoms = ∅ := by
  have key : ∀ (as : List Tree) (f : Tree), (f.apps as).atoms = ∅ → f.atoms = ∅ := by
    intro as; induction as with
    | nil => exact fun _ h => h
    | cons a as ih => exact fun f h => (Set.union_empty_iff.1 (ih (.app f a) h)).1
  intro as
  induction as with
  | nil => exact fun _ _ h => nomatch h
  | cons a as ih =>
    intro f h b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (Set.union_empty_iff.1 (key as (.app f b) h)).2
    · exact ih (f := .app f a) h b hb

theorem inVars_atom {ps : List Name} {ls : List RawLevel} {Γ : List Tree} {t A : Tree} {d : Nat} (h0 : t.atoms = ∅) (h : t.inVars ps ls (2 * ·) Γ = .atom (2 * d) A) :
    d < Γ.length ∧ t = .bvar (Γ.length - 1 - d) := by
  cases t with
  | atom k B => exact absurd (show (k, B) ∈ (Tree.atom k B).atoms from .inl rfl) (by rw [h0]; exact id)
  | bvar i =>
    simp only [Tree.inVars, Tree.within, Tree.instL, Tree.close, Nat.not_lt_zero, ite_false, Nat.sub_zero, atomAt] at h
    by_cases hi : i < Γ.length
    · have h1 := vars_get (ps := ps) (ls := ls) (r := (2 * ·)) Γ (d := Γ.length - 1 - i) (List.getElem?_eq_getElem (by omega))
      rw [show Γ.length - 1 - (Γ.length - 1 - i) = i by omega] at h1
      simp only [h1, Tree.atom.injEq] at h
      exact ⟨by omega, by congr 1; omega⟩
    · rw [List.getElem?_eq_none (by simpa using hi)] at h; cases h
  | _ => simp [Tree.inVars, Tree.within, Tree.instL, Tree.close] at h

/-- A constructor of the opened first block. -/
theorem open_ctor {s i : Nat} {D₀ : DCtor} {T₀ : RType} {C₀ : RCtor} (hD : DGroup.ctor ⟨S.own, S.ctors⟩ s i = some D₀) (h1 : (S.open_ (b := r)).types[s]? = some T₀) (h2 : T₀.ctors[i]? = some C₀) :
    C₀.targets = D₀.targets.map (·.inVars r.params (selfLevels r.params) (2 * ·) (S.base.map Prod.fst ++ D₀.fields)) ∧ C₀.fields.length = D₀.fields.length ∧
      ∀ (j : Nat) y, C₀.fields[j]? = some y → y.1.1 = 2 * ((S.base.map Prod.fst).length + j) ∧ ∀ l, ((S.levels[s]?).bind (·[i]?)).bind (·[j]?) = some l → y.2 = l := by
  simp only [DGroup.ctor, Option.bind_eq_some_iff] at hD
  obtain ⟨Cs, k1, k2⟩ := hD
  simp only [DSkel.open_, DSkel.skel, List.getElem?_map, List.getElem?_zipIdx, k1, Option.map_some, Nat.zero_add, Option.some.injEq] at h1
  subst h1
  simp only [List.getElem?_map, List.getElem?_zipIdx, k2, Option.map_some, Nat.zero_add, Option.some.injEq] at h2
  subst h2
  refine ⟨rfl, by simp [withLevels, DCtor.inVars], fun j y hy => ?_⟩
  simp only [withLevels, DCtor.inVars, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff, Nat.zero_add] at hy
  obtain ⟨_, ⟨x, h3, rfl⟩, rfl⟩ := hy
  have hj : j < D₀.fields.length := by simpa using (List.getElem?_eq_some_iff.1 h3).1
  rw [newVars_get _ _ (List.getElem?_eq_getElem hj)] at h3
  cases h3
  refine ⟨rfl, fun l hl => ?_⟩
  simp only [Option.bind_eq_some_iff] at hl
  obtain ⟨_, ⟨_, h7, h8⟩, h9⟩ := hl
  simp [h7, h8, h9, List.getD_eq_getElem?_getD, RawLevel.subst_self]

theorem tele_up {E E' : LeanRules.Env} (s : Sub E E') {n : Nat} : ∀ {Δ : Tele} {Γ : Ctx}, IsTele E n Γ Δ → IsTele E' n Γ Δ
  | [], _, h => h
  | _ :: _, _, h => ⟨h.1.imp fun _ => hasType_mono s, tele_up s h.2⟩

theorem names_foldr {As : List Tree} {t : Tree} {a : Name} : ∀ {A : Tree}, A ∈ As → a ∈ A.names → a ∈ (As.foldr .pi t).names := by
  induction As with
  | nil => exact fun h => nomatch h
  | cons B As ih => intro A h h1; exact (List.mem_cons.1 h).elim (fun h => .inl (h ▸ h1)) fun h => .inr (ih h h1)

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs)
include H

/-! ### Recursion -/

omit H in
theorem ownPut_lits {l : Literal} {i : Nat} : l ∉ (ownPut r.typeNames r.params S.np i).lits := by
  unfold ownPut
  split
  · have : ∀ (as : List Tree) (f : Tree), l ∉ f.lits → (∀ a ∈ as, l ∉ a.lits) → l ∉ (f.apps as).lits := by
      intro as
      induction as with
      | nil => exact fun _ h _ => h
      | cons a as ih => exact fun f h h' => ih (.app f a) (fun h1 => h1.elim h (h' a (.head _))) fun b hb => h' b (.tail _ hb)
    refine this _ _ id fun a ha => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    exact id
  · exact id

/-- **A field of a declared type that names the block makes the record recursive.** -/
theorem recursive_of (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (h : Port.OwnReads (blockOf Φ r S F)) : r.recursive := by
  obtain ⟨f, hf, C, hC, A, hA, h1⟩ := h
  obtain ⟨s, hs⟩ := List.getElem?_of_mem hf
  have hf' : (blockOf Φ r S F).fams[s]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1]; exact hs
  simp only [blockOf, ownFams, List.getElem?_mapIdx, Option.map_eq_some_iff] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hk := classes_own (Φ := Φ) (S := S) (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨i, q, G, hq, hG, rfl⟩ := ctor_get H hk hC
  have hq' : (r.ctorsOf t.name)[i]? = some q := by simpa [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht] using hq
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hA
  simp only [Block.types, ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hj
  simp only at h1
  rw [close_eq H, ← Port.tm_put, own_names H] at h1
  obtain ⟨a, ha, h2⟩ := tm_names (Φ := Φ) (.inl h1)
  obtain ⟨G', h3, h4, -⟩ := own_ctor H hd hc ht hq'
  cases h3.symm.trans hG
  have hxm : x.put (S.flatPut F Φ r (S.nests Φ r)) j ∈ G.fields.mapIdx fun i A => A.put (S.flatPut F Φ r (S.nests Φ r)) (0 + i) :=
    List.mem_of_getElem? (i := j) (by rw [List.getElem?_mapIdx, hx, Nat.zero_add]; rfl)
  have h5 : a ∈ (x.put (S.flatPut F Φ r (S.nests Φ r)) j).names := by
    refine h2.resolve_right fun ⟨l, hl, h3⟩ => ?_
    have h6 : l ∈ ((F.ctorTree s G).put (S.flatPut F Φ r (S.nests Φ r)) 0).lits := by
      rw [DSkel.ctorTree, foldr_put]; exact field_lits hxm hl
    rw [← closed_put H] at h6
    have h7 := (lits_put h6).resolve_right fun ⟨_, h⟩ => ownPut_lits h
    have h8 := names_consts' (Φ := Φ) (.inr ⟨l, h7, h3⟩)
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ha
    rw [home_type hd (List.mem_map_of_mem ht')] at h8
    exact flat_clean H hd hc hk hG h8
  obtain ⟨-, ⟨Ds, h6, h7, -⟩, -⟩ := H.facts.record.ctor s t i q ht hq'
  have hn := (H.flat.ctors s _ i q G hk hq hG).1
  refine ⟨q, (List.mem_filter.1 (List.mem_of_getElem? hq')).1, ((Ds ++ G.fields.mapIdx fun i A => A.put (S.flatPut F Φ r (S.nests Φ r)) (0 + i)).foldr .pi (.sort .zero),
    ((Tree.bvar (G.fields.length + (F.own.length - 1 - s))).apps G.targets).put (S.flatPut F Φ r (S.nests Φ r)) (0 + G.fields.length)), ?_, ?_⟩
  · have e : q.type = (Ds ++ G.fields.mapIdx fun i A => A.put (S.flatPut F Φ r (S.nests Φ r)) (0 + i)).foldr .pi
        (((Tree.bvar (G.fields.length + (F.own.length - 1 - s))).apps G.targets).put (S.flatPut F Φ r (S.nests Φ r)) (0 + G.fields.length)) := by
      rw [h6, h4, DSkel.ctorTree, foldr_put, List.foldr_append]
    have := Tree.foldr_cut (Ds ++ G.fields.mapIdx fun i A => A.put (S.flatPut F Φ r (S.nests Φ r)) (0 + i))
      (((Tree.bvar (G.fields.length + (F.own.length - 1 - s))).apps G.targets).put (S.flatPut F Φ r (S.nests Φ r)) (0 + G.fields.length))
    have e2 : (Ds ++ G.fields.mapIdx fun i A => A.put (S.flatPut F Φ r (S.nests Φ r)) (0 + i)).length = r.nparams + q.nfields := by
      rw [List.length_append, List.length_mapIdx, h7, List.length_map, ← np_eq H, hn]
    rw [← e, e2] at this
    exact this
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ha
    exact ⟨t', ht', names_foldr (List.mem_append_right _ hxm) h5⟩

/-! ### The levels of the fields -/

omit H in
theorem ownCtx_first (H : Delivered (rules Φ E) D c r S F Ms Gs) : Own.ownCtx (blockOf Φ r S F) = ctxOf r.params S.base.trees := by
  rw [Own.ownCtx, ctxOf, DSkel.base_trees, List.map_append]
  congr 2
  · simp [blockOf]
  · refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_mapIdx, Cxt.trees, Cxt.types, List.map_map, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
    have hl : S.own.length = r.types.length := H.facts.record.ntypes.symm
    cases h : (blockOf Φ r S F).own[j]? with
    | none =>
      have : S.own[j]? = none := by
        rw [List.getElem?_eq_none_iff, hl]; simpa [blockOf, ownFams] using h
      simp [this]
    | some f =>
      have hj : j < r.types.length := by simpa [blockOf, ownFams] using (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨A, h1, h2⟩ := famType_eq H (p := j) (f := f) (by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h)
      rw [H.flat.own j hj] at h1
      simp [h1, h2, tm_lift]

/-- What the flags read of a declared type of the first block. -/
theorem open_get {s : Nat} {t : IndType} (ht : r.types[s]? = some t) : ∃ ix Cs T, S.indices[s]? = some ix ∧ S.ctors[s]? = some Cs ∧ (S.open_ (b := r)).types[s]? = some T ∧
    T.indices.length = ix.length ∧ T.ctors.length = Cs.length ∧ (r.ctorsOf t.name).length = Cs.length ∧ ∀ (i : Nat) C, Cs[i]? = some C → ∃ C', T.ctors[i]? = some C' ∧
      C'.fields.length = C.fields.length ∧ ∀ (j : Nat) l, j < C.fields.length → ((S.levels[s]?).bind (·[i]?)).bind (·[j]?) = some l → ∃ y ∈ C'.fields, y.2 = l := by
  obtain ⟨Cs, h1, h2⟩ := H.facts.record.nctors s t ht
  have ⟨h3, h4⟩ := H.facts.typing.lengths
  have h5 := List.getElem?_eq_getElem (l := S.indices) (i := s) (by rw [h4]; exact (List.getElem?_eq_some_iff.1 h1).1)
  refine ⟨_, Cs, _, h5, h1, by simp only [DSkel.open_, DSkel.skel, List.getElem?_map, List.getElem?_zipIdx, h1, Option.map_some, Nat.zero_add]; rfl, ?_, by simp, h2, fun i C hC => ?_⟩
  · simp [withLevels, List.getD_eq_getElem?_getD, h5]
  · refine ⟨_, by simp only [List.getElem?_map, List.getElem?_zipIdx, hC, Option.map_some, Nat.zero_add]; rfl, by simp [withLevels, DCtor.inVars], fun j l hj hl => ?_⟩
    have h6 : j < (newVars r.params (selfLevels r.params) (2 * ·) (S.base.map Prod.fst) C.fields).length := by simpa using hj
    refine ⟨_, List.mem_of_getElem? (i := j) (by
      simp only [DCtor.inVars, withLevels, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem h6, Option.map_some, Nat.zero_add]; rfl), ?_⟩
    simp only [RawLevel.subst_self]
    simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨_, ⟨_, h7, h8⟩, h9⟩ := hl
    simp [h7, h8, h9, List.getD_eq_getElem?_getD]

variable (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D)
include T hd hc

/-- The level of a field of a declared type is that of the first block, up to its spelling. -/
theorem own_level {s i j : Nat} {t : IndType} {q : Soulgem.Ctor} {G : DCtor} {f : Family} {a : LeanRules.Field}
    (ht : r.types[s]? = some t) (hq : (r.ctorsOf t.name)[i]? = some q) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G) (hf : (blockOf Φ r S F).fams[s]? = some f)
    (hC : ctorOf r F s i q G ∈ f.ctors) (hj : (ctorOf r F s i q G).fields[j]? = some a) :
    ∃ C x l, DGroup.ctor ⟨S.own, S.ctors⟩ s i = some C ∧ C.fields[j]? = some x ∧ ((S.levels[s]?).bind (·[i]?)).bind (·[j]?) = some l ∧ l.levelsIn r.params ∧
      LevelsEquiv ([a.level]) ([lv r.params l]) := by
  obtain ⟨h1, X, hX, h2⟩ := open_tele H T hf hC
  obtain ⟨C, h3, h4⟩ := open_own H hd hc ht hq hG
  let lev (j : Nat) : RawLevel := (((S.levels[s]?).bind (·[i]?)).bind (·[j]?)).getD .zero
  have h13 : TeleAt E r.params.length (Own.ownCtx (blockOf Φ r S F)) (C.fields.map (tm r.params)) (C.fields.mapIdx fun j _ => lv r.params (lev j)) := by
    rw [ownCtx_first H]
    refine teleAt_of (by simp) fun j A l hA hl => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA hl
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨_, -, rfl⟩ := hl
    obtain ⟨l, l1, -, l2⟩ := H.facts.typing.fields s i C j x h3 hx
    have e : lev j = l := by simp only [lev, l1, Option.getD_some]
    rw [e]
    refine (congrArg (HasType E r.params.length · (tm r.params x) (.sort (lv r.params l))) ?_).mp l2
    simp [ctxOf, List.map_take]
  rw [h2, DSkel.ctorTree, foldr_pis H, tm_apps] at h4
  obtain ⟨l', h14, h15⟩ := tele_levels T.books T.regular T.inj (X := X) (fun A b => apps_var_ne A b) (ownCtx_ok H T) h1 h13 (by rw [h4]; exact LeanRules.Term.eqUp_refl) j a.level (by rw [List.getElem?_map, hj]; rfl)
  simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at h14
  obtain ⟨x, hx, rfl⟩ := h14
  obtain ⟨l, l1, -, l2⟩ := H.facts.typing.fields s i C j x h3 hx
  have e : lev j = l := by simp only [lev, l1, Option.getD_some]
  refine ⟨C, x, l, h3, hx, l1, ?_, e ▸ h15⟩
  have h18 := (ctxOK_cnt T.books.levels (ownCtx_ok H T))
  rw [ownCtx_first H] at h18
  refine levelsIn_of_scoped (hasType_cnt T.books.levels (ctxCnt_append T.books.levels (As := C.fields.take j) h18 fun i' A hA => ?_) l2).2
  have h19 := List.getElem?_take ▸ hA
  split at h19
  · next h20 =>
    obtain ⟨l, -, -, h21⟩ := H.facts.typing.fields s i C i' A h3 h19
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt h20)]
    exact ⟨_, h21⟩
  · cases h19

/-- The field of the opened first block for a field of a declared type. -/
theorem open_field {s i j : Nat} {t : IndType} {q : Soulgem.Ctor} {G : DCtor} {f : Family} {a : LeanRules.Field}
    (ht : r.types[s]? = some t) (hq : (r.ctorsOf t.name)[i]? = some q) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G) (hf : (blockOf Φ r S F).fams[s]? = some f)
    (hC : ctorOf r F s i q G ∈ f.ctors) (hj : (ctorOf r F s i q G).fields[j]? = some a) :
    ∃ T₀ C₀ y, (S.open_ (b := r)).types[s]? = some T₀ ∧ T₀.ctors[i]? = some C₀ ∧ y ∈ C₀.fields ∧ y.2.levelsIn r.params ∧ LevelsEquiv ([a.level]) ([lv r.params y.2]) := by
  obtain ⟨C, x, l, h1, h2, h3, h4, h5⟩ := own_level H T hd hc ht hq hG hf hC hj
  obtain ⟨ix, Cs, T₀, -, h6, h7, -, -, -, h8⟩ := open_get H ht
  obtain ⟨C', h10, -, h12⟩ := h8 i C (by simpa [DGroup.ctor, h6] using h1)
  obtain ⟨y, hy, rfl⟩ := h12 j l (List.getElem?_eq_some_iff.1 h2).1 h3
  exact ⟨T₀, C', y, h7, h10, hy, h4, h5⟩

theorem own_proofs (h0 : (lv r.params S.level).AlwaysProp) (hP : (S.open_ (b := r)).Proofs) {s i : Nat} {t : IndType} {q : Soulgem.Ctor} {G : DCtor} {f : Family}
    (ht : r.types[s]? = some t) (hq : (r.ctorsOf t.name)[i]? = some q) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G) (hf : (blockOf Φ r S F).fams[s]? = some f)
    (hC : ctorOf r F s i q G ∈ f.ctors) : ∀ a ∈ (ctorOf r F s i q G).fields, a.level.AlwaysProp := by
  intro a ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
  obtain ⟨T₀, C₀, y, h1, h2, hy, h3, h4⟩ := open_field H T hd hc ht hq hG hf hC hj
  exact always_equiv h4 ((lv_zero h3).1 (hP (by show ZeroIn _ (S.level.subst _ _); rw [RawLevel.subst_self]; exact (lv_zero (level_in T.books H)).2 h0)
    T₀ (List.mem_of_getElem? h1) C₀ (List.mem_of_getElem? h2) y hy))

theorem nested_proofs (h0 : (lv r.params S.level).AlwaysProp) {p g s i : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {q : Soulgem.Ctor} {G : DCtor}
    {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A)
    (hP : ¬ B₀.Impredicative) (hq : (b'.ctorsOf t.name)[i]? = some q) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) (hC : ctorOf r F p i q G ∈ f.ctors) :
    ∀ a ∈ (ctorOf r F p i q G).fields, a.level.AlwaysProp := by
  intro a ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
  obtain ⟨h1, X, hX, h2⟩ := open_tele H T hf hC
  have h3 := List.getElem?_eq_getElem (l := gF.ctors) (i := i) (by rw [P.body.nctors s t gF P.type P.fam]; exact (List.getElem?_eq_some_iff.1 hq).1)
  have hgm := List.mem_of_getElem? P.fam
  have hqm := (List.mem_filter.1 (List.mem_of_getElem? hq)).1
  have h4 := (P.body.ctor s i t gF q _ P.type P.fam hq h3).2
  generalize gF.ctors[i]'_ = C₀ at h3 h4
  have hC₀ := List.mem_of_getElem? h3
  have hls : ∀ u ∈ J.levels.map (lv r.params), u.Scoped r.params.length := fun u hu => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
    exact Port.lv_scoped ((H.facts.instLevels J (List.mem_of_getElem? hJ)).2 l hl)
  have hln : (J.levels.map (lv r.params)).length = B₀.univs := by rw [List.length_map, P.nlevels]
  have hΓ := ownCtx_ok H T
  have hfam : B₀.fams[s]? = some gF := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 P.fam).1]; exact P.fam
  have hpar : CtxOK E B₀.univs B₀.params.reverse := by
    obtain ⟨E₀, -, k1, k2⟩ := wf_ok T.books.wf.choose_spec P.block
    have := isTele_ctx .nil (tele_up (Sub.of k1) k2.params)
    rwa [List.append_nil] at this
  have h5 := (closed_tele T.books P.block hfam hC₀).instL T.books.levels hln hls (ctxOK_cnt T.books.levels hpar)
  have hcon : HasType E r.params.length (Own.ownCtx (blockOf Φ r S F)) (.const gF.name (J.levels.map (lv r.params)))
      ((pis (B₀.params.map (·.instL (J.levels.map (lv r.params)))) ((B₀.famType gF).instL (J.levels.map (lv r.params)))).subst .var) := by
    rw [subst_var, ← instL_pis]
    exact .const (own_const P.block hgm) hln hls
  have h6 := args_maps T.books T.regular T.inj hΓ (Γ₀ := []) (by rw [List.length_map, List.length_map, P.nparams]) maps_nil hcon (nest_typed H T hf hk hJ P)
  rw [List.append_nil, ← List.map_reverse] at h6
  have h7 := h5.sub T.books.closed h6
  have h8 := open_nest H hd hc hk hJ P hq hG
  have hql : J.levels.length = q.params.length := by
    rw [P.body.uniform s t P.type q (List.mem_of_getElem? hq), P.nlevels, P.body.univs]
  have h9 := spelt_eqL (ps := r.params) (Tree.putL_spelt q.params J.levels (b'.rest q.type))
  rw [Port.tm_instL (rest := []) hql (ctor_levels P.body.levels hqm).2, List.append_nil] at h9
  have h10 := eqL_instMany (Ds := J.params.map (tm r.params)) (eqL_trans h9 (eqL_instL (eqL_symm h4)))
  rw [← h8, h2, Block.ctorType, instL_pis, ← subst_ext_var, subst_pis, instL_apps, subst_apps] at h10
  obtain ⟨l', h11, h12⟩ := tele_levels T.books T.regular T.inj (X := X) (fun A b => by
    have : gF.outer = none := by obtain ⟨_, -, -, k⟩ := wf_ok T.books.wf.choose_spec P.block; exact k.own gF hgm
    rw [Family.at, this]
    simp only [shift_apps, instL_apps, subst_apps, Term.shift, Term.instL, Term.subst, ← apps_append]
    exact apps_const_ne A b) hΓ h1 h7 h10 j a.level (by rw [List.getElem?_map, hj]; rfl)
  refine always_equiv h12 ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h11
  obtain ⟨_, ⟨a₀, h13, rfl⟩, rfl⟩ := h11
  have ha₀ := List.mem_of_getElem? h13
  have h14 : (B₀.level.inst (J.levels.map (lv r.params))).AlwaysProp := by
    have k1 := P.spelt
    rw [← (nest_type H T hf hk hJ P).2, Block.famType, Port.pis_shift, Block.famType, instL_pis, ← subst_ext_var, subst_pis] at k1
    exact always_equiv (levelsEquiv_symm (sort_end k1)) h0
  obtain ⟨E₀, -, -, k2⟩ := wf_ok T.books.wf.choose_spec P.block
  by_cases h15 : B₀.level.AlwaysProp
  · by_cases h16 : a₀.level.AlwaysProp
    · intro v; rw [Level.eval_inst]; exact h16 _
    · exact absurd ⟨h15, gF, List.mem_of_getElem? hfam, C₀, hC₀, a₀, ha₀, h16⟩ hP
  · exact field_prop ((((k2.ctors s gF hfam C₀ hC₀).fields j a₀ h13).univ).resolve_left h15) h14

omit hd hc in
theorem open_level_zero : ZeroIn (S.open_ (b := r)).lps (S.open_ (b := r)).level ↔ (lv r.params S.level).AlwaysProp := by
  rw [show (S.open_ (b := r)).level = S.level from RawLevel.subst_self _ _]; exact lv_zero (level_in T.books H)

omit T hd hc in
theorem own_ctors {s : Nat} {t : IndType} (ht : r.types[s]? = some t) (a e : Bool) : (famOf Φ r S F none a e s (0, s)).ctors.length = (r.ctorsOf t.name).length := by
  simp [famOf, DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]

omit T hd hc in
theorem own_at_fams {s : Nat} {t : IndType} (ht : r.types[s]? = some t) : (blockOf Φ r S F).fams[s]? = some (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)) := by
  rw [Block.fams, List.getElem?_append_left (by simpa [blockOf, ownFams] using (List.getElem?_eq_some_iff.1 ht).1)]
  simp [blockOf, ownFams, ht]

omit T hd hc in
theorem small_shape {s : Nat} {t : IndType} (ht : r.types[s]? = some t) (a e : Bool) (h : (S.open_ (b := r)).Small s) :
    (famOf Φ r S F none a e s (0, s)).ctors.length = 1 ∧ (famOf Φ r S F none a e s (0, s)).indices = [] := by
  obtain ⟨T₀, C, h1, h2, h3, -⟩ := h
  obtain ⟨ix, Cs, T', h5, h6, h7, h8, h9, h10, -⟩ := open_get H ht
  cases h1.symm.trans h7
  refine ⟨by rw [own_ctors H ht, h10, ← h9, h2]; rfl, ?_⟩
  have hs := (List.getElem?_eq_some_iff.1 ht).1
  have h11 : ix = [] := List.eq_nil_of_length_eq_zero (by rw [← h8, h3]; rfl)
  obtain ⟨ix', h12, h13⟩ := ix_get H (p := s) (by rw [H.flat.count]; exact Nat.lt_of_lt_of_le hs (own_le H))
  have h14 := List.getElem?_eq_getElem (l := S.own) (i := s) (by rw [← H.facts.record.ntypes]; exact hs)
  rw [H.flat.own s hs, h14] at h13
  have h15 := H.facts.typing.own s _ ix h14 h5
  rw [Option.some.inj h13, h11] at h15
  have : ix' = [] := by
    cases ix' with
    | nil => rfl
    | cons x xs => cases h15
  simp [famOf, List.getD_eq_getElem?_getD, h12, this]

/-- A field of a declared type, in the block and in the opened first block. -/
theorem field_get {s j : Nat} {t : IndType} (ht : r.types[s]? = some t) {C : LeanRules.Ctor} (hC : C ∈ (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)).ctors) {a : LeanRules.Field}
    (ha : C.fields[j]? = some a) : ∃ i q G D₀ T₀ C₀ y, C = ctorOf r F s i q G ∧ DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G ∧ (r.ctorsOf t.name)[i]? = some q ∧ DGroup.ctor ⟨S.own, S.ctors⟩ s i = some D₀ ∧
      (S.open_ (b := r)).types[s]? = some T₀ ∧ T₀.ctors[i]? = some C₀ ∧ C₀.fields[j]? = some y ∧ y.2.levelsIn r.params ∧ LevelsEquiv ([a.level]) ([lv r.params y.2]) := by
  obtain ⟨i, q, G, hq, hG, rfl⟩ := ctor_get H (classes_own (List.getElem?_eq_some_iff.1 ht).1) hC
  have hq' : (r.ctorsOf t.name)[i]? = some q := by simpa [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht] using hq
  obtain ⟨D₀, x, l, h1, h2, h3, h4, h5⟩ := own_level H T hd hc ht hq' hG (own_at_fams H ht) hC ha
  obtain ⟨ix, Cs, T₀, -, h6, h7, -, -, -, h8⟩ := open_get H ht
  obtain ⟨C', h10, -⟩ := h8 i D₀ (by simpa [DGroup.ctor, h6] using h1)
  obtain ⟨-, e2, e3⟩ := open_ctor h1 h7 h10
  have hy := List.getElem?_eq_getElem (l := C'.fields) (i := j) (e2 ▸ (List.getElem?_eq_some_iff.1 h2).1)
  obtain rfl := (e3 j _ hy).2 l h3
  exact ⟨i, q, G, D₀, T₀, C', _, rfl, hG, hq', h1, h7, h10, hy, h4, h5⟩

omit hd hc in
theorem small_level {l : RawLevel} (h : l.levelsIn r.params) (h1 : (S.open_ (b := r)).Below l) {k : Level} (e : LevelsEquiv ([k]) ([lv r.params l])) : k.LE (blockOf Φ r S F).level := fun v => by
  have h2 := h1 v
  have h3 : k.eval v = (lv r.params l).eval v := by simpa using e v
  rw [show (S.open_ (b := r)).level = S.level from RawLevel.subst_self _ _] at h2
  rw [h3, ← own_at v h]
  show _ ≤ (lv r.params S.level).eval v
  rw [← own_at v (level_in T.books H)]
  exact h2

theorem small_le {s : Nat} {t : IndType} (ht : r.types[s]? = some t) (h : (S.open_ (b := r)).Small s) :
    ∀ C ∈ (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)).ctors, ∀ a ∈ C.fields, a.level.LE (blockOf Φ r S F).level := by
  intro C hC a ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
  obtain ⟨i, _, _, _, T₀, C₀, y, -, -, -, -, h1, h2, h3, h4, h5⟩ := field_get H T hd hc ht hC hj
  obtain ⟨T₁, C₁, k1, k2, -, k3⟩ := h
  cases h1.symm.trans k1
  rw [k2] at h2
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h2)
  exact small_level H T h4 (k3 y (List.mem_of_getElem? h3)) h5

/-- A field that is an index of the opened first block is an index of the block. -/
theorem target_index {s i j : Nat} {t : IndType} {q : Soulgem.Ctor} {G D₀ : DCtor} {T₀ : RType} {C₀ : RCtor} {y : (Nat × Tree) × RawLevel} (ht : r.types[s]? = some t) (hq : (r.ctorsOf t.name)[i]? = some q)
    (hG : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G) (hD : DGroup.ctor ⟨S.own, S.ctors⟩ s i = some D₀) (h1 : (S.open_ (b := r)).types[s]? = some T₀) (h2 : T₀.ctors[i]? = some C₀)
    (h3 : C₀.fields[j]? = some y) (h4 : Tree.atom y.1.1 y.1.2 ∈ C₀.targets) : .var ((ctorOf r F s i q G).fields.length - 1 - j) ∈ (ctorOf r F s i q G).indices := by
  have hk := classes_own (Φ := Φ) (S := S) (List.getElem?_eq_some_iff.1 ht).1
  have hq' : (S.ctorsAt Φ r (0, s))[i]? = some q := by simpa [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht] using hq
  obtain ⟨e1, e2, e3⟩ := open_ctor hD h1 h2
  rw [e1] at h4
  obtain ⟨a, ha, h4⟩ := List.mem_map.1 h4
  have hj : j < D₀.fields.length := e2 ▸ (List.getElem?_eq_some_iff.1 h3).1
  obtain ⟨-, -, C', hC', h5, -⟩ := H.facts.record.ctor s t i q ht hq
  cases hC'.symm.trans hD
  rw [(e3 j y h3).1] at h4
  obtain ⟨-, rfl⟩ := inVars_atom (atoms_apps (atoms_foldr h5) a ha) h4
  have hn : G.fields.length = D₀.fields.length := (H.flat.ctors s (0, s) i q G hk hq' hG).1.trans (H.facts.nfields s t i q D₀ ht hq hD)
  have e4 : (Tree.bvar ((S.base.map Prod.fst ++ D₀.fields).length - 1 - ((S.base.map Prod.fst).length + j))) = .bvar (G.fields.length - 1 - j) := by
    rw [List.length_append, hn]; congr 1; omega
  rw [e4] at ha
  obtain ⟨C₁, h6, h7⟩ := open_own H hd hc ht hq hG
  cases h6.symm.trans hD
  rw [tm_put0, DSkel.ctorTree, DSkel.ctorTree, foldr_pis H, foldr_pis H, subst_pis, tm_apps, tm_apps, subst_apps] at h7
  have h8 := pis_body (by simp [hn]) h7
  obtain ⟨ix, k1, k2⟩ := H.flat.indices s (0, s) hk
  obtain ⟨ix', Cs, _, k3, -⟩ := open_get H ht
  have h9 := (apps_inj' h8 (by
    simp only [List.length_map]
    rw [(H.flatTyping.targets s i G ix hG k1).1, (H.facts.typing.targets s i D₀ ix' hD k3).1, k2, ← H.facts.nindices s t ix' ht k3]
    simp [DSkel.typeAt, DSkel.record, ht])).2
  have h10 : Term.var (G.fields.length - 1 - j) ∈ D₀.targets.map (tm r.params) := List.mem_map.2 ⟨_, ha, rfl⟩
  rw [← h9] at h10
  obtain ⟨_, h11, h12⟩ := List.mem_map.1 h10
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h11
  rw [List.length_map] at h12
  have hw : G.fields.length - 1 - j < G.fields.length := by omega
  have h13 := ups_low hw h12
  refine List.mem_map.2 ⟨g, hg, ?_⟩
  simp only [ctorOf, List.length_mapIdx, h13, lower, Term.subst, hw, ite_true]

theorem index_length {s : Nat} {t : IndType} (ht : r.types[s]? = some t) {a e : Bool} {C : LeanRules.Ctor} (hC : C ∈ (famOf Φ r S F none a e s (0, s)).ctors) :
    C.indices.length = (famOf Φ r S F none a e s (0, s)).indices.length := by
  have hk := classes_own (Φ := Φ) (S := S) (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨i, q, G, -, hG, rfl⟩ := ctor_get H hk hC
  obtain ⟨ix, k1, -⟩ := H.flat.indices s (0, s) hk
  simp [ctorOf, famOf, List.getD_eq_getElem?_getD, k1, (H.flatTyping.targets s i G ix hG k1).1]

/-- What the recursors into every sort say of the block. -/
theorem large_says (h : largeOf r = true) : (blockOf Φ r S F).level.NeverProp ∨ ∃ t, r.types = [t] ∧ nestedFams Φ r S F = [] ∧
    (famOf Φ r S F none (projOf Φ r S F 0 t) (etaOf Φ r S F 0 t) 0 (0, 0)).ctors.length ≤ 1 ∧
    ∀ C ∈ (famOf Φ r S F none (projOf Φ r S F 0 t) (etaOf Φ r S F 0 t) 0 (0, 0)).ctors, ∀ (p : Nat) a, C.fields[p]? = some a →
      a.level.AlwaysProp ∨ .var (C.fields.length - 1 - p) ∈ C.indices ∨ S.eta.getD 0 false = true := by
  obtain ⟨R, hR, h1⟩ := List.any_eq_true.1 h
  obtain ⟨_, _, _, -, -, -, h2, -⟩ := H.recs.conds R hR
  rcases h2 (by simpa using h1) with h2 | ⟨h2, h3, h4⟩
  · rw [show (S.open_ (b := r)).level = S.level from RawLevel.subst_self _ _] at h2
    exact .inl (lv_never (level_in T.books H) h2)
  · have htl : (S.open_ (b := r)).types.length = r.types.length := by rw [H.facts.record.ntypes, H.facts.typing.lengths.1]; simp [DSkel.open_, DSkel.skel]
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 (htl.symm.trans h3)
    have ht0 : r.types[0]? = some t := by simp [ht]
    have h5 : S.insts = [] := by simpa [DSkel.open_, DSkel.skel] using h2
    obtain ⟨_, _, T₀, -, -, h6, -, h7, h8, -⟩ := open_get H ht0
    obtain ⟨h9, h10⟩ := h4 T₀ (List.mem_of_getElem? h6)
    refine .inr ⟨t, ht, ?_, by rw [own_ctors H ht0, h8, ← h7]; exact h9, fun C hC p a ha => ?_⟩
    · rw [nestedFams, List.drop_of_length_le (by simp [DSkel.classes, h5, DSkel.record])]; rfl
    · obtain ⟨i, q, G, D₀, T₁, C₀, y, rfl, hG, hq, hD, k1, k2, k3, k4, k5⟩ := field_get H T hd hc ht0 hC ha
      cases k1.symm.trans h6
      rcases (h10 C₀ (List.mem_of_getElem? k2)).2 y (List.mem_of_getElem? k3) with k6 | k6 | k6
      · exact .inl (always_equiv k5 ((lv_zero k4).1 k6))
      · exact .inr (.inl (target_index H T hd hc ht0 hq hG hD k1 k2 k3 k6))
      · exact .inr (.inr (by simpa [DSkel.open_, DSkel.skel] using k6.1))

omit H T hd hc in
theorem plain_impredicative : (plain Φ r S F).Impredicative ↔ (blockOf Φ r S F).Impredicative := by
  refine and_congr Iff.rfl ⟨fun ⟨f, hf, C, hC, h⟩ => ?_, fun ⟨f, hf, C, hC, h⟩ => ?_⟩
  all_goals
    rcases List.mem_append.1 hf with h1 | h1
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h1
      exact ⟨_, List.mem_append_left _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩), C, hC, h⟩
    · exact ⟨f, List.mem_append_right _ h1, C, hC, h⟩

omit H T hd hc in
theorem proj_310 {s : Nat} {t : IndType} {x : Bool} (h : t.flags = .v310 x) {a e : Bool} : projOf Φ r S F s t = true ↔ (blockOf Φ r S F).CanProj (famOf Φ r S F none a e s (0, s)) := by
  simp only [projOf, h, decide_eq_true_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr plain_impredicative))

omit H T hd hc in
theorem eta_310 {s : Nat} {t : IndType} {x : Bool} (h : t.flags = .v310 x) : etaOf Φ r S F s t = true ↔ projOf Φ r S F s t = true ∧ t.isRec = false := by
  simp [etaOf, h]

/-- A type of a 3.1.0 file with eta in the program is one with eta in the block. -/
theorem eta_of {s : Nat} {t : IndType} {x : Bool} (ht : r.types[s]? = some t) (h : t.flags = .v310 x) (he : S.eta.getD s false = true) : t.isRec = false ∧ (S.open_ (b := r)).Small s := by
  obtain ⟨_, _, T₀, -, -, h1, -⟩ := open_get H ht
  have h2 := H.facts.flags s t T₀ ht h1
  simp only [FlagsSyn, h] at h2
  exact h2.1 (by simpa [DSkel.open_, DSkel.skel] using he)

/-- A block of a 3.1.0 file whose recursors go into every sort has no data in a proposition, if it has one constructor and no indices. -/
theorem large_predicative (h : largeOf r = true) {s : Nat} {t : IndType} {x : Bool} (ht : r.types[s]? = some t) (hx : t.flags = .v310 x)
    (hi : (famOf Φ r S F none false false s (0, s)).indices = []) : ¬ (blockOf Φ r S F).Impredicative := by
  rintro ⟨h0, f, hf, C, hC, a, ha, hn⟩
  rcases large_says H T hd hc h with h1 | ⟨t', h1, h2, -, h3⟩
  · exact h1 (fun _ => 0) (h0 _)
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t' = t := by
      rw [h1] at ht
      cases s with
      | zero => exact ⟨rfl, Option.some.inj ht⟩
      | succ s => cases ht
    have h4 : (blockOf Φ r S F).fams = [famOf Φ r S F none (projOf Φ r S F 0 t') (etaOf Φ r S F 0 t') 0 (0, 0)] := by simp [Block.fams, blockOf, ownFams, h1, h2]
    rw [h4] at hf
    obtain rfl := List.mem_singleton.1 hf
    obtain ⟨p, hp⟩ := List.getElem?_of_mem ha
    rcases h3 C hC p a hp with h5 | h5 | h5
    · exact hn h5
    · have := index_length H T hd hc ht hC
      rw [show (famOf Φ r S F none (projOf Φ r S F 0 t') (etaOf Φ r S F 0 t') 0 (0, 0)).indices = [] from hi] at this
      rw [List.eq_nil_of_length_eq_zero this] at h5; cases h5
    · exact hn fun v => Nat.le_zero.1 (h0 v ▸ small_le H T hd hc ht (eta_of H T hd hc ht hx h5).2 C hC a ha v)

omit T hd hc in
/-- In format 3.2.0 the record states what the recursors have. -/
theorem large_320 (hF : r.filled = r) {t : IndType} {i k p e l : Bool} (ht : t ∈ r.types) (h : t.flags = .v320 i k p e l) : largeOf r = l := by
  have h1 := H.recs.large.types t ht
  rw [h] at h1
  cases l with
  | false =>
    refine Bool.eq_false_iff.2 fun h2 => ?_
    obtain ⟨R, hR, h3⟩ := List.any_eq_true.1 h2
    exact H.recs.large.recs R hR (by simpa using h3) h1
  | true =>
    obtain ⟨_, _, h2, -⟩ := H.facts.record.first
    obtain ⟨R, hR, -⟩ := H.recs.all (0, 0) (List.mem_of_getElem? (classes_own (List.getElem?_eq_some_iff.1 h2).1))
    refine List.any_eq_true.2 ⟨R, hR, ?_⟩
    have h3 := congrArg (·.recs) hF
    simp only [RawBlock.filled] at h3
    have h4 : R.params = r.recParams R := congrArg (·.params) (((List.map_inj_left.mp (h3.trans (List.map_id _).symm)) R hR).symm)
    rw [h4, RawBlock.recParams, h1]; simp

/-- **The flags of a declared type.** -/
theorem type_flags (hF : r.filled = r) {s : Nat} {t : IndType} (ht : r.types[s]? = some t) :
    Soulgem.Own.FlagsOK r (blockOf Φ r S F) t (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)) := by
  cases h1 : t.flags with
  | v310 x =>
    simp only [Own.FlagsOK, h1]
    refine ⟨proj_310 h1, eta_310 h1, ?_⟩
    simp [blockOf, largeOf]
  | v320 i k p e l =>
    have hz := open_level_zero H T
    have hf := own_at_fams H ht
    obtain ⟨ix, Cs, T₀, -, h6, h7, -, h9, h10, h11⟩ := open_get H ht
    have h2 := H.facts.flags s t T₀ ht h7
    simp only [FlagsSyn, h1] at h2
    obtain ⟨-, h4, h5, h8, h12, h13⟩ := h2
    have hp : projOf Φ r S F s t = p := by simp [projOf, h1]
    have he : etaOf Φ r S F s t = e := by simp [etaOf, h1]
    have hl : (blockOf Φ r S F).largeElim = l := large_320 H hF (List.mem_of_getElem? ht) h1
    have proofs : i = false → (lv r.params S.level).AlwaysProp → Port.AllFields (blockOf Φ r S F) (·.level.AlwaysProp) := by
      rintro rfl h0 f hf C hC a ha
      obtain ⟨hP, hP'⟩ : (S.open_ (b := r)).ProofsIn Φ := h13
      obtain ⟨p, hp'⟩ := List.getElem?_of_mem hf
      rcases fams_from H hp' with ⟨a', e', h4, h5, rfl, -⟩ | ⟨g, s', J, h4, -, h5, -, h6, h7, rfl, -⟩
      · obtain ⟨i', q, G, hq, hG, rfl⟩ := ctor_get H h4 hC
        have ht' := List.getElem?_eq_getElem h5
        exact own_proofs H T hd hc h0 hP ht' (by simpa [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht'] using hq) hG hp' hC a ha
      · obtain ⟨i', q, G, hq, hG, rfl⟩ := ctor_get H h4 hC
        obtain ⟨b', B₀, gF, t', A, P⟩ := place T H h5 h7
        have hrec : S.record Φ r (g + 1) = b' := by rw [h6, P.record]
        exact nested_proofs H T hd hc h0 hp' h4 h5 P (P.body.predicative (hP' (hz.2 h0) _ (List.mem_of_getElem? (((S.insts_get (ps := r.params) (ls := selfLevels r.params) (qs := r.params) g).trans (by rw [h5]; rfl)))) b' P.decl))
          (by simpa [DSkel.ctorsAt, DSkel.typeAt, hrec, P.type] using hq) hG hC a ha
    simp only [Own.FlagsOK, h1]
    refine ⟨he, hp, hl, h4, fun hp => ?_, fun hk => ?_, fun hl => ?_, ?_⟩
    · obtain ⟨h15, h16⟩ := small_shape H ht (projOf Φ r S F s t) (etaOf Φ r S F s t) (h5 hp)
      exact ⟨h15, h16, small_le H T hd hc ht (h5 hp)⟩
    · obtain ⟨h15, C', h16, h17⟩ := h8 hk
      refine ⟨hz.1 h15, ?_⟩
      obtain ⟨C₁, h18⟩ := List.length_eq_one_iff.1 ((own_ctors H ht (projOf Φ r S F s t) (etaOf Φ r S F s t)).trans (h10.trans (by rw [← h9, h16]; rfl)))
      refine ⟨C₁, h18, ?_⟩
      have h19 : C₁ ∈ (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)).ctors := by rw [h18]; exact .head _
      refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
      obtain ⟨_, _, _, _, T₁, C₀, y, -, -, -, -, k1, k2, k3, -⟩ := field_get H T hd hc ht h19 hj
      cases k1.symm.trans h7
      rw [h16] at k2
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? k2)
      rw [h17] at k3; cases k3
    · rcases h12 hl with h15 | ⟨h15, h16, h17⟩
      · rw [show (S.open_ (b := r)).level = S.level from RawLevel.subst_self _ _] at h15; exact .inl (lv_never (level_in T.books H) h15)
      · have h18 : S.insts = [] := by simpa [DSkel.open_, DSkel.skel] using h15
        have h19 : (S.classes Φ r).length = r.types.length := by simp [DSkel.classes, h18, DSkel.record]
        have htl : (S.open_ (b := r)).types.length = r.types.length := by
          rw [H.facts.record.ntypes, H.facts.typing.lengths.1]; simp [DSkel.open_, DSkel.skel]
        refine .inr ⟨by simpa [blockOf, ownFams] using htl.symm.trans h16, by
          show nestedFams Φ r S F = []
          rw [nestedFams, List.drop_of_length_le (by simp [h19])]; rfl, ?_⟩
        refine (h17 T₀ (List.mem_of_getElem? h7)).imp (fun h => ?_) fun ⟨C, h, h'⟩ => ⟨?_, h'⟩
        · exact List.eq_nil_of_length_eq_zero (by rw [own_ctors H ht, h10, ← h9, h]; rfl)
        · rw [own_ctors H ht, h10, ← h9, h]; rfl
    · cases i with
      | true => exact ⟨hz.1 h13.1, h13.2⟩
      | false => exact proofs rfl

/-- **The flags of the block.** -/
theorem flags_ok (hF : r.filled = r) (hv : ∀ t ∈ r.types, t.flags.version = Φ.version) :
    ∃ i, Port.FlagsOK Φ.version.legacy (blockOf Φ r S F) i ∧ ((∃ t ∈ r.types, t.predicative = true) → i = false) := by
  have flags {f : Family} (hf : f ∈ (blockOf Φ r S F).own) : ∃ s t, r.types[s]? = some t ∧ f = famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s) ∧
      Soulgem.Own.FlagsOK r (blockOf Φ r S F) t f := by
    obtain ⟨s, hs'⟩ := List.getElem?_of_mem hf
    simp only [blockOf, ownFams, List.getElem?_mapIdx, Option.map_eq_some_iff] at hs'
    obtain ⟨t, ht, rfl⟩ := hs'
    exact ⟨s, t, ht, rfl, type_flags H T hd hc hF ht⟩
  have hown : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have rec_ {t : IndType} (ht : t ∈ r.types) (h : t.isRec = false) : ¬ Port.OwnReads (blockOf Φ r S F) := fun h9 => by
    rw [(H.facts.isRec t ht).2 (recursive_of H hd hc h9)] at h; cases h
  cases hV : Φ.version with
  | v310 =>
    have old {t : IndType} (ht : t ∈ r.types) : ∃ x, t.flags = .v310 x := by
      have h := (hv t ht).trans hV
      cases h1 : t.flags with
      | v310 x => exact ⟨x, rfl⟩
      | v320 => rw [h1] at h; cases h
    have flags {f : Family} (hf : f ∈ (blockOf Φ r S F).own) : ∃ t ∈ r.types, (f.hasProj = true ↔ (blockOf Φ r S F).CanProj f) ∧ (f.hasEta = true ↔ f.hasProj = true ∧ t.isRec = false) := by
      obtain ⟨s, t, ht, -, h⟩ := flags hf
      obtain ⟨x, h1⟩ := old (List.mem_of_getElem? ht)
      simp only [Own.FlagsOK, h1] at h
      exact ⟨t, List.mem_of_getElem? ht, h.1, h.2.1⟩
    classical
    refine ⟨decide (blockOf Φ r S F).Impredicative, ⟨fun hi h0 f hf C hC a ha => ?_, fun f hf h => ?_, fun f hf h => ?_, fun h => ?_⟩, fun ⟨t, ht, h⟩ => ?_⟩
    · exact Classical.byContradiction fun hn => of_decide_eq_false hi ⟨h0, f, hf, C, hC, a, ha, hn⟩
    · obtain ⟨t, ht, h1, -⟩ := flags hf
      obtain ⟨h2, h3, h4⟩ := h1.1 h
      exact ⟨decide_eq_false h4, h2, h3⟩
    · obtain ⟨t, ht, -, h2⟩ := flags hf
      exact ⟨(h2.1 h).1, .inr rfl, rec_ ht (h2.1 h).2⟩
    · rcases large_says H T hd hc h with h1 | ⟨t, h1, h2, h3, h4⟩
      · exact .inl (.inl h1)
      · have ht : r.types[0]? = some t := by simp [h1]
        obtain ⟨x, hx⟩ := old (List.mem_of_getElem? ht)
        have h5 : (blockOf Φ r S F).own = [famOf Φ r S F none (projOf Φ r S F 0 t) (etaOf Φ r S F 0 t) 0 (0, 0)] := by simp [blockOf, ownFams, h1]
        by_cases he : S.eta.getD 0 false = true
        · obtain ⟨h6, h7⟩ := eta_of H T hd hc ht hx he
          obtain ⟨h8, h9⟩ := small_shape H ht (projOf Φ r S F 0 t) (etaOf Φ r S F 0 t) h7
          refine .inl (.inr ⟨by rw [h5]; rfl, fun f hf => .inr (.inl ?_)⟩)
          rw [h5] at hf
          obtain rfl := List.mem_singleton.1 hf
          exact (eta_310 hx).2 ⟨(proj_310 (a := projOf Φ r S F 0 t) (e := etaOf Φ r S F 0 t) hx).2 ⟨h8, h9, large_predicative H T hd hc h ht hx h9⟩, h6⟩
        · exact .inr ⟨rfl, _, h5, h2, h3, fun C hC p a ha => (h4 C hC p a ha).imp_right (·.resolve_right he)⟩
    · obtain ⟨x, hx⟩ := old ht
      simp [IndType.predicative, hx] at h
  | v320 =>
    have new {t : IndType} (ht : t ∈ r.types) : ∃ i k p e l, t.flags = .v320 i k p e l := by
      have h := (hv t ht).trans hV
      cases h1 : t.flags with
      | v310 x => rw [h1] at h; cases h
      | v320 i k p e l => exact ⟨i, k, p, e, l, rfl⟩
    have flags {f : Family} (hf : f ∈ (blockOf Φ r S F).own) : ∃ t ∈ r.types, ∃ i k p e l, t.flags = .v320 i k p e l ∧ f.hasEta = e ∧ f.hasProj = p ∧ (blockOf Φ r S F).largeElim = l ∧
        (e = true → p = true ∧ r.types.length = 1 ∧ t.isRec = false) ∧ (p = true → f.ctors.length = 1 ∧ f.indices = []) ∧ (k = true → (blockOf Φ r S F).KLike f) ∧
        (l = true → (blockOf Φ r S F).level.NeverProp ∨ (blockOf Φ r S F).own.length = 1 ∧ (f.ctors = [] ∨ f.ctors.length = 1 ∧ (e || k) = true)) ∧
        (i = true → p = false) ∧ (i = false → (blockOf Φ r S F).level.AlwaysProp → Port.AllFields (blockOf Φ r S F) (·.level.AlwaysProp)) := by
      obtain ⟨s, t, ht, -, h⟩ := flags hf
      obtain ⟨i, k, p, e, l, h1⟩ := new (List.mem_of_getElem? ht)
      simp only [Own.FlagsOK, h1] at h
      obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      refine ⟨t, List.mem_of_getElem? ht, i, k, p, e, l, h1, h2, h3, h4, h5, fun hp => ⟨(h6 hp).1, (h6 hp).2.1⟩, h7, fun hl => (h8 hl).imp_right fun h => ⟨h.1, h.2.2⟩, ?_, ?_⟩
      · rintro rfl; exact h9.2.1
      · rintro rfl; exact h9
    have proofs : (∃ t ∈ r.types, t.predicative = true) → (blockOf Φ r S F).level.AlwaysProp → Port.AllFields (blockOf Φ r S F) (·.level.AlwaysProp) := by
      rintro ⟨t, ht, h1⟩
      obtain ⟨s, hs'⟩ := List.getElem?_of_mem ht
      obtain ⟨i, k, p, e, l, h2⟩ := new ht
      have h3 := type_flags H T hd hc hF hs'
      simp only [Own.FlagsOK, h2] at h3
      cases i with
      | false => exact h3.2.2.2.2.2.2.2
      | true => simp [IndType.predicative, h2] at h1
    have h0 : ∀ i : Bool, ((∃ t ∈ r.types, t.predicative = true) → i = false) → (i = false → ∃ t ∈ r.types, t.predicative = true) → Port.FlagsOK false (blockOf Φ r S F) i := by
      intro i hi hi'
      refine ⟨fun h => proofs (hi' h), fun f hf h => ?_, fun f hf h => ?_, fun h => .inl ?_⟩
      · obtain ⟨t, ht, i', k, p, e, l, h1, -, h2, -, -, h3, -, -, h4, -⟩ := flags hf
        have h5 := h3 (h2.symm.trans h)
        refine ⟨hi ⟨t, ht, ?_⟩, h5⟩
        cases i' with
        | false => simp [IndType.predicative, h1]
        | true => rw [← h2, h] at h4; cases h4 rfl
      · obtain ⟨t, ht, i', k, p, e, l, h1, h2, h3, -, h4, -⟩ := flags hf
        obtain ⟨h6, h7, h8⟩ := h4 (h2.symm.trans h)
        exact ⟨h3.trans h6, .inl (hown.trans h7), rec_ ht h8⟩
      · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (nonempty_ok H)
        obtain ⟨t, ht, i', k, p, e, l, -, h2, -, h3, -, -, h4, h5, -⟩ := flags hf
        refine (h5 (h3.symm.trans h)).imp_right fun ⟨h6, h7⟩ => ⟨h6, fun g hg => ?_⟩
        obtain ⟨_, h8⟩ := List.length_eq_one_iff.1 h6
        rw [h8] at hf hg
        obtain rfl := List.mem_singleton.1 hf
        obtain rfl := List.mem_singleton.1 hg
        rcases h7 with h7 | ⟨-, h7⟩
        · exact .inl h7
        · rw [Bool.or_eq_true] at h7
          exact .inr (h7.imp (h2.trans ·) h4)
    by_cases hi : ∃ t ∈ r.types, t.predicative = true
    · exact ⟨false, h0 false (fun _ => rfl) fun _ => hi, fun _ => rfl⟩
    · exact ⟨true, h0 true (fun h => absurd h hi) (fun h => by cases h), fun h => absurd h hi⟩

end

end Soulgem.Conn
