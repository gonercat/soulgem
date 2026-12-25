module

public import Soulgem.Checker.Blocks.BlkMatch
public import Soulgem.Checker.Blocks.BlkSelf
public import Soulgem.Theory.Blocks.PlacedRecord
public import Soulgem.Theory.Blocks.OwnVars

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig}

def total (ζ : Sigs) : Interp ζ 0 := ⟨fun _ => .zero, fun _ _ => some (.sort .zero), fun _ => some (.sort .zero), fun _ => true⟩

theorem go_total (t : Tree) : ∀ {n : Nat} (v : Val ζ 0 n) (bv : List (Expr ζ 0 n)), t.atoms = ∅ → (∀ i, t.reads i → i < bv.length) →
    (go (total ζ) v bv t).isSome := by
  induction t with
  | atom j A => exact fun _ _ h => absurd h (Set.Nonempty.ne_empty ⟨(j, A), .inl rfl⟩)
  | bvar i => intro n v bv _ h; simp only [go]; rw [List.getElem?_eq_getElem (h i rfl)]; rfl
  | sort | const | lit => intros; rfl
  | app f a h1 h2 =>
    intro n v bv ha h
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ha
    obtain ⟨x, e1⟩ := Option.isSome_iff_exists.mp (h1 v bv a1 fun i hi => h i (.inl hi))
    obtain ⟨y, e2⟩ := Option.isSome_iff_exists.mp (h2 v bv a2 fun i hi => h i (.inr hi))
    simp [go, e1, e2]
  | lam A b h1 h2 | pi A b h1 h2 =>
    intro n v bv ha h
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ha
    obtain ⟨x, e1⟩ := Option.isSome_iff_exists.mp (h1 v bv a1 fun i hi => h i (.inl hi))
    obtain ⟨y, e2⟩ := Option.isSome_iff_exists.mp (h2 v.up (upBv bv) a2 fun i hi => by
      cases i with
      | zero => simp [upBv]
      | succ i => have := h i (.inr hi); simpa [upBv] using this)
    simp [go, e1, e2]
  | letE A a b h1 h2 h3 =>
    intro n v bv ha h
    obtain ⟨a1, a3⟩ := Set.union_empty_iff.mp ha
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a1
    obtain ⟨x, e1⟩ := Option.isSome_iff_exists.mp (h1 v bv a1 fun i hi => h i (.inl hi))
    obtain ⟨y, e2⟩ := Option.isSome_iff_exists.mp (h2 v bv a2 fun i hi => h i (.inr (.inl hi)))
    obtain ⟨z, e3⟩ := Option.isSome_iff_exists.mp (h3 v.up (upBv bv) a3 fun i hi => by
      cases i with
      | zero => simp [upBv]
      | succ i => have := h i (.inr (.inr hi)); simpa [upBv] using this)
    simp [go, e1, e2, e3]
  | proj S i e h1 =>
    intro n v bv ha h
    obtain ⟨x, e1⟩ := Option.isSome_iff_exists.mp (h1 v bv ha h)
    rw [go, ite_eq_left (show (total ζ).proj S = true from rfl), e1]; rfl

theorem foldr_low {R : Tree} : ∀ {As : List Tree}, (∀ A ∈ As, A.atoms = ∅) → R.atoms = ∅ → (As.foldr .pi R).atoms = ∅
  | [], _, h => h
  | A :: As, h, h' => Set.union_empty_iff.mpr ⟨h A (.head _), foldr_low (As := As) (fun B hB => h B (.tail _ hB)) h'⟩

theorem ownVars_read {np ns ℓ : Nat} {Ss ps : List Name} {N : Name → Prop} (hn : ps.Nodup) (hlv : ps.length = ℓ) (hs : Ss.Nodup) (hl : Ss.length = ns) {G : Tree}
    (a3 : G.atoms = ∅) (a4 : ∀ i, G.reads i → i < ns + np) (hf : ∀ S ∈ Ss, S ∉ G.names) (hp : G.levelsIn ps) (hN : ∀ S ∈ Ss, N S)
    (hN' : ∀ S ∈ G.names, ¬ N S) :
    readAt Φ E pl ps noVal (paramVars np ns ++ List.ofFn fun i : Fin ns => .var (i.natAdd np)) (ownVars Ss ps np np (G.put (ownPut Ss ps np) 0)) =
      (readAt Φ E pl ps (ownVal np ns) (paramVars np ns) (G.put (ownAtom ns) 0) : Option (Expr ζ ℓ _)) ∧
    (G.put (ownAtom ns) 0).levelsIn ps ∧ ∀ y ∈ (G.put (ownAtom ns) 0).atoms, y.1 < ns := by
  have b1 : ((G.put (ownPut Ss ps np) 0)).Clean N ps := by
    refine Tree.Clean.put (fun i => ?_) (Tree.clean_of hp hN')
    unfold ownPut
    split
    · exact Tree.clean_ownApp _ _ _
    · trivial
  have ownsV : ∀ i A, i < Ss.length → ownVal np ns (i, A) = (List.ofFn fun i : Fin ns => (.var (i.natAdd np) : Expr ζ ℓ _))[i]? := fun i A hi => by
    have hi : i < ns := by omega
    rw [ownVal, dite_eq_left hi, List.getElem?_ofFn, dite_eq_left hi]; rfl
  have low :
      ∃ (ζ' : Sigs) (k m : Nat) (J : Interp ζ' k) (bv' : List (Expr ζ' k m)), bv'.length = np ∧ (go J noVal bv' (G.put (ownPut Ss ps np) 0)).isSome := by
    refine ⟨ζ, 0, np, total ζ, paramVars np 0, by simp [paramVars], go_total _ _ _ ?_ fun i hi => ?_⟩
    · rw [Tree.put_atoms_empty Tree.ownPut_atoms G a3 0]
    · rcases Tree.put_reads hi with ⟨h3, -⟩ | ⟨-, j', h3, h4⟩
      · omega
      · have h5 := a4 _ h3
        unfold ownPut at h4
        rw [show (paramVars np 0 : List (Expr ζ 0 _)).length = np by simp [paramVars]]
        split at h4
        · rcases Tree.reads_apps _ _ h4 with h4 | ⟨a, ha, h4⟩
          · exact h4.elim
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            have : _ = i - 0 := h4
            have := List.mem_range.mp hx
            omega
        · have : _ = i - 0 := h4
          omega
  have pv : (paramVars np ns : List (Expr ζ ℓ _)).length = np := by simp [paramVars]
  obtain ⟨d1, d2⟩ := go_ownVars (interp (blockTerms Φ) E pl (levelAt ps)) Ss ps np _ (ownVal np ns)
    (paramVars np ns) (List.ofFn fun i : Fin ns => .var (i.natAdd np)) pv ownsV low
  have e1 := Tree.own_put (ps := ps) (np := np) hs (G := G) (d := 0) a3 hf
  rw [Nat.add_zero, hl] at e1
  rw [e1] at d1 d2
  have l2 : (G.put (ownAtom ns) 0).levelsIn ps := by rw [← e1]; exact Tree.own_levels _ _ b1.levelsIn
  refine ⟨?_, l2, ?_⟩
  · rw [readAt, ite_eq_left ⟨(d2 ps).symm.trans l2, hn, hlv⟩, readAt, ite_eq_left ⟨l2, hn, hlv⟩, ← d1]
  · rw [← e1, ← hl]
    exact Tree.own_atoms Ss ps np _ np (Tree.put_atoms_empty Tree.ownPut_atoms G a3 0)

namespace DSkel

variable (F : DSkel) {Ss ps : List Name} {N : Name → Prop}

def ctorTree (s : Nat) (C : DCtor) : Tree := C.fields.foldr .pi ((Tree.bvar (C.fields.length + (F.own.length - 1 - s))).apps C.targets)

variable {F}

theorem ctorTree_consts (hG : F.Groups Φ D ps (selfLevels ps)) {s i : Nat} {C} (hC : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C) :
    (F.ctorTree s C).consts Φ ⊆ D := by
  obtain ⟨depth, hown⟩ := hG.own
  obtain ⟨φ, _, h2, _, h3, h4⟩ := (hown.fine hG.pars hG.types).ctor s i C hC
  have key : ∀ {As : List Tree} {t : Tree}, (∀ A ∈ As, A.consts Φ ⊆ D) → t.consts Φ ⊆ D → (As.foldr .pi t).consts Φ ⊆ D := by
    intro As t h h'
    induction As with
    | nil => exact h'
    | cons A As ih => exact Set.union_subset (h A (.head _)) (ih fun B hB => h B (.tail _ hB))
  refine key (fun A hA => ?_) ?_
  · obtain ⟨f, hf⟩ := List.getElem?_of_mem hA
    have hl := (List.getElem?_eq_some_iff.mp hf).1
    exact (h3 ((F.paramCxt ++ Cxt.types 0 F.own).length + f) _ ((List.getElem?_append_right (Nat.le_add_right ..)).trans (by
      rw [Nat.add_sub_cancel_left]; exact DCtor.fields_get hl hf (List.getElem?_eq_getElem (h2.symm ▸ hl))))).consts
  · rw [Tree.consts_apps]
    rintro x (h | ⟨a, ha, h⟩)
    · exact h.elim
    · exact (h4 a ha).consts h

theorem ctorTree_low (hG : F.Groups Φ D ps (selfLevels ps)) {s i : Nat} {C} (hC : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C) (hs : s < F.own.length) :
    Scoped (F.base.trees ++ C.fields) ∧ (∀ t ∈ C.targets, t.atoms = ∅ ∧ ∀ i, t.reads i → i < (F.base.trees ++ C.fields).length) ∧
      (F.ctorTree s C).atoms = ∅ ∧ ∀ i, (F.ctorTree s C).reads i → i < F.own.length + F.params.length := by
  obtain ⟨depth, hown⟩ := hG.own
  obtain ⟨φ, _, h2, _, h3, h4⟩ := (hown.fine hG.pars hG.types).ctor s i C hC
  have e : Cxt.trees (F.paramCxt ++ Cxt.types 0 F.own ++ Cxt.fields C φ C.fields.length) = F.base.trees ++ C.fields := by
    rw [Cxt.trees, List.map_append]
    exact congrArg₂ _ rfl ((DCtor.fields_trees h2 _).trans (List.take_length ..))
  have a1 : Scoped (F.base.trees ++ C.fields) := e ▸ h3.scoped
  have a2 : ∀ t ∈ C.targets, t.atoms = ∅ ∧ ∀ i, t.reads i → i < (F.base.trees ++ C.fields).length := fun t ht => ⟨(h4 t ht).atoms, fun i hi => by
    rw [← e, Cxt.trees, List.length_map]; exact (h4 t ht).reads i hi⟩
  have l1 : F.base.trees.length = F.own.length + F.params.length := by simp [base, paramCxt, Cxt.types]; omega
  refine ⟨a1, a2, ?_, fun j hj => ?_⟩
  · refine foldr_low (fun A hA => ?_) (Tree.atoms_apps_nil rfl fun a ha => (a2 a ha).1)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hA
    exact (a1 (F.base.trees.length + k) A (by rw [List.getElem?_append_right (by omega)]; simpa using hk)).1
  · rcases Tree.reads_foldr hj with ⟨k, A, h5, h6⟩ | h5
    · have := (a1 (F.base.trees.length + k) A (by rw [List.getElem?_append_right (by omega)]; simpa using h5)).2 _ h6
      omega
    · rcases Tree.reads_apps _ _ h5 with h5 | ⟨a, ha, h5⟩
      · have : _ = j + C.fields.length := h5
        omega
      · have := (a2 a ha).2 _ h5
        rw [List.length_append] at this; omega

theorem open_nodup : ((F.skel ps (selfLevels ps) ps).pars ++ (F.skel ps (selfLevels ps) ps).own).Nodup := by
  have := vars_nodup (ps := ps) (us := selfLevels ps) (r := (2 * ·)) double_inj (F.params.map Prod.fst ++ (Cxt.types 0 F.own).trees)
  rw [← List.nodup_reverse, ← newVars_nil_reverse, List.reverse_reverse, newVars_append'] at this
  rw [pars_skel, own_skel, paramCxt_trees]; simpa using this

theorem ctor_reads (hG : F.Groups Φ D ps (selfLevels ps)) (hn : ps.Nodup) {y : Inductive ζ ι}
    {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)} (h : (F.skel ps (selfLevels ps) ps).ReadsAt Φ E pl y vP vT)
    (hs : Ss.Nodup) (hl : Ss.length = F.own.length) (j : Fin ι.nsorts) (c : Fin (ι.nctors j)) {C : DCtor}
    (hC : DGroup.ctor ⟨F.own, F.ctors⟩ j.val c.val = some C) (hf : ∀ S ∈ Ss, S ∉ (F.ctorTree j.val C).names) (hp : (F.ctorTree j.val C).levelsIn ps)
    (hN : ∀ S ∈ Ss, N S) (hN' : ∀ S ∈ (F.ctorTree j.val C).names, ¬ N S) :
    readAt Φ E pl ps noVal (paramVars ι.nparams ι.nsorts ++ List.ofFn fun i : Fin ι.nsorts => .var (i.natAdd ι.nparams))
      (ownVars Ss ps ι.nparams ι.nparams ((F.ctorTree j.val C).put (ownPut Ss ps ι.nparams) 0)) =
      some ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c))) := by
  have hnp : F.params.length = ι.nparams := by have := h.nparams; simpa [skel, withLevels] using this
  have hO : (F.skel ps (selfLevels ps) ps).own.length = F.own.length := by rw [own_skel, newVars_length]; simp [Cxt.types]
  have hns : F.own.length = ι.nsorts := by have := h.own.length; rw [List.length_reverse] at this; omega
  have hj : j.val < F.own.length := by have := j.isLt; omega
  have hlv : ps.length = ι.nlevels := h.lps
  obtain ⟨a1, a2, a3, a4⟩ := ctorTree_low hG hC hj
  obtain ⟨key0, l2, low1⟩ := ownVars_read (Φ := Φ) (E := E) (pl := pl) hn hlv hs (hl.trans hns) a3 (by rwa [hns, hnp] at a4) hf hp hN hN'
  rw [key0]
  obtain ⟨x, hx⟩ : ∃ x, (F.skel ps (selfLevels ps) ps).own[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (hO ▸ hj)⟩
  have u := F.ctor_unbind (ps := ps) (us := selfLevels ps) (qs := ps) hj a1 a2 hx
  obtain ⟨T, hT⟩ : ∃ T, (F.skel ps (selfLevels ps) ps).types[j.val]? = some T := ⟨_, List.getElem?_eq_getElem (h.types.symm ▸ j.isLt)⟩
  obtain ⟨K, hK⟩ : ∃ K, T.ctors[c.val]? = some K := ⟨_, List.getElem?_eq_getElem ((h.nctors j T hT).symm ▸ c.isLt)⟩
  obtain ⟨v, f1, f2, -⟩ := h.ctors j c T K hT hK
  have ⟨Cs, g1, g2⟩ := Option.bind_eq_some_iff.mp hC
  rw [types_get', show F.ctors[j.val]? = some Cs from g1, Option.map_some, Option.some.injEq] at hT
  subst hT
  simp only [List.getElem?_map, List.getElem?_zipIdx, g2, Option.map_some, Option.some.injEq] at hK
  subst hK
  simp only [withLevels_fst] at f1 f2
  rw [show ownAtom F.own.length = ownAtom ι.nsorts by rw [hns]] at u
  exact ctor_go ⟨hn, hlv⟩ ⟨F.open_nodup, by rw [Skel.pars, List.length_map]; exact h.nparams, hO.trans hns⟩ h.params h.own hn hlv l2 low1 hx u f1 f2
    fun hx' => F.own_fresh (List.mem_of_getElem? hx) hx'

theorem base_go (hG : F.Groups Φ D ps (selfLevels ps)) (hn : ps.Nodup) {y : Inductive ζ ι}
    {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)} (h : (F.skel ps (selfLevels ps) ps).ReadsAt Φ E pl y vP vT) {G : Tree}
    (hP : F.base.Has Φ D G) (hl : (G.put (ownAtom ι.nsorts) 0).levelsIn ps) (hw : ∀ y ∈ (G.put (ownAtom ι.nsorts) 0).atoms, y.1 < ι.nsorts) :
    readAt Φ E pl ps (ownVal ι.nparams ι.nsorts) (paramVars ι.nparams ι.nsorts) (G.put (ownAtom ι.nsorts) 0) =
      go (interp (theBlocks Φ) E pl (levelAt ps)) vT ([]) (G.inVars ps (selfLevels ps) (2 * ·) F.base.trees) := by
  have hO : (F.skel ps (selfLevels ps) ps).own.length = F.own.length := by rw [own_skel, newVars_length]; simp [Cxt.types]
  have hns : F.own.length = ι.nsorts := by have := h.own.length; rw [List.length_reverse] at this; omega
  have hB : F.base.Good Φ D := hG.pars.types hG.types
  have eB : F.base.trees = F.params.map Prod.fst ++ (Cxt.types 0 F.own).trees := base_trees F
  have eO : (Cxt.types 0 F.own).trees.length = ι.nsorts := by simp [Cxt.types, hns]
  have h2 := Tree.unbind_put (ps := ps) (us := selfLevels ps) (r := (2 * ·)) double_inj (F.params.map Prod.fst) (Cxt.types 0 F.own).trees G ([]) ([])
    (by simpa [eB] using hB.scoped) hP.atoms fun i hi => by have := hP.reads i hi; simpa [← eB] using this
  have e0 : ∀ Γ, newVars ps (selfLevels ps) (2 * ·) Γ ([]) = [] := fun Γ => by simp [newVars]
  rw [eO, e0, List.reverse_nil, List.nil_append, e0, List.append_nil, List.append_nil, ← eB, ← newVars_nil_reverse, ← pars_skel (qs := ps), ← paramCxt_trees,
    ← own_skel (qs := ps)] at h2
  have hlv : ps.length = ι.nlevels := h.lps
  have h3 := go_opens (renames_levelAt (Φ := Φ) (E := E) (pl := pl) hn hlv hn hlv) _ hl (k := 0) (bs := []) rfl
    (own_vals ⟨F.open_nodup, by rw [Skel.pars, List.length_map]; exact h.nparams, hO.trans hns⟩ h.params h.own hw)
  rw [List.nil_append] at h3
  rw [readAt, ite_eq_left ⟨hl, hn, hlv⟩]
  refine h3.trans (congrArg _ ?_)
  simpa [Tree.unbind] using h2

theorem own_go (hG : F.Groups Φ D ps (selfLevels ps)) (hT : F.Typing Φ D ps (selfLevels ps)) (hn : ps.Nodup) {y : Inductive ζ ι}
    {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)} (h : (F.skel ps (selfLevels ps) ps).ReadsAt Φ E pl y vP vT)
    (s : Fin ι.nsorts) {A : Tree} (hA : F.own[s.val]? = some A) (hl : A.levelsIn ps) :
    readAt Φ E pl ps noVal (paramVars ι.nparams 0) A = some ((y.indices s).pi (.sort y.level)) := by
  have hlv : ps.length = ι.nlevels := h.lps
  have hs := (List.getElem?_eq_some_iff.mp hA).1
  have ⟨l1, l2⟩ := hT.lengths
  obtain ⟨ix, hix⟩ : ∃ ix, F.indices[s.val]? = some ix := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have e := hT.own s.val A ix hA hix
  have hP : F.paramCxt.Good Φ D := hG.pars
  have hS : Scoped (F.params.map Prod.fst ++ ix.map Prod.fst) := by
    have := (hP.append (Ε := ix.map fun x => (x.1, RRole.plain)) fun i x hx => by
      rw [List.getElem?_map] at hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hT.indices s.val ix i z.1 z.2 hix hz).2).scoped
    simpa [Cxt.trees, paramCxt, Function.comp_def] using this
  have h2 := Tree.unbind_put (ps := ps) (us := selfLevels ps) (r := (2 * ·)) double_inj (F.params.map Prod.fst) ([]) (.sort F.level) (ix.map Prod.fst) ([])
    (by simpa using hS) rfl fun i hi => hi.elim
  have e0 : newVars ps (selfLevels ps) (2 * ·) (F.params.map Prod.fst) ([]) = [] := by simp [newVars]
  simp only [List.append_nil, List.length_nil, Tree.put_ownAtom_zero, e0, List.reverse_nil, List.nil_append, ← e] at h2
  rw [← newVars_nil_reverse, ← pars_skel (qs := ps)] at h2
  obtain ⟨v, h3⟩ := h.ix s
  rw [ixOf_skel hix (by omega)] at h3
  have a0 : A.atoms = ∅ := (hG.types A (List.mem_of_getElem? hA)).atoms
  have hf : (F.skel ps (selfLevels ps) ps).pars.Nodup := by
    rw [pars_skel, ← List.nodup_reverse, newVars_nil_reverse]; exact vars_nodup double_inj _
  rw [readAt, ite_eq_left ⟨hl, hn, hlv⟩]
  exact (Tree.unbind_sound h2).reads (renames_levelAt hn hlv hn hlv) hl (par_vals ⟨hf, by rw [Skel.pars, List.length_map]; exact h.nparams⟩ h.params a0) h3
    (by rw [← h.level]; rfl)

end DSkel

end Soulgem
