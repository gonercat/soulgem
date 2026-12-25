module

public import Soulgem.Theory.Blocks.Stored

/-! The result of a generated constructor type and the hypotheses of its fields, opened. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ls : List RawLevel}

theorem argsAt_rev {P : List Tree} {i : Nat} (h : i < P.length) : argsAt P (P.length - 1 - i) = P[i] := by
  rw [argsAt, List.getElem?_reverse (by omega), show P.length - 1 - (P.length - 1 - i) = i by omega, List.getElem?_eq_getElem h]; rfl

theorem Tree.levelsIn_close {ps : List Name} {ρ : Nat → Tree} (hρ : ∀ i, (ρ i).levelsIn ps) (t : Tree) (d : Nat) (h : t.levelsIn ps) :
    (t.close ρ d).levelsIn ps := by
  induction t generalizing d with
  | bvar i => simp only [close]; split <;> [rfl; exact hρ _]
  | _ => simp_all [close, levelsIn]

theorem levelsIn_inVars {ps : List Name} {r : Nat → Nat} (Γ : List Tree) {t : Tree} (h : t.levelsIn ps) : (t.inVars ps (selfLevels ps) r Γ).levelsIn ps := by
  rw [Tree.inVars, Tree.within, Tree.instL_self]
  exact Tree.levelsIn_close (fun i => by unfold atomAt; split <;> rfl) _ _ h

theorem DForm.levelsIn_inVars {ps : List Name} {r : Nat → Nat} (φ : DForm) : ∀ (Γ : List Tree), φ.LevelsIn ps → (φ.inVars ps (selfLevels ps) r Γ).LevelsIn ps := by
  induction φ with
  | const => exact fun _ _ => trivial
  | pi A φ ih => exact fun Γ h => ⟨Soulgem.levelsIn_inVars Γ h.1, ih _ h.2⟩
  | recur k is =>
    intro Γ h t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact Soulgem.levelsIn_inVars Γ (h t' ht')

def DForm.ifRec {α : Type} (x : α) : DForm → Option α
  | .const => none
  | _ => some x

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem result_open (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np)
    (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length) (g : Nat) {t : IndType} (ht : t ∈ (S.record Φ b g).types) {q : Ctor}
    (hq : q ∈ (S.record Φ b g).ctorsOf t.name) : ∃ f r, (restIn (S.groupAt Φ b ls σ.length g) q.params q.type).cut q.nfields = some (f, r) ∧
      r.atoms = ∅ ∧ (r.lastArgs t.nindices).length = t.nindices ∧ (∀ a ∈ r.lastArgs t.nindices, a.atoms = ∅) ∧
      ∀ τ : List (Nat × Tree), τ.length = q.nfields → r.opn (τ ++ σ) = (Tree.const t.name ((S.open_ (b := b)).group Φ b ls Ds g).levels).apps
        (((S.open_ (b := b)).group Φ b ls Ds g).params ++ (r.lastArgs t.nindices).map (·.opn (τ ++ σ))) := by
  obtain ⟨h1, h2, h3, h4, f, as, h5, h6⟩ := (h.record g).ctor t ht q hq
  obtain ⟨p1, p2⟩ := S.groupAt_size (ls := ls) h hl (D := σ.length) g
  have h7 := Tree.cut_put (argsAt (S.groupAt Φ b ls σ.length g).params) (d := 0)
    (Tree.cut_instL (ps := q.params) (ls := (S.groupAt Φ b ls σ.length g).levels) h6)
  have ha := S.restIn_atoms h.toInstsOK (ls := ls) (D := σ.length) g (qs := q.params) h1
  rw [restIn, S.groupAt_block] at ha ⊢
  have h8 := Tree.cut_atoms_rest h7 ha
  let as' := as.map fun a => ((a.instL q.params (S.groupAt Φ b ls σ.length g).levels).put (argsAt (S.groupAt Φ b ls σ.length g).params) (0 + q.nfields))
  have e : (((Tree.const t.name (q.params.map .param)).apps (varsAt ((S.record Φ b g).nparams + q.nfields) 0 (S.record Φ b g).nparams ++ as)).instL
      q.params (S.groupAt Φ b ls σ.length g).levels).put (argsAt (S.groupAt Φ b ls σ.length g).params) (0 + q.nfields) =
      (Tree.const t.name (S.groupAt Φ b ls σ.length g).levels).apps ((S.groupAt Φ b ls σ.length g).params.map (·.lift q.nfields 0) ++ as') := by
    rw [Tree.instL_applied, Tree.put_apps, List.map_append, List.map_append, List.map_map, List.map_map]
    congr 1
    · simp only [Tree.instL, Tree.put]
      rw [RawLevel.subst_params h4 (by rw [p2, h3])]
    · congr 1
      refine List.ext_getElem (by simp [varsAt, p1]) fun i i1 i2 => ?_
      have i3 : i < (S.groupAt Φ b ls σ.length g).params.length := by simpa using i2
      simp only [List.getElem_map, varsAt, Function.comp, List.getElem_range, Tree.instL, Tree.put, Nat.zero_add]
      rw [ite_eq_right (by omega), ← p1, show (S.groupAt Φ b ls σ.length g).params.length + q.nfields - 1 - i - q.nfields =
        (S.groupAt Φ b ls σ.length g).params.length - 1 - i by omega, argsAt_rev i3]
  have e2 : as'.length = t.nindices := by simp [as', h5]
  have h9 : ((Tree.const t.name (S.groupAt Φ b ls σ.length g).levels).apps ((S.groupAt Φ b ls σ.length g).params.map (·.lift q.nfields 0) ++ as')).lastArgs
      t.nindices = as' := by rw [← e2]; exact Tree.lastArgs_apps _ _ _
  rw [e] at h7 h8
  refine ⟨_, _, h7, h8, ?_⟩
  rw [h9]
  refine ⟨e2, fun a ha => (Tree.apps_atoms h8).2 a (List.mem_append_right _ ha), fun τ hτ => ?_⟩
  have h10 := S.groupAt_opn h.toInstsOK (ls := ls) hDl hDs hD g
  rw [Tree.opn_apps, List.map_append, List.map_map, ← h10]
  congr 2
  exact List.map_congr_left fun p _ => by simp only [Function.comp, ← hτ, Tree.opn_lift]

theorem canon_open (h : RecordsOK S Φ b) (hf : FormsOK S Φ b) {k : Nat × Nat} (hk : k ∈ S.classes Φ b) {c : Nat} {q : Ctor}
    (hq : (S.ctorsAt Φ b k)[c]? = some q) : ∃ (C : DCtor) (Tys : List Tree), Tys.length = S.ntypes Φ b k.1 ∧ C.fields.length = q.nfields ∧
      (S.formsAt k c).length = q.nfields ∧
      (S.open_ (b := b)).canon k.1 k.2 c = some (C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) (S.formsAt k c)) ∧
      ∀ (f : Nat) φ, (S.formsAt k c)[f]? = some φ → (φ = .const ∨ φ.Rec) ∧ φ.ReadsIn (FormReads S (S.ntypes Φ b k.1) f) 0 ∧ φ.LevelsIn b.params ∧
        φ.ClassIn (· ∈ S.classes Φ b) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hf.ctor k hk c q hq
  obtain ⟨g, s⟩ := k
  cases g with
  | zero =>
    refine ⟨C, (Cxt.types 0 S.own).trees, ?_, h2, h3, ?_, h4⟩
    · simp [Cxt.trees, ntypes, record, h.own]
    · rw [canon_zero, show DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C from h1, base_trees]; rfl
  | succ g =>
    simp only [ctorIn] at h1
    obtain ⟨J, hJ, h1⟩ := Option.bind_eq_some_iff.mp h1
    refine ⟨C, (Cxt.types 0 S.own).trees ++ (Cxt.types (g + 1) J.group.own).trees, ?_, h2, h3, ?_, h4⟩
    · simp [Cxt.trees, ntypes, record, hJ, h.own, hf.own g J hJ, Nat.add_comm]
    · have e : (S.base ++ Cxt.types (g + 1) J.group.own : Cxt).trees =
          S.params.map Prod.fst ++ ((Cxt.types 0 S.own).trees ++ (Cxt.types (g + 1) J.group.own).trees) := by
        rw [← List.append_assoc, ← base_trees]; simp [Cxt.trees]
      rw [canon_succ, hJ, Option.bind_some, h1, e]
      simp only [formsAt, hJ]; rfl

theorem fields_nodup (C : DCtor) (Tys : List Tree) (φs : List DForm) : ((S.open_ (b := b)).params.map Prod.fst ++
    (C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) φs).fields).Nodup := by
  rw [params_open]
  exact List.nodup_append.mpr ⟨newVars_nodup double_inj _ _, newVars_nodup double_inj _ _, newVars_disjoint double_inj (by simp)⟩

theorem forms_levels {C : DCtor} {Tys : List Tree} {φs : List DForm} (h : ∀ (f : Nat) φ, φs[f]? = some φ → φ.LevelsIn b.params) :
    ∀ φ ∈ (C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) φs).forms, φ.LevelsIn b.params := by
  intro φ hφ
  obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hφ
  rw [DCtor.forms_get] at hf
  obtain ⟨ψ, h1, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact DForm.levelsIn_inVars ψ _ (h f ψ h1)

theorem field_hyp {c : Tree → Tree → Tree} (hc : IsBinder c) {H : Nat → Nat × Nat → List Tree → Tree → Tree} {G : Nat × Nat → List Tree → Tree → Tree}
    {S' : Set (Nat × Tree)} {C : DCtor} {Tys : List Tree} {g f a : Nat} {φs : List DForm} (hT : Tys.length = S.ntypes Φ b g) (hφs : φs.length = C.fields.length)
    {σ : List (Nat × Tree)} (hσ : Tree.Low σ) {Ds xf : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length)
    (ha : a + C.fields.length ≤ σ.length) (hxf : ∀ j < C.fields.length, xf[j]? = some ((atomsOf σ).getD (a + j) (.sort .zero)))
    (hS : ∀ y ∈ S', y.1 < σ.length) (hHa : ∀ e k is x, (∀ t ∈ is, t.atoms = ∅) → x.atoms = ∅ → (H e k is x).atoms = ∅)
    {U : Nat × Nat → Prop} (hH : ∀ (ys : List (Nat × Tree)) k is x, U k → (H (σ.length + ys.length) k is x).opn (ys ++ σ) = G k (is.map (·.opn (ys ++ σ))) (x.opn (ys ++ σ)))
    {ψ : DForm} (hψ : φs[f]? = some ψ) (h1 : ψ = .const ∨ ψ.Rec) (h2 : ψ.ReadsIn (FormReads S (S.ntypes Φ b g) f) 0) (hU : ψ.ClassIn U) {φ : RForm} {x : Tree}
    (hφ : (C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) φs).forms[f]? = some φ) (hx : xf[f]? = some x) :
    RHypOf b.params ls c G S' ((S.open_ (b := b)).fieldVars (C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) φs) Ds xf f) φ x
      (ψ.ifRec ((S.hypAt Φ b ls c H σ.length a g f 0 ψ).opn σ)) := by
  have hf : f < C.fields.length := by rw [← hφs]; exact (List.getElem?_eq_some_iff.mp hψ).1
  rw [DCtor.forms_get, hψ] at hφ
  cases hφ
  rcases h1 with rfl | h1
  · rfl
  have e : ψ.ifRec ((S.hypAt Φ b ls c H σ.length a g f 0 ψ).opn σ) = some ((S.hypAt Φ b ls c H σ.length a g f 0 ψ).opn σ) := by
    cases ψ with
    | const => exact h1.elim
    | _ => rfl
  rw [e]
  have h3 := S.hyp_opn (Φ := Φ) (ls := ls) (g := g) (f := f) (a := a) hc (S' := S') (split_inj ((S.params.map Prod.fst ++ Tys).length + f))
    (Γ := S.params.map Prod.fst ++ Tys ++ C.fields.take f) (P := FormReads S (S.ntypes Φ b g) f) (σ := σ) rfl (by omega) hS hHa hH ψ
    (ys := []) (Bs := []) (z := (S.open_ (b := b)).fieldVars (C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) φs) Ds xf f)
    rfl hσ h2 (fun i hi => by
      have hi : FormReads S (S.ntypes Φ b g) f i := by simpa using hi
      obtain ⟨w, h4, h5⟩ := S.fieldVars_opn (Φ := Φ) (K := C.inVars b.params (selfLevels b.params) (S.params.map Prod.fst ++ Tys) φs) (C := C) rfl
        (hT.trans rfl) hf hDl hDs hD (by omega) (fun j hj => hxf j (by omega)) (i := i) (by rw [hT]; exact hi)
      exact ⟨w, by rw [List.append_nil]; exact h4, by simpa using h5⟩)
    (fun w t hw y hy => by
      rw [Skel.fieldVars] at hw
      dsimp only at hw
      split at hw
      · have h4 := List.mem_of_getElem? hw
        simp only [List.length_nil, Nat.add_zero]
        rcases List.mem_append.mp h4 with h4 | h4
        · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp h4
          exact hσ.mem (List.mem_of_getElem? (hDs p t hp)) hy
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h4
          rw [List.getElem?_take] at hj
          split at hj
          · rw [hxf j (by omega)] at hj
            cases hj
            exact hσ.getD hy
          · cases hj
      · cases hw) h1 hU
  rw [hxf f hf] at hx
  cases hx
  rw [List.append_nil] at h3
  exact h3

end DSkel

end Soulgem
