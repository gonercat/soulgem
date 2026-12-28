module

public import Soulgem.Rules.Truth.Det
public import Soulgem.Rules.Truth.Subst

/-! The constants, equations and projections of a new block hold in the model. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

theorem val_free {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {t : Term} {ρ ρ' : Nat → M.V} (h : ∀ i, t.hasVar i = true → ρ i = ρ' i) :
    val I v t ρ = val I v t ρ' := by
  have up {b : Term} {ρ ρ' : Nat → M.V} (x : M.V) (h : ∀ i, b.hasVar (i + 1) = true → ρ i = ρ' i) :
      ∀ i, b.hasVar i = true → cons x ρ i = cons x ρ' i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact h i hi
  induction t generalizing ρ ρ' with
  | var j => exact h j (by simp [Term.hasVar])
  | sort | const | lit => rfl
  | app a b ih1 ih2 =>
    simp only [Term.hasVar, Bool.or_eq_true] at h
    simp only [val, ih1 fun i hi => h i (.inl hi), ih2 fun i hi => h i (.inr hi)]
  | lam a b ih1 ih2 | pi a b ih1 ih2 =>
    simp only [Term.hasVar, Bool.or_eq_true] at h
    simp only [val, ih1 fun i hi => h i (.inl hi), fun x => ih2 (up x fun i hi => h i (.inr hi))]
  | letE a e b ih1 ih2 ih3 =>
    simp only [Term.hasVar, Bool.or_eq_true] at h
    simp only [val, ih2 fun i hi => h i (.inl (.inr hi)), ih3 (up _ fun i hi => h i (.inr hi))]
  | proj T i s ih => simp only [val, ih h]

/-- Field `p` is field `i`, or stands before it and a later field mentions it. -/
def Marked (c : Ctor) (i p : Nat) : Prop := p = i ∨ p < i ∧ ∃ q b, c.fields[q]? = some b ∧ p < q ∧ b.type.hasVar (q - 1 - p) = true

theorem marked_level {c : Ctor} {i p : Nat} {a : Field} (h : Marked c i p) (ha : c.fields[p]? = some a) : a.level ∈ Block.proofLevels c i :=
  List.mem_filterMap.2 ⟨(a, p), List.mk_mem_zipIdx_iff_getElem?.2 ha, ite_eq_left (h.imp_right fun ⟨h1, q, b, hb, h2, h3⟩ =>
    ⟨h1, List.any_eq_true.2 ⟨(b, q), List.mk_mem_zipIdx_iff_getElem?.2 hb, by simp [h2, h3]⟩⟩)⟩

section
variable {E : Env} {B : Block} {o : Bool} (hB : B.OK o E) {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V}
  (h : BlockSem I v B ρ) (hA : AtOK I v B ρ)
include hB h hA

omit hB in
theorem struct_elem {f : Family} (hf : f ∈ B.own) (h1 : f.ctors.length = 1) (h2 : f.indices = []) {c : Ctor} (hc : c ∈ f.ctors) {s : M.V}
    (hs : s ∈ val I v (f.at B f.name) ρ) : ∃ j fs, Rule I v B ρ (Ind I v B ρ) j 0 f c fs [] s := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
  have hj := own_get hj
  have hx : TelSat I v ρ f.indices [] := by rw [h2]; rfl
  have h4 : s ∈ coll (Ind I v B ρ j []) := fam_app h hA hj hx ▸ hs
  obtain ⟨k, f', c', fs, hr⟩ := ind_elim h ((mem_coll_ind h hj hx).1 h4)
  cases hj.symm.trans hr.1
  obtain ⟨k', hk'⟩ := List.getElem?_of_mem hc
  have e := (List.getElem?_eq_some_iff.1 hr.2).1
  have e' := (List.getElem?_eq_some_iff.1 hk').1
  obtain rfl : k = 0 := by omega
  obtain rfl : k' = 0 := by omega
  cases hk'.symm.trans hr.2
  exact ⟨j, fs, hr⟩

omit hB in
/-- If projections give the marked fields of each element, field `i` is an element of its type. -/
theorem proj_body {f : Family} (hf : f ∈ B.own) (h1 : f.ctors.length = 1) (h2 : f.indices = []) {c : Ctor} (hc : c ∈ f.ctors) {i : Nat} {A : Term}
    (hA' : (B.types c)[i]? = some A) (hap : ∀ {j fs t}, Rule I v B ρ (Ind I v B ρ) j 0 f c fs [] t → ∀ {p x}, Marked c i p → fs[p]? = some x → field p t = x)
    {s : M.V} (hs : s ∈ val I v (f.at B f.name) ρ) :
    let A' := A.subst fun v => if v < i then .proj f.name (i - 1 - v) (.var 0) else .var (v - i + 1)
    Ty (val I v A' (cons s ρ)) ∧ field i s ∈ val I v A' (cons s ρ) ∧ Flat s := by
  intro A'
  obtain ⟨j, fs, hr⟩ := struct_elem h hA hf h1 h2 hc hs
  have hl := rule_length hr
  have hi' : i < fs.length := by
    have := (List.getElem?_eq_some_iff.1 hA').1
    rw [types_length] at this; omega
  have hsat := (types_sat hA.fam).2 hr.3
  have hx := List.getElem?_eq_getElem hi'
  have hl' : (fs.take i).length = i := by rw [List.length_take]; omega
  have ha := List.getElem?_eq_getElem (hl ▸ hi')
  have e : val I v A' (cons s ρ) = val I v A (ext ρ (fs.take i)) := by
    have hA'' := hA'
    rw [Block.types, List.getElem?_mapIdx, ha] at hA''
    cases hA''
    have hge (m : Nat) : ext ρ (fs.take i) (m + i) = ρ m := by have := ext_ge (ρ := ρ) (xs := fs.take i) (i := m); rwa [hl'] at this
    rw [val_subst]; dsimp only; rw [close_atσ, atσ, val_subst, val_subst]
    refine val_free fun m hm => ?_
    rw [upn_eq]
    split
    · rename_i h3
      simp only [val, h3, ite_true]
      have h4 := hap hr (p := i - 1 - m) (.inr ⟨by omega, i, _, ha, by omega, by rwa [show i - 1 - (i - 1 - m) = m by omega]⟩)
        (List.getElem?_eq_getElem (by omega))
      have h5 := ext_get (ρ := ρ) (xs := fs.take i) (i := i - 1 - m) (by omega)
      rw [show (fs.take i).length - 1 - (i - 1 - m) = m by omega, List.getElem_take] at h5
      exact h4.trans h5.symm
    · rw [val_shift, val_shift]
      refine congrArg (val I v _) (funext fun q => ?_)
      simp only [Nat.not_lt_zero, ite_false, hge]
      rw [ite_eq_right (by omega)]
      simp only [val, Nat.add_sub_cancel]; rfl
  rw [e, hap hr (.inl rfl) hx]
  refine ⟨telTy_iff.1 (types_ty h hA.fam hr.1 hr.2) i A _ hA' (hsat.take i), (telSat_iff.1 hsat).2 i A _ hA' hx, ?_⟩
  rw [hr.5, ctorVal]
  split
  · exact .inl rfl
  · exact .inr ⟨_, Raw.data_top (fields_top h hr.1 hr.2 (good_ind h) (Nat.le_refl _) hr.3), rfl⟩
end

theorem elimVal_fits [Bd] {k : Nat} {B : Block} {v : Nat → Nat} (hv : Room k v) : Room k (elimVal B v) := by
  refine hv.of_le fun i => ?_
  simp only [elimVal]
  split
  · cases e : ((List.range B.univs).map (Level.param <| · + 1) ++ [Level.param 0])[i]? with
    | none => exact .inr ⟨i, by dsimp only; rw [e]; rfl⟩
    | some l =>
      rcases List.mem_append.1 (List.mem_of_getElem? e) with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact .inr ⟨j + 1, by dsimp only; rw [e]; rfl⟩
      · cases List.mem_singleton.1 h; exact .inr ⟨0, by dsimp only; rw [e]; rfl⟩
  · exact .inr ⟨i, rfl⟩

theorem motiveLevel_fits [Bd] {k : Nat} {B : Block} {v : Nat → Nat} (hv : Room k v) :
    B.motiveLevel.eval (elimVal B v) + 2 ≤ Bd.N := by
  have h := elimVal_fits (B := B) hv
  unfold Block.motiveLevel
  split
  · exact h.var _
  · obtain ⟨b, _, h⟩ := h; simp only [Level.eval]; omega

section
variable {E : Env} {𝓘 : Itps.{u}} {B : Block} {o : Bool} (hB : B.OK o E) (hI : ∀ M, BlockItp (𝓘 M) B) [Bd] (hb : BlockAt 𝓘 B)
include hB hI hb

omit hB in
theorem projAt {f : Family} (hf : f ∈ B.own) (h1 : f.ctors.length = 1) (h2 : f.indices = []) {c : Ctor} (hc : c ∈ f.ctors) {i : Nat} {A : Term}
    (hA' : (B.types c)[i]? = some A) {m : Nat} (ls : List Level) (v : Nat → Nat) (hv : Room m v) (hd : Fits (Bd.H (blockKey B)) m ls)
    (hap : ∀ {M : Model.{u}} {ρ : Nat → M.V}, BlockSem (𝓘 M) (levelVal v ls) B ρ → ∀ {j fs t},
      Rule (𝓘 M) (levelVal v ls) B ρ (Ind (𝓘 M) (levelVal v ls) B ρ) j 0 f c fs [] t → ∀ {p x}, Marked c i p → fs[p]? = some x → field p t = x) :
    ProjAt 𝓘 v ls f.name i (.lams (B.params ++ [f.at B f.name]) (A.subst fun v => if v < i then .proj f.name (i - 1 - v) (.var 0) else .var (v - i + 1))) := by
  by_cases hls : ls.length = B.univs
  · refine (hb (levelVal v ls) (hv.inst hd)).mono fun M hM ρ Ps s hT hs => ?_
    obtain ⟨hTy, hS⟩ := hM ρ
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    rw [← params_eval hls] at hT hs
    have e : 𝓘 M f.name ((Level.params B.univs).map (·.eval (levelVal v ls))) = _ := (hI M).type j f hj (levelVal v ls) ρ
    rw [show (Level.params B.univs).map (·.eval fun i => (ls[i]?.getD (.param i)).eval v) =
      (Level.params B.univs).map (·.eval (levelVal v ls)) from rfl, e] at hT hs
    have hfv ps (hp : TelSat (𝓘 M) (levelVal v ls) ρ B.params ps) : Ty (famVal (𝓘 M) (levelVal v ls) B (ext ρ ps) j f) := by
      have h3 := (famVal_mem (hS ps hp).1 (own_get hj)).1
      rw [Block.famType, h2] at h3
      exact U_Ty (by have := (hS ps hp).1.height; omega) h3
    obtain ⟨h3, h4⟩ := mem_aps_lamT hTy hfv hs
    have hat ps (hp : TelSat (𝓘 M) (levelVal v ls) ρ B.params ps) := (hS ps hp).2.fam j f (own_get hj)
    have hΘ : TelTy (𝓘 M) (levelVal v ls) ρ (B.params ++ [f.at B f.name]) :=
      telTy_append.2 ⟨hTy, fun ps hp => ⟨hat ps hp ▸ hfv ps hp, fun _ _ => trivial⟩⟩
    have body ps (hp : TelSat (𝓘 M) (levelVal v ls) ρ B.params ps) := @proj_body B M (𝓘 M) (levelVal v ls) (ext ρ ps) (hS ps hp).1 (hS ps hp).2 f hf h1 h2 c hc
      i A hA' (hap (hS ps hp).1)
    have key : ∀ zs, TelSat (𝓘 M) (levelVal v ls) ρ (B.params ++ [f.at B f.name]) zs →
        Ty (val (𝓘 M) (levelVal v ls) (A.subst fun v => if v < i then .proj f.name (i - 1 - v) (.var 0) else .var (v - i + 1)) (ext ρ zs)) := by
      intro zs hz
      obtain ⟨ps, _, rfl, hp, hz⟩ := telSat_append.1 hz
      obtain ⟨s, rfl, hs⟩ := telSat_single.1 hz
      rw [ext_append]
      exact (body ps hp hs).1
    have hs' := hat Ps h3 ▸ h4
    rw [val_instL]
    show Ty (aps (val _ (levelVal v ls) (Term.lams _ _) ρ) _) ∧ _ ∈ aps (val _ (levelVal v ls) (Term.lams _ _) ρ) _ ∧ _
    rw [val_lams, aps_lamT hΘ (fun zs hz => (key zs hz).1) (h3.append (telSat_single.2 ⟨s, rfl, hs'⟩)), ext_append]
    exact body Ps h3 hs'
  · refine .of_all fun M ρ Ps s _ hs => ?_
    rw [(hI M).arity f hf _ (by rw [List.length_map]; exact hls), aps_empty] at hs
    exact (not_mem_empty hs).elim

theorem block_proj {m : Nat} {p : Projection} (hp : p ∈ B.projections) (ls : List Level) (v : Nat → Nat) (hv : Room m v)
    (hd : Fits (Bd.H (blockKey B)) m ls) : ProjAt 𝓘 v ls p.typeName p.index p.type := by
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  split at hp
  · cases hp
  · rename_i hpr
    obtain ⟨h1, h2, h3⟩ := hB.proj f hf (by simpa using hpr)
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hp
    exact projAt hI hb hf h1 h2 hc (List.getElem?_eq_getElem hi) ls v hv hd fun h _ _ _ hr _ _ _ hx => ap_field hB h h3 hr hx

omit hB in
theorem block_proofs : ProofsAt 𝓘 B := by
  intro p hp ls v m h0 hv hd
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  split at hp
  · cases hp
  · rename_i hpr
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hpr
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hp
    refine projAt hI hb hf hpr.2 hpr.1.2 hc (List.getElem?_eq_getElem hi) ls v hv hd fun h _ fs _ hr p _ hm hx => ?_
    have ha := List.getElem?_eq_getElem (rule_length hr ▸ (List.getElem?_eq_some_iff.1 hx).1)
    refine ap_proof h hr ha ?_ hx
    have := h0 _ (marked_level hm ha) v
    rwa [Level.eval_inst] at this

theorem block_eqn {q : Eqn} (hq : q ∈ B.iotaEqns ++ B.projEqns ++ B.etaEqns) (v : Nat → Nat) (hv : Room (Bd.H (blockKey B)) v) :
    Ev fun M => ∀ ρ : Nat → M.V, val (𝓘 M) v q.lhs ρ = val (𝓘 M) v q.rhs ρ := by
  rcases List.mem_append.1 hq with hq | hq
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q, hq', rfl⟩ := List.mem_mapIdx.1 hq
      have hq' := List.getElem?_eq_getElem hq'
      generalize B.allCtors[q] = x at hq' ⊢
      obtain ⟨j, f, c⟩ := x
      refine ((hb (elimVal B v) (elimVal_fits hv)).and (Ev.height (motiveLevel_fits (B := B) hv))).mono fun M hM ρ => ?_
      obtain ⟨hTy, hS⟩ := hM.1 ρ
      dsimp only
      rw [val_motiveFirst, val_motiveFirst, val_lams, val_lams]
      refine lamT_congr fun zs hz => ?_
      exact iota_val hTy (fun ps hp => ⟨(hS ps hp).1, (hS ps hp).2, det_of_ok hB (hS ps hp).1⟩) hM.2
        (fun j f hf => by rw [elimVal_recLevels]; exact (hI M).recr j f hf v ρ) hq' hz
    · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
      split at hq
      · cases hq
      · rename_i hpr
        have hpr : f.hasProj = true := by simpa using hpr
        obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        rw [List.mem_range] at hi
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
        refine (hb v hv).mono fun M hM ρ => ?_
        dsimp only
        rw [val_lams, val_lams]
        refine lamT_congr fun zs hz => ?_
        obtain ⟨ps, fs, rfl, hp, hs⟩ := telSat_append.1 hz
        obtain ⟨hBS, hA⟩ := (hM ρ).2 ps hp
        have hr := (mk_rule hBS (own_get hj) hk ((types_sat hA.fam).1 hs)).1
        have hl := rule_length hr
        have hx := List.getElem?_eq_getElem (show i < fs.length by omega)
        rw [ext_append]
        show field _ (val _ _ (Term.apps _ _) _) = _
        rw [val_apps, val_vars0 hl.symm, val_shift_ext0 hl.symm, hA.ctor hr,
          ap_field hB hBS (hB.proj f hf hpr).2.2 hr hx]
        exact (val_var_get (ys := []) hx (by simp only [List.length_nil]; omega)).symm
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    split at hq
    · cases hq
    · rename_i hη
      have hpr := (Block.eta_wide (hB.eta f hf (by simpa using hη))).1
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
      refine (hb v hv).mono fun M hM ρ => ?_
      dsimp only
      rw [val_lams, val_lams]
      refine lamT_congr fun zs hz => ?_
      obtain ⟨ps, _, rfl, hp, hz⟩ := telSat_append.1 hz
      obtain ⟨s, rfl, hs⟩ := telSat_single.1 hz
      obtain ⟨hBS, hA⟩ := (hM ρ).2 ps hp
      obtain ⟨hp1, hp2, hi⟩ := hB.proj f hf hpr
      obtain ⟨j, fs, hr⟩ := struct_elem hBS hA hf hp1 hp2 hc hs
      have hl := rule_length hr
      have e : ((List.range c.fields.length).map fun i => Term.proj f.name i (.var 0)).map
          (val (𝓘 M) v · (ext (ext ρ ps) [s])) = fs := by
        refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_range]
        exact ap_field hB hBS hi hr (List.getElem?_eq_getElem h2)
      rw [ext_append, val_apps, e, val_shift_ext0 (xs := [s]) (m := 1) rfl, hA.ctor hr]; rfl

theorem blockModels (hr : ∀ c ∈ B.ctorConsts ++ B.recConsts, Bd.H (blockKey B) ≤ Bd.H c.name) (hm : Models E 𝓘) (hT : Models (Block.typesEnv E B) 𝓘) : Models (.induct B :: E) 𝓘 := by
  refine ⟨fun c hc v hv => ?_, fun d hd q hq v hv => ?_, fun d hd' p hp ls v m hv hd => ?_, fun B' hB' => ?_, fun c hc M us hu => ?_⟩
  · have hc : c ∈ (B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts := hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · refine hT.const c ?_ v hv
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
          exact List.mem_flatMap.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hf)), .head _⟩
        · obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hc'
          have hv := hv.mono (hr _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc', rfl⟩⟩)))
          refine (hb v hv).mono fun M hM ρ => ?_
          obtain ⟨hTy, hS⟩ := hM ρ
          have h1 := fun ps hp => ctor_mem (hS ps hp).1 (hS ps hp).2 (own_get hj) hk
          dsimp only
          rw [val_pis, (hI M).ctor f hf k c hk v ρ]
          exact ⟨piT_Ty hTy fun ps hp => (h1 ps hp).2, lamT_mem hTy (fun ps hp => (h1 ps hp).2) fun ps hp => (h1 ps hp).1⟩
      · have hv₁ := hv.mono (hr _ (List.mem_append_right _ hc))
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hc
        have hj := List.getElem?_eq_getElem hj
        generalize B.fams[j] = f at hj ⊢
        refine ((hb (elimVal B v) (elimVal_fits hv₁)).and (Ev.height (motiveLevel_fits (B := B) hv₁))).mono fun M hM ρ => ?_
        obtain ⟨hTy, hS⟩ := hM.1 ρ
        have h1 := recVal_mem hTy (fun ps hp => ⟨(hS ps hp).1, (hS ps hp).2, det_of_ok hB (hS ps hp).1⟩) hM.2 hj
        dsimp only
        rw [val_motiveFirst, (hI M).recr j f hj v ρ, List.append_assoc]
        exact h1.symm
    · exact hm.const c hc v hv
  · cases hd with
    | head => exact block_eqn hB hI hb hq v hv
    | tail _ hd => exact hm.eqn d hd q hq v hv
  · cases hd' with
    | head => exact block_proj hB hI hb hp ls v hv hd
    | tail _ hd' => exact hm.proj d hd' p hp ls v m hv hd
  · exact hm.proofs B' ((List.mem_cons.1 hB').resolve_left nofun)
  · have hc : c ∈ (B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts := hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
          exact eq_params hu ▸ own_top hI hj _
        · obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hc'
          rw [eq_params hu]
          dsimp only
          rw [(hI M).ctor f hf k c hk _ fun _ => empty]
          refine top_lamT fun _ => top_lamT fun _ => ?_
          unfold ctorVal; split
          · exact .empty
          · exact top_code _
      · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hc
        rw [eq_params hu]
        dsimp only
        rw [(hI M).recr j _ (List.getElem?_eq_getElem hj) _ fun _ => empty]
        exact top_lamT fun _ => top_lamT fun _ => top_lamT fun _ => top_lamT fun h => absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · exact hm.top c hc M us hu
end

end OwnTheory
