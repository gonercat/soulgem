module

public import Soulgem.Rules.Truth.BlockLoc
public import Soulgem.Rules.Truth.Junk
public import Soulgem.Rules.TPrem

/-! What the rules for inductive types say about the model. The type of a field does not depend on the values of earlier
recursive fields: with those empty and every family constantly `one`, the context is still satisfied, so the type is not empty. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model
open Inj TE

universe u

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

theorem piT_ty {Δ : Tele} {ρ : Nat → M.V} {B : List M.V → M.V} (h : Ty (piT I v ρ Δ B)) :
    TelTy I v ρ Δ ∧ ∀ ys, TelSat I v ρ Δ ys → Ty (B ys) := by
  classical
  induction Δ generalizing ρ B with
  | nil => exact ⟨trivial, fun ys hy => by cases hy; exact h⟩
  | cons A Δ ih =>
    have h1 : Ty (val I v A ρ) ∧ ∀ x ∈ val I v A ρ, Ty (piT I v (push x ρ) Δ fun xs => B (x :: xs)) :=
      Classical.byContradiction fun hn => h.ne (ite_eq_right hn)
    refine ⟨⟨h1.1, fun x hx => (ih (h1.2 x hx)).1⟩, ?_⟩
    rintro _ ⟨x, ys, rfl, hx, hy⟩
    exact (ih (h1.2 x hx)).2 ys hy

theorem telSat_of_ty {Δ : Tele} {ρ : Nat → M.V} {g : List M.V → M.V} (ht : TelTy I v ρ Δ)
    (hg : ∀ xs, TelSat I v ρ Δ xs → Ty (g xs)) {ys : List M.V} (hy : Ty (aps (lamT I v ρ Δ g) ys)) : TelSat I v ρ Δ ys := by
  induction Δ generalizing ρ g ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons a ys =>
      have hy : Ty (aps (ap (g []) a) ys) := hy
      rw [(hg [] rfl).2.1, ap_code (El_top (hg [] rfl).1), aps_empty] at hy
      exact (hy.ne rfl).elim
  | cons A Δ ih =>
    have h1 := fun x hx => lamT_top (ht.2 x hx) fun ys hy => (hg _ ⟨x, ys, rfl, hx, hy⟩).1
    cases ys with
    | nil => exact (Lam_not_Ty ht.1.1 h1 hy).elim
    | cons a ys =>
      have hy : Ty (aps (ap (Lam _ _) a) ys) := hy
      by_cases ha : a ∈ val I v A ρ
      · rw [ap_Lam ht.1.1 h1 ha] at hy
        exact ⟨a, ys, rfl, ha, ih (ht.2 a ha) (fun ys hy => hg _ ⟨a, ys, rfl, ha, hy⟩) hy⟩
      · rw [ap_Lam_out ht.1.1 h1 ha, aps_empty] at hy
        exact (hy.ne rfl).elim

theorem junk_void {c : Ctor} {fs : List M.V} {ρ : Nat → M.V} (i : Nat) : Junk (pushes ρ (void c fs) i) (pushes ρ fs i) := by
  have hl : (void c fs).length = fs.length := List.length_mapIdx
  by_cases h : i < fs.length
  · have e1 := pushes_getElem (σ := ρ) (as := fs) (i := fs.length - 1 - i) (by omega)
    have e2 := pushes_getElem (σ := ρ) (as := void c fs) (i := fs.length - 1 - i) (by omega)
    rw [show fs.length - 1 - (fs.length - 1 - i) = i by omega] at e1
    rw [show (void c fs).length - 1 - (fs.length - 1 - i) = i by omega] at e2
    rw [e1, e2]
    simp only [void, List.getElem_mapIdx]
    split
    · exact .empty _
    · exact .refl _
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + fs.length := ⟨i - fs.length, by omega⟩
    rw [pushes_add]
    have := pushes_add (σ := ρ) (as := void c fs) (i := j)
    rw [hl] at this
    rw [this]; exact .refl _

variable {B : Block} {ρ : Nat → M.V}

theorem occ_val {Fs fs : List M.V} {F : M.V} {p j : Nat} {γ : Tele} {is : List Term} (hF : Fs.length = B.fams.length)
    (hl : fs.length = p) (hj : Fs[j]? = some F) : val I v (B.occurrence p γ j is) (pushes (pushes ρ Fs) fs) =
      piT I v (pushes ρ fs) γ fun ys => aps F (is.map (val I v · (pushes (pushes ρ fs) ys))) := by
  rw [Block.occurrence, val_pis]
  have e : Tele.shift γ B.fams.length p = Tele.shift γ Fs.length fs.length := by rw [hF, hl]
  rw [e, piT_shift]
  refine piT_congr fun ys hy => ?_
  rw [val_apps, List.map_map]
  have h7 : val I v (.var (γ.length + p + (B.fams.length - 1 - j))) (pushes (pushes (pushes ρ Fs) fs) ys) = F := by
    rw [← pushes_append]
    exact val_var_get hj (by rw [List.length_append, hy.length, hl, hF]; omega)
  rw [h7]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  show val I v (i.shift _ _) _ = _
  rw [← pushes_append, val_shift_ext hF.symm (by rw [List.length_append, hy.length, hl]), pushes_append]
end

/-- The rules for inductive types, in the model. -/
theorem blockSem [Bd] {E : Env} {𝓘 : Itps.{u}} {t : Nat} {Con : TyD → Prop} (h : Models E 𝓘) {B : Block} (hb : Blk Bd.base E B t Con) (v : Nat → Nat) (hv : Room t v) :
    Ev fun M => ∀ ρ : Nat → M.V, TelTy (𝓘 M) v ρ B.params ∧ ∀ ps, TelSat (𝓘 M) v ρ B.params ps →
      BlockSem (𝓘 M) v B (pushes ρ ps) := by
  have hB := hb.ok
  have hK := hb.steps.keys
  have R : Ready (bdS t E) (TyIn Bd.base E) := ready hb.steps hb.typed
  have h1 := isTele_sound h v hv hK hb.bj.params
  have h2 : Ev fun M => ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ ρ : Nat → M.V,
      Sat (𝓘 M) v B.params.reverse ρ → TelTy (𝓘 M) v ρ f.indices :=
    .all_getElem? fun j f hf => isTele_sound h v hv hK (hb.bj.indices f (List.mem_of_getElem? hf))
  have h3 : Ev fun M => ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ (k : Nat) (c : Ctor), f.ctors[k]? = some c →
      ∀ (p : Nat) (a : Field), c.fields[p]? = some a → a.level.eval v ≤ M.N ∧
      (∀ ρ : Nat → M.V, Sat (𝓘 M) v (B.ctorCtx c p) ρ → val (𝓘 M) v a.type ρ ∈ U (a.level.eval v)) ∧
      (a.recur = none → ∃ A : Term, (∀ ρ : Nat → M.V, Sat (𝓘 M) v (B.ctorCtx c p) ρ →
            val (𝓘 M) v a.type ρ = val (𝓘 M) v (A.shift B.fams.length p) ρ) ∧ JunkMono v M (𝓘 M) (B.ctorCtx c p) (A.shift B.fams.length p)) ∧
      ∀ γ j is, a.recur = some (γ, j, is) → (∀ ρ : Nat → M.V, Sat (𝓘 M) v (B.ctorCtx c p) ρ →
        val (𝓘 M) v a.type ρ = val (𝓘 M) v (B.occurrence p γ j is) ρ) ∧ JunkMono v M (𝓘 M) (B.ctorCtx c p) (B.occurrence p γ j is) := by
    refine .all_getElem? fun j f hf => .all_getElem? fun k c hc => .all_getElem? fun p a ha => ?_
    have hC := hb.bj.ctors j f hf c (List.mem_of_getElem? hc)
    have hD {A T : Term} (hA : J (bdS t E) B.univs (B.ctorCtx c p) a.type A T) := (sound h v hv hK hA).and (junk h v hv hK R.cl hA)
    have h4 := (hD (hC.fields p a ha)).and (Ev.height (n := a.level.eval v) (by have := hv.lvl0 ((hC.univ a (List.mem_of_getElem? ha)).2.mono (Nat.le_succ _)); omega))
    cases hr : a.recur with
    | none =>
      obtain ⟨A, _, hA⟩ := hC.free p a ha hr
      exact (h4.and (hD hA)).mono fun M hM =>
        ⟨hM.1.2, fun ρ hρ => (hM.1.1.1 ρ hρ).2.1, fun _ => ⟨A, fun ρ hρ => (hM.2.1 ρ hρ).2.2, hM.2.2.2⟩, fun _ _ _ h => (nomatch h)⟩
    | some r =>
      obtain ⟨γ, j', is⟩ := r
      obtain ⟨_, _, hA⟩ := hC.recur p a _ _ _ ha hr
      exact (h4.and (hD hA)).mono fun M hM =>
        ⟨hM.1.2, fun ρ hρ => (hM.1.1.1 ρ hρ).2.1, fun h => (nomatch h), fun _ _ _ h => by cases h; exact ⟨fun ρ hρ => (hM.2.1 ρ hρ).2.2, hM.2.2.2⟩⟩
  have h5 : Ev fun M => ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ (k : Nat) (c : Ctor), f.ctors[k]? = some c →
      ∀ ρ : Nat → M.V, Sat (𝓘 M) v (B.ctorCtx c c.fields.length) ρ →
        TelSat (𝓘 M) v (fun i => ρ (i + (B.fams.length + c.fields.length))) f.indices (c.indices.map fun i => val (𝓘 M) v (i.shift B.fams.length c.fields.length) ρ) := by
    refine .all_getElem? fun j f hf => .all_getElem? fun k c hc => ?_
    have hC := hb.bj.ctors j f hf c (List.mem_of_getElem? hc)
    have ht := hC.target
    simp only [Block.occurrence, Tele.shift, List.mapIdx_nil, Term.pis, List.foldr_nil, List.length_nil,
      Nat.zero_add, Nat.add_zero] at ht
    have hΓ := ctorCtx_ok (ctx₀_ok R.cl hb.bj.params hb.bj.indices hb.bj.level hb.bj.bound) (fun p a ha _ => ⟨_, hC.fields p a ha⟩) _ (Nat.le_refl _)
    have hj := (List.getElem?_eq_some_iff.1 hf).1
    have hA : (B.ctorCtx c c.fields.length)[c.fields.length + (B.fams.length - 1 - j)]? = some ((B.famType f).shift j 0) := by
      rw [ctorCtx_eq, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [famTele]; omega),
        List.getElem?_reverse (by simp [famTele]; omega)]
      simp only [List.length_reverse, List.length_map, List.length_take, Nat.min_self, famTele, List.length_mapIdx]
      rw [show B.fams.length - 1 - (c.fields.length + (B.fams.length - 1 - j) - c.fields.length) = j by omega]
      simp [hf]
    have h6 : J (bdS t E) B.univs (B.ctorCtx c c.fields.length) (.var (c.fields.length + (B.fams.length - 1 - j))) (.var (c.fields.length + (B.fams.length - 1 - j)))
        ((Term.pis f.indices (.sort B.level)).subst fun i => .var (i + (B.fams.length + c.fields.length))) := by
      obtain ⟨_, h⟩ := hΓ.get R.cl hA
      have := J.var hA h
      rw [Term.shift_shift (Nat.le_refl _) (Nat.zero_le _), shift_wk] at this
      rwa [show (fun i => Term.var (i + (B.fams.length + c.fields.length))) = fun i => .var (i + (j + (c.fields.length + (B.fams.length - 1 - j) + 1))) from funext fun i => congrArg Term.var (by omega)]
    exact (args_sound h v hv hK (R.good.args_of hΓ h6 ht (.inr ⟨_, _, rfl, rfl⟩))).mono fun M hM ρ hρ => by simpa only [List.map_map, Function.comp_def, val] using hM ρ hρ
  refine ((((h1.and h2).and h3).and h5).and (Ev.height (hv.lvl0 (hb.bj.bound.mono (Nat.le_succ _))))).mono fun M hM ρ => ?_
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, hN⟩ := hM
  refine ⟨h1 ρ sat_nil, fun ps hps => ?_⟩
  have hρ := sat_nil.ext (h1 ρ sat_nil) hps
  rw [List.append_nil] at hρ
  have hidx : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → TelTy (𝓘 M) v (pushes ρ ps) f.indices :=
    fun j f hf => h2 j f hf _ hρ
  have hft := famTele_ty (B := B) hN hidx
  have hsat {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) {Fs : List M.V}
      (hF : FamOK (𝓘 M) v B (pushes ρ ps) Fs) : ∀ {p : Nat}, p ≤ c.fields.length → ∀ {fs}, FieldsSat (𝓘 M) v (pushes ρ ps) Fs c p fs →
      Sat (𝓘 M) v (B.ctorCtx c p) (pushes (pushes (pushes ρ ps) Fs) fs) := by
    have hs0 := (sat_nil.ext (h1 ρ sat_nil) hps).ext hft (famTele_sat hF)
    intro p hp fs hs
    rw [ctorCtx_eq]
    refine hs0.ext ?_ hs
    induction p generalizing fs with
    | zero => trivial
    | succ p ih =>
      have hsp := FieldsSat.take hs (Nat.le_succ p)
      have h6 := ih (by omega) hsp
      have ha := List.getElem?_eq_getElem (show p < c.fields.length by omega)
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append]
      refine telTy_append.2 ⟨h6, fun xs hx => ⟨?_, fun _ _ => trivial⟩⟩
      have h7 := hs0.ext h6 hx
      rw [← ctorCtx_eq] at h7
      obtain ⟨h8, h9⟩ := h3 j f hf k c hc p _ ha
      exact U_Ty h8 (h9.1 _ h7)
  have hle {c : Ctor} {p : Nat} {a : Field} (ha : c.fields[p]? = some a) : p ≤ c.fields.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1
  have hlen {c : Ctor} {p : Nat} {a : Field} {fs Fs : List M.V} (ha : c.fields[p]? = some a)
      (hs : FieldsSat (𝓘 M) v (pushes ρ ps) Fs c p fs) : fs.length = p := ((fieldsSat_iff (hle ha)).1 hs).1
  let Fs₁ : List M.V := B.fams.map fun f => lamT (𝓘 M) v (pushes ρ ps) f.indices fun _ => one
  have hone : Ty (one : M.V) := U_Ty (Nat.zero_le _) (one_mem_U (Nat.zero_le _))
  have hF₁ : FamOK (𝓘 M) v B (pushes ρ ps) Fs₁ := by
    refine ⟨List.length_map _, fun j f F hf hF => ?_⟩
    simp only [Fs₁, List.getElem?_map, hf, Option.map_some, Option.some.injEq] at hF
    subst hF
    exact lamT_mem (hidx j f hf) (fun _ _ => U_Ty (k := B.level.eval v + 1) (by omega) (U_mem_U (by omega))) fun _ _ => one_mem_U (by omega)
  have hvl {c : Ctor} {fs : List M.V} : (void c fs).length = fs.length := List.length_mapIdx
  have hTy {j k p : Nat} {f : Family} {c : Ctor} {a : Field} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
      (ha : c.fields[p]? = some a) {Fs fs : List M.V} (hF : FamOK (𝓘 M) v B (pushes ρ ps) Fs) (hs : FieldsSat (𝓘 M) v (pushes ρ ps) Fs c p fs) :
      Ty (val (𝓘 M) v a.type (pushes (pushes (pushes ρ ps) Fs) fs)) :=
    have h6 := h3 j f hf k c hc p a ha; U_Ty h6.1 (h6.2.1 _ (hsat hf hc hF (hle ha) hs))
  have hnone {j k p : Nat} {f : Family} {c : Ctor} {a : Field} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
      (ha : c.fields[p]? = some a) {A : Term}
      (h6 : ∀ ρ : Nat → M.V, Sat (𝓘 M) v (B.ctorCtx c p) ρ → val (𝓘 M) v a.type ρ = val (𝓘 M) v (A.shift B.fams.length p) ρ)
      (h7 : JunkMono v M (𝓘 M) (B.ctorCtx c p) (A.shift B.fams.length p)) {Fs fs : List M.V} (hF : FamOK (𝓘 M) v B (pushes ρ ps) Fs)
      (hs : FieldsSat (𝓘 M) v (pushes ρ ps) Fs c p fs) (hv : FieldsSat (𝓘 M) v (pushes ρ ps) Fs₁ c p (void c fs)) :
      val (𝓘 M) v a.type (pushes (pushes (pushes ρ ps) Fs) fs) = val (𝓘 M) v A (pushes (pushes ρ ps) (void c fs)) := by
    have h8 := hTy hf hc ha hF₁ hv
    rw [h6 _ (hsat hf hc hF₁ (hle ha) hv), val_shift_ext hF₁.1.symm (hlen ha hv).symm] at h8
    have h9 := h7 _ (pushes (pushes (pushes ρ ps) Fs) (void c fs)) (hsat hf hc hF (hle ha) hs) junk_void
    rw [val_shift_ext hF.1.symm (hlen ha hv).symm] at h9
    exact (h6 _ (hsat hf hc hF (hle ha) hs)).trans (h9.eq_of_ty' h8).symm
  have hsome {j k p : Nat} {f : Family} {c : Ctor} {a : Field} {γ : Tele} {j' : Nat} {is : List Term} (hf : B.fams[j]? = some f)
      (hc : f.ctors[k]? = some c) (ha : c.fields[p]? = some a) (hr : a.recur = some (γ, j', is)) {Fs fs : List M.V}
      (hF : FamOK (𝓘 M) v B (pushes ρ ps) Fs) (hs : FieldsSat (𝓘 M) v (pushes ρ ps) Fs c p fs)
      (hv : FieldsSat (𝓘 M) v (pushes ρ ps) Fs₁ c p (void c fs)) :
      empty ∈ val (𝓘 M) v a.type (pushes (pushes (pushes ρ ps) Fs₁) (void c fs)) ∧ ∀ F, Fs[j']? = some F →
        val (𝓘 M) v a.type (pushes (pushes (pushes ρ ps) Fs) fs) =
          piT (𝓘 M) v (pushes (pushes ρ ps) (void c fs)) γ fun ys => aps F (is.map (val (𝓘 M) v · (pushes (pushes (pushes ρ ps) (void c fs)) ys))) := by
    obtain ⟨h6, h7⟩ := (h3 j f hf k c hc p a ha).2.2.2 _ _ _ hr
    have hpos := ((hB.ctors j f hf c (List.mem_of_getElem? hc)).fields p a ha).positive
    rw [hr] at hpos
    have hf' := List.getElem?_eq_getElem hpos.1
    have hj₁ : Fs₁[j']? = some (lamT (𝓘 M) v (pushes ρ ps) B.fams[j'].indices fun _ => one) := by simp only [Fs₁, List.getElem?_map, hf', Option.map_some]
    have h8 := hTy hf hc ha hF₁ hv
    have h9 := (h6 _ (hsat hf hc hF₁ (hle ha) hv)).trans (occ_val hF₁.1 (hlen ha hv) hj₁)
    rw [h9] at h8 ⊢
    obtain ⟨h10, h11⟩ := piT_ty h8
    have h12 := fun ys hy => telSat_of_ty (hidx _ _ hf') (fun _ _ => hone) (h11 ys hy)
    refine ⟨?_, fun F hj => ?_⟩
    · rw [← lamT_empty h10]
      refine lamT_mem h10 h11 fun ys hy => ?_
      rw [aps_lamT (hidx _ _ hf') (fun _ _ => hone.1) (h12 ys hy)]
      exact mem_one.2 rfl
    · have h13 := h7 _ (pushes (pushes (pushes ρ ps) Fs) (void c fs)) (hsat hf hc hF (hle ha) hs) junk_void
      rw [occ_val hF.1 (hlen ha hv) hj] at h13
      refine (h6 _ (hsat hf hc hF (hle ha) hs)).trans (h13.eq_of_ty' (piT_Ty h10 fun ys hy => ?_)).symm
      exact U_Ty (k := B.level.eval v) (by omega) (aps_mem (hF.2 _ _ F hf' hj) (h12 ys hy))
  have hvoid {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) {Fs : List M.V}
      (hF : FamOK (𝓘 M) v B (pushes ρ ps) Fs) : ∀ {p : Nat}, p ≤ c.fields.length → ∀ {fs}, FieldsSat (𝓘 M) v (pushes ρ ps) Fs c p fs →
      FieldsSat (𝓘 M) v (pushes ρ ps) Fs₁ c p (void c fs) := by
    intro p hp
    induction p with
    | zero => intro fs hs; cases hs; exact rfl
    | succ p ih =>
      intro fs hs
      obtain ⟨hl, hs'⟩ := (fieldsSat_iff hp).1 hs
      have hsp := FieldsSat.take hs (Nat.le_succ p)
      have ih := ih (by omega) hsp
      refine (fieldsSat_iff hp).2 ⟨hvl.trans hl, fun i a x hi ha hx => ?_⟩
      rw [← void_take]
      by_cases hip : i < p
      · have := ((fieldsSat_iff (by omega)).1 ih).2 i a x hip ha (by rw [void_take, List.getElem?_take, ite_eq_left hip]; exact hx)
        rwa [← void_take, List.take_take, Nat.min_eq_left (by omega)] at this
      · obtain rfl : i = p := by omega
        simp only [void, List.getElem?_mapIdx, Option.map_eq_some_iff, ha, Option.bind_some] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        cases hr : a.recur with
        | none =>
          obtain ⟨A, h6, h7⟩ := (h3 j f hf k c hc i a ha).2.2.1 hr
          have h8 := hs' i a y hi ha hy
          rw [hnone hf hc ha h6 h7 hF hsp ih] at h8
          rw [h6 _ (hsat hf hc hF₁ (hle ha) ih), val_shift_ext hF₁.1.symm (hlen ha ih).symm]
          exact h8
        | some r => exact (hsome hf hc ha hr hF hsp ih).1
  refine ⟨hN, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k p f c a hf hc ha Fs fs hF hs
    exact (h3 j f hf k c hc p a ha).2.1 _ (hsat hf hc hF (hle ha) hs)
  · intro j k p f c a hf hc ha
    refine ⟨(h3 j f hf k c hc p a ha).1, ?_⟩
    exact ((hB.ctors j f hf c (List.mem_of_getElem? hc)).fields p a ha).univ.imp (fun h => h v) fun h => h v
  · intro j k p f c a hf hc ha hr
    obtain ⟨A, h6, h7⟩ := (h3 j f hf k c hc p a ha).2.2.1 hr
    exact ⟨A, fun hF hs => hnone hf hc ha h6 h7 hF hs (hvoid hf hc hF (hle ha) hs)⟩
  · intro j k p f c a γ j' is hf hc ha hr
    have hpos := ((hB.ctors j f hf c (List.mem_of_getElem? hc)).fields p a ha).positive
    rw [hr] at hpos
    refine ⟨hpos.1, fun {Fs fs F fs'} hF hs hj e => ?_⟩
    rcases e with rfl | rfl
    · exact (((h3 j f hf k c hc p a ha).2.2.2 _ _ _ hr).1 _ (hsat hf hc hF (hle ha) hs)).trans (occ_val hF.1 (hlen ha hs) hj)
    · exact (hsome hf hc ha hr hF hs (hvoid hf hc hF (hle ha) hs)).2 F hj
  · intro j k f c hf hc Fs fs hF hs
    have hl : fs.length = c.fields.length := ((fieldsSat_iff (Nat.le_refl _)).1 hs).1
    have h6 := h5 j f hf k c hc _ (hsat hf hc hF (Nat.le_refl _) hs)
    have e : (fun i => pushes (pushes (pushes ρ ps) Fs) fs (i + (B.fams.length + c.fields.length))) = pushes ρ ps := funext fun i => by
      rw [← hF.1, ← hl, ← Nat.add_assoc, pushes_add, pushes_add]
    rw [e] at h6
    rwa [List.map_congr_left fun i _ => val_shift_ext hF.1.symm hl.symm] at h6

end OwnTheory

