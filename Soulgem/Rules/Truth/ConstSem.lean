module

public import Soulgem.Rules.Truth.ConstLoc

/-! Types of the generated constants and the computation rules, in the model. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

theorem aps_append {f : M.V} {xs ys : List M.V} : aps f (xs ++ ys) = aps (aps f xs) ys := List.foldl_append

theorem piT_append {Δ Δ' : Tele} {ρ : Nat → M.V} {B : List M.V → M.V} : piT I v ρ (Δ ++ Δ') B =
    piT I v ρ Δ fun xs => piT I v (ext ρ xs) Δ' fun ys => B (xs ++ ys) := by
  induction Δ generalizing ρ B with
  | nil => rfl
  | cons A Δ ih => exact Pi_congr rfl fun x _ => ih

theorem telSat_length_le {Δ : Tele} {ρ : Nat → M.V} {xs : List M.V} {i : Nat} (hi : i < Δ.length)
    (h : TelSat I v ρ (Δ.take i) xs) : xs.length = i := by
  rw [h.length, List.length_take]; omega

/-! ### Moved terms -/

section
variable {ρ : Nat → M.V} {Xs fs hs : List M.V} {X K p s : Nat} (hX : X = Xs.length) (hK : K = fs.length)
  (hp : p ≤ K) (hs' : s = hs.length)
include hX hK hp hs'

theorem val_move {t : Term} {e : Nat} {ys : List M.V} (he : e = ys.length) :
    val I v (Block.move X K p s e t) (ext (ext (ext (ext ρ Xs) fs) hs) ys) = val I v t (ext (ext ρ (fs.take p)) ys) := by
  have h1 : ext (ext (ext ρ Xs) fs) hs = ext (ext (ext ρ Xs) (fs.take p)) (fs.drop p ++ hs) := by
    rw [← ext_append, ← ext_append (xs := fs.take p), ← List.append_assoc, List.take_append_drop]
  rw [Block.move, h1, val_shift_ext (by simp only [List.length_append, List.length_drop]; omega) he,
    ← ext_append, val_shift_ext hX (by simp only [List.length_append, List.length_take]; omega), ext_append]

theorem moveT_aux {γ : Tele} : ∀ {ys : List M.V} {B : List M.V → M.V},
    piT I v (ext (ext (ext (ext ρ Xs) fs) hs) ys) (γ.mapIdx fun e t => Block.move X K p s (ys.length + e) t) B =
      piT I v (ext (ext ρ (fs.take p)) ys) γ B ∧
    lamT I v (ext (ext (ext (ext ρ Xs) fs) hs) ys) (γ.mapIdx fun e t => Block.move X K p s (ys.length + e) t) B =
      lamT I v (ext (ext ρ (fs.take p)) ys) γ B := by
  induction γ with
  | nil => exact ⟨rfl, rfl⟩
  | cons A γ ih =>
    intro ys B
    have e : (fun (e : Nat) (t : Term) => Block.move X K p s (ys.length + (e + 1)) t) =
        fun e t => Block.move X K p s ((ys ++ [default]).length + e) t := by
      funext e t; simp only [List.length_append, List.length_singleton]; congr 1; omega
    rw [List.mapIdx_cons]
    simp only [Nat.add_zero]
    have hA := val_move (I := I) (v := v) (ρ := ρ) (t := A) hX hK hp hs' (ys := ys) rfl
    refine ⟨Pi_congr hA fun x _ => ?_, Lam_congr hA fun x _ => ?_⟩
    · have := (ih (ys := ys ++ [x]) (B := fun xs => B (x :: xs))).1
      rw [← ext_snoc, ← ext_snoc] at this
      simp only [List.length_append, List.length_singleton] at this e
      rw [e]; exact this
    · have := (ih (ys := ys ++ [x]) (B := fun xs => B (x :: xs))).2
      rw [← ext_snoc, ← ext_snoc] at this
      simp only [List.length_append, List.length_singleton] at this e
      rw [e]; exact this

theorem piT_move {γ : Tele} {B : List M.V → M.V} : piT I v (ext (ext (ext ρ Xs) fs) hs) (γ.mapIdx (Block.move X K p s)) B =
    piT I v (ext ρ (fs.take p)) γ B := by
  have := (moveT_aux (I := I) (v := v) (ρ := ρ) hX hK hp hs' (γ := γ) (ys := []) (B := B)).1
  simp only [List.length_nil, Nat.zero_add] at this
  exact this

theorem lamT_move {γ : Tele} {B : List M.V → M.V} : lamT I v (ext (ext (ext ρ Xs) fs) hs) (γ.mapIdx (Block.move X K p s)) B =
    lamT I v (ext ρ (fs.take p)) γ B := by
  have := (moveT_aux (I := I) (v := v) (ρ := ρ) hX hK hp hs' (γ := γ) (ys := []) (B := B)).2
  simp only [List.length_nil, Nat.zero_add] at this
  exact this
end

/-! ### The families and constructors of a block -/

noncomputable def famVal (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (j : Nat) (f : Family) : M.V :=
  lamT I v ρ f.indices fun xs => coll (Ind I v B ρ j xs)

theorem val_close_of {B : Block} {ρ : Nat → M.V} {Fs : List M.V} (hF : Fs.length = B.fams.length)
    (hf : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → Fs[j]? = some (val I v (f.at B f.name) ρ))
    {A : Term} {fs : List M.V} {p : Nat} (hp : p = fs.length) :
    val I v (B.close p A) (ext ρ fs) = val I v A (ext (ext ρ Fs) fs) := by
  subst hp
  rw [Block.close, val_subst]
  congr 1; funext i
  split
  · exact ext_lt ‹_›
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + fs.length := ⟨i - fs.length, by omega⟩
    rw [ext_ge, Nat.add_sub_cancel]
    by_cases hm : m < B.fams.length
    · have hj : B.fams.length - 1 - m < B.fams.length := by omega
      rw [List.getElem?_eq_getElem hj]
      simp only
      rw [ite_eq_left (by omega), val_shift_ext0 rfl]
      exact (val_var_get (I := I) (v := v) (ys := []) (hf _ _ (List.getElem?_eq_getElem hj))
        (by simp only [List.length_nil]; omega)).symm
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + B.fams.length := ⟨m - B.fams.length, by omega⟩
      have hr : ext ρ Fs (m + B.fams.length) = ρ m := by rw [← hF, ext_ge]
      have hl : val I v (.var (m + B.fams.length + fs.length - B.fams.length)) (ext ρ fs) = ρ m := by
        rw [show m + B.fams.length + fs.length - B.fams.length = m + fs.length by omega]; exact ext_ge
      rw [hr]
      split
      · rw [ite_eq_right (by omega)]; exact hl
      · exact hl

/-- The constants of the block and of its nested occurrences have the intended values at the parameters `ρ`. -/
structure AtOK (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) : Prop where
  fam : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → val I v (f.at B f.name) ρ = famVal I v B ρ j f
  ctor : ∀ {j k f c fs xs t}, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t → aps (val I v (f.at B c.name) ρ) fs = t

section
variable {B : Block} {ρ : Nat → M.V} (h : BlockSem I v B ρ)

theorem val_close (hf : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → val I v (f.at B f.name) ρ = famVal I v B ρ j f)
    {A : Term} {fs : List M.V} {p : Nat} (hp : p = fs.length) :
    val I v (B.close p A) (ext ρ fs) = val I v A (ext (ext ρ (famVals I v B ρ (Ind I v B ρ))) fs) :=
  val_close_of (by simp only [famVals, List.length_mapIdx]) (fun j f hj => (famVals_get hj).trans (congrArg some (hf j f hj).symm)) hp

section
variable (hA : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → val I v (f.at B f.name) ρ = famVal I v B ρ j f)
include h hA

omit h in
theorem types_sat {c : Ctor} {fs : List M.V} : TelSat I v ρ (B.types c) fs ↔
    FieldsSat I v ρ (famVals I v B ρ (Ind I v B ρ)) c c.fields.length fs := by
  rw [fieldsSat_iff (Nat.le_refl _), telSat_iff, types_length]
  refine and_congr_right fun hl => forall_congr' fun p => ⟨fun h1 a x hp ha hx => ?_, fun h1 A x hA' hx => ?_⟩
  · rw [← val_close hA (p := p) (by rw [List.length_take]; omega)]
    exact h1 _ x (by simp only [Block.types, List.getElem?_mapIdx, ha, Option.map_some]) hx
  · simp only [Block.types, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA'
    obtain ⟨a, ha, rfl⟩ := hA'
    have hp := (List.getElem?_eq_some_iff.1 ha).1
    rw [val_close hA (by rw [List.length_take]; omega)]
    exact h1 a x hp ha hx

theorem types_ty {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) :
    TelTy I v ρ (B.types c) := by
  refine telTy_iff.2 fun p A xs hA' hx => ?_
  have hp : p < c.fields.length := by
    have := (List.getElem?_eq_some_iff.1 hA').1; rwa [types_length] at this
  have hl := telSat_length_le (by rwa [types_length]) hx
  simp only [Block.types, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA'
  obtain ⟨a, ha, rfl⟩ := hA'
  rw [val_close hA hl.symm]
  refine field_Ty h hf hc ha (famOK_famVals h (good_ind h)) ((fieldsSat_iff (Nat.le_of_lt hp)).2 ⟨hl, ?_⟩)
  intro i b x hi hb hx'
  have := (telSat_iff.1 hx).2 i (B.close i b.type) x (by
    simp only [List.getElem?_take, hi, ite_true, Block.types, List.getElem?_mapIdx, hb, Option.map_some]) hx'
  rwa [val_close hA (by rw [List.length_take]; omega)] at this
end

variable (hA : AtOK I v B ρ)
include h hA

theorem fam_app {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {xs : List M.V} (hx : TelSat I v ρ f.indices xs) :
    aps (val I v (f.at B f.name) ρ) xs = coll (Ind I v B ρ j xs) := by
  rw [hA.fam j f hf]; exact aps_fam h (good_ind h) hf hx

theorem ctor_type {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) :
    val I v (B.ctorType f c) ρ = piT I v ρ (B.types c) fun fs => coll (Ind I v B ρ j (c.indices.map (val I v · (ext ρ fs)))) := by
  rw [Block.ctorType, val_pis]
  refine piT_congr fun fs hs => ?_
  rw [val_apps, val_shift_ext0 (by rw [hs.length, types_length])]
  exact fam_app h hA hf (h.target hf hc (famOK_famVals h (good_ind h)) ((types_sat hA.fam).1 hs))

omit hA in
theorem coll_ind_Ty {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {xs : List M.V} (hx : TelSat I v ρ f.indices xs) :
    Ty (coll (Ind I v B ρ j xs)) := U_Ty h.lvl_le (good_ind h j f hf xs hx).1

omit hA in
theorem mem_coll_ind {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {xs : List M.V} (hx : TelSat I v ρ f.indices xs)
    {t : M.V} : t ∈ coll (Ind I v B ρ j xs) ↔ Ind I v B ρ j xs t := (good_ind h j f hf xs hx).2 t

omit hA in
theorem mk_rule {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
    {fs : List M.V} (hs : FieldsSat I v ρ (famVals I v B ρ (Ind I v B ρ)) c c.fields.length fs) :
    Rule I v B ρ (Ind I v B ρ) j k f c fs (c.indices.map (val I v · (ext ρ fs))) (ctorVal v B k fs) ∧
      TelSat I v ρ f.indices (c.indices.map (val I v · (ext ρ fs))) :=
  ⟨⟨hf, hc, hs, rfl, rfl⟩, h.target hf hc (famOK_famVals h (good_ind h)) hs⟩

theorem ctor_mem {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) :
    lamT I v ρ (B.types c) (ctorVal v B k) ∈ val I v (B.ctorType f c) ρ ∧ Ty (val I v (B.ctorType f c) ρ) := by
  rw [ctor_type h hA hf hc]
  have h1 := fun fs (hs : TelSat I v ρ (B.types c) fs) => mk_rule h hf hc ((types_sat hA.fam).1 hs)
  exact ⟨lamT_mem (types_ty h hA.fam hf hc) (fun fs hs => coll_ind_Ty h hf (h1 fs hs).2)
    fun fs hs => (mem_coll_ind h hf (h1 fs hs).2).2 (ind_intro h (h1 fs hs).1),
    piT_Ty (types_ty h hA.fam hf hc) fun fs hs => coll_ind_Ty h hf (h1 fs hs).2⟩

/-! ### Motives and minor premises -/

theorem motive_val {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {A : Term} (hA' : B.motives[j]? = some A)
    {Cs : List M.V} (hl : Cs.length = j) : val I v A (ext ρ Cs) =
      piT I v ρ f.indices fun xs => Pi (coll (Ind I v B ρ j xs)) fun _ => U (B.motiveLevel.eval v) := by
  simp only [Block.motives, List.getElem?_mapIdx, hf, Option.map_some, Option.some.injEq] at hA'
  subst hA'
  have e B := piT_shift (I := I) (v := v) (ρ := ρ) (xs := Cs) (ys := []) (Δ := f.indices) (B := B)
  rw [hl] at e
  rw [val_pis, piT_append]
  refine (e _).trans (piT_congr fun xs hx => Pi_congr ?_ fun _ _ => rfl)
  rw [val_apps, val_vars0 hx.length.symm, ← ext_append, val_shift_ext0 (by simp only [List.length_append]; have := hx.length; omega)]
  exact fam_app h hA hf hx

variable (hN : B.motiveLevel.eval v + 2 ≤ M.N)
include hN

omit hA in
theorem motive_Ty {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    Ty (piT I v ρ f.indices fun xs => Pi (coll (Ind I v B ρ j xs)) fun _ => U (B.motiveLevel.eval v)) :=
  piT_Ty (h.idx j f hf) fun _ hx => Pi_Ty (coll_ind_Ty h hf hx) fun _ _ =>
    U_Ty (k := B.motiveLevel.eval v + 1) (by omega) (U_mem_U (by omega))

theorem motives_ty : TelTy I v ρ B.motives := by
  refine telTy_iff.2 fun j A xs hA' hx => ?_
  have hj := (List.getElem?_eq_some_iff.1 hA').1
  have hf := List.getElem?_eq_getElem (motives_length (B := B) ▸ hj)
  rw [motive_val h hA hf hA' (telSat_length_le hj hx)]
  exact motive_Ty h hN hf

omit hN in
theorem motives_sat {Cs : List M.V} (hC : TelSat I v ρ B.motives Cs) : Cs.length = B.fams.length ∧
    ∀ (j : Nat) (f : Family) (C : M.V), B.fams[j]? = some f → Cs[j]? = some C →
      ∀ xs, TelSat I v ρ f.indices xs → ∀ t, Ind I v B ρ j xs t → aps C (xs ++ [t]) ∈ U (B.motiveLevel.eval v) := by
  obtain ⟨hl, h1⟩ := telSat_iff.1 hC
  refine ⟨hl.trans motives_length, fun j f C hf hC xs hx t ht => ?_⟩
  have hj := (List.getElem?_eq_some_iff.1 hC).1
  have h2 := h1 j _ C (List.getElem?_eq_getElem (hl ▸ hj)) hC
  rw [motive_val h hA hf (List.getElem?_eq_getElem (hl ▸ hj)) (by rw [List.length_take]; omega)] at h2
  rw [aps_append]
  exact ap_mem_Pi (aps_mem h2 hx) ((mem_coll_ind h hf hx).2 ht)

section
variable {Cs : List M.V} (hC : TelSat I v ρ B.motives Cs)

/-- The type of the induction hypothesis for field `p`. -/
noncomputable def ihType (I : Itp M) (v : Nat → Nat) (ρ : Nat → M.V) (Cs fs : List M.V) (r : Nat × Tele × Nat × List Term) : M.V :=
  piT I v (ext ρ (fs.take r.1)) r.2.1 fun ys =>
    aps (Cs[r.2.2.1]?.getD empty) (r.2.2.2.map (val I v · (ext (ext ρ (fs.take r.1)) ys)) ++ [aps (fs[r.1]?.getD empty) ys])

def ihTele (B : Block) (q : Nat) (c : Ctor) : Tele :=
  let n := B.fams.length
  let K := c.fields.length
  let X := n + q
  c.recs.mapIdx fun s (p, γ, j', is) =>
    let g := γ.length
    let mv (e : Nat) := Block.move X K p s e
    Term.pis (γ.mapIdx mv) <| Term.apps (.var (g + s + K + q + (n - 1 - j')))
      (is.map (mv g) ++ [Term.apps (.var (g + s + (K - 1 - p))) (vars g 0)])

include hC
omit hN

theorem ih_val {j k q : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
    {ms fs hs : List M.V} (hq : ms.length = q) (hl : fs.length = c.fields.length) {A : Term}
    {r : Nat × Tele × Nat × List Term} (hr : c.recs[hs.length]? = some r) (hA' : (ihTele B q c)[hs.length]? = some A) :
    val I v A (ext (ext (ext ρ (Cs ++ ms)) fs) hs) = ihType I v ρ Cs fs r := by
  obtain ⟨p, γ, j', is⟩ := r
  simp only [ihTele, List.getElem?_mapIdx, hr, Option.map_some, Option.some.injEq] at hA'
  subst hA'
  obtain ⟨a, ha, hrec⟩ := mem_recs.1 (List.mem_of_getElem? hr)
  have hp := (List.getElem?_eq_some_iff.1 ha).1
  have hj := (h.fieldSome hf hc ha hrec).1
  have hCl := (motives_sat h hA hC).1
  have hX : B.fams.length + q = (Cs ++ ms).length := by rw [List.length_append]; omega
  rw [val_pis, piT_move hX hl.symm (Nat.le_of_lt hp) rfl]
  refine piT_congr fun ys hy => ?_
  rw [val_apps, List.map_append, List.map_map]
  have hyl := hy.length
  have e1 : val I v (.var (γ.length + hs.length + c.fields.length + q + (B.fams.length - 1 - j')))
      (ext (ext (ext (ext ρ (Cs ++ ms)) fs) hs) ys) = Cs[j']?.getD empty := by
    rw [ext_append, ← ext_append (xs := fs), ← ext_append (xs := fs ++ hs), ← ext_append (xs := ms)]
    refine val_var_get (i := j') ?_ ?_
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
    · simp only [List.length_append]; omega
  have e2 : val I v (.var (γ.length + hs.length + (c.fields.length - 1 - p)))
      (ext (ext (ext (ext ρ (Cs ++ ms)) fs) hs) ys) = fs[p]?.getD empty := by
    rw [← ext_append (xs := hs)]
    refine val_var_get (i := p) ?_ ?_
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
    · simp only [List.length_append]; omega
  rw [e1]
  refine congrArg (aps _) (congr (congrArg _ (List.map_congr_left fun i _ => ?_)) ?_)
  · exact val_move hX hl.symm (Nat.le_of_lt hp) rfl hyl.symm
  · simp only [List.map_cons, List.map_nil]
    rw [val_apps, e2, val_vars0 hyl.symm]

theorem minor_val {j k q : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
    {ms : List M.V} (hq : ms.length = q) : val I v (B.minor q j f c) (ext (ext ρ Cs) ms) =
      piT I v ρ (B.types c) fun fs => piT I v (ext (ext ρ (Cs ++ ms)) fs) (ihTele B q c) fun _ =>
        aps (Cs[j]?.getD empty) (c.indices.map (val I v · (ext ρ fs)) ++ [ctorVal v B k fs]) := by
  have hCl := (motives_sat h hA hC).1
  have hj := (List.getElem?_eq_some_iff.1 hf).1
  have hX : B.fams.length + q = (Cs ++ ms).length := by rw [List.length_append]; omega
  have e B' := piT_shift (I := I) (v := v) (ρ := ρ) (xs := Cs ++ ms) (ys := []) (Δ := B.types c) (B := B')
  rw [← hX] at e
  rw [← ext_append, Block.minor, val_pis, piT_append]
  refine (e _).trans (piT_congr fun fs hs => piT_congr fun hs' hs'' => ?_)
  have hl : fs.length = c.fields.length := hs.length.trans types_length
  have hR : hs'.length = c.recs.length := hs''.length.trans (by simp only [List.length_mapIdx])
  rw [val_apps, List.map_append, List.map_map, ext_append]
  have e1 : val I v (.var (c.recs.length + c.fields.length + q + (B.fams.length - 1 - j)))
      (ext (ext (ext ρ (Cs ++ ms)) fs) hs') = Cs[j]?.getD empty := by
    rw [ext_append, ← ext_append (xs := fs), ← ext_append (xs := ms)]
    refine val_var_get (i := j) ?_ ?_
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
    · simp only [List.length_append]; omega
  rw [e1]
  refine congrArg (aps _) (congr (congrArg _ (List.map_congr_left fun i _ => ?_)) ?_)
  · have := val_move (I := I) (v := v) (ρ := ρ) (t := i) (ys := []) hX hl.symm (Nat.le_refl _) hR.symm rfl
    rw [← hl, List.take_length] at this
    rw [← hl]; exact this
  · simp only [List.map_cons, List.map_nil]
    rw [val_apps, val_vars hl.symm hR.symm, ← ext_append, ← ext_append,
      val_shift_ext0 (by simp only [List.length_append]; omega)]
    exact congrArg (· :: []) (hA.ctor (mk_rule h hf hc ((types_sat hA.fam).1 hs)).1)
end
end
end OwnTheory
