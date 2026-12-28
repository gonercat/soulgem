module

public import Soulgem.Rules.Connect.Match
public import Soulgem.Rules.Connect.BlocksNear

/-! Each recursive field of the block of the rules is near the form from which the program makes the recursors. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)
open Inj (J SubEq upn)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {X X' : Inj.Sig} {Con : Inj.TyD → Prop}

/-- What the first block says of the constructor `q` of class `k`, whose forms are `φ`: closed fields `Δ`, and each recursive one as a function into a family. -/
structure Side (X' : Inj.Sig) (ps : List Name) (P : Ctx) (at_ : Nat × Nat → Term) (m : Nat) (φ : List DForm) (text : Term) (Δ : Tele) : Prop where
  length : φ.length = Δ.length
  text : ∃ X, (∀ A b, X ≠ .pi A b) ∧ text.EqUpToLevels (pis Δ X)
  typed : ∀ (f : Nat) A, Δ[f]? = some A → ∃ l, J X' ps.length ((Δ.take f).reverse ++ P) A A (.sort l)
  form : ∀ (f : Nat) A ψ, Δ[f]? = some A → φ[f]? = some ψ → ∀ γ k is, formS ps m f ψ = some (γ, k, is) →
    Eqv X' ps.length ((Δ.take f).reverse ++ P) A (pis γ (apps ((at_ k).shift (f + γ.length) 0) is))

theorem closing_ne {Δ : Cxt} {m i n : Nat} {l : List Term} (h : ∀ i k, Δ.role i = some (.type k) → ∃ nm ls as, atS Φ r S F k = apps (.const nm ls) as) (A b : Term) :
    apps ((closing Φ r S F Δ m i).shift n 0) l ≠ .pi A b := by
  unfold closing
  split
  · split
    · next k hk =>
      obtain ⟨nm, ls, as, e⟩ := h _ k hk
      rw [e, shift_apps, ← apps_append]
      exact apps_const_ne _ _
    · intro e
      have := congrArg (fun t => t.spine.1) e
      simp only [spine_apps] at this
      cases this
  · exact apps_var_ne _ _

section
variable (H : Delivered (within Φ X) D c r S F Ms Gs) (H' : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D) (Q : Sits E X X' Con (blockOf Φ r S F))
include H H' T Q

omit H in
/-- Each class is a declared type of a block of the environment, applied. -/
theorem atS_former {p : Nat} {k : Nat × Nat} (hk : (S.classes Φ r)[p]? = some k) : ∃ T ls as, Con T ∧ atS Φ r S F k = apps (.const T.name ls) as := by
  obtain ⟨f, hf⟩ : ∃ f, (blockOf Φ r S F).fams[p]? = some f := ⟨_, List.getElem?_eq_getElem (by rw [fams_length H', H'.flat.count]; exact (List.getElem?_eq_some_iff.1 hk).1)⟩
  rw [atS_eq H' hk hf]
  rcases fams_from H' hf with ⟨_, _, -, -, h1, h2⟩ | ⟨g, s, J₀, h1, -, hJ, -, h2, hs, h3, -⟩
  · obtain ⟨T₁, h4, h5⟩ := Q.con _ (.head _) f h2
    refine ⟨T₁, Level.params (blockOf Φ r S F).univs, vars (blockOf Φ r S F).params.length 0, h4, ?_⟩
    rw [h5, h1]; rfl
  · obtain ⟨b', B₀, gF, t, A, P⟩ := place T H' hJ hs
    obtain ⟨T₁, h4, h5⟩ := Q.con _ (.tail _ P.block) gF (List.mem_of_getElem? P.fam)
    refine ⟨T₁, J₀.levels.map (lv r.params), J₀.params.map (fun t => (tm r.params t).instMany (selves r S)), h4, ?_⟩
    have hn : f.name = gF.name := by
      rw [h3, (P.body.type s _ _ P.type P.fam).1]
      simp [famOf, DSkel.typeAt, h2, P.record, P.type]
    rw [h5, ← hn, h3]; rfl

theorem side_of {p i : Nat} {k : Nat × Nat} {q : Soulgem.Ctor} (hk : (S.classes Φ r)[p]? = some k) (hq : (S.ctorsAt Φ r k)[i]? = some q) :
    ∃ Δ, Side X' r.params (blockOf Φ r S F).params.reverse (atS Φ r S F) (Port.ntypes S Φ r k.1) (S.formsAt k i) (ctorText Φ r S k q) Δ := by
  obtain ⟨g, s'⟩ := k
  obtain ⟨b1, b2, b3⟩ := DSkel.class_pos hk
  have ne {Δ : Cxt} {m : Nat} (h : ∀ i k, Δ.role i = some (.type k) → k ∈ S.classes Φ r) : ∀ i k, Δ.role i = some (.type k) → ∃ nm ls as, atS Φ r S F k = apps (.const nm ls) as := fun i k hi => by
    obtain ⟨p, hp⟩ := List.getElem?_of_mem (h i k hi)
    obtain ⟨_, _, _, -, e⟩ := atS_former H' T Q hp
    exact ⟨_, _, _, e⟩
  have baseIn : ∀ i k, S.base.role i = some (.type k) → k ∈ S.classes Φ r := fun i k hi => by
    have h1 := ((base_closes H).type i k hi).1
    rw [base_role H, ite_eq_left h1] at hi
    cases hi
    exact List.mem_of_getElem? (classes_own (by omega))
  cases g with
  | zero =>
    have hs : s' < r.types.length := b2
    have ht := List.getElem?_eq_getElem hs
    have e : S.ctorsAt Φ r (0, s') = r.ctorsOf r.types[s'].name := by simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]
    have hq' := e ▸ hq
    obtain ⟨-, -, C, hC, h3, h4, h5⟩ := H.facts.record.ctor s' _ i q ht hq'
    have h6 : r.rest q.type = (S.ctorTree s' C).put (ownPut r.typeNames r.params S.np) 0 := by
      rw [show S.np = r.nparams from (np_eq H).symm, DSkel.ctorTree]
      refine Tree.put_of_own (Ss := r.types.map (·.name)) (d := 0) h3 h4 ?_
      rw [(H.facts.record.ctor s' _ i q ht hq').1] at h5
      rw [Nat.add_zero, h5]; simp only [List.length_map]; rfl
    have h7 := H.facts.groups.own
    obtain ⟨φ, h8, h9, h10, -⟩ := h7 s' i C hC
    have hcl : ∀ i, i < S.base.length → (tm r.params (S.closer Φ S.base i)).subst (closing Φ r S F S.base r.types.length) = closing Φ r S F S.base r.types.length i := fun i hi => by
      have : S.closer Φ S.base i = .bvar i := by
        unfold DSkel.closer
        split
        · next g s h =>
          have h1 := ((base_closes H).type i _ h).1
          rw [base_role H, ite_eq_left h1] at h; cases h
        · rw [Nat.add_sub_cancel]
      rw [this]; rfl
    have hg := group_open Q.le Q.ready (base_closes H) (base_maps H Q) (o := _) (fun g v C Ds h1 h2 => by
      obtain ⟨J, h3, h4⟩ := h2
      exact ⟨_, former_at H h3 h1, placed_args H Q (base_maps H Q) hcl h3 h4⟩) h9 fun f t ψ ht hψ => (h10 f t ψ ht hψ).2
    have hφ : S.formsAt (0, s') i = φ := by simp [DSkel.formsAt, h8]
    refine ⟨Tele.sub (C.fields.map (tm r.params)) (closing Φ r S F S.base r.types.length), ?_, ?_, ?_, ?_⟩
    · rw [hφ, h9]; simp [Tele.sub]
    · refine ⟨(tm r.params ((Tree.bvar (C.fields.length + (S.own.length - 1 - s'))).apps C.targets)).subst (upn (C.fields.map (tm r.params)).length (closing Φ r S F S.base r.types.length)), fun A b => ?_, ?_⟩
      rotate_left
      · rw [ctorText_own H' hs (List.mem_of_getElem? hq), h6, tm_ownPut H, ← base_sub H, DSkel.ctorTree, foldr_pis H, subst_pis]
        exact LeanRules.Term.eqUp_refl
      · rw [tm_apps, subst_apps]
        simp only [tm, Term.subst, List.length_map, upn_eq, show ¬ C.fields.length + (S.own.length - 1 - s') < C.fields.length by omega, ite_false]
        exact closing_ne (ne (m := 0) baseIn) A b
    · intro f A hA
      simp only [Tele.sub, List.getElem?_mapIdx, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hA
      obtain ⟨t, ht, rfl⟩ := hA
      have hf := (List.getElem?_eq_some_iff.1 ht).1
      simp only [Function.comp_apply]
      exact ((hg f (Nat.le_of_lt hf)).2.2.2 t _ ht (List.getElem?_eq_getElem (l := φ) (by omega))).1
    · intro f A ψ hA hψ γ k is h
      simp only [Tele.sub, List.getElem?_mapIdx, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hA
      obtain ⟨t, ht, rfl⟩ := hA
      have hf := (List.getElem?_eq_some_iff.1 ht).1
      rw [hφ] at hψ
      simp only [Function.comp_apply]
      exact ((hg f (Nat.le_of_lt hf)).2.2.2 t _ ht hψ).2 γ k is h
  | succ g =>
    have hJ := List.getElem?_eq_getElem (l := S.insts) (i := g) b1
    have hrec : S.record Φ r (g + 1) = recordOf Φ r S.insts[g].head := by simp [DSkel.record, hJ]
    have hs : s' < (recordOf Φ r S.insts[g].head).types.length := by rw [← hrec]; exact b2
    obtain ⟨b', k1, k2, k3, -⟩ := (H.facts.groups.insts g _ hJ).2.1.block
    have hr : recordOf Φ r S.insts[g].head = b' := by simp [recordOf, k1]
    have hm : Port.ntypes S Φ r (g + 1) = S.insts[g].group.own.length + r.types.length := by
      simp [Port.ntypes, hrec, hr, k3]
    obtain ⟨C, hC, h6⟩ := side_text H' T hJ hs hq
    have h7 := (H.facts.groups.insts g _ hJ).2.2.1
    obtain ⟨φ, h8, h9, h10, -⟩ := h7 s' i C hC
    have hcl : ∀ i, i < (S.base ++ Cxt.types (g + 1) S.insts[g].group.own).length → (tm r.params (S.closer Φ (S.base ++ Cxt.types (g + 1) S.insts[g].group.own) i)).subst (closing Φ r S F S.base r.types.length) =
        closing Φ r S F (S.base ++ Cxt.types (g + 1) S.insts[g].group.own) (S.insts[g].group.own.length + r.types.length) i := fun i hi => by
      have hlen : (S.base ++ Cxt.types (g + 1) S.insts[g].group.own).length = S.base.length + S.insts[g].group.own.length := by simp [Cxt.types]
      by_cases h1 : i < S.insts[g].group.own.length
      · have h2 : (S.base ++ Cxt.types (g + 1) S.insts[g].group.own).role i = some (.type (g + 1, S.insts[g].group.own.length - 1 - i)) := by rw [group_role H hJ, ite_eq_left h1]
        obtain ⟨C, h3⟩ : ∃ C, S.former Φ g (S.insts[g].group.own.length - 1 - i) = some C := by
          simp [DSkel.former, hJ, k1, List.getElem?_eq_getElem (show S.insts[g].group.own.length - 1 - i < b'.types.length by omega)]
        obtain ⟨n, us, rfl⟩ := former_const h3
        rw [closing, ite_eq_left (by omega), h2]
        simp only
        rw [former_at H hJ h3]
        have : S.closer Φ (S.base ++ Cxt.types (g + 1) S.insts[g].group.own) i = (Tree.const n us).apps S.insts[g].params := by simp only [DSkel.closer, h2, h3, hJ]
        rw [this, tm_apps, subst_apps, List.map_map]
        congr 1
        exact List.map_congr_left fun t _ => base_sub H
      · have h2 : S.closer Φ (S.base ++ Cxt.types (g + 1) S.insts[g].group.own) i = .bvar (i - S.insts[g].group.own.length) := by
          unfold DSkel.closer
          split
          · next g' s h =>
            rw [group_role H hJ, ite_eq_right h1] at h
            have h3 := ((base_closes H).type _ _ h).1
            rw [base_role H, ite_eq_left h3] at h; cases h
          · rw [hlen]; congr 1; omega
        rw [h2, ← show i - S.insts[g].group.own.length + S.insts[g].group.own.length = i by omega, group_sub H hJ, Nat.add_sub_cancel]; rfl
    have hg := group_open Q.le Q.ready (group_closes H hJ) (group_maps H Q T H' hJ) (o := _) (fun g v C Ds h1 h2 => by
      obtain ⟨J, h3, h4⟩ := h2
      exact ⟨_, former_at H h3 h1, placed_args H Q (group_maps H Q T H' hJ) hcl h3 h4⟩) h9 fun f t ψ ht hψ => (h10 f t ψ ht hψ).2
    have hφ : S.formsAt (g + 1, s') i = φ := by simp only [DSkel.formsAt, hJ, Option.map_some, Option.getD_some, h8]
    refine ⟨Tele.sub (C.fields.map (tm r.params)) (closing Φ r S F (S.base ++ Cxt.types (g + 1) S.insts[g].group.own) (S.insts[g].group.own.length + r.types.length)), ?_, ?_, ?_, ?_⟩
    · rw [hφ, h9]; simp [Tele.sub]
    · refine ⟨(tm r.params ((Tree.bvar (C.fields.length + (S.insts[g].group.own.length - 1 - s'))).apps C.targets)).subst (upn (C.fields.map (tm r.params)).length (closing Φ r S F (S.base ++ Cxt.types (g + 1) S.insts[g].group.own) (S.insts[g].group.own.length + r.types.length))), fun A b => ?_, ?_⟩
      rotate_left
      · rw [foldr_pis H, subst_pis] at h6; exact h6
      · rw [tm_apps, subst_apps]
        simp only [tm, Term.subst, List.length_map, upn_eq, show ¬ C.fields.length + (S.insts[g].group.own.length - 1 - s') < C.fields.length by omega, ite_false]
        refine closing_ne (ne (m := 0) fun i k hi => ?_) A b
        rw [group_role H hJ] at hi
        split at hi
        · cases hi
          exact List.mem_of_getElem? (DSkel.class_get' (S := S) (Φ := Φ) (b := r) (g := g + 1) b1 (by rw [hrec, hr]; omega))
        · exact baseIn _ _ hi
    · intro f A hA
      simp only [Tele.sub, List.getElem?_mapIdx, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hA
      obtain ⟨t, ht, rfl⟩ := hA
      have hf := (List.getElem?_eq_some_iff.1 ht).1
      simp only [Function.comp_apply]
      exact ((hg f (Nat.le_of_lt hf)).2.2.2 t _ ht (List.getElem?_eq_getElem (l := φ) (by omega))).1
    · intro f A ψ hA hψ γ k is h
      simp only [Tele.sub, List.getElem?_mapIdx, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hA
      obtain ⟨t, ht, rfl⟩ := hA
      have hf := (List.getElem?_eq_some_iff.1 ht).1
      rw [hφ] at hψ
      simp only [hm] at h
      simp only [Function.comp_apply]
      exact ((hg f (Nat.le_of_lt hf)).2.2.2 t _ ht hψ).2 γ k is h

omit H H' T Q in
theorem level_mono {l : Level} {k n : Nat} (h : l.Scoped k) (hk : k ≤ n) : l.Scoped n := by
  have := Port.LScoped_mono (t := .sort l) h hk
  exact this

/-- How field `j` of the block and its form in the first pass go together. -/
def RecPair (Φ : Table) (r : RawBlock) (S : DSkel) (X' : Inj.Sig) (P T : Tele) (m j : Nat) (a : Option (Tele × Nat × List Term)) (ψ : DForm) : Prop :=
  match a, formS r.params m j ψ with
  | none, none => True
  | some (γ, i, is), some (γ', k, is') => (S.classes Φ r)[i]? = some k ∧ ∀ n, r.params.length ≤ n → RecNear X' n P T (j, γ, i, is) (j, γ', i, is')
  | _, _ => False

omit H H' T Q in
theorem pis_eqL {X Y : Term} (hX : ∀ A b, X ≠ .pi A b) (hY : ∀ A b, Y ≠ .pi A b) : ∀ {Δ Δ' : Tele}, (pis Δ X).EqUpToLevels (pis Δ' Y) → Pts EqUpToLevels Δ Δ' ∧ X.EqUpToLevels Y
  | [], [], h => ⟨.nil, h⟩
  | [], B :: Δ', h => by cases X <;> first | exact absurd rfl (hX _ _) | exact (show False from h).elim
  | A :: Δ, [], h => by cases Y <;> first | exact absurd rfl (hY _ _) | exact (show False from h).elim
  | A :: Δ, B :: Δ', h => have ⟨h1, h2⟩ := pis_eqL hX hY (Δ := Δ) (Δ' := Δ') h.2; ⟨.cons h.1 h1, h2⟩

omit H H' T Q in
theorem at_ne {f : Family} {B : Block} {nm : Name} {as : List Term} {n : Nat} (A b : Term) : apps ((f.at B nm).shift n 0) as ≠ .pi A b := by
  unfold Family.at; split <;> rw [shift_apps, ← apps_append] <;> exact apps_const_ne _ _

/-- **Recursive fields correspond**, class for class, with equal binders and indices. -/
theorem field_near {p i : Nat} {k : Nat × Nat} {f : Family} {q : Soulgem.Ctor} {C : LeanRules.Ctor} {Δ : Tele} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hq : (S.ctorsAt Φ r k)[i]? = some q) (hC : f.ctors[i]? = some C)
    (hΔ : Side X' r.params (blockOf Φ r S F).params.reverse (atS Φ r S F) (Port.ntypes S Φ r k.1) (S.formsAt k i) (ctorText Φ r S k q) Δ) :
    Pts EqUpToLevels ((blockOf Φ r S F).types C) Δ ∧ (∀ X ∈ Δ, X.LScoped r.params.length) ∧ ∀ (j : Nat) a ψ, C.fields[j]? = some a → (S.formsAt k i)[j]? = some ψ →
      RecPair Φ r S X' (blockOf Φ r S F).params ((blockOf Φ r S F).types C) (Port.ntypes S Φ r k.1) j a.recur ψ := by
  obtain ⟨X, hX, hx⟩ := hΔ.text
  obtain ⟨h1, -⟩ := pis_eqL at_ne hX (eqL_trans (ctorText_block H' hk hf hq hC) hx)
  have hlt : ((blockOf Φ r S F).types C).length = C.fields.length := by simp [Block.types]
  have R := Q.ready
  have hsc : ∀ (j : Nat) Y, Δ[j]? = some Y → Y.LScoped r.params.length := fun j Y hY =>
    have ⟨_, h2⟩ := hΔ.typed j Y hY
    h2.levels.1
  refine ⟨h1, fun Y hY => have ⟨j, hj⟩ := List.getElem?_of_mem hY; hsc j Y hj, fun j a ψ ha hψ => ?_⟩
  have hj : j < C.fields.length := (List.getElem?_eq_some_iff.1 ha).1
  have hTj : ((blockOf Φ r S F).types C)[j]? = some ((blockOf Φ r S F).close j a.type) := by simp [Block.types, ha]
  have hΔj := List.getElem?_eq_getElem (l := Δ) (i := j) (by rw [← h1.1, hlt]; exact hj)
  have cF := Q.ctor p f hf C (List.mem_of_getElem? hC)
  have ctx : ∀ i ≤ ((blockOf Φ r S F).types C).length, Inj.CtxOK X' r.params.length ((((blockOf Φ r S F).types C).take i).reverse ++ (blockOf Φ r S F).params.reverse) := fun i _ =>
    tel_take Q.ctx cF.tele i
  have hm := sub_eqL R (P := (blockOf Φ r S F).params.reverse) h1.1.symm (fun i Y Y' hY hY' => eqL_symm (h1.2 i Y' Y hY' hY)) ctx hsc j (by rw [hlt]; exact Nat.le_of_lt hj)
  have hΓ := ctx j (by rw [hlt]; exact Nat.le_of_lt hj)
  obtain ⟨_, tS⟩ := hΔ.typed j _ hΔj
  have tS := tS.subst R.cl hm
  simp only [subst_var] at tS
  obtain ⟨A₀, hA₀, tA⟩ := cF.lev j a ha
  cases hTj.symm.trans hA₀
  have eTS := Near.eq R (.lev (eqL_symm (h1.2 j _ _ hTj hΔj)) (tA.levels.1)) hΓ tS
  obtain ⟨k', o, a', e', hk', ef⟩ := fams_get H hf
  cases hk.symm.trans hk'
  have hC' := hC
  rw [ef] at hC'
  simp only [famOf, List.getElem?_mapIdx, hq, Option.map_some, Option.some.injEq] at hC'
  obtain ⟨Cs, c1, c2⟩ := H.flat.nctors p _ hk
  have c3 : i < Cs.length := by rw [c2]; exact (List.getElem?_eq_some_iff.1 hq).1
  have hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp [DGroup.ctor, c1, c3]
  rw [hG, Option.getD_some] at hC'
  obtain ⟨-, hcls⟩ := H.flat.ctors p k i q _ hk hq hG
  have hcls := congrArg (·[j]?) hcls
  simp only [List.getElem?_map, hψ, Option.map_some] at hcls
  obtain ⟨φ, hφ, hcls⟩ := Option.map_eq_some_iff.1 hcls.symm
  have har : a.recur = formOf r.params F.own.length j φ := by
    rw [← hC'] at ha
    simp only [ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at ha
    obtain ⟨_, -, rfl⟩ := ha
    have : ((formsAt F.forms p i).getD ([]))[j]? = some φ := hφ
    simp [this]
  have c4 := formOf_cls (ps := r.params) (m := F.own.length) (φ := φ) (k := j)
  have c5 := formS_cls (ps := r.params) (m := Port.ntypes S Φ r k.1) (φ := ψ) (k := j)
  rw [← har] at c4
  cases ea : a.recur with
  | none =>
    rw [ea] at c4
    rw [show φ.cls = none from c4] at hcls
    rw [← hcls] at c5
    cases eb : formS r.params (Port.ntypes S Φ r k.1) j ψ with
    | none => simp only [RecPair, eb]
    | some x => rw [eb] at c5; cases c5
  | some x =>
    obtain ⟨γ, jj, is⟩ := x
    rw [ea] at c4
    obtain ⟨g, c4⟩ : ∃ g, φ.cls = some (g, jj) := c4
    rw [c4] at hcls
    simp only [Option.bind_some] at hcls
    cases eb : formS r.params (Port.ntypes S Φ r k.1) j ψ with
    | none =>
      rw [eb] at c5
      obtain ⟨f', hf', -⟩ := cF.recur j a γ jj is ha ea
      have h3 : jj < (S.classes Φ r).length := by have := (List.getElem?_eq_some_iff.1 hf').1; rwa [fams_length H, H.flat.count] at this
      rw [List.getElem?_eq_getElem h3, c5] at hcls; cases hcls
    | some x =>
      obtain ⟨γ', k', is'⟩ := x
      rw [eb] at c5
      rw [c5] at hcls
      simp only [RecPair, eb]
      refine ⟨hcls, fun n hn => ?_⟩
      obtain ⟨f', hf', rF⟩ := cF.recur j a γ jj is ha ea
      obtain ⟨T₁, ls₁, as₁, b1, b3⟩ := atS_former H' T Q hcls
      have eS : Eqv X' r.params.length _ _ _ := have ⟨_, h⟩ := hΔ.form j _ ψ hΔj hψ γ' k' is' eb; ⟨_, h.subst R.cl hm⟩
      simp only [subst_var] at eS
      obtain ⟨lF, eF⟩ := rF.conv _ hTj
      rw [← atS_eq H hcls hf', b3, shift_apps, ← apps_append] at eF
      rw [b3, shift_apps, ← apps_append] at eS
      have e1 := Eqv.trans R hΓ (Eqv.symm R hΓ ⟨_, eF⟩) (Eqv.trans R hΓ (Eqv.symm R hΓ ⟨_, eTS⟩) eS)
      have e2 := e1.at_ R hΓ (eF.regular R.cl hΓ).2.2
      obtain ⟨d1, d2, d3⟩ := pis_inj R b1 hΓ (by simp) e2
      have hγ := tel_take hΓ rF.tele
      have up {Γ : Ctx} (h : Inj.CtxOK X' r.params.length Γ) {t u : Term} (h' : Eqv X' r.params.length Γ t u) : Eqv X' n Γ t u :=
        have ⟨_, h'⟩ := h'; ⟨_, h'.lift (k := X'.M) R.cl R.typed.sig.lev hn (Nat.le_refl _) h⟩
      refine ⟨rfl, by rw [hlt]; exact Nat.le_of_lt hj, rfl, ⟨d1, fun e Y Y' hY hY' => ?_⟩, ?_⟩
      · have := up (hγ e) (d2 e Y Y' hY hY')
        simpa using this
      · have hc := hγ γ.length
        rw [List.take_length] at hc
        refine ⟨d3.1, fun i a b ha hb => ?_⟩
        have := up hc (d3.2 i a b ha hb)
        simpa using this

end

end Soulgem.Conn
