import Examples.Checker.CheckNested
import Examples.Checker.CheckWFConv

/-! # `famsOKB` with an oracle for the arguments

`argTypedB` decides an argument's typing with `typedAsB`, which has no conversion: it refuses `compare : String → String → Ordering`
against `autoParam (String → String → Ordering) _` (Lean.Json, Lean.PrefixTreeNode through `Std.TreeMap.Raw`) and `Nat × Nat × Cert`
against `Type` (Mathlib.Tactic.Primality.Cert through `List`), blocks the kernel accepts. `argTypedU` also accepts what an oracle sound
in the environment with the block's types declared answers (`o.hasType`); `HasType` there is `HasType` in the block's environment `envT`,
which extends it. -/

namespace Soulgem.Checker
open Lean4Lean Soulgem.Spec

section
variable (tr : Translated) (b : SBlock) (nuser : Nat)

def argTypedU (o : Oracle) (env envT : VEnv) (earlier : Nat → Bool) (D A : VExpr) : Bool :=
  argTypedB tr b nuser env envT earlier D A || o.hasType b.params.reverse D A

def argsTypedU (o : Oracle) (env envT : VEnv) (earlier : Nat → Bool) (r : RBlock) (F : Fam) : Bool :=
  let Ps := r.b.params.map (·.instL F.lv)
  F.Ds.length == Ps.length && (List.range F.Ds.length).all fun i => match F.Ds[i]?, Ps[i]? with
    | some D, some P => argTypedU tr b nuser o env envT earlier D (subst (argSubst (F.Ds.take i)) P 0)
    | _, _ => false

def famsOKU (o : Oracle) (rec : List RBlock) (env envT : VEnv) (fams : List Fam) : Bool :=
  ((List.range fams.length).all fun j => match fams[j]? with
    | some F => match rec[F.ri]? with
      | some r => famAtB tr b nuser (coveredB tr rec (fams.take j)) F r &&
        argsTypedU tr b nuser o env envT (coveredB tr rec (fams.take j)) r F
      | none => false
    | none => false) &&
  (List.range tr.aux.length).all (coveredB tr rec fams)

variable {o : Oracle} {env envT env₁ : VEnv}

theorem argTypedU_sound (ho : o.Sound env₁ b.uvars) (hle : env₁ ≤ envT) {earlier : Nat → Bool}
    {E : Nat → Prop} (hE : ∀ g, earlier g = true → E g) {D A : VExpr}
    (h : argTypedU tr b nuser o env envT earlier D A = true) : ArgTyped tr b nuser env envT E D A := by
  unfold argTypedU at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact argTypedB_sound tr b nuser hE h
  · exact Or.inl (VEnv.HasType.mono hle (ho.hasType h))

theorem argsTypedU_sound (ho : o.Sound env₁ b.uvars) (hle : env₁ ≤ envT) {earlier : Nat → Bool}
    {E : Nat → Prop} (hE : ∀ g, earlier g = true → E g) {r : RBlock} {F : Fam}
    (h : argsTypedU tr b nuser o env envT earlier r F = true) :
    ArgsTyped (ArgTyped tr b nuser env envT E) (r.b.params.map (·.instL F.lv)) F.Ds := by
  unfold argsTypedU at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi hi' => ?_⟩
  have := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  exact argTypedU_sound tr b nuser ho hle hE this

theorem famsOKU_sound {rec : List RBlock} {fams : List Fam} (ho : o.Sound env₁ b.uvars) (hle : env₁ ≤ envT)
    (h : famsOKU tr b nuser o rec env envT fams = true) : FamsOK tr b nuser rec env envT fams := by
  unfold famsOKU at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun j hj => ?_, fun g hg => coveredB_sound tr (List.all_eq_true.mp h.2 g (List.mem_range.mpr hg))⟩
  have := List.all_eq_true.mp h.1 j (List.mem_range.mpr hj)
  simp only [List.getElem?_eq_getElem hj] at this
  split at this
  · rename_i r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨r, hr, famAtB_sound tr b nuser (fun g hg => coveredB_sound tr hg) this.1,
      argsTypedU_sound tr b nuser ho hle (fun g hg => coveredB_sound tr hg) this.2⟩
  · cases this

theorem foldl_le_of {α : Type} (f : VEnv → α → VEnv) (hf : ∀ e a, e ≤ f e a) :
    ∀ (l : List α) (e : VEnv), e ≤ l.foldl f e
  | [], _ => VEnv.LE.rfl
  | a :: l, e => (hf e a).trans (foldl_le_of f hf l _)

/-- The block's types declared, then everything else the block adds: `add` extends `withTypes`. -/
theorem withTypes_le_add {env envT : VEnv} (h : b.add env = some envT) :
    ∃ env₁, b.withTypes env = some env₁ ∧ env₁ ≤ envT := by
  unfold SBlock.add at h
  cases hw : b.withTypes env with
  | none => simp [hw] at h
  | some e₁ =>
    refine ⟨e₁, rfl, ?_⟩
    simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨e₂, h₂, e₃, h₃, h₄⟩ := h
    obtain rfl := Option.some.inj h₄
    have l₂ : e₁ ≤ e₂ := SBlock.foldlM_addConst_le (fun c : SCtor => (c.name, { uvars := b.uvars, type := c.type })) b.ctors h₂
    have l₃ : e₂ ≤ e₃ := SBlock.foldlM_addConst_le (fun d : Nat => (b.recName d, { uvars := b.recUvars, type := b.recType d })) (List.range b.ntypes) h₃
    exact l₂.trans (l₃.trans (foldl_le_of _ (fun e d => foldl_le_of _ (fun e' q => VEnv.addDefEq_le) _ e) _ e₃))

end
end Soulgem.Checker
