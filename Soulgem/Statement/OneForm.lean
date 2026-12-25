import Soulgem.Statement.TypedBlock

/-! Whether a field of a block without containers is recursive depends on its type alone. The types of the block are replaced
by one variable `y` and by another `y'`: the type of a field changes exactly if the field is recursive. -/

namespace Soulgem.Short

open Metalean Metalean.Inductive

variable {ζ : Sigs} {E : Env ζ}

def _root_.Metalean.Form.Recurs {ℓ : Nat} {K : Type} {α : K → Nat} : {n : Nat} → Form ζ ℓ α n → Prop
  | _, .const => False
  | _, .pi _ φ => φ.Recurs
  | _, .recur .. => True

variable {ι : IndSig} {I : Inductive ζ ι}

theorem FormEq.recurs {J : TypingRel ζ ι.nlevels} {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ φ φ'} (h : I.FormEq E J Γ σ φ φ') :
    φ.Recurs ↔ φ'.Recurs := by
  induction h with
  | const => rfl
  | pi _ _ ih => exact ih
  | recur => exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem value_var {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {y : Metalean.Var n} {l : Level ℓ} (hy : Γ.get y = .sort l) :
    value E Γ (.var y) = if l.rel then pack (.ne (.var y)) else pack (.propNe (.var y)) := by
  rw [value, eval_eq, evaluate, valuation_eq, hy, project_unfold, next, value, eval_eq, evaluate, unpack_pack]
  simp only [reflect]
  split <;> simp

theorem var_ne (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {y y' : Metalean.Var n} {l : Level ℓ}
    (hy : Γ.get y = .sort l) (hy' : Γ.get y' = .sort l) (hne : y ≠ y') (h : E[Γ] ⊢ .var y ≡ .var y' typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  rw [value_var hy, value_var hy'] at e
  split at e <;> simp at e <;> exact hne e

def toVar (I : Inductive ζ ι) {n : Nat} (q : Subst ζ ι.nlevels ι.nparams n) (y : Metalean.Var n) (s : Fin ι.nsorts) : Expr ζ ι.nlevels n :=
  Ctx.lam (.var (y.castAdd _)) (Ctx.substN q (ι.nindices s) (I.indices s))

/-- `P` holds of the parameters and of the fields that are not recursive, and `T` gives the types of the block. -/
def Sees {m : Nat} (R : Roles ζ ι m) (P : Metalean.Var m → Prop) (T : Metalean.Var m → Option (Fin ι.nsorts)) : Prop :=
  ∀ v, ((R v).Plain → P v) ∧ ∀ s, R v = .type ⟨none, s⟩ → T v = some s

theorem Sees.snoc {m : Nat} {R : Roles ζ ι m} {P T} (h : Sees R P T) :
    Sees R.snoc (Fin.snoc P True) (Fin.snoc T none) := by
  intro v
  cases v using Fin.lastCases with
  | last => simp [Roles.snoc]
  | cast v =>
    obtain ⟨h1, h2⟩ := h v
    simp only [Roles.snoc, Fin.snoc_castSucc]
    cases hr : R v with
    | param => rw [hr] at h1; exact ⟨fun _ => h1 trivial, nofun⟩
    | type k => rw [hr] at h2; exact ⟨nofun, fun s h => h2 s (by simpa [Role.subst] using h)⟩
    | field φ =>
      rw [hr] at h1
      refine ⟨fun h => h1 ?_, nofun⟩
      cases φ <;> first | trivial | exact h

/-- `σ` and `σ'` agree where `P` holds, and give the types of the block as functions to `y` and to `y'`. -/
structure Two (E : Env ζ) (I : Inductive ζ ι) {m n : Nat} (Γ : Ctx ζ ι.nlevels 0 m) (P : Metalean.Var m → Prop)
    (T : Metalean.Var m → Option (Fin ι.nsorts)) (q : Subst ζ ι.nlevels ι.nparams m)
    (Θ : Ctx ζ ι.nlevels 0 n) (y y' : Metalean.Var n) (σ σ' : Subst ζ ι.nlevels m n) : Prop where
  wf : CtxWF E Θ
  left : E[Θ] ⊢ σ ⊣ Γ
  right : E[Θ] ⊢ σ' ⊣ Γ
  plain : ∀ v, P v → σ v = σ' v
  sort : Θ.get y = .sort I.level
  sort' : Θ.get y' = .sort I.level
  ne : y ≠ y'
  params : E[Θ] ⊢ q.comp σ ⊣ I.params
  params' : E[Θ] ⊢ q.comp σ' ⊣ I.params
  type : ∀ v s, T v = some s → σ v = toVar I (q.comp σ) y s ∧ σ' v = toVar I (q.comp σ') y' s

theorem only_subst {ℓ m n : Nat} {P : Metalean.Var m → Prop} {e : Expr ζ ℓ m} (h : e.Only P) {σ σ' : Subst ζ ℓ m n}
    (hs : ∀ v, P v → σ v = σ' v) : e.subst σ = e.subst σ' := by
  obtain ⟨k, ρ, e, rfl, hρ⟩ := h
  rw [Expr.rename_subst, Expr.rename_subst]
  congr 1
  funext v
  exact hs _ (hρ v)

section
variable {m n : Nat} {Γ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m} {P : Metalean.Var m → Prop}
  {T : Metalean.Var m → Option (Fin ι.nsorts)} {q : Subst ζ ι.nlevels ι.nparams m} {Θ : Ctx ζ ι.nlevels 0 n}
  {y y' : Metalean.Var n} {σ σ' : Subst ζ ι.nlevels m n}

theorem toVar_wk {q : Subst ζ ι.nlevels ι.nparams n} {s : Fin ι.nsorts} :
    (toVar I q y s).wk = toVar I (q.comp Subst.wk) y.castSucc s := by
  rw [← Expr.subst_wk, toVar, Ctx.lam_subst, Ctx.substN_substN, toVar]
  congr 1
  simp [Expr.subst, Subst.wk]

theorem Two.snoc (h : Two E I Γ P T q Θ y y' σ σ') {A : Expr ζ ι.nlevels m} {v : Level ι.nlevels} (hA : E[Γ] ⊢ A : .sort v)
    (hp : A.Only P) :
    Two E I (Γ.snoc A) (Fin.snoc P True) (Fin.snoc T none) (q.comp Subst.wk) (Θ.snoc (A.subst σ)) y.castSucc y'.castSucc σ.lift σ'.lift := by
  have e : A.subst σ = A.subst σ' := only_subst hp h.plain
  have hσ : (q.comp Subst.wk).comp σ.lift = (q.comp σ).comp Subst.wk := by simp [Subst.comp_assoc]
  have hσ' : (q.comp Subst.wk).comp σ'.lift = (q.comp σ').comp Subst.wk := by simp [Subst.comp_assoc]
  have hwk := SubstWF.wk (A.subst σ) h.wf
  refine ⟨.snoc h.wf ⟨v, hA.substitution h.left⟩, SubstEq.lift ⟨v, hA⟩ h.left, e ▸ SubstEq.lift ⟨v, hA⟩ h.right, ?_, ?_, ?_, ?_,
    hσ ▸ h.params.comp hwk, hσ' ▸ h.params'.comp hwk, ?_⟩
  · intro w hw
    cases w using Fin.lastCases with
    | last => simp
    | cast w =>
      rw [Fin.snoc_castSucc] at hw
      simp [h.plain w hw]
  · simp [h.sort, Expr.wk]
  · simp [h.sort', Expr.wk]
  · exact fun e => h.ne (Fin.castSucc_inj.mp e)
  · intro w s hw
    cases w using Fin.lastCases with
    | last => simp at hw
    | cast w =>
      rw [Fin.snoc_castSucc] at hw
      obtain ⟨h1, h2⟩ := h.type w s hw
      rw [hσ, hσ', ← toVar_wk, ← toVar_wk, ← h1, ← h2]
      simp

theorem toVar_apps {q : Subst ζ ι.nlevels ι.nparams n} (hI : InductiveWF E I) (hΘ : E[Θ] ⊢ ok) (hq : E[Θ] ⊢ q ⊣ I.params)
    (hy : Θ.get y = .sort I.level) {s : Fin ι.nsorts} {is : Subst ζ ι.nlevels (ι.nindices s) n}
    (hi : ∀ i, E[Θ] ⊢ is i : ((I.indices s).proj i).subst (Fin.append q fun j => is (j.castLE i.isLt.le))) :
    E[Θ] ⊢ (toVar I q y s).apps is ≡ .var y : .sort I.level := by
  have hv : E[Θ] ⊢ .var y : .sort I.level := hy ▸ CtxWF.var y hΘ
  have h := Ctx.lam_applyFamily (.id hΘ) ((hI.indicesTele s).substitution hq) (xs := is)
    (fun i => by simpa [Subst.liftN_comp_append] using hi i) (hv.wkN (Δ := Ctx.substN q _ (I.indices s)))
  simpa [toVar, Expr.wkN, Expr.subst, Fin.append_left] using! h

theorem same_type (h0 : ι.ninsts = 0) {t u φ} (h : I.Pos E (typing E) Γ R t u φ) : ¬ φ.Recurs → ∀ {P T}, Sees R P T → ∀ {n : Nat} {q} {Θ : Ctx ζ ι.nlevels 0 n}
    {y y' : Metalean.Var n} {σ σ' : Subst ζ ι.nlevels m n}, Two E I Γ P T q Θ y y' σ σ' → E[Θ] ⊢ t.subst σ ≡ t.subst σ' typ := by
  induction h using Pos.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | const e h ho =>
    intro _ P T S n q Θ y y' σ σ' H
    have ho := ho.mono fun v => (S v).1
    have h1 := h.substitution H.left
    have h2 := h.substitution H.right
    rw [only_subst ho H.plain] at h1
    exact (TypeEq.ofDefEq h1).trans (TypeEq.ofDefEq h2).symm
  | @pi m Γ R t φ A b v w ht hA ho hb ih =>
    intro hr P T S n q Θ y y' σ σ' H
    have ho := ho.mono fun v => (S v).1
    have e : A.subst σ = A.subst σ' := only_subst ho H.plain
    have h1 := TypeEq.ofDefEq (ht.substitution H.left)
    have h2 := TypeEq.ofDefEq (ht.substitution H.right)
    have h3 := ih hr S.snoc (H.snoc hA ho)
    refine h1.trans (TypeEq.trans ?_ h2.symm)
    simp only [Expr.subst]
    rw [← e]
    exact .forallE_congr (.ofDefEq (hA.substitution H.left)) h3
  | type => exact fun h => (h trivial).elim
  | nest _ g => exact (h0 ▸ g).elim0
  | mk => trivial

theorem other_type (hE : EnvWF E) (hI : InductiveWF E I) (h0 : ι.ninsts = 0) {t u φ} (h : I.Pos E (typing E) Γ R t u φ) :
    φ.Recurs → ∀ {P T}, Sees R P T → ∀ {φ'} {τ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) m}, I.FormEq E (typing E) Γ τ φ φ' →
    ∀ {n : Nat} {Θ : Ctx ζ ι.nlevels 0 n} {y y' : Metalean.Var n} {σ σ' : Subst ζ ι.nlevels m n},
      Two E I Γ P T (fun p => τ (p.castAdd _)) Θ y y' σ σ' → E[Θ] ⊢ t.subst σ ≡ t.subst σ' typ → False := by
  induction h using Pos.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | const => exact False.elim
  | @pi m Γ R t φ A b v w ht hA ho hb ih =>
    intro hr P T S φ' τ hf n Θ y y' σ σ' H h
    have ho := ho.mono fun v => (S v).1
    cases hf with | pi hA' hf =>
    have e : A.subst σ = A.subst σ' := only_subst ho H.plain
    have h1 := TypeEq.ofDefEq (ht.substitution H.left)
    have h2 := TypeEq.ofDefEq (ht.substitution H.right)
    have h3 := (h1.symm.trans h).trans h2
    simp only [Expr.subst] at h3
    exact ih hr S.snoc hf (H.snoc hA ho) (h3.forallE_inj hE H.wf).2.1
  | @type m Γ R t u x k is ht hx ho =>
    intro _ P T S φ' τ hf n Θ y y' σ σ' H h
    cases hf with | recur hi =>
    obtain ⟨g, s⟩ := k
    cases g with
    | some g => exact (h0 ▸ g).elim0
    | none =>
      obtain ⟨h1, h2⟩ := H.type x s ((S x).2 s hx)
      have key {σ₀ : Subst ζ ι.nlevels m n} {z : Metalean.Var n} (hσ : E[Θ] ⊢ σ₀ ⊣ Γ) (hz : Θ.get z = .sort I.level)
          (hp : E[Θ] ⊢ Subst.comp (fun p => τ (p.castAdd _)) σ₀ ⊣ I.params) (hx : σ₀ x = toVar I (Subst.comp (fun p => τ (p.castAdd _)) σ₀) z s) :
          E[Θ] ⊢ t.subst σ₀ ≡ .var z typ := by
        have h3 := ht.substitution hσ
        rw [Expr.subst_apps] at h3
        have h4 := toVar_apps hI H.wf hp hz (s := s) (is := fun i => (is i).subst σ₀) fun i => by
          have h5 := ((hi i).left).substitution hσ
          have e : (I.classIndexType E τ ⟨none, s⟩ is i).subst σ₀ = ((I.indices s).proj i).subst
              (Fin.append (Subst.comp (fun p => τ (p.castAdd _)) σ₀) fun j => (is (j.castLE i.isLt.le)).subst σ₀) := by
            simp only [classIndexType, Expr.subst_subst]
            congr 1
            funext v
            cases v using Fin.addCases with
            | left v => simp [Subst.comp]; rfl
            | right v => simp [Subst.comp]
          exact e ▸ h5
        rw [← hx] at h4
        exact (TypeEq.ofDefEq h3).trans (.ofDefEq h4)
      exact var_ne hE H.wf H.sort H.sort' H.ne
        ((key H.left H.sort H.params h1).symm.trans (h.trans (key H.right H.sort' H.params' h2)))
  | nest _ g => exact (h0 ▸ g).elim0
  | mk => trivial

theorem recurs_unique (hE : EnvWF E) (hI : InductiveWF E I) (h0 : ι.ninsts = 0) {R' : Roles ζ ι m} {t u u' φ φ' ψ ψ'}
    {τ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) m}
    (h : I.Pos E (typing E) Γ R t u φ) (h' : I.Pos E (typing E) Γ R' t u' φ') (hf : I.FormEq E (typing E) Γ τ φ ψ)
    (hf' : I.FormEq E (typing E) Γ τ φ' ψ') (S : Sees R P T) (S' : Sees R' P T)
    (H : Two E I Γ P T (fun p => τ (p.castAdd _)) Θ y y' σ σ') : φ.Recurs ↔ φ'.Recurs := by
  constructor
  · intro hr
    by_contra hn
    exact other_type hE hI h0 h hr S hf H (same_type h0 h' hn S' H)
  · intro hr
    by_contra hn
    exact other_type hE hI h0 h' hr S' hf' H (same_type h0 h hn S H)

theorem Two.shift (h : Two E I Γ P T q Θ y y' σ σ') {A : Expr ζ ι.nlevels n} (hA : E[Θ] ⊢ A typ) :
    Two E I Γ P T q (Θ.snoc A) y.castSucc y'.castSucc (σ.comp Subst.wk) (σ'.comp Subst.wk) := by
  have hw := SubstWF.wk A h.wf
  refine ⟨.snoc h.wf hA, h.left.comp hw, h.right.comp hw, fun v hv => by simp [Subst.comp, h.plain v hv], by simp [h.sort, Expr.wk],
    by simp [h.sort', Expr.wk], fun e => h.ne (Fin.castSucc_inj.mp e), ?_, ?_, fun v s hv => ?_⟩
  · rw [← Subst.comp_assoc]; exact h.params.comp hw
  · rw [← Subst.comp_assoc]; exact h.params'.comp hw
  · obtain ⟨h1, h2⟩ := h.type v s hv
    rw [← Subst.comp_assoc, ← Subst.comp_assoc, ← toVar_wk, ← toVar_wk, ← h1, ← h2]
    simp [Subst.comp, Expr.subst_wk]

theorem Two.field (h : Two E I Γ P T q Θ y y' σ σ') {t : Expr ζ ι.nlevels m} {u : Level ι.nlevels} (ht : E[Γ] ⊢ t : .sort u) {p : Prop}
    (hp : p → E[Θ] ⊢ t.subst σ ≡ t.subst σ' typ) : ∃ (n' : Nat) (Θ' : Ctx ζ ι.nlevels 0 n') (z z' : Metalean.Var n') (ρ ρ' : Subst ζ ι.nlevels (m + 1) n'),
      Two E I (Γ.snoc t) (Fin.snoc P p) (Fin.snoc T none)
        (q.comp Subst.wk) Θ' z z' ρ ρ' := by
  have add {k : Nat} {Ξ : Ctx ζ ι.nlevels 0 k} {z z'} {ρ ρ' : Subst ζ ι.nlevels m k} (g : Two E I Γ P T q Ξ z z' ρ ρ') {a a' : Expr ζ ι.nlevels k}
      (h1 : E[Ξ] ⊢ a : t.subst ρ) (h2 : E[Ξ] ⊢ a' : t.subst ρ') (e : p → a = a') :
      Two E I (Γ.snoc t) (Fin.snoc P p) (Fin.snoc T none)
        (q.comp Subst.wk) Ξ z z' (Fin.snoc ρ a) (Fin.snoc ρ' a') := by
    have c (ρ : Subst ζ ι.nlevels m k) (a) : (q.comp Subst.wk).comp (Fin.snoc ρ a) = q.comp ρ := by
      rw [Subst.comp_assoc]; congr 1; funext v; simp [Subst.comp, Subst.wk, Expr.subst]
    have w {ρ : Subst ζ ι.nlevels m k} {a} (hρ : E[Ξ] ⊢ ρ ⊣ Γ) (ha : E[Ξ] ⊢ a : t.subst ρ) : E[Ξ] ⊢ (Fin.snoc ρ a) ⊣ (Γ.snoc t) := by
      have e : Subst.comp Subst.wk (Fin.snoc ρ a) = ρ := by funext v; simp [Subst.comp, Subst.wk, Expr.subst]
      intro v
      cases v using Fin.lastCases with
      | last => simpa [Expr.wk_subst, e] using! ha
      | cast v => simpa [Expr.wk_subst, e] using! hρ v
    refine ⟨g.wf, w g.left h1, w g.right h2, fun v hv => ?_, g.sort, g.sort', g.ne, (c ..).symm ▸ g.params, (c ..).symm ▸ g.params', fun v s hv => ?_⟩
    · cases v using Fin.lastCases with
      | last => rw [Fin.snoc_last] at hv; simp [e hv]
      | cast v => rw [Fin.snoc_castSucc] at hv; simp [g.plain v hv]
    · cases v using Fin.lastCases with
      | last => simp at hv
      | cast v => rw [Fin.snoc_castSucc] at hv; rw [c, c]; simpa using g.type v s hv
  have hA : E[Θ] ⊢ t.subst σ typ := ⟨u, ht.substitution h.left⟩
  have g := h.shift hA
  have v1 : E[Θ.snoc (t.subst σ)] ⊢ .var (Fin.last n) : t.subst (σ.comp Subst.wk) := by
    rw [← Expr.subst_subst, Expr.subst_wk]; exact CtxWF.varLast g.wf
  by_cases hp' : p
  · refine ⟨_, _, _, _, _, _, add g v1 (a' := .var (Fin.last n)) (TypeEq.conv ?_ v1) fun _ => rfl⟩
    rw [← Expr.subst_subst, ← Expr.subst_subst]
    exact (hp hp').substitution (SubstWF.wk _ h.wf)
  · have hC : E[Θ.snoc (t.subst σ)] ⊢ t.subst (σ'.comp Subst.wk) typ := ⟨u, ht.substitution g.right⟩
    have hw := SubstWF.wk (t.subst (σ'.comp Subst.wk)) g.wf
    have g3 : Two E I Γ P T q ((Θ.snoc (t.subst σ)).snoc (t.subst (σ'.comp Subst.wk))) _ _ _ _ := g.shift hC
    have v2 : E[(Θ.snoc (t.subst σ)).snoc (t.subst (σ'.comp Subst.wk))] ⊢ .var (Fin.last n).castSucc :
        t.subst ((σ.comp Subst.wk).comp Subst.wk) := by
      have h := v1.substitution hw
      rw [Expr.subst_subst] at h
      exact h
    have v3 : E[(Θ.snoc (t.subst σ)).snoc (t.subst (σ'.comp Subst.wk))] ⊢ .var (Fin.last (n + 1)) :
        t.subst ((σ'.comp Subst.wk).comp Subst.wk) := by
      have h := CtxWF.varLast g3.wf
      rw [← Expr.subst_wk, Expr.subst_subst] at h
      exact h
    exact ⟨_, _, _, _, _, _, add g3 v2 v3 fun h => (hp' h).elim⟩

end

theorem tele_symm {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ Δ' : Ctx ζ ℓ n m} (hΓ : E[Γ] ⊢ ok) (h : TeleEq E Γ Δ Δ') : TeleEq E Γ Δ' Δ := by
  induction h with
  | nil => exact .nil
  | @snoc _ Δ Δ' _ _ h h' ih =>
    obtain ⟨u, h'⟩ := h'
    have hi := (TeleEq.append_id h (.id hΓ) (.id hΓ)).2
    exact .snoc ih ⟨u, by simpa using h'.symm.substitution hi⟩

theorem typed_along {ℓ m n k : Nat} {Γ₀ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 n} {Δ Δ' : Ctx ζ ℓ m (m + k)} (hΓ₀ : E[Γ₀] ⊢ ok)
    (h : TeleEq E Γ₀ Δ Δ') {q : Subst ζ ℓ m n} (hq : E[Γ] ⊢ q ⊣ Γ₀) {xs ys : Subst ζ ℓ k n}
    (hx : ∀ i, E[Γ] ⊢ xs i ≡ ys i : (Δ.proj i).subst (Fin.append q fun j => xs (j.castLE i.isLt.le))) (i) :
    E[Γ] ⊢ xs i ≡ ys i : (Δ'.proj i).subst (Fin.append q fun j => xs (j.castLE i.isLt.le)) := by
  have h1 := SubstEq.extendFamily hq hx
  have h2 := (h.append_id (.id hΓ₀) (.id hΓ₀)).1
  have h3 := SubstEq.comp (h.left.appendCtxWF hΓ₀) h2 h1 (i.natAdd m)
  have e : Subst.comp Subst.id (Fin.append q xs) = Fin.append q xs := funext fun _ => rfl
  have e' : Subst.comp Subst.id (Fin.append q ys) = Fin.append q ys := funext fun _ => rfl
  rw [e, e', Ctx.get_subst_append_right] at h3
  simpa [Subst.comp, Subst.id, Expr.subst] using! h3

section
variable {I' : Inductive ζ ι}

theorem Pos.move (h0 : ι.ninsts = 0) {m : Nat} {Γ : Ctx ζ ι.nlevels 0 m} {R t u φ} (h : I'.Pos E (typing E) Γ R t u φ) :
    ∀ {Γ' : Ctx ζ ι.nlevels 0 m}, E[Γ'] ⊢ Subst.id ⊣ Γ → I.Pos E (typing E) Γ' R t u φ := by
  have mv {k : Nat} {Γ Γ' : Ctx ζ ι.nlevels 0 k} (hi : E[Γ'] ⊢ Subst.id ⊣ Γ) {a b c} (h : E[Γ] ⊢ a ≡ b : c) : E[Γ'] ⊢ a ≡ b : c := by
    simpa using h.substitution hi
  induction h using Pos.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | const e h ho => exact fun hi => .const e (mv hi h) ho
  | pi A b v w ht hA ho hb ih => exact fun hi => .pi A b v w (mv hi ht) (mv hi hA) ho (ih (hi.snoc_id ⟨_, hA⟩))
  | type x k is ht hx ho => exact fun hi => .type x k is (mv hi ht) hx ho
  | nest _ g => exact (h0 ▸ g).elim0
  | mk => trivial

structure Respelt (E : Env ζ) (I I' : Inductive ζ ι) : Prop where
  params : I.params = I'.params
  level : I.level = I'.level
  indices : ∀ s, TeleEq E I.params (I.indices s) (I'.indices s)

theorem FormEq.move (h0 : ι.ninsts = 0) (hI : InductiveWF E I) (hr : Respelt E I I') {m : Nat} {Γ : Ctx ζ ι.nlevels 0 m}
    {τ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) m} {φ φ'} (h : I'.FormEq E (typing E) Γ τ φ φ') :
    ∀ {Γ' : Ctx ζ ι.nlevels 0 m}, E[Γ'] ⊢ ok → E[Γ'] ⊢ Subst.id ⊣ Γ → E[Γ'] ⊢ (fun p => τ (p.castAdd _)) ⊣ I.params →
      I.FormEq E (typing E) Γ' τ φ φ' := by
  have mv {k : Nat} {Γ Γ' : Ctx ζ ι.nlevels 0 k} (hi : E[Γ'] ⊢ Subst.id ⊣ Γ) {a b c} (h : E[Γ] ⊢ a ≡ b : c) : E[Γ'] ⊢ a ≡ b : c := by
    simpa using h.substitution hi
  induction h with
  | const => exact fun _ _ _ => .const
  | @pi k Γ τ A A' φ φ' u hA _ ih =>
    exact fun hΓ hi hq => .pi (mv hi hA) (ih (.snoc hΓ ⟨_, (mv hi hA).left⟩) (hi.snoc_id ⟨_, hA.left⟩) (hq.comp (SubstWF.wk A hΓ)))
  | @recur k' Γ τ k is is' h =>
    intro Γ' hΓ hi hq
    obtain ⟨g, s⟩ := k
    cases g with
    | some g => exact (h0 ▸ g).elim0
    | none =>
      have e (J : Inductive ζ ι) (i) : J.classIndexType E τ ⟨none, s⟩ is i =
          ((J.indices s).proj i).subst (Fin.append (fun p => τ (p.castAdd _)) fun j => is (j.castLE i.isLt.le)) := rfl
      have ht : TeleEq E I.params (I'.indices s) (I.indices s) := tele_symm hI.paramTele.ctxWF (hr.indices s)
      exact .recur fun i => e I i ▸ typed_along hI.paramTele.ctxWF ht hq (fun i => e I' i ▸ mv hi (h i)) i

abbrev other (I : Inductive ζ ι) (ind : (s : Fin ι.nsorts) → Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)) (inst : (g : Fin ι.ninsts) → IndArgs ζ ι.nlevels (ι.nparams + ι.nsorts) (ι.insts g))
    (forms : (g : ι.Grp) → (s : Fin (ι.sigOf g).nsorts) → (c : Fin ((ι.sigOf g).nctors s)) → (f : Fin ((ι.sigOf g).nfields s c)) →
      Form ζ ι.nlevels ι.ar (ι.nparams + f.val)) :
    Inductive ζ ι := ⟨I.params, { I.types with indices := ind }, inst, forms⟩

variable {ind inst forms}

theorem ctx_id (hI : InductiveWF E I) (hr : ∀ s, TeleEq E I.params (I.indices s) (ind s)) :
    E[I.ctx] ⊢ Subst.id ⊣ (other I ind inst forms).ctx := by
  have hP := hI.paramTele.ctxWF
  have h := SubstEq.extendFamily (Γ₀ := I.params) (Γ₁ := I.ctx) (Δ := (other I ind inst forms).types.fams) (σ₁ := Subst.wkN _) (σ₂ := Subst.wkN _)
    (xs₁ := fun s => .var (s.natAdd _)) (xs₂ := fun s => .var (s.natAdd _)) (SubstWF.wkN hP I.types.fams) fun s => by
      have hv := CtxWF.var (s.natAdd ι.nparams) hI.ctxWF
      have e1 := Ctx.get_subst_append_right I.params I.types.fams (Subst.wkN _) (Expr.boundVars _ ι.nsorts 0) s
      rw [Subst.append_wkN_boundVars, Expr.subst_id] at e1
      rw [Inductive.ctx, e1] at hv
      obtain ⟨v, ht⟩ := (hr s).pi (.sortDF (l := I.level))
      have ht := ht.substitution (SubstWF.wkN hP I.types.fams)
      have hv : E[I.ctx] ⊢ .var (s.natAdd _) : ((I.indices s).pi (.sort I.level)).subst (Subst.wkN _) := by
        simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst] using! hv
      simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst] using! Defeq.defeqDF ht hv
  have e : Fin.append (Subst.wkN ι.nsorts) (fun s : Fin ι.nsorts => .var (s.natAdd _)) = (Subst.id : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) _) :=
    Subst.append_wkN_boundVars ..
  exact e ▸ h

theorem tele_id (hI : InductiveWF E I) (hI' : InductiveWF E (other I ind inst forms)) (hr : ∀ s, TeleEq E I.params (I.indices s) (ind s)) (s c count hc) :
    E[I.ctx ++ I.types.tele s c count hc] ⊢ Subst.id ⊣ (other I ind inst forms).ctx ++ I.types.tele s c count hc :=
  SubstWF.append_id (hI'.tele s c count hc) (ctx_id hI hr)

abbrev roles (φ : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.nfields s c)), Form ζ ι.nlevels ι.ar (ι.nparams + ι.nsorts + f.val))
    (s c) (count : Nat) (hc : count ≤ ι.nfields s c) : Roles ζ ι (ι.nparams + ι.nsorts + count) :=
  Roles.fields (Roles.bind (.param : Roles ζ ι ι.nparams) none) count fun j => φ s c (j.castLE hc)

def Certified (E : Env ζ) (I I' : Inductive ζ ι) (φ : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.nfields s c)), Form ζ ι.nlevels ι.ar (ι.nparams + ι.nsorts + f.val)) : Prop :=
  ∀ s c f, I.Pos E (typing E) (I.ctx ++ I.types.tele s c f.val f.isLt.le) (roles φ s c f.val f.isLt.le) (I.types.type s c f) (I.types.fieldLevel s c f) (φ s c f) ∧
    I.FormEq E (typing E) (I.ctx ++ I.types.tele s c f.val f.isLt.le) (embed ζ ι none f.val) (φ s c f) (I'.groupForm none s c f)

theorem certified_self (hI : InductiveWF E I) : ∃ φ, Certified E I I φ := by
  cases hI.positive none with | mk φ hp _ hf =>
  refine ⟨φ, fun s c f => ⟨hp s c f, ?_⟩⟩
  have h := hf s c f
  rw [Subst.liftN_id, Subst.liftN_id, Form.subst_id] at h
  exact h

theorem certified (h0 : ι.ninsts = 0) (hI : InductiveWF E I) (hI' : InductiveWF E (other I ind inst forms))
    (hr : ∀ s, TeleEq E I.params (I.indices s) (ind s)) : ∃ φ, Certified E I (other I ind inst forms) φ := by
  obtain ⟨φ, h⟩ := certified_self hI'
  refine ⟨φ, fun s c f => ?_⟩
  have hi := tele_id hI hI' hr s c f.val f.isLt.le
  have hΓ := (hI.tele s c f.val f.isLt.le).appendCtxWF hI.ctxWF
  have hs : Respelt E I (other I ind inst forms) := ⟨rfl, rfl, hr⟩
  refine ⟨Pos.move h0 (h s c f).1 hi, FormEq.move h0 hI hs (h s c f).2 hΓ hi ?_⟩
  have h1 := (SubstWF.wkN hI.paramTele.ctxWF I.types.fams).comp (SubstWF.wkN hI.ctxWF (I.types.tele s c f.val f.isLt.le))
  have e : (Subst.comp (Subst.wkN ι.nsorts) (Subst.wkN f.val) : Subst ζ ι.nlevels ι.nparams _) = fun p => embed ζ ι none f.val (p.castAdd _) := by
    funext p; simp [Subst.comp, Subst.wkN, Expr.subst, embed]
  exact e ▸ h1

theorem Sees.push {φ : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.nfields s c)), Form ζ ι.nlevels ι.ar (ι.nparams + ι.nsorts + f.val)} {s c}
    {k : Nat} (hk : k + 1 ≤ ι.nfields s c) {P T} (h : Sees (roles φ s c k (Nat.le_of_succ_le hk)) P T) {p : Prop} (hp : (φ s c ⟨k, hk⟩) = .const → p) :
    Sees (roles φ s c (k + 1) hk) (Fin.snoc P p) (Fin.snoc T none) := by
  intro v
  cases v using Fin.lastCases with
  | last =>
    have e : roles φ s c (k + 1) hk (Fin.last _) = .field ((φ s c ⟨k, hk⟩).subst fun v => .var (v.castLE (by dsimp only; omega))) :=
      Fin.append_right _ _ (Fin.last k)
    rw [e]
    refine ⟨fun h => ?_, nofun⟩
    rw [Fin.snoc_last]
    cases hf : φ s c ⟨k, hk⟩ with
    | const => exact hp hf
    | _ => rw [hf] at h; exact h.elim
  | cast v =>
    obtain ⟨h1, h2⟩ := h v
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    cases v using Fin.addCases with
    | left v =>
      have e1 : roles φ s c (k + 1) hk (Fin.castSucc (v.castAdd k)) = (Roles.bind (.param : Roles ζ ι ι.nparams) none v).subst (Subst.wkN _) :=
        Fin.append_left _ _ v
      have e2 : roles φ s c k (Nat.le_of_succ_le hk) (v.castAdd k) = (Roles.bind (.param : Roles ζ ι ι.nparams) none v).subst (Subst.wkN _) :=
        Fin.append_left _ _ v
      rw [e2] at h1 h2
      rw [e1]
      generalize Roles.bind (.param : Roles ζ ι ι.nparams) none v = r at h1 h2
      cases r with
      | param => exact ⟨h1, nofun⟩
      | type k => exact ⟨nofun, fun s h => h2 s (congrArg Role.type (Role.type.inj h))⟩
      | field φ => exact ⟨fun h => h1 (by cases φ <;> first | trivial | exact h), nofun⟩
    | right j =>
      have e1 : roles φ s c (k + 1) hk (Fin.castSucc (j.natAdd _)) = .field ((φ s c ⟨j, by omega⟩).subst fun v => .var (v.castLE (by dsimp only; omega))) :=
        Fin.append_right _ _ j.castSucc
      have e2 : roles φ s c k (Nat.le_of_succ_le hk) (j.natAdd _) = .field ((φ s c ⟨j, by omega⟩).subst fun v => .var (v.castLE (by dsimp only; omega))) :=
        Fin.append_right _ _ j
      rw [e2] at h1
      rw [e1]
      refine ⟨fun h => h1 ?_, nofun⟩
      cases hf : φ s c ⟨j, by omega⟩ <;> rw [hf] at h <;> first | trivial | exact h

abbrev parVars (ζ : Sigs) (ι : IndSig) (count : Nat) : Subst ζ ι.nlevels ι.nparams (ι.nparams + ι.nsorts + count) :=
  fun p => embed ζ ι none count (p.castAdd _)

theorem two_base (hI : InductiveWF E I) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : ∃ (P : _) (T : _), (∀ φ', Sees (roles (ζ := ζ) (ι := ι) φ' s c 0 (Nat.zero_le _)) P T) ∧
    ∃ (n : Nat) (Θ : Ctx ζ ι.nlevels 0 n) (y y' : Metalean.Var n) (σ σ' : Subst ζ ι.nlevels _ n),
      Two E I I.ctx P T (parVars ζ ι 0) Θ y y' σ σ' := by
  have hP := hI.paramTele.ctxWF
  let Θ := (I.params.snoc (.sort I.level)).snoc (.sort I.level)
  let q : Subst ζ ι.nlevels ι.nparams (ι.nparams + 1 + 1) := Subst.comp Subst.wk Subst.wk
  have h1 : E[I.params.snoc (.sort I.level)] ⊢ ok := .snoc hP ⟨_, .sortDF⟩
  have hΘ : E[Θ] ⊢ ok := .snoc h1 ⟨_, .sortDF⟩
  have hq : E[Θ] ⊢ q ⊣ I.params := (SubstWF.wk _ hP).comp (SubstWF.wk _ h1)
  let y : Metalean.Var (ι.nparams + 1 + 1) := (Fin.last ι.nparams).castSucc
  let y' : Metalean.Var (ι.nparams + 1 + 1) := Fin.last _
  have hy : Θ.get y = .sort I.level := by simp [Θ, y, Expr.wk]
  have hy' : Θ.get y' = .sort I.level := by simp [Θ, y', Expr.wk]
  have key {z : Metalean.Var _} (hz : Θ.get z = .sort I.level) : E[Θ] ⊢ (Fin.append q (toVar I q z)) ⊣ I.ctx := by
    refine SubstEq.extendFamily hq fun s => ?_
    have hv : E[Θ] ⊢ .var z : .sort I.level := hz ▸ CtxWF.var z hΘ
    have h := Ctx.lam_congr ((hI.indicesTele s).substitution hq) (hv.wkN (Δ := Ctx.substN q _ (I.indices s)))
    simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst, toVar, Expr.wkN, Expr.subst] using! h
  have hc (z) : Subst.comp (parVars ζ ι 0) (Fin.append (m := ι.nparams) (n := ι.nsorts) q (toVar I q z)) = q := by
    funext p
    exact Fin.append_left _ _ p
  refine ⟨Fin.append (m := ι.nparams) (n := ι.nsorts) (fun _ => True) (fun _ => False), Fin.append (m := ι.nparams) (n := ι.nsorts) (fun _ => none) some, fun φ' (v : Fin (ι.nparams + ι.nsorts)) => ?_,
    _, Θ, y, y', Fin.append q (toVar I q y), Fin.append q (toVar I q y'), hΘ, key hy, key hy', fun (v : Fin (ι.nparams + ι.nsorts)) hv => ?_, hy, hy', fun e => ?_,
    (hc y).symm ▸ hq, (hc y').symm ▸ hq, fun (v : Fin (ι.nparams + ι.nsorts)) s hv => ?_⟩
  · have e : roles φ' s c 0 (Nat.zero_le _) v = (Roles.bind (.param : Roles ζ ι ι.nparams) none v).subst (Subst.wkN _) := Fin.append_left _ _ v
    rw [e]
    cases v using Fin.addCases with
    | left v => simp [Roles.bind, Role.subst]
    | right v => simp [Roles.bind, Role.subst, Role.Plain]
  · cases v using Fin.addCases with
    | left v => simp
    | right v => simp at hv
  · have := congrArg Fin.val e; simp [y, y'] at this
  · cases v using Fin.addCases with
    | left v => simp at hv
    | right v =>
      simp at hv
      subst hv
      rw [hc, hc]
      simp

/-- Two certified forms agree on which fields are recursive. -/
theorem certified_recurs (hE : EnvWF E) (h0 : ι.ninsts = 0) (hI : InductiveWF E I) {I₁ I₂ : Inductive ζ ι} {φ₁ φ₂}
    (h₁ : Certified E I I₁ φ₁) (h₂ : Certified E I I₂ φ₂) (s c f) : (φ₁ s c f).Recurs ↔ (φ₂ s c f).Recurs := by
  have go : ∀ k (hk : k ≤ ι.nfields s c), (∀ f : Fin (ι.nfields s c), f.val < k → ((φ₁ s c f).Recurs ↔ (φ₂ s c f).Recurs)) ∧
      ∃ P T, Sees (roles φ₁ s c k hk) P T ∧ Sees (roles φ₂ s c k hk) P T ∧
      ∃ (n : Nat) (Θ : Ctx ζ ι.nlevels 0 n) (y y' : Metalean.Var n) (σ σ' : Subst ζ ι.nlevels _ n),
        Two E I (I.ctx ++ I.types.tele s c k hk) P T (parVars ζ ι k) Θ y y' σ σ' := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨P, T, hS, h⟩ := two_base hI s c
      exact ⟨fun f hf => absurd hf (Nat.not_lt_zero _), P, T, hS _, hS _, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨h, P, T, S₁, S₂, n, Θ, y, y', σ, σ', H⟩ := ih (Nat.le_of_succ_le hk)
      have hu := recurs_unique hE hI h0 (h₁ s c ⟨k, hk⟩).1 (h₂ s c ⟨k, hk⟩).1 (h₁ s c ⟨k, hk⟩).2 (h₂ s c ⟨k, hk⟩).2 S₁ S₂ H
      refine ⟨fun f hf => ?_, _, _, S₁.push hk (p := ¬ (φ₁ s c ⟨k, hk⟩).Recurs) fun e => by rw [e]; exact id,
        S₂.push hk (fun e => by rw [hu, e]; exact id), H.field (hI.fields s c ⟨k, hk⟩) fun hn => same_type h0 (h₁ s c ⟨k, hk⟩).1 hn S₁ H⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hf with h1 | h1
      · exact h f h1
      · obtain rfl : f = ⟨k, hk⟩ := Fin.ext h1
        exact hu
  exact (go (f.val + 1) f.isLt).1 f (Nat.lt_succ_self _)

end

end Soulgem.Short
