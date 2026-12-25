module

public import Soulgem.Checker.Evaluate.Spine

/-! An argument of a constant is a proof when the declared type of the head of its domain ends in `Prop` after as many
arguments as the head gets. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {ℓ n : Nat}

inductive Ends (l : RawLevel) : Nat → Tree → Prop
  | sort : Ends l 0 (.sort l)
  | pi {k A b} : Ends l k b → Ends l (k + 1) (.pi A b)

inductive DomAt : Tree → Nat → Tree → Prop
  | zero {D b} : DomAt (.pi D b) 0 D
  | succ {A b k D} : DomAt b k D → DomAt (.pi A b) (k + 1) D

inductive PropForm (Φ : Table) (V : Nat → Nat → Prop) : Nat → Tree → Prop
  | pi {d A b} : PropForm Φ V (d + 1) b → PropForm Φ V d (.pi A b)
  | const {d c ls ps A} {as : List Tree} : Φ.typeOf c = some (ps, A) → Ends .zero as.length A →
      PropForm Φ V d ((Tree.const c ls).apps as)
  | at {d c u A} {as : List Tree} : Φ.typeOf c = some ([u], A) → Ends (.param u) as.length A →
      PropForm Φ V d ((Tree.const c [.zero]).apps as)
  | var {d r} {as : List Tree} : V r as.length → PropForm Φ V d ((Tree.bvar (d + r)).apps as)

def ProofAt (Φ : Table) (A : Tree) (j : Nat) : Prop := ∃ D, DomAt A j D ∧
  PropForm Φ (fun r k => ∃ S, r < j ∧ DomAt A (j - 1 - r) S ∧ Ends .zero k S) 0 D

theorem Ends.instL {l : RawLevel} {k : Nat} {t : Tree} (h : Ends l k t) (ps ls) :
    Ends (l.subst ps ls) k (t.instL ps ls) := by
  induction h with
  | sort => exact .sort
  | pi _ ih => exact .pi ih

theorem DomAt.instL {k : Nat} {t D : Tree} (h : DomAt t k D) (ps ls) : DomAt (t.instL ps ls) k (D.instL ps ls) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem Tree.instL_apps (ps ls) (as : List Tree) (f : Tree) :
    (f.apps as).instL ps ls = (f.instL ps ls).apps (as.map (·.instL ps ls)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem PropForm.instL {V V' : Nat → Nat → Prop} (hV : ∀ r k, V r k → V' r k) {d : Nat} {t : Tree} (h : PropForm Φ V d t)
    (ps ls) : PropForm Φ V' d (t.instL ps ls) := by
  induction h with
  | pi _ ih => exact .pi ih
  | const h1 h2 => rw [Tree.instL_apps]; exact .const h1 (by simpa using h2)
  | «at» h1 h2 => rw [Tree.instL_apps]; exact .at h1 (by simpa using h2)
  | var h1 => rw [Tree.instL_apps]; exact .var (by simpa using hV _ _ h1)

inductive EndsE : {n : Nat} → Nat → Expr ζ ℓ n → Prop
  | sort {m : Nat} : EndsE (n := m) 0 (.sort .zero)
  | pi {m k : Nat} {A : Expr ζ ℓ m} {b} : EndsE k b → EndsE (k + 1) (.forallE A b)

theorem EndsE.subst {n m k : Nat} {e : Expr ζ ℓ n} (h : EndsE k e) (σ : Subst ζ ℓ n m) : EndsE k (e.subst σ) := by
  induction h generalizing m with
  | sort => exact .sort
  | pi _ ih => exact .pi (ih _)

theorem Ends.go {k : Nat} {t : Tree} (h : Ends .zero k t) (I : Interp ζ ℓ) : ∀ {n} (v : Val ζ ℓ n) (bv) {e},
    Soulgem.go I v bv t = some e → EndsE k e := by
  induction h with
  | sort => intro n v bv e he; cases he; exact .sort
  | pi _ ih =>
    intro n v bv e he
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨_, _, _, h2, rfl⟩ := he
    exact .pi (ih _ _ h2)

section
variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {I : Interp ζ ℓ} {v : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)}

theorem go_apps_head {f : Tree} (as : List Tree) {e T} (h : go I v bv (f.apps as) = some e) (hT : E[Γ] ⊢ e : T) :
    ∃ f' F, go I v bv f = some f' ∧ E[Γ] ⊢ f' : F := by
  induction as generalizing f with
  | nil => exact ⟨e, T, h, hT⟩
  | cons a as ih =>
    obtain ⟨g, F, h1, h2⟩ := ih (f := .app f a) h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨f', h3, a', _, rfl⟩ := h1
    obtain ⟨_, _, h4, _⟩ := h2.app_inv
    exact ⟨f', _, h3, h4⟩

theorem app_known (hE : EnvWF E) (hΓ : CtxWF E Γ) {f a A T : Expr ζ ℓ n} {b} (h : E[Γ] ⊢ f : .forallE A b)
    (h' : E[Γ] ⊢ .app f a : T) : E[Γ] ⊢ a : A ∧ E[Γ] ⊢ .app f a : b.inst a := by
  obtain ⟨_, _, h1, h2, _⟩ := h'.app_inv
  have h3 := (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ h1 h)).1.conv h2
  exact ⟨h3, h.app h3⟩

theorem ends_apps (hE : EnvWF E) (hΓ : CtxWF E Γ) (as : List Tree) {f : Tree} {f' F e T} (hf : go I v bv f = some f')
    (hF : E[Γ] ⊢ f' : F) (hk : EndsE as.length F) (h : go I v bv (f.apps as) = some e) (hT : E[Γ] ⊢ e : T) :
    E[Γ] ⊢ e : .sort .zero := by
  induction as generalizing f f' F with
  | nil =>
    cases hf.symm.trans h
    cases hk; exact hF
  | cons a as ih =>
    cases hk with
    | pi hk =>
      obtain ⟨g, G, h1, h2⟩ := go_apps_head (f := .app f a) as h hT
      have h1' := h1
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1'
      obtain ⟨_, h3, a', _, rfl⟩ := h1'
      cases hf.symm.trans h3
      exact ih h1 (app_known hE hΓ hF h2).2 (hk.subst _) h

end

variable (B) in
def ConstOnly : Prop := ∀ c ps A ls, Φ.typeOf c = some (ps, A) →
  ∀ w : World B, w.Sat (.const c ls) → w.IsTyped (.const c ls) → w.HasType (.const c ls) (A.instL ps ls)

theorem PropForm.prop (law : ConstOnly B) (w : World B) {V : Nat → Nat → Prop} {d : Nat} {D : Tree} (h : PropForm Φ V d D) :
    ∀ {n} {Γ : Ctx w.ζ w.ℓ 0 n}, CtxWF w.env Γ → ∀ (v : Val w.ζ w.ℓ n) bv {e T},
      go (interp B w.env w.place w.lv) v bv D = some e → w.env[Γ] ⊢ e : T →
      (∀ r k x, V r k → bv[d + r]? = some x → ∃ S, w.env[Γ] ⊢ x : S ∧ EndsE k S) → w.env[Γ] ⊢ e : .sort .zero := by
  have hE := w.builds.envWF
  have known : ∀ {c ps A ls} {as : List Tree}, Ends .zero as.length (A.instL ps ls) → Φ.typeOf c = some (ps, A) →
      ∀ {n} {Γ : Ctx w.ζ w.ℓ 0 n}, CtxWF w.env Γ → ∀ (v : Val w.ζ w.ℓ n) bv {e T},
      go (interp B w.env w.place w.lv) v bv ((Tree.const c ls).apps as) = some e → w.env[Γ] ⊢ e : T →
      w.env[Γ] ⊢ e : .sort .zero := by
    intro c ps A ls as h2 h1 n Γ hΓ v bv e T he hT
    obtain ⟨f', F, h3, h4⟩ := go_apps_head as he hT
    let w' : World B := { w with n := n, Γ := Γ, ctxWF := hΓ, val := noVal }
    have h5 : w'.tr (.const c ls) = some f' := h3
    have hs : w'.Sat (.const c ls) := by
      refine ⟨fun a ha => ?_, fun x hx => hx.elim⟩
      simp only [go, Option.map_eq_some_iff] at h3
      obtain ⟨x, h6, _⟩ := h3
      cases ha; exact trConst_declared h6
    obtain ⟨f₁, F', h6, h7, h8⟩ := law c ps A ls h1 w' hs ⟨f', F, h5, h4⟩
    cases h5.symm.trans h6
    exact ends_apps hE hΓ as h3 h8 (h2.go _ _ _ h7) he hT
  induction h with
  | pi _ ih =>
    intro n Γ hΓ v bv e T he hT hV
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨A', _, b', h2, rfl⟩ := he
    obtain ⟨_, _, hA, hb, _⟩ := hT.forallE_ty_inv
    have h3 := ih (hΓ.snoc ⟨_, hA⟩) _ _ h2 hb fun r k x hr hx => by
      rw [upBv, Nat.add_right_comm, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨S, h4, h5⟩ := hV r k y hr hy
      exact ⟨S.wk, h4.wk A', by rw [← Expr.subst_wk]; exact h5.subst _⟩
    have h4 := Defeq.forallEDF hA h3 h3
    rwa [Level.imax_zero] at h4
  | const h1 h2 => exact fun hΓ v bv _ _ he hT _ => known (h2.instL _ _) h1 hΓ v bv he hT
  | @«at» d c u A as h1 h2 =>
    intro n Γ hΓ v bv _ _ he hT _
    refine known (ps := [u]) (ls := [.zero]) (as := as) ?_ h1 hΓ v bv he hT
    have := h2.instL [u] [.zero]
    simpa [RawLevel.subst] using this
  | @var d r as h1 =>
    intro n Γ hΓ v bv e T he hT hV
    obtain ⟨f', F, h3, _⟩ := go_apps_head as he hT
    obtain ⟨S, h4, h5⟩ := hV r _ f' h1 h3
    exact ends_apps hE hΓ as h3 h4 h5 he hT

theorem go_push (I : Interp ζ ℓ) (b : Tree) (v : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)) (a : Expr ζ ℓ n) {b'}
    (h : go I v.up (upBv bv) b = some b') : go I v (a :: bv) b = some (b'.inst a) := by
  have h2 := go_subst I b v.up (upBv bv) (Subst.id.extend a)
  have e : v.up.sub (Subst.id.extend a) = v := by
    funext x
    cases h : v x <;> simp [Val.up, Val.sub, h, Expr.wk_subst_extend]
  rw [e, h] at h2
  simpa [upBv, Expr.subst, Subst.extend_last, Function.comp_def, Expr.wk_subst_extend, Expr.inst] using h2

theorem args_typed {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {I : Interp ζ ℓ} {v : Val ζ ℓ n} (hE : EnvWF E) (hΓ : CtxWF E Γ) :
    ∀ (us : List Tree) (us' : List (Expr ζ ℓ n)), List.Forall₂ (fun u u' => go I v [] u = some u') us us' →
    ∀ (f R : Tree) bv f' R' e T, go I v [] f = some f' → go I v bv R = some R' → E[Γ] ⊢ f' : R' →
      go I v [] (f.apps us) = some e → E[Γ] ⊢ e : T →
      ∀ j D a, us'[j]? = some a → DomAt R j D → ∃ D', go I v ((us'.take j).reverse ++ bv) D = some D' ∧ E[Γ] ⊢ a : D' := by
  intro us us' h
  induction h with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ j D a ha; simp at ha
  | @cons u u' us us' hu _ ih =>
    intro f R bv f' R' e T hf hR hf' he hT j D a ha hD
    obtain ⟨g, G, h1, h2⟩ := go_apps_head (f := .app f u) us he hT
    have h1' := h1
    simp only [go, hf, hu, Option.bind_some, Option.map_some, Option.some.injEq] at h1'
    subst h1'
    cases hD with
    | zero =>
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hR
      obtain ⟨D', h3, b', _, rfl⟩ := hR
      cases ha
      exact ⟨D', h3, (app_known hE hΓ hf' h2).1⟩
    | @succ _ _ j _ hD =>
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hR
      obtain ⟨D', h3, b', h4, rfl⟩ := hR
      obtain ⟨D₁, h5, h6⟩ := ih (.app f u) _ (u' :: bv) _ _ e T h1 (go_push I _ v bv u' h4) (app_known hE hΓ hf' h2).2 he hT
        j D a ha hD
      exact ⟨D₁, by simpa using h5, h6⟩

theorem args_go {I : Interp ζ ℓ} {v : Val ζ ℓ n} (us : List Tree) : ∀ {f : Tree} {e}, go I v [] (f.apps us) = some e →
    ∃ us', List.Forall₂ (fun u u' => go I v [] u = some u') us us' := by
  induction us with
  | nil => exact fun _ => ⟨[], .nil⟩
  | cons a as ih =>
    intro f e h
    obtain ⟨us', h1⟩ := ih (f := .app f a) h
    have : ∀ (as : List Tree) {f : Tree} {e}, go I v [] (f.apps as) = some e → ∃ f', go I v [] f = some f' := by
      intro as
      induction as with
      | nil => exact fun h => ⟨_, h⟩
      | cons b as ih =>
        intro f e h
        obtain ⟨g, h2⟩ := ih (f := .app f b) h
        simp only [go, Option.bind_eq_some_iff] at h2
        obtain ⟨f', h3, _⟩ := h2
        exact ⟨f', h3⟩
    obtain ⟨g, h2⟩ := this as (f := .app f a) h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h2
    obtain ⟨_, _, a', h3, _⟩ := h2
    exact ⟨a' :: us', .cons h3 h1⟩

theorem ProofAt.isProof (law : ConstOnly B) {c : Name} {ps A} (hc : Φ.typeOf c = some (ps, A)) {j : Nat} (h : ProofAt Φ A j)
    (w : World B) (vs : List RawLevel) (us : List Tree) (hw : w.Good ((Tree.const c vs).apps us)) (hj : j < us.length) :
    w.IsProof us[j] := by
  have hE := w.builds.envWF
  obtain ⟨D, h1, h2⟩ := h
  obtain ⟨e, T, he, hT⟩ := hw.2
  obtain ⟨us', hu⟩ := args_go us he
  obtain ⟨g, T₁, hg, hT₁⟩ := go_apps_head us he hT
  obtain ⟨f', F, h3, h4, h5⟩ := law c ps A vs hc w hw.head.1 ⟨g, T₁, hg, hT₁⟩
  have hl := hu.length_eq
  have at' := args_typed hE w.ctxWF us us' hu _ _ [] f' F e T h3 h4 h5 he hT
  obtain ⟨D', h6, h7⟩ := at' j _ us'[j] (List.getElem?_eq_getElem (by omega)) (h1.instL ps vs)
  rw [List.append_nil] at h6
  obtain ⟨_, hD⟩ := h7.regular
  refine ⟨us'[j], D', (List.forall₂_iff_get.mp hu).2 j hj (by omega), ?_, h7⟩
  refine (h2.instL (fun _ _ => id) ps vs).prop law w w.ctxWF _ _ h6 hD fun r k x ⟨S, hr, h8, h9⟩ hx => ?_
  rw [Nat.zero_add, List.getElem?_reverse (by simp; omega)] at hx
  simp only [List.length_take, List.getElem?_take] at hx
  rw [show min j us'.length - 1 - r = j - 1 - r by omega, ite_eq_left (by omega)] at hx
  obtain ⟨S', h10, h11⟩ := at' (j - 1 - r) _ x hx (h8.instL ps vs)
  exact ⟨S', h11, (h9.instL ps vs).go _ _ _ h10⟩

end Soulgem
