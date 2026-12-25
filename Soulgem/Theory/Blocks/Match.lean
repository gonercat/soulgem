module

public import Soulgem.Theory.Blocks.TheBlocks
public import Soulgem.Theory.Blocks.Typed
public import Soulgem.Theory.Blocks.Values
public import Metalean.SubjectReduction

/-! A raw term matches a term when its translation is equal to it. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ ℓ' n m : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n}

def Matches (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (t : Tree) (e : Expr ζ ℓ n) : Prop :=
  ∃ e' T, go I v ([]) t = some e' ∧ E[Γ] ⊢ e' ≡ e : T

theorem apps_fn {f X : Expr ζ ℓ n} {xs : Subst ζ ℓ m n} (h : E[Γ] ⊢ f.apps xs : X) : ∃ Y, E[Γ] ⊢ f : Y := by
  induction m generalizing X with
  | zero => exact ⟨X, by rwa [Expr.apps_zero] at h⟩
  | succ m ih =>
    rw [Expr.apps_last] at h
    obtain ⟨_, _, hf, _⟩ := h.app_inv
    exact ih hf

namespace Matches

theorem of_go {t : Tree} {e T : Expr ζ ℓ n} (h : go I v ([]) t = some e) (he : E[Γ] ⊢ e : T) : Matches E I Γ v t e :=
  ⟨e, T, h, he⟩

theorem right {t : Tree} {e : Expr ζ ℓ n} (h : Matches E I Γ v t e) : ∃ T, E[Γ] ⊢ e : T :=
  let ⟨_, _, _, h⟩ := h
  ⟨_, h.right⟩

theorem at_type (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t : Tree} {e T : Expr ζ ℓ n} (h : Matches E I Γ v t e)
    (he : E[Γ] ⊢ e : T) : ∃ e', go I v ([]) t = some e' ∧ E[Γ] ⊢ e' ≡ e : T :=
  let ⟨e', _, h1, h2⟩ := h
  ⟨e', h1, (h2.symm.retype hE hΓ he).symm⟩

theorem conv (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t : Tree} {e e₂ T : Expr ζ ℓ n} (h : Matches E I Γ v t e)
    (he : E[Γ] ⊢ e ≡ e₂ : T) : Matches E I Γ v t e₂ :=
  let ⟨e', h1, h2⟩ := h.at_type hE hΓ he.left
  ⟨e', T, h1, h2.trans he⟩

theorem sort (l : RawLevel) : Matches E I Γ v (.sort l) (.sort (l.eval I.lv)) := ⟨_, _, rfl, .sortDF⟩

theorem var (hΓ : E[Γ] ⊢ ok) {k : Nat} {A : Tree} {x : Var n} (h : v (k, A) = some (.var x)) :
    Matches E I Γ v (.atom k A) (.var x) := ⟨_, _, h, hΓ.var x⟩

theorem app (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {f a : Tree} {f' a' T : Expr ζ ℓ n} (h1 : Matches E I Γ v f f')
    (h2 : Matches E I Γ v a a') (h : E[Γ] ⊢ .app f' a' : T) : Matches E I Γ v (.app f a) (.app f' a') := by
  obtain ⟨A, B, hf, ha, _⟩ := h.app_inv
  obtain ⟨f₁, e1, e2⟩ := h1.at_type hE hΓ hf
  obtain ⟨a₁, e3, e4⟩ := h2.at_type hE hΓ ha
  exact ⟨.app f₁ a₁, T, by simp only [go, e1, e3, Option.bind_some, Option.map_some],
    ((Defeq.app e2.symm e4.symm).retype hE hΓ h).symm⟩

theorem appL (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {as : List Tree} {bs : List (Expr ζ ℓ n)}
    (h : List.Forall₂ (Matches E I Γ v) as bs) {f f'} (hf : Matches E I Γ v f f') {T}
    (ht : E[Γ] ⊢ Metalean.appL f' bs : T) : Matches E I Γ v (f.apps as) (Metalean.appL f' bs) := by
  induction h generalizing f f' with
  | nil => exact hf
  | @cons a b as bs h1 _ ih =>
    obtain ⟨X, hX⟩ := Defeq.appL_head (f := .app f' b) (as := bs) ht
    exact ih (f := .app f a) (f' := .app f' b) (hf.app hE hΓ h1 hX) ht

def Args (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (as : List Tree) (xs : Subst ζ ℓ m n) : Prop :=
  List.Forall₂ (Matches E I Γ v) as (List.ofFn xs)

theorem apps (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {as : List Tree} {xs : Subst ζ ℓ m n} (h : Args E I Γ v as xs) {f f'}
    (hf : Matches E I Γ v f f') {T} (ht : E[Γ] ⊢ f'.apps xs : T) : Matches E I Γ v (f.apps as) (f'.apps xs) := by
  have e : f'.apps xs = Metalean.appL f' (List.ofFn xs) := by
    rw [appL_eq_apps f' _ (List.length_ofFn)]
    congr 1
    funext i
    simp [toFn]
  rw [e] at ht ⊢
  exact hf.appL hE hΓ h ht

theorem Args.append {k : Nat} {as bs : List Tree} {xs : Subst ζ ℓ m n} {ys : Subst ζ ℓ k n}
    (h1 : Args E I Γ v as xs) (h2 : Args E I Γ v bs ys) : Args E I Γ v (as ++ bs) (Fin.append xs ys) := by
  unfold Args at *
  rw [List.ofFn_fin_append]
  exact h1.append h2

theorem const {c : Name} {ls : List RawLevel} {e : Expr ζ ℓ 0} {T : Expr ζ ℓ n}
    (hc : I.const c (ls.map (·.eval I.lv)) = some e) (he : E[Γ] ⊢ e.wkClosed : T) :
    Matches E I Γ v (.const c ls) e.wkClosed := ⟨_, T, by simp only [go, hc, Option.map_some], he⟩

theorem ind (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {us : Fin ι.nlevels → Level ℓ}
    {ps : Subst ζ ℓ ι.nparams n} {is : Subst ζ ℓ (ι.nindices s) n} {c : Name} {ls : List RawLevel} {as bs : List Tree} {T}
    (hc : I.const c (ls.map (·.eval I.lv)) = some (η.formerTerm E s){us}) (h1 : Args E I Γ v as ps)
    (h2 : Args E I Γ v bs is) (h : E[Γ] ⊢ .ind η s us ps is : T) :
    Matches E I Γ v ((Tree.const c ls).apps (as ++ bs)) (.ind η s us ps is) := by
  have hv := Head.ind_value hE hΓ h
  obtain ⟨X, hX⟩ := apps_fn hv.left
  exact ((const hc hX).apps hE hΓ (h1.append h2) hv.left).conv hE hΓ hv

theorem ctor (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)}
    {us : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {fs : Subst ζ ℓ (ι.nfields s k) n} {c : Name}
    {ls : List RawLevel} {as bs : List Tree} {T}
    (hc : I.const c (ls.map (·.eval I.lv)) = some (η.ctorTerm E s k){us}) (h1 : Args E I Γ v as ps)
    (h2 : Args E I Γ v bs fs) (h : E[Γ] ⊢ .ctor η s k us ps fs : T) :
    Matches E I Γ v ((Tree.const c ls).apps (as ++ bs)) (.ctor η s k us ps fs) := by
  have hv := Head.ctor_value hE hΓ h
  obtain ⟨X, hX⟩ := apps_fn hv.left
  exact ((const hc hX).apps hE hΓ (h1.append h2) hv.left).conv hE hΓ hv

theorem recr (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {F : Eliminator ζ ℓ n ι}
    {us₀ : Fin ι.nlevels → Level ℓ'} {u : Level ℓ'} {us : Param ℓ' → Level ℓ} (hη : F.args.head = η)
    (hl : F.args.levels = fun i => (us₀ i){us}) (hu : F.level = u{us}) (ha : (E.get η).block.RecAllowed u)
    {k : ι.Cls} {is : Subst ζ ℓ (ι.ar k) n} {maj : Expr ζ ℓ n} {c : Name} {ls : List RawLevel} {as bs : List Tree} {t T}
    (hc : I.const c (ls.map (·.eval I.lv)) = some (η.recTerm E us₀ u k){us}) (h1 : Args E I Γ v as F.before)
    (h2 : Args E I Γ v bs is) (h3 : Matches E I Γ v t maj) (h : E[Γ] ⊢ F.apply k is maj : T) :
    Matches E I Γ v (.app ((Tree.const c ls).apps (as ++ bs)) t) (F.apply k is maj) := by
  have hv := Head.recr_value hE hΓ hη hl hu ha h
  obtain ⟨_, _, hf, _, _⟩ := hv.left.app_inv
  obtain ⟨X, hX⟩ := apps_fn hf
  exact (((const hc hX).apps hE hΓ (h1.append h2) hf).app hE hΓ h3 hv.left).conv hE hΓ hv

variable {k : Nat} {A A₀ b : Tree} {A' : Expr ζ ℓ n} {b' : Expr ζ ℓ (n + 1)}

theorem body_go (hf : (k, A₀) ∉ b.atoms) {e} (h : go I (pushVal k A₀ v) ([]) (b.inst (.atom k A₀)) = some e) :
    go I v.up (upBv ([])) b = some e := (go_open I v hf).symm.trans h

theorem pi (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T} (h : E[Γ] ⊢ .forallE A' b' : T) (h1 : Matches E I Γ v A A')
    (hf : (k, A₀) ∉ b.atoms) (h2 : Matches E I (Γ.snoc A') (pushVal k A₀ v) (b.inst (.atom k A₀)) b') :
    Matches E I Γ v (.pi A b) (.forallE A' b') := by
  obtain ⟨_, _, hA, hb, _⟩ := h.forallE_ty_inv
  obtain ⟨A₁, g1, e1⟩ := h1.at_type hE hΓ hA
  obtain ⟨b₁, g2, e2⟩ := h2.at_type hE (hΓ.snoc ⟨_, hA⟩) hb
  refine ⟨.forallE A₁ b₁, _, ?_, (Defeq.forallEDF e1.symm e2.symm (e1.symm.snocConv e2.symm)).symm⟩
  simp only [go, g1, Option.bind_some, body_go hf g2, Option.map_some]

theorem lam (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T} (h : E[Γ] ⊢ .lam A' b' : T) (h1 : Matches E I Γ v A A')
    (hf : (k, A₀) ∉ b.atoms) (h2 : Matches E I (Γ.snoc A') (pushVal k A₀ v) (b.inst (.atom k A₀)) b') :
    Matches E I Γ v (.lam A b) (.lam A' b') := by
  obtain ⟨B, ⟨_, hA⟩, hb, _⟩ := h.lam_inv
  obtain ⟨A₁, g1, e1⟩ := h1.at_type hE hΓ hA
  obtain ⟨b₁, g2, e2⟩ := h2.at_type hE (hΓ.snoc ⟨_, hA⟩) hb
  have ⟨_, hB⟩ := hb.regular
  refine ⟨.lam A₁ b₁, _, ?_, (Defeq.lamDF e1.symm hB (e1.symm.snocConv hB) e2.symm (e1.symm.snocConv e2.symm)).symm⟩
  simp only [go, g1, Option.bind_some, body_go hf g2, Option.map_some]

theorem pi_parts (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Matches E I Γ v (.pi A b) (.forallE A' b')) :
    ∃ A₁ b₁ u w, go I v ([]) A = some A₁ ∧ go I v.up (upBv ([])) b = some b₁ ∧ E[Γ] ⊢ A₁ ≡ A' : .sort u ∧
      E[Γ.snoc A'] ⊢ b₁ ≡ b' : .sort w := by
  obtain ⟨T, hT⟩ := h.right
  obtain ⟨u, w, hA, hb, _⟩ := hT.forallE_ty_inv
  obtain ⟨e', g, e⟩ := h.at_type hE hΓ (Defeq.forallEDF hA hb hb)
  simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at g
  obtain ⟨A₁, g1, b₁, g2, rfl⟩ := g
  obtain ⟨h1, _, h3⟩ := TypeEq.forallE_inj hE hΓ (.ofDefEq e)
  exact ⟨A₁, b₁, u, w, g1, g2, (h1.symm.sortEq hE hΓ hA).symm, (h3.symm.sortEq hE (hΓ.snoc ⟨_, hA⟩) hb).symm⟩

theorem pi_dom (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Matches E I Γ v (.pi A b) (.forallE A' b')) :
    Matches E I Γ v A A' :=
  let ⟨_, _, _, _, g, _, e, _⟩ := h.pi_parts hE hΓ
  ⟨_, _, g, e⟩

theorem pi_open (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Matches E I Γ v (.pi A b) (.forallE A' b')) (hf : (k, A₀) ∉ b.atoms) :
    Matches E I (Γ.snoc A') (pushVal k A₀ v) (b.inst (.atom k A₀)) b' :=
  let ⟨_, _, _, _, _, g, _, e⟩ := h.pi_parts hE hΓ
  ⟨_, _, (go_open I v hf).trans g, e⟩

end Matches

inductive Opens (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (c : Tree → Tree → Tree) (t : Tree) :
    {m : Nat} → Ctx ζ ℓ n m → Val ζ ℓ m → Tree → Prop
  | nil : Opens E I Γ v c t .nil v t
  | snoc {m : Nat} {Δ : Ctx ζ ℓ n m} {v' : Val ζ ℓ m} {A b : Tree} {A' : Expr ζ ℓ m} (k : Nat) (A₀ : Tree) :
    Opens E I Γ v c t Δ v' (c A b) → Matches E I (Γ ++ Δ) v' A A' → (k, A₀) ∉ b.atoms →
    Opens E I Γ v c t (Δ.snoc A') (pushVal k A₀ v') (b.inst (.atom k A₀))

theorem lam_body_ok {Δ : Ctx ζ ℓ n m} {e : Expr ζ ℓ m} {T : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ Δ.lam e : T) :
    E[Γ ++ Δ] ⊢ ok ∧ ∃ t, E[Γ ++ Δ] ⊢ e : t := by
  induction Δ generalizing T with
  | nil => exact ⟨hΓ, T, h⟩
  | snoc Δ A ih =>
    obtain ⟨h0, _, h1⟩ := ih (e := .lam A e) h
    obtain ⟨t, hA, h2, _⟩ := h1.lam_inv
    exact ⟨h0.snoc hA, t, h2⟩

theorem Opens.pi (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t t' : Tree} {Δ : Ctx ζ ℓ n m} {v' : Val ζ ℓ m}
    (h : Opens E I Γ v .pi t Δ v' t') {T : Expr ζ ℓ m} (hT : Matches E I (Γ ++ Δ) v' t' T) {u}
    (ht : E[Γ] ⊢ Δ.pi T : .sort u) : Matches E I Γ v t (Δ.pi T) := by
  induction h generalizing u with
  | nil => exact hT
  | @snoc m Δ v' A b A' k A₀ h1 h2 h3 ih =>
    obtain ⟨h5, w, h4⟩ := Ctx.pi_isType_inv Δ (e := .forallE A' T) hΓ ht
    exact ih (Matches.pi hE h5 h4 h2 h3 hT) ht

theorem Opens.lam (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t t' : Tree} {Δ : Ctx ζ ℓ n m} {v' : Val ζ ℓ m}
    (h : Opens E I Γ v .lam t Δ v' t') {e : Expr ζ ℓ m} (hT : Matches E I (Γ ++ Δ) v' t' e) {T}
    (ht : E[Γ] ⊢ Δ.lam e : T) : Matches E I Γ v t (Δ.lam e) := by
  induction h with
  | nil => exact hT
  | @snoc m Δ v' A b A' k A₀ h1 h2 h3 ih =>
    obtain ⟨h5, X, h4⟩ := lam_body_ok (Δ := Δ) (e := .lam A' e) hΓ ht
    exact ih (Matches.lam hE h5 h4 h2 h3 hT) ht

end Soulgem
