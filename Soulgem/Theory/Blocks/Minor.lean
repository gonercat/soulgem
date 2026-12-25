module

public import Soulgem.Theory.Blocks.Peel

/-! Minor premises, induction hypotheses and their values. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ n m : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n}

theorem pushVal_self (x : Nat × Tree) (v : Val ζ ℓ n) : pushVal x.1 x.2 v x = some (.var (Fin.last n)) := by
  simp [pushVal]

theorem Pushed.get_at {xs : List (Nat × Tree)} (hn : xs.Nodup) : ∀ {m : Nat} {v' : Val ζ ℓ m}, Pushed v xs v' →
    ∀ i : Fin m, n ≤ i.val → ∃ x, xs[m - 1 - i.val]? = some x ∧ v' x = some (.var i) := by
  induction xs with
  | nil => intro m v' h i hi; cases h; omega
  | cons x xs ih =>
    intro m v' h i
    cases h with
    | @cons _ m v' _ h =>
      refine Fin.lastCases (fun _ => ⟨x, by simp, pushVal_self x v'⟩) (fun i hi => ?_) i
      obtain ⟨y, h1, h2⟩ := ih (List.nodup_cons.mp hn).2 h i hi
      refine ⟨y, by rw [show m + 1 - 1 - i.castSucc.val = (m - 1 - i.val) + 1 by simp; omega]; simpa using h1, ?_⟩
      have hy : y ≠ (x.1, x.2) := by
        rintro rfl
        exact (List.nodup_cons.mp hn).1 (List.mem_of_getElem? h1)
      rw [pushVal, ite_eq_right hy, Val.up, h2, Option.map_some, ← Expr.subst_wk]
      rfl

theorem Pushed.get {xs : List (Nat × Tree)} (hn : xs.Nodup) {k : Nat} {v' : Val ζ ℓ (n + k)} (h : Pushed v xs v') (i : Fin k) :
    ∃ x, xs[k - 1 - i.val]? = some x ∧ v' x = some (.var (i.natAdd n)) := by
  have := h.get_at hn (i.natAdd n) (by simp)
  rwa [show n + k - 1 - (i.natAdd n).val = k - 1 - i.val by simp; omega] at this

def atomsOf (xs : List (Nat × Tree)) : List Tree := (xs.map fun x => Tree.atom x.1 x.2).reverse

theorem Pushed.args {k : Nat} {xs : List (Nat × Tree)} (hn : xs.Nodup) {v' : Val ζ ℓ (n + k)} (h : Pushed v xs v')
    {Δ : Ctx ζ ℓ n (n + k)} (hΔ : E[Γ ++ Δ] ⊢ ok) :
    Matches.Args E I (Γ ++ Δ) v' (atomsOf xs) (Expr.boundVars n k 0) := by
  have hl : xs.length = k := by have := h.length; omega
  refine List.forall₂_iff_get.mpr ⟨by simp [atomsOf, hl], fun i h1 h2 => ?_⟩
  have hi : i < k := by simpa using h2
  obtain ⟨x, h3, h4⟩ := h.get hn ⟨i, hi⟩
  have e : (atomsOf xs).get ⟨i, h1⟩ = .atom x.1 x.2 := by
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp h3
    simp only [atomsOf, List.get_eq_getElem, List.getElem_reverse, List.getElem_map, List.length_map, hl]
    dsimp only at h6
    rw [h6]
  rw [e, List.get_eq_getElem, List.getElem_ofFn]
  exact Matches.var hΔ h4

inductive Hyp (E : Env ζ) (I : Interp ζ ℓ) (c : Tree → Tree → Tree) (G : ι.Cls → List Tree → Tree → Tree)
    (S : Set (Nat × Tree)) : {n : Nat} → Ctx ζ ℓ 0 n → Val ζ ℓ n → Tree → Tree → Form ζ ℓ ι.ar n → Prop
  | recur {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} {x : Tree} (k : ι.Cls) {is : List Tree} {is' : Subst ζ ℓ (ι.ar k) n} :
    Matches.Args E I Γ v is is' → Hyp E I c G S Γ v x (G k is x) (.recur k is')
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} {x A b : Tree} {A' : Expr ζ ℓ n} {φ : Form ζ ℓ ι.ar (n + 1)}
    (y : Nat × Tree) : Matches E I Γ v A A' → y ∉ b.atoms → y ∉ x.atoms → y ∉ S →
    Hyp E I c G S (Γ.snoc A') (pushVal y.1 y.2 v) (.app x (.atom y.1 y.2)) (b.inst (.atom y.1 y.2)) φ →
    Hyp E I c G S Γ v x (c A b) (.pi A' φ)

def onMotive (C : ι.Cls → Tree) (k : ι.Cls) (is : List Tree) (x : Tree) : Tree := .app ((C k).apps is) x

inductive FieldsFit (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Form ζ ℓ ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t} : FieldsFit E Γ t .const
  | recur {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t k is} : FieldsFit E Γ t (.recur k is)
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t A b φ} : E[Γ] ⊢ t ≡ .forallE A b typ → FieldsFit E (Γ.snoc A) b φ → FieldsFit E Γ t (.pi A φ)

theorem HypEq.fits {a : IndArgs ζ ℓ n ι} {t φ₁ φ₂} (h : HypEq (typing E) E Γ a t φ₁ φ₂) :
    ∀ {Γ' : Ctx ζ ℓ 0 n}, E[Γ'] ⊢ ok → (E[Γ'] ⊢ Subst.id ⊣ Γ) → FieldsFit E Γ' t φ₁ := by
  induction h with
  | const => exact fun _ _ => .const
  | recur => exact fun _ _ => .recur
  | @pi n Γ a t A A₁ A₂ b φ₁ φ₂ u v w ht h₁ h₂ hb _ ih =>
    intro Γ' hΓ' hσ
    have ht : E[Γ'] ⊢ t ≡ .forallE A b : .sort w := by simpa using Defeq.substitution hσ ht
    have hs : E[Γ'.snoc A] ⊢ Subst.id ⊣ Γ.snoc A := by
      have := hσ.lift (t := A) ⟨u, Defeq.left h₁⟩
      rwa [Subst.lift_id, Expr.subst_id] at this
    have h₁ : E[Γ'] ⊢ A ≡ A₁ : .sort u := by simpa using Defeq.substitution hσ h₁
    have hs' : E[Γ'.snoc A₁] ⊢ Subst.id ⊣ Γ.snoc A := fun v => h₁.snocConv (hs v)
    have hb : E[Γ'.snoc A] ⊢ b : .sort v := by simpa using Defeq.substitution hs hb
    exact .pi ((TypeEq.ofDefEq ht).trans (.ofDefEq (.forallEDF h₁ hb (h₁.snocConv hb))))
      (ih (hΓ'.snoc ⟨_, h₁.right⟩) hs')

theorem FieldsFit.app {t A : Expr ζ ℓ n} {b} {x : Expr ζ ℓ n} (hΓ : E[Γ.snoc A] ⊢ ok) (h : E[Γ] ⊢ t ≡ .forallE A b typ)
    (hx : E[Γ] ⊢ x : t) : E[Γ.snoc A] ⊢ .app x.wk (.var (Fin.last n)) : b := by
  have hx : E[Γ.snoc A] ⊢ x.wk : .forallE A.wk (b.wkFrom n) := by simpa [Expr.wk] using (h.conv hx).wk A
  have h := hx.app (CtxWF.varLast hΓ)
  rwa [Expr.inst_wkFrom_last] at h

theorem Hyp.type (hE : EnvWF E) {C : ι.Cls → Tree} {S : Set (Nat × Tree)} (hS : ∀ k, (C k).atoms ⊆ S)
    {x H : Tree} {φ : Form ζ ℓ ι.ar n} (h : Hyp E I .pi (onMotive C) S Γ v x H φ) (hΓ : E[Γ] ⊢ ok)
    {C' : ι.Cls → Expr ζ ℓ n} (hC : ∀ k, Matches E I Γ v (C k) (C' k)) {x' t T X : Expr ζ ℓ n}
    (hf : FieldsFit E Γ t φ) (hxt : E[Γ] ⊢ x' : t) (hx : Matches E I Γ v x x') (e : φ.ihType C' x' = some T) (hT : E[Γ] ⊢ T : X) : Matches E I Γ v H T := by
  induction h with
  | recur k his =>
    cases e
    obtain ⟨_, _, hf, _⟩ := hT.app_inv
    exact ((hC k).apps hE hΓ his hf).app hE hΓ hx hT
  | @pi n Γ v x A b A' φ y h1 h2 h3 h4 _ ih =>
    obtain ⟨T, e₁, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨_, _, hA, hb, _⟩ := hT.forallE_ty_inv
    have hΓ' := hΓ.snoc ⟨_, hA⟩
    cases hf with
    | pi ht hf =>
    have hy := FieldsFit.app hΓ' ht hxt
    refine Matches.pi hE hΓ hT h1 h2 (ih hΓ' (fun k => (hC k).wk (fun h => h4 (hS k h)) A') hf hy ?_ e₁ hb)
    exact (hx.wk h3 A').app hE hΓ' (Matches.var hΓ' (pushVal_self y v)) hy

theorem before_subst (F : Eliminator ζ ℓ n ι) (σ : Subst ζ ℓ n m) : (F.subst σ).before = F.before.comp σ := by
  unfold Eliminator.before
  rw [Subst.append_comp, Subst.append_comp]

structure RecArgs (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (rn : ι.Cls → Name)
    (ls : List RawLevel) (bf : List Tree) (F : Eliminator ζ ℓ n ι) : Prop where
  args : Matches.Args E I Γ v bf F.before
  recs : ∃ (ℓ' : Nat) (us₀ : Fin ι.nlevels → Level ℓ') (u : Level ℓ') (us : Param ℓ' → Level ℓ),
    F.args.levels = (fun i => (us₀ i){us}) ∧ F.level = u{us} ∧ (E.get F.args.head).block.RecAllowed u ∧
    ∀ k, I.const (rn k) (ls.map (·.eval I.lv)) = some (F.args.head.recTerm E us₀ u k){us}

def onRec (rn : ι.Cls → Name) (ls : List RawLevel) (bf : List Tree) (k : ι.Cls) (is : List Tree) (x : Tree) : Tree :=
  .app ((Tree.const (rn k) ls).apps (bf ++ is)) x

theorem RecArgs.wk {rn : ι.Cls → Name} {ls : List RawLevel} {bf : List Tree} {F : Eliminator ζ ℓ n ι}
    (h : RecArgs E I Γ v rn ls bf F) {y : Nat × Tree} (hy : ∀ t ∈ bf, y ∉ t.atoms) (X : Expr ζ ℓ n) :
    RecArgs E I (Γ.snoc X) (pushVal y.1 y.2 v) rn ls bf (F.subst Subst.wk) := by
  refine ⟨?_, h.recs⟩
  have := h.args
  rw [before_subst]
  unfold Matches.Args at this ⊢
  refine List.forall₂_iff_get.mpr ⟨by simpa using this.length_eq, fun i h1 h2 => ?_⟩
  have h3 := (this.get h1 (by simpa using h2)).wk (hy _ (List.get_mem _ _)) X
  simpa only [List.get_eq_getElem, List.getElem_ofFn, Subst.comp, Expr.subst_wk] using h3

theorem Hyp.value (hE : EnvWF E) {rn : ι.Cls → Name} {ls : List RawLevel} {bf : List Tree} {S : Set (Nat × Tree)}
    (hS : ∀ t ∈ bf, t.atoms ⊆ S) {x H : Tree} {φ : Form ζ ℓ ι.ar n} (h : Hyp E I .lam (onRec rn ls bf) S Γ v x H φ)
    (hΓ : E[Γ] ⊢ ok) {F : Eliminator ζ ℓ n ι} (hF : RecArgs E I Γ v rn ls bf F) 
    {x' t V Y : Expr ζ ℓ n} (hf : FieldsFit E Γ t φ) (hxt : E[Γ] ⊢ x' : t) (hx : Matches E I Γ v x x')
    (e' : φ.ihTerm (fun σ => (F.subst σ).apply) x' = some V) (hV : E[Γ] ⊢ V : Y) : Matches E I Γ v H V := by
  induction h with
  | recur k his =>
    cases e'
    simp only [Eliminator.subst_id] at hV ⊢
    obtain ⟨_, us₀, u, us, h1, h2, h3, h4⟩ := hF.recs
    exact Matches.recr hE hΓ rfl h1 h2 h3 (h4 k) hF.args his hx hV
  | @pi n Γ v x A b A' φ y h1 h2 h3 h4 _ ih =>
    obtain ⟨V, e₁, rfl⟩ := Option.map_eq_some_iff.mp e'
    obtain ⟨_, hA, hv, _⟩ := hV.lam_inv
    have hΓ' := hΓ.snoc hA
    cases hf with
    | pi ht hf =>
    have hy := FieldsFit.app hΓ' ht hxt
    refine Matches.lam hE hΓ hV h1 h2 (ih hΓ' (hF.wk (fun t ht h => h4 (hS t ht h)) A') hf hy ?_ ?_ hv)
    · exact (hx.wk h3 A').app hE hΓ' (Matches.var hΓ' (pushVal_self y v)) hy
    · simpa only [Eliminator.subst_subst] using e₁

theorem go_apps_inv (I : Interp ζ ℓ) {v : Val ζ ℓ n} : ∀ {as : List Tree} {f : Tree} {e : Expr ζ ℓ n},
    go I v ([]) (f.apps as) = some e → ∃ f' es, go I v ([]) f = some f' ∧ List.Forall₂ (fun a e => go I v ([]) a = some e) as es ∧
      e = appL f' es
  | [], f, e, h => ⟨e, [], h, .nil, rfl⟩
  | a :: as, f, e, h => by
    obtain ⟨f', es, h1, h2, h3⟩ := go_apps_inv I (as := as) (f := .app f a) h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨f₁, h4, a', h5, rfl⟩ := h1
    exact ⟨f₁, a' :: es, h4, .cons h5 h2, h3⟩

theorem Matches.ind_args (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {is : Subst ζ ℓ (ι.nindices s) n} {c : Name} {ls : List RawLevel} {as bs : List Tree}
    (hc : I.const c (ls.map (·.eval I.lv)) = some (a.head.formerTerm E s){a.levels}) (h1 : as.length = ι.nparams)
    (h2 : bs.length = ι.nindices s) (h : Matches E I Γ v ((Tree.const c ls).apps (as ++ bs)) (a.ind s is)) :
    Args E I Γ v as a.params ∧ Args E I Γ v bs is := by
  obtain ⟨T, hT⟩ := h.right
  obtain ⟨e, h3, h4⟩ := h.at_type hE hΓ hT
  obtain ⟨f, es, h5, h6, rfl⟩ := go_apps_inv I h3
  simp only [go, hc, Option.map_some, Option.some.injEq] at h5
  subst h5
  obtain ⟨es₁, es₂, rfl, h7, h8⟩ := forall₂_split h6
  have l1 : es₁.length = ι.nparams := h7.length_eq.symm.trans h1
  have l2 : es₂.length = ι.nindices s := h8.length_eq.symm.trans h2
  rw [appL_append_eq _ es₁ es₂ l1 l2] at h4
  have h9 := Head.former_use hE hΓ a.levels h4.left
  obtain ⟨h10, h11⟩ := Defeq.ind_inj (a₁ := ⟨a.head, a.levels, toFn es₁ l1⟩) (a₂ := a) hE hΓ (h9.symm.trans h4)
  constructor
  · refine List.forall₂_iff_get.mpr ⟨by simp [h1], fun i h12 h13 => ?_⟩
    have := h7.get h12 (by omega)
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨_, _, this, h10.params ⟨i, by omega⟩⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp [h2], fun i h12 h13 => ?_⟩
    have := h8.get h12 (by omega)
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨_, _, this, h11 ⟨i, by omega⟩⟩

inductive Arrows : List Tree → Tree → Tree → Prop
  | nil {r : Tree} : Arrows ([]) r r
  | cons {hs : List Tree} {r h b : Tree} (y : Nat × Tree) : y ∉ b.atoms → b.inst (.atom y.1 y.2) = b → Arrows hs r b →
    Arrows (h :: hs) r (.pi h b)

theorem Arrows.matches (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {hs : List Tree} {r D : Tree} {As : List (Expr ζ ℓ n)}
    {B : Expr ζ ℓ n} (hr : Matches E I Γ v r B) (hB : E[Γ] ⊢ B typ) (h : Arrows hs r D) :
    List.Forall₂ (Matches E I Γ v) hs As → (∀ A ∈ As, E[Γ] ⊢ A typ) →
    Matches E I Γ v D (.arrows As B) ∧ E[Γ] ⊢ .arrows As B typ := by
  induction h generalizing As with
  | nil => intro h _; cases h; exact ⟨hr, hB⟩
  | @cons hs r H b y h1 h2 _ ih =>
    intro h hA
    cases h with
    | @cons _ A _ As h3 h4 =>
      obtain ⟨h5, u, h6⟩ := ih hr h4 fun A h => hA A (List.mem_cons_of_mem _ h)
      obtain ⟨w, h7⟩ := hA A List.mem_cons_self
      have h8 := h6.wk A
      have h9 : E[Γ] ⊢ .forallE A (Expr.arrows As B).wk : .sort (.imax w u) := .forallEDF h7 h8 h8
      exact ⟨h3.pi hE hΓ h9 h1 (by rw [h2]; exact h5.wk h1 A), _, h9⟩

def HypOf (E : Env ζ) (I : Interp ζ ℓ) (c : Tree → Tree → Tree) (G : ι.Cls → List Tree → Tree → Tree)
    (S : Set (Nat × Tree)) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (x : Tree) (H : Option Tree) (φ : Form ζ ℓ ι.ar n) : Prop :=
  match H with
  | none => φ = .const
  | some H => Hyp E I c G S Γ v x H φ

variable {F : Eliminator ζ ℓ n ι} {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
  {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}

theorem Hyp.some {c G S} {x H : Tree} {φ : Form ζ ℓ ι.ar n} (h : Hyp E I c G S Γ v x H φ) :
    (∀ C x', ∃ T, φ.ihType C x' = some T) ∧ ∀ (r : Recs ζ ℓ ι.ar n) x', ∃ e, φ.ihTerm r x' = some e := by
  induction h with
  | recur => exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
  | pi _ _ _ _ _ _ ih =>
    refine ⟨fun C x' => ?_, fun r x' => ?_⟩
    · obtain ⟨T, h⟩ := ih.1 (fun k => (C k).wk) (.app x'.wk (.var (Fin.last _)))
      exact ⟨_, by rw [Form.ihType, h]; rfl⟩
    · obtain ⟨T, h⟩ := ih.2 (fun σ => r (Subst.wk.comp σ)) (.app x'.wk (.var (Fin.last _)))
      exact ⟨_, by rw [Form.ihTerm, h]; rfl⟩

theorem Matches.ihTypes (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hF : MotivesEq E Γ F F)
    (hf : ∀ f, E[Γ] ⊢ fs f : (F.args.grp E g).fieldType E s c fs f) {C : ι.Cls → Tree} {S : Set (Nat × Tree)}
    (hS : ∀ k, (C k).atoms ⊆ S) (hC : ∀ k, Matches E I Γ v (C k) (F.motive k)) {xf : Fin ((ι.sigOf g).nfields s c) → Tree}
    (hx : ∀ f, Matches E I Γ v (xf f) (fs f)) {hs : Fin ((ι.sigOf g).nfields s c) → Option Tree}
    (h : ∀ f, HypOf E I .pi (onMotive C) S Γ v (xf f) (hs f) (F.form E g s c fs f)) :
    List.Forall₂ (Matches E I Γ v) ((List.finRange _).filterMap hs) (F.ihTypes E g s c fs) ∧
      ∀ A ∈ F.ihTypes E g s c fs, E[Γ] ⊢ A typ := by
  refine ⟨OptRel.filterMap (fun f => ?_) _, fun A hA => ?_⟩
  · have h1 := hF.args.hypEq hE hΓ hf f
    have h2 := h1.types hE rfl hF hΓ (hf f)
    have h3 := h f
    unfold HypOf at h3
    split at h3
    · next e => rw [e, h3]; exact .none
    · next H e =>
      rw [e]
      obtain ⟨T, e2⟩ := h3.some.1 F.motive (fs f)
      rw [e2] at h2 ⊢
      cases h2 with
      | some h2 =>
        obtain ⟨_, h2⟩ := h2.left
        exact .some (h3.type hE hS hΓ hC (HypEq.fits h1 hΓ (SubstWF.id hΓ)) (hf f) (hx f) e2 h2)
  · have h1 := hF.ihTypes hE hΓ hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    exact (h1.get hi hi).left

theorem Matches.ihTerms (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hF : EliminatorEq E Γ F F)
    (hf : ∀ f, E[Γ] ⊢ fs f : (F.args.grp E g).fieldType E s c fs f) {rn : ι.Cls → Name} {ls : List RawLevel}
    {bf : List Tree} {S : Set (Nat × Tree)} (hS : ∀ t ∈ bf, t.atoms ⊆ S) (hR : RecArgs E I Γ v rn ls bf F)
    {xf : Fin ((ι.sigOf g).nfields s c) → Tree}
    (hx : ∀ f, Matches E I Γ v (xf f) (fs f)) {hs : Fin ((ι.sigOf g).nfields s c) → Option Tree}
    (h : ∀ f, HypOf E I .lam (onRec rn ls bf) S Γ v (xf f) (hs f) (F.form E g s c fs f)) :
    List.Forall₂ (Matches E I Γ v) ((List.finRange _).filterMap hs) (F.ihTerms E g s c fs) := by
  refine OptRel.filterMap (fun f => ?_) _
  have h1 := hF.args.hypEq hE hΓ hf f
  have h3 := h f
  unfold HypOf at h3
  split at h3
  · next e => rw [e, h3]; exact .none
  · next H e =>
    rw [e]
    obtain ⟨T, e2⟩ := h3.some.2 F.recs (fs f)
    obtain ⟨_, e3, _⟩ | ⟨_, _, _, _, e3, _, h2⟩ := h1.terms hE rfl hF hΓ (hf f)
    · rw [e2] at e3; cases e3
    · rw [e2] at e3
      cases e3
      rw [show (F.form E g s c fs f).ihTerm (fun σ => (F.subst σ).apply) (fs f) = some T from e2]
      exact .some (h3.value hE hS hΓ hR (HypEq.fits h1 hΓ (SubstWF.id hΓ)) (hf f) (hx f) e2 h2.left)

theorem Matches.minorType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hF : MotivesEq E Γ F F) {C : ι.Cls → Tree}
    (hC : ∀ k, Matches E I Γ v (C k) (F.motive k)) {xs : List (Nat × Tree)} (hn : xs.Nodup)
    {v' : Val ζ ℓ (n + (ι.sigOf g).nfields s c)} (hv : Pushed v xs v') {S : Set (Nat × Tree)} (hS : ∀ k, (C k).atoms ⊆ S)
    (hxS : ∀ x ∈ xs, x ∉ S) {D D' : Tree}
    (hD : Opens E I Γ v .pi D ((F.args.grp E g).fieldTele E s c) v' D')
    {J k : Name} {lj lk : List RawLevel} {ps ts : List Tree}
    (hJ : I.const J (lj.map (·.eval I.lv)) = some ((F.args.grp E g).head.formerTerm E s){(F.args.grp E g).levels})
    (hk : I.const k (lk.map (·.eval I.lv)) = some ((F.args.grp E g).head.ctorTerm E s c){(F.args.grp E g).levels})
    (hp : ps.length = (ι.sigOf g).nparams) (ht : ts.length = (ι.sigOf g).nindices s)
    (hR : let a := (F.args.grp E g).subst (Subst.wkN _)
      Matches E I (Γ ++ (F.args.grp E g).fieldTele E s c) v' ((Tree.const J lj).apps (ps ++ ts))
        (a.ind s (a.target E s c (Expr.boundVars _ _ 0))))
    {hs : Fin ((ι.sigOf g).nfields s c) → Option Tree} {xf : Fin ((ι.sigOf g).nfields s c) → Tree}
    (hxf : atomsOf xs = List.ofFn xf)
    (hh : ∀ f, HypOf E I .pi (onMotive C) S (Γ ++ (F.args.grp E g).fieldTele E s c) v' (xf f) (hs f)
      ((F.subst (Subst.wkN _)).form E g s c (Expr.boundVars _ _ 0) f))
    (hA : Arrows ((List.finRange _).filterMap hs) (onMotive C ⟨g, s⟩ ts ((Tree.const k lk).apps (ps ++ atomsOf xs))) D') :
    Matches E I Γ v D (F.minorType E g s c) := by
  have ha := hF.args.grp hE g
  have hΓ' := (ha.fieldTele hE s c).left.appendCtxWF hΓ
  have hG := hF.subst (SubstWF.wkN hΓ ((F.args.grp E g).fieldTele E s c))
  have hf := IndArgsEq.fieldVars hE ha s c hΓ
  rw [IndArgs.grp_subst] at hf hR
  have hargs := hv.args (E := E) (I := I) hn hΓ'
  have hx : ∀ f, Matches E I (Γ ++ (F.args.grp E g).fieldTele E s c) v' (xf f) (Expr.boundVars n _ 0 f) := fun f => by
    unfold Matches.Args at hargs
    rw [hxf] at hargs
    have := hargs.get (i := f.val) (by simp) (by simp)
    simpa using this
  have hC' : ∀ k, Matches E I (Γ ++ (F.args.grp E g).fieldTele E s c) v' (C k) ((F.subst (Subst.wkN _)).motive k) := fun k => by
    have := (hC k).wkN (fun x hx h => hxS x hx (hS k h)) ((F.args.grp E g).fieldTele E s c) hv
    rwa [Expr.wkN_eq_subst] at this
  obtain ⟨h1, h2⟩ := Matches.ihTypes hE hΓ' hG hf hS hC' hx hh
  have h3 := hG.iotaType hE hΓ' hf
  have hg : (F.args.grp E g).head = ((F.args.subst (Subst.wkN ((ι.sigOf g).nfields s c))).grp E g).head := by
    rw [← IndArgs.grp_subst]
  have hl : (F.args.grp E g).levels = ((F.args.subst (Subst.wkN ((ι.sigOf g).nfields s c))).grp E g).levels := by
    rw [← IndArgs.grp_subst]
  obtain ⟨h4, h5⟩ := Matches.ind_args hE hΓ' (by rw [← hg, ← hl]; exact hJ) hp ht hR
  have h6 : Matches E I (Γ ++ (F.args.grp E g).fieldTele E s c) v' (onMotive C ⟨g, s⟩ ts ((Tree.const k lk).apps (ps ++ atomsOf xs)))
      ((F.subst (Subst.wkN _)).iotaType E g s c (Expr.boundVars _ _ 0)) := by
    obtain ⟨_, _, h7, h8, _⟩ := h3.left.app_inv
    refine ((hC' ⟨g, s⟩).apps hE hΓ' h5 h7).app hE hΓ' ?_ h3.left
    exact Matches.ctor hE hΓ' (by rw [← hg, ← hl]; exact hk) h4 hargs h8
  obtain ⟨h7, h8⟩ := hA.matches hE hΓ' h6 ⟨_, h3.left⟩ h1 h2
  obtain ⟨_, h9⟩ := h8
  obtain ⟨_, h10⟩ := Ctx.pi_isType hΓ' h9
  exact hD.pi hE hΓ h7 h10

end Soulgem
