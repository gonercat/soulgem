module

public import Soulgem.Rules.Own

/-! Reductions of recursors, projections and structures, within a budget: from the typed term alone. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx LevelsEquiv Tele vars)
open OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var
open Inj
open TE (Ready)

/-! ### Lists of arguments -/

section
variable {E : Sig} {n : Nat} {Γ : Ctx}

/-- Equal one by one, each at some type. -/
abbrev Eqs (E : Sig) (n : Nat) (Γ : Ctx) : List Term → List Term → Prop := LeanRules.Pts fun a b => ∃ U, J E n Γ a b U

theorem eqs_args {Δ : Tele} : ∀ {σ : Nat → Term} {as bs : List Term}, Args E n Γ σ Δ as bs → Eqs E n Γ as bs := by
  induction Δ with
  | nil => intro σ as bs h; cases as <;> cases bs <;> first | exact .nil | exact h.elim
  | cons A Δ ih => intro σ as bs h; cases as <;> cases bs <;> first | exact h.elim | exact .cons ⟨_, h.1⟩ (ih h.2)

theorem args_split {Δ Δ' : Tele} : ∀ {σ : Nat → Term} {as bs as' bs' : List Term}, as.length = Δ.length → bs.length = Δ.length →
    Args E n Γ σ (Δ ++ Δ') (as ++ as') (bs ++ bs') → Args E n Γ σ Δ as bs ∧ Args E n Γ (pushes σ as) Δ' as' bs' := by
  induction Δ with
  | nil =>
    intro σ as bs as' bs' h h' h1
    obtain rfl := List.length_eq_zero_iff.1 h
    obtain rfl := List.length_eq_zero_iff.1 h'
    exact ⟨trivial, h1⟩
  | cons A Δ ih =>
    intro σ as bs as' bs' h h' h1
    cases as <;> cases bs <;> first | (simp at h; done) | (simp at h'; done) | skip
    have h2 := ih (Nat.succ.inj h) (Nat.succ.inj h') h1.2
    exact ⟨⟨h1.1, h2.1⟩, h2.2⟩

theorem args_get {Δ : Tele} : ∀ {σ : Nat → Term} {as bs : List Term} {j : Nat} {A a b : Term}, Args E n Γ σ Δ as bs → Δ[j]? = some A → as[j]? = some a → bs[j]? = some b →
    J E n Γ a b (A.subst (pushes σ (as.take j))) := by
  induction Δ with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons B Δ ih =>
    intro σ as bs j A a b h hA ha hb
    cases as <;> cases bs <;> first | exact h.elim | skip
    cases j with
    | zero => cases hA; cases ha; cases hb; exact h.1
    | succ j => have := ih h.2 hA ha hb; exact this

variable {Con : TyD → Prop} (R : Ready E Con) (hΓ : CtxOK E n Γ)
include R hΓ

theorem Eqs.symm {as bs : List Term} (h : Eqs E n Γ as bs) : Eqs E n Γ bs as := 
  ⟨h.1.symm, fun i a b ha hb => (h.2 i b a hb ha).imp fun _ => swap R hΓ⟩

/-- Arguments of a telescope may be replaced by equal ones, whatever the type of the equality. -/
theorem args_eqs {Δ : Tele} : ∀ {σ : Nat → Term} {as bs : List Term}, Args E n Γ σ Δ as as → Eqs E n Γ as bs → Args E n Γ σ Δ as bs := by
  induction Δ with
  | nil => intro σ as bs h h'; cases as <;> cases bs <;> first | exact h | cases h'.1
  | cons A Δ ih =>
    intro σ as bs h h'
    cases as <;> cases bs <;> first | exact h.elim | cases h'.1 | exact ⟨at_type R hΓ (h'.2 0 _ _ rfl rfl).choose_spec h.1, ih h.2 h'.tail⟩

/-- A constant that is typed as the head of an application. -/
theorem head_const {c : LeanRules.Const} (hc : c ∈ E.consts) {ls : List Level} {as : List Term} {T : Term} (h : J E n Γ (apps (.const c.name ls) as) (apps (.const c.name ls) as) T) :
    LvOK E n c ls ∧ J E n Γ (.const c.name ls) (.const c.name ls) (c.type.instL ls) := by
  obtain ⟨_, h1⟩ := apps_head R.cl hΓ h
  cases h1.gen R hΓ with
  | const hc' e a b f _ =>
    obtain rfl := R.typed.names _ hc _ hc' e.symm
    obtain ⟨_, t⟩ := R.typed.const _ hc
    exact ⟨⟨a, b, f⟩, .const hc a b b .rfl f ((J.lv (n := n) R.cl R.typed.sig.lev a b b .rfl f (Γ := []) trivial t).anywhere R.cl)⟩

/-- The arguments of a typed constant fit its type. -/
theorem const_args {c : LeanRules.Const} (hc : c ∈ E.consts) {Δ : Tele} {C : Term} (e : c.type = pis Δ C) {ls : List Level} {as : List Term} {T : Term} (hl : as.length = Δ.length)
    (h : J E n Γ (apps (.const c.name ls) as) (apps (.const c.name ls) as) T) :
    LvOK E n c ls ∧ J E n Γ (.const c.name ls) (.const c.name ls) ((pis (Tele.instL Δ ls) (C.instL ls)).subst .var) ∧ Args E n Γ .var (Tele.instL Δ ls) as as := by
  obtain ⟨h1, h2⟩ := head_const R hΓ hc h
  rw [e, pis_instL, ← subst_var (t := pis _ _)] at h2
  exact ⟨h1, h2, R.good.args_of hΓ h2 h (.inl <| by simpa [Tele.instL] using hl)⟩

theorem head_pi {f A C : Term} : ∀ {as : List Term}, J E n Γ (apps f as) (apps f as) (.pi A C) → ∃ A' C', J E n Γ f f (.pi A' C')
  | [], h => ⟨_, _, h⟩
  | a :: as, h => by
    obtain ⟨_, h1⟩ := apps_head (f := .app f a) (as := as) R.cl hΓ h
    obtain ⟨_, _, h2, _⟩ := h1.app_inv R.cl hΓ
    exact ⟨_, _, h2⟩

/-- A constant whose type ends in no function type has all its arguments when it is typed and is no function. -/
theorem arity {c : LeanRules.Const} (hc : c ∈ E.consts) {Δ : Tele} {C : Term} (e : c.type = pis Δ C) {ls : List Level} {as : List Term} {T : Term}
    (h : J E n Γ (apps (.const c.name ls) as) (apps (.const c.name ls) as) T) (hT : ∀ A B X, ¬ J E n Γ T (.pi A B) X)
    (hC : ∀ τ A B X, ¬ J E n Γ ((C.instL ls).subst τ) (.pi A B) X) : as.length = Δ.length := by
  have hE := R.cl
  have ne {f T U A B : Term} (h : J E n Γ f f T) (h' : J E n Γ f f U) (hT : ∀ A B X, ¬ J E n Γ T (.pi A B) X) (e : U = .pi A B) : False := by
    subst e
    obtain ⟨_, p⟩ := (h'.uniq R hΓ h).eq hE hΓ ((h'.regular hE hΓ).1.ty fun _ => Term.noConfusion)
    exact hT _ _ _ (.symmS p)
  rcases Nat.lt_trichotomy as.length Δ.length with hl | hl | hl
  · obtain ⟨-, k, a⟩ := const_args R hΓ hc (Δ := Δ.take as.length) (C := pis (Δ.drop as.length) C) (by rw [← pis_append, List.take_append_drop]; exact e) (by simp; omega) h
    have k := apps_ty hE hΓ k a
    obtain ⟨A, Δ', hd⟩ : ∃ A Δ', Δ.drop as.length = A :: Δ' := by
      cases hd : Δ.drop as.length with
      | nil => have := List.drop_eq_nil_iff.1 hd; omega
      | cons A Δ' => exact ⟨A, Δ', rfl⟩
    rw [hd] at k
    exact (ne h k hT rfl).elim
  · exact hl
  · have h1 := h
    rw [← List.take_append_drop Δ.length as, apps_append] at h1
    obtain ⟨_, h2⟩ := apps_head hE hΓ h1
    obtain ⟨-, k, a⟩ := const_args R hΓ hc e (by simp; omega) h2
    have k := apps_ty hE hΓ k a
    cases hd : as.drop Δ.length with
    | nil => have := List.drop_eq_nil_iff.1 hd; omega
    | cons b bs =>
      rw [hd] at h1
      obtain ⟨_, h3⟩ := apps_head (f := .app _ b) (as := bs) hE hΓ h1
      obtain ⟨_, _, h4, -⟩ := h3.app_inv hE hΓ
      exact (ne k h4 (hC _) rfl).elim

/-- A constructor has all its arguments when it makes an element of a type. -/
theorem ctor_arity {C : CtD} (hT : Con C.T) (hc : C.const ∈ E.consts) {lc ls : List Level} {as bs : List Term} {T : TyD} (hT' : Con T)
    (h : J E n Γ (apps (.const C.name lc) as) (apps (.const C.name lc) as) (apps (.const T.name ls) bs)) : as.length = C.T.params.length + C.fields.length := by
  refine (arity R hΓ hc rfl h (fun _ _ _ => R.inj.tycon_pi hΓ hT') fun τ _ _ _ => ?_).trans List.length_append
  have e : (C.res.instL lc).subst τ = apps (.const C.T.name ((Level.params C.T.univs).map (·.inst lc))) ((vars C.T.params.length C.fields.length ++ C.idx).map fun t => (t.instL lc).subst τ) := by
    rw [CtD.res, instL_apps, subst_apps, List.map_map]; rfl
  rw [e]; exact R.inj.tycon_pi hΓ hT

/-- A type former has all its arguments when it makes a type. -/
theorem former_arity {T : TyD} (hc : T.const ∈ E.consts) {ls : List Level} {as : List Term} {l : Level} (h : J E n Γ (apps (.const T.name ls) as) (apps (.const T.name ls) as) (.sort l)) :
    as.length = T.params.length + T.indices.length :=
  (arity R hΓ hc rfl h (fun _ _ _ h => R.inj.pi_sort hΓ (swap R hΓ h)) fun _ _ _ _ h => R.inj.pi_sort hΓ (swap R hΓ h)).trans List.length_append

/-- The heads and the arguments of two equal types of one former. -/
theorem former_eq {T : TyD} (hT : Con T) {ls ls' : List Level} {as bs : List Term} {x y z : Term} {l : Level} (h : J E n Γ x y (apps (.const T.name ls) as))
    (h' : J E n Γ x z (apps (.const T.name ls') bs)) (ht : J E n Γ (apps (.const T.name ls) as) (apps (.const T.name ls) as) (.sort l)) : LevelsEquiv ls ls' ∧ Eqs E n Γ as bs := by
  obtain ⟨_, e⟩ := (h.uniq R hΓ h').eq R.cl hΓ ⟨_, ht⟩
  have := R.inj.tycon hΓ hT e
  exact ⟨this.1, eqs_args this.2⟩
end

/-! ### Recursors -/

theorem res_levels {C : CtD} {ls : List Level} (h : ls.length = C.T.univs) :
    C.res.instL ls = apps (.const C.T.name ls) (vars C.T.params.length C.fields.length ++ C.idx.map (·.instL ls)) := by
  simp only [CtD.res, instL_apps, instL, params_inst h, List.map_append, vars_instL]

section
variable {E E' E₂ E₃ : Sig} {n : Nat} {Γ : Ctx} {Con : TyD → Prop} (R : Ready E Con) (hΓ : CtxOK E n Γ) {Q : RecD} {r : RuleD}
include R hΓ

/-- A recursor on a constructor, at any levels and parameters of the constructor. -/
theorem iota_step {ls lc : List Level} {v : Nat → Nat} {M₀ : Nat} (h : RuleAt Q r ls v M₀ E' E₂ E₃ E n) (h₂ : E₂.Le E) (hCT : r.C.T = Q.T) (hF : r.F.length = r.C.fields.length) (hD : Q.Ds.length = Q.T.params.length)
    (hT : Con Q.T) (hci : r.cidx.length = Q.idx.length) (hc : r.C.const ∈ E.consts) {Rt : Term} (hrec : (⟨Q.name, Q.univs, pis Q.tele Rt⟩ : LeanRules.Const) ∈ E.consts) (hRt : Rt = Q.res)
    {xs is qs bs : List Term} {m M T : Term} (hx : xs.length = Q.pre.length) (hi : is.length = Q.idx.length) (hb : bs.length = r.C.fields.length)
    (t : J E n Γ (apps (.const Q.name ls) (xs ++ (is ++ [m]))) (apps (.const Q.name ls) (xs ++ (is ++ [m]))) T)
    (hm : J E n Γ m (apps (.const r.C.name lc) (qs ++ bs)) M) :
    Args E n Γ .var (Tele.instL (Q.pre ++ r.F) ls) (xs ++ bs) (xs ++ bs) ∧
    J E n Γ (apps (.const Q.name ls) (xs ++ (is ++ [m]))) ((r.b.instL ls).subst (pushes .var (xs ++ bs))) T := by
  have hE := R.cl
  subst hRt
  have hlen : (xs ++ (is ++ [m])).length = Q.tele.length := by simp [RecD.tele, hx, hi]
  obtain ⟨-, tR, aR⟩ := const_args R hΓ hrec rfl hlen t
  have aR' := aR
  rw [RecD.tele, Tele.instL, List.map_append, List.map_append] at aR'
  obtain ⟨ax, a1⟩ := args_split (by simpa using hx) (by simpa using hx) aR'
  obtain ⟨-, am⟩ := args_split (by simpa using hi) (by simpa using hi) a1
  let Ds := (Q.Ds.map (·.instL ls)).map (·.subst (pushes .var xs))
  have maj (js : List Term) (hj : js.length = Q.idx.length) : (Q.maj.instL ls).subst (pushes (pushes .var xs) js) = apps (.const Q.T.name (Q.lv ls)) (Ds ++ js) := by
    rw [RecD.maj, instL_apps, subst_apps, List.map_append, List.map_append, vars_instL]
    refine congr (congrArg _ rfl) (congr (congrArg _ ?_) ?_)
    · simp only [Ds, List.map_map]
      refine List.map_congr_left fun D _ => ?_
      show ((D.shift _ 0).instL ls).subst _ = _
      rw [instL_shift, shift0_subst]
      refine LeanRules.Term.subst_congr fun i => ?_
      rw [← hj]; exact pushes_add
    · exact vars_last (σ := pushes .var xs) (as := []) (fun i => by rfl) hj
  have m1 : J E n Γ m m (apps (.const Q.T.name (Q.lv ls)) (Ds ++ is)) := by
    have := am.1; rwa [maj is hi] at this
  obtain ⟨_, tm⟩ := ((m1.regular hE hΓ).1).ty fun _ => TE.apps_ne_sort fun _ => Term.noConfusion
  have m2 := at_type R hΓ hm m1
  -- the constructor at its own levels and parameters
  have hqb : (qs ++ bs).length = r.C.tele.length := (ctor_arity R hΓ (hCT ▸ hT) hc hT (self_right R hΓ m2)).trans List.length_append.symm
  have hq : qs.length = Q.T.params.length := by simp [CtD.tele, hCT, hb] at hqb; omega
  have res {vs : List Level} (hv : vs.length = r.C.T.univs) {ps : List Term} (hp : ps.length = r.C.T.params.length) :
      (r.C.res.instL vs).subst (pushes .var (ps ++ bs)) = apps (.const Q.T.name vs) (ps ++ (r.C.idx.map (·.instL vs)).map (·.subst (pushes .var (ps ++ bs)))) := by
    rw [res_levels hv, subst_apps, List.map_append, hCT]
    refine congrArg (fun as => apps _ (as ++ _)) ?_
    exact vars_map (f := fun t : Term => t.subst (pushes .var (ps ++ bs))) (σ := .var) (as := ps) (bs := bs) (fun i => by rfl) (hCT ▸ hp) hb
  obtain ⟨lC, tC, aC⟩ := const_args R hΓ hc rfl hqb (self_right R hΓ m2)
  have k1 := apps_ty hE hΓ tC aC
  rw [res lC.len (hCT ▸ hq)] at k1
  obtain ⟨e1, e2⟩ := former_eq R hΓ hT (swap R hΓ m2) k1 tm
  have hDs : Ds.length = Q.T.params.length := by simp [Ds, hD]
  obtain ⟨e3, -⟩ := e2.split (hDs.trans hq.symm)
  -- the same at the levels and parameters of the recursor
  have g : J E n Γ (.const r.C.name lc) (.const r.C.name (Q.lv ls)) _ := (tC.gen R hΓ).levels R hΓ (e' := .const r.C.name (Q.lv ls)) ⟨rfl, e1.symm⟩ h.lsT.sc
  have k2 := apps_ty hE hΓ g aC
  obtain ⟨-, tC', aC'⟩ := const_args R hΓ hc rfl hqb (self_right R hΓ k2)
  have eb : Eqs E n Γ bs bs := eqs_args (args_split (as := qs) (bs := qs) (Δ := Tele.instL r.C.T.params (Q.lv ls)) (Δ' := Tele.instL r.C.fields (Q.lv ls)) (by simp [Tele.instL, hCT, hq]) (by simp [Tele.instL, hCT, hq])
    (by simpa [CtD.tele, Tele.instL] using aC')).2
  have k3 := apps_ty hE hΓ tC' (args_eqs R hΓ aC' ((Eqs.symm R hΓ e3).append eb))
  have m3 : J E n Γ m (apps (.const r.C.name (Q.lv ls)) (Ds ++ bs)) (apps (.const Q.T.name (Q.lv ls)) (Ds ++ is)) :=
    .trans m2 (.trans (at_type R hΓ k2 (self_right R hΓ m2)) (at_type R hΓ k3 (self_right R hΓ (at_type R hΓ k2 (self_right R hΓ m2)))))
  obtain ⟨-, -, aD⟩ := const_args R hΓ hc rfl (by simp [CtD.tele, hCT, hDs, hb]) (self_right R hΓ m3)
  have aF := (args_split (as := Ds) (bs := Ds) (Δ := Tele.instL r.C.T.params (Q.lv ls)) (Δ' := Tele.instL r.C.fields (Q.lv ls)) (by simp [Tele.instL, hCT, hDs]) (by simp [Tele.instL, hCT, hDs])
    (by simpa [CtD.tele, Tele.instL] using aD)).2
  -- the fields fit the rule
  have hpF := IsTel.append.1 h.tel
  have sx : SubEq E n Γ ((Tele.instL Q.pre ls).reverse) (pushes .var xs) (pushes .var xs) := by
    have := SubEq.pushes (Θ := []) (σ := .var) ⟨hΓ, nofun, nofun, nofun⟩ ax
    simpa using this
  have hF₂ : IsTel E n (Tele.instL Q.pre ls).reverse (Tele.instL r.F ls) := by simpa using hpF.2.mono h₂
  have fit : ∀ j, j ≤ r.F.length → Args E n Γ (pushes .var xs) (Tele.instL (r.F.take j) ls) (bs.take j) (bs.take j) := by
    intro j
    induction j with
    | zero => exact fun _ => trivial
    | succ j ih =>
      intro hj
      have ih := ih (Nat.le_of_succ_le hj)
      have hj' : j < r.C.fields.length := hF ▸ hj
      obtain ⟨A, hA⟩ : ∃ A, r.F[j]? = some A := ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨B, hB⟩ : ∃ B, r.C.fields[j]? = some B := ⟨_, List.getElem?_eq_getElem hj'⟩
      obtain ⟨b, hbj⟩ : ∃ b, bs[j]? = some b := ⟨_, List.getElem?_eq_getElem (hb ▸ hj')⟩
      obtain ⟨hBb, l, h1⟩ := h.fld j A B hA hB
      have hs := SubEq.pushes sx ih
      have h2 := h1.subst hE hs
      have hlj : (bs.take j).length = j := by simp; omega
      have e : ((B.instL (Q.lv ls)).subst (pushes .var ((Q.Ds.map (·.instL ls)).map (·.shift j 0) ++ vars j 0))).subst (pushes (pushes .var xs) (bs.take j)) =
          (B.instL (Q.lv ls)).subst (pushes (pushes .var Ds) (bs.take j)) := by
        rw [subst_subst]
        refine Below.congr (below_instL.2 hBb) fun i hi => ?_
        refine Eq.trans (congrFun (pushes_map (as := (Q.Ds.map (·.instL ls)).map (·.shift j 0) ++ vars j 0)
          (f := fun t : Term => t.subst (pushes (pushes .var xs) (bs.take j))) (σ := .var)) i) ?_
        rw [List.map_append, List.map_map, vars_last (σ := pushes .var xs) (as := []) (fun i => by rfl) hlj,
          show (Q.Ds.map (·.instL ls)).map ((·.subst (pushes (pushes .var xs) (bs.take j))) ∘ (·.shift j 0)) = Ds from ?_,
          show pushes (pushes .var Ds) (bs.take j) i = pushes .var (Ds ++ bs.take j) i by rw [pushes_append]]
        · refine pushes_base ?_
          rw [List.length_append, hDs, hlj, ← hCT]; exact hi
        · refine List.map_congr_left fun D _ => ?_
          show (D.shift j 0).subst _ = _
          rw [shift0_subst]
          refine LeanRules.Term.subst_congr fun i => ?_
          have := pushes_add (as := bs.take j) (σ := pushes .var xs) (i := i)
          rwa [hlj] at this
      rw [e] at h2
      have h3 : J E n Γ b b ((B.instL (Q.lv ls)).subst (pushes (pushes .var Ds) (bs.take j))) := args_get aF (A := B.instL (Q.lv ls)) (by simp [Tele.instL, hB]) hbj hbj
      rw [List.take_add_one, List.take_add_one, hA, hbj, Tele.instL, List.map_append]
      exact ih.append ⟨h3.conv (.symmS h2), trivial⟩
  have hbF := fit _ (Nat.le_refl _)
  rw [List.take_length, List.take_of_length_le (by omega)] at hbF
  have sσ := SubEq.pushes sx hbF
  rw [← pushes_append] at sσ
  -- the equation
  have q1 := h.eqn.subst hE sσ
  rw [subst_apps] at q1
  let js := (r.cidx.map (·.instL ls)).map (·.subst (pushes .var (xs ++ bs)))
  have ea : (r.rargsL Q ls).map (·.subst (pushes .var (xs ++ bs))) = xs ++ (js ++ [apps (.const r.C.name (Q.lv ls)) (Ds ++ bs)]) := by
    rw [RuleD.rargsL, List.map_append, List.map_append, List.map_cons, List.map_nil, subst_apps, RuleD.cargsL, List.map_append]
    refine congr (congrArg _ (vars_map (f := fun t : Term => t.subst (pushes .var (xs ++ bs))) (σ := .var) (as := xs) (bs := bs) (fun i => by rfl) hx (hb.trans hF.symm))) (congrArg (js ++ [·]) (congr (congrArg _ rfl) (congr (congrArg _ ?_) ?_)))
    · simp only [Ds, List.map_map]
      refine List.map_congr_left fun D _ => ?_
      show ((D.instL ls).shift _ 0).subst _ = _
      rw [shift0_subst]
      refine LeanRules.Term.subst_congr fun i => ?_
      rw [pushes_append, hF, ← hb]; exact pushes_add
    · exact vars_last (σ := .var) (as := xs) (fun i => by rfl) (hb.trans hF.symm)
  rw [ea] at q1
  have hjs : js.length = Q.idx.length := by simp [js, hci]
  have hlen' : (xs ++ (js ++ [apps (.const r.C.name (Q.lv ls)) (Ds ++ bs)])).length = Q.tele.length := by simp [RecD.tele, hx, hjs]
  obtain ⟨-, -, aL⟩ := const_args R hΓ hrec rfl hlen' (self_left R hΓ q1)
  rw [RecD.tele, Tele.instL, List.map_append, List.map_append] at aL
  obtain ⟨-, b1⟩ := args_split (by simpa using hx) (by simpa using hx) aL
  obtain ⟨-, bm⟩ := args_split (by simpa using hjs) (by simpa using hjs) b1
  have k4 := bm.1
  rw [maj js hjs] at k4
  obtain ⟨-, e4⟩ := former_eq R hΓ hT (swap R hΓ m3) k4 tm
  have e5 := (e4.split rfl).2
  have k5 := apps_ty hE hΓ tR (args_eqs R hΓ aR ((eqs_args ax).append (e5.append (.cons ⟨_, m3⟩ .nil))))
  have k6 := at_type R hΓ k5 t
  refine ⟨?_, .trans k6 (at_type R hΓ q1 (self_right R hΓ k6))⟩
  rw [Tele.instL, List.map_append]
  exact ax.append hbF
end

/-! ### Constructors, projections, eta -/

section
variable {E E' : Sig} {n : Nat} {Γ : Ctx} {Con : TyD → Prop} (R : Ready E Con) (hΓ : CtxOK E n Γ) {C : CtD}
include R hΓ

/-- A projection of a constructor is its field, at any type. -/
theorem proj_step (h : CtIn E E' C) (hE' : E'.Le E) {Fs : Tele} (hF : C.T.fields = some Fs) {j : Nat} {ls : List Level} {ps bs : List Term} {b T : Term} (hp : ps.length = C.T.params.length)
    (hb : bs.length = C.fields.length) (hj : bs[j]? = some b) (t : J E n Γ (.proj C.T.name j (apps (.const C.name ls) (ps ++ bs))) (.proj C.T.name j (apps (.const C.name ls) (ps ++ bs))) T) :
    J E n Γ (.proj C.T.name j (apps (.const C.name ls) (ps ++ bs))) b T := by
  have hE := R.cl
  obtain ⟨E₀, -, hle, -, -, hC⟩ := h.ex
  have hle := hle.trans hE'
  have hFs := (hC.fields Fs hF).1
  have hj' : j < C.fields.length := hb ▸ (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨A, hA⟩ : ∃ A, Fs[j]? = some A := ⟨_, List.getElem?_eq_getElem (hFs ▸ hj')⟩
  obtain ⟨_, ti⟩ : ∃ X, J E n Γ (apps (.const C.name ls) (ps ++ bs)) (apps (.const C.name ls) (ps ++ bs)) X := by
    cases t.gen R hΓ with | proj _ _ _ _ _ _ _ h _ | projP _ _ _ _ _ _ h _ _ => exact ⟨_, h⟩
  have hlen : (ps ++ bs).length = C.tele.length := by simp [CtD.tele, hp, hb]
  obtain ⟨l, -, a⟩ := const_args R hΓ (c := Parts.ctC C) (hE'.consts _ h.mem) rfl hlen ti
  have hx : CtxOK (E.at (E.H.c C.name)) C.T.univs C.tele.reverse := by
    have := (hC.tel.mono (hle.at (Nat.le_of_eq (congrArg (fun H : Hts => H.c C.name) hle.ht)))).ctx (Γ := []) trivial
    rwa [List.append_nil] at this
  have q := J.lv (n := n) hE R.typed.sig.lev l.len l.sc l.sc .rfl l.fit hx (h.prj Fs j A hF hA)
  have s := SubEq.pushes (Θ := []) (σ := .var) ⟨hΓ, nofun, nofun, nofun⟩ a
  rw [List.append_nil] at s
  rw [List.map_reverse] at q
  have q := q.subst hE s
  have e1 : ((Term.proj C.T.name j (apps (.const C.name (Level.params C.T.univs)) (vars C.tele.length 0))).instL ls).subst (pushes .var (ps ++ bs)) = .proj C.T.name j (apps (.const C.name ls) (ps ++ bs)) := by
    show Term.proj _ _ (((apps _ _).instL ls).subst _) = _
    rw [instL_apps, vars_instL, subst_apps, ← hlen, vars_pushes]
    exact congrArg (fun us => Term.proj C.T.name j (apps (.const C.name us) (ps ++ bs))) (params_inst l.len)
  have e2 : ((Term.var (Fs.length - 1 - j)).instL ls).subst (pushes .var (ps ++ bs)) = b := by
    show pushes _ _ _ = _
    rw [pushes_append, ← hFs, ← hb]; exact pushes_at hj
  rw [e1, e2] at q
  exact at_type R hΓ q t

/-- The type of a constructor at the parameters of a typed type. -/
theorem ctor_elem (hc : C.const ∈ E.consts) (hT : C.T.const ∈ E.consts) {ls : List Level} {as : List Term} {T : Term} (hl : as.length = C.T.tele.length) (hf : LvOK E n C.const ls)
    (t : J E n Γ (apps (.const C.T.name ls) as) (apps (.const C.T.name ls) as) T) :
    ∃ A, In E n Γ (apps (.const C.name ls) (as.take C.T.params.length)) A := by
  have hE := R.cl
  obtain ⟨-, -, a⟩ := const_args R hΓ (c := C.T.const) hT rfl hl t
  have hl' : (as.take C.T.params.length).length = C.T.params.length := by rw [List.length_take, hl]; simp [TyD.tele]
  rw [TyD.tele, Tele.instL, List.map_append, ← List.take_append_drop C.T.params.length as] at a
  have a1 := (args_split (by simpa using hl') (by simpa using hl') a).1
  obtain ⟨_, h⟩ := R.typed.const _ hc
  have h1 := (J.lv (n := n) hE R.typed.sig.lev hf.len hf.sc hf.sc .rfl hf.fit (Γ := []) trivial h).anywhere hE (Γ := Γ)
  have h2 : J E n Γ (.const C.name ls) (.const C.name ls) (C.const.type.instL ls) := .const hc hf.len hf.sc hf.sc .rfl hf.fit h1
  have e : C.const.type.instL ls = (pis (C.T.params.map (·.instL ls)) ((pis C.fields C.res).instL ls)).subst .var := by
    rw [subst_var, ← pis_instL]; exact congrArg (Term.instL ls) List.foldr_append
  rw [e] at h2
  have h3 := apps_ty hE hΓ h2 a1
  refine ⟨_, h3, (h3.regular hE hΓ).1.ty fun l => ?_⟩
  rw [pis_instL, TE.pis_subst, res_levels hf.len, subst_apps]
  cases C.fields with
  | nil => exact TE.apps_ne_sort (fun _ => Term.noConfusion)
  | cons => exact Term.noConfusion
end

/-! ### Blocks and quotients of an environment -/

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env} (hS : TE.Steps H V) (hT : TE.TypedEnv H V)

/-- A declaration, with the environment before it. -/
theorem decl_at (hS : TE.Steps H V) {d : LeanRules.Decl} (hd : d ∈ V) : ∃ E, TE.Steps H (d :: E) ∧ (∀ M, (TE.sg H M (d :: E)).Le (TE.sg H M V)) ∧ ∀ d' ∈ d :: E, d' ∈ V := by
  induction hS with
  | nil => cases hd
  | @cons E d' h h1 h2 h3 ih =>
    cases hd with
    | head => exact ⟨E, .cons h h1 h2 h3, fun M => .refl, fun _ h => h⟩
    | tail _ hd => exact let ⟨E', a, b, c⟩ := ih hd; ⟨E', a, fun M => (b M).trans TE.le_cons, fun x hx => .tail _ (c x hx)⟩

variable {M n : Nat} {Γ : Ctx}
include hS hT

theorem ctor_in {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own) {c : LeanRules.Ctor} (hc : c ∈ f.ctors) : CtIn (TE.sg H M V) (TE.sg H M V) (ctD H B f c) :=
  ctIn (hT.at M) rfl hS .refl ⟨B, hB, f, hf, c, hc, rfl⟩

variable (hΓ : CtxOK (TE.sg H M V) n Γ)
include hΓ

/-- A recursor of a block on constructor `q`, which has any levels and parameters: the arguments fit the rule. -/
theorem block_iota {B : LeanRules.Block} (hB : .induct B ∈ V) {q j : Nat} {f : LeanRules.Family} {c : LeanRules.Ctor} (hq : B.allCtors[q]? = some (j, f, c)) {ls lc : List Level}
    {xs is qs bs : List Term} {m M' T : Term} (hx : xs.length = B.recPrefix.length) (hj : is.length = f.indices.length) (hb' : bs.length = c.fields.length)
    (t : J (TE.sg H M V) n Γ (apps (.const (B.recName j) ls) (xs ++ (is ++ [m]))) (apps (.const (B.recName j) ls) (xs ++ (is ++ [m]))) T)
    (hm : J (TE.sg H M V) n Γ m (apps (.const c.name lc) (qs ++ bs)) M') :
    Args (TE.sg H M V) n Γ .var (Tele.instL (Tele.instL (B.recPrefix ++ TE.fldT B c) (TE.mL B)) ls) (xs ++ bs) (xs ++ bs) ∧
    J (TE.sg H M V) n Γ (apps (.const (B.recName j) ls) (xs ++ (is ++ [m]))) ((((TE.rhsT B q c).instL (TE.mL B)).instL ls).subst (pushes .var (xs ++ bs))) T := by
  have R := ready (M := M) hS hT
  have hΩ := hT.at M
  obtain ⟨E, hE, hle, hsub⟩ := decl_at hS hB
  obtain ⟨t₀, Con, hb⟩ := hE.blk
  obtain ⟨hf, hc⟩ := TE.allCtors_mem (List.mem_of_getElem? hq)
  obtain ⟨vs, As, B₀, g, h⟩ := TE.host hb (List.mem_of_getElem? hf)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  have h3 := List.getElem?_eq_getElem (l := g.ctors) (h.clen ▸ (List.getElem?_eq_some_iff.1 hi).1)
  generalize g.ctors[i]'_ = c₀ at h3
  have hB₀ : .induct B₀ ∈ V := by
    rcases h.own with ⟨-, rfl, -⟩ | ⟨-, h⟩
    · exact hB
    · exact hsub _ (.tail _ h)
  have hci := ctor_in (M := M) hS hT hB₀ h.mem (List.mem_of_getElem? h3)
  obtain ⟨E₀, o1, o2, o3, -, hC⟩ := hci.ex
  have hr : ruleD H B B₀ g q c c₀ ∈ (recD H B j f vs As B₀ g).rules := (rules_mem hb hf h).2 ⟨q, i, c, c₀, hq, hi, h3, rfl⟩
  let S := Sys.all (typedSig (M := M) hS hT) n
  have hR := recOK hb hf h hΩ (hle M) (S := S) (v := fun _ => 1)
  have hK := ruleOK hb hf h hΩ (hle M) (M' := M) (v := fun _ => 1) hr
  have hn : c₀.name = c.name := ((h.ctor i c c₀ hi h3).1).symm
  have hl : c₀.fields.length = c.fields.length := by
    have := (h.ctor i c c₀ hi h3).2.length
    simpa [TE.types_length, TE.telS_length] using this.symm
  have hrec : (⟨B.recName j, B.recUnivs, pis (recD H B j f vs As B₀ g).tele (recD H B j f vs As B₀ g).res⟩ : LeanRules.Const) ∈ (TE.sg H M V).consts := by
    rw [recD_tele h]
    have := TE.recConst_eq hf
    rw [TE.recTy_eq, TE.mL_first, pis_instL] at this
    exact (hle M).consts _ (List.mem_append_left _ (List.mem_append_right _ this))
  have l := (head_const R hΓ hrec t).1
  have w₂ : SigOK (TE.E₂ (TE.sg H M E) B) := (data₂ hb).ok.at (M := M)
  have w₃ : SigOK (TE.E₃ (TE.sg H M E) B) := (wfE₃ hb).at (M := M)
  have l₂ := (le₂ hb).trans (hle M)
  have l₃ : (TE.E₃ (TE.sg H M E) B).Le (TE.sg H M V) := ((TE.le_addPj.trans TE.le_addEq).trans (TE.same_F hb.bj).1).trans (hle M)
  have hA := hK.at hR hC o1 w₂ w₃ hΩ TE.le_axs l₃ (closed_all (typedSig hS hT)) o2.ht o3.symm (ls := ls) ⟨l.len, l.sc, l.fit⟩
  rw [← hn] at hm
  have := iota_step R hΓ hA l₂ rfl hK.len hK.Dlen (.inl ⟨B₀, hB₀, g, h.mem, rfl⟩) hK.clen hci.mem hrec rfl (xs := xs) (is := is) (qs := qs) (bs := bs) (by simpa [recD] using hx)
    (by simpa [recD, TE.idxT, TE.telS_length] using hj) (by simpa [ruleD, ctD, TE.types_length, hl] using hb') t hm
  refine ⟨?_, this.2⟩
  have := this.1
  rw [Tele.instL, Tele.instL, List.map_append, List.map_append]
  rw [Tele.instL, List.map_append] at this
  exact this

/-- `Quot.lift` on `Quot.mk`. -/
theorem quot_iota {o : Bool} (hQ : .quot o ∈ V) {ls lc : List Level} {α r β f s m α' r' a M' T : Term}
    (t : J (TE.sg H M V) n Γ (apps (.const `Quot.lift ls) [α, r, β, f, s, m]) (apps (.const `Quot.lift ls) [α, r, β, f, s, m]) T)
    (hm : J (TE.sg H M V) n Γ m (apps (.const `Quot.mk lc) [α', r', a]) M') : J (TE.sg H M V) n Γ (apps (.const `Quot.lift ls) [α, r, β, f, s, m]) (.app f a) T := by
  have R := ready (M := M) hS hT
  have hΩ := hT.at M
  obtain ⟨E, hE, hle, hsub⟩ := decl_at hS hQ
  cases hE with | cons h h1 h2 h3 =>
  obtain ⟨h4, h5, h6⟩ := h2
  have q := Q.hq_of h5 h6
  have k := TE.quot_known h1 h4 M
  have nw := TE.quot_new (H := H) (M := M) h3
  have hle' := (Q.sD_same.2.trans (hle M))
  let S := Sys.all (typedSig (M := M) hS hT) n
  have hR := Q.liftOK (E₁ := TE.sg H M V) (S := S) (v := fun _ => 1) q k nw
  have hK := Q.ruleOK (M := M) (v := fun _ => 1) q k nw hΩ hle'
  have lBC : (Q.sB o (TE.sg H M E)).Le (Q.sC o (TE.sg H M E)) := Sig.le_add
  have lC := Sig.le_addEqns.trans hle'
  have hc {c : LeanRules.Const} (h : c ∈ [Q.ck o 0, Q.ck o 1] ++ [Q.ck o 2, Q.ck o 3]) : c ∈ (TE.sg H M V).consts := (hle M).consts _ (List.mem_append_left _ (show c ∈ LeanRules.Quot.consts o from Q.consts_eq ▸ h))
  have hrec : (⟨`Quot.lift, 2, pis (Q.liftR o (qk H)).tele (Q.liftR o (qk H)).res⟩ : LeanRules.Const) ∈ (TE.sg H M V).consts := hc (.tail _ (.tail _ (.head _)))
  have l := (head_const R hΓ hrec t).1
  have hA := hK.at (hR fun _ => Nat.one_pos) (Q.ctOK q k nw) (Q.kA q k nw).sig (Q.kB q k nw).sig (Q.kC q k nw).sig hΩ lBC lC (closed_all (typedSig hS hT)) rfl rfl (ls := ls) ⟨l.len, l.sc, l.fit⟩
  exact (iota_step R hΓ hA (lBC.trans lC) rfl rfl rfl (.inr ⟨o, hQ, rfl⟩) rfl (hc (.tail _ (.head _))) hrec rfl (xs := [α, r, β, f, s]) (is := []) (qs := [α', r']) (bs := [a]) rfl rfl rfl t hm).2
end

/-! ### Structures -/

section
variable {E : Sig} {n : Nat} {Γ : Ctx} {Con : TyD → Prop} (R : Ready E Con) (hΓ : CtxOK E n Γ)

theorem lams_inj {Θ Θ' : Tele} {l l' : Term} (h : lams Θ l = lams Θ' l') (h1 : ∀ A b, l ≠ .lam A b) (h2 : ∀ A b, l' ≠ .lam A b) : Θ = Θ' ∧ l = l' := by
  induction Θ generalizing Θ' with
  | nil => cases Θ' with
    | nil => exact ⟨rfl, h⟩
    | cons A Θ' => exact (h1 _ _ h).elim
  | cons A Θ ih => cases Θ' with
    | nil => exact (h2 _ _ h.symm).elim
    | cons A' Θ' =>
      have h : Term.lam A (lams Θ l) = .lam A' (lams Θ' l') := h
      injection h with e1 e2
      have := ih e2
      exact ⟨by rw [e1, this.1], this.2⟩

theorem lams_same {Θ : Tele} {l l' : Term} (h : lams Θ l = lams Θ l') : l = l' := by
  induction Θ with
  | nil => exact h
  | cons A Θ ih => exact ih (Term.lam.inj h).2

theorem apps_ne_lam {c : Lean.Name} {ls : List Level} {as : List Term} : ∀ A b, apps (.const c ls) as ≠ .lam A b := by
  intro A b
  rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
  · exact Term.noConfusion
  · rw [List.concat_eq_append, show apps (.const c ls) (as ++ [a]) = .app (apps (.const c ls) as) a by simp [apps]]; exact Term.noConfusion

theorem shape_ne_lam {cs : List LeanRules.Const} {l : Term} (h : TE.Shape cs l) : ∀ A b, l ≠ .lam A b := by
  cases h with
  | var _ e | proj _ _ _ e => rw [e]; exact fun _ _ => Term.noConfusion
  | const _ _ _ _ _ _ e => rw [e]; exact apps_ne_lam

include R hΓ

/-- An equation of the environment at arguments that fit its binders, and what equals its right side there. -/
theorem eqn_step {q : LeanRules.Eqn} (hq : q ∈ E.eqns) {k : Nat} (hk : E.H.q q k) (ht : TE.EqnTele (E.at k) q) {Θ : Tele} {l r : Term} (e : q.lhs = lams Θ l) (e' : q.rhs = lams Θ r) (hl : ∀ A b, l ≠ .lam A b)
    {ls : List Level} (h1 : ls.length = q.univs) (h2 : ∀ l ∈ ls, l.Scoped n) (hf : Fits k E.M ls) {as : List Term} (a : Args E n Γ .var (Tele.instL Θ ls) as as) :
    ∃ U, J E n Γ ((l.instL ls).subst (pushes .var as)) ((r.instL ls).subst (pushes .var as)) U ∧
      ∀ {f X : Term}, J E n Γ f (q.rhs.instL ls) X → J E n Γ (apps f as) ((r.instL ls).subst (pushes .var as)) U := by
  have hE := R.cl
  obtain ⟨Θ', l', r', T, h⟩ := ht
  obtain ⟨rfl, rfl⟩ := lams_inj (h.lhs.symm.trans e) (shape_ne_lam h.shape) hl
  obtain rfl := lams_same (h.rhs.symm.trans e')
  have hx : CtxOK (E.at k) q.univs Θ'.reverse := by
    have := h.tele.ctx (Γ := []) trivial
    rwa [List.append_nil] at this
  have L := R.typed.sig.lev
  obtain ⟨u, hT⟩ := h.ty
  have c1 := J.lv (n := n) hE L h1 h2 h2 .rfl hf hx hT
  have c2 := J.lv (n := n) hE L h1 h2 h2 .rfl hf hx h.left
  have c3 := J.lv (n := n) hE L h1 h2 h2 .rfl hf hx h.right
  rw [List.map_reverse] at c1 c2 c3
  have tl : IsTel E n [] (Tele.instL Θ' ls) := (h.tele.instL hE L h1 h2 h2 .rfl hf .nil).1.tel
  have e1 : J E n [] (lams (Tele.instL Θ' ls) (l'.instL ls)) (lams (Tele.instL Θ' ls) (r'.instL ls)) (pis (Tele.instL Θ' ls) (T.instL ls)) := by
    have b1 := lams_ty (Γ := []) tl ⟨_, by rw [List.append_nil]; exact c1⟩ (by rw [List.append_nil]; exact c2)
    have b2 := lams_ty (Γ := []) tl ⟨_, by rw [List.append_nil]; exact c1⟩ (by rw [List.append_nil]; exact c3)
    have := J.eqn (Γ := []) hq h1 h2 ⟨k, hk, hf⟩ (A := pis (Tele.instL Θ' ls) (T.instL ls)) (by rw [h.lhs, lams_instL]; exact b1) (by rw [h.rhs, lams_instL]; exact b2)
    rwa [h.lhs, h.rhs, lams_instL, lams_instL] at this
  have e2 := e1.anywhere hE (Γ := Γ)
  rw [← subst_var (t := pis _ _)] at e2
  have e3 := apps_ty hE hΓ e2 a
  have s : SubEq E n Γ [] .var .var := ⟨hΓ, nofun, nofun, nofun⟩
  have b1 := lams_beta hE s tl ⟨_, by rw [List.append_nil]; exact c1⟩ (by rw [List.append_nil]; exact c2) a
  have b2 := lams_beta hE s tl ⟨_, by rw [List.append_nil]; exact c1⟩ (by rw [List.append_nil]; exact c3) a
  rw [subst_var] at b1 b2
  refine ⟨_, .trans (swap R hΓ b1) (.trans e3 b2), fun {f X} h' => .trans (apps_ty hE hΓ ?_ a) b2⟩
  rw [h.rhs, lams_instL] at h'
  exact at_type' R hΓ h' (self_right R hΓ e2)

/-- The parameters of a structure and an element of it. -/
theorem struct_args {T : TyD} (hT : T.const ∈ E.consts) (hi : T.indices = []) {ls : List Level} {ps : List Term} (hp : ps.length = T.params.length) {x : Term} (hx : J E n Γ x x (apps (.const T.name ls) ps)) :
    LvOK E n T.const ls ∧ Args E n Γ .var (Tele.instL (T.params ++ [T.over (Level.params T.univs)]) ls) (ps ++ [x]) (ps ++ [x]) := by
  obtain ⟨_, t⟩ := (hx.regular R.cl hΓ).1.ty (fun _ => TE.apps_ne_sort fun _ => Term.noConfusion)
  obtain ⟨l, -, a⟩ := const_args R hΓ (c := T.const) hT rfl (by simp [TyD.tele, hi, hp]) t
  rw [TyD.tele, hi, List.append_nil] at a
  have o : ((T.over (Level.params T.univs)).instL ls).subst (pushes .var ps) = apps (.const T.name ls) ps := by
    rw [over_instL l.len, TyD.over, subst_apps, ← hp, vars_pushes]; rfl
  refine ⟨l, ?_⟩
  rw [Tele.instL, List.map_append]
  exact a.append ⟨by rw [o]; exact hx, trivial⟩

/-- Eta: an element of a structure is its constructor at its projections. -/
theorem eta_step {C : CtD} (hq : C.etaEqn ∈ E.eqns) {k : Nat} (hk : E.H.q C.etaEqn k) (ht : TE.EqnTele (E.at k) C.etaEqn) (hT : C.T.const ∈ E.consts) (hi : C.T.indices = [])
    {ls : List Level} (hf : Fits k E.M ls) {ps : List Term} (hp : ps.length = C.T.params.length) {x : Term} (hx : J E n Γ x x (apps (.const C.T.name ls) ps)) :
    J E n Γ x (apps (.const C.name ls) (ps ++ prjs C.T.name x C.fields.length)) (apps (.const C.T.name ls) ps) := by
  obtain ⟨l, a'⟩ := struct_args R hΓ hT hi hp hx
  obtain ⟨U, h, -⟩ := eqn_step R hΓ hq hk ht (l := .var 0) (r := C.etaR) rfl rfl (fun _ _ => Term.noConfusion) l.len l.sc hf a'
  have e0 : ((Term.var 0).instL ls).subst (pushes .var (ps ++ [x])) = x := by
    show pushes _ _ 0 = _
    rw [pushes_append]; rfl
  have e1 : (C.etaR.instL ls).subst (pushes .var (ps ++ [x])) = apps (.const C.name ls) (ps ++ prjs C.T.name x C.fields.length) := by
    rw [CtD.etaR, instL_apps, subst_apps, List.map_append, List.map_append, vars_instL]
    refine congr (congrArg _ (congrArg (Term.const C.name) (params_inst l.len))) (congr (congrArg _ ?_) ?_)
    · exact vars_map (f := fun t : Term => t.subst (pushes .var (ps ++ [x]))) (σ := .var) (as := ps) (bs := [x]) (fun i => by rfl) hp rfl
    · simp only [prjs, List.map_map]
      exact List.map_congr_left fun j _ => congrArg (Term.proj _ _) e0
  rw [e0, e1] at h
  exact at_type R hΓ h hx

/-- The constructor at the first projections of `u`, and the next projection. -/
theorem next_field {C : CtD} {ls : List Level} {ps : List Term} (hp : ps.length = C.T.params.length) {m : Nat} {B : Term} (hB : C.fields[m]? = some B) {u : Term}
    (t : J E n Γ (.const C.name ls) (.const C.name ls) ((pis (Tele.instL C.tele ls) (C.res.instL ls)).subst .var))
    (a : Args E n Γ .var (Tele.instL C.tele ls) (ps ++ prjs C.T.name u C.fields.length) (ps ++ prjs C.T.name u C.fields.length)) :
    ∃ T₁, J E n Γ (apps (.const C.name ls) (ps ++ prjs C.T.name u m)) (apps (.const C.name ls) (ps ++ prjs C.T.name u m))
      (.pi ((B.instL ls).subst (pushes .var (ps ++ prjs C.T.name u m))) T₁) ∧
    Args E n Γ .var (Tele.instL (C.T.params ++ C.fields.take m) ls) (ps ++ prjs C.T.name u m) (ps ++ prjs C.T.name u m) ∧
    J E n Γ (.proj C.T.name m u) (.proj C.T.name m u) ((B.instL ls).subst (pushes .var (ps ++ prjs C.T.name u m))) := by
  have hm : m < C.fields.length := (List.getElem?_eq_some_iff.1 hB).1
  have eF : C.fields = C.fields.take m ++ B :: C.fields.drop (m + 1) := by
    rw [List.getElem?_eq_getElem hm] at hB; cases hB
    exact (List.take_append_drop m _).symm.trans (congrArg _ (List.drop_eq_getElem_cons hm))
  have eC (u : Term) : prjs C.T.name u C.fields.length = prjs C.T.name u m ++ (prjs C.T.name u C.fields.length).drop m := by
    rw [← prjs_take (nm := C.T.name) (u := u) (Nat.le_of_succ_le hm), List.take_append_drop]
  have eT : Tele.instL C.tele ls = Tele.instL (C.T.params ++ C.fields.take m) ls ++ (B.instL ls :: Tele.instL (C.fields.drop (m + 1)) ls) := by
    rw [CtD.tele]
    conv => lhs; rw [eF]
    simp [Tele.instL]
  have lm : (ps ++ prjs C.T.name u m).length = (Tele.instL (C.T.params ++ C.fields.take m) ls).length := by simp [prjs, Tele.instL, hp]; omega
  have a0 := a
  rw [eT, eC, ← List.append_assoc] at a
  obtain ⟨a1, -⟩ := args_split lm lm a
  rw [eT, show pis (Tele.instL (C.T.params ++ C.fields.take m) ls ++ (B.instL ls :: Tele.instL (C.fields.drop (m + 1)) ls)) (C.res.instL ls) =
    pis (Tele.instL (C.T.params ++ C.fields.take m) ls) (.pi (B.instL ls) (pis (Tele.instL (C.fields.drop (m + 1)) ls) (C.res.instL ls))) from List.foldr_append] at t
  refine ⟨_, apps_ty R.cl hΓ t a1, a1, ?_⟩
  have g := args_get a0 (j := C.T.params.length + m) (A := B.instL ls) (a := .proj C.T.name m u) (b := .proj C.T.name m u)
    (by rw [CtD.tele, Tele.instL, List.map_append, List.getElem?_append_right (by simp)]; simp [hB])
    (by rw [List.getElem?_append_right (by omega)]; simp [← hp, prjs, List.getElem?_range hm]) (by rw [List.getElem?_append_right (by omega)]; simp [← hp, prjs, List.getElem?_range hm])
  rwa [show (ps ++ prjs C.T.name u C.fields.length).take (C.T.params.length + m) = ps ++ prjs C.T.name u m by
    rw [← hp, List.take_length_add_append, prjs_take (Nat.le_of_succ_le hm)]] at g

/-- Two elements of a structure with equal projections are equal. -/
theorem struct_ext {C : CtD} (hq : C.etaEqn ∈ E.eqns) {k : Nat} (hk : E.H.q C.etaEqn k) (ht : TE.EqnTele (E.at k) C.etaEqn) (hT : C.T.const ∈ E.consts) (hi : C.T.indices = [])
    (hc : C.const ∈ E.consts) {ls : List Level} (hf : Fits k E.M ls) {ps : List Term} (hp : ps.length = C.T.params.length) {x y : Term} (hx : J E n Γ x x (apps (.const C.T.name ls) ps))
    (hy : J E n Γ y y (apps (.const C.T.name ls) ps)) 
    (h : ∀ i, i < C.fields.length → ∀ U, J E n Γ (.proj C.T.name i x) (.proj C.T.name i x) U → J E n Γ (.proj C.T.name i y) (.proj C.T.name i y) U →
      J E n Γ (.proj C.T.name i x) (.proj C.T.name i y) U) :
    J E n Γ x y (apps (.const C.T.name ls) ps) := by
  have h1 := eta_step R hΓ hq hk ht hT hi hf hp hx
  have h2 := eta_step R hΓ hq hk ht hT hi hf hp hy
  obtain ⟨-, t, a⟩ := const_args R hΓ hc rfl (by simp [CtD.tele, prjs, hp]) (self_right R hΓ h1)
  have e : Eqs E n Γ ps ps := ((eqs_args a).split rfl).1
  have hpr : ∀ m, m ≤ C.fields.length → Eqs E n Γ (prjs C.T.name x m) (prjs C.T.name y m) := by
    intro m
    induction m with
    | zero => exact fun _ => .nil
    | succ m ih =>
      intro hm
      have ih := ih (Nat.le_of_succ_le hm)
      obtain ⟨B, hB⟩ : ∃ B, C.fields[m]? = some B := ⟨_, List.getElem?_eq_getElem hm⟩
      have side {u : Term} (h1 : J E n Γ u (apps (.const C.name ls) (ps ++ prjs C.T.name u C.fields.length)) (apps (.const C.T.name ls) ps)) :=
        have ⟨_, t, a⟩ := const_args R hΓ hc rfl (by simp [CtD.tele, prjs, hp]) (self_right R hΓ h1)
        next_field R hΓ hp hB t a
      obtain ⟨X, x1, x2, x3⟩ := side h1
      obtain ⟨Y, y1, -, y3⟩ := side h2
      obtain ⟨-, tm, -⟩ := const_args R hΓ hc rfl (by simp [CtD.tele, prjs, hp]) (self_right R hΓ h1)
      have f : J E n Γ (apps (.const C.name ls) (ps ++ prjs C.T.name x m)) (apps (.const C.name ls) (ps ++ prjs C.T.name y m)) _ :=
        apps_ty R.cl hΓ (Δ := Tele.instL (C.T.params ++ C.fields.take m) ls) (σ := .var) (B := pis (Tele.instL (C.fields.drop m) ls) (C.res.instL ls)) (by
          rw [CtD.tele] at tm
          rw [← List.take_append_drop m C.fields, ← List.append_assoc, Tele.instL, List.map_append] at tm
          rw [show pis _ (pis _ _) = pis _ _ from List.foldr_append.symm]; exact tm) (args_eqs R hΓ x2 (e.append ih))
      obtain ⟨_, p⟩ := ((f.uniq R hΓ x1).symm.trans R hΓ ((swap R hΓ f).uniq R hΓ y1)).eq R.cl hΓ ((x1.regular R.cl hΓ).1.ty fun _ => Term.noConfusion)
      obtain ⟨⟨_, pB⟩, -⟩ := R.inj.pi hΓ p
      rw [prjs, prjs, List.range_succ, List.map_append, List.map_append]
      exact ih.append (.cons ⟨_, h m hm _ x3 (y3.conv (.symmS pB))⟩ .nil)
  have h3 := apps_ty R.cl hΓ t (args_eqs R hΓ a (e.append (hpr _ (Nat.le_refl _))))
  exact .trans h1 (.trans (at_type R hΓ h3 (self_right R hΓ h1)) (swap R hΓ h2))

/-- A type of a block is no element of a type of a block. -/
theorem former_not_type {T : TyD} (hC : Con T) {ls : List Level} {ps : List Term} {x : Term} (hx : J E n Γ x x (apps (.const T.name ls) ps)) {l : Level} (h : J E n Γ x x (.sort l)) : False := by
  obtain ⟨_, t⟩ := (hx.regular R.cl hΓ).1.ty (fun _ => TE.apps_ne_sort fun _ => Term.noConfusion)
  obtain ⟨_, e⟩ := (hx.uniq R hΓ h).eq R.cl hΓ ⟨_, t⟩
  exact R.inj.tycon_sort hΓ hC e
end

section
variable {E : Sig} {n : Nat} {Γ : Ctx}


variable {H : Lean.Name → Nat} {V : LeanRules.Env} {M : Nat} (hS : TE.Steps H V) (hT : TE.TypedEnv H V) (hΓ : CtxOK (TE.sg H M V) n Γ)
  {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own) (hH : H f.name = H (blockKey B)) (hp : f.hasProj) {c : LeanRules.Ctor} (hc : c ∈ f.ctors)
include hS hT hΓ hB hf hH hp hc

/-- The projections of an element fit the constructor of its structure. -/
theorem prjs_args {ls : List Level} {ps : List Term} (hl : ps.length = B.params.length) {x : Term} (hx : J (TE.sg H M V) n Γ x x (apps (.const f.name ls) ps)) :
    LvOK (TE.sg H M V) n (ctD H B f c).const ls ∧
    Args (TE.sg H M V) n Γ .var (Tele.instL (ctD H B f c).tele ls) (ps ++ prjs f.name x (ctD H B f c).fields.length) (ps ++ prjs f.name x (ctD H B f c).fields.length) := by
  have R := ready (M := M) hS hT
  have hE := R.cl
  obtain ⟨E, hE', hle, -⟩ := decl_at hS hB
  obtain ⟨t, Con, hb⟩ := hE'.blk
  obtain ⟨a1, a2⟩ := eta_args hb hf hp hc
  obtain ⟨E₀, -, e1, -, ht, -⟩ := (ctor_in (M := M) hS hT hB hf hc).ex
  obtain ⟨l, a⟩ := struct_args R hΓ (T := tyD H B f) (e1.consts _ ht.mem) (hb.bj.proj f hf hp).2.1 hl hx
  have F : (TE.F₀ (TE.bsg H E B) B).Le ((TE.sg H M V).at (H (blockKey B) + 2)) :=
    (TE.le_addEq.trans (TE.same_F hb.bj).1).trans ((hle M).at (Nat.le_refl _))
  have ft : Fits (H (blockKey B) + 2) M ls := hH ▸ l.fit
  have a1 := a1.mono F
  have a2 := a2.mono F
  have cx : CtxOK ((TE.sg H M V).at (H (blockKey B) + 2)) B.univs ((tyD H B f).over (Level.params B.univs) :: B.params.reverse) := by
    have := a1.ctx (Γ := []) trivial
    simpa [ctD, tyD] using this
  have a3 := a2.instL (n := n) R.typed.sig l.len l.sc ft (TE.lvCtx R.typed.sig.closed R.typed.sig.lev l.len l.sc l.sc .rfl ft cx)
  have s := SubEq.pushes (Θ := []) (σ := .var) ⟨hΓ, nofun, nofun, nofun⟩ a
  have a4 := Args.subst hE (Γ' := Γ) (τ := pushes .var (ps ++ [x])) (by simpa [Tele.instL, tyD] using s) a3
  have e : TE.cmp (fun i => (Term.var (i + ((ctD H B f c).T.params.length + 1))).instL ls) (pushes .var (ps ++ [x])) = .var := funext fun i => by
    have := pushes_add (as := ps ++ [x]) (σ := .var) (i := i)
    rw [List.length_append, hl] at this
    exact this
  have e2 : ((vars (ctD H B f c).T.params.length 1 ++ prjs (ctD H B f c).T.name (.var 0) (ctD H B f c).fields.length).map (·.instL ls)).map (·.subst (pushes .var (ps ++ [x]))) =
      ps ++ prjs f.name x (ctD H B f c).fields.length := by
    rw [List.map_append, List.map_append, vars_instL]
    refine congr (congrArg _ ?_) ?_
    · exact vars_map (f := fun t : Term => t.subst (pushes .var (ps ++ [x]))) (σ := .var) (as := ps) (bs := [x]) (fun i => by rfl) hl rfl
    · simp only [prjs, List.map_map]
      refine List.map_congr_left fun j _ => congrArg (Term.proj _ _) ?_
      show pushes _ _ 0 = _
      rw [pushes_append]; rfl
  rw [e, e2] at a4
  refine ⟨⟨l.len, l.sc, ?_⟩, a4⟩
  show Fits (H c.name + 2) M ls
  rw [hb.lvl.con hf hc]; exact ft

/-- The type of a projection is the domain of the constructor at the projections before it. -/
theorem proj_field {ls : List Level} {ps : List Term} (hl : ps.length = B.params.length) {x : Term} (hx : J (TE.sg H M V) n Γ x x (apps (.const f.name ls) ps)) {i : Nat} {D G : Term}
    (t : J (TE.sg H M V) n Γ (apps (.const c.name ls) (ps ++ prjs f.name x i)) (apps (.const c.name ls) (ps ++ prjs f.name x i)) (.pi D G)) :
    J (TE.sg H M V) n Γ (.proj f.name i x) (.proj f.name i x) D := by
  have R := ready (M := M) hS hT
  have hci := ctor_in (M := M) hS hT hB hf hc
  obtain ⟨l, a⟩ := prjs_args hS hT hΓ hB hf hH hp hc hl hx
  have k := (head_const R hΓ (c := (ctD H B f c).const) hci.mem t).2
  have k : J (TE.sg H M V) n Γ (.const c.name ls) (.const c.name ls) ((pis (Tele.instL (ctD H B f c).tele ls) ((ctD H B f c).res.instL ls)).subst .var) := by
    rw [subst_var, ← pis_instL]; exact k
  by_cases hi : i < (ctD H B f c).fields.length
  · obtain ⟨A, hA⟩ : ∃ A, (ctD H B f c).fields[i]? = some A := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨T₁, b1, -, b2⟩ := next_field R hΓ (C := ctD H B f c) hl hA k a
    obtain ⟨_, p⟩ := (b1.uniq R hΓ t).eq R.cl hΓ ((b1.regular R.cl hΓ).1.ty fun _ => Term.noConfusion)
    obtain ⟨⟨_, p⟩, -⟩ := R.inj.pi hΓ p
    exact b2.conv p
  · have b := apps_ty R.cl hΓ k a
    rw [res_levels l.len, subst_apps] at b
    have e : prjs f.name x i = prjs f.name x (ctD H B f c).fields.length ++ (prjs f.name x i).drop (ctD H B f c).fields.length := by
      rw [← prjs_take (nm := f.name) (u := x) (Nat.le_of_not_lt hi), List.take_append_drop]
    rw [e, ← List.append_assoc, apps_append] at t
    obtain ⟨_, _, t⟩ := head_pi R hΓ t
    obtain ⟨_, p⟩ := (b.uniq R hΓ t).eq R.cl hΓ ((b.regular R.cl hΓ).1.ty fun _ => TE.apps_ne_sort fun _ => Term.noConfusion)
    exact (R.inj.tycon_pi hΓ (T := tyD H B f) (.inl ⟨B, hB, f, hf, rfl⟩) p).elim
end

/-! ### Eta in an environment, sorts of types, `Quot.ind` -/

section
variable {n : Nat} {Γ : Ctx} {H : Lean.Name → Nat} {V : LeanRules.Env} {M : Nat} (hS : TE.Steps H V) (hT : TE.TypedEnv H V) (hΓ : CtxOK (TE.sg H M V) n Γ)
include hS hT hΓ

section
variable {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own) (hH : H f.name = H (blockKey B)) {c : LeanRules.Ctor} (hc : c ∈ f.ctors)
include hB hf hH hc

theorem block_etaEqn (he : f.hasEta) : B.OlderEta f ∧ (ctD H B f c).etaEqn ∈ V.eqns ∧ H (TE.eqnName (ctD H B f c).etaEqn) = H (blockKey B) := by
  obtain ⟨E, hE', hle, hsub⟩ := decl_at hS hB
  obtain ⟨t, Con, hb⟩ := hE'.blk
  have h0 := hb.bj.own f hf
  have hm : (ctD H B f c).etaEqn ∈ B.etaEqns := by
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    rw [he]
    refine List.mem_map.2 ⟨c, hc, ?_⟩
    have hl : (ctD H B f c).fields.length = c.fields.length := TE.types_length
    rw [CtD.etaEqn, CtD.etaR, hl]
    show LeanRules.Eqn.mk _ (lams (B.params ++ [f.at B f.name]) _) (lams (B.params ++ [f.at B f.name]) _) =
      LeanRules.Eqn.mk _ (lams (B.params ++ [(tyD H B f).over (Level.params B.univs)]) _) (lams (B.params ++ [(tyD H B f).over (Level.params B.univs)]) _)
    rw [over_at h0, TE.own_at h0 (c := c.name), TE.shift_wk, subst_apps, TE.lst_subst, ← apps_append]
    rfl
  exact ⟨hb.bj.eta f hf he, List.mem_flatMap.2 ⟨_, hB, List.mem_append_right _ hm⟩, hb.lvl.eqn (List.mem_append_right _ hm)⟩

/-- Eta in a block. -/
theorem block_eta (he : f.hasEta) {ls : List Level} {ps : List Term} (hl : ps.length = B.params.length) {x : Term} (hx : J (TE.sg H M V) n Γ x x (apps (.const f.name ls) ps)) :
    J (TE.sg H M V) n Γ x (apps (.const c.name ls) (ps ++ prjs f.name x c.fields.length)) (apps (.const f.name ls) ps) ∧
    ∀ {y : Term}, J (TE.sg H M V) n Γ y y (apps (.const f.name ls) ps) → (∀ i, i < c.fields.length → ∀ U, J (TE.sg H M V) n Γ (.proj f.name i x) (.proj f.name i x) U →
      J (TE.sg H M V) n Γ (.proj f.name i y) (.proj f.name i y) U → J (TE.sg H M V) n Γ (.proj f.name i x) (.proj f.name i y) U) → J (TE.sg H M V) n Γ x y (apps (.const f.name ls) ps) := by
  have R := ready (M := M) hS hT
  obtain ⟨h1, h2, h3⟩ := block_etaEqn hS hT hΓ hB hf hH hc he
  obtain ⟨E, hE', hle, -⟩ := decl_at hS hB
  obtain ⟨t, Con, hb⟩ := hE'.blk
  have hi := (hb.bj.proj f hf h1.1).2.1
  have hm := ctor_in (M := M) hS hT hB hf hc
  obtain ⟨E₀, -, e1, -, ht, -⟩ := hm.ex
  obtain ⟨l, -⟩ := prjs_args hS hT hΓ hB hf hH h1.1 hc hl hx
  have hlen : (ctD H B f c).fields.length = c.fields.length := TE.types_length
  have hk : (TE.sg H M V).H.q (ctD H B f c).etaEqn (H (TE.eqnName (ctD H B f c).etaEqn) + 2) := rfl
  have hq : Fits (H (TE.eqnName (ctD H B f c).etaEqn) + 2) M ls := by
    have := l.fit
    rw [h3, ← hb.lvl.con hf hc]; exact this
  rw [← hlen]
  exact ⟨eta_step R hΓ (C := ctD H B f c) h2 hk (hT.eqn _ h2) (e1.consts _ ht.mem) hi hq hl hx,
    fun hy h => struct_ext R hΓ (C := ctD H B f c) h2 hk (hT.eqn _ h2) (e1.consts _ ht.mem) hi hm.mem hq hl hx hy h⟩
end

/-- The sort of a type of a block. -/
theorem former_sort {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own) {ls : List Level} {as : List Term} {T : Term} (hl : as.length = B.params.length + f.indices.length)
    (t : J (TE.sg H M V) n Γ (apps (.const f.name ls) as) (apps (.const f.name ls) as) T) : J (TE.sg H M V) n Γ (apps (.const f.name ls) as) (apps (.const f.name ls) as) (.sort (B.level.inst ls)) := by
  have R := ready (M := M) hS hT
  obtain ⟨E, hE', hle, -⟩ := decl_at hS hB
  obtain ⟨t', Con, hb⟩ := hE'.blk
  have hm : (tyD H B f).const ∈ (TE.sg H M V).consts := by
    rw [tyD_const]; exact (hle M).consts _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf))))
  obtain ⟨-, k, a⟩ := const_args R hΓ (c := (tyD H B f).const) hm rfl (by simpa [TyD.tele, tyD] using hl) t
  exact apps_ty R.cl hΓ k a

/-- `Quot.ind` on `Quot.mk`. -/
theorem quot_ind {o : Bool} (hQ : .quot o ∈ V) {ls lc : List Level} {α r β f α' r' a T : Term}
    (t : J (TE.sg H M V) n Γ (apps (.const `Quot.ind ls) [α, r, β, f, apps (.const `Quot.mk lc) [α', r', a]]) (apps (.const `Quot.ind ls) [α, r, β, f, apps (.const `Quot.mk lc) [α', r', a]]) T) :
    J (TE.sg H M V) n Γ (apps (.const `Quot.ind ls) [α, r, β, f, apps (.const `Quot.mk lc) [α', r', a]]) (.app f a) T := by
  have R := ready (M := M) hS hT
  have hE := R.cl
  obtain ⟨E, -, hle, -⟩ := decl_at hS hQ
  have hc {c : LeanRules.Const} (h : c ∈ [Q.ck o 0, Q.ck o 1] ++ [Q.ck o 2, Q.ck o 3]) : c ∈ (TE.sg H M V).consts := (hle M).consts _ (List.mem_append_left _ (show c ∈ LeanRules.Quot.consts o from Q.consts_eq ▸ h))
  have h3 : (⟨`Quot.ind, 1, pis (Q.indR o 0).tele (Q.indR o 0).res⟩ : LeanRules.Const) ∈ (TE.sg H M V).consts := hc (.tail _ (.tail _ (.tail _ (.head _))))
  have h1 : (Q.mkC o 0).const ∈ (TE.sg H M V).consts := hc (.tail _ (.head _))
  obtain ⟨l, k, b⟩ := const_args R hΓ h3 rfl (as := [α, r, β, f, apps (.const `Quot.mk lc) [α', r', a]]) rfl t
  have hls := l.len
  match ls, hls with
  | [u], _ =>
  have tT := apps_ty hE hΓ k b
  obtain ⟨bα, br, bβ, bf, bm, -⟩ := b
  have bβ : J (TE.sg H M V) n Γ β β (.pi (apps (.const `Quot [u]) [α, r]) (.sort .zero)) := bβ
  have bm : J (TE.sg H M V) n Γ (apps (.const `Quot.mk lc) [α', r', a]) (apps (.const `Quot.mk lc) [α', r', a]) (apps (.const `Quot [u]) [α, r]) := bm
  have tT : J (TE.sg H M V) n Γ _ _ (.app β (apps (.const `Quot.mk lc) [α', r', a])) := tT
  obtain ⟨-, km, am⟩ := const_args R hΓ (c := (Q.mkC o 0).const) h1 rfl (as := [α', r', a]) rfl bm
  have lm := (head_const R hΓ (c := (Q.mkC o 0).const) h1 bm).1
  have hlc := lm.len
  match lc, hlc with
  | [w], _ =>
  have tm := apps_ty hE hΓ km am
  obtain ⟨_, tq⟩ := (bm.regular hE hΓ).1.ty (fun _ => TE.apps_ne_sort fun _ => Term.noConfusion)
  obtain ⟨e1, e2⟩ := former_eq R hΓ (T := Q.quotT o (qk H)) (.inr ⟨o, hQ, rfl⟩) bm (as := [α, r]) (bs := [α', r']) tm tq
  obtain ⟨-, -, aa, -⟩ := id am
  have aa : J (TE.sg H M V) n Γ a a α' := aa
  have eα := e2.2 0 _ _ rfl rfl
  have er := e2.2 1 _ _ rfl rfl
  have ha : J (TE.sg H M V) n Γ a a α := aa.convT (.inl ⟨_, swap R hΓ (at_type R hΓ eα.choose_spec bα)⟩)
  -- `f a` at the constructor of the place
  have p := J.ap hE hΓ bf ha
  rw [up_inst] at p
  have p : J (TE.sg H M V) n Γ (.app f a) (.app f a) (.app β (apps (.const `Quot.mk [u]) [α, r, a])) := p
  have g : J (TE.sg H M V) n Γ (.const `Quot.mk [w]) (.const `Quot.mk [u]) _ := (km.gen R hΓ).levels R hΓ (e' := .const `Quot.mk [u]) ⟨rfl, e1.symm⟩ l.sc
  have g2 := apps_ty hE hΓ (as := [α', r', a]) (as' := [α, r, a]) g (args_eqs R hΓ am (.cons ⟨_, swap R hΓ eα.choose_spec⟩ (.cons ⟨_, swap R hΓ er.choose_spec⟩ (.cons ⟨_, ha⟩ .nil))))
  have q := J.ap hE hΓ bβ (at_type R hΓ g2 bm)
  have q : J (TE.sg H M V) n Γ (.app β (apps (.const `Quot.mk [w]) [α', r', a])) (.app β (apps (.const `Quot.mk [u]) [α, r, a])) (.sort .zero) := q
  exact at_type R hΓ (.proofIrrel (self_left R hΓ q) tT (p.conv (.symmS q))) t
end

end Soulgem.Rules

#print axioms Soulgem.Rules.block_iota
#print axioms Soulgem.Rules.quot_iota
#print axioms Soulgem.Rules.quot_ind
#print axioms Soulgem.Rules.proj_step
#print axioms Soulgem.Rules.proj_field
#print axioms Soulgem.Rules.block_eta
#print axioms Soulgem.Rules.ctor_elem
#print axioms Soulgem.Rules.former_sort
