import Examples.Checker.CheckNested
import Soulgem.Spec.Cert
import Soulgem.SpecK.NatOps.Conv
import Soulgem.Model.EtaProjCore

/-! # A verified checker for `NestedWF` with certified families (G43)

`nestedWFB` (CheckNested) admits no certified family. `nestedWFCB` reads `FamsOK` on `certTr` and decides `CertsOK`:
each certified family's kernel arguments convert to its certificate in `certEnv`, by the verified conversion checker
`checkEq` (SpecK/NatOps/Conv.lean) over `certEnv`'s auxiliary equations (`certDs`). The certificates `checkEq` reads
come from a small untrusted search (`certSearch`); a wrong one costs admission only. -/

namespace Soulgem.Checker
open Lean4Lean Soulgem.Spec Soulgem.SpecK.NatOps

section
variable (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam) (envT : VEnv)

/-- The equation `certEnv` adds for auxiliary `x` of type `τ`: `x` is its container at the certificate key. -/
def auxEq (x : Name) (τ : VExpr) : VDefEq :=
  { uvars := b.uvars, lhs := etaParams b x, rhs := (certTr tr rec fams).restore [] b.nparams (etaParams b x),
    type := τ }

/-- `certEnv`'s auxiliary equations by name, else `ds₀` (equations of the environment, e.g. its definitions). -/
def certDs (ds₀ : Name → Option VDefEq) (x : Name) : Option VDefEq :=
  if x ∈ auxNames tr b nuser then (envT.constants x).map fun ci => auxEq tr b rec fams x ci.type
  else ds₀ x

theorem foldlM_addDefEq_mem (mk : Name → VConstant → VDefEq) :
    ∀ (xs : List Name) (e₀ e : VEnv),
      xs.foldlM (fun e x => do
        let ci ← envT.constants x
        pure (e.addDefEq (mk x ci))) e₀ = some e →
      (∀ df, e₀.defeqs df → e.defeqs df) ∧ ∀ x ∈ xs, ∀ ci, envT.constants x = some ci → e.defeqs (mk x ci) := by
  intro xs
  induction xs with
  | nil => intro e₀ e he; cases he; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
  | cons x xs ih =>
    intro e₀ e he
    simp only [List.foldlM_cons] at he
    obtain ⟨e', h', he'⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨ci, hci, h'⟩ := Option.bind_eq_some_iff.mp h'
    cases h'
    obtain ⟨hle, hmem⟩ := ih _ _ he'
    refine ⟨fun df hd => hle df (VEnv.addDefEq_le.defeqs hd), fun y hy ci' hci' => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hci] at hci'
      cases hci'
      exact hle _ VEnv.addDefEq_self
    · exact hmem y hy ci' hci'

theorem recAliases_le : ∀ (ps : List (Name × Name)) (e₀ e : VEnv),
    ps.foldlM (fun e p => do
      let ci ← envT.constants p.1
      let e ← e.addConst p.2 ci
      let lv := ownLevels ci.uvars
      pure (e.addDefEq { uvars := ci.uvars, lhs := .const p.2 lv, rhs := .const p.1 lv,
                         type := ci.type })) e₀ = some e → e₀ ≤ e := by
  intro ps
  induction ps with
  | nil => intro e₀ e he; cases he; exact .rfl
  | cons p ps ih =>
    intro e₀ e he
    simp only [List.foldlM_cons] at he
    obtain ⟨e', h', he'⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨ci, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨e₁, he₁, h'⟩ := Option.bind_eq_some_iff.mp h'
    cases h'
    exact (VEnv.addConst_le he₁).trans (VEnv.addDefEq_le.trans (ih _ _ he'))

theorem certDs_mem {E : VEnv} (hE : certEnv tr b nuser rec fams envT = some E) {ds₀ : Name → Option VDefEq}
    (h₀ : ∀ c df, ds₀ c = some df → envT.defeqs df) {x : Name} {df : VDefEq}
    (h : certDs tr b nuser rec fams envT ds₀ x = some df) : E.defeqs df := by
  unfold certEnv at hE
  obtain ⟨e, he₁, he₂⟩ := Option.bind_eq_some_iff.mp hE
  unfold certDs at h
  split at h
  · next hx =>
    obtain ⟨ci, hci, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (foldlM_addDefEq_mem envT (fun x ci => auxEq tr b rec fams x ci.type) _ e E he₂).2 x hx ci hci
  · exact (foldlM_addDefEq_mem envT (fun x ci => auxEq tr b rec fams x ci.type) _ e E he₂).1 df
      ((recAliases_le envT _ envT e he₁).defeqs (h₀ x df h))

end

/-- An untrusted certificate search for `A ≡ B` over equations `ds` (unfolding a constant to its equation's right
side), congruence on applications and beta on the left; `.refl` where it finds nothing. -/
def certSearch (ds : Name → Option VDefEq) : Nat → VExpr → VExpr → Cert
  | 0, _, _ => .refl
  | n + 1, A, B =>
    if A == B then .refl else
    match A, B with
    | .app (.lam _ e) a, _ => .trans (e.inst a) (.beta .refl .refl) (certSearch ds n (e.inst a) B)
    | .const x ls, _ => match ds x with
      | some df => .trans (df.rhs.instL ls) (.delta x ls) (certSearch ds n (df.rhs.instL ls) B)
      | none => .refl
    | _, .const x ls => match ds x with
      | some df => .symm (.trans (df.rhs.instL ls) (.delta x ls) (certSearch ds n (df.rhs.instL ls) A))
      | none => .refl
    | .app f a, .app f' a' => .app (certSearch ds n f f') (certSearch ds n a a')
    | _, _ => .refl

/-- The search's depth (untrusted: any value is sound). -/
def certSearchDepth : Nat := 16

/-- The conversion over `certEnv`'s equations. -/
def certConv (ds : Name → Option VDefEq) : Conv :=
  { Conv.empty with fuel := 64, eq := fun _ A B => certSearch ds certSearchDepth A B, ds }

theorem certConv_sound {ds : Name → Option VDefEq} {E : VEnv} (hds : ∀ c df, ds c = some df → E.defeqs df) :
    (certConv ds).Sound E :=
  -- the fields other than `ds` are `Conv.empty`'s
  ⟨hds, (Conv.empty_sound E).2⟩

/-- One run of `checkEq` from a fresh cache. -/
def runEq (E : VEnv) (U : Nat) (cv : Conv) (Γ : List VExpr) (l r : VExpr) (c : Cert) : Option VExpr :=
  ((checkEq E U cv cv.fuel Γ l r c).run' { work := cv.work }).toOption

theorem runEq_sound {E : VEnv} {U : Nat} {cv : Conv} (hcv : cv.Sound E) {Γ : List VExpr} {l r T : VExpr}
    {c : Cert} (h : runEq E U cv Γ l r c = some T) : E.IsDefEq U Γ l r T :=
  Ok.run_empty ((conv_sound hcv cv.fuel).2 Γ l r c) (ok_of_toOption h)

/-- `K ≡ D : T` by the certificate `c`, retyped to `T` when the inferred type differs. -/
def certArgWith (E : VEnv) (U : Nat) (cv : Conv) (Γ : List VExpr) (K D T : VExpr) (c : Cert) : Bool :=
  match runEq E U cv Γ K D c with
  | some T₁ => T₁ == T || runEq E U cv Γ K D (.conv T (cv.eq Γ T₁ T) c) == some T
  | none => false

theorem certArgWith_sound {E : VEnv} {U : Nat} {cv : Conv} (hcv : cv.Sound E) {Γ : List VExpr} {K D T : VExpr}
    {c : Cert} (h : certArgWith E U cv Γ K D T c = true) : E.IsDefEq U Γ K D T := by
  unfold certArgWith at h
  split at h
  · next T₁ h₁ =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [beq_iff_eq.mp h] at h₁; exact runEq_sound hcv h₁
    · exact runEq_sound hcv (beq_iff_eq.mp h)
  · cases h

/-- `K ≡ D : T` by the search's certificate, else by proof irrelevance (`Cert.pirr`: both sides typed in `E` at one
proposition; `checkEq` infers and checks both types, so a definitional-subsingleton position at a proposition is
decided here ). -/
def certArgB (E : VEnv) (U : Nat) (cv : Conv) (Γ : List VExpr) (K D T : VExpr) : Bool :=
  certArgWith E U cv Γ K D T (cv.eq Γ K D) || certArgWith E U cv Γ K D T .pirr

theorem certArgB_sound {E : VEnv} {U : Nat} {cv : Conv} (hcv : cv.Sound E) {Γ : List VExpr} {K D T : VExpr}
    (h : certArgB E U cv Γ K D T = true) : E.IsDefEq U Γ K D T := by
  unfold certArgB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact certArgWith_sound hcv h
  · exact certArgWith_sound hcv h

section
variable (tr : Translated) (b : SBlock) (nuser : Nat)

/-- `CertOK` decided at a family `F` with kernel arguments `Ks` and its record `r`. -/
def certOKB (E : VEnv) (cv : Conv) (F : Fam) (Ks : List VExpr) (r : RBlock) : Bool :=
  let Ps := r.b.params.map (·.instL F.lv)
  Ks.length == Ps.length &&
  Ks.all (fun K => !mentions (auxNames tr b nuser ++ (auxRecTable b nuser).map (·.1)) K) &&
  (List.range Ks.length).all fun i => match Ks[i]?, F.Ds[i]?, Ps[i]? with
    | some K, some D, some P => certArgB E b.uvars cv b.params.reverse K D (subst (argSubst (Ks.take i)) P 0)
    | _, _, _ => false

theorem certOKB_sound {E : VEnv} {cv : Conv} (hcv : cv.Sound E) {F : Fam} {Ks : List VExpr} {r : RBlock}
    (h : certOKB tr b nuser E cv F Ks r = true) : CertOK tr b nuser E F Ks r := by
  unfold certOKB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨hl, hm⟩, ha⟩ := h
  refine ⟨hl, hm, fun i h h' h'' => ?_⟩
  have := ha i h
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h', List.getElem?_eq_getElem h''] at this
  exact certArgB_sound hcv this

variable (rec : List RBlock) (fams : List Fam) (envT : VEnv)

/-- `CertsOK` decided: every certified family's certificate (`certOKB`) and witness slots, in `certEnv`. -/
def certsOKB (ds₀ : Name → Option VDefEq) : Bool :=
  (List.range fams.length).all fun j => match fams[j]? with
    | some F => match F.kernelDs with
      | none => true
      | some Ks => match certEnv tr b nuser rec fams envT, rec[F.ri]? with
        | some E, some r =>
          certOKB tr b nuser E (certConv (certDs tr b nuser rec fams envT ds₀)) F Ks r &&
            F.certSlots.all fun p => decide (p.2 < r.b.ntypes) && keyRelB tr { F with Ds := Ks } r p.1 p.2
        | _, _ => false
    | none => false

theorem certsOKB_sound {ds₀ : Name → Option VDefEq} (h₀ : ∀ c df, ds₀ c = some df → envT.defeqs df)
    (h : certsOKB tr b nuser rec fams envT ds₀ = true) : CertsOK tr b nuser rec fams envT := by
  intro j hj Ks hK
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [List.getElem?_eq_getElem hj] at this
  dsimp only at this
  rw [hK] at this
  dsimp only at this
  split at this
  · next E r hE hr =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    obtain ⟨hok, hslots⟩ := this
    refine ⟨E, r, hE, hr, certOKB_sound tr b nuser (certConv_sound fun c df h => certDs_mem tr b nuser rec fams
      envT hE h₀ h) hok, fun p hp => ⟨(hslots p hp).1, keyRelB_sound tr (hslots p hp).2⟩⟩
  · cases this

/-- `nestedWFB` with certified families: `FamsOK` on `certTr`, and `CertsOK` decided (`certsOKB`). -/
def nestedWFCB (ds₀ : Name → Option VDefEq) (u : UDecl) (env : VEnv) : Bool :=
  decide (b.Certifies u.uvars u.nparams tr.types) && b.checkWF env && RestoreSafe tr b nuser &&
  ((b.types.drop nuser).all fun t => t.ctors.all fun c => (env.constants c.name).isNone) &&
  ((List.range (b.ntypes - nuser)).all fun i => (env.constants (b.recName (nuser + i))).isNone) &&
  AuxMembers tr b nuser && RecNames b nuser &&
  match b.add env with
  | some envT => famsOKB (certTr tr rec fams) b nuser rec env envT fams && certsOKB tr b nuser rec fams envT ds₀
  | none => false

theorem nestedWFCB_sound {ds₀ : Name → Option VDefEq} {u : UDecl} {env : VEnv}
    (h₀ : ∀ c df, ds₀ c = some df → env.defeqs df) (h : nestedWFCB tr b nuser rec fams ds₀ u env = true) :
    NestedWF tr b nuser rec env u fams := by
  unfold nestedWFCB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, ha1⟩, ha2⟩, hm⟩, hr⟩, hy⟩ := h
  refine ⟨hc, b.checkWF_sound hw, hs, ⟨ha1, ha2⟩, hm, hr, ?_⟩
  split at hy
  · rename_i envT he
    simp only [Bool.and_eq_true] at hy
    exact ⟨envT, he, famsOKB_sound (certTr tr rec fams) b nuser hy.1, certsOKB_sound tr b nuser rec fams envT
      (fun c df h => (Soulgem.Nested.add_le he).defeqs (h₀ c df h)) hy.2⟩
  · cases hy

end

end Soulgem.Checker
