import Reach.ElimK
/-!
# The certificate proposer at the closure's data is the prefix's (`certK_agree`)

`certK` (Defs.lean) reads the environment only through `whnfK`, `inferK` and `trF`, on terms built
from the key's subterms, the declaration's constructor types and those functions' results, and through `indOf` at
the key's head. Where `Agree` holds these readings agree on good terms, so `certK`'s answers agree, and `nestedE`'s
success transfers from the closure to the prefix (`nestedE_agree`, Chain.lean).
-/
namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

variable {P : Name → Prop}

/-- An optional value that satisfies `G` when present. -/
def OG {α : Type} (G : α → Prop) (o : Option α) : Prop := ∀ y, o = some y → G y

theorem OG.none' {α : Type} {G : α → Prop} : OG G none := fun _ h => nomatch h

/-- The answer "none found", on both sides. -/
theorem Ag.someNone {α : Type} {G : α → Prop} : Ag (OG G) (Option.some (Option.none : Option α)) (Option.some Option.none) :=
  Ag.some OG.none'

/-! ## Good terms stay good -/

theorem good_subtermsK : ∀ {e : Expr} {d : Nat}, Good P e → ∀ s ∈ subtermsK e d, Good P s.1 := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d h s hs
    simp only [subtermsK, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact h
    · exact ihf h.1 s hs
    · exact iha h.2 s hs
  | lam _ t b _ iht ihb =>
    intro d h s hs
    simp only [subtermsK, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact h
    · exact iht h.1 s hs
    · exact ihb h.2 s hs
  | forallE _ t b _ iht ihb =>
    intro d h s hs
    simp only [subtermsK, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact h
    · exact iht h.1 s hs
    · exact ihb h.2 s hs
  | letE _ t v b _ iht ihv ihb =>
    intro d h s hs
    simp only [subtermsK, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | (hs | hs) | hs
    · exact h
    · exact iht h.1 s hs
    · exact ihv h.2.1 s hs
    · exact ihb h.2.2 s hs
  | mdata _ x ih =>
    intro d h s hs
    simp only [subtermsK, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h
    · exact ih h s hs
  | proj _ _ x ih =>
    intro d h s hs
    simp only [subtermsK, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h
    · exact ih h.2 s hs
  | bvar => intro d h s hs; simp only [subtermsK, List.mem_singleton] at hs; subst hs; exact h
  | fvar => intro d h s hs; simp only [subtermsK, List.mem_singleton] at hs; subst hs; exact h
  | mvar => intro d h s hs; simp only [subtermsK, List.mem_singleton] at hs; subst hs; exact h
  | sort => intro d h s hs; simp only [subtermsK, List.mem_singleton] at hs; subst hs; exact h
  | const => intro d h s hs; simp only [subtermsK, List.mem_singleton] at hs; subst hs; exact h
  | lit => intro d h s hs; simp only [subtermsK, List.mem_singleton] at hs; subst hs; exact h

theorem good_writtenArgsK {heads : List Name} {i : Nat} {e : Expr} (he : Good P e) :
    ∀ x ∈ writtenArgsK heads i e, Good P x := by
  intro x hx
  simp only [writtenArgsK, List.mem_filterMap] at hx
  obtain ⟨⟨s, d⟩, hs, hx⟩ := hx
  have hsp := good_spine (good_subtermsK he _ hs)
  revert hx
  split
  · next h us as heq =>
    rw [heq] at hsp
    split
    · intro hx
      cases hX : as[i]? with
      | none => rw [hX] at hx; cases hx
      | some X =>
        rw [hX] at hx
        simp only [Option.bind_some] at hx
        split at hx
        · cases hx
        · cases hx; exact good_lowerE (good_getElem? hsp.2 hX)
    · intro hx; cases hx
  · intro hx; cases hx

theorem good_acycSubsK {bad : Expr → Bool} {e : Expr} (he : Good P e) : ∀ x ∈ acycSubsK bad e, Good P x := by
  intro x hx
  simp only [acycSubsK, List.mem_filterMap] at hx
  obtain ⟨⟨s, d⟩, hs, hx⟩ := hx
  split at hx
  · cases hx
  · cases hx; exact good_lowerE (good_subtermsK he _ hs)

theorem good_etaBodyK {e : Expr} (he : Good P e) : Good P (etaBodyK e) := by
  cases e <;> first | exact he.2 | exact ⟨good_liftE he, trivial⟩

/-! ## The proposer's combinators -/

theorem firstK_agree {α β : Type} {G : α → Prop} {f f' : β → Option (Option α)} :
    ∀ (xs : List β), (∀ x ∈ xs, Ag (OG G) (f x) (f' x)) →
      Ag (OG G) (firstK (xs.map f)) (firstK (xs.map f'))
  | [], _ => by simp only [List.map_nil, firstK]; exact Ag.someNone
  | x :: xs, h => by
    intro r hr
    simp only [List.map_cons] at hr ⊢
    cases hx : f x with
    | none => rw [hx] at hr; simp only [firstK] at hr; exact nomatch hr
    | some o =>
      obtain ⟨h1, h2⟩ := h x (List.mem_cons_self ..) o hx
      rw [h1]
      rw [hx] at hr
      cases o with
      | none =>
        simp only [firstK] at hr ⊢
        exact firstK_agree xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) r hr
      | some c =>
        simp only [firstK, Option.some.injEq] at hr ⊢
        subst hr
        exact ⟨rfl, h2⟩

section
variable {w w' inf inf' : List Expr → Expr → Option Expr}

theorem fixArgsK_agree {Γ : List Expr} (hw : ∀ x, Good P x → Ag (Good P) (w Γ x) (w' Γ x))
    {fx fx' : Nat → Expr → Expr → Option (Option Expr)}
    (hfx : ∀ i d a, Good P d → Good P a → Ag (OG (Good P)) (fx i d a) (fx' i d a)) :
    ∀ (i : Nat) (T : Expr) (as : List Expr), Good P T → (∀ a ∈ as, Good P a) →
      Ag (OG fun as' => ∀ a ∈ as', Good P a) (fixArgsK w fx Γ i T as) (fixArgsK w' fx' Γ i T as)
  | _, _, [], _, _ => by
    simp only [fixArgsK]
    exact Ag.some fun _ h => by cases h; exact fun _ ha => nomatch ha
  | i, T, a :: as, hT, has => by
    simp only [fixArgsK]
    refine Ag.bind (hw T hT) fun x hx => ?_
    cases x
    case forallE _ d c _ =>
      refine Ag.bind (hfx i d a hx.1 (has a (List.mem_cons_self ..))) fun o ho => ?_
      cases o with
      | none => exact Ag.someNone
      | some a' =>
        have ha' := ho a' rfl
        refine Ag.bind (fixArgsK_agree hw hfx (i + 1) (instE c a') as (good_instE hx.2 ha')
          fun y hy => has y (List.mem_cons_of_mem _ hy)) fun o2 ho2 => ?_
        cases o2 with
        | none => exact Ag.someNone
        | some as' =>
          exact Ag.some fun _ h => by
            cases h
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ha'
            · exact ho2 as' rfl y hy
    all_goals exact Ag.someNone

variable (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x))
  (hinf : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (inf Γ x) (inf' Γ x)) (bad : Expr → Bool)
include hw hinf

theorem typedK_agree {Γ : List Expr} (hΓ : GoodC P Γ) {τ e : Expr} (he : Good P e) :
    Ag (OG (Good P)) (typedK w inf bad Γ τ e) (typedK w' inf' bad Γ τ e) := by
  unfold typedK
  refine firstK_agree _ fun s hs => ?_
  have hgs := good_acycSubsK he s hs
  refine Ag.bind (hinf Γ s hΓ hgs) fun x hx => Ag.bind (hw Γ x hΓ hx) fun T _ => Ag.some fun y hy => ?_
  split at hy
  · cases hy; exact hgs
  · cases hy

variable {fx fx' : List Expr → Option Expr → Expr → Option (Option Expr)}
  (hfx : ∀ Γ τ? e, GoodC P Γ → OG (Good P) τ? → Good P e → Ag (OG (Good P)) (fx Γ τ? e) (fx' Γ τ? e))
include hfx

theorem fixAppK_agree {Γ : List Expr} (hΓ : GoodC P Γ) {e : Expr} (he : Good P e) :
    Ag (OG (Good P)) (fixAppK w inf bad fx Γ e) (fixAppK w' inf' bad fx' Γ e) := by
  have hs := good_spine he
  unfold fixAppK
  split
  · refine Ag.bind (hinf Γ _ hΓ hs.1) fun T hT => ?_
    refine Ag.bind (fixArgsK_agree (fun x hx => hw Γ x hΓ hx)
      (fun _ d a hd ha => hfx Γ (some d) a hΓ (fun y hy => by cases hy; exact hd) ha) 0 T _ hT hs.2)
      fun o ho => ?_
    cases o with
    | none => exact Ag.someNone
    | some as' => exact Ag.some fun y hy => by cases hy; exact good_foldl_app hs.1 (ho as' rfl)
  · exact Ag.someNone

theorem fixInK_agree {Γ : List Expr} (hΓ : GoodC P Γ) {e : Expr} (he : Good P e) :
    Ag (OG (Good P)) (fixInK w inf bad fx Γ e) (fixInK w' inf' bad fx' Γ e) := by
  cases e
  case lam x t b bi =>
    simp only [fixInK]
    refine Ag.bind (hfx Γ none t hΓ OG.none' he.1) fun o ho => ?_
    cases o with
    | none => exact Ag.someNone
    | some t' =>
      refine Ag.bind (hfx (t' :: Γ) none b (goodC_cons hΓ (ho t' rfl)) OG.none' he.2) fun o2 ho2 => ?_
      cases o2 with
      | none => exact Ag.someNone
      | some b' => exact Ag.some fun y hy => by cases hy; exact ⟨ho t' rfl, ho2 b' rfl⟩
  case forallE x t b bi =>
    simp only [fixInK]
    refine Ag.bind (hfx Γ none t hΓ OG.none' he.1) fun o ho => ?_
    cases o with
    | none => exact Ag.someNone
    | some t' =>
      refine Ag.bind (hfx (t' :: Γ) none b (goodC_cons hΓ (ho t' rfl)) OG.none' he.2) fun o2 ho2 => ?_
      cases o2 with
      | none => exact Ag.someNone
      | some b' => exact Ag.some fun y hy => by cases hy; exact ⟨ho t' rfl, ho2 b' rfl⟩
  all_goals exact fixAppK_agree hw hinf bad hfx hΓ he

theorem fixHeadK_agree {Γ : List Expr} (hΓ : GoodC P Γ) {τ? : Option Expr} (hτ : OG (Good P) τ?) {e : Expr}
    (he : Good P e) : Ag (OG (Good P)) (fixHeadK w inf bad fx Γ τ? e) (fixHeadK w' inf' bad fx' Γ τ? e) := by
  cases τ? with
  | none => exact fixInK_agree hw hinf bad hfx hΓ he
  | some T =>
    have hT := hτ T rfl
    cases T
    case forallE x dom cod bi =>
      simp only [fixHeadK]
      refine Ag.bind (hfx (dom :: Γ) (some cod) _ (goodC_cons hΓ hT.1) (fun y hy => by cases hy; exact hT.2)
        (good_etaBodyK he)) fun o ho => Ag.some fun y hy => ?_
      cases o with
      | none => cases hy
      | some b => cases hy; exact ⟨hT.1, ho b rfl⟩
    all_goals exact fixInK_agree hw hinf bad hfx hΓ he

theorem fixStepK_agree {Γ : List Expr} (hΓ : GoodC P Γ) {τ? : Option Expr} (hτ : OG (Good P) τ?) {e : Expr}
    (he : Good P e) : Ag (OG (Good P)) (fixStepK w inf bad fx Γ τ? e) (fixStepK w' inf' bad fx' Γ τ? e) := by
  unfold fixStepK
  have hτ' : Ag (OG (Good P)) (whnfOptK w Γ τ?) (whnfOptK w' Γ τ?) := by
    cases τ? with
    | none => exact Ag.someNone
    | some τ => exact Ag.map _ (hw Γ τ hΓ (hτ τ rfl)) fun x hx y hy => by cases hy; exact hx
  refine Ag.bind hτ' fun σ hσ => ?_
  have hp : Ag (OG (Good P)) (proofCertK w inf bad Γ e σ) (proofCertK w' inf' bad Γ e σ) := by
    cases σ with
    | none => exact Ag.someNone
    | some τ =>
      simp only [proofCertK]
      refine Ag.bind (hinf Γ τ hΓ (hσ τ rfl)) fun x hx => Ag.bind (hw Γ x hΓ hx) fun s hs => ?_
      cases s
      case sort l =>
        dsimp only
        split
        · exact typedK_agree hw hinf bad hΓ he
        · exact Ag.someNone
      all_goals exact Ag.someNone
  refine Ag.bind hp fun p hp' => ?_
  cases p with
  | some p => exact Ag.some fun y hy => by cases hy; exact hp' p rfl
  | none =>
    refine Ag.bind (hw Γ e hΓ he) fun e' he' => ?_
    split
    · exact Ag.some fun y hy => by cases hy; exact he'
    · refine Ag.bind (fixHeadK_agree hw hinf bad hfx hΓ hσ he') fun r hr => ?_
      cases r with
      | some r => exact Ag.some fun y hy => by cases hy; exact hr r rfl
      | none =>
        cases σ with
        | some τ => exact typedK_agree hw hinf bad hΓ he
        | none => exact Ag.someNone

end

theorem fixK_agree {w w' inf inf' : List Expr → Expr → Option Expr}
    (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x))
    (hinf : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (inf Γ x) (inf' Γ x)) (bad : Expr → Bool) :
    ∀ (n : Nat) (Γ : List Expr) (τ? : Option Expr) (e : Expr), GoodC P Γ → OG (Good P) τ? → Good P e →
      Ag (OG (Good P)) (fixK w inf bad n Γ τ? e) (fixK w' inf' bad n Γ τ? e)
  | 0, _, _, _, _, _, _ => by simp only [fixK]; exact Ag.none _
  | n + 1, Γ, τ?, e, hΓ, hτ, he => by
    simp only [fixK]
    split
    · exact Ag.some fun y hy => by cases hy; exact he
    · exact fixStepK_agree hw hinf bad (fun Γ τ? e hΓ hτ he => fixK_agree hw hinf bad n Γ τ? e hΓ hτ he) hΓ hτ he

theorem certArgK_agree {w w' inf inf' : List Expr → Expr → Option Expr}
    (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x))
    (hinf : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (inf Γ x) (inf' Γ x)) (bad : Expr → Bool)
    (heads : List Name) (n : Nat) {Γ : List Expr} (hΓ : GoodC P Γ) (i : Nat) {τ D : Expr} (hτ : Good P τ)
    (hD : Good P D) :
    Ag (OG (Good P)) (certArgK w inf bad heads n Γ i τ D) (certArgK w' inf' bad heads n Γ i τ D) := by
  unfold certArgK
  refine firstK_agree _ fun x hx => fixK_agree hw hinf bad n Γ _ x hΓ (fun y hy => by cases hy; exact hτ) ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hD
  · exact good_writtenArgsK hD x hx

/-! ## `certK` -/

/-- A block's constructors are under neither `_litq` nor `_litv`, so `ctorTypeOfK` keeps both sides' literal roots
equal (as `QVFree` for `withTys`). -/
def QVFreeC (tys : List InductiveType) : Prop := ∀ t ∈ tys, ∀ c ∈ t.ctors, QVName c.name

theorem rootEq_ctorTypeOfK {tys : List InductiveType} {lps : List Name}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (htqc : QVFreeC tys)
    (hr : ∀ s, litRoot (fun c => (typeOf' c).isSome) s = litRoot (fun c => (typeOf c).isSome) s) (s : String) :
    litRoot (fun c => (ctorTypeOfK tys lps typeOf' c).isSome) s =
      litRoot (fun c => (ctorTypeOfK tys lps typeOf c).isSome) s := by
  have hnone : ∀ x, (∀ ct ∈ tys.flatMap (·.ctors), ct.name ≠ x) →
      ∀ ty : Name → Option (List Name × Expr), ctorTypeOfK tys lps ty x = ty x := fun x hx ty => by
    simp only [ctorTypeOfK]
    rw [List.find?_eq_none.mpr fun ct hct h => hx ct hct (beq_iff_eq.mp h)]
  have hq : ∀ ct ∈ tys.flatMap (·.ctors), ct.name ≠ litNameQ s := fun ct hct =>
    let ⟨t, ht, hc⟩ := List.mem_flatMap.mp hct; (htqc t ht ct hc s).1
  have hv : ∀ ct ∈ tys.flatMap (·.ctors), ct.name ≠ litNameV s := fun ct hct =>
    let ⟨t, ht, hc⟩ := List.mem_flatMap.mp hct; (htqc t ht ct hc s).2
  cases hl : (tys.flatMap (·.ctors)).find? (·.name == litName s) with
  | some ct =>
    have e : ∀ ty : Name → Option (List Name × Expr),
        litRoot (fun c => (ctorTypeOfK tys lps ty c).isSome) s = litName s :=
      fun ty => by unfold litRoot; simp [ctorTypeOfK, hl]
    rw [e, e]
  | none =>
    have hl' : ∀ ct ∈ tys.flatMap (·.ctors), ct.name ≠ litName s := fun ct hct h => by
      have := List.find?_eq_none.mp hl ct hct
      simp [h] at this
    rw [litRoot_congr (h2 := fun c => (typeOf' c).isSome) (by simp only [hnone _ hl'])
        (by simp only [hnone _ hq]) (by simp only [hnone _ hv]),
      litRoot_congr (h1 := fun c => (ctorTypeOfK tys lps typeOf c).isSome) (h2 := fun c => (typeOf c).isSome)
        (by simp only [hnone _ hl']) (by simp only [hnone _ hq]) (by simp only [hnone _ hv])]
    exact hr s

theorem agree_ctorTypeOfK {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    {tys : List InductiveType} {lps : List Name} (htys : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good P c.type)
    (htqc : QVFreeC tys) (hA : Agree P look look' kv kv' typeOf typeOf' site site') :
    Agree P look look' kv kv' (ctorTypeOfK tys lps typeOf) (ctorTypeOfK tys lps typeOf') site site' where
  lookEq := hA.lookEq
  lookGood := hA.lookGood
  iotaEq := hA.iotaEq
  iotaGood := hA.iotaGood
  ctorEq := hA.ctorEq
  smallEq := hA.smallEq
  coreEq := hA.coreEq
  quotEq := hA.quotEq
  typeOfEq c hc := by simp only [ctorTypeOfK]; rw [hA.typeOfEq c hc]
  typeOfGood c hc p h := by
    simp only [ctorTypeOfK] at h
    cases hf : (tys.flatMap (·.ctors)).find? (·.name == c) with
    | none => rw [hf] at h; exact hA.typeOfGood c hc p h
    | some ct =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
      exact htys t ht ct hct
  siteEq := hA.siteEq
  siteGood := hA.siteGood
  rootEq := rootEq_ctorTypeOfK htqc hA.rootEq

/-- `certK` at the closure's data (unprimed) answers as at the prefix's: its readers agree on good terms, and the
key's head reads `indOf` where the two record lists agree (`hindJ`). -/
theorem certK_agree {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {rec rec' : List RBlock}
    (hA : Agree P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S)
    (hind : ∀ c, P c → indOf rec' c = indOf rec c)
    {tys : List InductiveType} {lps : List Name} (htys : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good P c.type)
    (htqc : QVFreeC tys) (n : Nat) {Γ : List Expr} (hΓ : GoodC P Γ) (tr : Translated) (b : SBlock) (nuser : Nat) {k : Expr}
    (hk : Good P k) :
    Ag (fun _ => True) (certK look kv typeOf rec lps n Γ tys tr b nuser k)
      (certK look' kv' typeOf' rec' lps n Γ tys tr b nuser k) := by
  have hA' := agree_ctorTypeOfK (lps := lps) htys htqc hA
  have hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P)
      (whnfK look kv (ctorTypeOfK tys lps typeOf) (siteInfo kv.core rec) n Γ x)
      (whnfK look' kv' (ctorTypeOfK tys lps typeOf') (siteInfo kv'.core rec') n Γ x) :=
    fun _ _ hΓ hx => whnfK_agree hA' n hΓ hx
  have hinf : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P)
      (inferK look kv (ctorTypeOfK tys lps typeOf) (siteInfo kv.core rec) n Γ x)
      (inferK look' kv' (ctorTypeOfK tys lps typeOf') (siteInfo kv'.core rec') n Γ x) :=
    fun _ _ hΓ hx => inferK_agree hA' n hΓ hx
  have hs := good_spine hk
  unfold certK
  dsimp only
  split
  · exact Ag.some trivial
  · generalize hJ : (spine k).1 = J at hs ⊢
    cases J
    case const Jn us =>
      have hJn : P Jn := hs.1
      dsimp only
      rw [hind Jn hJn]
      refine Ag.bind (hinf Γ _ hΓ hs.1) fun T hT => ?_
      refine Ag.bind (fixArgsK_agree (fun x hx => hw Γ x hΓ hx)
        (fun i d D hd hD => certArgK_agree hw hinf _ _ n hΓ i hd hD) 0 T _ hT hs.2) fun o ho => ?_
      cases o with
      | none => exact Ag.some trivial
      | some Ds =>
        refine Ag.bind (trF_agree hA hsiteAll hpi n Γ _ hΓ (good_foldl_app hs.1 (ho Ds rfl))) fun _ _ => ?_
        exact Ag.some trivial
    all_goals exact Ag.some trivial

end Soulgem.SpecK.Transfer
