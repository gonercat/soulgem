module

public import Soulgem.SpecK.Defs

@[expose] public section

/-! # `AdmitsK` reads its mode only through the profile and `ruled` at the log's heads -/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested

namespace KMode

theorem mem_heads {E : List KDecl} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    {recs : List KRec} (hk : (⟨.inductDecl lps nps tys u, recs⟩ : KDecl) ∈ E) :
    (tys.head?.map (·.name)).getD .anonymous ∈ heads E :=
  List.mem_filterMap.2 ⟨_, hk, rfl⟩

theorem Agree.mono {m m' : KMode} {E F : List KDecl} (h : Agree m m' F) (hs : ∀ k ∈ E, k ∈ F) : Agree m m' E :=
  ⟨h.1, fun n hn => let ⟨k, hk, e⟩ := List.mem_filterMap.1 hn; h.2 n (List.mem_filterMap.2 ⟨k, hs k hk, e⟩)⟩

theorem Agree.init {m m' : KMode} {E : List KDecl} {k : KDecl} (h : Agree m m' (E ++ [k])) : Agree m m' E :=
  h.mono fun _ hk => List.mem_append_left _ hk

theorem Agree.last {m m' : KMode} {E : List KDecl} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    {recs : List KRec} (h : Agree m m' (E ++ [⟨.inductDecl lps nps tys u, recs⟩])) :
    m.ruled ((tys.head?.map (·.name)).getD .anonymous) = m'.ruled ((tys.head?.map (·.name)).getD .anonymous) :=
  h.2 _ (mem_heads (List.mem_append_right _ (List.mem_singleton_self _)))

theorem agree_ofLog {m : KMode} {p : KProfile} {E : List KDecl} (hp : m.prof = p) (hm : m.AgreesOn E = true) :
    Agree m (ofLog p E) E := by
  subst hp
  refine ⟨rfl, fun n hn => ?_⟩
  unfold ruled
  rw [eq_of_beq (List.all_eq_true.mp hm n hn)]
  rfl

end KMode

open KMode

theorem kSmall_agree {m m' : KMode} (hp : m.prof = m'.prof) {tys : List InductiveType}
    (hn : m.ruled ((tys.head?.map (·.name)).getD .anonymous) = m'.ruled ((tys.head?.map (·.name)).getD .anonymous))
    (b : SBlock) (nps : Nat) : kSmall m b tys nps = kSmall m' b tys nps := by
  unfold kSmall; rw [hp, hn]

theorem nestedSmall_agree {m m' : KMode} (hp : m.prof = m'.prof) {n : Name} (hn : m.ruled n = m'.ruled n)
    (b : SBlock) : nestedSmall m b n = nestedSmall m' b n := by
  unfold nestedSmall; rw [hp, hn]

theorem smallRec_agree {m m' : KMode} : ∀ {E : List KDecl}, Agree m m' E → smallRec m E = smallRec m' E
  | [], _ => rfl
  | ⟨d, recs⟩ :: E, h => by
    funext rec c
    have ih := congrFun (congrFun (smallRec_agree (h.mono fun _ hk => List.mem_cons_of_mem _ hk)) rec) c
    simp only [smallRec, smallCond, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]
    cases d with
    | inductDecl lps nps tys u =>
      simp only [kSmall_agree h.1 (h.2 _ (mem_heads List.mem_cons_self)),
        nestedSmall_agree h.1 (h.2 _ (mem_heads List.mem_cons_self)), h.1]
    | _ => rfl

theorem recViewG_agree {m m' : KMode} {E : List KDecl} (h : Agree m m' E) (core : Name → Bool) (rec : List RBlock) :
    recViewG m core E rec = recViewG m' core E rec := by
  unfold recViewG; rw [smallRec_agree h, h.1]

theorem buildE_agree {m m' : KMode} {E : List KDecl} (h : Agree m m' E) (core : Name → Bool) (n : Nat) (env : VEnv)
    (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    buildE m core n E env rec lps nps tys = buildE m' core n E env rec lps nps tys := by
  unfold buildE; rw [recViewG_agree h, h.1]

theorem levelPin_agree {m m' : KMode} {E : List KDecl} (h : Agree m m' E) (core : Name → Bool) (n : Nat) (env : VEnv)
    (rec : List RBlock) (lps : List Name) (tys : List InductiveType) (level : VLevel) :
    LevelPin m core n E env rec lps tys level = LevelPin m' core n E env rec lps tys level := by
  unfold LevelPin; rw [recViewG_agree h, h.1]

theorem nestedE_agree {m m' : KMode} {E : List KDecl} (h : Agree m m' E) (core : Name → Bool) (n : Nat) (env : VEnv)
    (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    nestedE m core n E env rec lps nps tys recs = nestedE m' core n E env rec lps nps tys recs := by
  unfold nestedE; rw [recViewG_agree h, h.1]

theorem recPinG_agree {m m' : KMode} (hp : m.prof = m'.prof) {n : Name} (hn : m.ruled n = m'.ruled n)
    (tr : List Name → Expr → Option VExpr) (b : SBlock) (recs : List KRec) (uv : Nat) (f : VExpr → VExpr) :
    recPinG m tr b recs uv f n = recPinG m' tr b recs uv f n := by
  unfold recPinG; rw [hp, hn]

theorem recPinB_agree {m m' : KMode} (hp : m.prof = m'.prof) {tys : List InductiveType}
    (hn : m.ruled ((tys.head?.map (·.name)).getD .anonymous) = m'.ruled ((tys.head?.map (·.name)).getD .anonymous))
    (tr : List Name → Expr → Option VExpr) (nps : Nat) (b : SBlock) (recs : List KRec) :
    recPinB m tr tys nps b recs = recPinB m' tr tys nps b recs := by
  unfold recPinB
  simp only [kSmall_agree hp hn, recPinG_agree hp hn, hp]

theorem plainPin_agree {m m' : KMode} {E : List KDecl} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} (h : Agree m m' (E ++ [⟨.inductDecl lps nps tys false, recs⟩])) (core : Name → Bool) (n : Nat)
    (env : VEnv) (rec : List RBlock) (b : SBlock) :
    plainPin m core n E env rec lps nps tys recs b = plainPin m' core n E env rec lps nps tys recs b := by
  unfold plainPin; rw [recViewG_agree h, recPinB_agree h.1 h.last, h.1]

theorem nestedPinB_agree {m m' : KMode} (hp : m.prof = m'.prof) {n : Name} (hn : m.ruled n = m'.ruled n)
    (tk : List Name → Expr → Option VExpr) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) :
    nestedPinB m tk recs tr b nuser n = nestedPinB m' tk recs tr b nuser n := by
  unfold nestedPinB; rw [nestedSmall_agree hp hn, hp, hn]

theorem nestedPin_agree {m m' : KMode} {E : List KDecl} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} (h : Agree m m' (E ++ [⟨.inductDecl lps nps tys false, recs⟩])) (core : Name → Bool) (n : Nat)
    (env : VEnv) (rec : List RBlock) (tr : Translated) (b : SBlock) (nuser : Nat) :
    nestedPin m core n E env rec lps nps tys recs tr b nuser = nestedPin m' core n E env rec lps nps tys recs tr b nuser := by
  simp only [nestedPin, recViewG_agree h, nestedPinB_agree h.1 h.last, h.1]

theorem coreRecPinB_agree {m m' : KMode} {E : List KDecl} {k : KDecl} (h : Agree m m' (E ++ [k]))
    (tr : List Name → Expr → Option VExpr) (base : VEnv) :
    coreRecPinB m tr base k.decl k.recs = coreRecPinB m' tr base k.decl k.recs := by
  rcases k with ⟨d, recs⟩
  cases d with
  | inductDecl lps nps tys u =>
    match tys, h with
    | [t], h =>
      have hn : m.ruled t.name = m'.ruled t.name := h.2 _ (mem_heads (List.mem_append_right _ (List.mem_singleton_self _)))
      simp only [coreRecPinB, hn]
    | [], _ => rfl
    | _ :: _ :: _, _ => rfl
  | _ => rfl

theorem AdmitsK.congr {m m' : KMode} {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK m base E env rec) (h : Agree m m' E) : AdmitsK m' base E env rec := by
  rcases m with ⟨p, f⟩
  rcases m' with ⟨p', f'⟩
  have hp : p = p' := h.1
  subst hp
  induction hA with
  | base => exact .base
  | core hA hC hR hL hN ih =>
    rw [recViewG_agree h.init] at hC hR
    rw [coreRecPinB_agree h] at hR
    exact .core (ih h.init) hC hR hL hN
  | defn hA hs hD hW hadd hst hpre hlit heq ih =>
    rw [recViewG_agree h.init] at hD
    exact .defn (ih h.init) hs hD hW hadd hst hpre hlit heq
  | thm hA hD hW hadd hst hpre hlit heq ih =>
    rw [recViewG_agree h.init] at hD
    exact .thm (ih h.init) hD hW hadd hst hpre hlit heq
  | opaq hA hs hD hW hadd hst hpre hlit heq ih =>
    rw [recViewG_agree h.init] at hD
    exact .opaq (ih h.init) hs hD hW hadd hst hpre hlit heq
  | plain hA hb hnn hwf hadd hpin hlet hu hst hpre hlit hpi heq ih =>
    rw [buildE_agree h.init] at hb
    rw [plainPin_agree h] at hpin
    rw [recViewG_agree h.init] at hlet
    exact .plain (ih h.init) hb hnn hwf hadd hpin hlet hu hst hpre hlit hpi heq
  | nested hA hn hax hnn hwf hadd hud hlp hlet hpin hu hst hpre hlit hpi heq ih =>
    rw [nestedE_agree h.init] at hn
    rw [recViewG_agree h.init] at hud hlet
    rw [levelPin_agree h.init] at hlp
    rw [nestedPin_agree h] at hpin
    exact .nested (ih h.init) hn hax hnn hwf hadd hud hlp hlet hpin hu hst hpre hlit hpi heq
  | quotU hA hb he hq hk hr hadd ih => exact .quotU (ih h.init) hb he hq hk hr hadd
  | quotAgain hA hb hq ih => exact .quotAgain (ih h.init) hb hq

theorem admitsK_congr_agrees {m : KMode} {p : KProfile} {base : VEnv} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (hp : m.prof = p) (hm : m.AgreesOn E = true) :
    AdmitsK (ofLog p E) base E env rec ↔ AdmitsK m base E env rec :=
  have h := agree_ofLog hp hm
  ⟨fun hA => hA.congr ⟨h.1.symm, fun n hn => (h.2 n hn).symm⟩, fun hA => hA.congr h⟩

end Soulgem.SpecK
