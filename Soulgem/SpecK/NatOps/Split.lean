module

public import Soulgem.SpecK.NatOps.Seed
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # Checking a certificate link by link (SPECK-NAT section 5, chunking applied to certificates) -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

def splitTrans : VExpr → VExpr → Cert → List (VExpr × VExpr × Cert)
  | l, r, .trans m c₁ c₂ => splitTrans l m c₁ ++ splitTrans m r c₂
  | l, r, c => [(l, r, c)]

def runLeaf (env : VEnv) (cv : Conv) (Γ : List VExpr) (l r : VExpr) (c : Cert) : Option VExpr :=
  ((checkEq env 0 cv.bare cv.fuel Γ l r c).run' (seedCache (cv.seeds Γ l r) cv.work)).toOption

def betaChain : Nat → VExpr → Cert
  | n + 1, .app (.lam _ e) a => .trans (e.inst a) (.beta .refl .refl) (betaChain n (e.inst a))
  | _, _ => .refl

def leafCheck (env : VEnv) (cv : Conv) (Γ : List VExpr) (T : VExpr) : VExpr × VExpr × Cert → Bool :=
  fun (l, r, c) =>
    runLeaf env cv Γ l r c == some T ||
      match runLeaf env cv Γ l r c with
      | some T₁ => [cv.eq Γ T₁ T, betaChain 16 T₁].any fun cT => runLeaf env cv Γ l r (.conv T cT c) == some T
      | none => false

theorem leafCheck_seeds {env : VEnv} {cv cv' : Conv} {Γ : List VExpr} {T l r : VExpr} {c : Cert}
    (hb : cv.bare = cv'.bare) (hf : cv.fuel = cv'.fuel) (hw : cv.work = cv'.work) (he : cv.eq = cv'.eq)
    (hs : cv.seeds Γ l r = cv'.seeds Γ l r) :
    leafCheck env cv Γ T (l, r, c) = leafCheck env cv' Γ T (l, r, c) := by
  simp only [leafCheck, runLeaf, hb, hf, hw, he, hs]

/-- The links of the table's certificate for `l ≡ r` in `Γ`. -/
def chainLeaves (cv : Conv) (Γ : List VExpr) (l r : VExpr) : List (VExpr × VExpr × Cert) :=
  splitTrans l r (cv.eq Γ l r)

/-- Every link of `l ≡ r`'s certificate is accepted at type `T`. -/
def chainOk (env : VEnv) (cv : Conv) (Γ : List VExpr) (l r T : VExpr) : Bool :=
  (chainLeaves cv Γ l r).all (leafCheck env cv Γ T)

def atOk {α : Type} (xs : List α) (p : α → Bool) (k : Nat) : Bool :=
  match xs[k]? with
  | some x => p x
  | none => false

def linkOk (env : VEnv) (cv : Conv) (Γ : List VExpr) (l r T : VExpr) (k : Nat) : Bool :=
  atOk (chainLeaves cv Γ l r) (leafCheck env cv Γ T) k

theorem linkOk_seeds {env : VEnv} {cv cv' : Conv} {Γ : List VExpr} {l r T : VExpr} {k : Nat}
    (hb : cv.bare = cv'.bare) (hf : cv.fuel = cv'.fuel) (hw : cv.work = cv'.work) (he : cv.eq = cv'.eq)
    (hs : ∀ l' r' c, (chainLeaves cv' Γ l r)[k]? = some (l', r', c) → cv.seeds Γ l' r' = cv'.seeds Γ l' r') :
    linkOk env cv Γ l r T k = linkOk env cv' Γ l r T k := by
  unfold linkOk atOk
  have hc : chainLeaves cv Γ l r = chainLeaves cv' Γ l r := by simp only [chainLeaves, he]
  rw [hc]
  cases hx : (chainLeaves cv' Γ l r)[k]? with
  | none => rfl
  | some x =>
    obtain ⟨l', r', c⟩ := x
    exact leafCheck_seeds hb hf hw he (hs l' r' c hx)

theorem all_of_links {α : Type} {xs : List α} {p : α → Bool}
    (h : ∀ k, k < xs.length → atOk xs p k = true) : xs.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := h k hk
  simpa [atOk, List.getElem?_eq_getElem hk] using this

theorem chainOk_of_links {env : VEnv} {cv : Conv} {Γ : List VExpr} {l r T : VExpr} {N : Nat}
    (hN : (chainLeaves cv Γ l r).length = N) (h : ∀ k, k < N → linkOk env cv Γ l r T k = true) :
    chainOk env cv Γ l r T = true :=
  all_of_links fun k hk => by
    have hk' : k < N := hN ▸ hk
    exact h k hk'

variable {env : VEnv} {U : Nat}

theorem splitTrans_sound {cv : Conv} (hcv : ({ cv with fams := [] } : Conv).Sound env) {Γ : List VExpr}
    {T : VExpr} :
    ∀ (c : Cert) (l r : VExpr), (splitTrans l r c).all (leafCheck env cv Γ T) = true →
      env.IsDefEq 0 Γ l r T
  | .trans m c₁ c₂, l, r, h => by
    simp only [splitTrans, List.all_append, Bool.and_eq_true] at h
    exact (splitTrans_sound hcv c₁ l m h.1).trans (splitTrans_sound hcv c₂ m r h.2)
  | .refl, l, r, h => leaf hcv h
  | .symm _, l, r, h => leaf hcv h
  | .sort, l, r, h => leaf hcv h
  | .const, l, r, h => leaf hcv h
  | .app _ _, l, r, h => leaf hcv h
  | .lam _ _, l, r, h => leaf hcv h
  | .pi _ _, l, r, h => leaf hcv h
  | .beta _ _, l, r, h => leaf hcv h
  | .delta _ _, l, r, h => leaf hcv h
  | .conv _ _ _, l, r, h => leaf hcv h
  | .pirr, l, r, h => leaf hcv h
  | .eta, l, r, h => leaf hcv h
  | .nat _, l, r, h => leaf hcv h
  | .natB _, l, r, h => leaf hcv h
where
  leaf {cv : Conv} (hcv : ({ cv with fams := [] } : Conv).Sound env) {Γ : List VExpr} {T l r : VExpr}
      {c : Cert} (h : [(l, r, c)].all (leafCheck env cv Γ T) = true) : env.IsDefEq 0 Γ l r T := by
    have hS := hcv.2.2.2.2 Γ l r
    simp only [List.all_cons, List.all_nil, Bool.and_true, leafCheck, runLeaf, Bool.or_eq_true] at h
    have hb : cv.bare.Sound env := Conv.bare_sound (cv := { cv with fams := [] }) hcv
    rcases h with h | h
    · exact Ok.run_seed ((conv_sound hb cv.fuel).2 Γ l r c) hS (ok_of_toOption (beq_iff_eq.mp h))
    · split at h
      · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
        rcases h with h | h
        · exact Ok.run_seed ((conv_sound hb cv.fuel).2 Γ l r _) hS (ok_of_toOption (beq_iff_eq.mp h))
        · exact Ok.run_seed ((conv_sound hb cv.fuel).2 Γ l r _) hS (ok_of_toOption (beq_iff_eq.mp h))
      · exact absurd h Bool.false_ne_true

theorem chainOk_sound {cv : Conv} (hcv : ({ cv with fams := [] } : Conv).Sound env) {Γ : List VExpr}
    {l r T : VExpr} (h : chainOk env cv Γ l r T = true) : env.IsDefEq 0 Γ l r T :=
  splitTrans_sound hcv _ l r h

end Soulgem.SpecK.NatOps
