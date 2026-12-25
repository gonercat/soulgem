module

public import Soulgem.Theory.Blocks.TheBlocks
public import Soulgem.Theory.Blocks.Typed
public import Soulgem.Theory.Blocks.Values
public import Soulgem.Theory.Blocks.RawTerms
public import Metalean.SubjectReduction

/-! A check that a raw term reads, up to conversion, as a typed term of the theory. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ n : Nat} {E : Env ζ}

def headRed : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n
  | k + 1, _, .app f a =>
    match headRed k f with
    | .lam _ b => headRed k (b.inst a)
    | f' => .app f' a
  | _, _, e => e

abbrev View (ζ : Sigs) (ℓ : Nat) := {n : Nat} → Expr ζ ℓ n → Option (Name × List (Level ℓ) × List (Expr ζ ℓ n))

abbrev Eqs (ℓ : Nat) := List (Level ℓ × Level ℓ)

def all₂ {α β γ : Type} (f : α → β → Option (List γ)) : List α → List β → Option (List γ)
  | [], [] => some []
  | a :: as, b :: bs => (f a b).bind fun x => (all₂ f as bs).map (x ++ ·)
  | _, _ => none

/-- The level equations under which `t` reads as `e`; `k` bounds the depth. -/
def chk (lv : Name → Level ℓ) (V : View ζ ℓ) : Nat → {n : Nat} → Tree → Expr ζ ℓ n → Option (Eqs ℓ)
  | 0, _, _, _ => none
  | k + 1, n, t, e =>
    let e := headRed 64 e
    match V e with
    | some (c, us, as) =>
      match t.spine [] with
      | (.const c' ls, ts) =>
        if c' = c ∧ ls.length = us.length then (all₂ (chk lv V k) ts as).map ((ls.map (·.eval lv)).zip us ++ ·)
        else none
      | _ => none
    | none =>
      match t, e with
      | .bvar i, .var v => if v.val + i + 1 = n then some [] else none
      | .sort l, .sort u => some [(l.eval lv, u)]
      | .pi A b, .forallE A' b' => (chk lv V k A A').bind fun x => (chk lv V k b b').map (x ++ ·)
      | .lam A b, .lam A' b' => (chk lv V k A A').bind fun x => (chk lv V k b b').map (x ++ ·)
      | .app f a, .app f' a' => (chk lv V k f f').bind fun x => (chk lv V k a a').map (x ++ ·)
      | _, _ => none

def Holds {α : Type} (r : Option (List (α × α))) : Prop := ∃ L, r = some L ∧ ∀ p ∈ L, p.1 = p.2

theorem Holds.of {α : Type} {r : Option (List (α × α))} (h1 : r.isSome = true)
    (h2 : (r.getD []).map Prod.fst = (r.getD []).map Prod.snd) : Holds r := by
  obtain ⟨L, rfl⟩ := Option.isSome_iff_exists.mp h1
  exact ⟨L, rfl, fun p hp => List.map_inj_left.mp h2 p hp⟩

theorem Holds.some_append {α : Type} {x : List (α × α)} {r : Option (List (α × α))} (h : Holds (r.map (x ++ ·))) :
    (∀ p ∈ x, p.1 = p.2) ∧ Holds r := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h1
  exact ⟨fun p hp => h2 p (List.mem_append_left _ hp), y, rfl, fun p hp => h2 p (List.mem_append_right _ hp)⟩

theorem Holds.bind_append {α : Type} {q r : Option (List (α × α))} (h : Holds (q.bind fun x => r.map (x ++ ·))) :
    Holds q ∧ Holds r := by
  cases q with
  | none => obtain ⟨_, h, _⟩ := h; cases h
  | some x => exact ⟨⟨x, rfl, h.some_append.1⟩, h.some_append.2⟩

def bvars (ζ : Sigs) (ℓ : Nat) : (n : Nat) → List (Expr ζ ℓ n)
  | 0 => []
  | n + 1 => upBv (bvars ζ ℓ n)

theorem bvars_length : ∀ n, (bvars ζ ℓ n).length = n
  | 0 => rfl
  | n + 1 => by simp [bvars, upBv, bvars_length n]

theorem bvars_get {n i : Nat} {v : Var n} (h : v.val + i + 1 = n) : (bvars ζ ℓ n)[i]? = some (.var v) := by
  induction n generalizing i with
  | zero => exact v.elim0
  | succ n ih =>
    cases i with
    | zero =>
      obtain rfl : v = Fin.last n := Fin.ext (by simpa using h)
      rfl
    | succ i =>
      have := ih (i := i) (v := ⟨v.val, by omega⟩) (by simp; omega)
      simp only [bvars, upBv, List.getElem?_cons_succ, List.getElem?_map, this, Option.map_some, Option.some.injEq]
      rw [← Expr.subst_wk]
      rfl

theorem headRed_sound (hE : EnvWF E) (k : Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {e T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e : T) : E[Γ] ⊢ e ≡ headRed k e : T := by
  induction k generalizing n T with
  | zero => cases e <;> exact h
  | succ k ih =>
    cases e with
    | app f a =>
      obtain ⟨A, B, hf, ha, hT⟩ := h.app_inv
      have h1 := ih hΓ hf
      have h2 : E[Γ] ⊢ .app f a ≡ .app (headRed k f) a : T :=
        (Defeq.app h1 ha).retype hE hΓ h
      simp only [headRed]
      split
      · next A' b hb =>
        rw [hb] at h2
        have h3 := WHRed.beta_defeq hE hΓ h2.right
        exact (h2.trans h3).trans (ih hΓ h3.right)
      · exact h2
    | _ => exact h

def ViewOK (I : Interp ζ ℓ) (V : View ζ ℓ) (E : Env ζ) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e T : Expr ζ ℓ n} {c us as}, E[Γ] ⊢ ok → E[Γ] ⊢ e : T → V e = some (c, us, as) →
    ∃ f, I.const c us = some f ∧ E[Γ] ⊢ appL f.wkClosed as ≡ e : T

theorem Tree.spine_apps (t : Tree) (as : List Tree) : (t.spine as).1.apps (t.spine as).2 = t.apps as := by
  induction t generalizing as with
  | app f a hf => exact hf (a :: as)
  | _ => rfl

theorem appL_congr (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {P : Tree → Expr ζ ℓ n → Prop}
    {as : List Tree} {bs : List (Expr ζ ℓ n)}
    (h : List.Forall₂ (fun a b => ∀ T, E[Γ] ⊢ b : T → ∃ b', P a b' ∧ E[Γ] ⊢ b' ≡ b : T) as bs) :
    ∀ {f f' T}, E[Γ] ⊢ appL f bs : T → (∀ X, E[Γ] ⊢ f : X → E[Γ] ⊢ f' ≡ f : X) →
      ∃ bs', List.Forall₂ P as bs' ∧ E[Γ] ⊢ appL f' bs' ≡ appL f bs : T := by
  induction h with
  | nil => intro f f' T h1 h2; exact ⟨[], .nil, h2 _ h1⟩
  | @cons a b as bs hab _ ih =>
    intro f f' T h1 h2
    obtain ⟨X, hX⟩ := Defeq.appL_head (as := bs) h1
    obtain ⟨A, B, hf, hb, _⟩ := hX.app_inv
    obtain ⟨b', hp, hb'⟩ := hab _ hb
    obtain ⟨bs', h3, h4⟩ := ih (f := .app f b) (f' := .app f' b') h1 fun Y hY =>
      ((Defeq.app (h2 _ hf).symm hb'.symm).retype hE hΓ hY).symm
    exact ⟨b' :: bs', .cons hp h3, h4⟩

theorem all₂_holds {α β γ : Type} {f : α → β → Option (List (γ × γ))} {as : List α} {bs : List β}
    (h : Holds (all₂ f as bs)) : List.Forall₂ (fun a b => Holds (f a b)) as bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact .nil
    | cons => obtain ⟨_, h, _⟩ := h; cases h
  | cons a as ih => cases bs with
    | nil => obtain ⟨_, h, _⟩ := h; cases h
    | cons b bs => exact .cons h.bind_append.1 (ih h.bind_append.2)

theorem zip_eq {α : Type} : {as bs : List α} → as.length = bs.length → (∀ p ∈ as.zip bs, p.1 = p.2) → as = bs
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    obtain rfl : a = b := h (a, b) (by simp)
    exact congrArg (a :: ·) (zip_eq (by simpa using hl) fun p hp => h p (by simp [hp]))

theorem chk_sound (hE : EnvWF E) {I : Interp ζ ℓ} {V : View ζ ℓ} (hV : ViewOK I V E) (k : Nat) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Tree} {e T : Expr ζ ℓ n} (he : E[Γ] ⊢ e : T) (h : Holds (chk I.lv V k t e)) :
    ∃ e', go I noVal (bvars ζ ℓ n) t = some e' ∧ E[Γ] ⊢ e' ≡ e : T := by
  induction k generalizing n T t with
  | zero => obtain ⟨_, h, _⟩ := h; cases h
  | succ k ih =>
    have h0 := headRed_sound hE 64 hΓ he
    suffices H : ∃ e', go I noVal (bvars ζ ℓ n) t = some e' ∧ E[Γ] ⊢ e' ≡ headRed 64 e : T from
      let ⟨e', h1, h2⟩ := H
      ⟨e', h1, h2.trans h0.symm⟩
    have he := h0.right
    unfold chk at h
    revert h he
    generalize headRed 64 e = e
    intro he h
    dsimp only at h
    split at h
    · next c us as hv =>
      split at h
      · next c' ls ts hs =>
        split at h
        · next hc =>
          obtain ⟨rfl, hl⟩ := hc
          obtain ⟨h1, h2⟩ := h.some_append
          have hu := zip_eq (by simpa using hl) h1
          obtain ⟨f, h3, h4⟩ := hV hΓ he hv
          obtain ⟨as', h5, h6⟩ := appL_congr hE hΓ (P := fun a b => go I noVal (bvars ζ ℓ n) a = some b)
            ((all₂_holds h2).imp fun a b hab X hb => ih hΓ hb hab) h4.left fun X hX => hX
          have ht := t.spine_apps []
          rw [hs] at ht
          refine ⟨_, ?_, h6.trans h4⟩
          rw [show t = Tree.apps (.const c' ls) ts from ht.symm]
          exact apps_go I _ _ (by simp only [go, hu, h3, Option.map_some]) h5
        · obtain ⟨_, h, _⟩ := h; cases h
      · obtain ⟨_, h, _⟩ := h; cases h
    · next hv =>
      clear hv
      split at h
      · next i v =>
        split at h
        · next hi => exact ⟨_, bvars_get hi, he⟩
        · obtain ⟨_, h, _⟩ := h; cases h
      · next l u =>
        obtain ⟨_, h1, h2⟩ := h
        cases h1
        have := h2 _ (List.mem_singleton.mpr rfl)
        exact ⟨.sort u, congrArg (fun u => some (Expr.sort u)) this, he⟩
      · next A b A' b' =>
        obtain ⟨h1, h2⟩ := h.bind_append
        obtain ⟨u, v, hA, hb, hT⟩ := he.forallE_ty_inv
        obtain ⟨A₁, g1, e1⟩ := ih hΓ hA h1
        obtain ⟨b₁, g2, e2⟩ := ih (hΓ.snoc ⟨_, hA⟩) hb h2
        have hc : E[Γ] ⊢ .forallE A₁ b₁ ≡ .forallE A' b' : .sort (.imax u v) :=
          (Defeq.forallEDF e1.symm e2.symm (e1.symm.snocConv e2.symm)).symm
        refine ⟨_, ?_, (hc.symm.retype hE hΓ he).symm⟩
        simp only [go, g1, Option.bind_some]
        exact congrArg _ g2
      · next A b A' b' =>
        obtain ⟨h1, h2⟩ := h.bind_append
        obtain ⟨B, ⟨u, hA⟩, hb, hT⟩ := he.lam_inv
        obtain ⟨A₁, g1, e1⟩ := ih hΓ hA h1
        obtain ⟨b₁, g2, e2⟩ := ih (hΓ.snoc ⟨_, hA⟩) hb h2
        have ⟨_, hB⟩ := hb.regular
        have hc := Defeq.lamDF e1.symm hB (e1.symm.snocConv hB) e2.symm (e1.symm.snocConv e2.symm)
        refine ⟨_, ?_, (hc.retype hE hΓ he).symm⟩
        simp only [go, g1, Option.bind_some]
        exact congrArg _ g2
      · next f a f' a' =>
        obtain ⟨h1, h2⟩ := h.bind_append
        obtain ⟨A, B, hf, ha, hT⟩ := he.app_inv
        obtain ⟨f₁, g1, e1⟩ := ih hΓ hf h1
        obtain ⟨a₁, g2, e2⟩ := ih hΓ ha h2
        exact ⟨_, by simp only [go, g1, g2, Option.bind_some, Option.map_some],
          ((Defeq.app e1.symm e2.symm).retype hE hΓ he).symm⟩
      · obtain ⟨_, h, _⟩ := h; cases h

end Soulgem
