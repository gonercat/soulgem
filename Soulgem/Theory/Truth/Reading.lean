module

public import Soulgem.Theory.Truth.SetRep
public import Soulgem.Theory.Typing.Translate
public import Metalean.SetSemantics.Denotation

/-! The translated raw term of a sentence denotes its truth value in Lean. -/

@[expose] public noncomputable section

universe u

namespace Soulgem

open Metalean ZFSet

variable {ζ : Sigs} [Universes.{u}]

structure InterpReads (I : Interp ζ 0) (ε : SemEnv.{u} ζ 0) (r : Nat → ZFSet.{u}) : Prop where
  nat : ∀ {e}, I.const `Nat ([]) = some e → ε[![]]⟦e⟧ = rangeNat r
  zero : ∀ {e}, I.const `Nat.zero ([]) = some e → ε[![]]⟦e⟧ = r 0
  succ : ∀ {e}, I.const `Nat.succ ([]) = some e → ∀ n, Aczel.app ε[![]]⟦e⟧ (r n) = r (n + 1)
  natRec : ∀ {e}, I.const `Nat.rec ([.succ .zero]) = some e →
    ∀ (a : Ty) (z : a.El) (s : Nat → a.El → a.El) (n : Nat),
      Aczel.app (Aczel.app (Aczel.app (Aczel.app ε[![]]⟦e⟧ (Aczel.lam (rangeNat r) fun _ => a.set r))
        (a.rep r z)) ((Ty.fn .nat (.fn a a)).rep r s)) (r n) = a.rep r (Nat.rec z s n)
  false : ∀ {e}, I.const `False ([]) = some e → ε[![]]⟦e⟧ = falsum
  eq : ∀ {e}, I.const `Eq ([.succ .zero]) = some e → ∀ (a : Ty) (x y : a.El),
    Aczel.app (Aczel.app (Aczel.app ε[![]]⟦e⟧ (a.set r)) (a.rep r x)) (a.rep r y) =
      Ty.prop.rep r (x = y)

variable {I : Interp ζ 0} {ε : SemEnv.{u} ζ 0} {r : Nat → ZFSet.{u}}

theorem Ty.go_enc (hI : InterpReads I ε r) : ∀ (a : Ty) {n : Nat} (bv : List (Expr ζ 0 n)) (γ : Slots n) {e},
    go I noVal bv a.enc = some e → ε[![]; γ]⟦e⟧ = a.set r
  | prop, _, _, _, _, h => by
    simp only [enc, go, Option.some.injEq] at h
    subst h
    simp [Expr.denote, RawLevel.eval, set, ZFSet.sort]
  | nat, _, _, _, _, h => by
    simp only [enc, go, List.map_nil, Option.map_eq_some_iff] at h
    obtain ⟨e', h, rfl⟩ := h
    rw [Expr.denote_wkClosed]
    exact hI.nat h
  | fn a b, _, bv, γ, _, h => by
    simp only [enc, go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, h1, B, h2, rfl⟩ := h
    simp only [Expr.denote, a.go_enc hI bv γ h1, b.go_enc hI (upBv bv) _ h2, set]

def Bound (ε : SemEnv.{u} ζ 0) (r : Nat → ZFSet.{u}) {n : Nat} (bv : List (Expr ζ 0 n))
    (γ : Slots n) {Γ : List Ty} (σ : Nat → Nat) (ρ : Vals Γ) : Prop :=
  ∀ a (v : Var Γ a) e, bv[σ v.index]? = some e → ε[![]; γ]⟦e⟧ = a.rep r (ρ a v)

theorem Bound.up {n : Nat} {bv : List (Expr ζ 0 n)} {γ : Slots n} {Γ : List Ty} {σ : Nat → Nat}
    {ρ : Vals Γ} (h : Bound ε r bv γ σ ρ) (x : ZFSet) :
    Bound ε r (upBv bv) (γ.snoc x) (fun i => σ i + 1) ρ := by
  intro a v e he
  simp only [upBv, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨e', he, rfl⟩ := he
  rw [Expr.denote_wk]
  exact h a v e' he

theorem Bound.cons {n : Nat} {bv : List (Expr ζ 0 n)} {γ : Slots n} {Γ : List Ty} {σ : Nat → Nat}
    {ρ : Vals Γ} (h : Bound ε r bv γ σ ρ) {a : Ty} (x : a.El) :
    Bound ε r (upBv bv) (γ.snoc (a.rep r x)) (underBinder σ) (ρ.cons x) := by
  intro b v e he
  cases v with
  | here =>
    simp only [Var.index, underBinder, upBv, List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    simp [Expr.denote, Vals.cons]
  | there v => exact h.up _ b v e he

def Tm.Denotes (I : Interp ζ 0) (ε : SemEnv.{u} ζ 0) (r : Nat → ZFSet.{u})
    {Γ : List Ty} {a : Ty} (t : Tm NoWord Γ a) : Prop :=
  ∀ {n : Nat} (bv : List (Expr ζ 0 n)) (γ : Slots n) (σ : Nat → Nat) (ρ : Vals Γ) {e},
    Bound ε r bv γ σ ρ → go I noVal bv (t.enc σ) = some e → ε[![]; γ]⟦e⟧ = a.rep r (t.eval NoWord.eval ρ)

theorem Tm.Denotes.false (hI : InterpReads I ε r) {Γ : List Ty} :
    Tm.Denotes I ε r (.false (Γ := Γ)) := by
  intro n bv γ σ ρ e hb h
  simp only [enc, go, List.map_nil, Option.map_eq_some_iff] at h
  obtain ⟨e', h, rfl⟩ := h
  rw [Expr.denote_wkClosed, hI.false h]
  simp [Ty.rep, eval]

theorem Tm.Denotes.imp (hr : Function.Injective r) {Γ : List Ty} {p q : Tm NoWord Γ .prop}
    (hp : p.Denotes I ε r) (hq : q.Denotes I ε r) : (Tm.imp p q).Denotes I ε r := by
  intro n bv γ σ ρ e hb h
  simp only [enc, go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨p', h1, q', h2, rfl⟩ := h
  rw [Expr.denote, hp bv γ σ ρ hb h1]
  have hq' x := hq (upBv bv) (γ.snoc x) _ ρ (hb.up x) h2
  refine Ty.pi_rep (fun x _ => ?_) ?_
  · rw [hq']; exact Ty.rep_mem hr (a := .prop) _
  · simp only [hq', Ty.mem_rep_prop, and_true]
    exact ⟨fun h hp => h proof ⟨hp, rfl⟩, fun h x hx => h hx.1⟩

theorem Tm.Denotes.all (hI : InterpReads I ε r) (hr : Function.Injective r) {Γ : List Ty} {a : Ty}
    {p : Tm NoWord (a :: Γ) .prop} (ih : p.Denotes I ε r) : (Tm.all a p).Denotes I ε r := by
  intro n bv γ σ ρ e hb h
  simp only [enc, go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨A, h1, p', h2, rfl⟩ := h
  rw [Expr.denote, a.go_enc hI bv γ h1]
  have hp v := ih (upBv bv) _ _ _ (hb.cons v) h2
  refine Ty.pi_rep (fun x hx => ?_) ⟨fun h v => ?_, fun h x hx => ?_⟩
  · obtain ⟨v, rfl⟩ := ((a.rep_spec hr).2 x).mp hx
    rw [hp]; exact Ty.rep_mem hr (a := .prop) _
  · have := h _ (Ty.rep_mem hr v)
    rw [hp, Ty.mem_rep_prop] at this
    exact this.1
  · obtain ⟨v, rfl⟩ := ((a.rep_spec hr).2 x).mp hx
    rw [hp, Ty.mem_rep_prop]
    exact ⟨h v, rfl⟩

theorem Tm.go_enc (hI : InterpReads I ε r) (hr : Function.Injective r)
    {Γ : List Ty} {a : Ty} (t : Tm NoWord Γ a) : t.Denotes I ε r := by
  induction t with
  | var v => intro n bv γ σ ρ e hb h; exact hb _ v e h
  | app f x hf hx =>
    intro n bv γ σ ρ e hb h
    simp only [enc, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, x', h2, rfl⟩ := h
    rw [Expr.denote, hf bv γ σ ρ hb h1, hx bv γ σ ρ hb h2, Ty.app_rep hr]
    rfl
  | @lam _ a _ t ih =>
    intro n bv γ σ ρ e hb h
    simp only [enc, go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, h1, b, h2, rfl⟩ := h
    rw [Expr.denote, a.go_enc hI bv γ h1]
    exact Ty.lam_rep hr fun v => ih (upBv bv) _ _ _ (hb.cons v) h2
  | zero =>
    intro n bv γ σ ρ e hb h
    simp only [enc, go, List.map_nil, Option.map_eq_some_iff] at h
    obtain ⟨e', h, rfl⟩ := h
    rw [Expr.denote_wkClosed]
    exact hI.zero h
  | succ t ih =>
    intro n bv γ σ ρ e hb h
    simp only [enc, go, List.map_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨s, h1, rfl⟩, t', h2, rfl⟩ := h
    rw [Expr.denote, Expr.denote_wkClosed, ih bv γ σ ρ hb h2]
    exact hI.succ h1 _
  | @natRec _ a z s t hz hs ht =>
    intro n bv γ σ ρ e hb h
    simp only [enc, go, noVal_up, List.map_cons, List.map_nil, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨R, hR, rfl⟩, _, ⟨_, ⟨N, hN, rfl⟩, A, hA, rfl⟩, rfl⟩, z', h1, rfl⟩,
      s', h2, rfl⟩, t', h3, rfl⟩ := h
    simp only [Expr.denote, Expr.denote_wkClosed, hI.nat hN, a.go_enc hI _ _ hA,
      hz bv γ σ ρ hb h1, hs bv γ σ ρ hb h2, ht bv γ σ ρ hb h3]
    exact hI.natRec hR a _ _ _
  | false => exact Tm.Denotes.false hI
  | @eq _ a x y hx hy =>
    intro n bv γ σ ρ e hb h
    simp only [enc, go, List.map_cons, List.map_nil, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨_, ⟨_, ⟨E, hE, rfl⟩, A, hA, rfl⟩, x', h1, rfl⟩, y', h2, rfl⟩ := h
    simp only [Expr.denote, Expr.denote_wkClosed, a.go_enc hI _ _ hA, hx bv γ σ ρ hb h1,
      hy bv γ σ ρ hb h2]
    exact hI.eq hE a _ _
  | not p hp => exact Tm.Denotes.imp hr hp (Tm.Denotes.false hI)
  | imp p q hp hq => exact Tm.Denotes.imp hr hp hq
  | all a p hp => exact Tm.Denotes.all hI hr hp
  | ex a p hp =>
    intro n bv γ σ ρ e hb h
    refine (Tm.Denotes.imp hr (Tm.Denotes.all hI hr (Tm.Denotes.imp hr hp (Tm.Denotes.false hI))) (Tm.Denotes.false hI) bv γ σ ρ hb h).trans ?_
    refine congrArg (Ty.prop.rep r) (propext ⟨fun h => Classical.byContradiction fun hn => ?_, ?_⟩)
    · exact h fun x hx => hn ⟨x, hx⟩
    · exact fun ⟨x, hx⟩ h => h x hx
  | un o | bin o => exact nomatch o

theorem Plain.holds_of_mem (hI : InterpReads I ε r) (hr : Function.Injective r) (φ : Plain) {e}
    (h : go I noVal ([]) φ.tree = some e) {x : ZFSet.{u}} (hx : x ∈ ε[![]]⟦e⟧) : φ.Holds := by
  rw [Tm.go_enc hI hr φ ([]) ![] id .nil (fun _ v => nomatch v) h, Ty.mem_rep_prop] at hx
  exact hx.1

end Soulgem
