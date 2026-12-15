import Soulgem.SpecK.Sound
import Soulgem.SpecK.SubBase
import Soulgem.Model.NestedAdd
import Soulgem.Model.EtaProjCore

/-! # `TrK` from an item's closure to the prefix

The image is shown at the closure's data (`look`, `kv`, `env`, `rec` of the item's own closure, GenItem's pins);
`AdmitsK` consumes `DefImage` at the prefix's. `whnfS` leaves a constant stuck where `look` has no value, so more data
is not free monotonicity. The transfer is locality: on terms whose constants lie in a name set `P` that the closure's
data is closed under, every function the image reads (`whnfS`, `inferW`, `whnfAt`, `whnfK`, `inferK`) gives the
prefix's result, so every `TrK` node is a `TrK` node at the prefix's data (`trK_transfer`).

`P` is closed (`Agree`): each value `look` returns, each iota rule, each constant type `typeOf` returns, each site's
constructor uses names in `P` only, and on `P` the prefix's data equals the closure's. GenItem walks theorem values
for the closure. -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

section
variable (P : Name → Prop)

/-- The constants a literal's constructor form and its type mention. A string literal's root constant is not asked
for: `Agree.rootEq` makes the two sides choose the same root. -/
def GoodL : Literal → Prop
  | .natVal _ => P ``Nat ∧ P ``Nat.zero ∧ P ``Nat.succ
  | .strVal _ => P ``Nat ∧ P ``Nat.zero ∧ P ``Nat.succ ∧ P ``String ∧ P ``Char ∧ P ``List.nil ∧ P ``List.cons ∧
      P ``String.ofList ∧ P ``Char.ofNat

/-- Every constant and projection structure of `e` is in `P`, and its literals' constructor names. -/
def Good : Expr → Prop
  | .const c _ => P c
  | .app f a => Good f ∧ Good a
  | .lam _ t b _ => Good t ∧ Good b
  | .forallE _ t b _ => Good t ∧ Good b
  | .letE _ t v b _ => Good t ∧ Good v ∧ Good b
  | .mdata _ e => Good e
  | .proj S _ e => P S ∧ Good e
  | .lit l => GoodL P l
  | _ => True

def GoodC (Γ : List Expr) : Prop := ∀ A ∈ Γ, Good P A

end

/-- A name's first component. -/
def rootS : Name → Option String
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => rootS p
  | .num p _ => rootS p

/-- The root of a name of two or more components (`none` for one). -/
def rootP : Name → Option String
  | .str p _ => rootS p
  | .num p _ => rootS p
  | .anonymous => none

/-- The names a literal step adds (`LitsIntro`): the families of `standIns` with `litStep` (the literal constants
under `_lit`, `_litq` and `_litv`, and the bound and slots under `_litp`). -/
def IsLitStep (x : Name) : Bool :=
  match rootP x with
  | some r => (standInOf? r).any (·.litStep)
  | none => false

theorem litC?_map {c : Name} {us : List VLevel} (f : VLevel → VLevel) : litC? c (us.map f) = litC? c us := by
  cases us <;> rfl

theorem litC?_some {c : Name} {us : List VLevel} {s : String} (h : litC? c us = some s) :
    (c = litName s ∨ c = litNameQ s ∨ c = litNameV s) ∧ us = [] := by
  unfold litC? at h
  split at h
  · next r s' =>
    cases hf : standInOf? r with
    | none => rw [hf] at h; cases h
    | some f =>
      rw [hf] at h
      have hm := List.mem_of_find?_eq_some hf
      have hr : f.root = r := by simpa using List.find?_some hf
      simp only [standIns, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> subst hr <;> cases h
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr (.inl rfl), rfl⟩
      · exact ⟨.inr (.inr rfl), rfl⟩
  · cases h

theorem litC?_none_of {c : Name} {us : List VLevel} (h : IsLitStep c = false) : litC? c us = none := by
  cases hl : litC? c us with
  | none => rfl
  | some s =>
    rcases (litC?_some hl).1 with rfl | rfl | rfl <;> cases h

theorem toExprK_const (sm : Name → Bool) (c : Name) (us : List VLevel) :
    toExprK sm (.const c us) = match litC? c us with
      | some s => .lit (.strVal s)
      | none => .const c ((unpadV sm c us).map toLevelK) := by
  rfl

section
variable (P : Name → Prop)

/-- `a`'s result, if it has one, is `a'`'s and satisfies `G`. -/
def Ag {α : Type} (G : α → Prop) (a a' : Option α) : Prop := ∀ r, a = some r → a' = some r ∧ G r

end

variable {P : Name → Prop}

/-! ## Good terms stay good -/

theorem good_liftE {n : Nat} : ∀ {e : Expr} {k : Nat}, Good P e → Good P (liftE n e k) := by
  intro e
  induction e <;> intro k h <;> simp_all [liftE, Good]

theorem good_instE_go {v : Expr} (hv : Good P v) : ∀ {b : Expr} {k : Nat}, Good P b → Good P (instE.go v b k) := by
  intro b
  induction b <;> intro k h <;> simp_all [instE.go, Good]
  case bvar i => split <;> (try split) <;> simp_all [Good, good_liftE hv]

theorem good_instE {b v : Expr} (hb : Good P b) (hv : Good P v) : Good P (instE b v) :=
  good_instE_go hv hb

theorem good_instLE {ps : List Name} {us : List Level} : ∀ {e : Expr}, Good P e → Good P (instLE ps us e) := by
  intro e
  induction e <;> intro h <;> simp_all [instLE, Good]

theorem good_spine : ∀ {e : Expr}, Good P e → Good P (spine e).1 ∧ ∀ x ∈ (spine e).2, Good P x := by
  intro e
  induction e <;> intro h <;> simp_all [spine, Good]
  case app f a ihf iha =>
    intro x hx
    rcases hx with hx | hx
    · exact ihf.2 x hx
    · subst hx; exact h.2

theorem good_foldl_app : ∀ {as : List Expr} {f : Expr}, Good P f → (∀ x ∈ as, Good P x) →
    Good P (as.foldl .app f)
  | [], _, hf, _ => hf
  | a :: as, f, hf, has => by
    simp only [List.foldl]
    exact good_foldl_app (show Good P (.app f a) from ⟨hf, has a (by simp)⟩) (fun x hx => has x (by simp [hx]))

theorem good_betaE : ∀ {as : List Expr} {f : Expr}, Good P f → (∀ x ∈ as, Good P x) → Good P (betaE f as)
  | [], f, hf, _ => by cases f <;> simpa [betaE] using hf
  | a :: as, f, hf, has => by
    cases f with
    | lam x t b bi =>
      simp only [betaE]
      exact good_betaE (good_instE hf.2 (has a (by simp))) (fun x hx => has x (by simp [hx]))
    | _ => simp only [betaE]; exact good_foldl_app hf has

theorem good_toConstructor {l : Literal} (h : GoodL P l) : Good P l.toConstructor := by
  cases l with
  | natVal n =>
    obtain ⟨_, hz, hs⟩ := h
    cases n <;> simp_all [Literal.toConstructor, Expr.natLitToConstructor, Expr.natZero, Expr.natSucc, Good, GoodL]
  | strVal s =>
    obtain ⟨hN, hz, hs, _, hC, hn, hc, hm, ho⟩ := h
    simp only [Literal.toConstructor, Expr.strLitToConstructor, Good]
    refine ⟨hm, ?_⟩
    induction s.toList with
    | nil => exact ⟨hn, hC⟩
    | cons c cs ih => exact ⟨⟨⟨hc, hC⟩, ho, hN, hz, hs⟩, ih⟩

/-! ## The combinators of `Ag` -/

theorem Ag.none {α : Type} {G : α → Prop} (a' : Option α) : Ag G none a' := fun _ h => nomatch h

theorem Ag.some {α : Type} {G : α → Prop} {x : α} (h : G x) : Ag G (some x) (some x) :=
  fun _ hr => by cases hr; exact ⟨rfl, h⟩

theorem Ag.bind {α β : Type} {G : α → Prop} {H : β → Prop} {a a' : Option α} {f f' : α → Option β}
    (h : Ag G a a') (hf : ∀ x, G x → Ag H (f x) (f' x)) : Ag H (a >>= f) (a' >>= f') := by
  intro r hr
  cases ha : a with
  | none => rw [ha] at hr; exact nomatch hr
  | some x =>
    rw [ha] at hr
    obtain ⟨h1, h2⟩ := h x ha
    rw [h1]
    exact hf x h2 r hr

theorem Ag.map {α β : Type} {G : α → Prop} {H : β → Prop} {a a' : Option α} (g : α → β)
    (h : Ag G a a') (hg : ∀ x, G x → H (g x)) : Ag H (a.map g) (a'.map g) := by
  intro r hr
  cases ha : a with
  | none => rw [ha] at hr; exact nomatch hr
  | some x =>
    rw [ha] at hr
    obtain ⟨h1, h2⟩ := h x ha
    rw [h1]; simp at hr ⊢; subst hr; exact ⟨rfl, hg x h2⟩

/-! ## The data the image reads, closed in `P` and equal on it -/

/-- The closure's data (unprimed) and the prefix's (primed): equal on `P`, and the closure's closed in `P`. -/
structure Agree (P : Name → Prop) (look look' : Name → Option (List Name × Expr)) (kv kv' : RecView)
    (typeOf typeOf' : Name → Option (List Name × Expr)) (site site' : Name → Option (Name × Nat × Nat)) : Prop where
  lookEq : ∀ c, P c → look' c = look c
  lookGood : ∀ c, P c → ∀ p, look c = some p → Good P p.2
  iotaEq : ∀ c, P c → kv'.iota c = kv.iota c
  iotaGood : ∀ c, P c → ∀ I, kv.iota c = some I → ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2
  ctorEq : ∀ c, P c → kv'.ctor c = kv.ctor c
  smallEq : ∀ c, P c → kv'.small c = kv.small c
  /-- The views share the gate and the quotient's initialization. -/
  coreEq : kv'.core = kv.core
  quotEq : kv'.quotOn = kv.quotOn
  typeOfEq : ∀ c, P c → typeOf' c = typeOf c
  typeOfGood : ∀ c, P c → ∀ p, typeOf c = some p → Good P p.2
  siteEq : ∀ c, P c → site' c = site c
  siteGood : ∀ c, P c → ∀ r, site c = some r → P r.1
  /-- Both sides give every string literal the same root (`litRoot`, read through `typeOf` as `trGo` reads it): what
  `GoodL` asked through the three root names before, now a fact about the two readers. `rootEq_of_qv` gives
  it where neither side holds a `_litq` or `_litv` constant. -/
  rootEq : ∀ s, litRoot (fun c => (typeOf' c).isSome) s = litRoot (fun c => (typeOf c).isSome) s


/-! ## `whnfS` -/

/-- `whnfS`'s third clause as a function of the head and arguments: Defs.lean's text, so `whnfS_succ` is `rfl`. -/
def wBody (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) : Expr × List Expr → Option Expr
  | (.const c us, as) => match look c with
    | some p => whnfS look kv inf n Γ (betaE (instLE p.1 us p.2) as)
    | none => match quotMkPos kv.quotOn c with
      | some k => match as[k]?, as[3]? with
        | some q, some f => do
          let q' ← whnfS look kv inf n Γ q
          match spine q' with
          | (.const cn _, [_, _, a]) =>
            if cn == ``Quot.mk then whnfS look kv inf n Γ ((as.drop (k + 1)).foldl .app (.app f a)) else some e
          | _ => some e
        | _, _ => some e
      | none => match kv.iota c with
        | none => some e
        | some I => match as[I.npre + I.nidx]? with
          | none => some e
          | some m => do
            let m1 ← if I.isK then (kMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m).map (·.getD m) else some m
            let m' ← whnfS look kv inf n Γ m1
            let m'' ← match m' with
              | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
              | .lit l => some l.toConstructor
              | _ => (etaMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m').map (·.getD m')
            match spine m'' with
            | (.const cn _, margs) => match I.rules.find? (·.1 == cn) with
              | some (_, nf, rhs) =>
                if margs.length == I.nparams + nf then
                  whnfS look kv inf n Γ (betaE (instLE I.lps us rhs)
                    (as.take I.npre ++ margs.drop I.nparams ++ as.drop (I.npre + I.nidx + 1)))
                else some e
              | none => some e
            | _ => some e
  | (h@(.lam ..), as@(_ :: _)) => whnfS look kv inf n Γ (betaE h as)
  | (.mdata _ h, as) => whnfS look kv inf n Γ (as.foldl .app h)
  | (.letE _ _ v b _, as@(_ :: _)) => whnfS look kv inf n Γ (as.foldl .app (instE b v))
  | (.proj _ i m, as) => do
    let m' ← whnfS look kv inf n Γ m
    let c ← match m' with
      | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
      | x => some x
    match spine c with
    | (.const cn _, margs) => match kv.ctor cn with
      | some np => match margs[np + i]? with
        | some f => whnfS look kv inf n Γ (as.foldl .app f)
        | none => some e
      | none => some e
    | _ => some e
  | _ => some e

theorem whnfS_succ {look : Name → Option (List Name × Expr)} {kv : RecView} {inf : List Expr → Expr → Option Expr}
    {n : Nat} {Γ : List Expr} {e : Expr} (hm : ∀ d x, e ≠ .mdata d x) (hl : ∀ x t v b nd, e ≠ .letE x t v b nd) :
    whnfS look kv inf (n + 1) Γ e = wBody look kv inf n Γ e (spine e) := by
  cases e with
  | mdata d x => exact absurd rfl (hm d x)
  | letE x t v b nd => exact absurd rfl (hl x t v b nd)
  | _ => rfl

theorem good_getElem? {as : List Expr} {i : Nat} {x : Expr} (has : ∀ y ∈ as, Good P y) (h : as[i]? = some x) :
    Good P x := has x (List.mem_of_getElem? h)

theorem kMajor_agree {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr}
    (hinf : ∀ e, Good P e → Ag (Good P) (inf Γ e) (inf' Γ e)) (hw : ∀ e, Good P e → Ag (Good P) (w e) (w' e))
    {I : IotaK} (hI : ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2) {m : Expr} (hm : Good P m) :
    Ag (fun r => ∀ x, r = some x → Good P x) (kMajor inf w I Γ m) (kMajor inf' w' I Γ m) := by
  unfold kMajor
  refine Ag.bind (hinf m hm) fun a ha => Ag.bind (hw a ha) fun T hT => ?_
  obtain ⟨hh, has⟩ := good_spine hT
  revert hh has
  rcases spine T with ⟨hd, targs⟩
  intro hh has
  refine Ag.some ?_
  intro x hx
  cases hd with
  | const S ls =>
    simp only at hx
    split at hx
    · cases hr : I.rules.head? with
      | none => rw [hr] at hx; exact nomatch hx
      | some r =>
        rw [hr] at hx; simp at hx; subst hx
        exact good_foldl_app (P := P) (hI r (List.mem_of_mem_head? hr)).1
          (fun y hy => has y (List.mem_of_mem_take hy))
    · exact nomatch hx
  | _ => exact nomatch hx

theorem etaMajor_agree {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr}
    (hinf : ∀ e, Good P e → Ag (Good P) (inf Γ e) (inf' Γ e)) (hw : ∀ e, Good P e → Ag (Good P) (w e) (w' e))
    {I : IotaK} (hI : ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2) {m : Expr} (hm : Good P m) :
    Ag (fun r => ∀ x, r = some x → Good P x) (etaMajor inf w I Γ m) (etaMajor inf' w' I Γ m) := by
  unfold etaMajor
  cases hs : I.structLike with
  | false => exact Ag.some (fun x hx => nomatch hx)
  | true =>
    cases hr : I.rules.head? with
    | none => exact Ag.some (fun x hx => nomatch hx)
    | some r =>
      obtain ⟨cn, nf, rhs⟩ := r
      have hcn : P cn := (hI _ (List.mem_of_mem_head? hr)).1
      dsimp only
      split <;> split
      all_goals try exact Ag.some (fun x hx => nomatch hx)
      all_goals
        refine Ag.bind (hinf m hm) fun a ha => Ag.bind (hw a ha) fun T hT => ?_
        obtain ⟨hh, has⟩ := good_spine hT
        revert hh has
        rcases spine T with ⟨hd, targs⟩
        intro hh has
        cases hd with
        | const S ls =>
          dsimp only
          split
          · refine Ag.bind (hinf T hT) fun b hb => Ag.bind (hw b hb) fun s hs => ?_
            refine Ag.some ?_
            intro x hx
            cases s with
            | sort l =>
              simp only at hx
              split at hx
              · exact nomatch hx
              · simp at hx; subst hx
                have hSP : P S := hh
                have base : Good P ((targs.take I.nparams).foldl .app (.const cn ls)) :=
                  good_foldl_app (P := P) hcn (fun y hy => has y (List.mem_of_mem_take hy))
                generalize (targs.take I.nparams).foldl Expr.app (Expr.const cn ls) = acc at base
                generalize List.range nf = l
                induction l generalizing acc with
                | nil => exact base
                | cons j js ih => exact ih (.app acc (.proj S j m)) ⟨base, hSP, hm⟩
            | _ => simp at hx
          · exact Ag.some (fun x hx => nomatch hx)
        | _ => exact Ag.some (fun x hx => nomatch hx)

theorem good_getD {r : Option Expr} {m : Expr} (hr : ∀ x, r = some x → Good P x) (hm : Good P m) :
    Good P (r.getD m) := by
  cases r with
  | none => exact hm
  | some x => exact hr x rfl

set_option hygiene false in
/-- The end of `whnfS`'s projection branch, after the major's constructor form `c` (good, `hc`). -/
macro "proj_final" : tactic => `(tactic| (
    obtain ⟨hh2, has2⟩ := good_spine hc
    revert hh2 has2
    rcases spine c with ⟨hd2, margs⟩
    intro hh2 has2
    cases hd2 with
    | const cn us2 =>
      dsimp only
      rw [hA.ctorEq cn hh2]
      cases hct : kv.ctor cn with
      | none => exact Ag.some he
      | some np =>
        dsimp only
        cases hf : margs[np + i]? with
        | none => exact Ag.some he
        | some f => exact hw _ (good_foldl_app (good_getElem? has2 hf) has)
    | _ => exact Ag.some he))

set_option hygiene false in
/-- The end of `whnfS`'s iota branch, after the major's whnf `m''` (good, `hm''`). -/
macro "iota_final" : tactic => `(tactic| (
    obtain ⟨hh2, has2⟩ := good_spine hm''
    revert hh2 has2
    rcases spine m'' with ⟨hd2, margs⟩
    intro hh2 has2
    cases hd2 with
    | const cn us2 =>
      dsimp only
      cases hf : I.rules.find? (·.1 == cn) with
      | none => exact Ag.some he
      | some r =>
        obtain ⟨cn', nf, rhs⟩ := r
        have hrhs := (hIg _ (List.mem_of_find?_eq_some hf)).2
        dsimp only
        split
        · refine hw _ (good_betaE (good_instLE hrhs) ?_)
          intro y hy
          simp only [List.mem_append] at hy
          rcases hy with (hy | hy) | hy
          · exact has y (List.mem_of_mem_take hy)
          · exact has2 y (List.mem_of_mem_drop hy)
          · exact has y (List.mem_of_mem_drop hy)
        · exact Ag.some he
    | _ => exact Ag.some he))

theorem whnfS_agree {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : Agree P look look' kv kv' typeOf typeOf' site site') {inf inf' : List Expr → Expr → Option Expr}
    (hinf : ∀ Γ e, GoodC P Γ → Good P e → Ag (Good P) (inf Γ e) (inf' Γ e)) :
    ∀ n Γ e, GoodC P Γ → Good P e → Ag (Good P) (whnfS look kv inf n Γ e) (whnfS look' kv' inf' n Γ e) := by
  intro n
  induction n with
  | zero => intro Γ e _ _; exact Ag.none _
  | succ n ih =>
    intro Γ e hΓ he
    have hw : ∀ x, Good P x → Ag (Good P) (whnfS look kv inf n Γ x) (whnfS look' kv' inf' n Γ x) :=
      fun x hx => ih Γ x hΓ hx
    have hinfΓ : ∀ x, Good P x → Ag (Good P) (inf Γ x) (inf' Γ x) := fun x hx => hinf Γ x hΓ hx
    have body : ∀ s : Expr × List Expr, Good P s.1 → (∀ x ∈ s.2, Good P x) →
        Ag (Good P) (wBody look kv inf n Γ e s) (wBody look' kv' inf' n Γ e s) := by
      intro s hh has
      rcases s with ⟨hd, as⟩
      cases hd with
      | const c us =>
        have hc : P c := hh
        simp only [wBody]
        rw [hA.lookEq c hc]
        cases hlk : look c with
        | some p => exact hw _ (good_betaE (good_instLE (hA.lookGood c hc p hlk)) has)
        | none =>
          dsimp only
          rw [hA.quotEq]
          cases hq : quotMkPos kv.quotOn c with
          | some k =>
            dsimp only
            cases hk : as[k]? <;> cases h3 : as[3]? <;> dsimp only
            all_goals try exact Ag.some he
            rename_i q f
            refine Ag.bind (hw q (good_getElem? has hk)) fun q' hq' => ?_
            obtain ⟨hh', has'⟩ := good_spine hq'
            revert hh' has'
            rcases spine q' with ⟨hd', as'⟩
            intro hh' has'
            split
            · rename_i heq
              injection heq with h1 h2
              subst h1 h2
              split
              · exact hw _ (good_foldl_app ⟨good_getElem? has h3, has' _ (by simp)⟩
                  (fun y hy => has y (List.mem_of_mem_drop hy)))
              · exact Ag.some he
            · exact Ag.some he
          | none =>
            dsimp only
            rw [hA.iotaEq c hc]
            cases hI : kv.iota c with
            | none => exact Ag.some he
            | some I =>
              have hIg := hA.iotaGood c hc I hI
              dsimp only
              cases hm : as[I.npre + I.nidx]? with
              | none => exact Ag.some he
              | some m =>
                have hmg := good_getElem? has hm
                dsimp only
                cases hK : I.isK <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                  refine Ag.bind (G := Good P) ?_ fun m1 hm1 => Ag.bind (hw m1 hm1) fun m' hm' => ?_
                all_goals try first
                  | exact Ag.some hmg
                  | exact Ag.map _ (kMajor_agree hinfΓ hw hIg hmg) fun r hr => good_getD hr hmg
                all_goals
                  cases m' with
                  | lit l =>
                    cases l with
                    | strVal s =>
                      dsimp only
                      refine Ag.bind (hw _ (good_toConstructor hm')) fun m'' hm'' => ?_
                      iota_final
                    | natVal v =>
                      dsimp only
                      first
                        | (refine Ag.bind (Ag.some (good_toConstructor hm')) fun m'' hm'' => ?_
                           iota_final)
                        | (have hm'' := good_toConstructor hm'
                           generalize (Literal.natVal v).toConstructor = m'' at hm'' ⊢
                           iota_final)
                  | _ =>
                    dsimp only
                    refine Ag.bind (Ag.map _ (etaMajor_agree hinfΓ hw hIg hm') fun r hr => good_getD hr hm')
                      fun m'' hm'' => ?_
                    iota_final
      | lam x t b bi =>
        cases as with
        | nil => exact Ag.some he
        | cons a as => simp only [wBody]; exact hw _ (good_betaE hh has)
      | mdata d h => simp only [wBody]; exact hw _ (good_foldl_app hh has)
      | letE x t v b nd =>
        cases as with
        | nil => exact Ag.some he
        | cons a as => simp only [wBody]; exact hw _ (good_foldl_app (good_instE hh.2.2 hh.2.1) has)
      | proj S i m =>
        simp only [wBody]
        refine Ag.bind (hw m hh.2) fun m' hm' => ?_
        cases m' with
        | lit l =>
          cases l with
          | strVal s =>
            dsimp only
            refine Ag.bind (hw _ (good_toConstructor hm')) fun c hc => ?_
            proj_final
          | natVal v =>
            dsimp only
            first
              | (refine Ag.bind (Ag.some hm') fun c hc => ?_
                 proj_final)
              | (have hc := hm'
                 generalize Expr.lit (Literal.natVal v) = c at hc ⊢
                 proj_final)
        | _ =>
          dsimp only
          first
            | (refine Ag.bind (Ag.some hm') fun c hc => ?_
               proj_final)
            | (have hc := hm'
               proj_final)
      | _ => exact Ag.some he
    cases e with
    | mdata d x => simp only [whnfS]; exact ih Γ x hΓ he
    | letE x t v b nd => simp only [whnfS]; exact ih Γ _ hΓ (good_instE he.2.2 he.2.1)
    | _ =>
      rw [whnfS_succ (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
        whnfS_succ (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)]
      exact body _ (good_spine he).1 (good_spine he).2

theorem Ag.refl {α : Type} {G : α → Prop} {a : Option α} (h : ∀ x, a = Option.some x → G x) : Ag G a a :=
  fun r hr => ⟨hr, h r hr⟩

/-! ## `inferW` -/

section
variable {w w' : List Expr → Expr → Option Expr} {Γ : List Expr}

theorem asSort_agree (hw : ∀ x, Good P x → Ag (Good P) (w Γ x) (w' Γ x)) {e : Expr} (he : Good P e) :
    Ag (fun _ => True) (asSort w Γ e) (asSort w' Γ e) := by
  intro u h
  unfold asSort at h ⊢
  cases hwe : w Γ e with
  | none => rw [hwe] at h; exact nomatch h
  | some x =>
    rw [hwe] at h
    rw [(hw e he x hwe).1]
    exact ⟨h, trivial⟩

theorem instParamsK_agree (hw : ∀ x, Good P x → Ag (Good P) (w Γ x) (w' Γ x)) :
    ∀ (as : List Expr) {ty : Expr}, Good P ty → (∀ a ∈ as, Good P a) →
      Ag (Good P) (instParamsK w Γ ty as) (instParamsK w' Γ ty as)
  | [], ty, hty, _ => by simp only [instParamsK]; exact Ag.some hty
  | a :: as, ty, hty, has => by
    intro r h
    simp only [instParamsK] at h ⊢
    cases hwt : w Γ ty with
    | none => rw [hwt] at h; exact nomatch h
    | some x =>
      rw [hwt] at h
      obtain ⟨h1, hg⟩ := hw ty hty x hwt
      rw [h1]
      cases x with
      | forallE n d b bi =>
        exact instParamsK_agree hw as (good_instE hg.2 (has a (by simp))) (fun y hy => has y (by simp [hy])) r h
      | _ => exact nomatch h

theorem fieldTypeK_agree (hw : ∀ x, Good P x → Ag (Good P) (w Γ x) (w' Γ x)) {S : Name} (hS : P S) {e : Expr}
    (he : Good P e) : ∀ (k : Nat) {ty : Expr} {j : Nat}, Good P ty →
      Ag (Good P) (fieldTypeK w Γ S e ty j k) (fieldTypeK w' Γ S e ty j k)
  | 0, ty, j, hty => by
    intro r h
    simp only [fieldTypeK] at h ⊢
    cases hwt : w Γ ty with
    | none => rw [hwt] at h; exact nomatch h
    | some x =>
      rw [hwt] at h
      obtain ⟨h1, hg⟩ := hw ty hty x hwt
      rw [h1]
      cases x with
      | forallE n d b bi => cases h; exact ⟨rfl, hg.1⟩
      | _ => exact nomatch h
  | k + 1, ty, j, hty => by
    intro r h
    simp only [fieldTypeK] at h ⊢
    cases hwt : w Γ ty with
    | none => rw [hwt] at h; exact nomatch h
    | some x =>
      rw [hwt] at h
      obtain ⟨h1, hg⟩ := hw ty hty x hwt
      rw [h1]
      cases x with
      | forallE n d b bi =>
        exact fieldTypeK_agree hw hS he k (good_instE hg.2 (show Good P (.proj S j e) from ⟨hS, he⟩)) r h
      | _ => exact nomatch h

end

theorem goodC_cons {Γ : List Expr} {t : Expr} (hΓ : GoodC P Γ) (ht : Good P t) : GoodC P (t :: Γ) :=
  fun A hA => by
    cases hA with
    | head => exact ht
    | tail _ h => exact hΓ A h

theorem inferW_agree {w w' : List Expr → Expr → Option Expr} {small small' : Name → Bool}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hsm : ∀ c, P c → small' c = small c) (hty : ∀ c, P c → typeOf' c = typeOf c)
    (htyg : ∀ c, P c → ∀ p, typeOf c = some p → Good P p.2) (hsite : ∀ c, P c → site' c = site c)
    (hsiteg : ∀ c, P c → ∀ r, site c = some r → P r.1)
    (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x)) :
    ∀ n Γ e, GoodC P Γ → Good P e →
      Ag (Good P) (inferW w small typeOf site n Γ e) (inferW w' small' typeOf' site' n Γ e) := by
  intro n
  induction n with
  | zero => intro Γ e _ _; exact Ag.none _
  | succ n ih =>
    intro Γ e hΓ he
    cases e with
    | bvar i =>
      simp only [inferW]
      refine Ag.map _ (Ag.refl (G := fun A => Good P A) fun A hA => hΓ A (List.mem_of_getElem? hA)) ?_
      exact fun A hA => good_liftE hA
    | sort u => exact Ag.some trivial
    | const c us =>
      have hc : P c := he
      simp only [inferW]
      rw [hty c hc]
      have hpad : padL small' c Level.zero us = padL small c Level.zero us := by
        unfold padL; rw [hsm c hc]
      rw [hpad]
      exact Ag.map _ (Ag.refl (G := fun p => Good P p.2) fun p hp => htyg c hc p hp) fun p hp => good_instLE hp
    | app f a =>
      simp only [inferW]
      refine Ag.bind (ih Γ f hΓ he.1) fun T hT => Ag.bind (hw Γ T hΓ hT) fun x hx => ?_
      cases x with
      | forallE _ _ b _ => exact Ag.some (good_instE hx.2 he.2)
      | _ => exact Ag.none _
    | lam x t b bi =>
      simp only [inferW]
      exact Ag.bind (ih (t :: Γ) b (goodC_cons hΓ he.1) he.2) fun B hB => Ag.some ⟨he.1, hB⟩
    | forallE x t b bi =>
      simp only [inferW]
      have hΓ' := goodC_cons hΓ he.1
      exact Ag.bind (ih Γ t hΓ he.1) fun T hT =>
        Ag.bind (asSort_agree (fun y hy => hw Γ y hΓ hy) hT) fun u _ =>
          Ag.bind (ih (t :: Γ) b hΓ' he.2) fun B hB =>
            Ag.bind (asSort_agree (fun y hy => hw (t :: Γ) y hΓ' hy) hB) fun v _ => Ag.some trivial
    | letE x t v b nd =>
      simp only [inferW]
      exact ih Γ _ hΓ (good_instE he.2.2 he.2.1)
    | mdata d e =>
      simp only [inferW]
      exact ih Γ e hΓ he
    | lit l =>
      cases l with
      | natVal v => exact Ag.some (show P ``Nat from he.1)
      | strVal s => exact Ag.some (show P ``String from he.2.2.2.1)
    | proj S i e =>
      have hS : P S := he.1
      simp only [inferW]
      refine Ag.bind (ih Γ e hΓ he.2) fun T hT => Ag.bind (hw Γ T hΓ hT) fun T' hT' => ?_
      obtain ⟨hh, has⟩ := good_spine hT'
      revert hh has
      rcases spine T' with ⟨hd, as⟩
      intro hh has
      cases hd with
      | const S' us =>
        dsimp only
        refine Ag.bind (Ag.refl (G := fun _ => True) fun _ _ => trivial) fun _ _ => ?_
        rw [hsite S hS]
        refine Ag.bind (Ag.refl (G := fun r => P r.1) fun r hr => hsiteg S hS r hr) fun r hr => ?_
        obtain ⟨cn, np, ni⟩ := r
        dsimp only
        refine Ag.bind (Ag.refl (G := fun _ => True) fun _ _ => trivial) fun _ _ => ?_
        rw [hty cn hr]
        refine Ag.bind (Ag.refl (G := fun p => Good P p.2) fun p hp => htyg cn hr p hp) fun p hp => ?_
        obtain ⟨lps, cty⟩ := p
        dsimp only
        refine Ag.bind (instParamsK_agree (fun y hy => hw Γ y hΓ hy) _ (good_instLE hp)
          (fun y hy => has y (List.mem_of_mem_take hy))) fun ty hty' => ?_
        exact fieldTypeK_agree (fun y hy => hw Γ y hΓ hy) hS he.2 i hty'
      | _ => exact Ag.none _
    | _ => exact Ag.none _

/-! ## `whnfAt`, `whnfK`, `inferK` -/

theorem whnfAt_agree {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : Agree P look look' kv kv' typeOf typeOf' site site') :
    ∀ d n Γ e, GoodC P Γ → Good P e →
      Ag (Good P) (whnfAt look kv typeOf site d n Γ e) (whnfAt look' kv' typeOf' site' d n Γ e) := by
  intro d
  induction d with
  | zero => intro n; exact whnfS_agree hA (fun _ _ _ _ => Ag.none _) n
  | succ d ih =>
    intro n
    exact whnfS_agree hA (inferW_agree (fun c hc => hA.smallEq c hc) hA.typeOfEq hA.typeOfGood hA.siteEq
      hA.siteGood (fun Γ x hΓ hx => ih n Γ x hΓ hx) n) n

theorem whnfK_agree {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : Agree P look look' kv kv' typeOf typeOf' site site') (n : Nat) {Γ : List Expr} {e : Expr}
    (hΓ : GoodC P Γ) (he : Good P e) :
    Ag (Good P) (whnfK look kv typeOf site n Γ e) (whnfK look' kv' typeOf' site' n Γ e) :=
  whnfAt_agree hA n n Γ e hΓ he

theorem inferK_agree {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : Agree P look look' kv kv' typeOf typeOf' site site') (n : Nat) {Γ : List Expr} {e : Expr}
    (hΓ : GoodC P Γ) (he : Good P e) :
    Ag (Good P) (inferK look kv typeOf site n Γ e) (inferK look' kv' typeOf' site' n Γ e) :=
  inferW_agree (fun c hc => hA.smallEq c hc) hA.typeOfEq hA.typeOfGood hA.siteEq hA.siteGood
    (fun _ _ hΓ hx => whnfK_agree hA n hΓ hx) n Γ e hΓ he

/-! ## `TrK` and `DefImage` -/

/-- A name the two `typeOf` readings agree on is absent from both or neither (the absence premises of `TrK.litStrQ`
and `litStrV`). -/
theorem constants_none_of_typeOf {sm sm' : Name → Bool} {env env' : VEnv} {c : Name}
    (h : typeOfEnvV sm' env' c = typeOfEnvV sm env c) (hc : env.constants c = none) : env'.constants c = none := by
  unfold typeOfEnvV at h
  rw [hc] at h
  cases h' : env'.constants c with
  | none => rfl
  | some _ => rw [h'] at h; cases h

/-! ### Literal roots: what `Agree.rootEq` gives and where it comes from -/

theorem typeOfEnvV_isSome (sm : Name → Bool) (env : VEnv) (c : Name) :
    (typeOfEnvV sm env c).isSome = (env.constants c).isSome := by
  simp only [typeOfEnvV, Option.isSome_map]

theorem none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some _ => cases h

theorem litName_ne_litNameQ (s t : String) : litName s ≠ litNameQ t := by
  intro h; injection h with h1; injection h1 with _ h2; exact absurd h2 (by decide)

theorem litName_ne_litNameV (s t : String) : litName s ≠ litNameV t := by
  intro h; injection h with h1; injection h1 with _ h2; exact absurd h2 (by decide)

theorem litNameQ_ne_litNameV (s t : String) : litNameQ s ≠ litNameV t := by
  intro h; injection h with h1; injection h1 with _ h2; exact absurd h2 (by decide)

/-- With no `_litq` and no `_litv` constant for `s`, the root is `_lit` whether or not `_lit s` is present. -/
theorem litRoot_of_qv {has : Name → Bool} {s : String} (hq : has (litNameQ s) = false)
    (hv : has (litNameV s) = false) : litRoot has s = litName s := by
  unfold litRoot
  cases has (litName s) <;> simp [hq, hv]

/-- Two readers with no `_litq` or `_litv` constant choose the same root for every literal. -/
theorem rootEq_of_qv {has has' : Name → Bool} (h : ∀ s, has (litNameQ s) = false ∧ has (litNameV s) = false)
    (h' : ∀ s, has' (litNameQ s) = false ∧ has' (litNameV s) = false) (s : String) :
    litRoot has' s = litRoot has s := by
  rw [litRoot_of_qv (h s).1 (h s).2, litRoot_of_qv (h' s).1 (h' s).2]

/-- A `_litq` root on one side is a `_litq` root on the other, so `_lit s` is absent there too. -/
theorem root_q {has has' : Name → Bool} {s : String} (hr : litRoot has' s = litRoot has s)
    (h0 : has (litName s) = false) (hq : has (litNameQ s) = true) : has' (litName s) = false := by
  have h1 : litRoot has s = litNameQ s := by unfold litRoot; simp [h0, hq]
  cases h : has' (litName s) with
  | false => rfl
  | true =>
    have h2 : litRoot has' s = litName s := by unfold litRoot; simp [h]
    exact absurd (h2.symm.trans (hr.trans h1)) (litName_ne_litNameQ s s)

/-- A `_litv` root on one side is a `_litv` root on the other. -/
theorem root_v {has has' : Name → Bool} {s : String} (hr : litRoot has' s = litRoot has s)
    (h0 : has (litName s) = false) (hq : has (litNameQ s) = false) (hv : has (litNameV s) = true) :
    has' (litName s) = false ∧ has' (litNameQ s) = false := by
  have h1 : litRoot has s = litNameV s := by unfold litRoot; simp [h0, hq, hv]
  have hr' := hr.trans h1
  cases h : has' (litName s) with
  | true =>
    have h2 : litRoot has' s = litName s := by unfold litRoot; simp [h]
    exact absurd (h2.symm.trans hr') (litName_ne_litNameV s s)
  | false =>
    refine ⟨rfl, ?_⟩
    cases hq' : has' (litNameQ s) with
    | false => rfl
    | true =>
      have h2 : litRoot has' s = litNameQ s := by unfold litRoot; simp [h, hq']
      exact absurd (h2.symm.trans hr') (litNameQ_ne_litNameV s s)

/-- Every `TrK` node at the closure's data is a node at the prefix's, on terms and kernel contexts in `P`: the
typing premises move by `env ≤ env'` (`HasType.mono`, `IsType.mono`); a constant's padding by `smallEq`; a
projection's `inferK` and `whnfK` by `inferK_agree` and `whnfK_agree`, its site by `hsite`/`hsiteAll`; a literal's
Nat block by `hnat`. -/
theorem trK_transfer {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView} {env env' : VEnv}
    {rec rec' : List RBlock} {Us : List Name} {U : Nat}
    (hA : Agree P look look' kv kv' (typeOfEnvV kv.small env) (typeOfEnvV kv'.small env') (siteInfo kv.core rec)
      (siteInfo kv'.core rec'))
    (henv : env ≤ env') (hnat : NatRec rec → NatRec rec')
    (hsite : ∀ S, P S → siteOf kv'.core rec' S = siteOf kv.core rec S) (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S)
    {Γk : List Expr} {Γ : List VExpr} {e : Expr} {e' : VExpr} (h : TrK look kv env rec Us U Γk Γ e e') :
    GoodC P Γk → Good P e → TrK look' kv' env' rec' Us U Γk Γ e e' := by
  induction h with
  | bvar hi => intro _ _; exact .bvar hi
  | sort hu => intro _ _; exact .sort hu
  | @const Γk Γ c us us' hc hus hsm =>
    intro _ he
    have hP : P c := he
    have hsmc : kv'.small c = kv.small c := hA.smallEq c hP
    have hpad : padL kv'.small c VLevel.zero us' = padL kv.small c VLevel.zero us' := by
      unfold padL; rw [hsmc]
    rw [← hpad]
    refine .const ?_ hus ?_
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hc
      exact Option.isSome_iff_exists.mpr ⟨ci, henv.constants hci⟩
    · intro hs
      obtain ⟨ci, hci, hu⟩ := hsm (hsmc ▸ hs)
      exact ⟨ci, henv.constants hci, hu⟩
  | app hf ha _ _ ihf iha =>
    intro hΓ he
    exact .app (hf.mono henv) (ha.mono henv) (ihf hΓ he.1) (iha hΓ he.2)
  | lam ht _ _ iht ihb =>
    intro hΓ he
    exact .lam (ht.mono henv) (iht hΓ he.1) (ihb (goodC_cons hΓ he.1) he.2)
  | forallE ht hb _ _ iht ihb =>
    intro hΓ he
    exact .forallE (ht.mono henv) (hb.mono henv) (iht hΓ he.1) (ihb (goodC_cons hΓ he.1) he.2)
  | letE ht hv _ _ _ iht ihv ihb =>
    intro hΓ he
    exact .letE (ht.mono henv) (hv.mono henv) (iht hΓ he.1) (ihv hΓ he.2.1) (ihb hΓ (good_instE he.2.2 he.2.1))
  | litNat hn => intro _ _; exact .litNat (hnat hn)
  | litStr h => intro _ _; exact .litStr (henv.1 h)
  | @litStrQ _ _ s h0 h =>
    intro _ _
    have hr := hA.rootEq s
    simp only [typeOfEnvV_isSome] at hr
    exact .litStrQ (none_of_isSome_false (root_q hr (by rw [h0]; rfl) (by rw [h]; rfl))) (henv.1 h)
  | @litStrV _ _ s h0 hq h =>
    intro _ _
    have hr := hA.rootEq s
    simp only [typeOfEnvV_isSome] at hr
    have hv := root_v hr (by rw [h0]; rfl) (by rw [hq]; rfl) (by rw [h]; rfl)
    exact .litStrV (none_of_isSome_false hv.1) (none_of_isSome_false hv.2) (henv.1 h)
  | mdata _ ih =>
    intro hΓ he
    exact .mdata (ih hΓ he)
  | proj _ hinf hwh _ hsp hst hi hls hps hte hti hnp ihe ihT =>
    intro hΓ he
    have hS := he.1
    obtain ⟨hinf', hTk⟩ := inferK_agree hA _ hΓ he.2 _ hinf
    obtain ⟨hwh', hT⟩ := whnfK_agree hA _ hΓ hTk _ hwh
    exact .proj (ihe hΓ he.2) hinf' hwh' (ihT hΓ hT) hsp ((hsite _ hS).trans hst) hi hls hps (hte.mono henv)
      (hti.mono henv) (fun hp => (hnp hp).mono henv)
  | projM _ hinf hwh _ hsp hst hi hls hps hte hti hnp ihe ihT =>
    intro hΓ he
    have hS := he.1
    obtain ⟨hinf', hTk⟩ := inferK_agree hA _ hΓ he.2 _ hinf
    obtain ⟨hwh', hT⟩ := whnfK_agree hA _ hΓ hTk _ hwh
    exact .projM (ihe hΓ he.2) hinf' hwh' (ihT hΓ hT) hsp ((hsiteAll _ hS).trans hst) hi hls hps (hte.mono henv)
      (hti.mono henv) (fun hp => (hnp hp).mono henv)
  | projPi _ hinf hwh _ hsp hst hi hls hps hte hti ihe ihT =>
    intro hΓ he
    have hS := he.1
    obtain ⟨hinf', hTk⟩ := inferK_agree hA _ hΓ he.2 _ hinf
    obtain ⟨hwh', hT⟩ := whnfK_agree hA _ hΓ hTk _ hwh
    exact .projPi (ihe hΓ he.2) hinf' hwh' (ihT hΓ hT) hsp ((hpi _ hS).trans hst) hi hls hps (hte.mono henv)
      (hti.mono henv)

/-- The image at the closure's data is the image at the prefix's: `DefImage` moves under the same hypotheses, for an
item whose type and value lie in `P`. -/
theorem defImage_transfer {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView} {env env' : VEnv}
    {rec rec' : List RBlock}
    (hA : Agree P look look' kv kv' (typeOfEnvV kv.small env) (typeOfEnvV kv'.small env') (siteInfo kv.core rec)
      (siteInfo kv'.core rec'))
    (henv : env ≤ env') (hnat : NatRec rec → NatRec rec')
    (hsite : ∀ S, P S → siteOf kv'.core rec' S = siteOf kv.core rec S) (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S)
    {n : Name} {lps : List Name} {ty val : Expr} {ci : VDefVal} (hty : Good P ty) (hval : Good P val) :
    DefImage look kv env rec n lps ty val ci → DefImage look' kv' env' rec' n lps ty val ci := by
  intro ⟨h1, h2, h3, h4⟩
  have hnil : GoodC P [] := fun _ h => nomatch h
  exact ⟨h1, h2, trK_transfer hA henv hnat hsite hsiteAll hpi h3 hnil hty,
    trK_transfer hA henv hnat hsite hsiteAll hpi h4 hnil hval⟩

#print axioms trK_transfer
#print axioms defImage_transfer
#print axioms whnfS_agree


/-! ## `buildK` at agreeing data

A block's record built at the closure's data is the record built at the prefix's, when the block's stated types
and constructor types lie in `P`: `buildK` reads `look`, `kv`, `typeOf` and `rec` only through `trF` (`trGo`),
`whnfK`, `inferK` (`sortOfK`) and `siteInfo`, the same reads as `TrK`, so the congruences above carry it. -/

section
variable {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
  {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
  {rec rec' : List RBlock}

theorem Ag.mapM {α β : Type} {G : β → Prop} {f f' : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, Ag G (f x) (f' x)) → Ag (fun rs => ∀ r ∈ rs, G r) (l.mapM f) (l.mapM f')
  | [], _ => by simp only [List.mapM_nil]; exact Ag.some (fun _ h => nomatch h)
  | x :: l, h => by
    simp only [List.mapM_cons]
    exact Ag.bind (h x (by simp)) fun y hy =>
      Ag.bind (Ag.mapM l fun z hz => h z (by simp [hz])) fun ys hys =>
        Ag.some (fun r hr => by
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact hy
          · exact hys r hr)

theorem Ag.true {α : Type} (a : Option α) : Ag (fun _ => True) a a := Ag.refl fun _ _ => trivial

theorem goodC_append {xs Γ : List Expr} (hxs : ∀ x ∈ xs, Good P x) (hΓ : GoodC P Γ) :
    GoodC P (xs.reverse ++ Γ) := by
  intro A hA
  simp only [List.mem_append, List.mem_reverse] at hA
  rcases hA with h | h
  · exact hxs A h
  · exact hΓ A h

theorem good_dropPis : ∀ (n : Nat) {e x : Expr}, Good P e → dropPis n e = some x → Good P x
  | 0, e, x, he, h => by simp only [dropPis, Option.some.injEq] at h; exact h ▸ he
  | n + 1, .forallE _ _ b _, x, he, h => by simp only [dropPis] at h; exact good_dropPis n he.2 h

theorem trGo_agree (hA : Agree P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {Us : List Name} {n : Nat}
    {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ x, GoodC P Γ → Good P x → Ag (fun _ => True) (tr Γ x) (tr' Γ x)) :
    ∀ (e : Expr) {Γ : List Expr}, GoodC P Γ → Good P e →
      Ag (fun _ => True) (trGo look kv typeOf rec Us n tr Γ e) (trGo look' kv' typeOf' rec' Us n tr' Γ e)
  | .bvar _, _, _, _ => by simp only [trGo]; exact Ag.true _
  | .fvar _, _, _, _ => by simp only [trGo]; exact Ag.none _
  | .mvar _, _, _, _ => by simp only [trGo]; exact Ag.none _
  | .sort _, _, _, _ => by simp only [trGo]; exact Ag.true _
  | .lit (.natVal _), _, _, _ => by simp only [trGo, litImage]; exact Ag.true _
  | .lit (.strVal s), _, _, _ => by
    simp only [trGo, litImage, hA.rootEq s]
    exact Ag.true _
  | .const c _, _, _, he => by
    have hs : kv'.small c = kv.small c := hA.smallEq c he
    simp only [trGo, padL, hs]
    exact Ag.true _
  | .app f a, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agree hA hsiteAll hpi htr f hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agree hA hsiteAll hpi htr a hΓ he.2) fun _ _ => Ag.true _
  | .lam _ t b _, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agree hA hsiteAll hpi htr t hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agree hA hsiteAll hpi htr b (goodC_cons hΓ he.1) he.2) fun _ _ => Ag.true _
  | .forallE _ t b _, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agree hA hsiteAll hpi htr t hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agree hA hsiteAll hpi htr b (goodC_cons hΓ he.1) he.2) fun _ _ => Ag.true _
  | .mdata _ e, Γ, hΓ, he => by
    simp only [trGo]
    exact trGo_agree hA hsiteAll hpi htr e hΓ he
  | .letE _ t v b _, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agree hA hsiteAll hpi htr t hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agree hA hsiteAll hpi htr v hΓ he.2.1) fun _ _ =>
        htr Γ _ hΓ (good_instE he.2.2 he.2.1)
  | .proj S _ e, Γ, hΓ, he => by
    simp only [trGo]
    refine Ag.bind (trGo_agree hA hsiteAll hpi htr e hΓ he.2) fun _ _ => ?_
    refine Ag.bind (inferK_agree hA n hΓ he.2) fun Tk hTk => ?_
    refine Ag.bind (whnfK_agree hA n hΓ hTk) fun T hT => ?_
    refine Ag.bind (htr Γ T hΓ hT) fun _ _ => ?_
    rw [hsiteAll S he.1, hpi S he.1]
    exact Ag.true _

theorem trF_agree (hA : Agree P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {Us : List Name} :
    ∀ (n : Nat) (Γ : List Expr) (e : Expr), GoodC P Γ → Good P e →
      Ag (fun _ => True) (trF look kv typeOf rec Us n Γ e) (trF look' kv' typeOf' rec' Us n Γ e)
  | 0, _, _, _, _ => by simp only [trF]; exact Ag.none _
  | n + 1, Γ, e, hΓ, he => by
    simp only [trF]
    exact trGo_agree hA hsiteAll hpi (fun Γ x hΓ hx => trF_agree hA hsiteAll hpi n Γ x hΓ hx) e hΓ he

theorem trTel_agree {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ x, GoodC P Γ → Good P x → Ag (fun _ => True) (tr Γ x) (tr' Γ x)) :
    ∀ (ds : List Expr) {Γ : List Expr}, GoodC P Γ → (∀ d ∈ ds, Good P d) →
      Ag (fun _ => True) (trTel tr Γ ds) (trTel tr' Γ ds)
  | [], _, _, _ => by simp only [trTel]; exact Ag.true _
  | d :: ds, Γ, hΓ, hds => by
    simp only [trTel]
    have hd : Good P d := hds d (by simp)
    exact Ag.bind (htr Γ d hΓ hd) fun _ _ =>
      Ag.bind (trTel_agree htr ds (goodC_cons hΓ hd) fun y hy => hds y (by simp [hy])) fun _ _ => Ag.true _

theorem teleK_agree {w w' : List Expr → Expr → Option Expr}
    (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x)) :
    ∀ (n : Nat) (Γ : List Expr) (e : Expr), GoodC P Γ → Good P e →
      Ag (fun p : List Expr × Level => ∀ d ∈ p.1, Good P d) (teleK w n Γ e) (teleK w' n Γ e)
  | 0, _, _, _, _ => by simp only [teleK]; exact Ag.none _
  | n + 1, Γ, e, hΓ, he => by
    intro r hr
    simp only [teleK] at hr ⊢
    cases hwe : w Γ e with
    | none => rw [hwe] at hr; exact nomatch hr
    | some x =>
      rw [hwe] at hr
      obtain ⟨h1, hx⟩ := hw Γ e hΓ he x hwe
      rw [h1]
      cases x
      case forallE nm d b bi =>
        simp only at hr ⊢
        exact Ag.map (H := fun p : List Expr × Level => ∀ d ∈ p.1, Good P d) _
          (teleK_agree hw n (d :: Γ) b (goodC_cons hΓ hx.1) hx.2) (fun p hp y hy => by
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hx.1
          · exact hp y hy) r hr
      case sort u =>
        simp only [Option.some.injEq] at hr
        subst hr
        exact ⟨rfl, fun _ h => nomatch h⟩
      all_goals simp at hr

theorem sortOfK_agree (hA : Agree P look look' kv kv' typeOf typeOf' site site') (n : Nat) {Γ : List Expr}
    {e : Expr} (hΓ : GoodC P Γ) (he : Good P e) :
    Ag (fun _ => True) (sortOfK look kv typeOf site n Γ e) (sortOfK look' kv' typeOf' site' n Γ e) := by
  unfold sortOfK
  exact Ag.bind (inferK_agree hA n hΓ he) fun _ hT => asSort_agree (fun _ hx => whnfK_agree hA n hΓ hx) hT

theorem certWalk_agree {w w' : List Expr → Expr → Option Expr}
    (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x)) {lps ns : List Name} {nidx : List Nat}
    {nps : Nat} {Γ : List Expr} (hΓ : GoodC P Γ) :
    ∀ (n D : Nat) (xs : List Expr) (t : Expr), (∀ x ∈ xs, Good P x) → Good P t →
      Ag (fun r => ∀ q, r = some q → (∀ x ∈ q.1, Good P x) ∧ ∀ a ∈ q.2.2, Good P a)
        (certWalk w lps ns nidx nps Γ n D xs t) (certWalk w' lps ns nidx nps Γ n D xs t)
  | 0, _, _, _, _, _ => by simp only [certWalk]; exact Ag.none _
  | n + 1, D, xs, t, hxs, ht => by
    intro r hr
    simp only [certWalk] at hr ⊢
    cases hwe : w (xs.reverse ++ Γ) t with
    | none => rw [hwe] at hr; exact nomatch hr
    | some x =>
      rw [hwe] at hr
      obtain ⟨h1, hx⟩ := hw _ t (goodC_append hxs hΓ) ht x hwe
      rw [h1]
      have hsome : ∀ t' : Expr, Good P t' → some (Option.map (fun k => (xs, k, (spine t').2.drop nps))
          (validIndApp lps ns nidx nps D t')) = some r →
          ∀ q, r = some q → (∀ x ∈ q.1, Good P x) ∧ ∀ a ∈ q.2.2, Good P a := by
        intro t' ht' hr' q hq
        simp only [Option.some.injEq] at hr'
        subst hr'
        cases hv : validIndApp lps ns nidx nps D t' with
        | none => rw [hv] at hq; exact nomatch hq
        | some k =>
          rw [hv] at hq
          simp only [Option.map_some, Option.some.injEq] at hq
          subst hq
          exact ⟨hxs, fun a ha => (good_spine ht').2 a (List.mem_of_mem_drop ha)⟩
      cases x
      case forallE nm d b bi =>
        exact certWalk_agree hw hΓ n (D + 1) (xs ++ [d]) b (fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hxs y hy
          · exact hx.1) hx.2 r hr
      all_goals exact ⟨hr, hsome _ hx hr⟩

theorem fieldCertK_agree {w w' : List Expr → Expr → Option Expr} {tr tr' : List Expr → Expr → Option VExpr}
    (hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P) (w Γ x) (w' Γ x))
    (htr : ∀ Γ x, GoodC P Γ → Good P x → Ag (fun _ => True) (tr Γ x) (tr' Γ x))
    {lps ns : List Name} {nidx : List Nat} {nps n D : Nat} {Γ : List Expr} {dom : Expr}
    (hΓ : GoodC P Γ) (hd : Good P dom) :
    Ag (fun _ => True) (fieldCertK w tr lps ns nidx nps n D Γ dom) (fieldCertK w' tr' lps ns nidx nps n D Γ dom) := by
  unfold fieldCertK
  split
  · exact Ag.map _ (htr Γ dom hΓ hd) fun _ _ => trivial
  · refine Ag.bind (certWalk_agree hw hΓ n D [] dom (fun _ h => nomatch h) hd) fun r hr => ?_
    match r, hr with
    | some (xs, k, idx), hr =>
      obtain ⟨hxs, hidx⟩ := hr _ rfl
      exact Ag.bind (trTel_agree htr xs hΓ hxs) fun _ _ =>
        Ag.bind (Ag.mapM idx fun a ha => htr _ a (goodC_append hxs hΓ) (hidx a ha)) fun _ _ => Ag.true _
    | none, _ =>
      exact Ag.bind (hw Γ dom hΓ hd) fun w1 hw1 => Ag.bind (Ag.true _) fun _ _ =>
        Ag.bind (htr Γ w1 hΓ hw1) fun _ _ => Ag.true _

theorem ctorFields_agree (hA : Agree P look look' kv kv' typeOf typeOf' site site') {n : Nat}
    {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ x, GoodC P Γ → Good P x → Ag (fun _ => True) (tr Γ x) (tr' Γ x))
    {lps ns : List Name} {nidx : List Nat} {nps : Nat} :
    ∀ (t : Expr) (D : Nat) (Γ : List Expr), GoodC P Γ → Good P t →
      Ag (fun _ => True) (ctorFields look kv typeOf site n tr lps ns nidx nps D Γ t)
        (ctorFields look' kv' typeOf' site' n tr' lps ns nidx nps D Γ t) := by
  intro t
  induction t
  case forallE nm d b bi ihd ihb =>
    intro D Γ hΓ ht
    simp only [ctorFields]
    exact Ag.bind (sortOfK_agree hA n hΓ ht.1) fun _ _ =>
      Ag.bind (htr Γ d hΓ ht.1) fun _ _ => Ag.bind (Ag.true _) fun _ _ =>
        Ag.bind (fieldCertK_agree (fun _ _ hΓ' hx => whnfK_agree hA n hΓ' hx) htr hΓ ht.1) fun _ _ =>
          Ag.bind (ihb (D + 1) (d :: Γ) (goodC_cons hΓ ht.1) ht.2) fun _ _ => Ag.true _
  all_goals
    intro D Γ hΓ ht
    unfold ctorFields
    refine Ag.bind (Ag.true _) fun _ _ => ?_
    refine Ag.bind (Ag.mapM _ fun a ha => htr Γ a hΓ ((good_spine ht).2 a (List.mem_of_mem_drop ha))) fun _ _ => ?_
    exact Ag.true _

/-- The closure's `typeOf` with a block's stated types in front, as `buildK` makes it. -/
def withTys (tys : List InductiveType) (lps : List Name) (typeOf : Name → Option (List Name × Expr)) :
    Name → Option (List Name × Expr) := fun c =>
  match tys.find? (·.name == c) with
  | some t => some (lps, t.type)
  | none => typeOf c

/-- A name under neither `_litq` nor `_litv`. -/
def QVName (x : Name) : Prop := ∀ s, x ≠ litNameQ s ∧ x ≠ litNameV s

/-- A block declares no `_litq` or `_litv` name, so `withTys` keeps both sides' literal roots equal. -/
def QVFree (tys : List InductiveType) : Prop := ∀ t ∈ tys, QVName t.name

theorem litRoot_congr {h1 h2 : Name → Bool} {s : String} (e1 : h1 (litName s) = h2 (litName s))
    (e2 : h1 (litNameQ s) = h2 (litNameQ s)) (e3 : h1 (litNameV s) = h2 (litNameV s)) : litRoot h1 s = litRoot h2 s := by
  unfold litRoot; rw [e1, e2, e3]

theorem withTys_none {tys : List InductiveType} {lps : List Name} {typeOf : Name → Option (List Name × Expr)} {c : Name}
    (h : tys.find? (·.name == c) = none) : withTys tys lps typeOf c = typeOf c := by
  simp only [withTys, h]

theorem find?_qv_none {tys : List InductiveType} (htq : QVFree tys) (s : String) :
    tys.find? (·.name == litNameQ s) = none ∧ tys.find? (·.name == litNameV s) = none := by
  refine ⟨List.find?_eq_none.mpr fun t ht h => (htq t ht s).1 (beq_iff_eq.mp h),
    List.find?_eq_none.mpr fun t ht h => (htq t ht s).2 (beq_iff_eq.mp h)⟩

theorem rootEq_withTys {tys : List InductiveType} {lps : List Name} {typeOf typeOf' : Name → Option (List Name × Expr)}
    (htq : QVFree tys) (hr : ∀ s, litRoot (fun c => (typeOf' c).isSome) s = litRoot (fun c => (typeOf c).isSome) s)
    (s : String) : litRoot (fun c => (withTys tys lps typeOf' c).isSome) s =
      litRoot (fun c => (withTys tys lps typeOf c).isSome) s := by
  obtain ⟨hq, hv⟩ := find?_qv_none htq s
  cases hl : tys.find? (·.name == litName s) with
  | some t =>
    have e : ∀ ty : Name → Option (List Name × Expr), litRoot (fun c => (withTys tys lps ty c).isSome) s = litName s :=
      fun ty => by unfold litRoot; simp [withTys, hl]
    rw [e, e]
  | none =>
    rw [litRoot_congr (h2 := fun c => (typeOf' c).isSome) (by simp only [withTys_none hl])
        (by simp only [withTys_none hq]) (by simp only [withTys_none hv]),
      litRoot_congr (h1 := fun c => (withTys tys lps typeOf c).isSome) (h2 := fun c => (typeOf c).isSome)
        (by simp only [withTys_none hl]) (by simp only [withTys_none hq]) (by simp only [withTys_none hv])]
    exact hr s

theorem agree_withTys {tys : List InductiveType} {lps : List Name} (htys : ∀ t ∈ tys, Good P t.type)
    (htq : QVFree tys) (hA : Agree P look look' kv kv' typeOf typeOf' site site') :
    Agree P look look' kv kv' (withTys tys lps typeOf) (withTys tys lps typeOf') site site' where
  lookEq := hA.lookEq
  lookGood := hA.lookGood
  iotaEq := hA.iotaEq
  iotaGood := hA.iotaGood
  ctorEq := hA.ctorEq
  smallEq := hA.smallEq
  coreEq := hA.coreEq
  quotEq := hA.quotEq
  typeOfEq c hc := by simp only [withTys]; rw [hA.typeOfEq c hc]
  typeOfGood c hc p h := by
    simp only [withTys] at h
    cases hf : tys.find? (·.name == c) with
    | none => rw [hf] at h; exact hA.typeOfGood c hc p h
    | some t =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      exact htys t (List.mem_of_find?_eq_some hf)
  siteEq := hA.siteEq
  siteGood := hA.siteGood
  rootEq := rootEq_withTys htq hA.rootEq

/-- `buildK_agree`: the block's record at the closure's data is the record at the prefix's. -/
theorem buildK_agree (hA : Agree P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {n : Nat} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} (htys : ∀ t ∈ tys, Good P t.type ∧ ∀ c ∈ t.ctors, Good P c.type) (htq : QVFree tys) :
    Ag (fun _ => True) (buildK n look kv typeOf rec lps nps tys) (buildK n look' kv' typeOf' rec' lps nps tys) := by
  have hA' := agree_withTys (lps := lps) (fun t ht => (htys t ht).1) htq hA
  have hnil : GoodC P [] := fun _ h => nomatch h
  have htr := trF_agree (Us := lps) hA' hsiteAll hpi n
  have hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P)
      (whnfK look kv (withTys tys lps typeOf) (siteInfo kv.core rec) n Γ x)
      (whnfK look' kv' (withTys tys lps typeOf') (siteInfo kv'.core rec') n Γ x) :=
    fun _ _ hΓ hx => whnfK_agree hA' n hΓ hx
  unfold buildK
  dsimp only
  refine Ag.bind (Ag.mapM tys fun t ht => teleK_agree hw n [] t.type hnil (htys t ht).1) fun teles hteles => ?_
  refine Ag.bind (G := fun p => p ∈ teles) (Ag.refl fun p hp => List.mem_of_mem_head? hp) fun p hp => ?_
  obtain ⟨tele0, l0⟩ := p
  have hparams : GoodC P (tele0.take nps).reverse := fun A hA =>
    hteles _ hp A (List.mem_of_mem_take (List.mem_reverse.mp hA))
  refine Ag.bind (Ag.true _) fun _ _ => ?_
  refine Ag.bind (Ag.mapM (G := fun _ => True) _ fun q hq => ?_) fun _ _ => ?_
  · obtain ⟨t, ds, l⟩ := q
    have ht := List.of_mem_zip hq
    have hgt := htys t ht.1
    have hds : ∀ d ∈ ds, Good P d := hteles _ ht.2
    refine Ag.bind (Ag.mapM (G := fun _ => True) _ fun c hc => ?_) fun _ _ => ?_
    · refine Ag.bind (G := Good P) (Ag.refl fun x hx => good_dropPis nps (hgt.2 c hc) hx) fun body hb => ?_
      refine Ag.bind (ctorFields_agree hA' htr body 0 _ hparams hb) fun _ _ => ?_
      exact Ag.bind (htr [] c.type hnil (hgt.2 c hc)) fun _ _ => Ag.true _
    · exact Ag.bind (htr [] t.type hnil hgt.1) fun _ _ =>
        Ag.bind (trTel_agree htr _ hparams fun d hd => hds d (List.mem_of_mem_drop hd)) fun _ _ => Ag.true _
  · exact Ag.bind (trTel_agree htr _ hnil fun d hd => hteles _ hp d (List.mem_of_mem_take hd)) fun _ _ =>
      Ag.bind (Ag.true _) fun _ _ => Ag.true _

end

#print axioms buildK_agree

end Soulgem.SpecK.Transfer
