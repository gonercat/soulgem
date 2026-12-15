/- GENERATED from Reach/{Transfer,GoodB,ElimK,NestAgree,CertAgree,Chain}.lean (bodies, imports dropped); do not edit. -/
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
  `GoodL` asked through the three root names earlier, now a fact about the two readers. `rootEq_of_qv` gives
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
/-! # The closure half of `Agree` as one Bool decision per item

`defImage_transfer` (gate/Transfer.lean) needs, at the closure's data, that every value `look` returns, every iota
rule, every constant type and every site's constructor use names of `P`, and that the item's statement and value do
(`Agree.lookGood`, `iotaGood`, `typeOfGood`, `siteGood`, `hty`, `hval`). Here `P` is the closure's constant names
(`zConsts`), and `closureGoodB` checks all six over the printed closure data. -/
namespace Soulgem.CheckerReach.GoodB
open Lean Lean4Lean Soulgem.Spec Soulgem.SpecK

def inPB (P : List Name) (c : Name) : Bool := P.contains c

/-- `Transfer.GoodL`'s names. -/
def goodLB (P : List Name) : Literal → Bool
  | .natVal _ => [``Nat, ``Nat.zero, ``Nat.succ].all (inPB P)
  | .strVal _ => [``Nat, ``Nat.zero, ``Nat.succ, ``String, ``Char, ``List.nil, ``List.cons, ``String.ofList,
      ``Char.ofNat].all (inPB P)

/-- `Transfer.Good` as a Bool. -/
def goodB (P : List Name) : Expr → Bool
  | .const c _ => inPB P c
  | .app f a => goodB P f && goodB P a
  | .lam _ t b _ => goodB P t && goodB P b
  | .forallE _ t b _ => goodB P t && goodB P b
  | .letE _ t v b _ => goodB P t && goodB P v && goodB P b
  | .mdata _ e => goodB P e
  | .proj S _ e => inPB P S && goodB P e
  | .lit l => goodLB P l
  | _ => true

/-- A constant type's names (`typeOfEnvV` returns `toExprK` of it, which keeps every constant's name). -/
def goodVB (P : List Name) : VExpr → Bool
  | .const c us => match litC? c us with
    | some s => goodLB P (.strVal s)
    | none => inPB P c && match piDecode? c with
      | some (I, _, _) => inPB P I
      | none => true
  | .app f a => goodVB P f && goodVB P a
  | .lam t b => goodVB P t && goodVB P b
  | .forallE t b => goodVB P t && goodVB P b
  | _ => true

/-- The six closure fields over printed data: `E`'s definition and theorem values, each closure constant's type,
iota rules and site, and the item's statement and value. -/
def closureGoodB (P : List Name) (E : List KDecl) (rcs : List RBlock) (kv : RecView)
    (consts : List (Name × VConstant)) (ty val : Expr) : Bool :=
  (E.all fun k => match k.decl with
    | .defnDecl v => goodB P v.value
    | .thmDecl v => goodB P v.value
    | _ => true) &&
  (consts.all fun (c, ci) => goodVB P ci.type &&
    (match kv.iota c with | some I => I.rules.all (fun r => inPB P r.1 && goodB P r.2.2) | none => true) &&
    (match siteInfo kv.core rcs c with | some r => inPB P r.1 | none => true)) &&
  goodB P ty && goodB P val

end Soulgem.CheckerReach.GoodB
/-!
# `elimK` as the reach chain reads it

`nestedE` (Defs.lean) translates a nested declaration with `elimK`, the kernel's `elim_nested_inductive_fn` on the
kernel's `Expr` with lets kept, its containers read from the log by `indKOf`. The chain needs two facts about it:
it keeps the user types' constructor names (`elimK_ctorNames`, read by `nestedE_ctorNames`), and it runs equal at
two container readers and two freshness tests that agree where it reads (`elimK_cg`, read by `nestedE_agree`).
-/
namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-! ## Invariants of `EMK` computations -/

section
variable (I : ElimStK → Prop)

/-- `x` keeps `I`: from an `I` state, a success ends in an `I` state. -/
def PresK {α : Type} (x : EMK α) : Prop :=
  ∀ s, I s → match x.run s with
    | .ok (_, s') => I s'
    | .error _ => True

end

/-- What `x` returns when it succeeds. -/
def PostK {α : Type} (P : α → Prop) (x : EMK α) : Prop :=
  ∀ s, match x.run s with
    | .ok (a, _) => P a
    | .error _ => True

section
variable {I : ElimStK → Prop}

theorem PresK.pure' {α : Type} (a : α) : PresK I (pure a : EMK α) := fun _ h => h

theorem PresK.bind' {α β : Type} {x : EMK α} {f : α → EMK β} (hx : PresK I x) (hf : ∀ a, PresK I (f a)) :
    PresK I (x >>= f) := fun s hs => by
  have h1 := hx s hs
  simp only [StateT.run_bind]
  revert h1
  cases x.run s with
  | error e => intro; trivial
  | ok p => intro h1; exact hf p.1 p.2 h1

theorem PresK.bind_post {α β : Type} {x : EMK α} {P : α → Prop} {f : α → EMK β} (hx : PresK I x)
    (hp : PostK P x) (hf : ∀ a, P a → PresK I (f a)) : PresK I (x >>= f) := fun s hs => by
  have h1 := hx s hs
  have h2 := hp s
  simp only [StateT.run_bind]
  revert h1 h2
  cases x.run s with
  | error e => intro _ _; trivial
  | ok p => intro h1 h2; exact hf p.1 h2 p.2 h1

theorem PresK.get_bind' {β : Type} {f : ElimStK → EMK β} (hf : ∀ s₀, I s₀ → PresK I (f s₀)) :
    PresK I (get >>= f) := fun s hs => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; exact hf s hs s hs

theorem PresK.modify' {f : ElimStK → ElimStK} (hf : ∀ s, I s → I (f s)) :
    PresK I (modify f : EMK Unit) := fun s hs => hf s hs

theorem PresK.throw' {α : Type} (e : String) : PresK I (throw e : EMK α) := fun _ _ => trivial

theorem PresK.mapM' {α β : Type} {f : α → EMK β} (hf : ∀ a, PresK I (f a)) :
    ∀ l : List α, PresK I (l.mapM f)
  | [] => by simpa using PresK.pure' []
  | a :: l => by
    simp only [List.mapM_cons]
    exact PresK.bind' (hf a) fun b => PresK.bind' (PresK.mapM' hf l) fun _ => PresK.pure' _

theorem PresK.forIn' {α β : Type} {f : α → β → EMK (ForInStep β)} (hf : ∀ a b, PresK I (f a b)) :
    ∀ (l : List α) (b : β), PresK I (forIn l b f)
  | [], b => by simpa using PresK.pure' b
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine PresK.bind' (hf a b) fun r => ?_
    cases r with
    | done b => exact PresK.pure' b
    | yield b => exact PresK.forIn' hf l b

/-- `uniqueNameK` changes only `nextIdx`. -/
theorem uniqueNameK_pres (hI : ∀ s k, I s → I { s with nextIdx := k }) (contains : Name → Bool) (base : Name) :
    PresK I (uniqueNameK contains base) := fun s hs => by
  unfold uniqueNameK
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases uniqueNameK.loop contains base 10000 s.nextIdx with
  | ok p =>
    obtain ⟨r, i⟩ := p
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
    exact hI s _ hs
  | error e => exact trivial

end

theorem PostK.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : PostK P (pure a : EMK α) := fun _ => h

theorem PostK.throw' {α : Type} {P : α → Prop} (e : String) : PostK P (throw e : EMK α) := fun _ => trivial

theorem PostK.bind' {α β : Type} {P : β → Prop} {x : EMK α} {f : α → EMK β} (hf : ∀ a, PostK P (f a)) :
    PostK P (x >>= f) := fun s => by
  simp only [StateT.run_bind]
  cases x.run s with
  | error e => trivial
  | ok p => exact hf p.1 p.2

theorem PostK.bind_post {α β : Type} {P : α → Prop} {Q : β → Prop} {x : EMK α} {f : α → EMK β}
    (hx : PostK P x) (hf : ∀ a, P a → PostK Q (f a)) : PostK Q (x >>= f) := fun s => by
  have h1 := hx s
  simp only [StateT.run_bind]
  revert h1
  cases x.run s with
  | error e => intro; trivial
  | ok p => intro h1; exact hf p.1 h1 p.2

theorem mapM_name {f : Constructor → EMK Constructor} (hf : ∀ x, PostK (fun y => y.name = x.name) (f x)) :
    ∀ l : List Constructor, PostK (fun ys => ys.map (·.name) = l.map (·.name)) (l.mapM f)
  | [] => PostK.pure' rfl
  | a :: l => by
    simp only [List.mapM_cons]
    exact PostK.bind_post (hf a) fun b hb => PostK.bind_post (mapM_name hf l) fun bs hbs =>
      PostK.pure' (by simp only [List.map_cons, hb, hbs])

/-! ## `elimK` keeps the user types' names and constructor names -/

/-- The first `ts.length` types of the state carry `ts`'s names and constructor names. -/
def CInvK (ts : List InductiveType) (s : ElimStK) : Prop :=
  ts.length ≤ s.types.size ∧ ∀ i (h : i < ts.length),
    (s.types[i]!).name = ts[i].name ∧ (s.types[i]!).ctors.map (·.name) = ts[i].ctors.map (·.name)

section
variable {ts : List InductiveType}

theorem CInvK.push {s : ElimStK} (h : CInvK ts s) (t : InductiveType) :
    CInvK ts { s with types := s.types.push t } := by
  refine ⟨by simp; have := h.1; omega, fun i hi => ?_⟩
  have hs : i < s.types.size := by have := h.1; omega
  simp only [getElem!_pos (s.types.push t) i (by simp; omega), Array.getElem_push_lt hs,
    ← getElem!_pos s.types i hs]
  exact h.2 i hi

theorem CInvK.set {s s₀ : ElimStK} (h : CInvK ts s) {i : Nat} (hi : i < s₀.types.size) (h₀ : CInvK ts s₀)
    (cs : List Constructor) (hcs : cs.map (·.name) = (s₀.types[i]).ctors.map (·.name)) :
    CInvK ts { s with types := s.types.set! i { s₀.types[i] with ctors := cs } } := by
  refine ⟨by simp; exact h.1, fun k hk => ?_⟩
  have hks : k < s.types.size := by have := h.1; omega
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hik : i = k
  · subst hik
    rw [getElem!_pos _ i (by simp; exact hks), Array.getElem_setIfInBounds_self (by simp; exact hks)]
    show s₀.types[i].name = _ ∧ cs.map (·.name) = _
    rw [hcs, ← getElem!_pos s₀.types i hi]
    exact h₀.2 i hk
  · rw [getElem!_pos _ k (by simp; exact hks), Array.getElem_setIfInBounds_ne hks hik,
      ← getElem!_pos s.types k hks]
    exact h.2 k hk

variable (indK : Name → Option IndK) (contains : Name → Bool) (lvls : List Level) (nps : Nat)

theorem replaceIfNestedK_presC (Ps : List (Name × Expr × BinderInfo)) (d : Nat) (e : Expr) :
    PresK (CInvK ts) (replaceIfNestedK indK contains lvls Ps d e) := by
  unfold replaceIfNestedK
  simp only []
  repeat' (first
    | (with_reducible refine PresK.bind' (uniqueNameK_pres (fun _ _ h => h) _ _) fun _ => ?_)
    | (with_reducible refine PresK.get_bind' fun _ _ => ?_)
    | ((with_reducible refine PresK.modify' ?_); intro _ h; first | exact h | exact h.push _)
    | (with_reducible refine PresK.bind' (PresK.forIn' (fun _ _ => ?_) _ _) fun _ => ?_)
    | (with_reducible refine PresK.bind' (PresK.mapM' (fun _ => ?_) _) fun _ => ?_)
    | (with_reducible refine PresK.bind' ?_ fun _ => ?_)
    | (with_reducible exact PresK.pure' _)
    | (with_reducible exact PresK.throw' _)
    | split
    | (simp only []))

theorem replaceAllK_presC (Ps : List (Name × Expr × BinderInfo)) : ∀ (e : Expr) (d : Nat),
    PresK (CInvK ts) (replaceAllK indK contains lvls Ps e d)
  | e, d => by
    unfold replaceAllK
    refine PresK.bind' (replaceIfNestedK_presC indK contains lvls Ps d e) fun r => ?_
    split
    · exact PresK.pure' _
    · split <;>
        first
        | exact PresK.pure' _
        | exact PresK.bind' (replaceAllK_presC Ps _ _) fun _ => PresK.pure' _
        | exact PresK.bind' (replaceAllK_presC Ps _ _) fun _ =>
            PresK.bind' (replaceAllK_presC Ps _ _) fun _ => PresK.pure' _
        | exact PresK.bind' (replaceAllK_presC Ps _ _) fun _ =>
            PresK.bind' (replaceAllK_presC Ps _ _) fun _ =>
              PresK.bind' (replaceAllK_presC Ps _ _) fun _ => PresK.pure' _

theorem elimLoopK_presC : ∀ (fuel i : Nat), PresK (CInvK ts) (elimLoopK indK contains lvls nps fuel i)
  | 0, _ => by unfold elimLoopK; exact PresK.throw' _
  | fuel + 1, i => by
    unfold elimLoopK
    refine PresK.get_bind' fun s₀ h₀ => ?_
    split
    · rename_i hi
      refine PresK.bind_post (PresK.mapM' (fun x => ?_) _) (mapM_name (fun x => ?_) _) fun cs hcs =>
        PresK.bind' (PresK.modify' fun s h => h.set hi h₀ cs hcs) fun _ => elimLoopK_presC fuel (i + 1)
      · try dsimp only
        split <;> first
          | exact PresK.throw' _
          | exact PresK.bind' (replaceAllK_presC indK contains lvls _ _ _) fun _ => PresK.pure' _
      · try dsimp only
        split <;> first
          | exact PostK.throw' _
          | exact PostK.bind' fun _ => PostK.pure' rfl
    · exact PresK.pure' _
end

/-- `elimK` keeps the user types first, with their constructor names. -/
theorem elimK_ctorNames {indK : Name → Option IndK} {contains : Name → Bool} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {ov : List Expr × List Expr} {fuel : Nat} {et : ElimK}
    (h : elimK indK contains lps nps tys ov fuel = .ok et) :
    tys.length ≤ et.types.length ∧ ∀ i (hi : i < tys.length),
      (et.types[i]!).name = tys[i].name ∧ (et.types[i]!).ctors.map (·.name) = tys[i].ctors.map (·.name) := by
  unfold elimK at h
  have hp := elimLoopK_presC (ts := tys) indK contains (lps.map .param) nps fuel 0 { types := tys.toArray, ov }
    ⟨by simp, fun i hi => by simp [getElem!_pos tys.toArray i (by simpa using hi)]⟩
  revert h hp
  simp only [bind, StateT.run, Except.bind]
  cases elimLoopK indK contains (lps.map .param) nps fuel 0 { types := tys.toArray, ov } with
  | error e => intro h; cases h
  | ok p =>
    intro h hp
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨by simpa using hp.1, fun i hi => ?_⟩
    have := hp.2 i hi
    rwa [← Array.getElem!_toList] at this

/-! ## `elimK` runs equal at two readers that agree where it reads (`elimK_cg`)

The congruence of Spec's `elim` (Chain.lean, `elim_cg`) for `elimK` on `Expr`: the state's
types, auxiliary keys and auxiliary names stay over `Q`, the two container readers agree on `Q` and are closed there,
and the two freshness tests agree at the auxiliary names, where an absent one is in `Q`. -/

/-- The names `uniqueNameK` asks about: `appendIdx (`_nested ++ J) i`. -/
def AuxName (x : Name) : Prop := ∃ J i, x = appendIdx (`_nested ++ J) i

theorem rootS_str {a : Name} {r : String} (h : rootS a = some r) (s : String) : rootS (.str a s) = some r := by
  cases a with
  | anonymous => cases h
  | str p t => simpa only [rootS] using h
  | num p k => simpa only [rootS] using h

theorem rootS_num {a : Name} {r : String} (h : rootS a = some r) (k : Nat) : rootS (.num a k) = some r := by
  simpa only [rootS] using h

theorem rootS_appendCore {a : Name} {r : String} (h : rootS a = some r) :
    ∀ b, rootS (Name.appendCore a b) = some r
  | .anonymous => h
  | .str p s => rootS_str (rootS_appendCore h p) s
  | .num p k => rootS_num (rootS_appendCore h p) k

theorem rootS_foldl_mkNum {a : Name} {r : String} (h : rootS a = some r) :
    ∀ l : List Nat, rootS (l.foldl Name.mkNum a) = some r
  | [] => h
  | k :: l => rootS_foldl_mkNum (rootS_num h k) l

theorem rootS_nested (J : Name) : rootS (`_nested ++ J) = some "_nested" := by
  show rootS (Name.append `_nested J) = _
  unfold Name.append
  have h0 : (`_nested : Name).hasMacroScopes = false := rfl
  rw [h0]
  cases J.hasMacroScopes with
  | false => exact rootS_appendCore rfl J
  | true =>
    simp only []
    unfold MacroScopesView.review
    split
    · exact rootS_appendCore rfl _
    · exact rootS_foldl_mkNum (rootS_str (rootS_appendCore (rootS_appendCore
        (rootS_str (rootS_appendCore rfl _) _) _) _) _) _

/-- An auxiliary name is no `_litq` or `_litv` name: its root is `_nested` (`EIK`'s names). -/
theorem auxName_qv {x : Name} (h : AuxName x) : QVName x := by
  obtain ⟨J, i, rfl⟩ := h
  have hr := rootS_nested J
  intro s
  unfold appendIdx
  split
  · next p t heq =>
    rw [heq] at hr
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> (injection h with h1 _; subst h1; simp [rootS] at hr)
  · next hb =>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> (injection h with h1 _; exact hb _ _ (by rw [h1]))

section
variable {P : Name → Prop}

theorem good_lowerE {d : Nat} : ∀ {e : Expr} {k : Nat}, Good P e → Good P (lowerE d e k) := by
  intro e
  induction e <;> intro k h <;> simp_all [lowerE, Good]

theorem good_forallTelK {Ps : List (Name × Expr × BinderInfo)} (hPs : ∀ p ∈ Ps, Good P p.2.1) {e : Expr}
    (he : Good P e) : Good P (forallTelK Ps e) := by
  induction Ps with
  | nil => exact he
  | cons p Ps ih =>
    obtain ⟨x, t, bi⟩ := p
    simp only [forallTelK, List.foldr, Good] at ih ⊢
    exact ⟨hPs _ (.head _), ih fun q hq => hPs q (.tail _ hq)⟩

theorem good_paramsK : ∀ (n : Nat) {e : Expr} {Ps : List (Name × Expr × BinderInfo)} {body : Expr}, Good P e →
    paramsK n e = some (Ps, body) → (∀ p ∈ Ps, Good P p.2.1) ∧ Good P body
  | 0, e, Ps, body, he, h => by
    simp only [paramsK, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => (nomatch h), he⟩
  | n + 1, e, Ps, body, he, h => by
    cases e with
    | forallE x t b bi =>
      simp only [paramsK, Option.map_eq_some_iff] at h
      obtain ⟨⟨Ps', e'⟩, h', he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      obtain ⟨h1, h2⟩ := good_paramsK n he.2 h'
      refine ⟨fun p hp => ?_, h2⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact he.1
      · exact h1 p hp
    | _ => simp [paramsK] at h

theorem good_instPisK : ∀ {e : Expr} {Ds : List Expr} {r : Expr}, Good P e → (∀ D ∈ Ds, Good P D) →
    instPisK e Ds = some r → Good P r
  | e, [], r, he, _, h => by simp only [instPisK, Option.some.injEq] at h; exact h ▸ he
  | e, D :: Ds, r, he, hDs, h => by
    cases e with
    | forallE x t b bi =>
      simp only [instPisK] at h
      exact good_instPisK (good_instE he.2 (hDs D (.head _))) (fun D' hD' => hDs D' (.tail _ hD')) h
    | _ => simp [instPisK] at h

theorem good_vars (d n : Nat) : ∀ x ∈ (List.range n).reverse.map fun j => Expr.bvar (d + j), Good P x := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  trivial

/-! The kernel's levels (`ovTypeK`) change levels only, and `Good` reads no level. -/

theorem good_ovK : ∀ {e : Expr} {k : Expr}, Good P e → Good P (ovK e k) := by
  intro e
  induction e <;> intro k h <;> simp_all [ovK, Good]

theorem good_ovArgsK : ∀ {e : Expr} {ks : List Expr}, Good P e → Good P (ovArgsK e ks) := by
  intro e
  induction e <;> intro ks h <;> simp_all [ovArgsK, Good, good_ovK]

theorem good_ovCtorK : ∀ {e : Expr} {k : Expr}, Good P e → Good P (ovCtorK e k) := by
  intro e
  induction e with
  | forallE x t b bi _ ihb =>
    intro k h; simp only [ovCtorK, Good] at h ⊢; exact ⟨good_ovK h.1, ihb h.2⟩
  | letE x t v b nd _ _ ihb =>
    intro k h; simp only [ovCtorK, Good] at h ⊢
    split
    · exact ⟨good_ovK h.1, good_ovK h.2.1, ihb h.2.2⟩
    · exact ⟨h.1, h.2.1, ihb h.2.2⟩
  | mdata m e ih => intro k h; simp only [ovCtorK, Good] at h ⊢; exact ih h
  | _ => intro k h; simp only [ovCtorK]; exact good_ovArgsK h

theorem good_ovSkipK {f : Expr → Expr} (hf : ∀ e, Good P e → Good P (f e)) :
    ∀ (n : Nat) {e : Expr}, Good P e → Good P (ovSkipK f n e)
  | 0, _, h => hf _ h
  | n + 1, e, h => by
    cases e <;> simp only [ovSkipK] <;> try exact h
    simp only [Good] at h ⊢; exact ⟨h.1, good_ovSkipK hf n h.2⟩

theorem good_ovCtorsK {nps : Nat} : ∀ {ms : List Expr} {cs : List Constructor}, (∀ c ∈ cs, Good P c.type) →
    ∀ c ∈ ovCtorsK nps ms cs, Good P c.type
  | _, [], _ => by simp [ovCtorsK]
  | ms, c :: cs, h => by
    simp only [ovCtorsK, List.mem_cons, forall_eq_or_imp]
    exact ⟨good_ovSkipK (fun _ he => good_ovCtorK he) nps (h c List.mem_cons_self),
      good_ovCtorsK (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

theorem good_ovTypeK {ov : List Expr × List Expr} {nps : Nat} {ts : Array InductiveType} {t : InductiveType}
    (ht : Good P t.type) (hc : ∀ c ∈ t.ctors, Good P c.type) :
    Good P (ovTypeK ov nps ts t).type ∧ ∀ c ∈ (ovTypeK ov nps ts t).ctors, Good P c.type :=
  ⟨good_ovSkipK (fun _ he => good_ovK he) nps ht, good_ovCtorsK hc⟩

end

section
variable (Q : Name → Prop)

/-- What `elimK`'s state carries: every type and constructor type, every auxiliary key and name, over `Q`; and no
type named under `_litq` or `_litv` (`agree_withTys` reads it). -/
def EIK (s : ElimStK) : Prop :=
  (∀ t ∈ s.types.toList, Good Q t.type ∧ ∀ c ∈ t.ctors, Good Q c.type) ∧ (∀ a ∈ s.aux.toList, Good Q a.1 ∧ Q a.2) ∧
    QVFree s.types.toList

/-- Two computations that run equal from every `EIK` state, keep `EIK`, and return values satisfying `R`. -/
def CgK {α : Type} (R : α → Prop) (x x' : EMK α) : Prop :=
  ∀ s, EIK Q s → x.run s = x'.run s ∧ match x.run s with
    | .ok (a, s') => EIK Q s' ∧ R a
    | .error _ => True

variable {Q}

theorem CgK.pure' {α : Type} {R : α → Prop} {a : α} (h : R a) : CgK Q R (pure a : EMK α) (pure a) :=
  fun _ hs => ⟨rfl, hs, h⟩

theorem CgK.throw' {α : Type} {R : α → Prop} (e : String) : CgK Q R (throw e : EMK α) (throw e) :=
  fun _ _ => ⟨rfl, trivial⟩

theorem CgK.bind' {α β : Type} {R : α → Prop} {S : β → Prop} {x x' : EMK α} {f f' : α → EMK β}
    (hx : CgK Q R x x') (hf : ∀ a, R a → CgK Q S (f a) (f' a)) : CgK Q S (x >>= f) (x' >>= f') := fun s hs => by
  obtain ⟨he, hp⟩ := hx s hs
  simp only [StateT.run_bind]
  rw [← he]
  revert hp
  cases x.run s with
  | error e => intro; exact ⟨rfl, trivial⟩
  | ok p => intro hp; exact hf p.1 hp.2 p.2 hp.1

theorem CgK.get_bind' {β : Type} {S : β → Prop} {f f' : ElimStK → EMK β}
    (hf : ∀ s₀, EIK Q s₀ → CgK Q S (f s₀) (f' s₀)) : CgK Q S (get >>= f) (get >>= f') := fun s hs => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; exact hf s hs s hs

theorem CgK.modify' {f : ElimStK → ElimStK} (hf : ∀ s, EIK Q s → EIK Q (f s)) :
    CgK Q (fun _ => True) (modify f : EMK Unit) (modify f) := fun s hs => ⟨rfl, hf s hs, trivial⟩

theorem CgK.mapM' {α β : Type} {R : β → Prop} {f f' : α → EMK β} :
    ∀ (l : List α), (∀ a ∈ l, CgK Q R (f a) (f' a)) → CgK Q (fun bs => ∀ b ∈ bs, R b) (l.mapM f) (l.mapM f')
  | [], _ => by simpa using CgK.pure' (Q := Q) (R := fun bs : List β => ∀ b ∈ bs, R b) (a := []) (by simp)
  | a :: l, hf => by
    simp only [List.mapM_cons]
    exact CgK.bind' (hf a List.mem_cons_self) fun b hb =>
      CgK.bind' (CgK.mapM' l fun x hx => hf x (List.mem_cons_of_mem _ hx)) fun bs hbs =>
        CgK.pure' fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hb
          · exact hbs y hy

theorem CgK.forIn' {α β : Type} {R : β → Prop} {f f' : α → β → EMK (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, R b → CgK Q (fun r => R r.value) (f a b) (f' a b)) →
      ∀ b, R b → CgK Q R (forIn l b f) (forIn l b f')
  | [], _, b, hb => by simpa using CgK.pure' (Q := Q) hb
  | a :: l, hf, b, hb => by
    simp only [List.forIn_cons]
    refine CgK.bind' (hf a List.mem_cons_self b hb) fun r hr => ?_
    cases r with
    | done b => exact CgK.pure' hr
    | yield b => exact CgK.forIn' l (fun x hx => hf x (List.mem_cons_of_mem _ hx)) b hr

theorem CgK.throw_bind {α β : Type} {S : β → Prop} (e : String) {f f' : α → EMK β} :
    CgK Q S ((throw e : EMK α) >>= f) ((throw e : EMK α) >>= f') :=
  CgK.bind' (CgK.throw' (R := fun _ => False) e) fun _ h => h.elim

theorem EIK.pushAux {s : ElimStK} (h : EIK Q s) {k : Expr} {nm : Name} (hk : Good Q k) (hq : Q nm) :
    EIK Q { s with aux := s.aux.push (k, nm) } := by
  refine ⟨h.1, fun a ha => ?_, h.2.2⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact h.2.1 a ha
  · exact ⟨hk, hq⟩

theorem EIK.pushType {s : ElimStK} (h : EIK Q s) {t : InductiveType} (ht : Good Q t.type)
    (hc : ∀ c ∈ t.ctors, Good Q c.type) (hq : QVName t.name) : EIK Q { s with types := s.types.push t } := by
  refine ⟨fun u hu => ?_, h.2.1, fun u hu => ?_⟩ <;>
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu <;> rcases hu with hu | rfl
  · exact h.1 u hu
  · exact ⟨ht, hc⟩
  · exact h.2.2 u hu
  · exact hq

theorem EIK.setT {s : ElimStK} (h : EIK Q s) {i : Nat} {t : InductiveType} (ht : Good Q t.type)
    (hc : ∀ c ∈ t.ctors, Good Q c.type) (hq : QVName t.name) : EIK Q { s with types := s.types.set! i t } := by
  refine ⟨fun u hu => ?_, h.2.1, fun u hu => ?_⟩ <;>
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hu <;>
    rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · exact h.1 u hu
  · exact ⟨ht, hc⟩
  · exact h.2.2 u hu
  · exact hq

end

/-- What `elimK` needs of two container readers and two freshness tests to run equal: the readers agree on `Q` and
are closed there, and the tests agree at the auxiliary names, where an absent one is in `Q`. -/
structure ECongK (Q : Name → Prop) (indK indK' : Name → Option IndK) (contains contains' : Name → Bool) : Prop where
  ind : ∀ c, Q c → indK' c = indK c
  cl : ∀ c, Q c → ∀ info, indK c = some info →
    (∀ J ∈ info.all, Q J) ∧ Good Q info.type ∧ ∀ ct ∈ info.ctors, Good Q ct.2
  con : ∀ x, AuxName x → contains' x = contains x
  cQ : ∀ x, AuxName x → contains x = false → Q x

section
variable {Q : Name → Prop} {indK indK' : Name → Option IndK} {contains contains' : Name → Bool}

theorem loopK_cg (hE : ECongK Q indK indK' contains contains') (J : Name) :
    ∀ fuel i, uniqueNameK.loop contains' (`_nested ++ J) fuel i = uniqueNameK.loop contains (`_nested ++ J) fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [uniqueNameK.loop]
    rw [hE.con _ ⟨J, i, rfl⟩, loopK_cg hE J fuel (i + 1)]

theorem loopK_out (J : Name) : ∀ fuel i r k, uniqueNameK.loop contains (`_nested ++ J) fuel i = .ok (r, k) →
    contains r = false ∧ AuxName r
  | 0, _, _, _, h => by simp [uniqueNameK.loop] at h
  | fuel + 1, i, r, k, h => by
    simp only [uniqueNameK.loop] at h
    split at h
    · exact loopK_out J fuel (i + 1) r k h
    · rename_i hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hc, J, i, rfl⟩

theorem uniqueNameK_cg (hE : ECongK Q indK indK' contains contains') (J : Name) :
    CgK Q (fun r => Q r ∧ AuxName r) (uniqueNameK contains (`_nested ++ J)) (uniqueNameK contains' (`_nested ++ J)) :=
    fun s hs => by
  unfold uniqueNameK
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [loopK_cg hE J]
  refine ⟨rfl, ?_⟩
  cases h : uniqueNameK.loop contains (`_nested ++ J) 10000 s.nextIdx with
  | error e => exact trivial
  | ok p =>
    obtain ⟨r, i⟩ := p
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
    exact ⟨hs, hE.cQ r (loopK_out J 10000 _ r i h).2 (loopK_out J 10000 _ r i h).1, (loopK_out J 10000 _ r i h).2⟩

variable (lvls : List Level)

theorem replaceIfNestedK_cg (hE : ECongK Q indK indK' contains contains') (Ps : List (Name × Expr × BinderInfo))
    (d : Nat) (e : Expr) (hPs : ∀ p ∈ Ps, Good Q p.2.1) (he : Good Q e) :
    CgK Q (fun r => ∀ v, r = some v → Good Q v) (replaceIfNestedK indK contains lvls Ps d e)
      (replaceIfNestedK indK' contains' lvls Ps d e) := by
  have hh := good_spine he
  unfold replaceIfNestedK
  generalize spine e = p at hh
  obtain ⟨h, args⟩ := p
  try dsimp only
  split
  · exact CgK.pure' (by simp)
  cases h
  case const I I_lvls =>
    have hI : Q I := hh.1
    try dsimp only
    rw [hE.ind I hI]
    cases hi : indK I with
    | none => exact CgK.pure' (by simp)
    | some info =>
    try dsimp only
    split
    · exact CgK.pure' (by simp)
    have hDs : ∀ D ∈ args.take info.nparams, Good Q D := fun D hD => hh.2 D (List.mem_of_mem_take hD)
    have hrest : ∀ D ∈ args.drop info.nparams, Good Q D := fun D hD => hh.2 D (List.mem_of_mem_drop hD)
    have hDsN : ∀ D ∈ (args.take info.nparams).map (lowerE d), Good Q D := by
      intro D hD
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hD
      exact good_lowerE (hDs x hx)
    have hall := (hE.cl I hI info hi).1
    refine CgK.get_bind' fun s₀ _ => ?_
    try dsimp only
    split
    case isFalse => exact CgK.pure' (by simp)
    split
    · exact CgK.throw_bind _
    refine CgK.get_bind' fun s₁ hs₁ => ?_
    try dsimp only
    cases hf : s₁.aux.toList.find? (fun x => eqK x.1 (appsK (.const I I_lvls) ((args.take info.nparams).map
        (lowerE d)))) with
    | some a =>
      try dsimp only
      refine CgK.pure' fun v hv => ?_
      cases hv
      refine good_foldl_app (hs₁.2.1 a (List.mem_of_find?_eq_some hf)).2 fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact good_vars d Ps.length x hx
      · exact hrest x hx
    | none =>
    try dsimp only
    refine CgK.bind' (R := fun r => ∀ v, r = some v → Good Q v)
      (CgK.forIn' info.all (fun J hJ b hb => ?_) none (by simp)) fun r hr => CgK.pure' hr
    try dsimp only
    rw [hE.ind J (hall J hJ)]
    cases hj : indK J with
    | none => exact CgK.throw_bind _
    | some Jinfo =>
    obtain ⟨-, hJty, hJc⟩ := hE.cl J (hall J hJ) Jinfo hj
    try dsimp only
    refine CgK.bind' (uniqueNameK_cg hE J) fun auxJ hauxJ => ?_
    cases hp : instPisK (instLE Jinfo.lps I_lvls Jinfo.type) ((args.take info.nparams).map (lowerE d)) with
    | none => exact CgK.throw_bind _
    | some Jty =>
    try dsimp only
    have hJty' := good_instPisK (good_instLE hJty) hDsN hp
    have hJ : Q J := hall J hJ
    refine CgK.bind' (CgK.modify' fun s hs => hs.pushAux (good_foldl_app (P := Q) (f := .const J I_lvls) hJ hDsN)
      hauxJ.1) fun _ _ => ?_
    split
    all_goals
      refine CgK.bind' (R := fun cs : List Constructor => ∀ c ∈ cs, Good Q c.type)
        (CgK.mapM' Jinfo.ctors fun x hx => ?_) fun ctors hctors =>
          CgK.bind' (CgK.modify' fun s hs => hs.pushType (good_ovTypeK (good_forallTelK hPs hJty') hctors).1
            (good_ovTypeK (good_forallTelK hPs hJty') hctors).2 (auxName_qv hauxJ.2)) fun _ _ => CgK.pure' ?_
      · obtain ⟨c, cty⟩ := x
        try dsimp only
        cases hq : instPisK (instLE Jinfo.lps I_lvls cty) ((args.take info.nparams).map (lowerE d)) with
        | none => first | exact CgK.throw' _ | exact CgK.throw_bind _
        | some body => exact CgK.pure' (good_forallTelK hPs (good_instPisK (good_instLE (hJc _ hx)) hDsN hq))
    · intro v hv
      cases hv
      exact good_foldl_app (P := Q) (f := .const auxJ lvls) hauxJ.1 fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact good_vars d Ps.length x hx
        · exact hrest x hx
    · exact hb
  all_goals (try dsimp only); exact CgK.pure' (by simp)

theorem replaceAllK_cg (hE : ECongK Q indK indK' contains contains') (Ps : List (Name × Expr × BinderInfo))
    (hPs : ∀ p ∈ Ps, Good Q p.2.1) :
    ∀ (e : Expr) (d : Nat), Good Q e →
      CgK Q (Good Q) (replaceAllK indK contains lvls Ps e d) (replaceAllK indK' contains' lvls Ps e d)
  | .app f a, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs f d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs a d he.2) fun _ h2 => CgK.pure' ⟨h1, h2⟩
  | .lam x t b bi, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs t d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs b (d + 1) he.2) fun _ h2 => CgK.pure' ⟨h1, h2⟩
  | .forallE x t b bi, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs t d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs b (d + 1) he.2) fun _ h2 => CgK.pure' ⟨h1, h2⟩
  | .letE x t v b nd, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs t d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs v d he.2.1) fun _ h2 =>
          CgK.bind' (replaceAllK_cg hE Ps hPs b (d + 1) he.2.2) fun _ h3 => CgK.pure' ⟨h1, h2, h3⟩
  | .mdata m e, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs e d he) fun _ h1 => CgK.pure' h1
  | .proj S i e, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs e d he.2) fun _ h1 => CgK.pure' ⟨he.1, h1⟩
  | .bvar _, d, he | .fvar _, d, he | .mvar _, d, he | .sort _, d, he | .const _ _, d, he | .lit _, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.pure' he

variable (nps : Nat)

theorem elimLoopK_cg (hE : ECongK Q indK indK' contains contains') : ∀ (fuel i : Nat),
    CgK Q (fun _ => True) (elimLoopK indK contains lvls nps fuel i) (elimLoopK indK' contains' lvls nps fuel i)
  | 0, _ => by unfold elimLoopK; exact CgK.throw' _
  | fuel + 1, i => by
    unfold elimLoopK
    refine CgK.get_bind' fun s₀ h₀ => ?_
    split
    · rename_i hi
      have ht := h₀.1 _ (Array.getElem_mem_toList hi)
      refine CgK.bind' (R := fun cs : List Constructor => ∀ c ∈ cs, Good Q c.type)
        (CgK.mapM' _ fun x hx => ?_) fun cs hcs =>
          CgK.bind' (CgK.modify' fun s hs => hs.setT ht.1 hcs (h₀.2.2 _ (Array.getElem_mem_toList hi) : QVName s₀.types[i].name))
            fun _ _ => elimLoopK_cg hE fuel (i + 1)
      try dsimp only
      cases hs : paramsK nps x.type with
      | none => exact CgK.throw' _
      | some p =>
        obtain ⟨Ps, body⟩ := p
        try dsimp only
        have hg := good_paramsK nps (ht.2 _ hx) hs
        exact CgK.bind' (replaceAllK_cg lvls hE Ps hg.1 body 0 hg.2) fun r hr => CgK.pure' (good_forallTelK hg.1 hr)
    · exact CgK.pure' trivial

end

/-- `elimK` at two reader pairs agreeing where it reads: equal, and its types and auxiliary keys are over `Q`. -/
theorem elimK_cg {Q : Name → Prop} {indK indK' : Name → Option IndK} {contains contains' : Name → Bool}
    (hE : ECongK Q indK indK' contains contains') {lps : List Name} {nps : Nat} {tys : List InductiveType}
    (htys : ∀ t ∈ tys, Good Q t.type ∧ ∀ c ∈ t.ctors, Good Q c.type) (htq : QVFree tys) (ov : List Expr × List Expr)
    (fuel : Nat) :
    elimK indK' contains' lps nps tys ov fuel = elimK indK contains lps nps tys ov fuel ∧
      ∀ et, elimK indK contains lps nps tys ov fuel = .ok et →
        (∀ t ∈ et.types, Good Q t.type ∧ ∀ c ∈ t.ctors, Good Q c.type) ∧ (∀ a ∈ et.aux, Good Q a.1 ∧ Q a.2) ∧
          QVFree et.types := by
  have h0 : EIK Q ({ types := tys.toArray, ov } : ElimStK) :=
    ⟨fun t ht => htys t (by simpa using ht), fun a ha => by simp at ha, fun t ht => htq t (by simpa using ht)⟩
  obtain ⟨heq, hp⟩ := elimLoopK_cg (lps.map .param) nps hE fuel 0 _ h0
  unfold elimK
  simp only [bind, StateT.run, Except.bind] at heq hp ⊢
  rw [← heq]
  refine ⟨rfl, ?_⟩
  revert hp
  cases elimLoopK indK contains (lps.map .param) nps fuel 0 { types := tys.toArray, ov } with
  | error e => intro _ et h; cases h
  | ok p =>
    intro hp et h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun t ht => hp.1.1 t (by simpa using ht), fun a ha => hp.1.2.1 a (by simpa using ha),
      fun t ht => hp.1.2.2 t (by simpa using ht)⟩

end Soulgem.SpecK.Transfer
/-!
# The nested step's record at a closure's data is the prefix's

`nestedE` (Defs.lean) is `udOfK`, then `elim`, then `buildNested` (= `buildK` on the rendered translation), then
`familiesForK`. The first three stages read the closure's data only through `Agree`'s readers, `indOf rec` and the
presence of the auxiliary names `elim` may choose. The families name blocks by position in `rec`, so they are left
free.
-/
namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK


/-- `nestedE`'s user declaration, translation and block, without the families. -/
def nestedCore (r : Option (UDecl × Translated × SBlock × List Fam)) : Option (UDecl × Translated × SBlock) :=
  r.map fun x => (x.1, x.2.1, x.2.2.1)

/-- `indKOf` is closed at `P` over the log `E`: a name of `P` with an inductive entry
has its block's members, its type and its constructor types, as stated, over `P`. `elimK` reads `indK` at the members
(`elimLoopK`) and at the heads of the constructor bodies it instantiates (`replaceIfNestedK`). -/
def IndKClosed (P : Name → Prop) (E : List KDecl) : Prop :=
  ∀ c, P c → ∀ info, indKOf (E.map KDecl.decl) c = some info →
    (∀ J ∈ info.all, P J) ∧ Good P info.type ∧ ∀ ct ∈ info.ctors, Good P ct.2

/-- An auxiliary key's head is the user type `C` of a record of `rec` (`iotaOfNested` reads `C.rec`). -/
def AuxHeadIn (rec : List RBlock) (a : Aux) : Prop :=
  ∃ C us, (headArgs a.key).1 = .const C us ∧ (RBlock.find rec C).isSome

/-- Every reader `buildNested`'s `whnfK` and `elim` consult reads nothing at `x` (the
rendered block names its auxiliary types, and `whnfS` reads `look` then `iota` at a constant head). -/
def ReadersNone (core : Name → Bool) (E : List KDecl) (env : VEnv) (rec : List RBlock) (x : Name) : Prop :=
  defValOf E x = none ∧ (recViewG core E rec).iota x = none ∧ (recViewG core E rec).ctor x = none ∧
    (recViewG core E rec).small x = false ∧ typeOfEnvV (recViewG core E rec).small env x = none ∧
    siteOfAll core rec x = none ∧
    indOf rec x = none ∧ indKOf (E.map KDecl.decl) x = none

/-- Every auxiliary key's head is a record's user type: `nestedE`'s last guard. -/
theorem nestedE_auxHeads {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedE core n E env rec lps nps tys recs = some (ud, tr, b, fams)) : ∀ a ∈ tr.aux, AuxHeadIn rec a := by
  unfold nestedE at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨ud', -, et, -, b', -, u, -, Ps, -, aux, -, u', hg, certs, -, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -, -⟩ := h
  split at hg
  · rename_i hall
    intro a ha
    unfold AuxHeadIn
    have h1 := List.all_eq_true.mp hall a ha
    revert h1
    cases (headArgs a.key).1 with
    | const C us => exact fun h1 => ⟨C, us, rfl, h1⟩
    | _ => intro h1; cases h1
  · exact nomatch hg

/-! ### The stated constructor names are the record's: `buildK`, `udOfK` and `elim` keep them -/

/-- `buildK`'s record has the kernel declaration's constructor names. -/
theorem buildK_ctorNames {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {b : SBlock} {n : Nat} (h : buildK n look kv typeOf rec lps nps tys = some b) :
    b.types.map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)) := by
  unfold buildK at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨teles, hteles, _, _, _, _, types, htypes, _, _, _, _, rfl⟩ := h
  have hlen : teles.length = tys.length := by
    simpa using congrArg List.length
      (mapM_some_map (fun t => teleK (whnfK look kv _ (siteInfo kv.core rec) n) n [] t.type) (fun _ => ()) (fun _ => ())
        (fun _ _ _ => rfl) hteles)
  rw [mapM_some_map _ (fun x => x.1.ctors.map (·.name)) (fun t => t.ctors.map (·.name)) ?_ htypes]
  · show (tys.zip teles).map ((fun t => t.ctors.map (·.name)) ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq hlen.symm)]
  · intro x y e
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨cs, hcs, -, -, -, -, rfl⟩ := e
    refine mapM_some_map _ (·.name) (·.name) (fun c sc e => ?_) hcs
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨-, -, ⟨-, -⟩, -, -, -, rfl⟩ := e
    rfl

/-- `udOfK`'s user declaration has the kernel declaration's constructor names. -/
theorem udOfK_ctorNames {n : Nat} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {ud : UDecl} (h : udOfK n look kv typeOf rec lps nps tys = some ud) :
    ud.types.map (fun t => t.ctors.map Prod.fst) = tys.map (fun t => t.ctors.map (·.name)) := by
  unfold udOfK at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨types, htypes, rfl⟩ := h
  refine mapM_some_map _ _ _ (fun t v e => ?_) htypes
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨-, -, cs, hcs, rfl⟩ := e
  refine mapM_some_map _ _ _ (fun c p e => ?_) hcs
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  rfl

/-- A nested step's user types carry the kernel declaration's constructor names: `buildK` keeps `elimK`'s, which
keeps the user's. -/
theorem nestedE_ctorNames {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedE core n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
    (b.types.take ud.types.length).map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)) := by
  unfold nestedE at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨ud', hud, et, het, b', hb, u, -, Ps, -, aux, -, u', -, certs, -, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl, -⟩ := h
  have hel : elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) = .ok et := by
    revert het; unfold elimE
    cases elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) <;>
      simp [Except.toOption]
  obtain ⟨hlen, hnm⟩ := elimK_ctorNames hel
  have hl := congrArg List.length (udOfK_ctorNames hud)
  simp only [List.length_map] at hl
  rw [hl, List.map_take, buildK_ctorNames hb, ← List.map_take]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_take]
    have := (hnm i (by simpa using h2)).2
    rwa [getElem!_pos et.types i (by simp at h1; omega)] at this

/-- A nested step's user types carry the kernel declaration's type names (`buildK` keeps `elimK`'s, which keeps the
user's). -/
theorem nestedE_names {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedE core n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
    (b.types.take ud.types.length).map (·.name) = tys.map (·.name) := by
  unfold nestedE at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨ud', hud, et, het, b', hb, u, -, Ps, -, aux, -, u', -, certs, -, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl, -⟩ := h
  have hel : elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) = .ok et := by
    revert het; unfold elimE
    cases elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) <;>
      simp [Except.toOption]
  obtain ⟨hlen, hnm⟩ := elimK_ctorNames hel
  have hl := congrArg List.length (udOfK_ctorNames hud)
  simp only [List.length_map] at hl
  rw [hl, List.map_take, buildK_names hb, ← List.map_take]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_take]
    have := (hnm i (by simpa using h2)).1
    rwa [getElem!_pos et.types i (by simp at h1; omega)] at this


end Soulgem.SpecK.Transfer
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
/-! # `chain_agree`: the closure's data agrees with `AdmitsK`'s prefix

Appended to Transfer.lean (build: gate/chain_build.sh). Part 1: a `trF` result is `TrK`'s image (`trF_trK_eq`), so a
closure-side `trF` image that `trF_agree` carries to the prefix is the image `AdmitsK`'s `DefImage` fixed. -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem bind_eq_some' {α β : Type} {a : Option α} {f : α → Option β} {r : β} (h : a.bind f = some r) :
    ∃ x, a = some x ∧ f x = some r := by
  cases a with
  | none => exact nomatch h
  | some x => exact ⟨x, rfl, h⟩

/-- `trF` at any fuel gives `TrK`'s image, when both exist. The projection's `inferK` and `whnfK` agree across fuels
(`inferK_mono`, `whnfK_mono`); the string literal's image is its constructor form's (`trCore_strLit`). -/
theorem trF_trK_eq {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} {Γk : List Expr} {Γ : List VExpr} {e : Expr} {e' : VExpr}
    (h : TrK look kv env rec Us U Γk Γ e e') :
    ∀ {m : Nat} {x : VExpr}, trF look kv (typeOfEnvV kv.small env) rec Us m Γk e = some x → x = e' := by
  induction h with
  | bvar =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, Option.some.injEq] at hx; exact hx.symm
  | sort hu =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, hu, Option.map_some, Option.some.injEq] at hx; exact hx.symm
  | const _ hus _ =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, hus, Option.map_some, Option.some.injEq] at hx; exact hx.symm
  | app _ _ _ _ ihf iha =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨f₁, hf, hx⟩ := bind_eq_some' hx
      obtain ⟨a₁, ha, hx⟩ := bind_eq_some' hx
      cases hx
      rw [ihf (m := m + 1) hf, iha (m := m + 1) ha]
  | lam _ _ _ iht ihb =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨t₁, ht, hx⟩ := bind_eq_some' hx
      obtain ⟨b₁, hb, hx⟩ := bind_eq_some' hx
      cases hx
      rw [iht (m := m + 1) ht, ihb (m := m + 1) hb]
  | forallE _ _ _ _ iht ihb =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨t₁, ht, hx⟩ := bind_eq_some' hx
      obtain ⟨b₁, hb, hx⟩ := bind_eq_some' hx
      cases hx
      rw [iht (m := m + 1) ht, ihb (m := m + 1) hb]
  | letE _ _ _ _ _ _ _ ihb =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨_, _, hx⟩ := bind_eq_some' hx
      obtain ⟨_, _, hx⟩ := bind_eq_some' hx
      exact ihb hx
  | litNat _ =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, litImage, Option.some.injEq] at hx; exact hx.symm
  | litStr h =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo, litImage, litRoot, typeOfEnvV, h, Option.map_some, Option.isSome_some, ↓reduceIte,
        Option.some.injEq] at hx
      exact hx.symm
  | litStrQ h0 h =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo, litImage, litRoot, typeOfEnvV, h0, h, Option.map_none, Option.map_some,
        Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx
      exact hx.symm
  | litStrV h0 hq h =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo, litImage, litRoot, typeOfEnvV, h0, hq, h, Option.map_none, Option.map_some,
        Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx
      exact hx.symm
  | mdata _ ih =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo] at hx; exact ih (m := m + 1) hx
  | @proj Γk Γ S i e e' Tk T Timg ls ps A n st _ hinf hwh _ hsp hst hi hls hps _ _ _ ihe ihT =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨e₁, he, hx⟩ := bind_eq_some' hx
      obtain ⟨Tk₁, hTk, hx⟩ := bind_eq_some' hx
      obtain ⟨T₁, hT, hx⟩ := bind_eq_some' hx
      obtain ⟨Ti₁, hTi, hx⟩ := bind_eq_some' hx
      obtain rfl := ihe (m := m + 1) he
      obtain rfl : Tk₁ = Tk := OLe.eq_of_mono (fun hnm => inferK_mono hnm Γk e) hTk hinf
      obtain rfl : T₁ = T := OLe.eq_of_mono (fun hnm => whnfK_mono hnm Γk Tk₁) hT hwh
      obtain rfl := ihT hTi
      simp only [hsp, siteOfAll_of_siteOf hst, hi, hls, hps, BEq.rfl, decide_true, Bool.and_self, Bool.true_and,
        guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hx
      exact hx.symm
  | @projM Γk Γ S i e e' Tk T Timg ls args A n s _ hinf hwh _ hsp hst hi hls hps _ _ _ ihe ihT =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨e₁, he, hx⟩ := bind_eq_some' hx
      obtain ⟨Tk₁, hTk, hx⟩ := bind_eq_some' hx
      obtain ⟨T₁, hT, hx⟩ := bind_eq_some' hx
      obtain ⟨Ti₁, hTi, hx⟩ := bind_eq_some' hx
      obtain rfl := ihe (m := m + 1) he
      obtain rfl : Tk₁ = Tk := OLe.eq_of_mono (fun hnm => inferK_mono hnm Γk e) hTk hinf
      obtain rfl : T₁ = T := OLe.eq_of_mono (fun hnm => whnfK_mono hnm Γk Tk₁) hT hwh
      obtain rfl := ihT hTi
      simp only [hsp, hst, hi, hls, hps, BEq.rfl, decide_true, Bool.and_self, Bool.true_and,
        guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hx
      exact hx.symm
  | @projPi Γk Γ S i e e' Tk T Timg ls args A n s _ hinf hwh _ hsp hps hi hls hargs _ _ ihe ihT =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨e₁, he, hx⟩ := bind_eq_some' hx
      obtain ⟨Tk₁, hTk, hx⟩ := bind_eq_some' hx
      obtain ⟨T₁, hT, hx⟩ := bind_eq_some' hx
      obtain ⟨Ti₁, hTi, hx⟩ := bind_eq_some' hx
      obtain rfl := ihe (m := m + 1) he
      obtain rfl : Tk₁ = Tk := OLe.eq_of_mono (fun hnm => inferK_mono hnm Γk e) hTk hinf
      obtain rfl : T₁ = T := OLe.eq_of_mono (fun hnm => whnfK_mono hnm Γk Tk₁) hT hwh
      obtain rfl := ihT hTi
      simp only [hsp, siteOfAll_none_of_piSiteOf hps, hps, hi, hls, hargs, BEq.rfl, decide_true, Bool.and_self,
        Bool.true_and, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at hx
      exact hx.symm

/-! ## Part 2: chain shape. `Step` is one `AdmitsK` step without its typing premises and image functions: what each
step adds to the log, the environment and the records. Both the prefix (`AdmitsK`) and the closure (GenItem's log)
are `Steps` chains from `base`; the readers' locality is proved once over `Step`. -/

/-- The constants a record adds: its user types, their constructors, and its recursors (a plain record's
`recName`s, a nested record's restored `nestedRecs`). -/
def rbNames (r : RBlock) : List Name :=
  (r.b.types.take r.nuser).map (·.name) ++ ((r.b.types.take r.nuser).flatMap (·.ctors)).map (·.name) ++
    (if r.tr.aux.isEmpty then (List.range r.b.ntypes).map r.b.recName else (nestedRecs r.tr r.b r.nuser).map (·.name))

/-- What the step lemmas read of a core entry: the quotient, an axiom, or a single-type inductive of `coreShape`
whose type is a constant of `base`. `CoreMatches` gives it (`CoreMatches.coreLike`), and a closure's core entry is
checked for it (it is decidable). -/
def CoreLike (base : VEnv) (d : Declaration) : Prop :=
  d = .quotDecl ∨ (∃ v, d = .axiomDecl v) ∨
    ∃ lps nps t, d = .inductDecl lps nps [t] false ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape ∧
      base.constants t.name ≠ none

theorem CoreMatches.coreLike {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv}
    {rec : List RBlock} {base : VEnv} {d : Declaration} (h : CoreMatches look kv env rec base d) : CoreLike base d := by
  rcases h with ⟨h, -⟩ | ⟨-, hcs, hm⟩
  · exact .inl h
  · cases d with
    | axiomDecl v => exact .inr (.inl ⟨v, rfl⟩)
    | inductDecl lps nps tys u =>
      obtain ⟨hu, t, rfl, hrow⟩ := hm
      subst hu
      obtain ⟨ci, hci, -⟩ := hcs (t.name, lps, t.type) (by simp [declConsts])
      exact .inr (.inr ⟨lps, nps, t, rfl, hrow, by rw [hci]; exact Option.some_ne_none _⟩)
    | _ => exact hm.elim

theorem CoreLike.not_def {base : VEnv} {d : Declaration} (h : CoreLike base d) :
    (∀ v, d ≠ .defnDecl v) ∧ (∀ v, d ≠ .thmDecl v) ∧ (∀ v, d ≠ .opaqueDecl v) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro v rfl <;> rcases h with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h

/-- `Nonempty`'s core record (`coreRecK`) and the names it records. -/
abbrev neR : RBlock := RBlock.plain Core.nonemptyBlock

def neNames : List Name := [`Nonempty, `Nonempty.intro, `Nonempty.rec]

/-- The core inductive a name's core readers (`coreIota`, `coreCtorParams`, `indParamsOf` at a core type) read. -/
def coreDep (c : Name) : Option Name :=
  if c = `Eq ∨ c = `Eq.refl ∨ c = `Eq.rec then some `Eq
  else if c = `Iff ∨ c = `Iff.intro ∨ c = `Iff.rec then some `Iff
  else if c = `Nonempty ∨ c = `Nonempty.intro ∨ c = `Nonempty.rec then some `Nonempty
  else none

/-- The names the core readers can return something at: all in `base` (`HBase`). -/
def coreNames : List Name :=
  [`Eq, `Eq.refl, `Eq.rec, `Iff, `Iff.intro, `Iff.rec, `Nonempty, `Nonempty.intro, `Nonempty.rec]


/-- The core entry `d` is the first of its name (`AdmitsK.core`'s `freshK`): `indKOf`, which `elimE` reads, then
keeps its value at a core name a closure already holds (`Step.indKOf_eq`; a second `Eq` entry could state another
`Expr` type, which `CoreLike` does not pin). -/
def coreFirstP (has : Name → Bool) : Declaration → Bool
  | .inductDecl _ _ [t] _ => !has t.name
  | _ => true

abbrev coreFirst (E : List KDecl) : Declaration → Bool := coreFirstP (hasCoreDecl E)

/-- A core entry is the first of its name, and at a `Nonempty` entry `Nonempty`'s names are present (`AdmitsK.core`'s
`freshK`, `HBase`). -/
def neOk (E : List KDecl) (env : VEnv) (d : Declaration) : Bool :=
  coreFirst E d && (!isNonemptyDecl d || (!hasCoreDecl E `Nonempty && neNames.all fun y => (env.constants y).isSome))

theorem neOk_spec {E : List KDecl} {env : VEnv} {d : Declaration} (h : neOk E env d = true)
    (hd : isNonemptyDecl d = true) : hasCoreDecl E `Nonempty = false ∧ ∀ y ∈ neNames, env.constants y ≠ none := by
  simp only [neOk, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    Option.isSome_iff_ne_none] at h
  exact h.2

theorem neOk_first {E : List KDecl} {env : VEnv} {d : Declaration} (h : neOk E env d = true) : coreFirst E d = true := by
  simp only [neOk, Bool.and_eq_true] at h; exact h.1

/-- A step: a core entry records `Nonempty`'s block (`coreRecK`) when it is the first `Nonempty` entry
(`AdmitsK.core`'s `freshK`); a plain block's environment gains its eta rules only when it is not recursive
(`plainEnvK`). -/
inductive Step (base : VEnv) : List KDecl → VEnv → List RBlock → List KDecl → VEnv → List RBlock → Prop where
  | core {E env rec k} : CoreLike base k.decl → neOk E env k.decl = true →
      Step base E env rec (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E env env₁ rec} {dv : DefinitionVal} {ci : VDefVal} : ci.name = dv.name →
      env.addConst ci.name ci.toVConstant = some env₁ →
      Step base E env rec (E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq ci.toDefEq) rec
  | thm {E env env₁ env' rec} {tv : TheoremVal} {ci : VConstant} {nm : Name} {dfs : List VDefEq} : nm = tv.name →
      env.addConst nm ci = some env₁ → env' = dfs.foldl VEnv.addDefEq env₁ →
      Step base E env rec (E ++ [⟨.thmDecl tv, []⟩]) env' rec
  | opaq {E env env₁ rec} {ov : OpaqueVal} {ci : VConstant} {nm : Name} : nm = ov.name →
      env.addConst nm ci = some env₁ → Step base E env rec (E ++ [⟨.opaqueDecl ov, []⟩]) env₁ rec
  | plain {E env env₁ rec lps nps tys recs} {b : SBlock} : b.types.map (·.name) = tys.map (·.name) →
      b.add env = some env₁ →
      Step base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK tys b env₁)
        (rec ++ [RBlock.plain b])
  | nested {E env env₁ rec lps nps tys recs} {b : SBlock} {tr : Translated} {nuser : Nat} {fams : List Fam} :
      tr.aux ≠ [] → (∀ a ∈ tr.aux, AuxHeadIn rec a) → (b.types.take nuser).map (·.name) = tys.map (·.name) →
      nuser ≤ b.ntypes → addNested tr b nuser env = some env₁ → Step base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩])
        (addCertified tr b nuser rec fams env₁) (rec ++ [({ b := b, nuser := nuser, tr := tr } : RBlock)])

/-! `AdmitsK`'s `LitsPre` and `LitsEq` grow the environment around a step by literal constants and
equations, and its block steps' `piEnvK` by hidden projections and their equations. `LitGrow` is
that growth: the environment only grows, and every constant it gains is a stand-in (`IsStandIn`: a name under a root
of `standIns`: `_lit`, `_litq`, `_litv`, `_litp` and `_litj`). -/

/-- A name under a stand-in family's root (`standIns`). -/
def IsStandIn (x : Name) : Bool :=
  match rootP x with
  | some r => (standInOf? r).isSome
  | none => false

theorem isStandIn_of_litStep {x : Name} (h : IsLitStep x = true) : IsStandIn x = true := by
  unfold IsLitStep at h
  unfold IsStandIn
  revert h
  cases rootP x with
  | none => intro h; simp at h
  | some r =>
    intro h
    simp only at h ⊢
    cases hf : standInOf? r with
    | none => simp [hf] at h
    | some f => rfl

theorem rootS_prefixRoot (r : String) : ∀ I : Name, rootS (prefixRoot r I) = some r
  | .anonymous => rfl
  | .str p _ => by
    have ih := rootS_prefixRoot r p
    cases p with
    | anonymous => rfl
    | str q t => exact ih
    | num q k => exact ih
  | .num p _ => rootS_prefixRoot r p

theorem isStandIn_piNames (r : RBlock) (j i : Nat) : IsStandIn (piNames r j i) = true := by
  unfold IsStandIn
  rw [show rootP (piNames r j i) = some "_litj" from rootS_prefixRoot _ _]
  rfl

theorem addConst_new {e e' : VEnv} {n x : Name} {ci : VConstant} (h : e.addConst n ci = some e')
    (hx : e.constants x = none) (hx' : e'.constants x ≠ none) : x = n := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  cases h
  by_cases hne : x = n
  · exact hne
  · exfalso; apply hx'
    show (if n = x then some ci else e.constants x) = none
    rw [if_neg (Ne.symm hne)]; exact hx

def LitGrow (env env' : VEnv) : Prop :=
  env ≤ env' ∧ ∀ x, env'.constants x ≠ none → env.constants x = none → IsStandIn x = true

theorem LitGrow.refl (env : VEnv) : LitGrow env env := ⟨.rfl, fun _ h h' => absurd h' h⟩

theorem LitGrow.trans {a b c : VEnv} (h1 : LitGrow a b) (h2 : LitGrow b c) : LitGrow a c := by
  refine ⟨h1.1.trans h2.1, fun x hc ha => ?_⟩
  cases hb : b.constants x with
  | none => exact h2.2 x hc hb
  | some _ => exact h1.2 x (by rw [hb]; exact Option.some_ne_none _) ha

/-- One literal-step constant added. -/
theorem LitGrow.addConst {env env' : VEnv} {n : Name} {ci : VConstant} (hadd : env.addConst n ci = some env')
    (hn : IsLitStep n = true) : LitGrow env env' :=
  ⟨VEnv.addConst_le hadd, fun x hc ha => by rw [addConst_new hadd ha hc]; exact isStandIn_of_litStep hn⟩

theorem LitGrow.addDefEq (env : VEnv) (df : VDefEq) : LitGrow env (env.addDefEq df) :=
  ⟨VEnv.addDefEq_le, fun _ hc ha => absurd ha hc⟩

theorem bndIntro_grow {env env' : VEnv} (h : BndIntro env env') : LitGrow env env' := by
  cases h with
  | old _ => exact LitGrow.refl _
  | new _ _ _ hadd => exact (LitGrow.addConst hadd rfl).trans (LitGrow.addDefEq _ _)

theorem slotsIntro_grow : ∀ {env : VEnv} {ks : List Slot} {env' : VEnv}, SlotsIntro env ks env' → LitGrow env env'
  | _, _, _, .nil => LitGrow.refl _
  | _, _, _, .old _ h => slotsIntro_grow h
  | _, k :: _, _, .new _ _ _ _ hadd h =>
    (LitGrow.addConst hadd (by cases k <;> rfl)).trans (slotsIntro_grow h)

theorem litsIntro_grow : ∀ {env : VEnv} {ss : List String} {env' : VEnv}, LitsIntro env ss env' → LitGrow env env'
  | _, _, _, .nil => LitGrow.refl _
  | _, _, _, .old _ h => litsIntro_grow h
  | _, _, _, .new _ _ hadd h => (LitGrow.addConst hadd rfl).trans (litsIntro_grow h)
  | _, _, _, .newQ _ _ hB hS _ hadd h =>
    (bndIntro_grow hB).trans ((slotsIntro_grow hS).trans ((LitGrow.addConst hadd rfl).trans (litsIntro_grow h)))
  | _, _, _, .newV _ _ _ _ hadd h => (LitGrow.addConst hadd rfl).trans (litsIntro_grow h)

theorem litsEq_grow : ∀ {env : VEnv} {ss : List String} {env' : VEnv}, LitsEq env ss env' → LitGrow env env'
  | _, _, _, .nil => LitGrow.refl _
  | _, _, _, .cons _ _ h => (LitGrow.addDefEq _ _).trans (litsEq_grow h)
  | _, _, _, .consQ _ _ _ h => (LitGrow.addDefEq _ _).trans (litsEq_grow h)

theorem litsPre_grow {E : List KDecl} {d : Declaration} {env env' : VEnv} (h : LitsPre E d env env') :
    LitGrow env env' :=
  let ⟨_, h1, h2⟩ := h
  (litsIntro_grow h1).trans (litsEq_grow h2)

inductive Steps (base : VEnv) : List KDecl → VEnv → List RBlock → Prop where
  | base : Steps base [] base []
  | step {E env rec E' env' rec'} : Steps base E env rec → Step base E env rec E' env' rec' → Steps base E' env' rec'
  | grow {E env env' rec} : Steps base E env rec → LitGrow env env' → Steps base E env' rec

theorem foldl_addDefEq_constants (dfs : List VDefEq) (e : VEnv) : (dfs.foldl VEnv.addDefEq e).constants = e.constants := by
  induction dfs generalizing e with
  | nil => rfl
  | cons d ds ih => exact ih (e.addDefEq d)

/-- A member's hidden projections: constants under `_litj`, then equations. -/
theorem addPiProj_grow {r : RBlock} {j : Nat} {c : SCtor} {env env' : VEnv}
    (h : r.addPiProj (piNames r j) j c env = some env') : LitGrow env env' := by
  obtain ⟨e, he, rfl⟩ := Nested.addPiProj_spec h
  obtain ⟨-, -, hle, hcs, -, -⟩ := addFold_spec he
  refine ⟨hle.trans (Nested.le_foldl_addDefEq _ _), fun x hx hn => ?_⟩
  rw [foldl_addDefEq_constants] at hx
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rcases hcs x ci hci with ⟨p, hp, hpx, -⟩ | h0
  · subst hpx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact isStandIn_piNames r j i
  · rw [hn] at h0; cases h0

theorem piEnvK_grow {tys : List InductiveType} {r : RBlock} {env env' : VEnv} (h : piEnvK tys r env = some env') :
    LitGrow env env' := by
  unfold piEnvK at h
  refine foldlM_inv (P := LitGrow env) _ (fun j _ e e' he hs => he.trans ?_) (LitGrow.refl env) h
  split at hs
  · obtain rfl := Option.some.inj hs
    exact LitGrow.refl _
  · split at hs
    · cases hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨e₁, h₁, h₂⟩ := hs
    refine (addPiProj_grow h₁).trans ?_
    split at h₂
    · obtain rfl := Option.some.inj h₂
      exact LitGrow.addDefEq _ _
    · obtain rfl := Option.some.inj h₂
      exact LitGrow.refl _

theorem addEta_constants (b : SBlock) (e : VEnv) : (b.addEta e).constants = e.constants :=
  foldl_addDefEq_constants _ e

theorem plainEnvK_constants (tys : List InductiveType) (b : SBlock) (e : VEnv) :
    (plainEnvK tys b e).constants = e.constants := by
  unfold plainEnvK; split
  · rfl
  · exact addEta_constants b e

theorem addCertified_constants (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam)
    (e : VEnv) : (addCertified tr b nuser rec fams e).constants = e.constants :=
  foldl_addDefEq_constants _ e

theorem iotaFold_constants (b : SBlock) (e : VEnv) : (BlockModel.iotaFold b e).constants = e.constants := by
  unfold BlockModel.iotaFold
  induction List.range b.ntypes generalizing e with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih]
    induction List.range (b.types[d]!).ctors.length generalizing e with
    | nil => rfl
    | cons q qs ih' => exact ih' (e.addDefEq _)

theorem nIotaFold_constants (tr : Translated) (b : SBlock) (nuser : Nat) (e : VEnv) :
    (Nested.nIotaFold tr b nuser e).constants = e.constants :=
  foldl_addDefEq_constants _ e

/-- A step's environment: below the next, and every constant it gains is fresh before. The gained names of a
record step are its `rbNames`; of a constant step its name. -/
theorem Step.le {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') : env ≤ env' := by
  cases h with
  | core => exact .rfl
  | defn _ hadd => exact (VEnv.addConst_le hadd).trans VEnv.addDefEq_le
  | thm _ hadd he => subst he; exact (VEnv.addConst_le hadd).trans (Nested.le_foldl_addDefEq _ _)
  | opaq _ hadd => exact VEnv.addConst_le hadd
  | plain _ hadd =>
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
    rw [BlockModel.withTypes_eq] at h1
    exact ((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans (addFold_spec h3).2.2.1).trans
      (Nested.le_iotaFold _ e₃)).trans (plainEnvK_le _ _ _)
  | nested _ _ _ _ hadd =>
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
    refine (((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans (addFold_spec h3).2.2.1).trans ?_
    exact (Nested.le_foldl_addDefEq _ _).trans (Nested.le_foldl_addDefEq _ _)

/-! ## Part 3: a step keeps every reader at a name present before it

The step's new names are fresh in its environment (`addConst`, `addFold`), so a name present before is none of them;
each reader below finds, at such a name, what it found before. -/

/-- Induction from the right end of a list (core has no `List.reverseRecOn`). -/
theorem list_snoc_induction {α : Type} {motive : List α → Prop} (l : List α) (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) : motive l := by
  have h : ∀ m : List α, motive m.reverse := by
    intro m
    induction m with
    | nil => exact nil
    | cons a m ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using h l.reverse

theorem fresh_of_le {e e' : VEnv} (h : e ≤ e') {x : Name} (hx : e'.constants x = none) : e.constants x = none := by
  cases hc : e.constants x with
  | none => rfl
  | some ci => rw [h.1 hc] at hx; cases hx

theorem addConst_fresh {e e' : VEnv} {x : Name} {ci : VConstant} (h : e.addConst x ci = some e') :
    e.constants x = none := by
  unfold VEnv.addConst at h; split at h <;> simp_all

theorem ne_of_fresh {e : VEnv} {x y : Name} (hx : e.constants x ≠ none) (hy : e.constants y = none) : y ≠ x := by
  rintro rfl; exact hx hy

/-- A record a step adds: its user types, their constructors and its recursors are fresh. -/
structure RFresh (env : VEnv) (r : RBlock) : Prop where
  types : ∀ t ∈ r.b.types.take r.nuser, env.constants t.name = none
  ctors : ∀ t ∈ r.b.types.take r.nuser, ∀ c ∈ t.ctors, env.constants c.name = none
  shape : (r.tr.types = [] ∧ r.tr.aux = [] ∧ r.nuser = r.b.ntypes ∧ ∀ d < r.b.ntypes, env.constants (r.b.recName d) = none)
    ∨ (r.tr.aux ≠ [] ∧ ∀ o ∈ nestedRecs r.tr r.b r.nuser, env.constants o.name = none)

theorem plain_fresh {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) : RFresh env (RBlock.plain b) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, -⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  have s1 := addFold_spec h1
  have s2 := addFold_spec h2
  have s3 := addFold_spec h3
  have hnt : (RBlock.plain b).b.types.take (RBlock.plain b).nuser = b.types := by
    simp [RBlock.plain, SBlock.ntypes]
  refine ⟨?_, ?_, .inl ⟨rfl, rfl, rfl, ?_⟩⟩
  · rw [hnt]; intro t ht
    exact s1.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · rw [hnt]; intro t ht c hc
    exact fresh_of_le s1.2.2.1 (s2.1 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩))
  · intro d hd
    exact fresh_of_le s1.2.2.1 (fresh_of_le s2.2.2.1 (s3.1 _ (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)))

theorem nested_fresh {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested tr b nuser env = some env₁) :
    RFresh env ({ b := b, nuser := nuser, tr := tr } : RBlock) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, -⟩ := Nested.addNested_spec hadd
  have s1 := addFold_spec h1
  have s2 := addFold_spec h2
  have s3 := addFold_spec h3
  refine ⟨?_, ?_, .inr ⟨haux, ?_⟩⟩
  · intro t ht
    exact s1.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · intro t ht c hc
    exact fresh_of_le s1.2.2.1 (s2.1 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩))
  · intro o ho
    exact fresh_of_le s1.2.2.1 (fresh_of_le s2.2.2.1 (s3.1 _ (List.mem_map.mpr ⟨o, ho, rfl⟩)))

/-- What a step adds to the entries and records: one entry `k`; no record, or one fresh record. -/
theorem RFresh.rbNames {env : VEnv} {r : RBlock} (hr : RFresh env r) :
    ∀ y ∈ rbNames r, env.constants y = none := by
  intro y hy
  unfold Transfer.rbNames at hy
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (⟨t, ht, rfl⟩ | ⟨c, ⟨t, ht, hc⟩, rfl⟩) | hy
  · exact hr.types t ht
  · exact hr.ctors t ht c hc
  · split at hy
    · next ha =>
      rcases hr.shape with ⟨-, -, -, hd⟩ | ⟨h1, -⟩
      · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hy
        exact hd d (List.mem_range.mp hd')
      · exact absurd (List.isEmpty_iff.mp ha) h1
    · next ha =>
      rcases hr.shape with ⟨-, h2, -, -⟩ | ⟨-, ho⟩
      · exact absurd (List.isEmpty_iff.mpr h2) ha
      · obtain ⟨o, ho', rfl⟩ := List.mem_map.mp hy
        exact ho o ho'

/-- A record's shape: plain (no translation, every type a user type) or nested (auxiliary types, so `RBlock.find` never reads `types[d]!` past the end). -/
def RShape (r : RBlock) : Prop :=
  (r.tr.types = [] ∧ r.tr.aux = [] ∧ r.nuser = r.b.ntypes) ∨ (r.tr.aux ≠ [] ∧ r.nuser ≤ r.b.ntypes)

/-- A record a step appends: fresh (a block), or `Nonempty`'s core record before any `Nonempty` entry. -/
def RNew (E : List KDecl) (env : VEnv) (r : RBlock) : Prop :=
  RShape r ∧ (RFresh env r ∨ (r = neR ∧ hasCoreDecl E `Nonempty = false))

/-- A name a step keeps every reader at: present, with its core declaration taken. -/
def Kept (E : List KDecl) (env : VEnv) (x : Name) : Prop :=
  env.constants x ≠ none ∧ ∀ m, coreDep x = some m → hasCoreDecl E m = true

theorem rbNames_neR : rbNames neR = neNames := rfl

theorem coreDep_neNames {x : Name} (hx : x ∈ neNames) : coreDep x = some `Nonempty := by
  simp only [neNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

theorem RFresh.not_mem {env : VEnv} {r : RBlock} (hr : RFresh env r) {x : Name} (hx : env.constants x ≠ none) :
    x ∉ Transfer.rbNames r := fun hm => hx (hr.rbNames x hm)

/-- A kept name is none of an appended record's names. -/
theorem RNew.not_mem {E : List KDecl} {env : VEnv} {r : RBlock} (hr : RNew E env r) {x : Name}
    (hx : Kept E env x) : x ∉ rbNames r := by
  rcases hr.2 with hr | ⟨rfl, hne⟩
  · exact hr.not_mem hx.1
  · intro hm
    rw [rbNames_neR] at hm
    rw [hx.2 _ (coreDep_neNames hm)] at hne; cases hne

theorem coreRecK_eq (d : Declaration) (rec : List RBlock) :
    coreRecK d rec = if isNonemptyDecl d then rec ++ [neR] else rec := rfl

/-- A core step's records: the old ones and `coreRecK d []` (`[neR]` or nothing). -/
theorem coreRecK_split (d : Declaration) (rec : List RBlock) : coreRecK d rec = rec ++ coreRecK d [] := by
  unfold coreRecK; split <;> simp

theorem coreRecK_nil_plain (d : Declaration) : ∀ r ∈ coreRecK d [], r.tr.aux = [] := by
  intro r hr
  unfold coreRecK at hr; split at hr
  · obtain rfl := List.mem_singleton.mp (by simpa using hr); rfl
  · cases hr

theorem Step.shape {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') :
    ∃ k, E' = E ++ [k] ∧ (rec' = rec ∨ ∃ r, rec' = rec ++ [r] ∧ RNew E env r) := by
  cases h with
  | core _ hne =>
    rw [coreRecK_eq]; split
    · next h => exact ⟨_, rfl, .inr ⟨_, rfl, .inl ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, (neOk_spec hne h).1⟩⟩⟩
    · exact ⟨_, rfl, .inl rfl⟩
  | defn => exact ⟨_, rfl, .inl rfl⟩
  | thm => exact ⟨_, rfl, .inl rfl⟩
  | opaq => exact ⟨_, rfl, .inl rfl⟩
  | plain _ hadd => exact ⟨_, rfl, .inr ⟨_, rfl, .inl ⟨rfl, rfl, rfl⟩, .inl (plain_fresh hadd)⟩⟩
  | nested haux _ _ hnu hadd => exact ⟨_, rfl, .inr ⟨_, rfl, .inr ⟨haux, hnu⟩, .inl (nested_fresh haux hadd)⟩⟩

theorem hasCoreDecl_single (k : KDecl) (c : Name) :
    hasCoreDecl [k] c = (match k.decl with | .inductDecl _ _ [t] _ => t.name == c | _ => false) := by
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u => rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩ <;> simp [hasCoreDecl]
  | _ => simp [hasCoreDecl]

theorem hasCoreDecl_append (E : List KDecl) (k : KDecl) (n : Name) :
    hasCoreDecl (E ++ [k]) n = (hasCoreDecl E n || hasCoreDecl [k] n) := by
  simp only [hasCoreDecl, List.map_append, List.any_append]

theorem hasCoreDecl_single_ne {k : KDecl} (h : isNonemptyDecl k.decl = true) : hasCoreDecl [k] `Nonempty = true := by
  rw [hasCoreDecl_single]
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u =>
    rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩ <;> simp_all [isNonemptyDecl]
  | _ => simp [isNonemptyDecl] at h

theorem Step.hasCoreDecl_mono {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {m : Name} (hm : hasCoreDecl E m = true) : hasCoreDecl E' m = true := by
  obtain ⟨k, rfl, -⟩ := h.shape
  rw [hasCoreDecl_append, hm, Bool.true_or]

theorem defValOf_append (E : List KDecl) (k : KDecl) (x : Name) :
    defValOf (E ++ [k]) x = (match k.decl with
      | .defnDecl v => if v.name = x then some (v.levelParams, v.value) else defValOf E x
      | .thmDecl v => if v.name = x then some (v.levelParams, v.value) else defValOf E x
      | _ => defValOf E x) := by
  simp only [defValOf, List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rcases k with ⟨d, rs⟩
  cases d <;> rfl

/-- The constant a definition, theorem or opaque step adds is fresh; other steps add no `defValOf` entry. -/
theorem Step.defValOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') {x : Name}
    (hx : env.constants x ≠ none) : defValOf E' x = defValOf E x := by
  cases h with
  | core hc =>
    rw [defValOf_append]
    obtain ⟨h1, h2, -⟩ := hc.not_def
    split
    next v hv => exact absurd hv (h1 v)
    next v hv => exact absurd hv (h2 v)
    next => rfl
  | defn hn hadd =>
    rw [defValOf_append]; dsimp only
    rw [if_neg (by rw [← hn]; exact ne_of_fresh hx (addConst_fresh hadd))]
  | thm hn hadd _ =>
    rw [defValOf_append]; dsimp only
    rw [if_neg (by rw [← hn]; exact ne_of_fresh hx (addConst_fresh hadd))]
  | opaq => rw [defValOf_append]
  | plain => rw [defValOf_append]
  | nested => rw [defValOf_append]

theorem take_nuser {r : RBlock} (h : r.nuser = r.b.ntypes) : r.b.types.take r.nuser = r.b.types := by
  rw [h]; simp [SBlock.ntypes]

theorem RShape.plain_take {r : RBlock} (h : RShape r) (ha : r.tr.aux = []) :
    r.b.types.take r.nuser = r.b.types := by
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩
  · exact take_nuser h
  · exact absurd ha h

theorem RFresh.plain_take {env : VEnv} {r : RBlock} (hr : RFresh env r) (ha : r.tr.aux = []) :
    r.b.types.take r.nuser = r.b.types := by
  rcases hr.shape with ⟨-, -, h, -⟩ | ⟨h, -⟩
  · exact take_nuser h
  · exact absurd ha h

/-- The invariants of a chain from `base`: the environment holds `base`; every inductive entry's types are
present; every record is plain or nested, and its user types are present and not in `base`. -/
structure Inv (base : VEnv) (E : List KDecl) (env : VEnv) (rec : List RBlock) : Prop where
  le : base ≤ env
  ent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none
  recs : ∀ r ∈ rec, RShape r ∧
    ∀ t ∈ r.b.types.take r.nuser, (base.constants t.name = none ∨ r = neR) ∧ env.constants t.name ≠ none
  /-- Each auxiliary key's head is a user type of an earlier record (`iotaOfNested` reads
  that type's recursor, so it is present before any later step). -/
  auxHead : ∀ i (hi : i < rec.length), ∀ a ∈ (rec[i]'hi).tr.aux, AuxHeadIn (rec.take i) a

/-- The constant a definition, theorem or opaque entry declares. -/
def declDefName : Declaration → Option Name
  | .defnDecl v => some v.name
  | .thmDecl v => some v.name
  | .opaqueDecl v => some v.name
  | _ => none

structure Inv2 (base : VEnv) (E : List KDecl) (env : VEnv) (rec : List RBlock) : Prop where
  /-- A record's names are present and not in `base`, except `Nonempty`'s core record, which only a
  `Nonempty` entry adds. -/
  names : ∀ r ∈ rec, ∀ y ∈ rbNames r, env.constants y ≠ none ∧
    (base.constants y = none ∨ (r = neR ∧ hasCoreDecl E `Nonempty = true))
  defs : ∀ k ∈ E, ∀ y, declDefName k.decl = some y → env.constants y ≠ none ∧ base.constants y = none
  entCore : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
    base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape

theorem plain_present' {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) :
    ∀ t ∈ b.types, env₁.constants t.name ≠ none := by
  intro t ht hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  obtain ⟨ci, hci⟩ := (addFold_spec h1).2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hle : e₁ ≤ BlockModel.iotaFold b e₃ :=
    ((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (Nested.le_iotaFold _ _)
  have h' : (BlockModel.iotaFold b e₃).constants t.name = some ci := hle.1 hci
  rw [hn] at h'; cases h'

theorem plain_present {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) :
    ∀ t ∈ b.types, (b.addEta env₁).constants t.name ≠ none := by
  intro t ht hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  obtain ⟨ci, hci⟩ := (addFold_spec h1).2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hle : e₁ ≤ b.addEta (BlockModel.iotaFold b e₃) :=
    (((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (Nested.le_iotaFold _ _)).trans
      (BlockModel.addEta_le _ _)
  have h' : (b.addEta (BlockModel.iotaFold b e₃)).constants t.name = some ci := hle.1 hci
  rw [hn] at h'; cases h'

theorem nested_present {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat}
    (hadd : addNested tr b nuser env = some env₁) (rec : List RBlock) (fams : List Fam) :
    ∀ t ∈ b.types.take nuser, (addCertified tr b nuser rec fams env₁).constants t.name ≠ none := by
  intro t ht hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  obtain ⟨ci, hci⟩ := (addFold_spec h1).2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hle : e₁ ≤ addCertified tr b nuser rec fams (Nested.nIotaFold tr b nuser e₃) :=
    (((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (Nested.le_foldl_addDefEq _ _)).trans
      (Nested.le_foldl_addDefEq _ _)
  have h' : (addCertified tr b nuser rec fams (Nested.nIotaFold tr b nuser e₃)).constants t.name = some ci :=
    hle.1 hci
  rw [hn] at h'; cases h'

/-- The user constructors `addNested` declares are constants after the step. -/
theorem nested_ctor_present {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat}
    (hadd : addNested tr b nuser env = some env₁) (rec : List RBlock) (fams : List Fam) :
    ∀ c ∈ (b.types.take nuser).flatMap (·.ctors), (addCertified tr b nuser rec fams env₁).constants c.name ≠ none := by
  intro c hc hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  obtain ⟨ci, hci⟩ := (addFold_spec h2).2.2.2.2.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hle : e₂ ≤ addCertified tr b nuser rec fams (Nested.nIotaFold tr b nuser e₃) :=
    ((addFold_spec h3).2.2.1.trans (Nested.le_foldl_addDefEq _ _)).trans (Nested.le_foldl_addDefEq _ _)
  have h' : (addCertified tr b nuser rec fams (Nested.nIotaFold tr b nuser e₃)).constants c.name = some ci :=
    hle.1 hci
  rw [hn] at h'; cases h'

/-- Constructors that are constants of an environment with no new literal roots are `QVName`s. -/
theorem qvFreeC_of_present {env : VEnv} (hN : NoNewRoots env) {tys : List InductiveType}
    (hp : ∀ t ∈ tys, ∀ c ∈ t.ctors, env.constants c.name ≠ none) : QVFreeC tys := fun t ht c hc s =>
  have hx := hp t ht c hc
  ⟨fun he => hx (he ▸ (hN s).1), fun he => hx (he ▸ (hN s).2)⟩

theorem name_mem_of_map {α : Type} {f : α → Name} {l : List α} {l' : List InductiveType}
    (hn : l.map f = l'.map (·.name)) {t : InductiveType} (ht : t ∈ l') : ∃ a ∈ l, f a = t.name := by
  have : t.name ∈ l.map f := by rw [hn]; exact List.mem_map_of_mem ht
  exact List.mem_map.mp this

theorem coreMatches_ind {base : VEnv} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (hc : CoreLike base (.inductDecl lps nps tys u)) : ∀ t ∈ tys, base.constants t.name ≠ none := by
  rcases hc with h | ⟨_, h⟩ | ⟨_, _, t', h, -, hb⟩
  · cases h
  · cases h
  · cases h; intro t ht; rw [List.mem_singleton.mp ht]; exact hb

theorem present_of_le {e e' : VEnv} (h : e ≤ e') {x : Name} (hx : e.constants x ≠ none) : e'.constants x ≠ none := by
  intro hn
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rw [h.1 hci] at hn; cases hn

/-- `Inv.auxHead` after a step: an appended plain record has no aux; a nested one's aux
heads are found in the old `rec` (`Step.nested`'s premise), which is a prefix of the new. -/
theorem Step.auxHead {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) : ∀ i (hi : i < rec'.length), ∀ a ∈ (rec'[i]'hi).tr.aux, AuxHeadIn (rec'.take i) a := by
  have old : ∀ (r : RBlock) i (hi : i < (rec ++ [r]).length), i < rec.length →
      ∀ a ∈ ((rec ++ [r])[i]'hi).tr.aux, AuxHeadIn ((rec ++ [r]).take i) a := by
    intro r i hi hlt a ha
    rw [List.getElem_append_left hlt] at ha
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hI.auxHead i hlt a ha
  have last : ∀ (r : RBlock) i (hi : i < (rec ++ [r]).length), ¬ i < rec.length →
      (∀ a ∈ r.tr.aux, AuxHeadIn rec a) → ∀ a ∈ ((rec ++ [r])[i]'hi).tr.aux, AuxHeadIn ((rec ++ [r]).take i) a := by
    intro r i hi hlt hr a ha
    have hi' : i = rec.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _)] at ha
    simp only [Nat.sub_self, List.getElem_cons_zero] at ha
    rw [List.take_left' rfl]
    exact hr a ha
  cases h with
  | core =>
    rw [coreRecK_eq]; split
    · intro i hi a ha
      by_cases hlt : i < rec.length
      · exact old _ i hi hlt a ha
      · exact last _ i hi hlt (fun a ha => nomatch ha) a ha
    · exact hI.auxHead
  | defn => exact hI.auxHead
  | thm => exact hI.auxHead
  | opaq => exact hI.auxHead
  | plain =>
    intro i hi a ha
    by_cases hlt : i < rec.length
    · exact old _ i hi hlt a ha
    · exact last _ i hi hlt (fun a ha => nomatch ha) a ha
  | nested _ hah =>
    intro i hi a ha
    by_cases hlt : i < rec.length
    · exact old _ i hi hlt a ha
    · exact last _ i hi hlt hah a ha

theorem Step.inv3 {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) : base ≤ env' ∧
      (∀ k ∈ E', ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env'.constants t.name ≠ none) ∧
      ∀ r ∈ rec', RShape r ∧
        ∀ t ∈ r.b.types.take r.nuser, (base.constants t.name = none ∨ r = neR) ∧ env'.constants t.name ≠ none := by
  have hle := h.le
  have old_ent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u →
      ∀ t ∈ tys, env'.constants t.name ≠ none := fun k hk lps nps tys u hd t ht =>
    present_of_le hle (hI.ent k hk lps nps tys u hd t ht)
  have old_rec : ∀ r ∈ rec, RShape r ∧ ∀ t ∈ r.b.types.take r.nuser,
      (base.constants t.name = none ∨ r = neR) ∧ env'.constants t.name ≠ none := fun r hr =>
    ⟨(hI.recs r hr).1, fun t ht => ⟨((hI.recs r hr).2 t ht).1, present_of_le hle ((hI.recs r hr).2 t ht).2⟩⟩
  cases h with
  | core hc hne =>
    refine ⟨hI.le, fun k hk lps nps tys u hd => ?_, ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_ent k hk lps nps tys u hd
      · obtain rfl := List.mem_singleton.mp hk
        rw [hd] at hc
        exact fun t ht => present_of_le hI.le (coreMatches_ind hc t ht)
    · rw [coreRecK_eq]; split
      · next hn =>
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact old_rec r hr
        · rw [List.mem_singleton.mp hr]
          refine ⟨.inl ⟨rfl, rfl, rfl⟩, fun t ht => ⟨.inr rfl, ?_⟩⟩
          have ht' : t.name = `Nonempty := by
            simp [neR, RBlock.plain, Core.nonemptyBlock, SBlock.ntypes] at ht; rw [ht]
          rw [ht']; exact (neOk_spec hne hn).2 _ (.head _)
      · exact old_rec
  | defn _ _ | thm _ _ _ | opaq _ _ =>
    refine ⟨hI.le.trans hle, fun k hk lps nps tys u hd => ?_, old_rec⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact old_ent k hk lps nps tys u hd
    · rw [List.mem_singleton.mp hk] at hd; cases hd
  | plain hnm hadd =>
    refine ⟨hI.le.trans hle, fun k hk lps nps tys u hd => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_ent k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        intro t ht
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        rw [← he]; exact present_of_le (plainEnvK_le _ _ _) (plain_present' hadd t' ht')
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_rec r hr
      · rw [List.mem_singleton.mp hr]
        have hf := plain_fresh hadd
        refine ⟨.inl ⟨rfl, rfl, rfl⟩, fun t ht => ⟨.inl (fresh_of_le hI.le (hf.types t ht)), ?_⟩⟩
        rw [take_nuser rfl] at ht
        exact present_of_le (plainEnvK_le _ _ _) (plain_present' hadd t ht)
  | nested haux _ hnm hnu hadd =>
    refine ⟨hI.le.trans hle, fun k hk lps nps tys u hd => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_ent k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        intro t ht
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        rw [← he]; exact nested_present hadd _ _ t' ht'
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_rec r hr
      · rw [List.mem_singleton.mp hr]
        have hf := nested_fresh haux hadd
        exact ⟨.inr ⟨haux, hnu⟩, fun t ht => ⟨.inl (fresh_of_le hI.le (hf.types t ht)), nested_present hadd _ _ t ht⟩⟩

theorem Step.inv {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) : Inv base E' env' rec' :=
  have h3 := h.inv3 hI
  ⟨h3.1, h3.2.1, h3.2.2, h.auxHead hI⟩

theorem Inv.grow {base : VEnv} {E env env' rec} (hI : Inv base E env rec) (h : env ≤ env') : Inv base E env' rec :=
  ⟨hI.le.trans h, fun k hk lps nps tys u hd t ht => present_of_le h (hI.ent k hk lps nps tys u hd t ht),
   fun r hr => ⟨(hI.recs r hr).1, fun t ht => ⟨((hI.recs r hr).2 t ht).1, present_of_le h ((hI.recs r hr).2 t ht).2⟩⟩,
   hI.auxHead⟩

theorem Steps.inv {base : VEnv} {E env rec} (h : Steps base E env rec) : Inv base E env rec := by
  induction h with
  | base => exact ⟨.rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | step _ hs ih => exact hs.inv ih
  | grow _ hg ih => exact ih.grow hg.1

/-! ### Sites -/

/-! ### `toExprK` and `smallRec` -/

/-- `toExprK` reads `small` only at the constants of its result. -/
theorem toExprK_congr {s s' : Name → Bool} {Q : Name → Prop} (hs : ∀ y, Q y → s' y = s y) :
    ∀ {v : VExpr}, Good Q (toExprK s v) → toExprK s' v = toExprK s v
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const c us, h => by
    rw [toExprK_const] at h
    rw [toExprK_const, toExprK_const]
    cases hl : litC? c us with
    | some _ => rfl
    | none =>
      rw [hl] at h
      have hc : Q c := h
      have hu : unpadV s' c us = unpadV s c us := by unfold unpadV; rw [hs c hc]
      simp only [hu]
  | .app f a, h => by
    cases hp : piHead? f with
    | none =>
      simp only [toExprK, hp, Good] at h ⊢
      rw [toExprK_congr hs h.1, toExprK_congr hs h.2]
    | some p =>
      simp only [toExprK, hp, Good] at h ⊢
      rw [toExprK_congr hs h.2]
  | .lam t b, h => by
    simp only [toExprK, Good] at h ⊢
    rw [toExprK_congr hs h.1, toExprK_congr hs h.2]
  | .forallE t b, h => by
    simp only [toExprK, Good] at h ⊢
    rw [toExprK_congr hs h.1, toExprK_congr hs h.2]

theorem any_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

/-- The record test of `smallRec`: true only for a plain record whose types are named as `tys`. -/
theorem smallCond_true {r : RBlock} {tys : List InductiveType} {nps : Nat}
    (hc : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
      rawSmall r.b tys nps) = true) :
    r.tr.aux = [] ∧ ∀ t ∈ tys, ∃ t' ∈ r.b.types, t'.name = t.name := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨-, ha⟩, -⟩, hn⟩, -⟩ := hc
  exact ⟨ha, fun t ht => name_mem_of_map hn ht⟩

theorem smallCond_nested {r : RBlock} {tys : List InductiveType} {nps : Nat} (haux : r.tr.aux ≠ []) :
    (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
      rawSmall r.b tys nps) = false := by
  cases hc : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
      rawSmall r.b tys nps)
  · rfl
  · exact absurd (smallCond_true hc).1 haux

theorem recName_of_mem {b : SBlock} {t : InductiveType} {tys : List InductiveType}
    (hn : b.types.map (·.name) = tys.map (·.name)) (ht : t ∈ tys) :
    ∃ d < b.ntypes, b.recName d = .str t.name "rec" := by
  obtain ⟨t', ht', he⟩ := name_mem_of_map hn ht
  obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem ht'
  refine ⟨d, hd, ?_⟩
  simp only [SBlock.recName, getElem!_pos b.types d hd, he]

theorem smallRec_append (E : List KDecl) (k : KDecl) (rec : List RBlock) (x : Name) :
    smallRec (E ++ [k]) rec x = (smallRec E rec x || smallRec [k] rec x) := by
  simp only [smallRec, List.map_append, List.any_append]

theorem smallRec_rec_append {E : List KDecl} {rec : List RBlock} {r : RBlock} {x : Name}
    (h : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
        rawSmall r.b tys nps) = false) :
    smallRec E (rec ++ [r]) x = smallRec E rec x := by
  unfold smallRec
  apply any_congr'
  intro d hd
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  split
  · next lps nps tys u hdk =>
    apply any_congr'
    intro t ht
    simp only [List.any_append, List.any_cons, List.any_nil]
    rw [h k hk lps nps tys u hdk t ht]
    simp only [Bool.or_false]
  · rfl

theorem smallRec_single_false {k : KDecl} {rec : List RBlock} {x : Name}
    (h : ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, x ≠ .str t.name "rec" ∨
      ∀ r ∈ rec, (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
        r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps) = false) :
    smallRec [k] rec x = false := by
  unfold smallRec
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
  split
  · next lps nps tys u hdk =>
    rw [List.any_eq_false]
    intro t ht hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases h lps nps tys u hdk t ht with h1 | h1
    · exact h1 hc.1
    · obtain ⟨r, hr, hcr⟩ := List.any_eq_true.mp hc.2
      rw [h1 r hr] at hcr; cases hcr
  · rfl

theorem isNonemptyDecl_mem {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (h : isNonemptyDecl (.inductDecl lps nps tys u) = true) {t : InductiveType} (ht : t ∈ tys) : t.name = `Nonempty := by
  rcases tys with _ | ⟨t0, _ | ⟨t1, tys⟩⟩
  · cases ht
  · rw [List.mem_singleton.mp ht]; simpa [isNonemptyDecl] using h
  · simp [isNonemptyDecl] at h

theorem isNonemptyDecl_single {lps : List Name} {nps : Nat} {t : InductiveType} {u : Bool}
    (h : t.name = `Nonempty) : isNonemptyDecl (.inductDecl lps nps [t] u) = true := by
  simp [isNonemptyDecl, h]

theorem neR_types {t : SType} (ht : t ∈ neR.b.types) : t.name = `Nonempty := by
  simp [neR, RBlock.plain, Core.nonemptyBlock] at ht; rw [ht]

/-- An entry declaring a single type named `n` makes `hasCoreDecl` true at `n`. -/
theorem hasCoreDecl_of_mem {E : List KDecl} {k : KDecl} (hk : k ∈ E) {lps : List Name} {nps : Nat}
    {t : InductiveType} {u : Bool} (hd : k.decl = .inductDecl lps nps [t] u) : hasCoreDecl E t.name = true := by
  unfold hasCoreDecl
  exact List.any_eq_true.mpr ⟨k.decl, List.mem_map_of_mem hk, by rw [hd]; simp⟩

/-- Before `Nonempty`'s core entry no entry declares a type named `Nonempty` (`Inv2.entCore`). -/
theorem ne_undeclared {base : VEnv} {E env rec} (hJ : Inv2 base E env rec) (hE : hasCoreDecl E `Nonempty = false)
    (hb : base.constants `Nonempty ≠ none) :
    ∀ k' ∈ E, ∀ lps nps tys u, k'.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, t.name ≠ `Nonempty := by
  intro k' hk' lps nps tys u hd t ht he
  obtain ⟨rfl, -⟩ := hJ.entCore k' hk' lps nps tys u hd t ht (he ▸ hb)
  have := hasCoreDecl_of_mem hk' hd
  rw [he, hE] at this; cases this

/-- Before `Nonempty`'s core entry `neR` is no record (`Inv2.names`). -/
theorem neR_not_mem {base : VEnv} {E env rec} (hJ : Inv2 base E env rec) (hE : hasCoreDecl E `Nonempty = false)
    (hb : base.constants `Nonempty ≠ none) : neR ∉ rec := fun hr => by
  rcases (hJ.names neR hr `Nonempty (by rw [rbNames_neR]; exact .head _)).2 with h | ⟨-, h⟩
  · exact hb h
  · rw [hE] at h; cases h

theorem Step.smallRec_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name} (hx : Kept E env x) :
    smallRec E' rec' x = smallRec E rec x := by
  -- an old entry's types are present, so a fresh plain record never matches them
  have hold : ∀ {r : RBlock}, RFresh env r → ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u →
      ∀ t ∈ tys, (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
        r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps) = false := by
    intro r hf k hk lps nps tys u hd t ht
    cases hc : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
        r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps)
    · rfl
    · exfalso
      obtain ⟨ha, hn⟩ := smallCond_true hc
      obtain ⟨t', ht', he⟩ := hn t ht
      apply hI.ent k hk lps nps tys u hd t ht
      rw [← he]
      exact hf.types t' (by rw [hf.plain_take ha]; exact ht')
  -- an old record's types are present and not in `base`
  have hrec : ∀ r ∈ rec, ∀ {tys : List InductiveType} {nps : Nat}, (∃ t ∈ tys,
      (base.constants t.name ≠ none ∧ t.name ≠ `Nonempty) ∨
      env.constants t.name = none) → (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
        r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps) = false := by
    intro r hr tys nps ⟨t, ht, hb⟩
    cases hc : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
        r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps)
    · rfl
    · exfalso
      obtain ⟨ha, hn⟩ := smallCond_true hc
      obtain ⟨t', ht', he⟩ := hn t ht
      have := (hI.recs r hr).2 t' (by rw [(hI.recs r hr).1.plain_take ha]; exact ht')
      rw [he] at this
      rcases hb with ⟨hb, hne⟩ | hb
      · rcases this.1 with hb' | rfl
        · exact hb hb'
        · exact hne (he ▸ neR_types ht')
      · exact this.2 hb
  cases h with
  | core hc hne =>
    rw [smallRec_append, coreRecK_eq]
    split
    · next hn =>
      have hne' := (neOk_spec hne hn).1
      rw [smallRec_rec_append, smallRec_single_false, Bool.or_false]
      · intro lps nps tys u hd t ht
        refine .inl fun hxe => ?_
        rw [hd] at hn
        have := hx.2 `Nonempty (by rw [hxe, isNonemptyDecl_mem hn ht]; decide)
        rw [this] at hne'; cases hne'
      · intro k' hk' lps nps tys u hd t ht
        cases hc' : (neR.tr.types.isEmpty && neR.tr.aux.isEmpty && neR.b.large &&
            neR.b.types.map (·.name) == tys.map (·.name) && rawSmall neR.b tys nps)
        · rfl
        · exfalso
          obtain ⟨-, hn'⟩ := smallCond_true hc'
          obtain ⟨t', ht', he⟩ := hn' t ht
          have htn : t.name = `Nonempty := he ▸ neR_types ht'
          rcases hc with hq | ⟨v, hv⟩ | ⟨lps₀, nps₀, t₀, hd₀, -, hb₀⟩
          · rw [hq] at hn; cases hn
          · rw [hv] at hn; cases hn
          · have ht₀ : t₀.name = `Nonempty := by rw [hd₀] at hn; exact isNonemptyDecl_mem hn (.head _)
            obtain ⟨rfl, -⟩ := hJ.entCore k' hk' lps nps tys u hd t ht (by rw [htn, ← ht₀]; exact hb₀)
            have := hasCoreDecl_of_mem hk' hd
            rw [htn, hne'] at this; cases this
    · next hn =>
      rw [smallRec_single_false, Bool.or_false]
      intro lps nps tys u hd t ht
      rw [hd] at hc hn
      refine .inr fun r hr => hrec r hr ⟨t, ht, .inl ⟨coreMatches_ind hc t ht, fun htn => ?_⟩⟩
      rcases hc with hq | ⟨v, hv⟩ | ⟨lps₀, nps₀, t₀, hd₀, -, -⟩
      · cases hq
      · cases hv
      · cases hd₀
        obtain rfl := List.mem_singleton.mp ht
        exact hn (isNonemptyDecl_single htn)
  | defn | thm | opaq =>
    rw [smallRec_append, smallRec_single_false, Bool.or_false]
    intro lps nps tys u hd; cases hd
  | plain hnm hadd =>
    have hf := plain_fresh hadd
    rw [smallRec_append, smallRec_rec_append (hold hf), smallRec_single_false, Bool.or_false]
    intro lps nps tys u hd t ht
    cases hd
    refine .inl fun hxe => ?_
    obtain ⟨d, hd, hrn⟩ := recName_of_mem hnm ht
    rcases hf.shape with ⟨-, -, -, hr⟩ | ⟨h1, -⟩
    · exact hx.1 (by rw [hxe, ← hrn]; exact hr d hd)
    · exact h1 rfl
  | nested haux _ hnm hnu hadd =>
    have hf := nested_fresh haux hadd
    rw [smallRec_append, smallRec_rec_append, smallRec_single_false, Bool.or_false]
    · intro lps nps tys u hd t ht
      cases hd
      refine .inr fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        exact hrec r hr ⟨t, ht, .inr (by rw [← he]; exact hf.types t' ht')⟩
      · rw [List.mem_singleton.mp hr]; exact smallCond_nested haux
    · intro k _ lps nps tys u _ t _
      exact smallCond_nested haux

/-! ### Iota and constructor views -/

theorem findSome?_ext {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (.head _), findSome?_ext fun b hb => h b (.tail _ hb)]

/-- `findSome?` agrees when `g` is `none` wherever `f` is, and gives `f`'s result wherever `f` gives it. -/
theorem findSome?_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = none → g a = none) →
      (∀ b, l.findSome? f = some b → ∀ a ∈ l, f a = some b → g a = some b) → l.findSome? g = l.findSome? f
  | [], _, _ => rfl
  | a :: l, h1, h2 => by
    rw [List.findSome?_cons, List.findSome?_cons]
    cases hf : f a with
    | some b =>
      have : List.findSome? f (a :: l) = some b := by rw [List.findSome?_cons, hf]
      rw [h2 b this a (.head _) hf]
    | none =>
      rw [h1 a (.head _) hf]
      refine findSome?_congr' (fun c hc => h1 c (.tail _ hc)) fun b hb c hc => h2 b ?_ c (.tail _ hc)
      rw [List.findSome?_cons, hf]; exact hb

/-- A nested record never names a recursor of `iotaOfNested` other than its restored ones. -/
theorem iotaOfNested_none {s ir : Name → Bool} {rec : List RBlock} {x : Name}
    (h : ∀ r ∈ rec, r.tr.aux ≠ [] → ∀ o ∈ nestedRecs r.tr r.b r.nuser, o.name ≠ x) :
    iotaOfNested s ir rec x = none := by
  unfold iotaOfNested
  rw [List.findSome?_eq_none_iff]
  intro r hr
  split
  · rfl
  · next ha =>
    dsimp only
    split
    · rfl
    · rw [List.findSome?_eq_none_iff]
      intro d hd
      simp only [bind, Option.bind]
      cases ho : (nestedRecs r.tr r.b r.nuser)[d]? with
      | none => rfl
      | some o =>
        simp only [guard]
        have hne := h r hr (by simpa using ha) o (List.mem_of_getElem? ho)
        rw [if_neg (by simp only [beq_iff_eq]; exact hne)]
        rfl

/-- The body of `iotaOfPlain` at one record, as a function of `small` and `isRec` (`isRec` is read at the found
type's name). -/
theorem iotaOfPlain_congr {s s' ir ir' : Name → Bool} {Q : Name → Prop} (hs : ∀ y, Q y → s' y = s y) {x : Name}
    (hx : s' x = s x) {rec : List RBlock} (hir : ∀ r ∈ rec, r.tr.aux = [] → ∀ t ∈ r.b.types, ir' t.name = ir t.name)
    (hg : ∀ I, iotaOfPlain s ir rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2) :
    iotaOfPlain s' ir' rec x = iotaOfPlain s ir rec x := by
  unfold iotaOfPlain at hg ⊢
  apply findSome?_congr'
  · intro r _ hn
    split at hn
    · rw [if_pos (by assumption)]
    · rw [if_neg (by assumption)]
      rw [List.findSome?_eq_none_iff] at hn ⊢
      intro d hd
      have := hn d hd
      split at this
      · cases this
      · rw [if_neg (by assumption)]
  · intro I hI r hrm hr
    split at hr
    · cases hr
    · next hne =>
      have hpl : r.tr.aux = [] := by
        cases ha : r.tr.aux with
        | nil => rfl
        | cons a l => simp [ha] at hne
      rw [if_neg (by assumption)]
      have hr' := hr
      rw [← hr]
      apply findSome?_congr'
      · intro d _ hn
        split at hn
        · cases hn
        · rw [if_neg (by assumption)]
      · intro J hJ d _ hd
        rw [hr'] at hJ
        cases hJ
        split at hd
        · next hrn =>
          rw [if_pos hrn]
          have hgI := hg _ hI
          simp only [Option.some.injEq] at hd
          subst hd
          have hdl : d < r.b.types.length := List.mem_range.mp ‹_›
          have htm : r.b.types[d]! ∈ r.b.types := by
            rw [getElem!_pos r.b.types d hdl]; exact List.getElem_mem hdl
          simp only [hx, hir r hrm hpl _ htm, Option.some.injEq]
          congr 1
          apply List.map_congr_left
          intro q hq
          simp only [Prod.mk.injEq, true_and]
          apply toExprK_congr hs
          exact hgI _ (List.mem_map_of_mem hq)
        · cases hd

theorem Step.natRec {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') :
    NatRec rec → NatRec rec' := by
  obtain ⟨_, _, hr | ⟨r, rfl, _⟩⟩ := h.shape
  · subst hr; exact id
  · exact fun hn => List.mem_append_left _ hn

/-! ## Part 4: more invariants, and what every reader finds at a name a step keeps

`Inv2` adds what the readers at a foreign name need: every name of a record and every definition's name is present
and not in `base`, and an inductive entry with a type in `base` is a single-type `coreShape` entry. A name that is
no record's and no definition's (`Foreign`: a fresh name, or a name of `base`) is found by no reader of records. -/

theorem addFold_present {e e' e'' : VEnv} {cs : List (Name × VConstant)} (h : addFold e cs = some e')
    (hle : e' ≤ e'') : ∀ x ∈ cs, e''.constants x.1 ≠ none := by
  intro x hx hn
  obtain ⟨ci, hci⟩ := (addFold_spec h).2.2.2.2.2 x hx
  rw [hle.1 hci] at hn; cases hn

theorem plain_rb_present {env env₁ : VEnv} {b : SBlock} (tys : List InductiveType) (hadd : b.add env = some env₁) :
    ∀ y ∈ rbNames (RBlock.plain b), (plainEnvK tys b env₁).constants y ≠ none := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  have l3 : e₃ ≤ plainEnvK tys b (BlockModel.iotaFold b e₃) :=
    (Nested.le_iotaFold _ _).trans (plainEnvK_le _ _ _)
  have l2 := (addFold_spec h3).2.2.1.trans l3
  have l1 := (addFold_spec h2).2.2.1.trans l2
  have hnt : (RBlock.plain b).b.types.take (RBlock.plain b).nuser = b.types := by
    simp [RBlock.plain, SBlock.ntypes]
  intro y hy
  unfold Transfer.rbNames at hy
  rw [if_pos (show (RBlock.plain b).tr.aux.isEmpty = true from rfl), hnt] at hy
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (⟨t, ht, rfl⟩ | ⟨c, ⟨t, ht, hc⟩, rfl⟩) | ⟨d, hd, rfl⟩
  · exact addFold_present h1 l1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · exact addFold_present h2 l2 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩)
  · exact addFold_present h3 l3 _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

theorem nested_rb_present {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested tr b nuser env = some env₁) (rec : List RBlock) (fams : List Fam) :
    ∀ y ∈ rbNames ({ b := b, nuser := nuser, tr := tr } : RBlock),
      (addCertified tr b nuser rec fams env₁).constants y ≠ none := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  have l3 : e₃ ≤ addCertified tr b nuser rec fams (Nested.nIotaFold tr b nuser e₃) :=
    (Nested.le_foldl_addDefEq _ _).trans (Nested.le_foldl_addDefEq _ _)
  have l2 := (addFold_spec h3).2.2.1.trans l3
  have l1 := (addFold_spec h2).2.2.1.trans l2
  intro y hy
  unfold Transfer.rbNames at hy
  rw [if_neg (by simpa using haux)] at hy
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (⟨t, ht, rfl⟩ | ⟨c, ⟨t, ht, hc⟩, rfl⟩) | ⟨o, ho, rfl⟩
  · exact addFold_present h1 l1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · exact addFold_present h2 l2 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩)
  · exact addFold_present h3 l3 _ (List.mem_map.mpr ⟨o, ho, rfl⟩)

theorem addConst_self {e e' : VEnv} {x : Name} {ci : VConstant} (h : e.addConst x ci = some e') :
    e'.constants x = some ci := by
  unfold VEnv.addConst at h; split at h
  · cases h
  · cases h; simp

theorem Step.inv2 {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) : Inv2 base E' env' rec' := by
  have hle := h.le
  have hcm : ∀ {m}, hasCoreDecl E m = true → hasCoreDecl E' m = true := fun hm => h.hasCoreDecl_mono hm
  have old_names : ∀ r ∈ rec, ∀ y ∈ rbNames r, env'.constants y ≠ none ∧
      (base.constants y = none ∨ (r = neR ∧ hasCoreDecl E' `Nonempty = true)) :=
    fun r hr y hy => ⟨present_of_le hle (hJ.names r hr y hy).1,
      (hJ.names r hr y hy).2.imp_right fun h' => ⟨h'.1, hcm h'.2⟩⟩
  have old_defs : ∀ k ∈ E, ∀ y, declDefName k.decl = some y →
      env'.constants y ≠ none ∧ base.constants y = none :=
    fun k hk y hy => ⟨present_of_le hle (hJ.defs k hk y hy).1, (hJ.defs k hk y hy).2⟩
  cases h with
  | core hc hne =>
    refine ⟨?_, fun k hk y hy => ?_, fun k hk lps nps tys u hd t ht hb => ?_⟩
    · rw [coreRecK_eq]; split
      · next hn =>
        intro r hr y hy
        rcases List.mem_append.mp hr with hr | hr
        · exact old_names r hr y hy
        · obtain rfl := List.mem_singleton.mp hr
          rw [rbNames_neR] at hy
          refine ⟨(neOk_spec hne hn).2 y hy, .inr ⟨rfl, ?_⟩⟩
          rw [hasCoreDecl_append, hasCoreDecl_single_ne hn, Bool.or_true]
      · exact old_names
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        rcases hc with h | ⟨v, h⟩ | ⟨_, _, _, h, -⟩ <;> rw [h] at hy <;> cases hy
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd t ht hb
      · rw [List.mem_singleton.mp hk] at hd
        rw [hd] at hc
        rcases hc with h | ⟨v, h⟩ | ⟨lps', nps', t', h, hrow, -⟩
        · cases h
        · cases h
        · cases h; rw [List.mem_singleton.mp ht]; exact ⟨rfl, hrow⟩
  | defn hn hadd =>
    refine ⟨old_names, fun k hk y hy => ?_, fun k hk lps nps tys u hd => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        simp only [declDefName, Option.some.injEq] at hy
        subst hy
        rw [← hn]
        refine ⟨?_, fresh_of_le hI.le (addConst_fresh hadd)⟩
        exact fun h' => Option.some_ne_none _ ((addConst_self hadd).symm.trans h')
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd; cases hd
  | thm hn hadd he =>
    refine ⟨old_names, fun k hk y hy => ?_, fun k hk lps nps tys u hd => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        simp only [declDefName, Option.some.injEq] at hy
        subst hy
        rw [← hn]
        refine ⟨?_, fresh_of_le hI.le (addConst_fresh hadd)⟩
        subst he
        rw [foldl_addDefEq_constants, addConst_self hadd]
        exact Option.some_ne_none _
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd; cases hd
  | opaq hn hadd =>
    refine ⟨old_names, fun k hk y hy => ?_, fun k hk lps nps tys u hd => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        simp only [declDefName, Option.some.injEq] at hy
        subst hy
        rw [← hn]
        refine ⟨?_, fresh_of_le hI.le (addConst_fresh hadd)⟩
        rw [addConst_self hadd]
        exact Option.some_ne_none _
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd; cases hd
  | plain hnm hadd =>
    have hf := plain_fresh hadd
    refine ⟨fun r hr => ?_, fun k hk y hy => ?_, fun k hk lps nps tys u hd t ht hb => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_names r hr
      · rw [List.mem_singleton.mp hr]
        exact fun y hy => ⟨plain_rb_present _ hadd y hy, .inl (fresh_of_le hI.le (hf.rbNames y hy))⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy; cases hy
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd t ht hb
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        exfalso
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        apply hb; rw [← he]
        exact fresh_of_le hI.le (hf.types t' (by rw [take_nuser rfl]; exact ht'))
  | nested haux _ hnm hnu hadd =>
    have hf := nested_fresh haux hadd
    refine ⟨fun r hr => ?_, fun k hk y hy => ?_, fun k hk lps nps tys u hd t ht hb => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_names r hr
      · rw [List.mem_singleton.mp hr]
        exact fun y hy => ⟨nested_rb_present haux hadd _ _ y hy, .inl (fresh_of_le hI.le (hf.rbNames y hy))⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy; cases hy
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd t ht hb
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        exfalso
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        apply hb; rw [← he]
        exact fresh_of_le hI.le (hf.types t' ht')

theorem Inv2.grow {base : VEnv} {E env env' rec} (hJ : Inv2 base E env rec) (h : env ≤ env') :
    Inv2 base E env' rec :=
  ⟨fun r hr y hy => ⟨present_of_le h (hJ.names r hr y hy).1, (hJ.names r hr y hy).2⟩,
   fun k hk y hy => ⟨present_of_le h (hJ.defs k hk y hy).1, (hJ.defs k hk y hy).2⟩, hJ.entCore⟩

theorem Steps.inv2 {base : VEnv} {E env rec} (h : Steps base E env rec) : Inv2 base E env rec := by
  induction h with
  | base => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | step hs h ih => exact h.inv2 hs.inv ih
  | grow _ hg ih => exact ih.grow hg.1

/-! ### Foreign names -/

/-- `x` is no definition's name and no record's name, and the records are plain or nested. -/
structure Foreign (E : List KDecl) (rec : List RBlock) (x : Name) : Prop where
  defs : ∀ k ∈ E, declDefName k.decl ≠ some x
  names : ∀ r ∈ rec, x ∉ rbNames r
  shape : ∀ r ∈ rec, RShape r

theorem foreign_fresh {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name}
    (hx : env.constants x = none) : Foreign E rec x :=
  ⟨fun k hk h => (hJ.defs k hk x h).1 hx, fun r hr h => (hJ.names r hr x h).1 hx, fun r hr => (hI.recs r hr).1⟩

theorem foreign_base {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name}
    (hx : base.constants x ≠ none) (hne : x ∉ neNames ∨ hasCoreDecl E `Nonempty = false) : Foreign E rec x := by
  refine ⟨fun k hk h => hx (hJ.defs k hk x h).2, fun r hr h => ?_, fun r hr => (hI.recs r hr).1⟩
  rcases (hJ.names r hr x h).2 with hb | ⟨rfl, hc⟩
  · exact hx hb
  · rcases hne with hn | hn
    · exact hn h
    · rw [hn] at hc; cases hc

theorem defValOf_foreign {E : List KDecl} {x : Name} (h : ∀ k ∈ E, declDefName k.decl ≠ some x) :
    defValOf E x = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have hk := h k (List.mem_append_right _ (.head _))
    have ih := ih fun k' hk' => h k' (List.mem_append_left _ hk')
    rw [defValOf_append]
    split
    · next v hv => rw [if_neg (fun e => hk (by rw [hv]; simp [declDefName, e]))]; exact ih
    · next v hv => rw [if_neg (fun e => hk (by rw [hv]; simp [declDefName, e]))]; exact ih
    · exact ih

theorem mem_rbNames_rec {r : RBlock} (ha : r.tr.aux = []) {j : Nat} (hj : j < r.b.ntypes) :
    r.b.recName j ∈ rbNames r := by
  unfold Transfer.rbNames
  rw [if_pos (List.isEmpty_iff.mpr ha)]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

theorem mem_rbNames_type {r : RBlock} {t : SType} (ht : t ∈ r.b.types.take r.nuser) :
    t.name ∈ rbNames r := by
  unfold Transfer.rbNames
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

theorem mem_rbNames_ctor {r : RBlock} {t : SType} (ht : t ∈ r.b.types.take r.nuser) {c : SCtor}
    (hc : c ∈ t.ctors) : c.name ∈ rbNames r := by
  unfold Transfer.rbNames
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩))

theorem mem_rbNames_nested {r : RBlock} (ha : r.tr.aux ≠ []) {o : RecOut} (ho : o ∈ nestedRecs r.tr r.b r.nuser) :
    o.name ∈ rbNames r := by
  unfold Transfer.rbNames
  rw [if_neg (by simpa using ha)]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)

theorem smallRec_foreign {E : List KDecl} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    smallRec E rec x = false := by
  unfold smallRec
  rw [List.any_eq_false]
  intro d _ hd
  split at hd
  · obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hxt, hr⟩ := hc
    obtain ⟨r, hr, hcr⟩ := List.any_eq_true.mp hr
    obtain ⟨ha, hn⟩ := smallCond_true hcr
    obtain ⟨t', ht', he⟩ := hn t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    apply hx r hr
    have hrn : r.b.recName j = x := by
      rw [hxt]; simp only [SBlock.recName, getElem!_pos r.b.types j hj, he]
    rw [← hrn]; exact mem_rbNames_rec ha hj
  · cases hd

theorem iotaOfPlain_foreign {s ir : Name → Bool} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    iotaOfPlain s ir rec x = none := by
  unfold iotaOfPlain
  rw [List.findSome?_eq_none_iff]
  intro r hr
  split
  · rfl
  · next hpl =>
    have ha : r.tr.aux = [] := by
      cases h1 : r.tr.types.isEmpty <;> cases h2 : r.tr.aux.isEmpty <;> simp_all
    rw [List.findSome?_eq_none_iff]
    intro d hd
    rw [if_neg]
    intro he
    apply hx r hr
    rw [← beq_iff_eq.mp he]
    exact mem_rbNames_rec ha (List.mem_range.mp hd)

theorem iotaOfNested_foreign {s ir : Name → Bool} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    iotaOfNested s ir rec x = none :=
  iotaOfNested_none fun r hr ha o ho he => hx r hr (he ▸ mem_rbNames_nested ha ho)

theorem iotaOf_foreign {s ir : Name → Bool} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    iotaOf s ir rec x = none := by
  unfold iotaOf; rw [iotaOfPlain_foreign hx, iotaOfNested_foreign hx]; rfl

theorem ctorParamsOf_foreign {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    ctorParamsOf rec x = none := by
  unfold ctorParamsOf
  rw [List.findSome?_eq_none_iff]
  intro r hr
  rw [if_neg]
  intro hc
  obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hc
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hc
  exact hx r hr (beq_iff_eq.mp he ▸ mem_rbNames_ctor ht hc)

theorem siteOfBlock_foreign {r : RBlock} (hs : RShape r) {S : Name} (hx : S ∉ rbNames r) :
    siteOfBlock S r = none := by
  unfold siteOfBlock
  split
  · next hpl =>
    have ha : r.tr.aux = [] := by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hpl; exact hpl.1.2
    split
    · next t ht =>
      split
      · next hc =>
        exfalso
        have htn : t.name = S := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
        apply hx
        rw [← htn]
        apply mem_rbNames_type
        rw [hs.plain_take ha, ht]; exact List.mem_singleton_self t
      · rfl
    · rfl
  · rfl

theorem msiteOfBlock_foreign {r : RBlock} {S : Name} (hx : S ∉ rbNames r) : msiteOfBlock S r = none := by
  unfold msiteOfBlock
  split
  · rfl
  · split
    · next j hj =>
      exfalso
      have hp := List.find?_some hj
      have hjr := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
      obtain ⟨t, htj, htn⟩ := hp
      apply hx
      rw [← htn]
      apply mem_rbNames_type
      have : (r.b.types.take r.nuser)[j]? = some t := by rw [List.getElem?_take, if_pos hjr, htj]
      exact List.mem_of_getElem? this
    · rfl

theorem piSiteOfBlock_foreign {r : RBlock} {S : Name} (hx : S ∉ rbNames r) : piSiteOfBlock S r = none := by
  unfold piSiteOfBlock
  split
  · next j hj =>
    exfalso
    have hp := List.find?_some hj
    have hjr := List.mem_range.mp (List.mem_of_find?_eq_some hj)
    simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
    obtain ⟨t, htj, htn⟩ := hp
    apply hx
    rw [← htn]
    apply mem_rbNames_type
    have : (r.b.types.take r.nuser)[j]? = some t := by rw [List.getElem?_take, if_pos hjr, htj]
    exact List.mem_of_getElem? this
  · rfl

/-- `piSiteOf` moves with `siteOfAll` and the records' π sites. -/
theorem piSiteOf_congr {rec rec' : List RBlock} {S : Name}
    (hsa : siteOfAll (fun _ => true) rec' S = siteOfAll (fun _ => true) rec S)
    (hf : rec'.findSome? (piSiteOfBlock S) = rec.findSome? (piSiteOfBlock S)) :
    piSiteOf (fun _ => true) rec' S = piSiteOf (fun _ => true) rec S := by
  unfold piSiteOf; rw [hsa, hf]

/-- Records that do not name `S` add no π site for it. -/
theorem piFind_append_foreign {rec l : List RBlock} {S : Name} (hx : ∀ r ∈ rec, S ∉ rbNames r) :
    (rec ++ l).findSome? (piSiteOfBlock S) = l.findSome? (piSiteOfBlock S) := by
  rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr => piSiteOfBlock_foreign (hx r hr)]
  rfl

theorem piFind_snoc_foreign {rec : List RBlock} {r : RBlock} {S : Name} (hx : S ∉ rbNames r) :
    (rec ++ [r]).findSome? (piSiteOfBlock S) = rec.findSome? (piSiteOfBlock S) := by
  rw [List.findSome?_append, List.findSome?_cons, piSiteOfBlock_foreign hx]
  simp only [List.findSome?_nil, Option.or_none]

theorem piSiteOf_nil (S : Name) : piSiteOf (fun _ => true) [] S = none := by
  unfold piSiteOf; split <;> rfl

/-- No record has `x` as a user type (`indOf`'s `RBlock.find`), so none has a π site for it. -/
theorem piSiteOf_none_of_indOf {rec : List RBlock} {x : Name} (h : indOf rec x = none) :
    piSiteOf (fun _ => true) rec x = none := by
  have hf : rec.findSome? (piSiteOfBlock x) = none := by
    unfold indOf RBlock.find at h
    rw [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
    rw [List.findSome?_eq_none_iff]
    intro r hr
    have h1 := h r hr
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h1
    unfold piSiteOfBlock
    split
    · next j hj =>
      exfalso
      have hp := List.find?_some hj
      simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
      obtain ⟨t, htj, htn⟩ := hp
      apply h1 j (List.mem_of_find?_eq_some hj)
      rw [getElem!_def, htj, htn]; exact beq_self_eq_true _
    · rfl
  unfold piSiteOf; split
  · rfl
  · exact hf

theorem siteOf_foreign {rec : List RBlock} {S : Name} (hs : ∀ r ∈ rec, RShape r) (hx : ∀ r ∈ rec, S ∉ rbNames r) :
    siteOf (fun _ => true) rec S = siteOf (fun _ => true) [] S := by
  unfold siteOf
  split; · rfl
  split; · rfl
  rw [List.findSome?_eq_none_iff.mpr fun r hr => siteOfBlock_foreign (hs r hr) (hx r hr)]
  rfl

theorem Step.siteOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') {S : Name}
    (hS : Kept E env S) : siteOf (fun _ => true) rec' S = siteOf (fun _ => true) rec S ∧ siteOfAll (fun _ => true) rec' S = siteOfAll (fun _ => true) rec S := by
  obtain ⟨_, _, hr | ⟨r, rfl, hf⟩⟩ := h.shape
  · subst hr; exact ⟨rfl, rfl⟩
  · have hn : S ∉ rbNames r := hf.not_mem hS
    have h1 : siteOf (fun _ => true) (rec ++ [r]) S = siteOf (fun _ => true) rec S := by
      unfold siteOf
      split; · rfl
      split; · rfl
      rw [List.findSome?_append, List.findSome?_cons, siteOfBlock_foreign hf.1 hn]
      simp only [List.findSome?_nil, Option.or_none]
    refine ⟨h1, ?_⟩
    unfold siteOfAll
    rw [h1, List.findSome?_append, List.findSome?_cons, msiteOfBlock_foreign hn]
    simp only [List.findSome?_nil, Option.or_none]

theorem Step.piSiteOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') {S : Name}
    (hS : Kept E env S) : piSiteOf (fun _ => true) rec' S = piSiteOf (fun _ => true) rec S := by
  obtain ⟨_, _, hr | ⟨r, rfl, hf⟩⟩ := h.shape
  · subst hr; rfl
  · exact piSiteOf_congr (h.siteOf_eq hS).2 (piFind_snoc_foreign (hf.not_mem hS))

theorem siteOfAll_foreign {rec : List RBlock} {S : Name} (hs : ∀ r ∈ rec, RShape r)
    (hx : ∀ r ∈ rec, S ∉ rbNames r) : siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) [] S := by
  unfold siteOfAll
  rw [siteOf_foreign hs hx, List.findSome?_eq_none_iff.mpr fun r hr => msiteOfBlock_foreign (hx r hr)]
  rfl

theorem piSiteOf_foreign {rec : List RBlock} {S : Name} (hs : ∀ r ∈ rec, RShape r)
    (hx : ∀ r ∈ rec, S ∉ rbNames r) : piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) [] S :=
  piSiteOf_congr (siteOfAll_foreign hs hx) (by
    rw [List.findSome?_eq_none_iff.mpr fun r hr => piSiteOfBlock_foreign (hx r hr)]; rfl)

/-! ### Core names -/

/-- The core inductives a base name's type mentions, for the base names outside `coreNames` whose `Core.coreEnv`
type mentions one (`propext : (a ↔ b) → a = b`, `Classical.choice : Nonempty α → α`, `Quot.lift`'s and
`Quot.sound`'s equations). Such a name enters `PAt` only once these are declared, so its type is closed there. -/
def typeDeps (c : Name) : List Name :=
  if c = `propext then [`Iff, `Eq]
  else if c = `Classical.choice then [`Nonempty]
  else if c = `Quot.lift ∨ c = `Quot.sound then [`Eq]
  else []

/-- The names `typeDeps` gates. -/
def gatedNames : List Name := [`propext, `Classical.choice, `Quot.lift, `Quot.sound]

theorem typeDeps_mem {c m : Name} (h : m ∈ typeDeps c) : c ∈ gatedNames := by
  unfold typeDeps at h
  split at h
  · next hc => subst hc; decide
  split at h
  · next hc => subst hc; decide
  split at h
  · next hc => rcases hc with rfl | rfl <;> decide
  · nomatch h

/-- `base` holds every core name and every gated name, and no auxiliary name (`Core.coreEnv` does:
`hbase_coreEnv`). The second part lets a core entry's names, which are `base` constants (`CoreMatches`), be no
auxiliary name. -/
def HBase (base : VEnv) : Prop :=
  (∀ c ∈ coreNames ++ gatedNames, base.constants c ≠ none) ∧ ∀ x, AuxName x → base.constants x = none

/-- The base gate is open on a base with `HBase`: it holds every name in `gateNames`. -/
theorem coreAt_of_hbase {base : VEnv} (hb : HBase base) : coreAt base = fun _ => true :=
  coreAt_of_holds fun n hn => hb.1 n (by
    simp only [gateNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide)

/-- The open-gate view is `recView`: unfolding a gated function at `fun _ => true` leaves `recViewG`, which this
folds back. -/
theorem recViewG_open {E : List KDecl} {rec : List RBlock} : recViewG (fun _ => true) E rec = recView E rec := rfl

theorem recView_core {E : List KDecl} {rec : List RBlock} : (recView E rec).core = fun _ => true := rfl

/-- `quotU` and `quotAgain` need a base without the quotient, and `HBase` holds `Quot.lift`. -/
theorem hbase_quot {base : VEnv} (hb : HBase base) (hq : ∀ c ∈ quotNamesK, base.constants c = none) : False :=
  hb.1 `Quot.lift (by decide) (hq _ (by decide))

theorem coreDep_mem {c m : Name} (h : coreDep c = some m) : c ∈ coreNames := by
  unfold coreDep at h
  split at h
  · next hc => rcases hc with rfl | rfl | rfl <;> decide
  split at h
  · next hc => rcases hc with rfl | rfl | rfl <;> decide
  split at h
  · next hc => rcases hc with rfl | rfl | rfl <;> decide
  cases h

theorem coreIotaOf_some {c : Name} {I : IotaK} (h : coreIotaOf c = some I) : c ∈ coreNames := by
  refine Classical.byContradiction fun hm => ?_
  have hf : ∀ n : Name, Name.str n "rec" ∈ coreNames → (c == Name.str n "rec") = false := by
    intro n hn
    cases hb : (c == Name.str n "rec")
    · rfl
    · exact absurd (beq_iff_eq.mp hb ▸ hn) hm
  unfold coreIotaOf at h
  simp only [coreIotaRows, List.findSome?_cons, List.findSome?_nil, hf `Eq (by decide), hf `Iff (by decide),
    hf `Nonempty (by decide)] at h
  simp at h

theorem coreIota_none {E : List KDecl} {c : Name} (hn : coreIotaOf c = none) : coreIota (fun _ => true) E c = none := by
  unfold coreIota
  split
  · split
    · simp_all
    · rfl
  · rfl

theorem coreIota_congr {E E' : List KDecl} {c : Name}
    (h : ∀ m, coreDep c = some m → hasCoreDecl E' m = hasCoreDecl E m) : coreIota (fun _ => true) E' c = coreIota (fun _ => true) E c := by
  cases hn : coreIotaOf c with
  | none => rw [coreIota_none hn, coreIota_none hn]
  | some I =>
    have hm := coreIotaOf_some hn
    simp only [coreNames, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (show (if hasCoreDecl E' `Eq then _ else _) = (if hasCoreDecl E `Eq then _ else _)
         rw [h `Eq (by decide)])
      | (show (if hasCoreDecl E' `Iff then _ else _) = (if hasCoreDecl E `Iff then _ else _)
         rw [h `Iff (by decide)])
      | (show (if hasCoreDecl E' `Nonempty then _ else _) = (if hasCoreDecl E `Nonempty then _ else _)
         rw [h `Nonempty (by decide)])

theorem beq_false_of_ne' {a b : Name} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd (beq_iff_eq.mp hb) h

theorem coreCtorParams_unfold (E : List KDecl) (c : Name) : coreCtorParams (fun _ => true) E c =
    ((if (c == `Eq.refl && hasCoreDecl E `Eq) = true then some 2 else none).orElse fun _ =>
      (if (c == `Iff.intro && hasCoreDecl E `Iff) = true then some 2 else none).orElse fun _ =>
      (if (c == `Nonempty.intro && hasCoreDecl E `Nonempty) = true then some 1 else none)) := by
  unfold coreCtorParams
  simp only [coreIotaRows, List.findSome?_cons, List.findSome?_nil]
  have e1 : coreRecRule `Eq = some (`Eq.refl, 0, Core.Eq_rec_iota0.rhs) := rfl
  have e2 : coreRecRule `Iff = some (`Iff.intro, 2, Core.Iff_rec_iota0.rhs) := rfl
  have e3 : coreRecRule `Nonempty = some (`Nonempty.intro, 1, Core.Nonempty_rec_iota0.rhs) := rfl
  rw [e1, e2, e3]
  simp only [Bool.true_and]
  cases (c == `Eq.refl && hasCoreDecl E `Eq) <;> cases (c == `Iff.intro && hasCoreDecl E `Iff) <;>
    cases (c == `Nonempty.intro && hasCoreDecl E `Nonempty) <;> rfl

theorem coreCtorParams_some {E : List KDecl} {c : Name} {n : Nat} (h : coreCtorParams (fun _ => true) E c = some n) :
    c = `Eq.refl ∨ c = `Iff.intro ∨ c = `Nonempty.intro := by
  refine Classical.byContradiction fun hm => ?_
  have n1 : c ≠ `Eq.refl := fun e => hm (.inl e)
  have n2 : c ≠ `Iff.intro := fun e => hm (.inr (.inl e))
  have n3 : c ≠ `Nonempty.intro := fun e => hm (.inr (.inr e))
  rw [coreCtorParams_unfold, beq_false_of_ne' n1, beq_false_of_ne' n2, beq_false_of_ne' n3] at h
  simp at h

theorem coreCtorParams_congr {E E' : List KDecl} {c : Name}
    (h : ∀ m, coreDep c = some m → hasCoreDecl E' m = hasCoreDecl E m) :
    coreCtorParams (fun _ => true) E' c = coreCtorParams (fun _ => true) E c := by
  have d1 : ((`Eq.refl : Name) == `Iff.intro) = false := by decide
  have d2 : ((`Eq.refl : Name) == `Nonempty.intro) = false := by decide
  have d3 : ((`Iff.intro : Name) == `Eq.refl) = false := by decide
  have d4 : ((`Iff.intro : Name) == `Nonempty.intro) = false := by decide
  have d5 : ((`Nonempty.intro : Name) == `Eq.refl) = false := by decide
  have d6 : ((`Nonempty.intro : Name) == `Iff.intro) = false := by decide
  by_cases hc : c = `Eq.refl ∨ c = `Iff.intro ∨ c = `Nonempty.intro
  · rcases hc with rfl | rfl | rfl <;> simp only [coreCtorParams_unfold, d1, d2, d3, d4, d5, d6, Bool.false_and]
    · rw [h `Eq (by decide)]
    · rw [h `Iff (by decide)]
    · rw [h `Nonempty (by decide)]
  · cases h1 : coreCtorParams (fun _ => true) E' c with
    | some n => exact absurd (coreCtorParams_some h1) hc
    | none =>
      cases h2 : coreCtorParams (fun _ => true) E c with
      | some n => exact absurd (coreCtorParams_some h2) hc
      | none => rfl

/-- The parameter count `coreShape` gives a core type. -/
def coreNps (c : Name) : Option Nat := (coreShape.find? (·.1 == c)).map (·.2.1)

theorem coreShape_row {n : Name} {a : Nat} {l : List Name} (h : (n, a, l) ∈ coreShape) :
    coreNps n = some a ∧ coreDep n = some n := by
  simp only [coreShape, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem indParamsOf_append (ds : List Declaration) (d : Declaration) (c : Name) :
    indParamsOf (ds ++ [d]) c = (match d with
      | .inductDecl _ nps tys _ => if tys.any (·.name == c) then some nps else indParamsOf ds c
      | _ => indParamsOf ds c) := by
  unfold indParamsOf
  rw [List.foldl_append]
  cases d <;> rfl

/-- At a name of `base`, `indParamsOf` is `coreShape`'s count exactly when the core entry is there. -/
theorem indParamsOf_base {base : VEnv} {E : List KDecl}
    (hJ : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    {c : Name} (hc : base.constants c ≠ none) :
    indParamsOf (E.map KDecl.decl) c = if hasCoreDecl E c then coreNps c else none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hJ k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indParamsOf_append, hasCoreDecl_append]
    rcases k with ⟨d, rs⟩
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only
      split
      · next hany =>
        obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hany
        have he := beq_iff_eq.mp he
        obtain ⟨rfl, hrow⟩ := hJ _ (List.mem_append_right _ (.head _)) lps nps tys u rfl t ht
          (by rw [he]; exact hc)
        rw [he] at hrow
        have hh : hasCoreDecl [⟨.inductDecl lps nps [t] u, rs⟩] c = true := by simp [hasCoreDecl, he]
        rw [hh, Bool.or_true, if_pos rfl, (coreShape_row hrow).1]
      · next hany =>
        have h1 : hasCoreDecl [⟨.inductDecl lps nps tys u, rs⟩] c = false := by
          rcases tys with _ | ⟨t, _ | ⟨t2, tl⟩⟩
          · rfl
          · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true] at hany
            simp only [hasCoreDecl, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
            exact hany
          · rfl
        rw [h1, Bool.or_false, ih]
    | _ => simp only [hasCoreDecl_single, Bool.or_false, ih]

theorem indKOf_append (ds : List Declaration) (d : Declaration) (c : Name) :
    indKOf (ds ++ [d]) c = (match d with
      | .inductDecl lps nps tys _ => match tys.find? (·.name == c) with
        | some t => some { lps, nparams := nps, all := tys.map (·.name), type := t.type,
                           ctors := t.ctors.map fun c => (c.name, c.type) }
        | none => indKOf ds c
      | _ => indKOf ds c) := by
  unfold indKOf
  rw [List.foldl_append]
  cases d <;> rfl

/-- An entry that declares no type named `c` leaves `indKOf` at `c`. -/
theorem indKOf_append_other (ds : List Declaration) (d : Declaration) {c : Name}
    (h : ∀ lps nps tys u, d = .inductDecl lps nps tys u → (tys.any fun t => t.name == c) = false) :
    indKOf (ds ++ [d]) c = indKOf ds c := by
  rw [indKOf_append]
  cases d with
  | inductDecl lps nps tys u =>
    dsimp only
    rw [List.find?_eq_none.mpr fun t ht he => by
      have := List.any_eq_false.mp (h lps nps tys u rfl) t ht; exact this he]
  | _ => rfl

theorem indKOf_fresh {E : List KDecl} {env : VEnv}
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {x : Name} (hx : env.constants x = none) : indKOf (E.map KDecl.decl) x = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hent k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indKOf_append_other _ _ fun lps nps tys u hd => List.any_eq_false.mpr
      fun t ht he => hent _ (List.mem_append_right _ (.head _)) lps nps tys u hd t ht (beq_iff_eq.mp he ▸ hx), ih]

/-! ## Part 5: a step keeps every reader at the names it is asked to keep (`Step.same`) -/

/-- The readers `Agree` and `notNested` take, equal at `P` between two states. -/
structure Same (P : Name → Prop) (E : List KDecl) (rec : List RBlock) (E' : List KDecl) (rec' : List RBlock) :
    Prop where
  look : ∀ c, P c → defValOf E' c = defValOf E c
  small : ∀ c, P c → smallRec E' rec' c = smallRec E rec c
  iota : ∀ c, P c → (recView E' rec').iota c = (recView E rec).iota c
  ctor : ∀ c, P c → (recView E' rec').ctor c = (recView E rec).ctor c
  site : ∀ c, P c → siteOf (fun _ => true) rec' c = siteOf (fun _ => true) rec c
  siteAll : ∀ c, P c → siteOfAll (fun _ => true) rec' c = siteOfAll (fun _ => true) rec c
  np : ∀ c, P c → indParamsOf (E'.map KDecl.decl) c = indParamsOf (E.map KDecl.decl) c
  /-- `elim`'s `ind?` field. -/
  ind : ∀ c, P c → indOf rec' c = indOf rec c
  /-- `elimE`'s container reader: the log's last inductive entry declaring the name. -/
  indK : ∀ c, P c → indKOf (E'.map KDecl.decl) c = indKOf (E.map KDecl.decl) c
  /-- The π site: `TrK.projPi`'s and `trGo`'s third site kind. -/
  piSite : ∀ c, P c → piSiteOf (fun _ => true) rec' c = piSiteOf (fun _ => true) rec c

theorem Same.refl (P : Name → Prop) (E : List KDecl) (rec : List RBlock) : Same P E rec E rec :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Same.trans {P : Name → Prop} {E₁ E₂ E₃ : List KDecl} {r₁ r₂ r₃ : List RBlock} (h₁ : Same P E₁ r₁ E₂ r₂)
    (h₂ : Same P E₂ r₂ E₃ r₃) : Same P E₁ r₁ E₃ r₃ :=
  ⟨fun c hc => (h₂.look c hc).trans (h₁.look c hc), fun c hc => (h₂.small c hc).trans (h₁.small c hc),
   fun c hc => (h₂.iota c hc).trans (h₁.iota c hc), fun c hc => (h₂.ctor c hc).trans (h₁.ctor c hc),
   fun c hc => (h₂.site c hc).trans (h₁.site c hc), fun c hc => (h₂.siteAll c hc).trans (h₁.siteAll c hc),
   fun c hc => (h₂.np c hc).trans (h₁.np c hc), fun c hc => (h₂.ind c hc).trans (h₁.ind c hc),
   fun c hc => (h₂.indK c hc).trans (h₁.indK c hc), fun c hc => (h₂.piSite c hc).trans (h₁.piSite c hc)⟩

theorem Same.symm {P : Name → Prop} {E E' : List KDecl} {rec rec' : List RBlock} (h : Same P E rec E' rec') :
    Same P E' rec' E rec :=
  ⟨fun c hc => (h.look c hc).symm, fun c hc => (h.small c hc).symm, fun c hc => (h.iota c hc).symm,
   fun c hc => (h.ctor c hc).symm, fun c hc => (h.site c hc).symm, fun c hc => (h.siteAll c hc).symm,
   fun c hc => (h.np c hc).symm, fun c hc => (h.ind c hc).symm, fun c hc => (h.indK c hc).symm,
   fun c hc => (h.piSite c hc).symm⟩

theorem Same.mono {P Q : Name → Prop} (hPQ : ∀ c, Q c → P c) {E E' : List KDecl} {rec rec' : List RBlock}
    (h : Same P E rec E' rec') : Same Q E rec E' rec' :=
  ⟨fun c hc => h.look c (hPQ c hc), fun c hc => h.small c (hPQ c hc), fun c hc => h.iota c (hPQ c hc),
   fun c hc => h.ctor c (hPQ c hc), fun c hc => h.site c (hPQ c hc), fun c hc => h.siteAll c (hPQ c hc),
   fun c hc => h.np c (hPQ c hc), fun c hc => h.ind c (hPQ c hc), fun c hc => h.indK c (hPQ c hc),
   fun c hc => h.piSite c (hPQ c hc)⟩

theorem findSome?_append_none {α β : Type} {f : α → Option β} {l₂ : List α} (h : l₂.findSome? f = none) :
    ∀ l₁ : List α, (l₁ ++ l₂).findSome? f = l₁.findSome? f
  | [] => h
  | a :: l => by rw [List.cons_append, List.findSome?_cons, List.findSome?_cons, findSome?_append_none h l]

theorem not_mem_rbNames_of_present {env : VEnv} {r : RBlock} (hr : RFresh env r) {x : Name}
    (hx : env.constants x ≠ none) : ∀ r' ∈ [r], x ∉ rbNames r' := by
  intro r' hr' hm
  rw [List.mem_singleton.mp hr'] at hm
  exact hx (hr.rbNames x hm)

theorem iotaOfPlain_append_fresh {r : RBlock} {x : Name} (hxr : x ∉ rbNames r) (s ir : Name → Bool)
    (rec : List RBlock) : iotaOfPlain s ir (rec ++ [r]) x = iotaOfPlain s ir rec x := by
  have h := iotaOfPlain_foreign (s := s) (ir := ir) (rec := [r])
    fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hxr
  unfold iotaOfPlain at h ⊢
  exact findSome?_append_none h rec

theorem ctorParamsOf_append_fresh {r : RBlock} {x : Name} (hxr : x ∉ rbNames r) (rec : List RBlock) :
    ctorParamsOf (rec ++ [r]) x = ctorParamsOf rec x := by
  have h := ctorParamsOf_foreign (rec := [r]) fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hxr
  unfold ctorParamsOf at h ⊢
  exact findSome?_append_none h rec

theorem Step.newShape {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') :
    rec' = rec ∨ ∃ r, rec' = rec ++ [r] ∧ RNew E env r := by
  obtain ⟨_, _, h⟩ := h.shape
  exact h

/-- Below `nuser`, a shaped record's type is one of its user types. -/
theorem RShape.getElem_mem_take {r : RBlock} (hs : RShape r) {d : Nat} (hd : d < r.nuser) :
    r.b.types[d]! ∈ r.b.types.take r.nuser := by
  have hle : r.nuser ≤ r.b.types.length := by
    rcases hs with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
  have hdt' : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
  have hm := List.getElem_mem hdt'
  rw [List.getElem_take] at hm
  rw [getElem!_pos r.b.types d (by omega)]
  exact hm

/-- What `RBlock.find` returns: a record of `rec`, a position below its `nuser`, whose type is named `x`. -/
theorem find_some_spec {rec : List RBlock} {x : Name} {r : RBlock} {d : Nat}
    (h : RBlock.find rec x = some (r, d)) : r ∈ rec ∧ d < r.nuser ∧ (r.b.types[d]!).name = x := by
  unfold RBlock.find at h
  obtain ⟨r', hr', hrd⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.mp hrd
  cases he
  have hn := List.find?_some hd'
  exact ⟨hr', List.mem_range.mp (List.mem_of_find?_eq_some hd'), beq_iff_eq.mp hn⟩

/-- `findSome?` equal when each element's value is, given a property of the found value. -/
theorem findSome?_congr'' {α β : Type} {f g : α → Option β} {P : β → Prop} {l : List α}
    (h : ∀ a ∈ l, (∀ b, f a = some b → P b) → g a = f a) (hP : ∀ b, l.findSome? f = some b → P b) :
    l.findSome? g = l.findSome? f :=
  findSome?_congr' (fun a ha hn => (h a ha fun b hb => by rw [hn] at hb; cases hb).trans hn)
    fun b hb a ha hf => (h a ha fun b' hb' => by rw [hf] at hb'; cases hb'; exact hP b hb).trans hf

theorem filterMap_congr_good {α : Type} {Q : Name → Prop} {f g : α → Option (Name × Nat × Expr)} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ y, f a = some y → Good Q y.2.2 → g a = some y) → (∀ a ∈ l, f a = none → g a = none) →
      (∀ q ∈ l.filterMap f, Good Q q.2.2) → l.filterMap g = l.filterMap f
  | [], _, _, _ => rfl
  | a :: l, h1, h2, h3 => by
    rw [List.filterMap_cons, List.filterMap_cons]
    have ih := filterMap_congr_good (l := l) (fun b hb => h1 b (.tail _ hb)) (fun b hb => h2 b (.tail _ hb))
    cases hf : f a with
    | none => rw [h2 a (.head _) hf]; exact ih fun q hq => h3 q (by rw [List.filterMap_cons, hf]; exact hq)
    | some y =>
      have hy : Good Q y.2.2 := h3 y (by rw [List.filterMap_cons, hf]; exact .head _)
      rw [h1 a (.head _) y hf hy, ih fun q hq => h3 q (by rw [List.filterMap_cons, hf]; exact .tail _ hq)]

/-- `iotaOfNested` with `small` and `isRec` changed and records appended that do not name `x`: equal when the rules'
constants agree on `small`, the user types agree on `isRec`, and the containers' facts (`indFactsOf`) agree. -/
theorem iotaOfNested_congr {s s' ir ir' : Name → Bool} {R T : List RBlock} {Q : Name → Prop}
    (hs : ∀ y, Q y → s' y = s y) {x : Name}
    (hir : ∀ r ∈ R, ∀ d < r.nuser, ∀ t, r.b.types[d]? = some t → ir' t.name = ir t.name)
    (hin : ∀ r ∈ R, ∀ a ∈ r.tr.aux, ∀ C us, (headArgs a.key).1 = .const C us →
      indFactsOf ir' (R ++ T) C = indFactsOf ir R C)
    (hT : ∀ r ∈ T, x ∉ rbNames r)
    (hg : ∀ I, iotaOfNested s ir R x = some I → ∀ q ∈ I.rules, Good Q q.2.2) :
    iotaOfNested s' ir' (R ++ T) x = iotaOfNested s ir R x := by
  unfold iotaOfNested at hg ⊢
  rw [List.findSome?_append, (List.findSome?_eq_none_iff (l := T)).mpr ?hT, Option.or_none]
  case hT =>
    intro r hr
    split
    · rfl
    · next ha =>
      dsimp only
      split
      · rfl
      · rw [List.findSome?_eq_none_iff]
        intro d hd
        simp only [bind, Option.bind]
        cases ho : (nestedRecs r.tr r.b r.nuser)[d]? with
        | none => rfl
        | some o =>
          simp only [guard]
          have hne : o.name ≠ x := fun he => hT r hr (he ▸ mem_rbNames_nested (by simpa using ha)
            (List.mem_of_getElem? ho))
          rw [if_neg (by simp only [beq_iff_eq]; exact hne)]
          rfl
  refine findSome?_congr'' (P := fun I => ∀ q ∈ I.rules, Good Q q.2.2) ?_ hg
  intro r hr hP
  split
  · rfl
  · next ha =>
    dsimp only at hP ⊢
    rw [if_neg (by simpa using ha)] at hP
    split
    · rfl
    · next hn =>
      rw [if_neg hn] at hP
      refine findSome?_congr'' (P := fun I => ∀ q ∈ I.rules, Good Q q.2.2) ?_ hP
      intro d hd hPd
      simp only [bind, Option.bind] at hPd ⊢
      revert hPd
      cases (nestedRecs r.tr r.b r.nuser)[d]? with
      | none => intro; rfl
      | some o =>
        simp only
        cases (guard ((o.name == x) = true) : Option Unit) with
        | none => intro; rfl
        | some u =>
          simp only
          cases ht : r.b.types[d]? with
          | none => intro; rfl
          | some t =>
            simp only
            split
            · next hdn =>
              intro hPd
              have hg' := hPd _ rfl
              rw [hir r hr d hdn t ht]
              congr 2
              refine filterMap_congr_good ?_ ?_ hg'
              · intro q _ y hy hgy
                revert hy
                cases o.rules[q]? with
                | none => intro hy; cases hy
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro hy; cases hy
                  | some sc =>
                    simp only [Option.some.injEq]
                    intro hy; subst hy
                    rw [toExprK_congr hs hgy]
              · intro q _ hy
                revert hy
                cases o.rules[q]? with
                | none => intro; rfl
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro; rfl
                  | some sc => intro hy; cases hy
            · cases ha' : r.tr.aux[d - r.nuser]? with
              | none => intro; rfl
              | some a =>
                simp only
                have ham := List.mem_of_getElem? ha'
                cases hh : (headArgs a.key).fst with
                | const C us =>
                  simp only
                  rw [hin r hr a ham C us hh]
                  cases indFactsOf ir R C with
                  | none => intro; rfl
                  | some p =>
                      obtain ⟨np, sl⟩ := p
                      simp only
                      intro hPd
                      have hg' := hPd _ rfl
                      congr 2
                      refine filterMap_congr_good ?_ ?_ hg'
                      · intro q _ y hy hgy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro hy; cases hy
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro hy; cases hy
                          | some sc =>
                            simp only [Option.some.injEq]
                            intro hy; subst hy
                            rw [toExprK_congr hs hgy]
                      · intro q _ hy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro; rfl
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro; rfl
                          | some sc => intro hy; cases hy
                | _ => intro; rfl

/-- A container named by an aux key of an old record is present (`Inv.auxHead`, `Inv.recs`). -/
theorem Inv.auxHead_present {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hI : Inv base E env rec)
    {r : RBlock} (hr : r ∈ rec) {a : Aux} (ha : a ∈ r.tr.aux) {C : Name} {us : List VLevel}
    (hh : (headArgs a.key).1 = .const C us) : env.constants C ≠ none := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨C', us', hh', hf⟩ := hI.auxHead i hi a ha
  rw [hh] at hh'
  cases hh'
  obtain ⟨⟨r1, d⟩, hfd⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨hr1, hd, hn⟩ := find_some_spec hfd
  have hr1' : r1 ∈ rec := List.mem_of_mem_take hr1
  have := ((hI.recs r1 hr1').2 _ ((hI.recs r1 hr1').1.getElem_mem_take hd)).2
  rwa [hn] at this

/-- `isRecK` after an entry that declares no type named `J`. -/
theorem isRecK_append_foreign (E : List KDecl) (k : KDecl) {J : Name}
    (h : ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, t.name ≠ J) :
    isRecK (E ++ [k]) J = isRecK E J := by
  unfold isRecK
  rw [List.map_append, findSome?_append_none]
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u =>
    have hn : tys.any (·.name == J) = false := by
      rw [List.any_eq_false]; intro t ht; simpa using h lps nps tys u rfl t ht
    simp only [List.map_cons, List.map_nil, List.findSome?_cons, List.findSome?_nil, hn, Bool.false_eq_true,
      ↓reduceIte]
  | _ => simp

/-- `findSome?` over an appended list, when the left part finds something. -/
theorem findSome?_append_isSome {α β : Type} {f : α → Option β} {l₁ l₂ : List α} (h : (l₁.findSome? f).isSome) :
    (l₁ ++ l₂).findSome? f = l₁.findSome? f := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [List.findSome?_append, hv]; rfl

/-- `isRecK` after an entry, at a name `E` already declares as a core type: the first declaration wins. -/
theorem isRecK_append_core (E : List KDecl) (k : KDecl) {J : Name} (h : hasCoreDecl E J = true) :
    isRecK (E ++ [k]) J = isRecK E J := by
  unfold isRecK
  rw [List.map_append, findSome?_append_isSome]
  rw [List.findSome?_isSome_iff]
  obtain ⟨d, hd, hdJ⟩ := List.any_eq_true.mp h
  refine ⟨d, hd, ?_⟩
  split at hdJ
  · simp_all
  · cases hdJ

/-- A step keeps `isRecK` at a present name, unless it is the core entry of a type `E` has not declared. -/
theorem Step.isRecK_of {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') {J : Name}
    (hp : env.constants J ≠ none) (hc : base.constants J ≠ none → coreDep J = some J → hasCoreDecl E J = true) :
    isRecK E' J = isRecK E J := by
  cases h with
  | core hcl _ =>
    rcases hcl with hq | ⟨v, hv⟩ | ⟨lps, nps, t, hd, hrow, hb⟩
    · exact isRecK_append_foreign E _ fun _ _ _ _ hd' => by rw [hq] at hd'; cases hd'
    · exact isRecK_append_foreign E _ fun _ _ _ _ hd' => by rw [hv] at hd'; cases hd'
    · by_cases hJ : t.name = J
      · subst hJ; exact isRecK_append_core E _ (hc hb (coreShape_row hrow).2)
      · refine isRecK_append_foreign E _ fun _ _ _ _ hd' t' ht' => ?_
        rw [hd] at hd'; cases hd'
        rw [List.mem_singleton.mp ht']; exact hJ
  | defn | thm | opaq => exact isRecK_append_foreign E _ fun _ _ _ _ hd' => nomatch hd'
  | plain hnm hadd =>
    refine isRecK_append_foreign E _ fun _ _ _ _ hd' t ht hJ => ?_
    cases hd'
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
    apply hp; rw [← hJ, ← he]
    exact (plain_fresh hadd).types t' (by rw [take_nuser rfl]; exact ht')
  | nested haux _ hnm _ hadd =>
    refine isRecK_append_foreign E _ fun _ _ _ _ hd' t ht hJ => ?_
    cases hd'
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
    apply hp; rw [← hJ, ← he]
    exact (nested_fresh haux hadd).types t' ht'

/-- A step keeps `isRecK` at a user type of an old record. -/
theorem Step.isRecK_rec {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {r : RBlock} (hr : r ∈ rec) {t : SType}
    (ht : t ∈ r.b.types.take r.nuser) : isRecK E' t.name = isRecK E t.name :=
  h.isRecK_of ((hI.recs r hr).2 t ht).2 fun hb _ => by
    rcases (hJ.names r hr t.name (mem_rbNames_type ht)).2 with hb' | ⟨rfl, hc⟩
    · exact absurd hb' hb
    · rw [neR_types (List.mem_of_mem_take ht)]; exact hc

/-- `RBlock.find` at a record list extended on the right, when the left part finds the name. -/
theorem find_append_some {R T : List RBlock} {x : Name} {p : RBlock × Nat} (h : RBlock.find R x = some p) :
    RBlock.find (R ++ T) x = some p := by
  unfold RBlock.find at h ⊢
  rw [List.findSome?_append, h]; rfl

/-- A step keeps the container facts `iotaOfNested` reads at the head of an old record's auxiliary key. -/
theorem Step.indFactsOf_aux {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {r : RBlock} (hr : r ∈ rec) {a : Aux} (ha : a ∈ r.tr.aux)
    {C : Name} {us : List VLevel} (hh : (headArgs a.key).1 = .const C us) (T : List RBlock) :
    indFactsOf (isRecK E') (rec ++ T) C = indFactsOf (isRecK E) rec C := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨C', us', hh', hf⟩ := hI.auxHead i hi a ha
  rw [hh] at hh'
  cases hh'
  obtain ⟨⟨r1, d⟩, hfd⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨hr1, hd, hn⟩ := find_some_spec hfd
  have hr1' : r1 ∈ rec := List.mem_of_mem_take hr1
  have h1 : RBlock.find rec C = some (r1, d) := by
    rw [← List.take_append_drop i rec]; exact find_append_some hfd
  have hmem := (hI.recs r1 hr1').1.getElem_mem_take hd
  have hir := h.isRecK_rec hI hJ hr1' hmem
  rw [hn] at hir
  unfold indFactsOf
  rw [find_append_some h1, h1, hir]

/-- A step keeps `iotaOf` at a kept name whose rules name kept names only. -/
theorem Step.iotaOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name} (hx : Kept E env x) {Q : Name → Prop}
    (hQ : ∀ y, Q y → Kept E env y)
    (hg : ∀ I, iotaOf (smallRec E rec) (isRecK E) rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2) :
    iotaOf (smallRec E' rec') (isRecK E') rec' x = iotaOf (smallRec E rec) (isRecK E) rec x := by
  have hs : ∀ y, Q y → smallRec E' rec' y = smallRec E rec y := fun y hy => h.smallRec_eq hI hJ (hQ y hy)
  have hsx := h.smallRec_eq hI hJ hx
  have hgP : ∀ I, iotaOfPlain (smallRec E rec) (isRecK E) rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2 :=
    fun I hI' => hg I (by unfold iotaOf; rw [hI']; rfl)
  have hirP : ∀ r ∈ rec, r.tr.aux = [] → ∀ t ∈ r.b.types, isRecK E' t.name = isRecK E t.name :=
    fun r hr ha t ht => h.isRecK_rec hI hJ hr (by rw [(hI.recs r hr).1.plain_take ha]; exact ht)
  -- `rec'` is `rec ++ T`, `T` empty or one new record
  obtain ⟨T, hT, hTn⟩ : ∃ T, rec' = rec ++ T ∧ ∀ r ∈ T, RNew E env r := by
    rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
    · exact ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
    · exact ⟨[r], rfl, fun r' hr' => List.mem_singleton.mp hr' ▸ hrn⟩
  have hP : iotaOfPlain (smallRec E' rec') (isRecK E') rec' x =
      iotaOfPlain (smallRec E rec) (isRecK E) rec x := by
    rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
    · exact iotaOfPlain_congr hs hsx hirP hgP
    · rw [iotaOfPlain_append_fresh (hrn.not_mem hx), iotaOfPlain_congr hs hsx hirP hgP]
  unfold iotaOf
  rw [hP]
  cases hp : iotaOfPlain (smallRec E rec) (isRecK E) rec x with
  | some I => simp only [Option.orElse]
  | none =>
    have hgN : ∀ I, iotaOfNested (smallRec E rec) (isRecK E) rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2 :=
      fun I hI' => hg I (by unfold iotaOf; rw [hp]; exact hI')
    show iotaOfNested _ _ rec' x = iotaOfNested _ _ rec x
    subst hT
    refine iotaOfNested_congr hs (fun r hr d hd t ht => ?_)
      (fun r hr a ha C us hh => h.indFactsOf_aux hI hJ hr ha hh T) (fun r hr => (hTn r hr).not_mem hx) hgN
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ht
    have hm := (hI.recs r hr).1.getElem_mem_take hd
    rw [getElem!_pos r.b.types d hlt, heq] at hm
    exact h.isRecK_rec hI hJ hr hm

theorem find_none_of_foreign {r : RBlock} {x : Name} (hs : RShape r) (hx : x ∉ rbNames r) :
    ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x) = none := by
  rw [List.find?_eq_none]
  intro d hd heq
  have hle : r.nuser ≤ r.b.types.length := by
    rcases hs with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
  have hd' := List.mem_range.mp hd
  have hdt : d < r.b.types.length := by omega
  rw [getElem!_pos r.b.types d hdt] at heq
  apply hx
  unfold rbNames
  have hdt' : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
  have hm := List.getElem_mem hdt'
  rw [List.getElem_take] at hm
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, beq_iff_eq.mp heq⟩))

theorem find_none_foreign {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r)
    (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    rec.findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·)) = none :=
  List.findSome?_eq_none_iff.mpr fun r hr => by rw [find_none_of_foreign (hs r hr) (hx r hr)]; rfl

/-- A step keeps `indOf` at a present name: the appended record is fresh, and
`RBlock.find` returns the first match. -/
theorem Step.indOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {x : Name} (hx : Kept E env x) : indOf rec' x = indOf rec x := by
  rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
  · rfl
  · have hn : [r].findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·))
        = none := find_none_foreign (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.1)
          (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.not_mem hx)
    unfold indOf RBlock.find
    rw [findSome?_append_none hn rec]

/-- A step keeps `indFactsOf` at a kept name (C-(i)): `RBlock.find` and `isRecK` are kept there. -/
theorem Step.indFactsOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {x : Name} (hx : Kept E env x) : indFactsOf (isRecK E') rec' x = indFactsOf (isRecK E) rec x := by
  have hir := h.isRecK_of hx.1 fun _ hd => hx.2 x hd
  have hfind : RBlock.find rec' x = RBlock.find rec x := by
    rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
    · rfl
    · have hn : [r].findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·))
          = none := find_none_foreign (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.1)
            (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.not_mem hx)
      unfold RBlock.find
      rw [findSome?_append_none hn rec]
  unfold indFactsOf
  rw [hfind, hir]

/-- A name in no record's `rbNames` names no record's user type. `RShape` bounds `nuser`, so
`RBlock.find` reads only the user types `rbNames` lists (without it, `.anonymous`). -/
theorem indOf_foreign {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r) (hx : ∀ r ∈ rec, x ∉ rbNames r) :
    indOf rec x = none := by
  unfold indOf RBlock.find
  rw [find_none_foreign hs hx]; rfl

/-- At a name of no old record, `indOf` reads only the appended records. -/
theorem indOf_append_foreign {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r) (hx : ∀ r ∈ rec, x ∉ rbNames r)
    (l : List RBlock) :
    indOf (rec ++ l) x = indOf l x := by
  unfold indOf RBlock.find
  rw [List.findSome?_append, find_none_foreign hs hx]; rfl

theorem Step.ctorParamsOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {x : Name} (hx : Kept E env x) : ctorParamsOf rec' x = ctorParamsOf rec x := by
  obtain ⟨k, -, hr⟩ := h.shape
  rcases hr with rfl | ⟨r, rfl, hrn⟩
  · rfl
  · exact ctorParamsOf_append_fresh (hrn.not_mem hx) rec

theorem Step.coreIota_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {x : Name} (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) : coreIota (fun _ => true) E' x = coreIota (fun _ => true) E x :=
  coreIota_congr fun m hm => by rw [hcore m hm, h.hasCoreDecl_mono (hcore m hm)]

theorem Step.coreCtorParams_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {x : Name} (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) :
    coreCtorParams (fun _ => true) E' x = coreCtorParams (fun _ => true) E x :=
  coreCtorParams_congr fun m hm => by rw [hcore m hm, h.hasCoreDecl_mono (hcore m hm)]

theorem Step.indParamsOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name} (hx : env.constants x ≠ none)
    (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) :
    indParamsOf (E'.map KDecl.decl) x = indParamsOf (E.map KDecl.decl) x := by
  have hfresh : ∀ (tys : List InductiveType) (ns : List Name), tys.map (·.name) = ns →
      (∀ n ∈ ns, env.constants n = none) → (tys.any fun t => t.name == x) = false := by
    intro tys ns hns hf
    rw [List.any_eq_false]
    intro t ht he
    apply hx
    rw [← beq_iff_eq.mp he]
    exact hf _ (hns ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  cases h with
  | core hc =>
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    rcases hc with hq | ⟨v, hv⟩ | ⟨lps, nps, t, hd, hrow, hb⟩
    · rw [hq]
    · rw [hv]
    · rw [hd]
      dsimp only
      split
      · next hany =>
        have htx : t.name = x := by simpa using hany
        obtain ⟨hnps, hdep⟩ := coreShape_row hrow
        rw [indParamsOf_base hJ.entCore (htx ▸ hb), if_pos (hcore _ (htx ▸ hdep)), ← htx, hnps]
      · rfl
  | defn => rw [List.map_append, List.map_singleton, indParamsOf_append]
  | thm => rw [List.map_append, List.map_singleton, indParamsOf_append]
  | opaq => rw [List.map_append, List.map_singleton, indParamsOf_append]
  | plain hn hadd =>
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    dsimp only
    rw [hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (plain_fresh hadd).types t (by rw [take_nuser rfl]; exact ht))]
    rfl
  | nested haux _ hn _ hadd =>
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    dsimp only
    rw [hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (nested_fresh haux hadd).types t ht)]
    rfl

/-- A step keeps `indKOf` at a present name whose core declaration is taken: a core entry is the first of its name
(`neOk`), and every other new type name is fresh. -/
theorem Step.indKOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    {x : Name} (hx : env.constants x ≠ none) (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) :
    indKOf (E'.map KDecl.decl) x = indKOf (E.map KDecl.decl) x := by
  have hfresh : ∀ (tys : List InductiveType) (ns : List Name), tys.map (·.name) = ns →
      (∀ n ∈ ns, env.constants n = none) → (tys.any fun t => t.name == x) = false := by
    intro tys ns hns hf
    rw [List.any_eq_false]
    intro t ht he
    apply hx
    rw [← beq_iff_eq.mp he]
    exact hf _ (hns ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  cases h with
  | core hc hne =>
    rw [List.map_append, List.map_singleton]
    refine indKOf_append_other _ _ fun lps nps tys u hd => ?_
    rcases hc with hq | ⟨v, hv⟩ | ⟨lps', nps', t, hd', hrow, -⟩
    · rw [hq] at hd; cases hd
    · rw [hv] at hd; cases hd
    · rw [hd'] at hd
      cases hd
      cases htx : t.name == x
      · simp [htx]
      · have htx' := beq_iff_eq.mp htx
        have hfirst := neOk_first hne
        rw [hd'] at hfirst
        simp only [coreFirst, coreFirstP, Bool.not_eq_true'] at hfirst
        rw [htx', hcore x (htx' ▸ (coreShape_row hrow).2)] at hfirst
        cases hfirst
  | defn => rw [List.map_append, List.map_singleton]; exact indKOf_append_other _ _ fun _ _ _ _ h => by cases h
  | thm => rw [List.map_append, List.map_singleton]; exact indKOf_append_other _ _ fun _ _ _ _ h => by cases h
  | opaq => rw [List.map_append, List.map_singleton]; exact indKOf_append_other _ _ fun _ _ _ _ h => by cases h
  | plain hn hadd =>
    rw [List.map_append, List.map_singleton]
    refine indKOf_append_other _ _ fun lps nps tys u hd => ?_
    cases hd
    exact hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (plain_fresh hadd).types t (by rw [take_nuser rfl]; exact ht))
  | nested haux _ hn _ hadd =>
    rw [List.map_append, List.map_singleton]
    refine indKOf_append_other _ _ fun lps nps tys u hd => ?_
    cases hd
    exact hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (nested_fresh haux hadd).types t ht)

/-- A step keeps every reader at the names of `P`: present before it, their core declarations already taken, no
nested record restoring them, and their iota rules naming `P` only. -/
theorem Step.same {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {P : Name → Prop}
    (hpres : ∀ c, P c → env.constants c ≠ none)
    (hcore : ∀ c, P c → ∀ m, coreDep c = some m → hasCoreDecl E m = true)
    (hg : ∀ c, P c → ∀ I, (recView E rec).iota c = some I → ∀ r ∈ I.rules, Good P r.2.2) :
    Same P E rec E' rec' := by
  refine ⟨fun c hc => h.defValOf_eq (hpres c hc), fun c hc => h.smallRec_eq hI hJ ⟨hpres c hc, hcore c hc⟩, fun c hc => ?_,
    fun c hc => ?_, fun c hc => (h.siteOf_eq ⟨hpres c hc, hcore c hc⟩).1,
    fun c hc => (h.siteOf_eq ⟨hpres c hc, hcore c hc⟩).2,
    fun c hc => h.indParamsOf_eq hI hJ (hpres c hc) (hcore c hc), fun c hc => h.indOf_eq ⟨hpres c hc, hcore c hc⟩,
    fun c hc => h.indKOf_eq (hpres c hc) (hcore c hc), fun c hc => h.piSiteOf_eq ⟨hpres c hc, hcore c hc⟩⟩
  · show ((iotaOf (smallRec E' rec') (isRecK E') rec' c).orElse fun _ => coreIota (fun _ => true) E' c) =
      ((iotaOf (smallRec E rec) (isRecK E) rec c).orElse fun _ => coreIota (fun _ => true) E c)
    rw [h.coreIota_eq (hcore c hc), h.iotaOf_eq hI hJ ⟨hpres c hc, hcore c hc⟩ (fun y hy => ⟨hpres y hy, hcore y hy⟩)
      fun I hI' => hg c hc I (by
      show ((iotaOf (smallRec E rec) (isRecK E) rec c).orElse fun _ => coreIota (fun _ => true) E c) = some I
      rw [hI']; rfl)]
  · show ((ctorParamsOf rec' c).orElse fun _ => coreCtorParams (fun _ => true) E' c) =
      ((ctorParamsOf rec c).orElse fun _ => coreCtorParams (fun _ => true) E c)
    rw [h.coreCtorParams_eq (hcore c hc), h.ctorParamsOf_eq ⟨hpres c hc, hcore c hc⟩]

/-! ## Part 6: `AdmitsK` steps are `Step`s; the closure chain `ZSteps`; the relation `Rel` and its `Agree` -/

theorem good_mono {P Q : Name → Prop} (h : ∀ c, P c → Q c) : ∀ {e : Expr}, Good P e → Good Q e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const c _, hc => h c hc
  | .app f a, ⟨h1, h2⟩ => ⟨good_mono h h1, good_mono h h2⟩
  | .lam _ t b _, ⟨h1, h2⟩ => ⟨good_mono h h1, good_mono h h2⟩
  | .forallE _ t b _, ⟨h1, h2⟩ => ⟨good_mono h h1, good_mono h h2⟩
  | .letE _ t v b _, ⟨h1, h2, h3⟩ => ⟨good_mono h h1, good_mono h h2, good_mono h h3⟩
  | .mdata _ e, h1 => good_mono h (e := e) h1
  | .proj S _ e, ⟨h1, h2⟩ => ⟨h S h1, good_mono h h2⟩
  | .lit (.natVal _), ⟨h1, h2, h3⟩ => ⟨h _ h1, h _ h2, h _ h3⟩
  | .lit (.strVal _), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h _ h1, h _ h2, h _ h3, h _ h4, h _ h5, h _ h6, h _ h7, h _ h8, h _ h9⟩

theorem nested_names {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps n : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam}
    (hne : nestedE (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
    (b.types.take ud.types.length).map (·.name) = tys.map (·.name) :=
  nestedE_names hne

/-- The user types fit in the block. `udOfK` maps `tys` one to one,
so `ud.types.length = tys.length`, and `nested_names` puts that many names in `b.types.take ud.types.length`. -/
theorem nested_nuser_le {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps n : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam}
    (hne : nestedE (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams))
    (hnwf : NestedWF tr b ud.types.length rec env ud fams)
    {env' : VEnv} (himg : UDeclImage (defValOf E) (recView E rec) env' rec lps nps tys ud) :
    ud.types.length ≤ b.ntypes := by
  have h := congrArg List.length (nested_names hne)
  have hl := himg.2.2.1
  simp only [List.length_map, List.length_take] at h
  unfold SBlock.ntypes; omega

theorem isNonemptyDecl_eq {d : Declaration} (h : isNonemptyDecl d = true) :
    ∃ lps nps t u, d = .inductDecl lps nps [t] u ∧ t.name = `Nonempty := by
  unfold isNonemptyDecl at h
  split at h
  · exact ⟨_, _, _, _, rfl, beq_iff_eq.mp h⟩
  · cases h

theorem isNonemptyDecl_of_hasCoreDecl {k : KDecl} (h : hasCoreDecl [k] `Nonempty = true) :
    isNonemptyDecl k.decl = true := by
  rw [hasCoreDecl_single] at h
  unfold isNonemptyDecl
  split at h <;> simp_all

/-- A core declaration declares its type's name (`freshK` reads `declaredK`). -/
theorem hasCoreDecl_declared {E : List KDecl} {n : Name} (h : hasCoreDecl E n = true) : declaredK E n = true := by
  obtain ⟨d, hd, hdn⟩ := List.any_eq_true.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  refine List.any_eq_true.mpr ⟨k, hk, ?_⟩
  unfold declNamesK
  split at hdn
  · next lps nps t u heq =>
    rw [heq]
    simp [beq_iff_eq.mp hdn]
  · cases hdn

/-- A plain block's names are constants of the environment `add` gives. -/
theorem add_rb_present {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) :
    ∀ y ∈ rbNames (RBlock.plain b), env₁.constants y ≠ none := by
  intro y hy
  have h := plain_rb_present [] hadd y hy
  unfold plainEnvK at h
  split at h
  · exact h
  · rwa [addEta_constants] at h

/-- `AdmitsK.core`'s premises give `Step.core`'s `neOk`: `freshK` refuses a second `Nonempty` entry, and
`Core.NonemptyIn base` puts `Nonempty`'s names in `base`. -/
theorem coreLogK_neOk {base env : VEnv} {E : List KDecl} {rec : List RBlock} {k : KDecl} (hle : base ≤ env)
    (hlog : coreLogK E k = true)
    (hne : isNonemptyDecl k.decl = true → Core.NonemptyIn base ∧ recNamedK rec `Nonempty = false) :
    neOk E env k.decl = true := by
  have hfirst : coreFirst E k.decl = true := by
    rcases hk : k with ⟨d, rs⟩
    rw [hk] at hlog
    cases d with
    | inductDecl lps nps tys u =>
      rcases tys with _ | ⟨t, _ | ⟨t2, tl⟩⟩ <;> try rfl
      have hf : freshK E ⟨.inductDecl lps nps [t] u, rs⟩ = true := by
        unfold coreLogK at hlog; simp only [Bool.and_eq_true] at hlog; exact hlog.1.1.1
      have hdec : declaredK E t.name = false := by
        unfold freshK freshKP at hf
        have := List.all_eq_true.mp hf t.name (by unfold declNamesK; simp)
        simpa using this
      cases hh : hasCoreDecl E t.name
      · simp only [coreFirst, coreFirstP, hh, Bool.not_false]
      · rw [hasCoreDecl_declared hh] at hdec; cases hdec
    | _ => rfl
  unfold neOk
  rw [hfirst, Bool.true_and]
  cases hd : isNonemptyDecl k.decl
  · rfl
  · obtain ⟨⟨e, he, hle'⟩, -⟩ := hne hd
    obtain ⟨lps, nps, t, u, hdk, ht⟩ := isNonemptyDecl_eq hd
    have hf : freshK E k = true := by
      unfold coreLogK at hlog; rw [hdk] at hlog; simp only [Bool.and_eq_true] at hlog; exact hlog.1.1.1
    have hdec : declaredK E `Nonempty = false := by
      unfold freshK freshKP at hf
      have := List.all_eq_true.mp hf `Nonempty (by unfold declNamesK; rw [hdk]; simp [ht])
      simpa using this
    have hc : hasCoreDecl E `Nonempty = false := by
      cases hh : hasCoreDecl E `Nonempty
      · rfl
      · rw [hasCoreDecl_declared hh] at hdec; cases hdec
    simp only [hc, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or, List.all_eq_true]
    intro y hy
    have h1 := add_rb_present he y (show y ∈ rbNames neR by rw [rbNames_neR]; exact hy)
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp h1
    rw [(hle'.trans hle).1 hci]; rfl

theorem AdmitsK.steps {base : VEnv} (hbase : HBase base) {E env rec} (h : AdmitsK base E env rec) :
    Steps base E env rec := by
  induction h with
  | base => exact .base
  | core _ hc _ hlog hne ih => exact .step ih (.core (CoreMatches.coreLike hc) (coreLogK_neOk ih.inv.le hlog hne))
  | defn _ _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (.defn himg.1 hadd)) (litsEq_grow heq)
  | thm _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (Step.thm (dfs := [_]) himg.1 hadd rfl)) (litsEq_grow heq)
  | opaq _ _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (.opaq himg.1 hadd)) (litsEq_grow heq)
  | plain _ hb _ _ hadd _ _ _ _ hpre _ hpi heq ih =>
    exact .grow (.grow (.step (.grow ih (litsPre_grow hpre)) (.plain (buildK_names hb) hadd)) (piEnvK_grow hpi))
      (litsEq_grow heq)
  | nested _ hne haux _ hnwf hadd himg _ _ _ _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    exact .grow (.grow (.step (.grow ih (litsPre_grow hpre)) (.nested haux (nestedE_auxHeads hne)
      (nested_names hne) (nested_nuser_le hne hnwf himg) hadd)) (piEnvK_grow hpi)) (litsEq_grow heq)
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

/-- The printed closure environment: gen/GenItem's `zEnv` (ZGateHead.lean 27-29) over its `zConsts` and `zDefs`. -/
def zEnvOf (zConsts : List (Name × VConstant)) (zDefs : List (Name × VDefEq)) : VEnv where
  constants n := zConsts.lookup n
  defeqs d := ∃ p ∈ zDefs, p.2 = d

/-- The closure's names: `Agree`'s `P`. -/
def zNames (zConsts : List (Name × VConstant)) (c : Name) : Prop := c ∈ zConsts.map Prod.fst

/-- `Agree`'s four closedness fields, at the closure's data alone. -/
structure ClosedAt (P : Name → Prop) (look : Name → Option (List Name × Expr)) (kv : RecView)
    (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat)) : Prop where
  lookGood : ∀ c, P c → ∀ p, look c = some p → Good P p.2
  iotaGood : ∀ c, P c → ∀ I, kv.iota c = some I → ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2
  typeOfGood : ∀ c, P c → ∀ p, typeOf c = some p → Good P p.2
  siteGood : ∀ c, P c → ∀ r, site c = some r → P r.1

/-- The closure's names at a closure state: printed (`zN`), present, and with their core declaration taken. -/
def PAt (zN : Name → Prop) (E : List KDecl) (env : VEnv) (c : Name) : Prop :=
  zN c ∧ env.constants c ≠ none ∧ (∀ m, coreDep c = some m → hasCoreDecl E m = true) ∧
    ∀ m ∈ typeDeps c, hasCoreDecl E m = true

/-- A closure state's readers return only terms over its own names. -/
def CG (zN : Name → Prop) (E : List KDecl) (env : VEnv) (rec : List RBlock) : Prop :=
  ClosedAt (PAt zN E env) (defValOf E) (recView E rec) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) rec)

/-- The closure's chain: `AdmitsK`'s steps with Spec_K's own image functions at the closure's states, the kernel
terms each step translates over the state's names, no typing premise, and closedness after each step. A definition
or theorem enters with its type (and a definition with its value and equation); GenItem adds theorems and opaques
without equation. A nested block enters with `nestedE`'s record and `addNested`'s constants and no certified typings
(`fams = []`: `addCertified` adds none, and `zenv ≤ env` still holds against a prefix that adds its own). -/
inductive ZSteps (base : VEnv) (zN : Name → Prop) : List KDecl → VEnv → List RBlock → Prop where
  | base : CG zN [] base [] → ZSteps base zN [] base []
  | core {E env rec k} : ZSteps base zN E env rec → CoreLike base k.decl → neOk E env k.decl = true →
      CG zN (E ++ [k]) env (coreRecK k.decl rec) → ZSteps base zN (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E env env₁ rec n} {dv : DefinitionVal} {ci : VDefVal} : ZSteps base zN E env rec →
      ci.name = dv.name → ci.uvars = dv.levelParams.length →
      trClosed n E (recView E rec) env rec dv.levelParams dv.type = some ci.type →
      trClosed n E (recView E rec) env rec dv.levelParams dv.value = some ci.value →
      Good (PAt zN E env) dv.type → Good (PAt zN E env) dv.value →
      env.addConst ci.name ci.toVConstant = some env₁ →
      CG zN (E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq ci.toDefEq) rec →
      ZSteps base zN (E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq ci.toDefEq) rec
  | thm {E env env₁ rec n} {tv : TheoremVal} {ci : VConstant} : ZSteps base zN E env rec →
      ci.uvars = tv.levelParams.length → trClosed n E (recView E rec) env rec tv.levelParams tv.type = some ci.type →
      Good (PAt zN E env) tv.type → env.addConst tv.name ci = some env₁ →
      CG zN (E ++ [⟨.thmDecl tv, []⟩]) env₁ rec → ZSteps base zN (E ++ [⟨.thmDecl tv, []⟩]) env₁ rec
  | opaq {E env env₁ rec n} {ov : OpaqueVal} {ci : VConstant} : ZSteps base zN E env rec →
      ci.uvars = ov.levelParams.length → trClosed n E (recView E rec) env rec ov.levelParams ov.type = some ci.type →
      Good (PAt zN E env) ov.type → env.addConst ov.name ci = some env₁ →
      CG zN (E ++ [⟨.opaqueDecl ov, []⟩]) env₁ rec → ZSteps base zN (E ++ [⟨.opaqueDecl ov, []⟩]) env₁ rec
  | plain {E env env₁ rec lps nps tys recs n} {b : SBlock} : ZSteps base zN E env rec →
      buildE (fun _ => true) n E env rec lps nps tys = some b → notNested E nps tys = true →
      (∀ t ∈ tys, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) t.type ∧
        ∀ c ∈ t.ctors, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) c.type) →
      b.add env = some env₁ →
      CG zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK tys b env₁) (rec ++ [RBlock.plain b]) →
      ZSteps base zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK tys b env₁)
        (rec ++ [RBlock.plain b])
  | nested {E env env₁ rec lps nps tys recs n} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam} :
      ZSteps base zN E env rec →
      nestedE (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams) → tr.aux ≠ [] → notNested E nps tys = false →
      (b.types.take ud.types.length).map (·.name) = tys.map (·.name) → ud.types.length ≤ b.ntypes →
      (∀ t ∈ tys, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) t.type ∧
        ∀ c ∈ t.ctors, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) c.type) →
      IndKClosed (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) E →
      (∀ a ∈ tr.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ PAt zN E env C) →
      addNested tr b ud.types.length env = some env₁ →
      CG zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (addCertified tr b ud.types.length rec [] env₁)
        (rec ++ [({ b := b, nuser := ud.types.length, tr := tr } : RBlock)]) →
      ZSteps base zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (addCertified tr b ud.types.length rec [] env₁)
        (rec ++ [({ b := b, nuser := ud.types.length, tr := tr } : RBlock)])

theorem ZSteps.steps {base : VEnv} {zN : Name → Prop} {E env rec} (h : ZSteps base zN E env rec) :
    Steps base E env rec := by
  induction h with
  | base => exact .base
  | core _ hc hne _ ih => exact .step ih (.core hc hne)
  | defn _ hn _ _ _ _ _ hadd _ ih => exact .step ih (.defn hn hadd)
  | thm _ _ _ _ hadd _ ih => exact .step ih (Step.thm (dfs := []) rfl hadd rfl)
  | opaq _ _ _ _ hadd _ ih => exact .step ih (.opaq rfl hadd)
  | plain _ hb _ _ hadd _ ih => exact .step ih (.plain (buildK_names hb) hadd)
  | nested _ hne haux _ hnm hnu _ _ _ hadd _ ih =>
    exact .step ih (.nested haux (nestedE_auxHeads hne) hnm hnu hadd)

theorem ZSteps.cg {base : VEnv} {zN : Name → Prop} {E env rec} (h : ZSteps base zN E env rec) :
    CG zN E env rec := by
  cases h with
  | base h => exact h
  | core _ _ _ h => exact h
  | defn _ _ _ _ _ _ _ _ h => exact h
  | thm _ _ _ _ _ h => exact h
  | opaq _ _ _ _ _ h => exact h
  | plain _ _ _ _ _ h => exact h
  | nested _ _ _ _ _ _ _ _ _ _ h => exact h

/-- The closure state `(zE, zenv, zrec)` against the prefix state `(E, env, rec)`. -/
structure Rel (zN : Name → Prop) (zE : List KDecl) (zenv : VEnv) (zrec : List RBlock) (E : List KDecl) (env : VEnv)
    (rec : List RBlock) : Prop where
  same : Same (PAt zN zE zenv) zE zrec E rec
  le : zenv ≤ env
  core : ∀ m, hasCoreDecl zE m = true → hasCoreDecl E m = true
  nat : NatRec zrec → NatRec rec
  /-- The container facts `iotaOfNested` reads (`indFactsOf`, from a plain or a nested record's user type)
  at a closure name. `Same` does not hold them: they read `isRecK`, which no reader of `Agree` exposes. -/
  facts : ∀ C, PAt zN zE zenv C → indFactsOf (isRecK E) rec C = indFactsOf (isRecK zE) zrec C

/-! #### Literal roots at a prefix with no new root

`Agree.rootEq` holds between two environments that hold no `_litq` and no `_litv` constant: both read every literal
under `_lit`. A prefix with `NoNewRoots` passes it down to every environment below it, the closure's included. -/

theorem NoNewRoots.of_le {e e' : VEnv} (h : NoNewRoots e') (hle : e ≤ e') : NoNewRoots e :=
  fun s => ⟨fresh_of_le hle (h s).1, fresh_of_le hle (h s).2⟩

theorem rootEq_of_nnr {sm sm' : Name → Bool} {env env' : VEnv} (h : NoNewRoots env) (h' : NoNewRoots env')
    (s : String) : litRoot (fun c => (typeOfEnvV sm' env' c).isSome) s =
      litRoot (fun c => (typeOfEnvV sm env c).isSome) s :=
  rootEq_of_qv (fun s => by simp only [typeOfEnvV_isSome, (h s).1, (h s).2, Option.isSome_none, and_self])
    (fun s => by simp only [typeOfEnvV_isSome, (h' s).1, (h' s).2, Option.isSome_none, and_self]) s

/-- A block whose type names are constants of an environment with `NoNewRoots` declares no `_litq` or `_litv`
name. -/
theorem qvFree_of_names {env : VEnv} (hN : NoNewRoots env) {tys : List InductiveType} {L : List Name}
    (h : L = tys.map (·.name)) (hp : ∀ x ∈ L, env.constants x ≠ none) : QVFree tys := fun t ht s =>
  have hx := hp t.name (h ▸ List.mem_map_of_mem ht)
  ⟨fun he => hx (he ▸ (hN s).1), fun he => hx (he ▸ (hN s).2)⟩

theorem Rel.agree {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env : VEnv} {rec : List RBlock} (hR : Rel zN zE zenv zrec E env rec) (hcg : CG zN zE zenv zrec)
    (hN : NoNewRoots env) :
    Agree (PAt zN zE zenv) (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
      (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec)
      (siteInfo (fun _ => true) rec) := by
  refine ⟨hR.same.look, hcg.lookGood, hR.same.iota, hcg.iotaGood, hR.same.ctor, hR.same.small, rfl, rfl, ?_, hcg.typeOfGood,
    ?_, hcg.siteGood, rootEq_of_nnr (NoNewRoots.of_le hN hR.le) hN⟩
  · intro c hc
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    have hg := hcg.typeOfGood c hc _ (by simp only [typeOfEnvV, hci, Option.map_some]; rfl)
    simp only [typeOfEnvV, hci, hR.le.1 hci, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact toExprK_congr (fun y hy => hR.same.small y hy) hg
  · intro c hc
    unfold siteInfo
    rw [hR.same.siteAll c hc, hR.same.piSite c hc]

/-! ## Part 7: readers at base and at fresh names; a prefix step the closure skips (case A) -/

theorem Same.of_pointwise {P : Name → Prop} {E E' : List KDecl} {rec rec' : List RBlock}
    (h : ∀ c, P c → Same (· = c) E rec E' rec') : Same P E rec E' rec' :=
  ⟨fun c hc => (h c hc).look c rfl, fun c hc => (h c hc).small c rfl, fun c hc => (h c hc).iota c rfl,
   fun c hc => (h c hc).ctor c rfl, fun c hc => (h c hc).site c rfl, fun c hc => (h c hc).siteAll c rfl,
   fun c hc => (h c hc).np c rfl, fun c hc => (h c hc).ind c rfl, fun c hc => (h c hc).indK c rfl,
   fun c hc => (h c hc).piSite c rfl⟩

theorem hasCoreDecl_base {base : VEnv} {E env rec} (hJ : Inv2 base E env rec) {c : Name}
    (h : hasCoreDecl E c = true) (hc : base.constants c ≠ none) : coreDep c = some c := by
  unfold hasCoreDecl at h
  obtain ⟨d, hd, hm⟩ := List.any_eq_true.mp h
  obtain ⟨⟨d', rs⟩, hk, rfl⟩ := List.mem_map.mp hd
  cases d' with
  | inductDecl lps nps tys u =>
    rcases tys with _ | ⟨t, _ | ⟨t', tys⟩⟩
    · simp at hm
    · have he : t.name = c := by simpa using hm
      obtain ⟨-, hrow⟩ := hJ.entCore _ hk lps nps [t] u rfl t (.head _) (he ▸ hc)
      exact he ▸ (coreShape_row hrow).2
    · simp at hm
  | _ => simp at hm

theorem readers_base {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {c : Name}
    (hc : base.constants c ≠ none) (hne : c ∉ neNames ∨ hasCoreDecl E `Nonempty = false) :
    defValOf E c = none ∧ smallRec E rec c = false ∧ (recView E rec).iota c = coreIota (fun _ => true) E c ∧
      (recView E rec).ctor c = coreCtorParams (fun _ => true) E c ∧ siteOf (fun _ => true) rec c = siteOf (fun _ => true) [] c ∧ siteOfAll (fun _ => true) rec c = siteOfAll (fun _ => true) [] c ∧
      indParamsOf (E.map KDecl.decl) c = (if hasCoreDecl E c then coreNps c else none) := by
  have hf := foreign_base hI hJ hc hne
  refine ⟨defValOf_foreign hf.defs, smallRec_foreign hf.names, ?_, ?_, siteOf_foreign hf.shape hf.names,
    siteOfAll_foreign hf.shape hf.names, indParamsOf_base hJ.entCore hc⟩
  · show ((iotaOf (smallRec E rec) (isRecK E) rec c).orElse fun _ => coreIota (fun _ => true) E c) = coreIota (fun _ => true) E c
    rw [iotaOf_foreign hf.names]; rfl
  · show ((ctorParamsOf rec c).orElse fun _ => coreCtorParams (fun _ => true) E c) = coreCtorParams (fun _ => true) E c
    rw [ctorParamsOf_foreign hf.names]; rfl

/-- Two states agree at a name of `base` once they agree on its core declaration. -/
theorem same_base {base : VEnv} {E env rec E' env' rec'} (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hI' : Inv base E' env' rec') (hJ' : Inv2 base E' env' rec') {c : Name} (hc : base.constants c ≠ none)
    (hcd : ∀ m, coreDep c = some m → hasCoreDecl E' m = hasCoreDecl E m)
    (hne : c ∉ neNames ∨ (hasCoreDecl E `Nonempty = false ∧ hasCoreDecl E' `Nonempty = false))
    (hK : indKOf (E'.map KDecl.decl) c = indKOf (E.map KDecl.decl) c) :
    Same (· = c) E rec E' rec' := by
  have hne₁ : c ∉ neNames ∨ hasCoreDecl E `Nonempty = false := hne.imp_right (·.1)
  have hne₂ : c ∉ neNames ∨ hasCoreDecl E' `Nonempty = false := hne.imp_right (·.2)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := readers_base hI hJ hc hne₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := readers_base hI' hJ' hc hne₂
  have hcc : hasCoreDecl E' c = hasCoreDecl E c := by
    cases h : hasCoreDecl E c with
    | true => rw [hcd c (hasCoreDecl_base hJ h hc), h]
    | false =>
      cases h' : hasCoreDecl E' c with
      | true => have := hcd c (hasCoreDecl_base hJ' h' hc); rw [h, h'] at this; exact this
      | false => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => hx ▸ hK, ?_⟩ <;> intro x hx <;> subst hx
  · rw [a1, b1]
  · rw [a2, b2]
  · rw [a3, b3, coreIota_congr hcd]
  · rw [a4, b4, coreCtorParams_congr hcd]
  · rw [a5, b5]
  · rw [a6, b6]
  · rw [a7, b7, hcc]
  · rw [indOf_foreign (foreign_base hI' hJ' hc hne₂).shape (foreign_base hI' hJ' hc hne₂).names,
      indOf_foreign (foreign_base hI hJ hc hne₁).shape (foreign_base hI hJ hc hne₁).names]
  · rw [piSiteOf_foreign (foreign_base hI' hJ' hc hne₂).shape (foreign_base hI' hJ' hc hne₂).names,
      piSiteOf_foreign (foreign_base hI hJ hc hne₁).shape (foreign_base hI hJ hc hne₁).names]

theorem indParamsOf_fresh {E : List KDecl} {env : VEnv}
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {x : Name} (hx : env.constants x = none) : indParamsOf (E.map KDecl.decl) x = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hent k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    rcases k with ⟨d, rs⟩
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only
      rw [if_neg, ih]
      intro hany
      obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hany
      exact hent _ (List.mem_append_right _ (.head _)) lps nps tys u rfl t ht (beq_iff_eq.mp he ▸ hx)
    | _ => exact ih

theorem coreNames_base {base : VEnv} (hbase : HBase base) {env : VEnv} (hle : base ≤ env) {x : Name}
    (hx : env.constants x = none) : x ∉ coreNames := fun hm => hbase.1 x (List.mem_append_left _ hm) (fresh_of_le hle hx)

theorem coreIota_fresh {x : Name} (hx : x ∉ coreNames) (E : List KDecl) : coreIota (fun _ => true) E x = none := by
  cases h : coreIotaOf x with
  | none => exact coreIota_none h
  | some I => exact absurd (coreIotaOf_some h) hx

theorem coreCtorParams_fresh {x : Name} (hx : x ∉ coreNames) (E : List KDecl) : coreCtorParams (fun _ => true) E x = none := by
  cases h : coreCtorParams (fun _ => true) E x with
  | none => rfl
  | some n =>
    exfalso; apply hx
    rcases coreCtorParams_some h with rfl | rfl | rfl <;> decide

/-- A prefix step the closure does not take keeps `Rel`. -/
theorem Rel.stepA {base : VEnv} {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} {E' env' rec'} (hR : Rel zN zE zenv zrec E env rec)
    (hcg : CG zN zE zenv zrec) (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (h : Step base E env rec E' env' rec') : Rel zN zE zenv zrec E' env' rec' := by
  have hpres : ∀ c, PAt zN zE zenv c → env.constants c ≠ none := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    rw [hR.le.1 hci]; exact Option.some_ne_none _
  refine ⟨hR.same.trans (h.same hI hJ hpres (fun c hc m hm => hR.core m (hc.2.2.1 m hm)) ?_),
    hR.le.trans h.le, fun m hm => h.hasCoreDecl_mono (hR.core m hm),
    fun hn => h.natRec (hR.nat hn), fun c hc => by
      rw [h.indFactsOf_eq ⟨hpres c hc, fun m hm => hR.core m (hc.2.2.1 m hm)⟩]; exact hR.facts c hc⟩
  intro c hc I hI' r hr
  rw [hR.same.iota c hc] at hI'
  exact (hcg.iotaGood c hc I hI' r hr).2

/-! ## Part 8: environment monotonicity, the names a step adds, and a step both chains take (case B) -/

theorem addConst_mono {e f e' f' : VEnv} {n : Name} {ci : VConstant} (hle : e ≤ f)
    (he : e.addConst n ci = some e') (hf : f.addConst n ci = some f') : e' ≤ f' := by
  unfold VEnv.addConst at he hf
  split at he
  · cases he
  split at hf
  · cases hf
  cases he; cases hf
  refine ⟨fun {x a} h => ?_, fun h => hle.2 h⟩
  dsimp only at h ⊢
  by_cases hnx : n = x
  · rw [if_pos hnx] at h ⊢; exact h
  · rw [if_neg hnx] at h ⊢; exact hle.1 h

theorem addDefEq_mono {e f : VEnv} (hle : e ≤ f) (d : VDefEq) : e.addDefEq d ≤ f.addDefEq d :=
  ⟨fun h => hle.1 h, fun h => Or.imp id hle.2 h⟩

theorem foldl_addDefEq_mono : ∀ (dfs : List VDefEq) {e f : VEnv}, e ≤ f →
    dfs.foldl VEnv.addDefEq e ≤ dfs.foldl VEnv.addDefEq f
  | [], _, _, h => h
  | d :: ds, _, _, h => foldl_addDefEq_mono ds (addDefEq_mono h d)

theorem addFold_mono : ∀ {cs : List (Name × VConstant)} {e f e' f' : VEnv}, e ≤ f → addFold e cs = some e' →
    addFold f cs = some f' → e' ≤ f'
  | [], e, f, e', f', hle, he, hf => by
    have he : some e = some e' := he
    have hf : some f = some f' := hf
    cases he; cases hf; exact hle
  | x :: cs, e, f, e', f', hle, he, hf => by
    rw [addFold_cons, Option.bind_eq_some_iff] at he hf
    obtain ⟨e₁, he₁, he'⟩ := he
    obtain ⟨f₁, hf₁, hf'⟩ := hf
    exact addFold_mono (addConst_mono hle he₁ hf₁) he' hf'

theorem add_mono {b : SBlock} {e f e' f' : VEnv} (hle : e ≤ f) (he : b.add e = some e')
    (hf : b.add f = some f') : e' ≤ f' := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec he
  obtain ⟨f₁, f₂, f₃, g1, g2, g3, rfl⟩ := BlockModel.add_spec hf
  rw [BlockModel.withTypes_eq] at h1 g1
  rw [BlockModel.iotaFold_eq, BlockModel.iotaFold_eq]
  exact foldl_addDefEq_mono _ (addFold_mono (addFold_mono (addFold_mono hle h1 g1) h2 g2) h3 g3)

theorem addEta_mono (b : SBlock) {e f : VEnv} (hle : e ≤ f) : b.addEta e ≤ b.addEta f :=
  foldl_addDefEq_mono _ hle

theorem plainEnvK_mono (tys : List InductiveType) (b : SBlock) {e f : VEnv} (hle : e ≤ f) :
    plainEnvK tys b e ≤ plainEnvK tys b f := by
  unfold plainEnvK; split
  · exact hle
  · exact addEta_mono b hle

/-- A name a plain block adds is one of its record's names. -/
theorem plain_new {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) {x : Name}
    (hx : env.constants x = none) (hx' : (b.addEta env₁).constants x ≠ none) : x ∈ rbNames (RBlock.plain b) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  rw [addEta_constants, BlockModel.iotaFold_eq, foldl_addDefEq_constants] at hx'
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx'
  have hnt : (RBlock.plain b).b.types.take (RBlock.plain b).nuser = b.types := by
    simp [RBlock.plain, SBlock.ntypes]
  unfold Transfer.rbNames
  rw [if_pos (show (RBlock.plain b).tr.aux.isEmpty = true from rfl), hnt]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases (addFold_spec h3).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact .inr ⟨d, hd, hyx⟩
  rcases (addFold_spec h2).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact .inl (.inr ⟨c, ⟨t, ht, hct⟩, hyx⟩)
  rcases (addFold_spec h1).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact .inl (.inl ⟨t, ht, hyx⟩)
  · rw [hx] at h; cases h

/-! ### Readers at a name fresh before a step -/

theorem smallCond_fresh {base : VEnv} {E env rec} (hI : Inv base E env rec) {r : RBlock} (hf : RFresh env r)
    {k : KDecl} (hk : k ∈ E) {lps nps tys u} (hd : k.decl = .inductDecl lps nps tys u) {t : InductiveType}
    (ht : t ∈ tys) : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
      r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps) = false := by
  cases hc : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
      r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps)
  · rfl
  · exfalso
    obtain ⟨ha, hn⟩ := smallCond_true hc
    obtain ⟨t', ht', he⟩ := hn t ht
    apply hI.ent k hk lps nps tys u hd t ht
    rw [← he]
    exact hf.types t' (by rw [hf.plain_take ha]; exact ht')

theorem smallCond_old {base : VEnv} {E env rec} (hI : Inv base E env rec) {r : RBlock} (hr : r ∈ rec)
    {tys : List InductiveType} {nps : Nat} {t : InductiveType} (ht : t ∈ tys)
    (hb : (base.constants t.name ≠ none ∧ (t.name ≠ `Nonempty ∨ neR ∉ rec)) ∨ env.constants t.name = none) :
    (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
      r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps) = false := by
  cases hc : (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
      r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps)
  · rfl
  · exfalso
    obtain ⟨ha, hn⟩ := smallCond_true hc
    obtain ⟨t', ht', he⟩ := hn t ht
    have := (hI.recs r hr).2 t' (by rw [(hI.recs r hr).1.plain_take ha]; exact ht')
    rw [he] at this
    rcases hb with ⟨hb, hne⟩ | hb
    · rcases this.1 with hb' | rfl
      · exact hb hb'
      · rcases hne with hne | hne
        · exact hne (he ▸ neR_types ht')
        · exact hne hr
    · exact this.2 hb

theorem smallRec_single_drop {k : KDecl} {rec l : List RBlock} {x : Name}
    (h : ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, x = .str t.name "rec" →
      ∀ r ∈ rec, (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
        r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps) = false) :
    smallRec [k] (rec ++ l) x = smallRec [k] l x := by
  unfold smallRec
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
  split
  · next lps nps tys u hdk =>
    apply any_congr'
    intro t ht
    cases hx : (x == .str t.name "rec")
    · simp only [Bool.false_and]
    · simp only [Bool.true_and, List.any_append]
      rw [List.any_eq_false.mpr fun r hr hc => by
        (rw [h lps nps tys u hdk t ht (beq_iff_eq.mp hx) r hr] at hc; cases hc), Bool.false_or]
  · rfl

/-- `smallRec` at a name fresh before a non-nested step: the old entries and records read nothing there. -/
theorem Step.fresh_small {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name} (hf : Foreign E rec x) {k : KDecl}
    {l : List RBlock} (hE : E' = E ++ [k]) (hr : rec' = rec ++ l) (hpl : ∀ r ∈ l, r.tr.aux = []) :
    smallRec E (rec ++ l) x = false ∧ smallRec [k] (rec ++ l) x = smallRec [k] l x := by
  cases h with
  | core hc hne =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    rw [coreRecK_eq] at hr
    split at hr
    · next hn =>
      obtain rfl := (List.append_cancel_left hr).symm
      have hE' := (neOk_spec hne hn).1
      obtain ⟨lps₀, nps₀, t₀, u₀, hd₀, ht₀⟩ := isNonemptyDecl_eq hn
      have hb : base.constants `Nonempty ≠ none := by
        rw [hd₀] at hc; exact ht₀ ▸ coreMatches_ind hc t₀ (.head _)
      refine ⟨?_, smallRec_single_drop ?_⟩
      · rw [smallRec_rec_append]
        · exact smallRec_foreign hf.names
        intro k' hk' lps nps tys u hd t ht
        cases hc' : (neR.tr.types.isEmpty && neR.tr.aux.isEmpty && neR.b.large &&
            neR.b.types.map (·.name) == tys.map (·.name) && rawSmall neR.b tys nps)
        · rfl
        · exfalso
          obtain ⟨-, hn'⟩ := smallCond_true hc'
          obtain ⟨t', ht', he⟩ := hn' t ht
          exact ne_undeclared hJ hE' hb k' hk' lps nps tys u hd t ht (he ▸ neR_types ht')
      · intro lps nps tys u hd t ht _ r hr
        rw [hd] at hc
        exact smallCond_old hI hr ht (.inl ⟨coreMatches_ind hc t ht, .inr (neR_not_mem hJ hE' hb)⟩)
    · next hn =>
      obtain rfl := (List.append_right_eq_self.mp hr.symm)
      refine ⟨by rw [List.append_nil]; exact smallRec_foreign hf.names, smallRec_single_drop ?_⟩
      intro lps nps tys u hd t ht _ r hr
      rw [hd] at hc hn
      refine smallCond_old hI hr ht (.inl ⟨coreMatches_ind hc t ht, .inl fun htn => ?_⟩)
      rcases hc with hq | ⟨v, hv⟩ | ⟨lps₀, nps₀, t₀, hd₀, -, -⟩
      · cases hq
      · cases hv
      · cases hd₀
        obtain rfl := List.mem_singleton.mp ht
        exact hn (isNonemptyDecl_single htn)
  | defn | thm | opaq =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    obtain rfl := (List.append_right_eq_self.mp hr.symm)
    refine ⟨by rw [List.append_nil]; exact smallRec_foreign hf.names, smallRec_single_drop ?_⟩
    intro lps nps tys u hd; cases hd
  | plain hnm hadd =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    obtain rfl := (List.append_cancel_left hr).symm
    have hfr := plain_fresh hadd
    refine ⟨by
      rw [smallRec_rec_append fun k hk lps nps tys u hd t ht => smallCond_fresh hI hfr hk hd ht]
      exact smallRec_foreign hf.names, smallRec_single_drop ?_⟩
    intro lps nps tys u hd t ht _ r hr
    cases hd
    refine smallCond_old hI hr ht (.inr ?_)
    have hm := List.mem_map_of_mem (f := fun t : InductiveType => t.name) ht
    rw [← hnm] at hm
    obtain ⟨t', ht', he⟩ := List.mem_map.mp hm
    rw [← he]
    exact hfr.types t' (by simpa [RBlock.plain, SBlock.ntypes] using ht')
  | nested haux =>
    obtain rfl := (List.append_cancel_left hr).symm
    exact absurd (hpl _ (.head _)) haux

theorem orElse_none' {α : Type} (a : Option α) : (a.orElse fun _ => none) = a := by cases a <;> rfl

theorem iotaOfPlain_append_foreign {s ir : Name → Bool} {rec l : List RBlock} {x : Name}
    (hx : ∀ r ∈ rec, x ∉ rbNames r) : iotaOfPlain s ir (rec ++ l) x = iotaOfPlain s ir l x := by
  have h0 := iotaOfPlain_foreign (s := s) (ir := ir) hx
  unfold iotaOfPlain at h0 ⊢
  rw [List.findSome?_append, h0]; rfl

/-- Every reader at a name foreign to the records and definitions before a non-nested step reads only the step's own
entry and record, and the core readers. -/
theorem post_foreign {E : List KDecl} {rec : List RBlock} {k : KDecl} {l : List RBlock} {x : Name}
    (hf : Foreign E rec x) (hnp : indParamsOf (E.map KDecl.decl) x = none)
    (hpl : ∀ r ∈ l, r.tr.aux = []) (hs1 : smallRec E (rec ++ l) x = false)
    (hs2 : smallRec [k] (rec ++ l) x = smallRec [k] l x) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧ smallRec (E ++ [k]) (rec ++ l) x = smallRec [k] l x ∧
      (recView (E ++ [k]) (rec ++ l)).iota x = (iotaOfPlain (smallRec (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) l x).orElse
        (fun _ => coreIota (fun _ => true) (E ++ [k]) x) ∧
      (recView (E ++ [k]) (rec ++ l)).ctor x = (ctorParamsOf l x).orElse (fun _ => coreCtorParams (fun _ => true) (E ++ [k]) x) ∧ siteOf (fun _ => true) (rec ++ l) x = siteOf (fun _ => true) l x ∧
      siteOfAll (fun _ => true) (rec ++ l) x = siteOfAll (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x := by
  have hsite : siteOf (fun _ => true) (rec ++ l) x = siteOf (fun _ => true) l x := by
    unfold siteOf
    split; · rfl
    split; · rfl
    rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr =>
      siteOfBlock_foreign (hf.shape r hr) (hf.names r hr)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, hsite, ?_, ?_⟩
  · rw [defValOf_append, show defValOf [k] x = defValOf ([] ++ [k]) x from rfl, defValOf_append,
      defValOf_foreign hf.defs]
    rfl
  · rw [smallRec_append, hs1, hs2]; rfl
  · show ((iotaOf (smallRec (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) (rec ++ l) x).orElse
      fun _ => coreIota (fun _ => true) (E ++ [k]) x) = _
    unfold iotaOf
    rw [iotaOfNested_none fun r hr ha o ho he => ?_, iotaOfPlain_append_foreign hf.names, orElse_none']
    rcases List.mem_append.mp hr with hr | hr
    · exact hf.names r hr (he ▸ mem_rbNames_nested ha ho)
    · exact ha (hpl r hr)
  · show ((ctorParamsOf (rec ++ l) x).orElse fun _ => coreCtorParams (fun _ => true) (E ++ [k]) x) = _
    have h0 := ctorParamsOf_foreign hf.names
    unfold ctorParamsOf at h0 ⊢
    rw [List.findSome?_append, h0]; rfl
  · unfold siteOfAll
    rw [hsite, List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr => msiteOfBlock_foreign (hf.names r hr)]
    rfl
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [indParamsOf_append, show [k.decl] = [] ++ [k.decl] from rfl, indParamsOf_append, hnp]
    rfl

/-- `post_foreign` at a name fresh before the step: no core reader reads it. -/
theorem post_fresh {E : List KDecl} {rec : List RBlock} {k : KDecl} {l : List RBlock} {x : Name}
    (hf : Foreign E rec x) (hxc : x ∉ coreNames) (hnp : indParamsOf (E.map KDecl.decl) x = none)
    (hpl : ∀ r ∈ l, r.tr.aux = []) (hs1 : smallRec E (rec ++ l) x = false)
    (hs2 : smallRec [k] (rec ++ l) x = smallRec [k] l x) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧ smallRec (E ++ [k]) (rec ++ l) x = smallRec [k] l x ∧
      (recView (E ++ [k]) (rec ++ l)).iota x = iotaOfPlain (smallRec (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) l x ∧
      (recView (E ++ [k]) (rec ++ l)).ctor x = ctorParamsOf l x ∧ siteOf (fun _ => true) (rec ++ l) x = siteOf (fun _ => true) l x ∧
      siteOfAll (fun _ => true) (rec ++ l) x = siteOfAll (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := post_foreign (k := k) hf hnp hpl hs1 hs2
  rw [coreIota_fresh hxc, orElse_none'] at a3
  rw [coreCtorParams_fresh hxc, orElse_none'] at a4
  exact ⟨a1, a2, a3, a4, a5, a6, a7⟩

/-- Every reader but `small` and `iota` at a name fresh before any step reads only the step's own entry and record
(`post_fresh` without its plain-record premises). -/
theorem post_freshN {E : List KDecl} {rec : List RBlock} {k : KDecl} {l : List RBlock} {x : Name}
    (hf : Foreign E rec x) (hxc : x ∉ coreNames) (hnp : indParamsOf (E.map KDecl.decl) x = none) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧
      (recView (E ++ [k]) (rec ++ l)).ctor x = ctorParamsOf l x ∧ siteOf (fun _ => true) (rec ++ l) x = siteOf (fun _ => true) l x ∧
      siteOfAll (fun _ => true) (rec ++ l) x = siteOfAll (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x ∧ indOf (rec ++ l) x = indOf l x := by
  have hsite : siteOf (fun _ => true) (rec ++ l) x = siteOf (fun _ => true) l x := by
    unfold siteOf
    split; · rfl
    split; · rfl
    rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr =>
      siteOfBlock_foreign (hf.shape r hr) (hf.names r hr)]
    rfl
  refine ⟨?_, ?_, hsite, ?_, ?_, indOf_append_foreign hf.shape hf.names l⟩
  · rw [defValOf_append, show defValOf [k] x = defValOf ([] ++ [k]) x from rfl, defValOf_append,
      defValOf_foreign hf.defs]
    rfl
  · show ((ctorParamsOf (rec ++ l) x).orElse fun _ => coreCtorParams (fun _ => true) (E ++ [k]) x) = _
    rw [coreCtorParams_fresh hxc, orElse_none']
    have h0 := ctorParamsOf_foreign hf.names
    unfold ctorParamsOf at h0 ⊢
    rw [List.findSome?_append, h0]; rfl
  · unfold siteOfAll
    rw [hsite, List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr => msiteOfBlock_foreign (hf.names r hr)]
    rfl
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [indParamsOf_append, show [k.decl] = [] ++ [k.decl] from rfl, indParamsOf_append, hnp]
    rfl

/-- At a name fresh before a nested step `smallRec` reads `false`: the nested record matches no entry, and an old
plain record that matched would list `x` among its recursors. -/
theorem smallRec_fresh_nested {E : List KDecl} {rec : List RBlock} {x : Name} (hf : Foreign E rec x) {k : KDecl}
    {r : RBlock} (haux : r.tr.aux ≠ []) : smallRec (E ++ [k]) (rec ++ [r]) x = false := by
  rw [smallRec_rec_append fun _ _ _ _ _ _ _ _ _ => smallCond_nested haux, smallRec_append,
    smallRec_foreign hf.names, Bool.false_or]
  apply smallRec_single_false
  intro lps nps tys u _ t ht
  by_cases hx : x = .str t.name "rec"
  · refine .inr fun r' hr' => ?_
    cases hc : (r'.tr.types.isEmpty && r'.tr.aux.isEmpty && r'.b.large &&
        r'.b.types.map (·.name) == tys.map (·.name) && rawSmall r'.b tys nps)
    · rfl
    · exfalso
      obtain ⟨ha, hn⟩ := smallCond_true hc
      obtain ⟨t', ht', he⟩ := hn t ht
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht'
      apply hf.names r' hr'
      have hm := mem_rbNames_rec ha (j := j) (by unfold SBlock.ntypes; exact hj)
      have hrn : r'.b.recName j = .str (r'.b.types[j]'hj).name "rec" := by
        simp only [SBlock.recName, getElem!_pos r'.b.types j hj]
      rw [hrn, he, ← hx] at hm
      exact hm
  · exact .inl hx

theorem iotaOfPlain_single_nested {s ir : Name → Bool} {r : RBlock} (haux : r.tr.aux ≠ []) (x : Name) :
    iotaOfPlain s ir [r] x = none := by
  unfold iotaOfPlain
  rw [List.findSome?_eq_none_iff]
  intro r' hr'
  obtain rfl := List.mem_singleton.mp hr'
  have ha : r'.tr.aux.isEmpty = false := by
    cases h : r'.tr.aux with
    | nil => exact absurd h haux
    | cons _ _ => rfl
  dsimp only
  rw [if_pos (by rw [ha, Bool.and_false]; rfl)]

/-- At a name fresh before a nested step, `iota` reads only `iotaOfNested`. -/
theorem iota_fresh_nested {E : List KDecl} {rec : List RBlock} {x : Name} (hf : Foreign E rec x)
    (hxc : x ∉ coreNames) {k : KDecl} {r : RBlock} (haux : r.tr.aux ≠ []) :
    (recView (E ++ [k]) (rec ++ [r])).iota x =
      iotaOfNested (smallRec (E ++ [k]) (rec ++ [r])) (isRecK (E ++ [k])) (rec ++ [r]) x := by
  show ((iotaOf (smallRec (E ++ [k]) (rec ++ [r])) (isRecK (E ++ [k])) (rec ++ [r]) x).orElse
    fun _ => coreIota (fun _ => true) (E ++ [k]) x) = _
  rw [coreIota_fresh hxc, orElse_none']
  unfold iotaOf
  rw [iotaOfPlain_append_foreign hf.names, iotaOfPlain_single_nested haux]
  rfl

/-- `iotaOfNested`'s body at one record, reading the whole list `rec` (Defs.lean 1297-1323, copied so that
`iotaOfNested_eq` is `rfl`). -/
def nestedAt (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) (r : RBlock) :
    Option IotaK :=
    if r.tr.aux.isEmpty then none else
    let b := r.b
    let names := (List.range r.nuser).map b.recName ++ (auxRecTable b r.nuser).map (·.2)
    if !names.contains c then none else
    let outs := nestedRecs r.tr b r.nuser
    (List.range outs.length).findSome? fun d => do
      let o ← outs[d]?
      guard (o.name == c)
      let t ← b.types[d]?
      let lps := (List.range b.recUvars).map (.num `_u ·)
      let rules := (List.range t.ctors.length).filterMap fun q => do
        let (cn, rhs) ← o.rules[q]?
        let sc ← t.ctors[q]?
        some (cn, sc.fields.length, toExprK small rhs)
      if d < r.nuser then
        some { lps, nparams := b.nparams, npre := b.pre, nidx := t.indices.length, rules, indName := t.name,
               isK := false, structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
      else
        let a ← r.tr.aux[d - r.nuser]?
        let .const C _ := (headArgs a.key).1 | none
        let (np, sl) ← indFactsOf isRec rec C
        some { lps, nparams := np, npre := b.pre, nidx := t.indices.length, rules, indName := C,
               isK := false, structLike := sl }

theorem iotaOfNested_eq (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) :
    iotaOfNested small isRec rec c = rec.findSome? (nestedAt small isRec rec c) := rfl

theorem findSome?_single {α β : Type} (f : α → Option β) (a : α) : [a].findSome? f = f a := by
  simp only [List.findSome?_cons, List.findSome?_nil]
  cases f a <;> rfl

theorem nestedAt_foreign {s ir : Name → Bool} {W : List RBlock} {x : Name} {r : RBlock} (hx : x ∉ rbNames r) :
    nestedAt s ir W x r = none := by
  unfold nestedAt
  split
  · rfl
  · next ha =>
    dsimp only
    split
    · rfl
    · rw [List.findSome?_eq_none_iff]
      intro d hd
      simp only [bind, Option.bind]
      cases ho : (nestedRecs r.tr r.b r.nuser)[d]? with
      | none => rfl
      | some o =>
        simp only [guard]
        have hne : o.name ≠ x := fun he => hx (he ▸ mem_rbNames_nested (by simpa using ha)
          (List.mem_of_getElem? ho))
        rw [if_neg (by simp only [beq_iff_eq]; exact hne)]
        rfl

/-- `nestedAt` with `small`, `isRec` and the whole list changed: equal when the rules' constants agree on `small`,
the user types on `isRec`, and the containers' facts (`indFactsOf`) agree. -/
theorem nestedAt_congr {s s' ir ir' : Name → Bool} {W W' : List RBlock} {Q : Name → Prop}
    (hs : ∀ y, Q y → s' y = s y) {x : Name} {r : RBlock}
    (hir : ∀ d < r.nuser, ∀ t, r.b.types[d]? = some t → ir' t.name = ir t.name)
    (hin : ∀ a ∈ r.tr.aux, ∀ C us, (headArgs a.key).1 = .const C us → indFactsOf ir' W' C = indFactsOf ir W C)
    (hP : ∀ I, nestedAt s ir W x r = some I → ∀ q ∈ I.rules, Good Q q.2.2) :
    nestedAt s' ir' W' x r = nestedAt s ir W x r := by
  unfold nestedAt at hP ⊢
  split
  · rfl
  · next ha =>
    dsimp only at hP ⊢
    rw [if_neg (by simpa using ha)] at hP
    split
    · rfl
    · next hn =>
      rw [if_neg hn] at hP
      refine findSome?_congr'' (P := fun I => ∀ q ∈ I.rules, Good Q q.2.2) ?_ hP
      intro d hd hPd
      simp only [bind, Option.bind] at hPd ⊢
      revert hPd
      cases (nestedRecs r.tr r.b r.nuser)[d]? with
      | none => intro; rfl
      | some o =>
        simp only
        cases (guard ((o.name == x) = true) : Option Unit) with
        | none => intro; rfl
        | some u =>
          simp only
          cases ht : r.b.types[d]? with
          | none => intro; rfl
          | some t =>
            simp only
            split
            · next hdn =>
              intro hPd
              have hg' := hPd _ rfl
              rw [hir d hdn t ht]
              congr 2
              refine filterMap_congr_good ?_ ?_ hg'
              · intro q _ y hy hgy
                revert hy
                cases o.rules[q]? with
                | none => intro hy; cases hy
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro hy; cases hy
                  | some sc =>
                    simp only [Option.some.injEq]
                    intro hy; subst hy
                    rw [toExprK_congr hs hgy]
              · intro q _ hy
                revert hy
                cases o.rules[q]? with
                | none => intro; rfl
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro; rfl
                  | some sc => intro hy; cases hy
            · cases ha' : r.tr.aux[d - r.nuser]? with
              | none => intro; rfl
              | some a =>
                simp only
                have ham := List.mem_of_getElem? ha'
                cases hh : (headArgs a.key).fst with
                | const C us =>
                  simp only
                  rw [hin a ham C us hh]
                  cases indFactsOf ir W C with
                  | none => intro; rfl
                  | some p =>
                      obtain ⟨np, sl⟩ := p
                      simp only
                      intro hPd
                      have hg' := hPd _ rfl
                      congr 2
                      refine filterMap_congr_good ?_ ?_ hg'
                      · intro q _ y hy hgy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro hy; cases hy
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro hy; cases hy
                          | some sc =>
                            simp only [Option.some.injEq]
                            intro hy; subst hy
                            rw [toExprK_congr hs hgy]
                      · intro q _ hy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro; rfl
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro; rfl
                          | some sc => intro hy; cases hy
                | _ => intro; rfl

/-- `iotaOfNested` at a name of the last record only, over two lists that differ before it. -/
theorem iotaOfNested_congr2 {s s' ir ir' : Name → Bool} {L L' : List RBlock} {r : RBlock} {Q : Name → Prop}
    (hs : ∀ y, Q y → s' y = s y) {x : Name} (hL : ∀ r ∈ L, x ∉ rbNames r) (hL' : ∀ r ∈ L', x ∉ rbNames r)
    (hir : ∀ d < r.nuser, ∀ t, r.b.types[d]? = some t → ir' t.name = ir t.name)
    (hin : ∀ a ∈ r.tr.aux, ∀ C us, (headArgs a.key).1 = .const C us →
      indFactsOf ir' (L' ++ [r]) C = indFactsOf ir (L ++ [r]) C)
    (hg : ∀ I, iotaOfNested s ir (L ++ [r]) x = some I → ∀ q ∈ I.rules, Good Q q.2.2) :
    iotaOfNested s' ir' (L' ++ [r]) x = iotaOfNested s ir (L ++ [r]) x := by
  have h1 : L.findSome? (nestedAt s ir (L ++ [r]) x) = none :=
    List.findSome?_eq_none_iff.mpr fun r' hr' => nestedAt_foreign (hL r' hr')
  have h2 : L'.findSome? (nestedAt s' ir' (L' ++ [r]) x) = none :=
    List.findSome?_eq_none_iff.mpr fun r' hr' => nestedAt_foreign (hL' r' hr')
  have hz : iotaOfNested s ir (L ++ [r]) x = nestedAt s ir (L ++ [r]) x r := by
    rw [iotaOfNested_eq, List.findSome?_append, h1, Option.none_or, findSome?_single]
  rw [hz, iotaOfNested_eq, List.findSome?_append, h2, Option.none_or, findSome?_single]
  exact nestedAt_congr hs hir hin fun I hI => hg I (hz ▸ hI)

/-- `isRecK` after an entry, at a name no earlier entry declares as a type: the entry's own. -/
theorem isRecK_undeclared {E : List KDecl} {x : Name}
    (h : ∀ k' ∈ E, ∀ lps nps tys u, k'.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, t.name ≠ x) (k : KDecl) :
    isRecK (E ++ [k]) x = isRecK [k] x := by
  unfold isRecK
  rw [List.map_append, List.findSome?_append, List.findSome?_eq_none_iff.mpr ?_]
  · rfl
  · intro d hd
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hd
    rcases k' with ⟨d', rs⟩
    cases d' with
    | inductDecl lps nps tys u =>
      have hn : tys.any (·.name == x) = false :=
        List.any_eq_false.mpr fun t ht he => h _ hk' lps nps tys u rfl t ht (beq_iff_eq.mp he)
      simp [hn]
    | _ => rfl

theorem isRecK_fresh {E : List KDecl} {env : VEnv}
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {x : Name} (hx : env.constants x = none) (k : KDecl) : isRecK (E ++ [k]) x = isRecK [k] x :=
  isRecK_undeclared (fun k' hk' lps nps tys u hd t ht he => hent k' hk' lps nps tys u hd t ht (he ▸ hx)) k

theorem find_none_of_types {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r)
    (h : ∀ r ∈ rec, ∀ t ∈ r.b.types.take r.nuser, t.name ≠ x) : RBlock.find rec x = none := by
  have hf : ∀ r ∈ rec, ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x) = none := by
    intro r hr
    rw [List.find?_eq_none]
    intro d hd heq
    have hle : r.nuser ≤ r.b.types.length := by
      rcases hs r hr with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
    have hd' := List.mem_range.mp hd
    have hdt : d < r.b.types.length := by omega
    rw [getElem!_pos r.b.types d hdt] at heq
    have hdt' : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
    have hm := List.getElem_mem hdt'
    rw [List.getElem_take] at hm
    exact h r hr _ hm (beq_iff_eq.mp heq)
  unfold RBlock.find
  exact List.findSome?_eq_none_iff.mpr fun r hr => by rw [hf r hr]; rfl

/-- At a name of `base` other than `Nonempty`, no record has a user type (`Inv2.names`). -/
theorem find_base_none {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {c : Name}
    (hb : ¬base.constants c = none) (hcN : c ≠ `Nonempty) : RBlock.find rec c = none :=
  find_none_of_types (fun r hr => (hI.recs r hr).1) fun r hr t ht he => by
    rcases (hJ.names r hr t.name (mem_rbNames_type ht)).2 with h | ⟨rfl, -⟩
    · exact hb (he ▸ h)
    · exact hcN (he ▸ neR_types (List.mem_of_mem_take ht))

/-- Before `Nonempty`'s core entry no record has a user type named `Nonempty`. -/
theorem find_ne_none {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hE : hasCoreDecl E `Nonempty = false) (hb : base.constants `Nonempty ≠ none) :
    RBlock.find rec `Nonempty = none :=
  find_none_of_types (fun r hr => (hI.recs r hr).1) fun r hr t ht he => by
    rcases (hJ.names r hr t.name (mem_rbNames_type ht)).2 with h | ⟨-, h⟩
    · exact hb (he ▸ h)
    · rw [hE] at h; cases h

theorem indFactsOf_split {ir : Name → Bool} {rec l : List RBlock} {x : Name} (h : RBlock.find rec x = none) :
    indFactsOf ir (rec ++ l) x = indFactsOf ir l x := by
  unfold indFactsOf RBlock.find at *
  rw [List.findSome?_append, h]; rfl

theorem indFactsOf_congr_ir {ir ir' : Name → Bool} {l : List RBlock} {x : Name} (h : ir' x = ir x) :
    indFactsOf ir' l x = indFactsOf ir l x := by
  unfold indFactsOf; rw [h]

theorem indFactsOf_none {ir : Name → Bool} {rec : List RBlock} {x : Name} (h : RBlock.find rec x = none) :
    indFactsOf ir rec x = none := by
  unfold indFactsOf; rw [h]; rfl

/-- A `Nonempty` entry is the first one and records exactly `neR` (`neOk`); no other step declares `Nonempty`,
which `base` holds. -/
theorem Step.ne_new {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec') {k : KDecl}
    {l : List RBlock} (hE : E' = E ++ [k]) (hr : rec' = rec ++ l) (hI : Inv base E env rec)
    (hk : isNonemptyDecl k.decl = true) (hb : base.constants `Nonempty ≠ none) :
    hasCoreDecl E `Nonempty = false ∧ l = [neR] := by
  obtain ⟨lps₀, nps₀, t₀, u₀, hd₀, ht₀⟩ := isNonemptyDecl_eq hk
  cases h with
  | core _ hne =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    refine ⟨(neOk_spec hne hk).1, ?_⟩
    rw [coreRecK_eq, if_pos hk] at hr
    exact (List.append_cancel_left hr).symm
  | defn | thm | opaq =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    cases hd₀
  | plain hnm hadd =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    cases hd₀
    exfalso
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm (List.mem_singleton_self t₀)
    apply hb; rw [← ht₀, ← he]
    exact fresh_of_le hI.le ((plain_fresh hadd).types t' (by rw [take_nuser rfl]; exact ht'))
  | nested haux _ hnm _ hadd =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    cases hd₀
    exfalso
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm (List.mem_singleton_self t₀)
    apply hb; rw [← ht₀, ← he]
    exact fresh_of_le hI.le ((nested_fresh haux hadd).types t' ht')

/-- `Rel.facts` after a step both chains take with the same records `l`. -/
theorem Rel.facts_step {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {l : List RBlock}
    {zenv' env' : VEnv} (hR : Rel zN zE zenv zrec E env rec)
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec) (hI : Inv base E env rec)
    (hJ : Inv2 base E env rec) (hzJ' : Inv2 base (zE ++ [k]) zenv' (zrec ++ l))
    (hJ' : Inv2 base (E ++ [k]) env' (rec ++ l))
    (hzs : Step base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ l))
    (hs : Step base E env rec (E ++ [k]) env' (rec ++ l))
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none) :
    ∀ c, PAt zN (zE ++ [k]) zenv' c → indFactsOf (isRecK (E ++ [k])) (rec ++ l) c =
      indFactsOf (isRecK (zE ++ [k])) (zrec ++ l) c := by
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  intro c hc
  by_cases hb : base.constants c = none
  · by_cases hz : zenv.constants c = none
    · have hx := hnew c hz hc.2.1
      have hfp := foreign_fresh hI hJ hx
      have hfz := foreign_fresh hzI hzJ hz
      rw [indFactsOf_split (find_none_foreign hfp.shape hfp.names),
        indFactsOf_split (find_none_foreign hfz.shape hfz.names),
        indFactsOf_congr_ir (isRecK_fresh hI.ent hx k), indFactsOf_congr_ir (isRecK_fresh hzI.ent hz k)]
    · have hp : PAt zN zE zenv c := ⟨hc.1, hz,
        fun m hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
        fun m hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩
      rw [hs.indFactsOf_eq ⟨present_of_le hR.le hz, fun m hm => hR.core m (hp.2.2.1 m hm)⟩,
        hzs.indFactsOf_eq ⟨hz, hp.2.2.1⟩]
      exact hR.facts c hp
  · by_cases hcN : c = `Nonempty
    · subst hcN
      have hdep : coreDep `Nonempty = some `Nonempty := by decide
      have hzc' := hc.2.2.1 _ hdep
      by_cases hzc : hasCoreDecl zE `Nonempty = true
      · have hp : PAt zN zE zenv `Nonempty := ⟨hc.1, present_of_le hzI.le hb,
          fun m hm => by rw [hdep] at hm; cases hm; exact hzc, fun m hm => by simp [typeDeps] at hm⟩
        rw [hs.indFactsOf_eq ⟨present_of_le hR.le hp.2.1, fun m hm => hR.core m (hp.2.2.1 m hm)⟩,
          hzs.indFactsOf_eq ⟨hp.2.1, hp.2.2.1⟩]
        exact hR.facts _ hp
      · have hkc : hasCoreDecl [k] `Nonempty = true := by
          rw [hasCoreDecl_append] at hzc'; simpa [hzc] using hzc'
        have hk := isNonemptyDecl_of_hasCoreDecl hkc
        obtain ⟨hE, rfl⟩ := hs.ne_new rfl rfl hI hk hbNe
        obtain ⟨hzE, -⟩ := hzs.ne_new rfl rfl hzI hk hbNe
        rw [indFactsOf_split (find_ne_none hI hJ hE hbNe), indFactsOf_split (find_ne_none hzI hzJ hzE hbNe),
          indFactsOf_congr_ir (isRecK_undeclared (ne_undeclared hJ hE hbNe) k),
          indFactsOf_congr_ir (isRecK_undeclared (ne_undeclared hzJ hzE hbNe) k)]
    · rw [indFactsOf_none (find_base_none (hs.inv hI) hJ' hb hcN),
        indFactsOf_none (find_base_none (hzs.inv hzI) hzJ' hb hcN)]

/-- `isRecK` at a plain record a step appends reads only the step's own entry: the record's types are fresh, or it is
`neR` before any `Nonempty` entry. -/
theorem Step.isRecK_new {base : VEnv} {E env rec E' env' rec'} (h : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) (hb : base.constants `Nonempty ≠ none) {k : KDecl}
    {l : List RBlock} (hr : rec' = rec ++ l) :
    ∀ r ∈ l, r.tr.aux = [] → ∀ t ∈ r.b.types, isRecK (E ++ [k]) t.name = isRecK [k] t.name := by
  intro r hrl ha t ht
  rcases h.newShape with h0 | ⟨r', h1, -, hn⟩
  · rw [h0] at hr
    have : l = [] := List.append_right_eq_self.mp hr.symm
    subst this; cases hrl
  · rw [h1] at hr
    obtain rfl := (List.append_cancel_left hr).symm
    obtain rfl := List.mem_singleton.mp hrl
    rcases hn with hf | ⟨rfl, hE⟩
    · exact isRecK_fresh hI.ent (hf.types t (by rw [hf.plain_take ha]; exact ht)) k
    · exact isRecK_undeclared (fun k' hk' lps nps tys u hd t' ht' he =>
        ne_undeclared hJ hE hb k' hk' lps nps tys u hd t' ht' (he.trans (neR_types ht))) k

/-! ### `indKOf` after a step both chains take -/

/-- Appending one entry to both logs keeps `indKOf` at `c` when it kept it before, unless the entry declares `c`, where
both read the entry. -/
theorem indKOf_snoc_congr {ds ds' : List Declaration} (d : Declaration) {c : Name}
    (h : (∀ lps nps tys u, d = .inductDecl lps nps tys u → (tys.any fun t => t.name == c) = false) →
      indKOf ds' c = indKOf ds c) :
    indKOf (ds' ++ [d]) c = indKOf (ds ++ [d]) c := by
  rw [indKOf_append, indKOf_append]
  cases d with
  | inductDecl lps nps tys u =>
    dsimp only
    cases hf : tys.find? (·.name == c) with
    | some t => rfl
    | none =>
      exact h fun lps' nps' tys' u' he => by
        cases he
        exact List.any_eq_false.mpr fun t ht he => (List.find?_eq_none.mp hf t ht) he
  | _ => exact h fun _ _ _ _ he => by cases he

/-- At a name of `base` that is no core inductive, no entry declares a type (`Inv2.entCore`). -/
theorem indKOf_base_none {base : VEnv} {E : List KDecl}
    (hJ : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    {c : Name} (hc : base.constants c ≠ none) (hrow : ∀ a l, (c, a, l) ∉ coreShape) :
    indKOf (E.map KDecl.decl) c = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hJ k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indKOf_append_other _ _ fun lps nps tys u hd => ?_, ih]
    refine List.any_eq_false.mpr fun t ht he => ?_
    have htc := beq_iff_eq.mp he
    obtain ⟨-, hr⟩ := hJ k (List.mem_append_right _ (.head _)) lps nps tys u hd t ht (htc ▸ hc)
    exact hrow _ _ (htc ▸ hr)

/-- A step both chains take keeps `indKOf` at a closure name of `base`: the entry declares it on both sides, or the
closure held its core entry before (`typeDeps` is empty at a core inductive), or no entry declares it. -/
theorem indKOf_step_base {base : VEnv} {zN : Name → Prop} {zE E : List KDecl} {zenv zenv' : VEnv} {k : KDecl}
    (hzJ : ∀ k ∈ zE, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    (hJ : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    (hle : base ≤ zenv) (hS : ∀ c, PAt zN zE zenv c → indKOf (E.map KDecl.decl) c = indKOf (zE.map KDecl.decl) c)
    {c : Name} (hb : base.constants c ≠ none) (hc : PAt zN (zE ++ [k]) zenv' c) :
    indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c := by
  rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
  refine indKOf_snoc_congr _ fun hk => ?_
  by_cases hrow : ∃ a l, (c, a, l) ∈ coreShape
  · obtain ⟨a, l, hr⟩ := hrow
    have hdep := (coreShape_row hr).2
    have hz := hc.2.2.1 c hdep
    have hk1 : hasCoreDecl [k] c = false := by
      rw [hasCoreDecl_single]
      rcases k with ⟨d, rs⟩
      cases d with
      | inductDecl lps nps tys u =>
        rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩
        · rfl
        · simpa using hk lps nps [t] u rfl
        · rfl
      | _ => rfl
    rw [hasCoreDecl_append, hk1, Bool.or_false] at hz
    have htd : typeDeps c = [] := by
      simp only [coreShape, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hr
      rcases hr with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide
    exact hS c ⟨hc.1, present_of_le hle hb, fun m hm => by rw [hdep] at hm; cases hm; exact hz,
      fun m hm => by rw [htd] at hm; cases hm⟩
  · have hrow' : ∀ a l, (c, a, l) ∉ coreShape := fun a l h => hrow ⟨a, l, h⟩
    rw [indKOf_base_none hJ hb hrow', indKOf_base_none hzJ hb hrow']

/-- A step both chains take keeps `indKOf` at a name absent before on both sides: only the entry can declare it. -/
theorem indKOf_step_fresh {zE E : List KDecl} {zenv env : VEnv} {k : KDecl}
    (hzent : ∀ k ∈ zE, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, zenv.constants t.name ≠ none)
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {c : Name} (hz : zenv.constants c = none) (hx : env.constants c = none) :
    indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c := by
  rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
  exact indKOf_snoc_congr _ fun _ => by rw [indKOf_fresh hent hx, indKOf_fresh hzent hz]

/-- Two states after the same non-nested entry and records agree at a name foreign to both prefixes, once they agree
on its core readers and on `smallRec` where the closure's iota rules read. -/
theorem same_post {base : VEnv} {Q : Name → Prop} {zE E : List KDecl} {zenv env zenv' env' : VEnv}
    {zrec rec : List RBlock} {k : KDecl} {l : List RBlock} {c : Name}
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec) (hI : Inv base E env rec)
    (hJ : Inv2 base E env rec) (hb : base.constants `Nonempty ≠ none)
    (hzs : Step base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ l))
    (hs : Step base E env rec (E ++ [k]) env' (rec ++ l)) (hpl : ∀ r ∈ l, r.tr.aux = [])
    (hfz : Foreign zE zrec c) (hfp : Foreign E rec c) (hnpz : indParamsOf (zE.map KDecl.decl) c = none)
    (hnp : indParamsOf (E.map KDecl.decl) c = none)
    (hcd : ∀ m, coreDep c = some m → hasCoreDecl (E ++ [k]) m = hasCoreDecl (zE ++ [k]) m)
    (hsmall : ∀ y, Q y → smallRec (E ++ [k]) (rec ++ l) y = smallRec (zE ++ [k]) (zrec ++ l) y) (hc : Q c)
    (hg : ∀ I, (recView (zE ++ [k]) (zrec ++ l)).iota c = some I → ∀ r ∈ I.rules, Good Q r.2.2)
    (hK : indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c) :
    Same (· = c) (zE ++ [k]) (zrec ++ l) (E ++ [k]) (rec ++ l) := by
  have hsz := hzs.fresh_small hzI hzJ hfz rfl rfl hpl
  have hsp := hs.fresh_small hI hJ hfp rfl rfl hpl
  obtain ⟨a1, -, a3, a4, a5, a6, a7⟩ := post_foreign (k := k) hfp hnp hpl hsp.1 hsp.2
  obtain ⟨b1, -, b3, b4, b5, b6, b7⟩ := post_foreign (k := k) hfz hnpz hpl hsz.1 hsz.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x hx <;> subst hx
  · rw [a1, b1]
  · exact hsmall x hc
  · rw [a3, b3, coreIota_congr hcd]
    rw [iotaOfPlain_congr (ir := isRecK (zE ++ [k])) (ir' := isRecK (E ++ [k])) hsmall (hsmall x hc)
      (fun r hr ha t ht => by
        rw [hs.isRecK_new hI hJ hb rfl r hr ha t ht, hzs.isRecK_new hzI hzJ hb rfl r hr ha t ht])
      fun I hI' r hr => hg I (by rw [b3, hI']; rfl) r hr]
  · rw [a4, b4, coreCtorParams_congr hcd]
  · rw [a5, b5]
  · rw [a6, b6]
  · rw [a7, b7]
  · rw [indOf_append_foreign hfp.shape hfp.names, indOf_append_foreign hfz.shape hfz.names]
  · exact hK
  · rw [piSiteOf_congr a6 (piFind_append_foreign hfp.names), piSiteOf_congr b6 (piFind_append_foreign hfz.names)]

/-- No entry before `Nonempty`'s core entry makes `hasCoreDecl` true at a name of `neNames`. -/
theorem hasCoreDecl_neNames {base : VEnv} {E env rec} (hJ : Inv2 base E env rec)
    (hE : hasCoreDecl E `Nonempty = false) {c : Name} (hc : c ∈ neNames) (hb : base.constants c ≠ none) :
    hasCoreDecl E c = false := by
  cases h : hasCoreDecl E c
  · rfl
  · have h1 := hasCoreDecl_base hJ h hb
    rw [coreDep_neNames hc] at h1
    obtain rfl := (Option.some.inj h1).symm
    rw [hE] at h; cases h

theorem typeDeps_neNames {c : Name} (hc : c ∈ neNames) : typeDeps c = [] := by
  simp only [neNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

/-- A step both chains take keeps `Rel`, given the closure's closedness after it, the same entry and records on both
sides, and that a name the closure adds is fresh on the prefix side. -/
theorem Rel.stepB {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {l : List RBlock}
    {zenv' env' : VEnv} (hR : Rel zN zE zenv zrec E env rec) (hcg : CG zN zE zenv zrec)
    (hcg' : CG zN (zE ++ [k]) zenv' (zrec ++ l))
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hzs : Step base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ l))
    (hs : Step base E env rec (E ++ [k]) env' (rec ++ l)) (hpl : ∀ r ∈ l, r.tr.aux = [])
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none)
    (hle : zenv' ≤ env') :
    Rel zN (zE ++ [k]) zenv' (zrec ++ l) (E ++ [k]) env' (rec ++ l) := by
  have hzI' := hzs.inv hzI
  have hzJ' := hzs.inv2 hzI hzJ
  have hI' := hs.inv hI
  have hJ' := hs.inv2 hI hJ
  have hcoreP : ∀ m, hasCoreDecl (zE ++ [k]) m = true → hasCoreDecl (E ++ [k]) m = true := by
    intro m hm
    rw [hasCoreDecl_append] at hm ⊢
    cases h : hasCoreDecl zE m
    · rw [h, Bool.false_or] at hm; rw [hm, Bool.or_true]
    · rw [hR.core m h]; rfl
  have hpre : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c = none → zenv.constants c ≠ none →
      PAt zN zE zenv c := fun c hc hb hz => ⟨hc.1, hz,
        fun m hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
        fun m hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩
  have hSB : Same (PAt zN zE zenv) (zE ++ [k]) (zrec ++ l) (E ++ [k]) (rec ++ l) :=
    (hzs.same hzI hzJ (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
      (fun c hc I hI' r hr => (hcg.iotaGood c hc I hI' r hr).2)).symm.trans (hR.stepA hcg hI hJ hs).same
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  have hKB : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c :=
    fun c hc hb => indKOf_step_base hzJ.entCore hJ.entCore hzI.le hR.same.indK hb hc
  -- a name of `base`: kept before on the closure (`hSB`), `Nonempty`'s names at its first entry (`same_post`), or a
  -- name no record holds on either side (`same_base`)
  have hcase : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      (c ∈ neNames ∧ hasCoreDecl zE `Nonempty = true ∧ PAt zN zE zenv c) ∨
      (c ∈ neNames ∧ isNonemptyDecl k.decl = true ∧ hasCoreDecl E `Nonempty = false ∧
        hasCoreDecl zE `Nonempty = false ∧ l = [neR]) ∨ c ∉ neNames := by
    intro c hc hb
    by_cases hn : c ∈ neNames
    · have hdep := coreDep_neNames hn
      by_cases hzc : hasCoreDecl zE `Nonempty = true
      · exact .inl ⟨hn, hzc, hc.1, present_of_le hzI.le hb, fun m hm => by rw [hdep] at hm; cases hm; exact hzc,
          fun m hm => by rw [typeDeps_neNames hn] at hm; cases hm⟩
      · have hzc' := hc.2.2.1 _ hdep
        have hkc : hasCoreDecl [k] `Nonempty = true := by
          rw [hasCoreDecl_append] at hzc'; simpa [hzc] using hzc'
        have hk := isNonemptyDecl_of_hasCoreDecl hkc
        obtain ⟨hE, rfl⟩ := hs.ne_new rfl rfl hI hk hbNe
        exact .inr (.inl ⟨hn, hk, hE, (hzs.ne_new rfl rfl hzI hk hbNe).1, rfl⟩)
    · exact .inr (.inr hn)
  have hfz : ∀ x, zenv.constants x = none → _ := fun x hx =>
    have hf := foreign_fresh hzI hzJ hx
    have hsm := hzs.fresh_small hzI hzJ hf rfl rfl hpl
    post_fresh (k := k) hf (coreNames_base hbase hzI.le hx) (indParamsOf_fresh hzI.ent hx) hpl hsm.1 hsm.2
  have hfp : ∀ x, env.constants x = none → _ := fun x hx =>
    have hf := foreign_fresh hI hJ hx
    have hsm := hs.fresh_small hI hJ hf rfl rfl hpl
    post_fresh (k := k) hf (coreNames_base hbase hI.le hx) (indParamsOf_fresh hI.ent hx) hpl hsm.1 hsm.2
  have hnpne : ∀ {E env rec}, Inv2 base E env rec → hasCoreDecl E `Nonempty = false → ∀ c ∈ neNames,
      base.constants c ≠ none → indParamsOf (E.map KDecl.decl) c = none := fun hJ hE c hn hb => by
    rw [indParamsOf_base hJ.entCore hb, hasCoreDecl_neNames hJ hE hn hb]; rfl
  have hsmall : ∀ c, PAt zN (zE ++ [k]) zenv' c →
      smallRec (E ++ [k]) (rec ++ l) c = smallRec (zE ++ [k]) (zrec ++ l) c := by
    intro c hc
    by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · rw [(hfp c (hnew c hz hc.2.1)).2.1, (hfz c hz).2.1]
      · exact hSB.small c (hpre c hc hb hz)
    · rcases hcase c hc hb with ⟨-, -, hp⟩ | ⟨hn, -, hE, hzE, -⟩ | hne
      · exact hSB.small c hp
      · have hfp' := foreign_base hI hJ hb (.inr hE)
        have hfz' := foreign_base hzI hzJ hb (.inr hzE)
        have hsp := hs.fresh_small hI hJ hfp' rfl rfl hpl
        have hsz := hzs.fresh_small hzI hzJ hfz' rfl rfl hpl
        rw [(post_foreign (k := k) hfp' (hnpne hJ hE c hn hb) hpl hsp.1 hsp.2).2.1,
          (post_foreign (k := k) hfz' (hnpne hzJ hzE c hn hb) hpl hsz.1 hsz.2).2.1]
      · exact (same_base hzI' hzJ' hI' hJ' hb (fun m hm => by rw [hc.2.2.1 m hm, hcoreP m (hc.2.2.1 m hm)])
          (.inl hne) (hKB c hc hb)).small c rfl
  have hSA : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      Same (· = c) (zE ++ [k]) (zrec ++ l) (E ++ [k]) (rec ++ l) := fun c hc hb => by
    rcases hcase c hc hb with ⟨-, -, hp⟩ | ⟨hn, hk, hE, hzE, -⟩ | hne
    · exact hSB.mono (fun y hy => hy ▸ hp)
    · have hcd : ∀ m, coreDep c = some m → hasCoreDecl (E ++ [k]) m = hasCoreDecl (zE ++ [k]) m := by
        intro m hm
        rw [coreDep_neNames hn] at hm; cases hm
        rw [hasCoreDecl_append, hasCoreDecl_append, hasCoreDecl_single_ne hk, Bool.or_true, Bool.or_true]
      exact same_post hzI hzJ hI hJ hbNe hzs hs hpl (foreign_base hzI hzJ hb (.inr hzE))
        (foreign_base hI hJ hb (.inr hE)) (hnpne hzJ hzE c hn hb) (hnpne hJ hE c hn hb) hcd hsmall hc
        (fun I hI' r hr => (hcg'.iotaGood c hc I hI' r hr).2) (hKB c hc hb)
    · exact same_base hzI' hzJ' hI' hJ' hb (fun m hm => by rw [hc.2.2.1 m hm, hcoreP m (hc.2.2.1 m hm)]) (.inl hne)
        (hKB c hc hb)
  refine ⟨Same.of_pointwise fun c hc => ?_, hle, hcoreP, fun hn => ?_,
    Rel.facts_step hbase hR hzI hzJ hI hJ hzJ' hJ' hzs hs hnew⟩
  · by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · obtain ⟨a1, -, a3, a4, a5, a6, a7⟩ := hfp c (hnew c hz hc.2.1)
        obtain ⟨b1, -, b3, b4, b5, b6, b7⟩ := hfz c hz
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x hx <;> subst hx
        · rw [a1, b1]
        · exact hsmall x hc
        · rw [a3, b3]
          exact iotaOfPlain_congr (ir := isRecK (zE ++ [k])) (ir' := isRecK (E ++ [k])) hsmall (hsmall x hc)
            (fun r hr ha t ht => by
              rw [hs.isRecK_new hI hJ hbNe rfl r hr ha t ht, hzs.isRecK_new hzI hzJ hbNe rfl r hr ha t ht])
            fun I hI' r hr => (hcg'.iotaGood x hc I (by rw [b3]; exact hI') r hr).2
        · rw [a4, b4]
        · rw [a5, b5]
        · rw [a6, b6]
        · rw [a7, b7]
        · rw [indOf_append_foreign (foreign_fresh hI hJ (hnew _ hz hc.2.1)).shape
              (foreign_fresh hI hJ (hnew _ hz hc.2.1)).names,
            indOf_append_foreign (foreign_fresh hzI hzJ hz).shape (foreign_fresh hzI hzJ hz).names]
        · exact indKOf_step_fresh hzI.ent hI.ent hz (hnew _ hz hc.2.1)
        · rw [piSiteOf_congr a6 (piFind_append_foreign (foreign_fresh hI hJ (hnew _ hz hc.2.1)).names),
            piSiteOf_congr b6 (piFind_append_foreign (foreign_fresh hzI hzJ hz).names)]
      · exact hSB.mono (fun y hy => hy ▸ hpre c hc hb hz)
    · exact hSA c hc hb
  · rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (hR.nat h)
    · exact List.mem_append_right _ h

/-! ## Part 9: the kind matrix of a step both chains take, and `chain_rel` -/

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons]; rw [h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem nestedAppK_congr {np np' : Name → Option Nat} {Q : Name → Prop} (h : ∀ c, Q c → np' c = np c)
    {ns : List Name} {e : Expr} (he : Good Q e) : nestedAppK np' ns e = nestedAppK np ns e := by
  unfold nestedAppK
  have hf := (good_spine he).1
  generalize spine e = p at hf ⊢
  obtain ⟨f, as⟩ := p
  cases f with
  | const c us => dsimp only at hf ⊢; rw [h c hf]
  | _ => rfl

theorem hasNestedK_congr {np np' : Name → Option Nat} {Q : Name → Prop} (h : ∀ c, Q c → np' c = np c)
    (ns : List Name) : ∀ {e : Expr}, Good Q e → hasNestedK np' ns e = hasNestedK np ns e
  | .app f a, he => by
    simp only [hasNestedK]
    rw [nestedAppK_congr h he, hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2]
  | .lam _ t b _, he => by
    simp only [hasNestedK]; rw [hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2]
  | .forallE _ t b _, he => by
    simp only [hasNestedK]; rw [hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2]
  | .letE _ t v b _, he => by
    simp only [hasNestedK]
    rw [hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2.1, hasNestedK_congr h ns he.2.2]
  | .mdata _ e, he => by simp only [hasNestedK]; exact hasNestedK_congr h ns he
  | .proj _ _ e, he => by simp only [hasNestedK]; exact hasNestedK_congr h ns he.2
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl

/-- The route test reads its parameter counts only at the constants of the constructor types. -/
theorem notNestedP_congr {np np' : Name → Option Nat} {Q : Name → Prop} (h : ∀ c, Q c → np' c = np c)
    {nps : Nat} {tys : List InductiveType} (htys : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good Q c.type) :
    notNestedP np' nps tys = notNestedP np nps tys := by
  unfold notNestedP
  apply all_congr'
  intro t ht
  apply all_congr'
  intro c hc
  cases hd : dropPis nps c.type with
  | none => rfl
  | some e => dsimp only; rw [hasNestedK_congr h _ (good_dropPis nps (htys t ht c hc) hd)]

theorem siteOfAll_nil_none {x : Name} (hx : x ∉ coreNames) : siteOfAll (fun _ => true) [] x = none := by
  have h1 : (x == `Iff) = false := beq_false_of_ne' fun h => hx (by rw [h]; decide)
  have h2 : (x == `Nonempty) = false := beq_false_of_ne' fun h => hx (by rw [h]; decide)
  unfold siteOfAll siteOf
  rw [h1, h2]; rfl

/-- At a name fresh in a state's environment every reader reads nothing. -/
theorem readers_fresh {base : VEnv} (hbase : HBase base) {E env rec} (hI : Inv base E env rec)
    (hJ : Inv2 base E env rec) {x : Name} (hx : env.constants x = none) :
    defValOf E x = none ∧ (recView E rec).iota x = none ∧ (recView E rec).ctor x = none ∧
      (recView E rec).small x = false ∧ typeOfEnvV (recView E rec).small env x = none ∧ siteOfAll (fun _ => true) rec x = none := by
  have hf := foreign_fresh hI hJ hx
  have hxc := coreNames_base hbase hI.le hx
  refine ⟨defValOf_foreign hf.defs, ?_, ?_, smallRec_foreign hf.names, by unfold typeOfEnvV; rw [hx]; rfl, ?_⟩
  · show ((iotaOf (smallRec E rec) (isRecK E) rec x).orElse fun _ => coreIota (fun _ => true) E x) = none
    rw [iotaOf_foreign hf.names, coreIota_fresh hxc]; rfl
  · show ((ctorParamsOf rec x).orElse fun _ => coreCtorParams (fun _ => true) E x) = none
    rw [ctorParamsOf_foreign hf.names, coreCtorParams_fresh hxc]; rfl
  · rw [siteOfAll_foreign hf.shape hf.names, siteOfAll_nil_none hxc]

/-- `Agree` extends to names fresh on both sides. -/
theorem agree_extend_fresh {base : VEnv} (hbase : HBase base) {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {P F : Name → Prop}
    (hA : Agree P (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
      (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec) (siteInfo (fun _ => true) rec))
    (hsa : ∀ S, P S → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zrec S)
    (hpa : ∀ S, P S → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zrec S)
    (hF : ∀ x, F x → zenv.constants x = none ∧ env.constants x = none) :
    Agree (fun c => P c ∨ F c) (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
        (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec)
        (siteInfo (fun _ => true) rec) ∧
      (∀ S, (P S ∨ F S) → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zrec S) ∧
      ∀ S, (P S ∨ F S) → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zrec S := by
  have hm : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  have rz := fun x (hx : F x) => readers_fresh hbase hzI hzJ (hF x hx).1
  have rp := fun x (hx : F x) => readers_fresh hbase hI hJ (hF x hx).2
  have pz : ∀ x, F x → piSiteOf (fun _ => true) zrec x = none := fun x hx => by
    have hf := foreign_fresh hzI hzJ (hF x hx).1
    rw [piSiteOf_foreign hf.shape hf.names, piSiteOf_nil]
  have pp : ∀ x, F x → piSiteOf (fun _ => true) rec x = none := fun x hx => by
    have hf := foreign_fresh hI hJ (hF x hx).2
    rw [piSiteOf_foreign hf.shape hf.names, piSiteOf_nil]
  have sz : ∀ x, F x → siteInfo (fun _ => true) zrec x = none := fun x hx => by
    unfold siteInfo; rw [(rz x hx).2.2.2.2.2, pz x hx]; rfl
  have sp : ∀ x, F x → siteInfo (fun _ => true) rec x = none := fun x hx => by
    unfold siteInfo; rw [(rp x hx).2.2.2.2.2, pp x hx]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hA.coreEq, hA.quotEq, ?_, ?_, ?_, ?_, hA.rootEq⟩, ?_, ?_⟩
  · rintro c (hc | hc)
    · exact hA.lookEq c hc
    · rw [(rz c hc).1, (rp c hc).1]
  · rintro c (hc | hc) p hp
    · exact good_mono hm (hA.lookGood c hc p hp)
    · rw [(rz c hc).1] at hp; cases hp
  · rintro c (hc | hc)
    · exact hA.iotaEq c hc
    · rw [(rz c hc).2.1, (rp c hc).2.1]
  · rintro c (hc | hc) I hI' r hr
    · obtain ⟨h1, h2⟩ := hA.iotaGood c hc I hI' r hr
      exact ⟨.inl h1, good_mono hm h2⟩
    · rw [(rz c hc).2.1] at hI'; cases hI'
  · rintro c (hc | hc)
    · exact hA.ctorEq c hc
    · rw [(rz c hc).2.2.1, (rp c hc).2.2.1]
  · rintro c (hc | hc)
    · exact hA.smallEq c hc
    · rw [(rz c hc).2.2.2.1, (rp c hc).2.2.2.1]
  · rintro c (hc | hc)
    · exact hA.typeOfEq c hc
    · rw [(rz c hc).2.2.2.2.1, (rp c hc).2.2.2.2.1]
  · rintro c (hc | hc) p hp
    · exact good_mono hm (hA.typeOfGood c hc p hp)
    · rw [(rz c hc).2.2.2.2.1] at hp; cases hp
  · rintro c (hc | hc)
    · exact hA.siteEq c hc
    · rw [sz c hc, sp c hc]
  · rintro c (hc | hc) r hr
    · exact .inl (hA.siteGood c hc r hr)
    · rw [sz c hc] at hr; cases hr
  · rintro S (hS | hS)
    · exact hsa S hS
    · rw [(rz S hS).2.2.2.2.2, (rp S hS).2.2.2.2.2]
  · rintro S (hS | hS)
    · exact hpa S hS
    · rw [pz S hS, pp S hS]

/-! ### The closure chain's shape -/

theorem ZSteps.nil {base : VEnv} {zN : Name → Prop} {zenv : VEnv} {zrec : List RBlock}
    (h : ZSteps base zN [] zenv zrec) : zenv = base ∧ zrec = [] := by
  generalize hZ : ([] : List KDecl) = Z at h
  cases h
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact absurd (List.append_eq_nil_iff.mp hZ.symm).2 (List.cons_ne_nil _ _)

theorem sublist_snoc {α : Type} {l E : List α} {a : α} (h : l.Sublist (E ++ [a])) :
    l.Sublist E ∨ ∃ l', l = l' ++ [a] ∧ l'.Sublist E := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, rfl, hr⟩
  · rw [List.sublist_nil.mp h2, List.append_nil]; exact .inl h1
  · rw [List.sublist_nil.mp hr]; exact .inr ⟨l₁, rfl, h1⟩

/-! ### Refutations: a core entry is not a block, a plain block is not a nested one -/

theorem coreLike_ind {base : VEnv} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (hc : CoreLike base (.inductDecl lps nps tys u)) : ∃ t, tys = [t] ∧ base.constants t.name ≠ none := by
  rcases hc with h | ⟨_, h⟩ | ⟨_, _, t, h, -, hb⟩
  · cases h
  · cases h
  · cases h; exact ⟨t, rfl, hb⟩

theorem plain_tys_fresh {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) {tys : List InductiveType}
    (hnm : b.types.map (·.name) = tys.map (·.name)) {c : Name} (hc : c ∈ tys.map (·.name)) :
    env.constants c = none := by
  rw [← hnm] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact (plain_fresh hadd).types t (by simpa [RBlock.plain, SBlock.ntypes] using ht)

theorem nested_tys_fresh {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested tr b nuser env = some env₁) {tys : List InductiveType}
    (hnm : (b.types.take nuser).map (·.name) = tys.map (·.name)) {c : Name} (hc : c ∈ tys.map (·.name)) :
    env.constants c = none := by
  rw [← hnm] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact (nested_fresh haux hadd).types t ht

theorem plain_core_absurd' {base env env₁ : VEnv} (hle : base ≤ env) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {u : Bool} (hc : CoreLike base (.inductDecl lps nps tys u)) {b : SBlock}
    (hnm : b.types.map (·.name) = tys.map (·.name)) (hadd : b.add env = some env₁) : False := by
  obtain ⟨t, rfl, hb⟩ := coreLike_ind hc
  exact hb (fresh_of_le hle (plain_tys_fresh hadd hnm (List.mem_map_of_mem (f := fun t : InductiveType => t.name) (List.mem_singleton_self t))))

theorem nested_core_absurd' {base env env₁ : VEnv} (hle : base ≤ env) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {u : Bool} (hc : CoreLike base (.inductDecl lps nps tys u)) {b : SBlock}
    {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ []) (hnm : (b.types.take nuser).map (·.name) = tys.map (·.name))
    (hadd : addNested tr b nuser env = some env₁) : False := by
  obtain ⟨t, rfl, hb⟩ := coreLike_ind hc
  exact hb (fresh_of_le hle (nested_tys_fresh haux hadd hnm (List.mem_map_of_mem (f := fun t : InductiveType => t.name) (List.mem_singleton_self t))))

theorem vdefval_ext {a b : VDefVal} (h1 : a.name = b.name) (h2 : a.uvars = b.uvars) (h3 : a.type = b.type)
    (h4 : a.value = b.value) : a = b := by
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := a
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := b
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4; rfl

theorem vconstant_ext {a b : VConstant} (h1 : a.uvars = b.uvars) (h2 : a.type = b.type) : a = b := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  dsimp only at h1 h2
  subst h1 h2; rfl

/-- A nested step both chains take with the same record keeps `Rel`: `Rel.stepB`'s proof with
`Step.fresh_small` and `post_fresh` at a nested record, whose `iotaOfNested` reads the container's recursor in the
whole `rec` (`iotaOfPlain small rec (.str C "rec")`); the container's recursor is a closure name present before the
step, so `Same` gives it on both sides. The certified typings differ (`fams` against `[]`); `hle` carries that. -/
theorem Rel.stepN {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {r : RBlock}
    {zenv' env' : VEnv} (hR : Rel zN zE zenv zrec E env rec) (hcg : CG zN zE zenv zrec)
    (hcg' : CG zN (zE ++ [k]) zenv' (zrec ++ [r]))
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hzs : Step base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ [r]))
    (hs : Step base E env rec (E ++ [k]) env' (rec ++ [r])) (haux : r.tr.aux ≠ [])
    (hrecs : ∀ a ∈ r.tr.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ PAt zN zE zenv C)
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none)
    (hle : zenv' ≤ env') :
    Rel zN (zE ++ [k]) zenv' (zrec ++ [r]) (E ++ [k]) env' (rec ++ [r]) := by
  have hzI' := hzs.inv hzI
  have hzJ' := hzs.inv2 hzI hzJ
  have hI' := hs.inv hI
  have hJ' := hs.inv2 hI hJ
  have hrfz : RFresh zenv r := by
    rcases hzs.newShape with h | ⟨r', h, -, hrf | ⟨rfl, -⟩⟩
    · exact absurd (congrArg List.length h) (by simp)
    · rwa [List.singleton_inj.mp (List.append_cancel_left h)]
    · exact absurd (by rw [List.singleton_inj.mp (List.append_cancel_left h)]; rfl) haux
  have hrfp : RFresh env r := by
    rcases hs.newShape with h | ⟨r', h, -, hrf | ⟨rfl, -⟩⟩
    · exact absurd (congrArg List.length h) (by simp)
    · rwa [List.singleton_inj.mp (List.append_cancel_left h)]
    · exact absurd (by rw [List.singleton_inj.mp (List.append_cancel_left h)]; rfl) haux
  have hcoreP : ∀ m, hasCoreDecl (zE ++ [k]) m = true → hasCoreDecl (E ++ [k]) m = true := by
    intro m hm
    rw [hasCoreDecl_append] at hm ⊢
    cases h : hasCoreDecl zE m
    · rw [h, Bool.false_or] at hm; rw [hm, Bool.or_true]
    · rw [hR.core m h]; rfl
  have hpre : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c = none → zenv.constants c ≠ none →
      PAt zN zE zenv c := fun c hc hb hz => ⟨hc.1, hz,
        fun m hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
        fun m hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩
  have hSB : Same (PAt zN zE zenv) (zE ++ [k]) (zrec ++ [r]) (E ++ [k]) (rec ++ [r]) :=
    (hzs.same hzI hzJ (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
      (fun c hc I hI' r hr => (hcg.iotaGood c hc I hI' r hr).2)).symm.trans (hR.stepA hcg hI hJ hs).same
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  have hKB : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c :=
    fun c hc hb => indKOf_step_base hzJ.entCore hJ.entCore hzI.le hR.same.indK hb hc
  -- a name of `base`: `Nonempty`'s names are kept before on the closure (a nested step is no `Nonempty` entry), any
  -- other is in no record on either side (`same_base`)
  have hSA : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      Same (· = c) (zE ++ [k]) (zrec ++ [r]) (E ++ [k]) (rec ++ [r]) := fun c hc hb => by
    by_cases hn : c ∈ neNames
    · have hdep := coreDep_neNames hn
      by_cases hzc : hasCoreDecl zE `Nonempty = true
      · exact hSB.mono (fun y hy => hy ▸ ⟨hc.1, present_of_le hzI.le hb,
          fun m hm => by rw [hdep] at hm; cases hm; exact hzc, fun m hm => by rw [typeDeps_neNames hn] at hm; cases hm⟩)
      · exfalso
        have hzc' := hc.2.2.1 _ hdep
        have hkc : hasCoreDecl [k] `Nonempty = true := by
          rw [hasCoreDecl_append] at hzc'; simpa [hzc] using hzc'
        obtain ⟨-, hl⟩ := hzs.ne_new rfl rfl hzI (isNonemptyDecl_of_hasCoreDecl hkc) hbNe
        exact haux (by rw [List.singleton_inj.mp hl]; rfl)
    · exact same_base hzI' hzJ' hI' hJ' hb (fun m hm => by rw [hc.2.2.1 m hm, hcoreP m (hc.2.2.1 m hm)]) (.inl hn)
        (hKB c hc hb)
  have hsmall : ∀ c, PAt zN (zE ++ [k]) zenv' c →
      smallRec (E ++ [k]) (rec ++ [r]) c = smallRec (zE ++ [k]) (zrec ++ [r]) c := by
    intro c hc
    by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · rw [smallRec_fresh_nested (foreign_fresh hI hJ (hnew c hz hc.2.1)) haux,
          smallRec_fresh_nested (foreign_fresh hzI hzJ hz) haux]
      · exact hSB.small c (hpre c hc hb hz)
    · exact (hSA c hc hb).small c rfl
  refine ⟨Same.of_pointwise fun c hc => ?_, hle, hcoreP, fun hn => ?_,
    Rel.facts_step hbase hR hzI hzJ hI hJ hzJ' hJ' hzs hs hnew⟩
  · by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · have hx := hnew c hz hc.2.1
        have hfp := foreign_fresh hI hJ hx
        have hfz := foreign_fresh hzI hzJ hz
        obtain ⟨a1, a4, a5, a6, a7, a8⟩ :=
          post_freshN (k := k) (l := [r]) hfp (coreNames_base hbase hI.le hx) (indParamsOf_fresh hI.ent hx)
        obtain ⟨b1, b4, b5, b6, b7, b8⟩ :=
          post_freshN (k := k) (l := [r]) hfz (coreNames_base hbase hzI.le hz) (indParamsOf_fresh hzI.ent hz)
        have hiz := iota_fresh_nested hfz (coreNames_base hbase hzI.le hz) (k := k) haux
        have hip := iota_fresh_nested hfp (coreNames_base hbase hI.le hx) (k := k) haux
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;> subst hy
        · rw [a1, b1]
        · exact hsmall y hc
        · rw [hip, hiz]
          refine iotaOfNested_congr2 (Q := PAt zN (zE ++ [k]) zenv') hsmall hfz.names hfp.names
            (fun d hd t ht => ?_) (fun a ha C us hh => ?_) (fun I hI'' q hq => ?_)
          · have htk : t ∈ r.b.types.take r.nuser := by
              have : (r.b.types.take r.nuser)[d]? = some t := by rw [List.getElem?_take, if_pos hd, ht]
              exact List.mem_of_getElem? this
            rw [isRecK_fresh hI.ent (hrfp.types t htk) k, isRecK_fresh hzI.ent (hrfz.types t htk) k]
          · obtain ⟨C', us', hh', hC⟩ := hrecs a ha
            rw [hh] at hh'; cases hh'
            rw [hs.indFactsOf_eq ⟨present_of_le hR.le hC.2.1, fun m hm => hR.core m (hC.2.2.1 m hm)⟩,
              hzs.indFactsOf_eq ⟨hC.2.1, hC.2.2.1⟩]
            exact hR.facts C hC
          · exact (hcg'.iotaGood y hc I (by rw [hiz]; exact hI'') q hq).2
        · rw [a4, b4]
        · rw [a5, b5]
        · rw [a6, b6]
        · rw [a7, b7]
        · rw [a8, b8]
        · exact indKOf_step_fresh hzI.ent hI.ent hz hx
        · rw [piSiteOf_congr a6 (piFind_append_foreign hfp.names), piSiteOf_congr b6 (piFind_append_foreign hfz.names)]
      · exact hSB.mono (fun y hy => hy ▸ hpre c hc hb hz)
    · exact hSA c hc hb
  · rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (hR.nat h)
    · exact List.mem_append_right _ h

/-- `addCertified` with no families adds nothing (`certTypings _ _ _ _ [] = []`). -/
theorem addCertified_nil {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock} {env : VEnv} :
    addCertified tr b nuser rec [] env = env := rfl

/-- `addCertified` only adds equations. -/
theorem addCertified_le {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock} {fams : List Fam}
    {env : VEnv} : env ≤ addCertified tr b nuser rec fams env :=
  Nested.le_foldl_addDefEq _ _

/-- The names a log entry declares: `Declaration.getNames` (types, recursors, constructors) and its printed
recursors (a nested block's `T.rec_i`). -/
def kNames (k : KDecl) : List Name := k.decl.getNames ++ k.recs.map (·.name)

/-- Every entry of the prefix that declares an auxiliary name is a closure entry (so the closure and the prefix hold the same auxiliary names). The consumer is applied at the
prefix `E` that ends at the item's own entry: `auxCarry` carries every `_nested` constant before the item, and an
entry after the item is in no closure. -/
def AuxCover (zE E : List KDecl) : Prop := ∀ k ∈ E, (∃ x ∈ kNames k, AuxName x) → k ∈ zE

/-- A record list holding a nested record. The cover is asked only of such closures, so a plain item's consumer
takes no new hypothesis. -/
def NestedIn (rec : List RBlock) : Prop := ∃ r ∈ rec, r.tr.aux ≠ []

theorem NestedIn.snoc {rec : List RBlock} {r : RBlock} (h : r.tr.aux ≠ []) : NestedIn (rec ++ [r]) :=
  ⟨r, List.mem_append_right _ (List.mem_singleton_self _), h⟩

theorem not_nestedIn {rec : List RBlock} (h : rec.all (fun r => r.tr.aux.isEmpty) = true) : ¬ NestedIn rec := by
  rintro ⟨r, hr, ha⟩
  exact ha (List.isEmpty_iff.mp (List.all_eq_true.mp h r hr))

/-! #### A log that declares no auxiliary name covers every closure

`AuxCover` asks only about entries declaring an `AuxName`. A log with none covers every closure, and `auxFreeB`
decides it one entry at a time, so a whole-log composition carries it as it carries the entries. -/

/-- The root strings an auxiliary name can have start with `_nested` (`_nested` itself, or `_nested_i` when `J` is
anonymous). -/
def nestedRootB (r : String) : Bool := r.toList.take 7 == "_nested".toList

/-- No auxiliary name has this name's root. -/
def auxFreeNameB (x : Name) : Bool :=
  match rootS x with
  | some r => !nestedRootB r
  | none => true

/-- An entry that declares no auxiliary name. -/
def auxFreeB (k : KDecl) : Bool := (kNames k).all auxFreeNameB

theorem nestedRootB_nested (t : String) : nestedRootB ("_nested" ++ t) = true := by
  unfold nestedRootB
  rw [String.toList_append, List.take_left' (by decide)]
  exact beq_self_eq_true _

theorem auxName_root {x : Name} (h : AuxName x) : ∃ r, rootS x = some r ∧ nestedRootB r = true := by
  obtain ⟨J, i, rfl⟩ := h
  have hr := rootS_nested J
  unfold appendIdx
  split
  · next p t heq =>
    rw [heq] at hr
    cases p with
    | anonymous =>
      simp only [rootS, Option.some.injEq] at hr
      subst hr
      refine ⟨_, rfl, ?_⟩
      rw [String.append_assoc]
      exact nestedRootB_nested _
    | str q u => exact ⟨"_nested", hr, nestedRootB_nested ""⟩
    | num q k => exact ⟨"_nested", hr, nestedRootB_nested ""⟩
  · next hb =>
    cases hB : (`_nested ++ J) with
    | str q u => exact absurd hB (hb q u)
    | anonymous => rw [hB] at hr; cases hr
    | num q k => rw [hB] at hr; exact ⟨"_nested", hr, nestedRootB_nested ""⟩

theorem not_auxName_of_free {x : Name} (h : auxFreeNameB x = true) : ¬ AuxName x := fun ha => by
  obtain ⟨r, hr, hn⟩ := auxName_root ha
  simp only [auxFreeNameB, hr, hn, Bool.not_true] at h
  cases h

/-- A log whose every entry passes `auxFreeB` gives `item_image_at_prefix`'s cover premise for every closure. -/
theorem auxCover_of_free {E : List KDecl} (h : E.all auxFreeB = true) (zE : List KDecl) : AuxCover zE E :=
  fun k hk ⟨x, hx, ha⟩ =>
    absurd ha (not_auxName_of_free (List.all_eq_true.mp (List.all_eq_true.mp h k hk) x hx))

theorem cov_skip {zrec : List RBlock} {zE E : List KDecl} {k : KDecl}
    (h : NestedIn zrec → AuxCover zE (E ++ [k])) : NestedIn zrec → AuxCover zE E :=
  fun hn k' hk' ha => h hn k' (List.mem_append_left _ hk') ha

/-- No auxiliary name of an entry is a name of an earlier entry (`Step` alone allows a
repeated `AuxName` axiom or definition). -/
def AuxNoRepeat (E : List KDecl) : Prop :=
  ∀ E₁ k E₂, E = E₁ ++ k :: E₂ → ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E₁, x ∉ kNames k'

theorem AuxNoRepeat.last {E : List KDecl} {k : KDecl} (h : AuxNoRepeat (E ++ [k])) :
    ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k' :=
  h E k [] rfl

theorem AuxNoRepeat.init {E : List KDecl} {k : KDecl} (h : AuxNoRepeat (E ++ [k])) : AuxNoRepeat E :=
  fun E₁ k₁ E₂ he => h E₁ k₁ (E₂ ++ [k]) (by rw [he]; simp)

/-- A cover of both logs after an entry both take covers them before it: under no-repeat the entry
is no earlier entry of `E`. -/
theorem AuxCover.pop {zE E : List KDecl} {k : KDecl} (hnr : ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k')
    (h : AuxCover (zE ++ [k]) (E ++ [k])) : AuxCover zE E := by
  intro k' hk' ⟨x, hx, ha⟩
  rcases List.mem_append.mp (h k' (List.mem_append_left _ hk') ⟨x, hx, ha⟩) with h1 | h1
  · exact h1
  · obtain rfl := List.mem_singleton.mp h1
    exact absurd hx (hnr x hx ha k' hk')

theorem cov_take {zrec0 zrec : List RBlock} {zE E : List KDecl} {k : KDecl}
    (hnr : ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k')
    (hsub : ∀ r ∈ zrec0, r ∈ zrec) (h : NestedIn zrec → AuxCover (zE ++ [k]) (E ++ [k])) :
    NestedIn zrec0 → AuxCover zE E :=
  fun ⟨r, hr, ha⟩ => (h ⟨r, hsub r hr, ha⟩).pop hnr

/-- An absent name names no record's user type: `Inv.recs` has every user type present. -/
theorem indOf_absent {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hI : Inv base E env rec)
    {x : Name} (hx : env.constants x = none) : indOf rec x = none := by
  have hn : rec.findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·))
      = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    obtain ⟨hs, hp⟩ := hI.recs r hr
    have hle : r.nuser ≤ r.b.types.length := by
      rcases hs with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
    have hf : ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x) = none := by
      rw [List.find?_eq_none]
      intro d hd heq
      have hd' := List.mem_range.mp hd
      rw [getElem!_pos r.b.types d (by omega)] at heq
      have hdt : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
      have hm := (hp _ (List.getElem_mem hdt)).2
      rw [List.getElem_take, beq_iff_eq.mp heq] at hm
      exact hm hx
    rw [hf]; rfl
  unfold indOf RBlock.find
  rw [hn]; rfl

/-- The prefix and the closure name the same inductive at a closure name. -/
theorem Rel.indOf_agree {base : VEnv} {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hR : Rel zN zE zenv zrec E env rec)
    (hcg : CG zN zE zenv zrec) (hzI : Inv base zE zenv zrec) (hI : Inv base E env rec) {tys : List InductiveType}
    (hF : ∀ c, c ∈ tys.map (·.name) → zenv.constants c = none ∧ env.constants c = none) :
    ∀ c, PAt zN zE zenv c ∨ c ∈ tys.map (·.name) → indOf rec c = indOf zrec c := by
  rintro c (hc | hc)
  · exact hR.same.ind c hc
  · rw [indOf_absent hI (hF c hc).2, indOf_absent hzI (hF c hc).1]

theorem Rel.indKOf_agree {base : VEnv} {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hR : Rel zN zE zenv zrec E env rec)
    (hzI : Inv base zE zenv zrec) (hI : Inv base E env rec) {tys : List InductiveType}
    (hF : ∀ c, c ∈ tys.map (·.name) → zenv.constants c = none ∧ env.constants c = none) :
    ∀ c, PAt zN zE zenv c ∨ c ∈ tys.map (·.name) →
      indKOf (E.map KDecl.decl) c = indKOf (zE.map KDecl.decl) c := by
  rintro c (hc | hc)
  · exact hR.same.indK c hc
  · rw [indKOf_fresh hI.ent (hF c hc).2, indKOf_fresh hzI.ent (hF c hc).1]

/-- An absent name names no record's user type (restated over absent names: present auxiliary names
are closure names by the cover). `RShape` bounds `nuser`, so `Inv.recs` puts every name `indOf` can return in `env`.
No `small` conjunct: `Inv` does not put a record's recursors in `env` (only `Inv2.names` does), so at `Inv` alone a
plain large record whose kernel declaration reads as small (`rawSmall`) makes an absent `T.rec` small; `readers_fresh` gives `small` from `Inv2`. -/
theorem readers_absent {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hI : Inv base E env rec)
    {x : Name} (hx : env.constants x = none) : indOf rec x = none := by
  unfold indOf
  cases h : RBlock.find rec x with
  | none => rfl
  | some p =>
    obtain ⟨r, d⟩ := p
    obtain ⟨hr, hd, hn⟩ := find_some_spec h
    have := ((hI.recs r hr).2 _ ((hI.recs r hr).1.getElem_mem_take hd)).2
    rw [hn] at this
    exact absurd hx this

/-- Every reader reads nothing at an absent name: `readers_fresh` and the absent-name fact above. -/
theorem readersNone_fresh {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {x : Name} (hx : env.constants x = none) :
    ReadersNone (fun _ => true) E env rec x :=
  have h := readers_fresh hbase hI hJ hx
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, readers_absent hI hx, indKOf_fresh hI.ent hx⟩

/-! ### `nestedE_agree`: the nested record at the closure's data is the prefix's -/

/-! A literal step's name is no auxiliary name (an auxiliary name's root component is `_nested`, a
literal step's `_lit`, `_litq`, `_litv` or `_litp`), so literal growth keeps `AuxPres` and the relation. `rootS` is in
Transfer.lean. -/


theorem isStandIn_of_rootP {x : Name} (h : rootP x = some "_nested") : IsStandIn x = false := by
  unfold IsStandIn; rw [h]; rfl

/-- An auxiliary name is no stand-in: its root, where it has two components, is `_nested` (`standIns`' roots are
`_lit`, `_litq`, `_litv`, `_litp` and `_litj`). -/
theorem auxName_not_standIn {x : Name} (h : AuxName x) : IsStandIn x = false := by
  obtain ⟨J, i, rfl⟩ := h
  have hr := rootS_nested J
  unfold appendIdx
  split
  · next p t heq =>
    rw [heq] at hr
    cases p with
    | anonymous => rfl
    | str q u => exact isStandIn_of_rootP hr
    | num q k => exact isStandIn_of_rootP hr
  · next hb =>
    cases hB : (`_nested ++ J) with
    | str q u => exact absurd hB (hb q u)
    | anonymous => rfl
    | num q k => rw [hB] at hr; exact isStandIn_of_rootP hr

/-! ### `udOfK`, the readers at absent auxiliary names, and the rendering -/

theorem udOfK_agree {P : Name → Prop} {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {rec rec' : List RBlock}
    (hA : Agree P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {n : Nat} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} (htys : ∀ t ∈ tys, Good P t.type ∧ ∀ c ∈ t.ctors, Good P c.type) (htq : QVFree tys) :
    Ag (fun _ => True) (udOfK n look kv typeOf rec lps nps tys) (udOfK n look' kv' typeOf' rec' lps nps tys) := by
  have hA' := agree_withTys (lps := lps) (fun t ht => (htys t ht).1) htq hA
  have hnil : GoodC P [] := fun _ h => nomatch h
  have htr := trF_agree (Us := lps) hA' hsiteAll hpi n []
  unfold udOfK
  refine Ag.bind (Ag.mapM (G := fun _ => True) tys fun t ht => ?_) fun _ _ => Ag.true _
  refine Ag.bind (htr t.type hnil (htys t ht).1) fun _ _ => ?_
  refine Ag.bind (Ag.mapM (G := fun _ => True) t.ctors fun c hc => ?_) fun _ _ => Ag.true _
  exact Ag.bind (htr c.type hnil ((htys t ht).2 c hc)) fun _ _ => Ag.true _

/-- `Agree` extends to names where every reader reads nothing on both sides (`agree_extend_fresh` with
`ReadersNone` in place of `Inv`). -/
theorem agree_extend_none {zE E : List KDecl} {zenv env : VEnv} {zrec rec : List RBlock} {P F : Name → Prop}
    (hA : Agree P (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
      (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec) (siteInfo (fun _ => true) rec))
    (hsa : ∀ S, P S → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zrec S)
    (hpa : ∀ S, P S → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zrec S)
    (hF : ∀ x, F x → ReadersNone (fun _ => true) zE zenv zrec x ∧ ReadersNone (fun _ => true) E env rec x) :
    Agree (fun c => P c ∨ F c) (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
        (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec)
        (siteInfo (fun _ => true) rec) ∧
      (∀ S, (P S ∨ F S) → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zrec S) ∧
      ∀ S, (P S ∨ F S) → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zrec S := by
  have hm : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  have rz := fun x (hx : F x) => (hF x hx).1
  have rp := fun x (hx : F x) => (hF x hx).2
  simp only [ReadersNone, recViewG_open] at rz rp
  have pz : ∀ x, F x → piSiteOf (fun _ => true) zrec x = none := fun x hx =>
    piSiteOf_none_of_indOf (rz x hx).2.2.2.2.2.2.1
  have pp : ∀ x, F x → piSiteOf (fun _ => true) rec x = none := fun x hx =>
    piSiteOf_none_of_indOf (rp x hx).2.2.2.2.2.2.1
  have sz : ∀ x, F x → siteInfo (fun _ => true) zrec x = none := fun x hx => by
    unfold siteInfo; rw [(rz x hx).2.2.2.2.2.1, pz x hx]; rfl
  have sp : ∀ x, F x → siteInfo (fun _ => true) rec x = none := fun x hx => by
    unfold siteInfo; rw [(rp x hx).2.2.2.2.2.1, pp x hx]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hA.coreEq, hA.quotEq, ?_, ?_, ?_, ?_, hA.rootEq⟩, ?_, ?_⟩
  · rintro c (hc | hc)
    · exact hA.lookEq c hc
    · rw [(rz c hc).1, (rp c hc).1]
  · rintro c (hc | hc) p hp
    · exact good_mono hm (hA.lookGood c hc p hp)
    · rw [(rz c hc).1] at hp; cases hp
  · rintro c (hc | hc)
    · exact hA.iotaEq c hc
    · rw [(rz c hc).2.1, (rp c hc).2.1]
  · rintro c (hc | hc) I hI' r hr
    · obtain ⟨h1, h2⟩ := hA.iotaGood c hc I hI' r hr
      exact ⟨.inl h1, good_mono hm h2⟩
    · rw [(rz c hc).2.1] at hI'; cases hI'
  · rintro c (hc | hc)
    · exact hA.ctorEq c hc
    · rw [(rz c hc).2.2.1, (rp c hc).2.2.1]
  · rintro c (hc | hc)
    · exact hA.smallEq c hc
    · rw [(rz c hc).2.2.2.1, (rp c hc).2.2.2.1]
  · rintro c (hc | hc)
    · exact hA.typeOfEq c hc
    · rw [(rz c hc).2.2.2.2.1, (rp c hc).2.2.2.2.1]
  · rintro c (hc | hc) p hp
    · exact good_mono hm (hA.typeOfGood c hc p hp)
    · rw [(rz c hc).2.2.2.2.1] at hp; cases hp
  · rintro c (hc | hc)
    · exact hA.siteEq c hc
    · rw [sz c hc, sp c hc]
  · rintro c (hc | hc) r hr
    · exact .inl (hA.siteGood c hc r hr)
    · rw [sz c hc] at hr; cases hr
  · rintro S (hS | hS)
    · exact hsa S hS
    · rw [(rz S hS).2.2.2.2.2.1, (rp S hS).2.2.2.2.2.1]
  · rintro S (hS | hS)
    · exact hpa S hS
    · rw [pz S hS, pp S hS]

theorem piHead?_some {f : VExpr} {I : Name} {i : Nat} (h : piHead? f = some (I, i)) :
    ∃ c n k, constArity? f = some (c, n) ∧ piDecode? c = some (I, k, i) := by
  unfold piHead? at h
  cases hc : constArity? f with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨c, n⟩ := p
    rw [hc] at h
    simp only at h
    cases hd : piDecode? c with
    | none => rw [hd] at h; cases h
    | some q =>
      obtain ⟨I', k, i'⟩ := q
      rw [hd] at h
      simp only at h
      split at h
      · cases h; exact ⟨c, n, k, rfl, hd⟩
      · cases h

/-- The nested record at the closure's data is the prefix's, families aside. The unprimed side is the closure.
`P` holds the closure's names and the block's own.
- `hind`: `indOf` agrees on `P`; `nestedE`'s last guard reads `RBlock.find` at the auxiliary keys' heads.
- `hindK` and `hindKG`: the logs' `indKOf` agrees on `P`, and `P` is closed under what `elimK` reads through it.
- `haux`: the two environments hold the same auxiliary names (equal presence).
- `hauxR`: at an auxiliary name absent from both, every reader reads nothing on both sides.
- `hhead`: the closure's auxiliary keys have their heads in `P` (`ZSteps.nested`'s decided premise). -/
theorem nestedE_agree {P : Name → Prop} {E E' : List KDecl} {env env' : VEnv} {rec rec' : List RBlock}
    {n : Nat} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    (hA : Agree P (defValOf E) (defValOf E') (recView E rec) (recView E' rec')
      (typeOfEnvV (recView E rec).small env) (typeOfEnvV (recView E' rec').small env') (siteInfo (fun _ => true) rec)
      (siteInfo (fun _ => true) rec'))
    (hsiteAll : ∀ S, P S → siteOfAll (fun _ => true) rec' S = siteOfAll (fun _ => true) rec S)
    (hpi : ∀ S, P S → piSiteOf (fun _ => true) rec' S = piSiteOf (fun _ => true) rec S)
    (hind : ∀ c, P c → indOf rec' c = indOf rec c)
    (hindK : ∀ c, P c → indKOf (E'.map KDecl.decl) c = indKOf (E.map KDecl.decl) c)
    (hindKG : IndKClosed P E)
    (haux : ∀ x, AuxName x → (env'.constants x).isSome = (env.constants x).isSome)
    (hauxR : ∀ x, AuxName x → env.constants x = none → env'.constants x = none →
      ReadersNone (fun _ => true) E env rec x ∧ ReadersNone (fun _ => true) E' env' rec' x)
    (hhead : ∀ x, nestedCore (nestedE (fun _ => true) n E env rec lps nps tys recs) = some x →
      ∀ a ∈ x.2.1.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ P C)
    (htys : ∀ t ∈ tys, Good P t.type ∧ ∀ c ∈ t.ctors, Good P c.type) (htq : QVFree tys) (htqc : QVFreeC tys) :
    Ag (fun _ => True) (nestedCore (nestedE (fun _ => true) n E env rec lps nps tys recs))
      (nestedCore (nestedE (fun _ => true) n E' env' rec' lps nps tys recs)) := by
  intro x hx
  have hhx := hhead x hx
  unfold nestedCore at hx
  cases hN : nestedE (fun _ => true) n E env rec lps nps tys recs with
  | none => rw [hN] at hx; cases hx
  | some q =>
  rw [hN] at hx
  obtain ⟨ud, tr, b, fams⟩ := q
  simp only [Option.map_some, Option.some.injEq] at hx
  subst hx
  refine ⟨?_, trivial⟩
  unfold nestedE at hN
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hN
  obtain ⟨ud₀, hu, et, he, b₀, hb, u, hg1, Ps, hPs, aux, haux', u', hg2, certs, hcerts, hq⟩ := hN
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl, rfl, -⟩ := hq
  -- the auxiliary names absent from both sides
  let F : Name → Prop := fun c => AuxName c ∧ env.constants c = none ∧ env'.constants c = none
  have hF : ∀ x, F x → ReadersNone (fun _ => true) E env rec x ∧ ReadersNone (fun _ => true) E' env' rec' x :=
    fun x hx => hauxR x hx.1 hx.2.1 hx.2.2
  obtain ⟨hA', hsa', hpa'⟩ := agree_extend_none (F := F) hA hsiteAll hpi hF
  have hmono : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  -- `udOfK`
  have hu' := (udOfK_agree hA hsiteAll hpi htys htq ud₀ hu).1
  -- `elimE`
  have hE : ECongK (fun c => P c ∨ F c) (indKOf (E.map KDecl.decl)) (indKOf (E'.map KDecl.decl))
      (fun c => (env.constants c).isSome) (fun c => (env'.constants c).isSome) := by
    refine ⟨?_, ?_, fun x hx => haux x hx, ?_⟩
    · rintro c (hc | hc)
      · exact hindK c hc
      · rw [(hF c hc).1.2.2.2.2.2.2.2, (hF c hc).2.2.2.2.2.2.2.2]
    · rintro c (hc | hc) info hi
      · obtain ⟨h1, h2, h3⟩ := hindKG c hc info hi
        exact ⟨fun J hJ => .inl (h1 J hJ), good_mono hmono h2, fun ct hct => good_mono hmono (h3 ct hct)⟩
      · rw [(hF c hc).1.2.2.2.2.2.2.2] at hi; cases hi
    · intro x hx hc
      have h1 : env.constants x = none := Option.not_isSome_iff_eq_none.mp (by simp [hc])
      have h2 : env'.constants x = none := by
        have := haux x hx
        rw [h1] at this
        exact Option.not_isSome_iff_eq_none.mp (by simp [this])
      exact .inr ⟨hx, h1, h2⟩
  have htysQ : ∀ t ∈ tys, Good (fun c => P c ∨ F c) t.type ∧ ∀ c ∈ t.ctors, Good (fun c => P c ∨ F c) c.type :=
    fun t ht => ⟨good_mono hmono (htys t ht).1, fun c hc => good_mono hmono ((htys t ht).2 c hc)⟩
  obtain ⟨helim, hgel⟩ := elimK_cg hE (lps := lps) (nps := nps) htysQ htq (recOvK recs tys nps) 100000
  have hel : elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) = .ok et := by
    unfold elimE at he
    revert he
    cases elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) with
    | error e => intro h; cases h
    | ok t => intro h; cases h; rfl
  have he' : elimE E' env' lps nps tys recs = some et := by
    unfold elimE; rw [helim, hel]; rfl
  obtain ⟨hgT, hgA, hgQ⟩ := hgel et hel
  -- `buildK` on the translation
  have hb' := (buildK_agree hA' hsa' hpa' (n := n) (lps := lps) (nps := nps) hgT hgQ b₀ hb).1
  -- the parameters and the auxiliary keys
  obtain ⟨t0, ht0, hp0⟩ := hPs
  have hPs0 : (tys.head?.bind fun t => paramsK nps t.type) = some Ps := by rw [ht0]; exact hp0
  have hPsG : ∀ p ∈ Ps.1, Good (fun c => P c ∨ F c) p.2.1 :=
    (good_paramsK nps (htysQ t0 (List.mem_of_mem_head? ht0)).1 hp0).1
  have hΓ : GoodC (fun c => P c ∨ F c) (Ps.1.map (·.2.1)).reverse := fun A hA => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hA)
    exact hPsG p hp
  have hA2 := agree_withTys (lps := lps) (fun t ht => (hgT t ht).1) hgQ hA'
  unfold nestedCore nestedE
  simp only [Option.bind_eq_bind, recViewG_open]
  rw [hu', Option.bind_some, he', Option.bind_some, hb', Option.bind_some]
  -- the keys
  have hkeys := Ag.mapM (G := fun _ => True) et.aux fun p hp =>
    Ag.bind (trF_agree (Us := lps) hA2 hsa' hpa' n _ p.1 hΓ (hgA p hp).1)
      fun r _ => Ag.true (pure ({ key := r, name := p.2 } : Aux))
  -- the last guard: the heads are names of `P`, where the records agree
  have hheads : ∀ a ∈ aux, ∃ C us, (headArgs a.key).fst = .const C us ∧ (RBlock.find rec' C).isSome = true := by
    simp only [guard] at hg2
    split at hg2
    · next hall =>
      intro a ha
      have h1 := List.all_eq_true.mp hall a ha
      obtain ⟨C, us, hC, hP⟩ := hhx a ha
      rw [hC] at h1
      have h1' : (RBlock.find rec C).isSome = true := h1
      have h2 := congrArg Option.isSome (hind C hP)
      unfold indOf at h2
      simp only [Option.isSome_map] at h2
      exact ⟨C, us, hC, h2 ▸ h1'⟩
    · exact nomatch hg2
  -- the certificates: `certK` reads what `Agree` relates, and `indOf` at the keys' heads
  have hindQ : ∀ c, P c ∨ F c → indOf rec' c = indOf rec c := by
    rintro c (hc | hc)
    · exact hind c hc
    · rw [(hF c hc).2.2.2.2.2.2.2.1, (hF c hc).1.2.2.2.2.2.2.1]
  have hcertsAg := Ag.mapM (G := fun _ => True) et.aux fun p hp =>
    certK_agree hA2 hsa' hpa' hindQ (tys := tys) (lps := lps) (fun t ht c hc => (htysQ t ht).2 c hc) htqc n hΓ
      (trOfK ud₀ b₀ aux) b₀ ud₀.types.length (hgA p hp).1
  rw [hg1, Option.bind_some, hPs0, Option.bind_some]
  erw [(hkeys aux haux').1]
  simp only [Option.bind_some, guard]
  rw [if_pos (List.all_eq_true.mpr fun a ha => ?_)]
  · erw [(hcertsAg certs hcerts).1]
    rfl
  · obtain ⟨C, us, hC, h⟩ := hheads a ha
    rw [hC]
    exact h

/-- `nestedE`'s record does not depend on the fuel it succeeds at (`nestedE_eq`, SpecK/Sound.lean). -/
theorem nestedE_fuel {n n' : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {x y : UDecl × Translated × SBlock}
    (h : nestedCore (nestedE (fun _ => true) n E env rec lps nps tys recs) = some x)
    (h' : nestedCore (nestedE (fun _ => true) n' E env rec lps nps tys recs) = some y) : x = y := by
  unfold nestedCore at h h'
  cases h1 : nestedE (fun _ => true) n E env rec lps nps tys recs with
  | none => rw [h1] at h; cases h
  | some a =>
    cases h2 : nestedE (fun _ => true) n' E env rec lps nps tys recs with
    | none => rw [h2] at h'; cases h'
    | some b =>
      rw [h1] at h; rw [h2] at h'
      cases h; cases h'
      rw [nestedE_eq h1 h2]

theorem addNested_mono {tr : Translated} {b : SBlock} {nuser : Nat} {e f e' f' : VEnv} (hle : e ≤ f)
    (he : addNested tr b nuser e = some e') (hf : addNested tr b nuser f = some f') : e' ≤ f' := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec he
  obtain ⟨f₁, f₂, f₃, g1, g2, g3, rfl⟩ := Nested.addNested_spec hf
  exact foldl_addDefEq_mono _ (addFold_mono (addFold_mono (addFold_mono hle h1 g1) h2 g2) h3 g3)

theorem nested_new {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested tr b nuser env = some env₁) {x : Name} (hx : env.constants x = none)
    (hx' : env₁.constants x ≠ none) : x ∈ rbNames ({ b := b, nuser := nuser, tr := tr } : RBlock) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  rw [Nested.nIotaFold, foldl_addDefEq_constants] at hx'
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx'
  unfold Transfer.rbNames
  rw [if_neg (by simpa using haux)]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases (addFold_spec h3).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    exact .inr ⟨o, ho, hyx⟩
  rcases (addFold_spec h2).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact .inl (.inr ⟨c, ⟨t, ht, hct⟩, hyx⟩)
  rcases (addFold_spec h1).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact .inl (.inl ⟨t, ht, hyx⟩)
  · rw [hx] at h; cases h

/-- `Rel.stepB` for a step that adds no record. -/
theorem Rel.stepB0 {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {zenv' env' : VEnv}
    (hR : Rel zN zE zenv zrec E env rec) (hcg : CG zN zE zenv zrec) (hcg' : CG zN (zE ++ [k]) zenv' zrec)
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hzs : Step base zE zenv zrec (zE ++ [k]) zenv' zrec) (hs : Step base E env rec (E ++ [k]) env' rec)
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none)
    (hle : zenv' ≤ env') : Rel zN (zE ++ [k]) zenv' zrec (E ++ [k]) env' rec := by
  have h := Rel.stepB (l := []) hbase hR hcg (by rw [List.append_nil]; exact hcg') hzI hzJ hI hJ
    (by rw [List.append_nil]; exact hzs) (by rw [List.append_nil]; exact hs) (fun _ h => nomatch h) hnew hle
  rwa [List.append_nil, List.append_nil] at h

/-- The data a definition-like step translates agrees on both sides: `Rel.agree`, `trF_agree`, then `TrK`'s
functionality through `trF_trK_eq`. -/
theorem Rel.tr_eq {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env : VEnv} {rec : List RBlock} (hR : Rel zN zE zenv zrec E env rec) (hcg : CG zN zE zenv zrec)
    {n : Nat} {Us : List Name} {e : Expr} {x x' : VExpr} (hg : Good (PAt zN zE zenv) e)
    (hz : trClosed n zE (recView zE zrec) zenv zrec Us e = some x)
    (hp : TrK (defValOf E) (recView E rec) env rec Us Us.length [] [] e x') (hN : NoNewRoots env) : x = x' :=
  trF_trK_eq hp ((trF_agree (hR.agree hcg hN) (fun S hS => hR.same.siteAll S hS) (fun S hS => hR.same.piSite S hS) n [] e (fun _ h => nomatch h) hg
    x hz).1)

def lastStr : Name → String
  | .str _ s => s
  | _ => ""

theorem appendIdx_last (b : Name) (i : Nat) : '_' ∈ (lastStr (appendIdx b i)).toList := by
  unfold appendIdx
  split <;> simp [lastStr, String.toList_append]

/-! ### The auxiliary names an entry declares are the names its step gains -/

theorem auxName_underscore {x : Name} (h : AuxName x) : (lastStr x).toList.contains '_' = true := by
  obtain ⟨J, i, rfl⟩ := h
  exact List.elem_eq_true_of_mem (appendIdx_last _ i)

theorem not_auxName_rec (p : Name) : ¬ AuxName (.str p "rec") := fun h => by
  have := auxName_underscore h
  revert this
  show ("rec".toList.contains '_' = true) → False
  decide

theorem appendCore_rec (n : Name) : n.appendCore `rec = .str n "rec" := rfl

theorem neNames_noAux : ∀ x ∈ neNames, ¬ AuxName x := by
  intro x hx ha
  have h := auxName_underscore ha
  simp only [neNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> revert h <;> decide

theorem quot_noAux : ∀ x ∈ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind], ¬ AuxName x := by
  intro x hx ha
  have h := auxName_underscore ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem declDefName_mem {d : Declaration} {y : Name} (h : declDefName d = some y) : y ∈ d.getNames := by
  cases d <;> simp only [declDefName, reduceCtorEq, Option.some.injEq] at h <;>
    simp [Declaration.getNames, h]

/-- The names a step gains: its records' names, or its definition's name. -/
def gainOf (k : KDecl) (rs : List RBlock) (x : Name) : Prop :=
  (∃ r ∈ rs, x ∈ rbNames r) ∨ declDefName k.decl = some x

theorem coreRecPinB_name {tr : List Name → Expr → Option VExpr} {base : VEnv} {lps : List Name} {nps : Nat}
    {t : InductiveType} {u : Bool} {recs : List KRec}
    (h : coreRecPinB tr base (.inductDecl lps nps [t] u) recs = true) : ∀ r ∈ recs, r.name = .str t.name "rec" := by
  intro r hr
  match recs, h with
  | [], _ => cases hr
  | r0 :: r1 :: rs, h =>
    revert h
    unfold coreRecPinB
    cases hb : base.constants (.str t.name "rec") <;> cases hc : coreRecRule t.name <;> simp [hb, hc]
  | [r0], h =>
    simp only [List.mem_singleton] at hr
    subst hr
    revert h
    unfold coreRecPinB
    cases hb : base.constants (.str t.name "rec") with
    | none => simp [hb]
    | some ci =>
      cases hc : coreRecRule t.name with
      | none => simp [hb, hc]
      | some p =>
        obtain ⟨cn, nf, rhsV⟩ := p
        simp only [hb, hc, Bool.and_eq_true, beq_iff_eq]
        intro h
        exact h.1.1.1

/-- A core entry declares no auxiliary name: its names are `base` constants (`CoreMatches`, `coreRecPinB`) or the
quotient's and recursors' names, and `base` holds none (`HBase`). -/
theorem core_noAux {base : VEnv} (hbase : HBase base) {k : KDecl} {tr : List Name → Expr → Option VExpr}
    {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    (hcm : CoreMatches look kv env rec base k.decl) (hpin : coreRecPinB tr base k.decl k.recs = true) :
    ∀ x ∈ kNames k, ¬ AuxName x := by
  obtain ⟨d, recs⟩ := k
  intro x hx ha
  have hb : ∀ c ∈ declConsts d, c.1 ≠ x := by
    intro c hc he
    rcases hcm with ⟨h, -⟩ | ⟨-, hcs, -⟩
    · subst h; cases hc
    obtain ⟨ci, h1, -⟩ := hcs c hc
    rw [he, hbase.2 x ha] at h1; cases h1
  simp only [kNames, List.mem_append, List.mem_map] at hx
  dsimp only at hpin hcm
  cases d with
  | quotDecl =>
    have hr : recs = [] := by simpa [coreRecPinB] using hpin
    subst hr
    rcases hx with hx | ⟨r, hr, -⟩
    · exact quot_noAux x hx ha
    · cases hr
  | axiomDecl v =>
    have hr : recs = [] := by simpa [coreRecPinB] using hpin
    subst hr
    rcases hx with hx | ⟨r, hr, -⟩
    · simp only [Declaration.getNames, List.mem_singleton] at hx
      exact hb _ (List.mem_singleton_self _) hx.symm
    · cases hr
  | inductDecl lps nps tys u =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    obtain ⟨-, t, rfl, -⟩ := hm
    rcases hx with hx | ⟨r, hr, rfl⟩
    · simp only [Declaration.getNames, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨c, hc, rfl⟩
      · exact hb (t.name, lps, t.type) (by
          simp only [declConsts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact List.mem_cons.mpr (Or.inl rfl)) rfl
      · exact not_auxName_rec _ ha
      · exact hb (c.name, lps, c.type) (by
          simp only [declConsts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))) rfl
    · rw [coreRecPinB_name hpin r hr] at ha
      exact not_auxName_rec _ ha
  | defnDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | thmDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | opaqueDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | mutualDefnDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm

theorem flatMap_ctors_names (ts : List SType) :
    (ts.flatMap (·.ctors)).map (·.name) = (ts.map fun t => t.ctors.map (·.name)).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatten_cons]

theorem flatMap_ctors_names' (ts : List InductiveType) :
    (ts.flatMap (·.ctors)).map (·.name) = (ts.map fun t => t.ctors.map (·.name)).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatten_cons]

/-- Under `AuxName`, an inductive entry's names are its record's: the types, the constructors, and the recursors
the pin names (`R`). -/
theorem kNames_ind {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ts : List SType}
    {R : List Name} (hnm : ts.map (·.name) = tys.map (·.name))
    (hcn : ts.map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)))
    {x : Name} (ha : AuxName x) (hR : x ∈ recs.map (·.name) ↔ x ∈ R) :
    x ∈ kNames ⟨.inductDecl lps nps tys false, recs⟩ ↔
      x ∈ ts.map (·.name) ++ (ts.flatMap (·.ctors)).map (·.name) ++ R := by
  rw [flatMap_ctors_names, hnm, hcn]
  simp only [kNames, List.mem_append, ← hR]
  simp only [Declaration.getNames, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_flatten]
  constructor
  · rintro (⟨t, ht, rfl | rfl | hc⟩ | h)
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact absurd ha (not_auxName_rec _)
    · exact Or.inl (Or.inr ⟨_, ⟨t, ht, rfl⟩, List.mem_map.mpr hc⟩)
    · exact Or.inr h
  · rintro ((⟨t, ht, rfl⟩ | ⟨l, ⟨t, ht, rfl⟩, hc⟩) | h)
    · exact Or.inl ⟨t, ht, Or.inl rfl⟩
    · exact Or.inl ⟨t, ht, Or.inr (Or.inr (List.mem_map.mp hc))⟩
    · exact Or.inr h

theorem recPinG_names {tr : List Name → Expr → Option VExpr} {b : SBlock} {recs : List KRec} {uv : Nat}
    {f : VExpr → VExpr} (h : recPinG tr b recs uv f = true) : ∀ r ∈ recs, ∃ d, r.name = b.recName d := by
  intro r hr
  unfold recPinG at h
  simp only [Bool.and_eq_true] at h
  have h2 := (List.all_eq_true.mp h.2) r hr
  revert h2
  cases hf : (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
  | none => simp
  | some d => intro _; exact ⟨d, by simpa using List.find?_some hf⟩

theorem plainPin_names {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {b : SBlock} (h : plainPin (fun _ => true) n E env rec lps nps tys recs b = true) :
    ∀ r ∈ recs, ∃ d, r.name = b.recName d := by
  unfold plainPin recPinB at h
  split at h <;> exact recPinG_names h

theorem nestedPin_names {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {tr : Translated} {b : SBlock} {nuser : Nat}
    (h : nestedPin (fun _ => true) n E env rec lps nps tys recs tr b nuser = true) (x : Name) :
    x ∈ recs.map (·.name) ↔ x ∈ (nestedRecs tr b nuser).map (·.name) := by
  unfold nestedPin nestedPinB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hs⟩, hk⟩ := h
  simp only [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h2 := (List.all_eq_true.mp hk) r hr
    revert h2
    cases hf : (List.range (nestedRecs tr b nuser).length).find?
        (fun d => ((nestedRecs tr b nuser)[d]?.map (·.name)) == some r.name) with
    | none => simp
    | some d =>
      intro _
      have hd := List.find?_some hf
      cases ho : (nestedRecs tr b nuser)[d]? with
      | none => simp [ho] at hd
      | some o =>
        rw [ho] at hd
        simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hd
        exact ⟨o, List.mem_of_getElem? ho, hd⟩
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hs) o ho)
    exact ⟨r, hr, by simpa using he⟩

theorem kgain_plain {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {b : SBlock}
    (hb : buildE (fun _ => true) n E env rec lps nps tys = some b) (hpin : plainPin (fun _ => true) n E env rec lps nps tys recs b = true)
    {x : Name} (ha : AuxName x) :
    x ∈ kNames ⟨.inductDecl lps nps tys false, recs⟩ ↔
      gainOf ⟨.inductDecl lps nps tys false, recs⟩ [RBlock.plain b] x := by
  have hrec : ∀ d, x ≠ b.recName d := fun d h => not_auxName_rec _ (h ▸ ha)
  rw [kNames_ind (ts := b.types) (R := []) (buildK_names hb) (buildK_ctorNames hb) ha]
  · simp only [gainOf, List.mem_singleton, exists_eq_left, declDefName, reduceCtorEq, or_false, rbNames,
      RBlock.plain, List.mem_append, List.take_length, SBlock.ntypes]
    simp only [List.isEmpty_nil, ite_true, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨d, -, rfl⟩)
      · exact h
      · exact absurd rfl (hrec d)
  · simp only [List.mem_map, List.not_mem_nil, iff_false]
    rintro ⟨r, hr, rfl⟩
    obtain ⟨d, hd⟩ := plainPin_names hpin r hr
    exact hrec d hd

theorem kgain_nested {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam}
    (hne : nestedE (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams)) (haux : tr.aux ≠ [])
    (hnm : (b.types.take ud.types.length).map (·.name) = tys.map (·.name))
    (hpin : nestedPin (fun _ => true) n E env rec lps nps tys recs tr b ud.types.length = true) {x : Name} (ha : AuxName x) :
    x ∈ kNames ⟨.inductDecl lps nps tys false, recs⟩ ↔
      gainOf ⟨.inductDecl lps nps tys false, recs⟩ [{ b := b, nuser := ud.types.length, tr := tr }] x := by
  rw [kNames_ind (ts := b.types.take ud.types.length) (R := (nestedRecs tr b ud.types.length).map (·.name)) hnm
    (nestedE_ctorNames hne) ha (nestedPin_names hpin x)]
  have hne' : tr.aux.isEmpty = false := by cases h : tr.aux <;> simp_all
  simp only [gainOf, List.mem_singleton, exists_eq_left, declDefName, reduceCtorEq, or_false, rbNames, hne']
  simp

theorem kgain_def {k : KDecl} {x : Name} (h : gainOf k [] x) : x ∈ kNames k := by
  rcases h with ⟨r, hr, -⟩ | h
  · cases hr
  · exact List.mem_append_left _ (declDefName_mem h)


theorem CoreLike.declDefName {base : VEnv} {d : Declaration} (h : CoreLike base d) : declDefName d = none := by
  rcases h with h | ⟨v, h⟩ | ⟨_, _, _, h, -⟩ <;> rw [h] <;> rfl

theorem rs_nil {rec rs : List RBlock} (h : rec = rec ++ rs) : rs = [] :=
  (List.append_cancel_left ((List.append_nil rec).trans h)).symm

/-- What a step gains: a name is present after it iff it was present before or the step declares it. -/
theorem Step.gain_iff {base : VEnv} {E env rec E' env' rec'} (hs : Step base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {k : KDecl} {rs : List RBlock} (hE : E' = E ++ [k])
    (hR : rec' = rec ++ rs) (x : Name) : env'.constants x ≠ none ↔ env.constants x ≠ none ∨ gainOf k rs x := by
  have hJ' := hs.inv2 hI hJ
  constructor
  · intro hx'
    by_cases hx0 : env.constants x ≠ none
    · exact Or.inl hx0
    have hx : env.constants x = none := Classical.not_not.mp hx0
    right
    cases hs with
    | core => exact absurd hx hx'
    | defn hn hadd =>
      cases List.singleton_inj.mp (List.append_cancel_left hE)
      exact Or.inr (by rw [show declDefName _ = some _ from rfl, ← hn, addConst_new hadd hx hx'])
    | thm hn hadd he =>
      subst he
      rw [foldl_addDefEq_constants] at hx'
      cases List.singleton_inj.mp (List.append_cancel_left hE)
      exact Or.inr (by rw [show declDefName _ = some _ from rfl, ← hn, addConst_new hadd hx hx'])
    | opaq hn hadd =>
      cases List.singleton_inj.mp (List.append_cancel_left hE)
      exact Or.inr (by rw [show declDefName _ = some _ from rfl, ← hn, addConst_new hadd hx hx'])
    | plain _ hadd =>
      cases List.append_cancel_left hR
      exact Or.inl ⟨_, List.mem_singleton_self _,
        plain_new hadd hx (by rw [addEta_constants]; rwa [plainEnvK_constants] at hx')⟩
    | nested haux _ _ _ hadd =>
      cases List.append_cancel_left hR
      exact Or.inl ⟨_, List.mem_singleton_self _, nested_new haux hadd hx (by rwa [addCertified_constants] at hx')⟩
  · rintro (hx | (⟨r, hr, hx⟩ | hd))
    · exact present_of_le hs.le hx
    · exact (hJ'.names r (by rw [hR]; exact List.mem_append_right _ hr) x hx).1
    · exact (hJ'.defs k (by rw [hE]; exact List.mem_append_right _ (List.mem_singleton_self _)) x hd).1

/-- An auxiliary name a step gains is fresh before it (`Nonempty`'s core record holds no auxiliary name). -/
theorem Step.gain_fresh {base : VEnv} {E env rec E' env' rec'} (hs : Step base E env rec E' env' rec')
    {k : KDecl} {rs : List RBlock} (hE : E' = E ++ [k]) (hR : rec' = rec ++ rs) {x : Name} (ha : AuxName x)
    (hg : gainOf k rs x) : env.constants x = none := by
  cases hs with
  | core hc =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    rw [coreRecK_eq] at hR
    rcases hg with ⟨r, hr, hx⟩ | hd
    · split at hR
      · obtain rfl := (List.append_cancel_left hR).symm
        obtain rfl := List.mem_singleton.mp hr
        exact absurd ha (neNames_noAux x (by rw [← rbNames_neR]; exact hx))
      · cases rs_nil hR; cases hr
    · rw [hc.declDefName] at hd; cases hd
  | defn hn hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases rs_nil hR
    rcases hg with ⟨r, hr, -⟩ | hd
    · cases hr
    · cases hd; rw [← hn]; exact addConst_fresh hadd
  | thm hn hadd _ =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases rs_nil hR
    rcases hg with ⟨r, hr, -⟩ | hd
    · cases hr
    · cases hd; rw [← hn]; exact addConst_fresh hadd
  | opaq hn hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases rs_nil hR
    rcases hg with ⟨r, hr, -⟩ | hd
    · cases hr
    · cases hd; rw [← hn]; exact addConst_fresh hadd
  | plain _ hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases List.append_cancel_left hR
    rcases hg with ⟨r, hr, hx⟩ | hd
    · obtain rfl := List.mem_singleton.mp hr; exact RFresh.rbNames (plain_fresh hadd) x hx
    · cases hd
  | nested haux _ _ _ hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases List.append_cancel_left hR
    rcases hg with ⟨r, hr, hx⟩ | hd
    · obtain rfl := List.mem_singleton.mp hr; exact RFresh.rbNames (nested_fresh haux hadd) x hx
    · cases hd

theorem AuxNoRepeat.snoc {E : List KDecl} {k : KDecl} (h : AuxNoRepeat E)
    (hk : ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k') : AuxNoRepeat (E ++ [k]) := by
  intro E₁ k₁ E₂ he x hx ha k' hk'
  rcases List.eq_nil_or_concat E₂ with rfl | ⟨L, b, rfl⟩
  · obtain ⟨rfl, hk1⟩ := List.append_inj' he rfl
    cases List.singleton_inj.mp hk1
    exact hk x hx ha k' hk'
  · have he' : E ++ [k] = (E₁ ++ k₁ :: L) ++ [b] := by rw [he]; simp
    obtain ⟨hE, -⟩ := List.append_inj' he' rfl
    exact h E₁ k₁ L hE x hx ha k' hk'

/-- The no-repeat invariant across one admitted step: the entry's auxiliary names are what the step gains. -/
theorem auxNR_step {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {env' : VEnv}
    {rec' rs : List RBlock} (hs : Step base E env rec (E ++ [k]) env' rec') (hI : Inv base E env rec)
    (hJ : Inv2 base E env rec) (hR : rec' = rec ++ rs) (hk : ∀ x ∈ kNames k, AuxName x → gainOf k rs x)
    (ih : AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env.constants x ≠ none) :
    AuxNoRepeat (E ++ [k]) ∧ ∀ k' ∈ E ++ [k], ∀ x ∈ kNames k', AuxName x → env'.constants x ≠ none := by
  refine ⟨ih.1.snoc fun x hx ha k' hk' hx' => ?_, fun k' hk' x hx ha => ?_⟩
  · exact ih.2 k' hk' x hx' ha (hs.gain_fresh rfl hR ha (hk x hx ha))
  · rcases List.mem_append.mp hk' with hk' | hk'
    · exact present_of_le hs.le (ih.2 k' hk' x hx ha)
    · obtain rfl := List.mem_singleton.mp hk'
      exact (hs.gain_iff hI hJ rfl hR x).mpr (Or.inr (hk x hx ha))

/-- A core entry's gained auxiliary names are its own (it gains none: `Nonempty`'s record holds no auxiliary
name, and a core entry declares no definition). -/
theorem kgain_core {k : KDecl} {x : Name} (ha : AuxName x) (hg : gainOf k (coreRecK k.decl []) x) : x ∈ kNames k := by
  rcases hg with ⟨r, hr, hx⟩ | hd
  · unfold coreRecK at hr; split at hr
    · obtain rfl := List.mem_singleton.mp (by simpa using hr)
      exact absurd ha (neNames_noAux x (by rw [← rbNames_neR]; exact hx))
    · cases hr
  · exact kgain_def (.inr hd)

theorem kNames_def {d : Declaration} {y x : Name} (hd : declDefName d = some y) (hn : d.getNames = [y])
    (hx : x ∈ kNames ⟨d, []⟩) : gainOf ⟨d, []⟩ [] x := by
  simp only [kNames, hn, List.map_nil, List.append_nil, List.mem_singleton] at hx
  subst hx
  exact Or.inr hd

theorem auxNR_grow {E : List KDecl} {env env' : VEnv}
    (h : AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env.constants x ≠ none) (hle : env ≤ env') :
    AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env'.constants x ≠ none :=
  ⟨h.1, fun k hk x hx ha => present_of_le hle (h.2 k hk x hx ha)⟩

theorem AdmitsK.auxNR {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK base E env rec) :
    AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env.constants x ≠ none := by
  induction hA with
  | base => exact ⟨fun E₁ k E₂ h => absurd h (by simp), fun k hk => by cases hk⟩
  | @core E env rec k n hprev hcm hpin hlog hne ih =>
    have hst := AdmitsK.steps hbase hprev
    have hs : Step base E env rec (E ++ [k]) env (coreRecK k.decl rec) :=
      .core (CoreMatches.coreLike hcm) (coreLogK_neOk hst.inv.le hlog hne)
    rw [coreRecK_eq] at hs
    split at hs
    · exact auxNR_step hs hst.inv hst.inv2 rfl
        (fun x hx ha => absurd ha (core_noAux hbase hcm hpin x hx)) ih
    · exact auxNR_step hs hst.inv hst.inv2 (List.append_nil rec).symm
        (fun x hx ha => absurd ha (core_noAux hbase hcm hpin x hx)) ih
  | @defn E envP env env' envQ rec dv ci hprev _ himg _ hadd _ hpre _ heq ih =>
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_step (.defn himg.1 hadd) hS.inv hS.inv2
      (List.append_nil rec).symm (fun x hx _ => kNames_def rfl rfl hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (litsEq_grow heq).1
  | @thm E envP env env' envQ rec tv ci hprev himg _ hadd _ hpre _ heq ih =>
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_step (Step.thm (dfs := [ci.toDefEq]) himg.1 hadd rfl) hS.inv
      hS.inv2 (List.append_nil rec).symm (fun x hx _ => kNames_def rfl rfl hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (litsEq_grow heq).1
  | @opaq E envP env env' envQ rec ov ci hprev _ himg _ hadd _ hpre _ heq ih =>
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_step (.opaq himg.1 hadd) hS.inv hS.inv2
      (List.append_nil rec).symm (fun x hx _ => kNames_def rfl rfl hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (litsEq_grow heq).1
  | @plain E envP env env' envπ envQ rec lps nps tys recs n b hprev hb _ _ hadd hpin _ _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_grow (auxNR_step (.plain (buildK_names hb) hadd) hS.inv hS.inv2 rfl
      (fun x hx ha => (kgain_plain hb hpin ha).mp hx) (auxNR_grow ih (litsPre_grow hpre).1)) (piEnvK_grow hpi).1)
      (litsEq_grow heq).1
  | @nested E envP env env' envπ envQ rec lps nps tys recs n ud b tr fams hprev hne haux _ hnwf hadd himg _ _ hpin _ _
      hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have hnm := nested_names hne
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_grow (auxNR_step (.nested haux (nestedE_auxHeads hne) hnm (nested_nuser_le hne hnwf himg)
      hadd) hS.inv hS.inv2 rfl
      (fun x hx ha => (kgain_nested hne haux hnm hpin ha).mp hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (piEnvK_grow hpi).1) (litsEq_grow heq).1
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

/-- An admitted step's gained auxiliary names are its entry's (`kgain_*` read backward). -/
def AuxPres (zenv env : VEnv) : Prop := ∀ x, AuxName x → (env.constants x ≠ none ↔ zenv.constants x ≠ none)

theorem AuxPres.grow {zenv env env' : VEnv} (h : AuxPres zenv env) (hg : LitGrow env env') : AuxPres zenv env' :=
  fun x hx => by
    rw [← h x hx]
    refine ⟨fun h' hn => ?_, present_of_le hg.1⟩
    have := hg.2 x h' hn
    rw [auxName_not_standIn hx] at this; cases this

theorem Rel.grow {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env env' : VEnv} {rec : List RBlock} (hR : Rel zN zE zenv zrec E env rec) (h : env ≤ env') :
    Rel zN zE zenv zrec E env' rec :=
  ⟨hR.same, hR.le.trans h, hR.core, hR.nat, hR.facts⟩

theorem crGrow {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env env' : VEnv} {rec : List RBlock}
    (h : Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env)) (hg : LitGrow env env') :
    Rel zN zE zenv zrec E env' rec ∧ (AuxCover zE E → AuxPres zenv env') :=
  ⟨h.1.grow hg.1, fun hc => (h.2 hc).grow hg⟩

theorem auxPres_skip {zenv env env' : VEnv} {G : Name → Prop} (h : AuxPres zenv env)
    (he : ∀ x, env'.constants x ≠ none ↔ env.constants x ≠ none ∨ G x) (hG : ∀ x, AuxName x → G x → False) :
    AuxPres zenv env' := fun x hx => by
  rw [he x, ← h x hx]
  exact ⟨fun h' => h'.resolve_right (hG x hx), Or.inl⟩

theorem auxPres_both {zenv env zenv' env' : VEnv} {G : Name → Prop} (h : AuxPres zenv env)
    (he : ∀ x, env'.constants x ≠ none ↔ env.constants x ≠ none ∨ G x)
    (hz : ∀ x, zenv'.constants x ≠ none ↔ zenv.constants x ≠ none ∨ G x) : AuxPres zenv' env' := fun x hx => by
  rw [he x, hz x, h x hx]

/-- A step only the prefix takes gains no auxiliary name: an entry declaring one is a closure entry (the cover),
and the closure is a sublist of the prefix before the entry, which the no-repeat rule excludes. -/
theorem cr_skip {base : VEnv} {P Q : Prop} {zE E : List KDecl} {k : KDecl} {zenv env env' : VEnv}
    {rec rec' rs : List RBlock} (ih : P ∧ (AuxCover zE E → AuxPres zenv env)) (hq : P → Q)
    (hs : Step base E env rec (E ++ [k]) env' rec') (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hR : rec' = rec ++ rs) (hsub : zE.Sublist E) (hnr : AuxNoRepeat (E ++ [k]))
    (hkg : ∀ x, AuxName x → gainOf k rs x → x ∈ kNames k) :
    Q ∧ (AuxCover zE (E ++ [k]) → AuxPres zenv env') := by
  refine ⟨hq ih.1, fun hc => ?_⟩
  refine auxPres_skip (ih.2 fun k' hk' ha => hc k' (List.mem_append_left _ hk') ha) (hs.gain_iff hI hJ rfl hR)
    fun x ha hg => ?_
  have hx := hkg x ha hg
  have hkz := hc k (List.mem_append_right _ (List.mem_singleton_self _)) ⟨x, hx, ha⟩
  exact hnr.last x hx ha k (hsub.subset hkz) hx

/-- A step both take gains the same names on both sides. -/
theorem cr_both {base : VEnv} {zE E : List KDecl} {k : KDecl} {zenv env zenv' env' : VEnv}
    {zrec rec zrec' rec' rs : List RBlock} (ihP : AuxCover zE E → AuxPres zenv env) (hnr : AuxNoRepeat (E ++ [k]))
    (hs : Step base E env rec (E ++ [k]) env' rec') (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hR : rec' = rec ++ rs) (hzs : Step base zE zenv zrec (zE ++ [k]) zenv' zrec') (hzI : Inv base zE zenv zrec)
    (hzJ : Inv2 base zE zenv zrec) (hzR : zrec' = zrec ++ rs) :
    AuxCover (zE ++ [k]) (E ++ [k]) → AuxPres zenv' env' := fun hc =>
  auxPres_both (ihP (hc.pop hnr.last)) (hs.gain_iff hI hJ rfl hR) (hzs.gain_iff hzI hzJ rfl hzR)

theorem auxPres_isSome {zenv env : VEnv} (h : AuxPres zenv env) :
    ∀ x, AuxName x → (env.constants x).isSome = (zenv.constants x).isSome := fun x hx => by
  have := h x hx
  cases h1 : env.constants x <;> cases h2 : zenv.constants x <;> simp_all

/-- An admitted log repeats no auxiliary name. A non-core entry's names are fresh at its step
(`addConst`, `SBlock.add`, `addNested` fail on a present name) and every earlier entry's names are present
(`Inv.ent`, `Inv2.defs`, the records' names); a core entry's names are `base` constants (`CoreMatches`, Defs.lean
1084-1091) and `base` holds no auxiliary name (`HBase`'s second part, `base_auxFree` at `Core.coreEnv`). -/
theorem AdmitsK.auxNoRepeat {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK base E env rec) : AuxNoRepeat E :=
  (AdmitsK.auxNR hbase hA).1

/-- Both chains, one `AdmitsK` and one closure, related at every closure state whose entries are a sublist of the
prefix's. -/
theorem chain_rel_nr {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (hA : AdmitsK base E env rec) : AuxNoRepeat E → NoNewRoots env →
    ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E → (NestedIn zrec → AuxCover zE E) →
      Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) := by
  induction hA with
  | base =>
    intro hnr hN zE zenv zrec hz hsub hax
    obtain rfl := List.sublist_nil.mp hsub
    obtain ⟨rfl, rfl⟩ := hz.nil
    exact ⟨⟨Same.refl _ _ _, .rfl, fun _ h => h, id, fun _ _ => rfl⟩, fun _ _ _ => Iff.rfl⟩
  | @core E env rec k n hprev hcm _ hlog hne ih =>
    intro hnr hN zE zenv zrec hz hsub hax
    have hI := (AdmitsK.steps hbase hprev).inv
    have hJ := (AdmitsK.steps hbase hprev).inv2
    have hs : Step base E env rec (E ++ [k]) env (rec ++ coreRecK k.decl []) := by
      rw [← coreRecK_split]; exact .core (CoreMatches.coreLike hcm) (coreLogK_neOk hI.le hlog hne)
    rw [coreRecK_split]
    have hNe := hN
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        rfl hsub hnr (fun x ha hg => kgain_core ha hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [k] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | @core _ _ zrec0 _ hz0 hc hzne _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by
        rw [coreRecK_split]; exact List.mem_append_left _ hr) hax)
      have hR := hR0.1
      have hzs : Step base zE' zenv zrec0 (zE' ++ [k]) zenv (zrec0 ++ coreRecK k.decl []) := by
        rw [← coreRecK_split]; exact .core hc hzne
      rw [coreRecK_split] at hcg' ⊢
      exact ⟨Rel.stepB hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ hzs hs (coreRecK_nil_plain _)
        (fun _ h1 h2 => absurd h1 h2) hR.le,
        cr_both hR0.2 hnr hs hI hJ rfl hzs hz0.steps.inv hz0.steps.inv2 rfl⟩
    | defn =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreMatches.not_def hcm).1 _ rfl).elim
    | thm =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreMatches.not_def hcm).2.1 _ rfl).elim
    | opaq =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreMatches.not_def hcm).2.2 _ rfl).elim
    | plain hz0 hb _ _ hadd _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (plain_core_absurd' hz0.steps.inv.le (CoreMatches.coreLike hcm) (buildK_names hb) hadd).elim
    | nested hz0 _ hauxz _ hnmz _ _ _ _ haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (nested_core_absurd' hz0.steps.inv.le (CoreMatches.coreLike hcm) hauxz hnmz haddz).elim
  | @defn E envP env env' envQ rec dv ci hprev _ himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E →
        (NestedIn zrec → AuxCover zE E) → Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow ?_ (litsEq_grow heq)
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step base E env rec (E ++ [⟨.defnDecl dv, []⟩]) (env'.addDefEq ci.toDefEq) rec := .defn himg.1 hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hN (hs.le.trans (litsEq_grow heq).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        (List.append_nil rec).symm hsub hnr (fun x _ hg => kgain_def hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.defnDecl dv, []⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreLike.not_def hc).1 _ rfl).elim
    | defn hz0 hn hu hty hval hgty hgval haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hci := vdefval_ext (hn.trans himg.1.symm) (hu.trans himg.2.1.symm)
        (hR.tr_eq hz0.cg hgty hty himg.2.2.1 hNe) (hR.tr_eq hz0.cg hgval hval himg.2.2.2 hNe)
      subst hci
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ (List.append_nil rec).symm
        (.defn hn haddz) hz0.steps.inv hz0.steps.inv2 (List.append_nil _).symm⟩
      exact Rel.stepB0 hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ (.defn hn haddz) hs
        (fun x hx hx' => by rw [addConst_new haddz hx hx']; exact addConst_fresh hadd)
        (addDefEq_mono (addConst_mono hR.le haddz hadd) _)
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @thm E envP env env' envQ rec tv ci hprev himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E →
        (NestedIn zrec → AuxCover zE E) → Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow ?_ (litsEq_grow heq)
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step base E env rec (E ++ [⟨.thmDecl tv, []⟩]) (env'.addDefEq ci.toDefEq) rec :=
      Step.thm (dfs := [ci.toDefEq]) himg.1 hadd rfl
    have hNe : NoNewRoots env := NoNewRoots.of_le hN (hs.le.trans (litsEq_grow heq).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        (List.append_nil rec).symm hsub hnr (fun x _ hg => kgain_def hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.thmDecl tv, []⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreLike.not_def hc).2.1 _ rfl).elim
    | thm hz0 hu hty hgty haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hci := vconstant_ext (hu.trans himg.2.1.symm) (hR.tr_eq hz0.cg hgty hty himg.2.2.1 hNe)
      subst hci
      rw [himg.1] at hadd
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ (List.append_nil rec).symm
        (Step.thm (dfs := []) rfl haddz rfl) hz0.steps.inv hz0.steps.inv2 (List.append_nil _).symm⟩
      exact Rel.stepB0 hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ
        (Step.thm (dfs := []) rfl haddz rfl) hs
        (fun x hx hx' => by rw [addConst_new haddz hx hx']; exact addConst_fresh hadd)
        ((addConst_mono hR.le haddz hadd).trans VEnv.addDefEq_le)
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @opaq E envP env env' envQ rec ov ci hprev _ himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E →
        (NestedIn zrec → AuxCover zE E) → Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow ?_ (litsEq_grow heq)
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step base E env rec (E ++ [⟨.opaqueDecl ov, []⟩]) env' rec := .opaq himg.1 hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hN (hs.le.trans (litsEq_grow heq).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        (List.append_nil rec).symm hsub hnr (fun x _ hg => kgain_def hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.opaqueDecl ov, []⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreLike.not_def hc).2.2 _ rfl).elim
    | opaq hz0 hu hty hgty haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hci := vconstant_ext (hu.trans himg.2.1.symm) (hR.tr_eq hz0.cg hgty hty himg.2.2.1 hNe)
      subst hci
      rw [himg.1] at hadd
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ (List.append_nil rec).symm
        (.opaq rfl haddz) hz0.steps.inv hz0.steps.inv2 (List.append_nil _).symm⟩
      exact Rel.stepB0 hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ
        (.opaq rfl haddz) hs
        (fun x hx hx' => by rw [addConst_new haddz hx hx']; exact addConst_fresh hadd)
        (addConst_mono hR.le haddz hadd)
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @plain E envP env env' envπ envQ rec lps nps tys recs n b hprev hb hnnp _ hadd hpin _ _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E →
        (NestedIn zrec → AuxCover zE E) → Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow (crGrow ?_ (piEnvK_grow hpi)) (litsEq_grow heq)
    have hNQ : NoNewRoots _ := NoNewRoots.of_le hN (litsEq_grow heq).1
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK tys b env')
        (rec ++ [RBlock.plain b]) := .plain (buildK_names hb) hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hNQ (hs.le.trans (piEnvK_grow hpi).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        rfl hsub hnr (fun x ha hg => (kgain_plain hb hpin ha).mpr hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.inductDecl lps nps tys false, recs⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (plain_core_absurd' hI.le hc (buildK_names hb) hadd).elim
    | plain hz0 hbz _ hgood haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have hzJ := hz0.steps.inv2
      obtain ⟨hA', hsa', hpa'⟩ := agree_extend_fresh hbase hzI hzJ hI hJ (hR.agree hz0.cg hNe)
        (fun S hS => hR.same.siteAll S hS) (fun S hS => hR.same.piSite S hS) (F := (· ∈ tys.map (·.name)))
        fun x hx => ⟨plain_tys_fresh haddz (buildK_names hbz) hx, plain_tys_fresh hadd (buildK_names hb) hx⟩
      have htq : QVFree tys := qvFree_of_names
        (NoNewRoots.of_le (NoNewRoots.of_le hNQ (piEnvK_grow hpi).1) (plainEnvK_le tys b env')) (buildK_names hb)
        fun x hx => let ⟨t, ht, he⟩ := List.mem_map.mp hx; he ▸ plain_present' hadd t ht
      have hbe := buildE_eq ((buildK_agree hA' hsa' hpa' hgood htq) _ hbz).1 hb
      subst hbe
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ rfl
        (.plain (buildK_names hbz) haddz) hz0.steps.inv hz0.steps.inv2 rfl⟩
      exact Rel.stepB hbase hR hz0.cg hcg' hzI hzJ hI hJ (.plain (buildK_names hbz) haddz) hs
        (fun r hr => by rw [List.mem_singleton.mp hr]; rfl)
        (fun x hx hx' => RFresh.rbNames (plain_fresh hadd) x
          (plain_new haddz hx (by rw [addEta_constants]; rwa [plainEnvK_constants] at hx')))
        (plainEnvK_mono _ _ (add_mono hR.le haddz hadd))
    | nested hz0 _ hauxz hnnz hnmz _ hgood _ _ haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have htys := fun t ht c hc => (hgood t ht).2 c hc
      have heq : notNested E nps tys = notNested zE' nps tys := by
        unfold notNested
        refine notNestedP_congr (fun c hc => ?_) htys
        rcases hc with hc | hc
        · exact hR.same.np c hc
        · rw [indParamsOf_fresh hI.ent (plain_tys_fresh hadd (buildK_names hb) hc),
            indParamsOf_fresh hzI.ent (nested_tys_fresh hauxz haddz hnmz hc)]
      rw [heq, hnnz] at hnnp
      cases hnnp
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @nested E envP env env' envπ envQ rec lps nps tys recs n ud b tr fams hprev hne haux hnn hnwf hadd himg _ _ hpin
      _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E →
        (NestedIn zrec → AuxCover zE E) → Rel zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow (crGrow ?_ (piEnvK_grow hpi)) (litsEq_grow heq)
    have hNQ : NoNewRoots _ := NoNewRoots.of_le hN (litsEq_grow heq).1
    have hI := hS.inv
    have hJ := hS.inv2
    have hnm := nested_names hne
    have hs : Step base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩])
        (addCertified tr b ud.types.length rec fams env') (rec ++ [{ b, nuser := ud.types.length, tr }]) :=
      .nested haux (nestedE_auxHeads hne) hnm (nested_nuser_le hne hnwf himg) hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hNQ (hs.le.trans (piEnvK_grow hpi).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        rfl hsub hnr (fun x ha hg => (kgain_nested hne haux hnm hpin ha).mpr hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.inductDecl lps nps tys false, recs⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (nested_core_absurd' hI.le hc haux hnm hadd).elim
    | plain hz0 hbz hnnz hgood haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have htys := fun t ht c hc => (hgood t ht).2 c hc
      have heq : notNested E nps tys = notNested zE' nps tys := by
        unfold notNested
        refine notNestedP_congr (fun c hc => ?_) htys
        rcases hc with hc | hc
        · exact hR.same.np c hc
        · rw [indParamsOf_fresh hI.ent (nested_tys_fresh haux hadd hnm hc),
            indParamsOf_fresh hzI.ent (plain_tys_fresh haddz (buildK_names hbz) hc)]
      rw [heq, hnnz] at hnn
      cases hnn
    | nested hz0 hnez hauxz _ hnmz hnuz hgood hiGz hrecz haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have hzJ := hz0.steps.inv2
      obtain ⟨hA', hsa', hpa'⟩ := agree_extend_fresh hbase hzI hzJ hI hJ (hR.agree hz0.cg hNe)
        (fun S hS => hR.same.siteAll S hS) (fun S hS => hR.same.piSite S hS) (F := (· ∈ tys.map (·.name)))
        fun x hx => ⟨nested_tys_fresh hauxz haddz hnmz hx, nested_tys_fresh haux hadd hnm hx⟩
      have hpres := auxPres_isSome (hR0.2 ((hax (NestedIn.snoc hauxz)).pop hnr.last))
      obtain ⟨hcore, -⟩ := nestedE_agree hA' hsa' hpa' (Rel.indOf_agree hR hz0.cg hzI hI
          fun x hx => ⟨nested_tys_fresh hauxz haddz hnmz hx, nested_tys_fresh haux hadd hnm hx⟩)
        (Rel.indKOf_agree hR hzI hI
          fun x hx => ⟨nested_tys_fresh hauxz haddz hnmz hx, nested_tys_fresh haux hadd hnm hx⟩) hiGz hpres
        (fun x _ hzx hx => ⟨readersNone_fresh hbase hzI hzJ hzx, readersNone_fresh hbase hI hJ hx⟩)
        (fun x hx => by
          rw [hnez] at hx; cases hx
          exact fun a ha => let ⟨C, us, h1, h2⟩ := hrecz a ha; ⟨C, us, h1, .inl h2⟩) hgood
        (qvFree_of_names (NoNewRoots.of_le hNQ (piEnvK_grow hpi).1) hnm
          fun x hx => let ⟨t, ht, he⟩ := List.mem_map.mp hx; he ▸ nested_present hadd rec fams t ht)
        (qvFreeC_of_present (NoNewRoots.of_le hNQ (piEnvK_grow hpi).1) fun t ht c hc => by
          have hm : c.name ∈ ((b.types.take ud.types.length).flatMap (·.ctors)).map (·.name) := by
            rw [flatMap_ctors_names, nestedE_ctorNames hne, ← flatMap_ctors_names']
            exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨t, ht, hc⟩)
          obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
          exact he ▸ nested_ctor_present hadd rec fams c' hc') _
        (by rw [hnez]; rfl)
      have he := nestedE_fuel hcore (by rw [hne]; rfl)
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ rfl
        (.nested (fams := []) hauxz (nestedE_auxHeads hnez) hnmz hnuz haddz) hz0.steps.inv hz0.steps.inv2 rfl⟩
      exact Rel.stepN hbase hR hz0.cg hcg' hzI hzJ hI hJ
        (.nested (fams := []) hauxz (nestedE_auxHeads hnez) hnmz hnuz haddz) hs haux hrecz
        (fun x hx hx' => RFresh.rbNames (nested_fresh haux hadd) x
          (nested_new hauxz haddz hx (by rwa [addCertified_nil] at hx')))
        (by rw [addCertified_nil]; exact (addNested_mono hR.le haddz hadd).trans addCertified_le)
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

theorem chain_rel {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (hA : AdmitsK base E env rec) (hN : NoNewRoots env) :
    ∀ {zE zenv zrec}, ZSteps base zN zE zenv zrec → zE.Sublist E → (NestedIn zrec → AuxCover zE E) →
      Rel zN zE zenv zrec E env rec :=
  fun hz hsub hax => (chain_rel_nr hbase hA (AdmitsK.auxNoRepeat hbase hA) hN hz hsub hax).1

/-- Equal presence of the auxiliary names: an auxiliary name present in the prefix was
declared by an entry of `E` (none is in `base`), the cover puts that entry in the closure, and the closure's step
declares the same names. -/
theorem aux_presence {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hA : AdmitsK base E env rec)
    (hz : ZSteps base zN zE zenv zrec) (hsub : zE.Sublist E) (hcov : AuxCover zE E) (hle : zenv ≤ env)
    (hN : NoNewRoots env) : ∀ x, AuxName x → (env.constants x).isSome = (zenv.constants x).isSome :=
  auxPres_isSome ((chain_rel_nr hbase hA (AdmitsK.auxNoRepeat hbase hA) hN hz hsub (fun _ => hcov)).2 hcov)


/-! ## The link: one Bool over the printed closure data whose truth gives `ZSteps`

`linkB` runs the closure's own stages with Spec_K's functions (`trClosed`, `buildE`, `notNested`, `addConst`,
`SBlock.add`, `addEta`) at each stage's own environment and records, so each `ZSteps` premise is a value the run
computed. Closedness (`CG`) is checked at each stage only at the names that enter `PAt` there (the step's own names
and the core names); `CG.step` carries it at the others by `Step.same`. -/

#check @List.contains_iff_mem
#check @List.elem_iff
#check @List.all_eq_true
#check @List.any_eq_true
#check @Option.isSome_iff_ne_none
#check @Option.ne_none_iff_isSome

/-- `Good` as a Bool over a Bool predicate. -/
def goodF (p : Name → Bool) : Expr → Bool
  | .const c _ => p c
  | .app f a => goodF p f && goodF p a
  | .lam _ t b _ => goodF p t && goodF p b
  | .forallE _ t b _ => goodF p t && goodF p b
  | .letE _ t v b _ => goodF p t && goodF p v && goodF p b
  | .mdata _ e => goodF p e
  | .proj S _ e => p S && goodF p e
  | .lit (.natVal _) => p ``Nat && p ``Nat.zero && p ``Nat.succ
  | .lit (.strVal _) => p ``Nat && p ``Nat.zero && p ``Nat.succ && p ``String && p ``Char && p ``List.nil &&
      p ``List.cons && p ``String.ofList && p ``Char.ofNat
  | _ => true

theorem goodF_sound {p : Name → Bool} {P : Name → Prop} (hp : ∀ c, p c = true → P c) :
    ∀ {e : Expr}, goodF p e = true → Good P e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, h => hp _ h
  | .app f a, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1, goodF_sound hp h.2⟩
  | .lam _ t b _, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1, goodF_sound hp h.2⟩
  | .forallE _ t b _, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1, goodF_sound hp h.2⟩
  | .letE _ t v b _, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1.1, goodF_sound hp h.1.2, goodF_sound hp h.2⟩
  | .mdata _ e, h => goodF_sound hp (e := e) h
  | .proj _ _ e, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨hp _ h.1, goodF_sound hp h.2⟩
  | .lit (.natVal _), h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨hp _ h.1.1, hp _ h.1.2, hp _ h.2⟩
  | .lit (.strVal _), h => by
    simp only [goodF, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    exact ⟨hp _ h1, hp _ h2, hp _ h3, hp _ h4, hp _ h5, hp _ h6, hp _ h7, hp _ h8, hp _ h9⟩

/-- `c`'s core declaration, if it reads one, is taken in `E`. -/
def coreClosedB (E : List KDecl) (c : Name) : Bool :=
  match coreDep c with
  | some m => hasCoreDecl E m
  | none => true

theorem coreClosedB_sound {E : List KDecl} {c : Name} (h : coreClosedB E c = true) :
    ∀ m, coreDep c = some m → hasCoreDecl E m = true := by
  intro m hm
  unfold coreClosedB at h
  rw [hm] at h
  exact h

theorem coreClosedB_of {E : List KDecl} {c : Name} (h : ∀ m, coreDep c = some m → hasCoreDecl E m = true) :
    coreClosedB E c = true := by
  unfold coreClosedB
  split
  · next m hm => exact h m hm
  · rfl

/-- `PAt` as a Bool, at the printed names `zNs`. -/
def PAtB (zNs : List Name) (E : List KDecl) (env : VEnv) (c : Name) : Bool :=
  zNs.contains c && (env.constants c).isSome && coreClosedB E c && (typeDeps c).all (hasCoreDecl E)

theorem PAtB_sound {zNs : List Name} {E : List KDecl} {env : VEnv} {c : Name} (h : PAtB zNs E env c = true) :
    PAt (fun c => c ∈ zNs) E env c := by
  unfold PAtB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨List.contains_iff_mem.mp h.1.1.1, Option.isSome_iff_ne_none.mp h.1.1.2, coreClosedB_sound h.1.2,
    List.all_eq_true.mp h.2⟩

theorem PAtB_of {zNs : List Name} {E : List KDecl} {env : VEnv} {c : Name} (h : PAt (fun c => c ∈ zNs) E env c) :
    PAtB zNs E env c = true := by
  unfold PAtB
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨List.contains_iff_mem.mpr h.1, Option.isSome_iff_ne_none.mpr h.2.1⟩, coreClosedB_of h.2.2.1⟩,
    List.all_eq_true.mpr h.2.2.2⟩

/-- `ClosedAt`'s four fields at one name. -/
structure ClosedOne (P : Name → Prop) (look : Name → Option (List Name × Expr)) (kv : RecView)
    (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat)) (c : Name) : Prop where
  look : ∀ p, look c = some p → Good P p.2
  iota : ∀ I, kv.iota c = some I → ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2
  type : ∀ p, typeOf c = some p → Good P p.2
  site : ∀ r, site c = some r → P r.1

theorem ClosedAt.of_one {P : Name → Prop} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {site : Name → Option (Name × Nat × Nat)}
    (h : ∀ c, P c → ClosedOne P look kv typeOf site c) : ClosedAt P look kv typeOf site :=
  ⟨fun c hc => (h c hc).look, fun c hc => (h c hc).iota, fun c hc => (h c hc).type, fun c hc => (h c hc).site⟩

/-- The four readers at `c` return only terms over `p`. -/
def oneB (p : Name → Bool) (E : List KDecl) (env : VEnv) (rec : List RBlock) (c : Name) : Bool :=
  (match defValOf E c with | some q => goodF p q.2 | none => true) &&
  (match (recView E rec).iota c with
    | some I => I.rules.all (fun r => p r.1 && goodF p r.2.2) | none => true) &&
  (match typeOfEnvV (recView E rec).small env c with | some q => goodF p q.2 | none => true) &&
  (match siteInfo (fun _ => true) rec c with | some r => p r.1 | none => true)

theorem oneB_sound {p : Name → Bool} {P : Name → Prop} (hp : ∀ c, p c = true → P c) {E : List KDecl} {env : VEnv}
    {rec : List RBlock} {c : Name} (h : oneB p E env rec c = true) :
    ClosedOne P (defValOf E) (recView E rec) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) rec) c := by
  unfold oneB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun q hq => ?_, fun I hI r hr => ?_, fun q hq => ?_, fun r hr => ?_⟩
  · rw [hq] at h1; exact goodF_sound hp h1
  · rw [hI] at h2
    have := List.all_eq_true.mp h2 r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨hp _ this.1, goodF_sound hp this.2⟩
  · rw [hq] at h3; exact goodF_sound hp h3
  · rw [hr] at h4; exact hp _ h4

/-- Closedness at the names `cs`, where they are in `PAt`. -/
def checkAt (zNs : List Name) (E : List KDecl) (env : VEnv) (rec : List RBlock) (cs : List Name) : Bool :=
  cs.all fun c => !PAtB zNs E env c || oneB (PAtB zNs E env) E env rec c

theorem checkAt_sound {zNs : List Name} {E : List KDecl} {env : VEnv} {rec : List RBlock} {cs : List Name}
    (h : checkAt zNs E env rec cs = true) {c : Name} (hc : c ∈ cs) (hP : PAt (fun c => c ∈ zNs) E env c) :
    ClosedOne (PAt (fun c => c ∈ zNs) E env) (defValOf E) (recView E rec) (typeOfEnvV (recView E rec).small env)
      (siteInfo (fun _ => true) rec) c := by
  have := List.all_eq_true.mp h c hc
  rw [PAtB_of hP] at this
  exact oneB_sound (fun _ h => PAtB_sound h) this

/-- The names a stage's closedness check reads besides the step's own: those that can enter `PAt` while present. -/
def checkNames : List Name := coreNames ++ gatedNames

/-- A name new to `PAt` after a step is a core or gated name, or was absent before it. -/
theorem newPAt {zN : Name → Prop} {E E' : List KDecl} {env env' : VEnv} {c : Name} (hc : PAt zN E' env' c)
    (hold : ¬ PAt zN E env c) : c ∈ checkNames ∨ env.constants c = none := by
  by_cases hp : env.constants c = none
  · exact .inr hp
  · left
    cases hd : coreDep c with
    | some m => exact List.mem_append_left _ (coreDep_mem hd)
    | none =>
      cases ht : typeDeps c with
      | nil => exact absurd ⟨hc.1, hp, (fun m hm => by rw [hd] at hm; cases hm),
          (fun m hm => by rw [ht] at hm; cases hm)⟩ hold
      | cons m ms => exact List.mem_append_right _ (typeDeps_mem (m := m) (by rw [ht]; exact List.mem_cons_self))

/-- Closedness after a step, from closedness before it and at the names new to `PAt`. -/
theorem CG.step {base : VEnv} {zN : Name → Prop} {E env rec E' env' rec'} (hS : Steps base E env rec)
    (h : Step base E env rec E' env' rec') (hcg : CG zN E env rec)
    (hnew : ∀ c, PAt zN E' env' c → ¬ PAt zN E env c →
      ClosedOne (PAt zN E' env') (defValOf E') (recView E' rec') (typeOfEnvV (recView E' rec').small env')
        (siteInfo (fun _ => true) rec') c) :
    CG zN E' env' rec' := by
  have hI := hS.inv
  have hJ := hS.inv2
  have hle := h.le
  have hmono : ∀ c, PAt zN E env c → PAt zN E' env' c := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    exact ⟨hc.1, by rw [hle.1 hci]; exact Option.some_ne_none _, fun m hm => h.hasCoreDecl_mono (hc.2.2.1 m hm),
      fun m hm => h.hasCoreDecl_mono (hc.2.2.2 m hm)⟩
  have hsame : Same (PAt zN E env) E rec E' rec' :=
    h.same hI hJ (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
      (fun c hc I hI' r hr => (hcg.iotaGood c hc I hI' r hr).2)
  refine ClosedAt.of_one fun c hc => ?_
  by_cases hold : PAt zN E env c
  · refine ⟨fun q hq => ?_, fun I hI' r hr => ?_, fun q hq => ?_, fun r hr => ?_⟩
    · rw [hsame.look c hold] at hq
      exact good_mono hmono (hcg.lookGood c hold q hq)
    · rw [hsame.iota c hold] at hI'
      obtain ⟨h1, h2⟩ := hcg.iotaGood c hold I hI' r hr
      exact ⟨hmono _ h1, good_mono hmono h2⟩
    · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hold.2.1
      have hg := hcg.typeOfGood c hold _ (by simp only [typeOfEnvV, hci, Option.map_some]; rfl)
      simp only [typeOfEnvV, hle.1 hci, Option.map_some, Option.some.injEq] at hq
      subst hq
      show Good _ (toExprK (smallRec E' rec') ci.type)
      rw [toExprK_congr (fun y hy => hsame.small y hy) hg]
      exact good_mono hmono hg
    · have hs : siteInfo (fun _ => true) rec' c = siteInfo (fun _ => true) rec c := by
        unfold siteInfo
        rw [hsame.siteAll c hold, hsame.piSite c hold]
      rw [hs] at hr
      exact hmono _ (hcg.siteGood c hold r hr)
  · exact hnew c hc hold


/-! ### The run: each closure entry as Spec_K's step at the stage's own data -/

/-- The fuel the link runs Spec_K's functions at; `ZSteps` binds any fuel. -/
def linkFuel : Nat := 4096

/-- A stage of the run: the entries, environment and records so far, and equations known to be in the
environment. -/
structure LS where
  E : List KDecl
  env : VEnv
  rs : List RBlock
  ds : List VDefEq

/-- What a stage of the run satisfies. -/
def LInv (base : VEnv) (zNs : List Name) (s : LS) : Prop :=
  ZSteps base (fun c => c ∈ zNs) s.E s.env s.rs ∧ ∀ d ∈ s.ds, s.env.defeqs d

/-- `CoreLike` as a Bool. -/
def coreLikeB (base : VEnv) : Declaration → Bool
  | .quotDecl => true
  | .axiomDecl _ => true
  | .inductDecl _ nps [t] false =>
    decide ((t.name, nps, t.ctors.map (·.name)) ∈ coreShape) && (base.constants t.name).isSome
  | _ => false

theorem coreLikeB_sound {base : VEnv} : ∀ {d : Declaration}, coreLikeB base d = true → CoreLike base d
  | .quotDecl, _ => .inl rfl
  | .axiomDecl v, _ => .inr (.inl ⟨v, rfl⟩)
  | .inductDecl lps nps [t] false, h => by
    simp only [coreLikeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr (.inr ⟨lps, nps, t, rfl, h.1, Option.isSome_iff_ne_none.mp h.2⟩)
  | .inductDecl _ _ [] _, h => nomatch h
  | .inductDecl _ _ (_ :: _ :: _) _, h => nomatch h
  | .inductDecl _ _ [_] true, h => nomatch h
  | .defnDecl _, h => nomatch h
  | .thmDecl _, h => nomatch h
  | .opaqueDecl _, h => nomatch h
  | .mutualDefnDecl _, h => nomatch h

def stepCore (zNs : List Name) (s : LS) (k : KDecl) : Option LS :=
  if neOk s.E s.env k.decl && checkAt zNs (s.E ++ [k]) s.env (coreRecK k.decl s.rs) checkNames then
    some ⟨s.E ++ [k], s.env, coreRecK k.decl s.rs, s.ds⟩
  else none

/-- A definition's image from its translated type and value. -/
def mkDV (dv : DefinitionVal) (ty val : VExpr) : VDefVal :=
  { uvars := dv.levelParams.length, type := ty, name := dv.name, value := val }

def stepDefn (zNs : List Name) (s : LS) (dv : DefinitionVal) : Option LS :=
  match trClosed linkFuel s.E (recView s.E s.rs) s.env s.rs dv.levelParams dv.type,
      trClosed linkFuel s.E (recView s.E s.rs) s.env s.rs dv.levelParams dv.value with
  | some ty, some val =>
    if goodF (PAtB zNs s.E s.env) dv.type && goodF (PAtB zNs s.E s.env) dv.value then
      match s.env.addConst dv.name (mkDV dv ty val).toVConstant with
      | some env₁ =>
        if checkAt zNs (s.E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq (mkDV dv ty val).toDefEq) s.rs
            (dv.name :: checkNames) then
          some ⟨s.E ++ [⟨.defnDecl dv, []⟩], env₁.addDefEq (mkDV dv ty val).toDefEq, s.rs,
            s.ds ++ [(mkDV dv ty val).toDefEq]⟩
        else none
      | none => none
    else none
  | _, _ => none

def stepThm (zNs : List Name) (s : LS) (tv : TheoremVal) : Option LS :=
  match trClosed linkFuel s.E (recView s.E s.rs) s.env s.rs tv.levelParams tv.type with
  | some ty =>
    if goodF (PAtB zNs s.E s.env) tv.type then
      match s.env.addConst tv.name ⟨tv.levelParams.length, ty⟩ with
      | some env₁ =>
        if checkAt zNs (s.E ++ [⟨.thmDecl tv, []⟩]) env₁ s.rs (tv.name :: checkNames) then
          some ⟨s.E ++ [⟨.thmDecl tv, []⟩], env₁, s.rs, s.ds⟩
        else none
      | none => none
    else none
  | none => none

def stepOpaq (zNs : List Name) (s : LS) (ov : OpaqueVal) : Option LS :=
  match trClosed linkFuel s.E (recView s.E s.rs) s.env s.rs ov.levelParams ov.type with
  | some ty =>
    if goodF (PAtB zNs s.E s.env) ov.type then
      match s.env.addConst ov.name ⟨ov.levelParams.length, ty⟩ with
      | some env₁ =>
        if checkAt zNs (s.E ++ [⟨.opaqueDecl ov, []⟩]) env₁ s.rs (ov.name :: checkNames) then
          some ⟨s.E ++ [⟨.opaqueDecl ov, []⟩], env₁, s.rs, s.ds⟩
        else none
      | none => none
    else none
  | none => none

/-- The equations `SBlock.add` adds (`iotaFold_eq`). -/
def iotaList (b : SBlock) : List VDefEq :=
  (List.range b.ntypes).flatMap fun d => (List.range (b.types[d]!).ctors.length).map (b.iota d)

/-- The eta rules `plainEnvK` adds: none for a recursive stated declaration. -/
def plainEtas (tys : List InductiveType) (b : SBlock) : List VDefEq :=
  if isRecTys tys then [] else b.etaRules

def stepPlain (zNs : List Name) (s : LS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option LS :=
  match buildE (fun _ => true) linkFuel s.E s.env s.rs lps nps tys with
  | some b =>
    if notNested s.E nps tys && tys.all (fun t =>
        goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) t.type &&
        t.ctors.all fun c => goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) c.type) then
      match b.add s.env with
      | some env₁ =>
        if checkAt zNs (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK tys b env₁)
            (s.rs ++ [RBlock.plain b]) (rbNames (RBlock.plain b) ++ checkNames) then
          some ⟨s.E ++ [⟨.inductDecl lps nps tys false, recs⟩], plainEnvK tys b env₁, s.rs ++ [RBlock.plain b],
            s.ds ++ (iotaList b ++ plainEtas tys b)⟩
        else none
      | none => none
    else none
  | none => none

/-- The equations `addNested` adds (Spec/WF.lean 277). -/
def nestedIotas (tr : Translated) (b : SBlock) (nuser : Nat) : List VDefEq :=
  (nestedRecs tr b nuser).flatMap (·.iota)

/-- `IndKClosed` over every inductive entry of the log (a superset of what `indKOf`'s last match reads). -/
def indKClosedB (p : Name → Bool) (E : List KDecl) : Bool :=
  E.all fun k => match k.decl with
    | .inductDecl _ _ tys _ => tys.all fun t => !p t.name ||
        ((tys.all fun u => p u.name) && goodF p t.type && t.ctors.all fun c => goodF p c.type)
    | _ => true

def auxRecsB (p : Name → Bool) (tr : Translated) : Bool :=
  tr.aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => p C
    | _ => false

/-! The caller's closedness. `ZSteps` leaves `zN` free, so `IndKClosed` and the
aux heads' recursors cannot follow from the chain; `stepNested` decides them at
the closure's own stage, and these lemmas turn the decisions into `ZSteps.nested`'s premises. -/

theorem indKOf_some {ds : List Declaration} {c : Name} {info : IndK} (h : indKOf ds c = some info) :
    ∃ lps nps tys u, .inductDecl lps nps tys u ∈ ds ∧ ∃ t ∈ tys, t.name = c ∧
      info = { lps, nparams := nps, all := tys.map (·.name), type := t.type,
               ctors := t.ctors.map fun c => (c.name, c.type) } := by
  induction ds using list_snoc_induction generalizing info with
  | nil => cases h
  | snoc ds d ih =>
    rw [indKOf_append] at h
    have hsub : ∀ x, x ∈ ds → x ∈ ds ++ [d] := fun x hx => List.mem_append_left _ hx
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only at h
      cases hf : tys.find? (·.name == c) with
      | none =>
        rw [hf] at h
        obtain ⟨a, b, e, f, hm, rest⟩ := ih h
        exact ⟨a, b, e, f, hsub _ hm, rest⟩
      | some t =>
        rw [hf] at h
        cases h
        exact ⟨lps, nps, tys, u, List.mem_append_right _ (.head _), t, List.mem_of_find?_eq_some hf,
          beq_iff_eq.mp (List.find?_some (p := fun x : InductiveType => x.name == c) hf), rfl⟩
    | _ =>
      obtain ⟨a, b, e, f, hm, rest⟩ := ih h
      exact ⟨a, b, e, f, hsub _ hm, rest⟩

theorem indKClosedB_sound {p : Name → Bool} {E : List KDecl} (h : indKClosedB p E = true) :
    IndKClosed (fun c => p c = true) E := by
  intro c hc info hinfo
  obtain ⟨lps, nps, tys, u, hd, t, ht, rfl, rfl⟩ := indKOf_some hinfo
  obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp h k hk
  rw [hkd] at h1
  have h2 := List.all_eq_true.mp h1 t ht
  rw [hc] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h2
  refine ⟨fun J hJ => ?_, goodF_sound (fun _ h => h) h2.1.2, fun ct hct => ?_⟩
  · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hJ
    exact h2.1.1 u' hu'
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
    exact goodF_sound (fun _ h => h) (h2.2 c' hc')

theorem auxRecsB_sound {p : Name → Bool} {tr : Translated} (h : auxRecsB p tr = true) :
    ∀ a ∈ tr.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ p C = true := by
  intro a ha
  have h1 := List.all_eq_true.mp h a ha
  revert h1
  cases (headArgs a.key).1 with
  | const C us => exact fun h1 => ⟨C, us, rfl, h1⟩
  | _ => intro h1; cases h1

/-- A nested block: `nestedE`'s record at the stage's own data, `addNested`, and no certified typings (`fams = []`,
so `addCertified` adds nothing; the prefix's own typings only grow its environment). -/
def stepNested (zNs : List Name) (s : LS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option LS :=
  match nestedE (fun _ => true) linkFuel s.E s.env s.rs lps nps tys recs with
  | some (ud, tr, b, _) =>
    if !tr.aux.isEmpty && !notNested s.E nps tys &&
        (b.types.take ud.types.length).map (·.name) == tys.map (·.name) && decide (ud.types.length ≤ b.ntypes) &&
        tys.all (fun t =>
        goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) t.type &&
        t.ctors.all fun c => goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) c.type) &&
        indKClosedB (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) s.E &&
        auxRecsB (PAtB zNs s.E s.env) tr then
      match addNested tr b ud.types.length s.env with
      | some env₁ =>
        let r : RBlock := { b := b, nuser := ud.types.length, tr := tr }
        let env' := addCertified tr b ud.types.length s.rs [] env₁
        if checkAt zNs (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) env' (s.rs ++ [r])
            (rbNames r ++ checkNames) then
          some ⟨s.E ++ [⟨.inductDecl lps nps tys false, recs⟩], env', s.rs ++ [r],
            s.ds ++ nestedIotas tr b ud.types.length⟩
        else none
      | none => none
    else none
  | none => none

/-- One closure entry: a core entry first (as `AdmitsK.core` reads it), else the entry's own step. -/
def stepB (base : VEnv) (zNs : List Name) (s : LS) (k : KDecl) : Option LS :=
  if coreLikeB base k.decl then stepCore zNs s k
  else match k with
    | ⟨.defnDecl dv, []⟩ => stepDefn zNs s dv
    | ⟨.thmDecl tv, []⟩ => stepThm zNs s tv
    | ⟨.opaqueDecl ov, []⟩ => stepOpaq zNs s ov
    | ⟨.inductDecl lps nps tys false, recs⟩ => match stepPlain zNs s lps nps tys recs with
      | some s₁ => some s₁
      | none => stepNested zNs s lps nps tys recs
    | _ => none

def runB (base : VEnv) (zNs : List Name) : LS → List KDecl → Option LS
  | s, [] => some s
  | s, k :: ks => match stepB base zNs s k with
    | some s' => runB base zNs s' ks
    | none => none

/-! ### The run's soundness: each stage is a `ZSteps` state and its equations are in its environment -/

theorem foldl_addDefEq_old : ∀ (dfs : List VDefEq) {e : VEnv} {d : VDefEq}, e.defeqs d →
    (dfs.foldl VEnv.addDefEq e).defeqs d
  | [], _, _, h => h
  | _ :: dfs, _, _, h => foldl_addDefEq_old dfs (Or.inr h)

theorem foldl_addDefEq_new : ∀ (dfs : List VDefEq) {e : VEnv} {d : VDefEq}, d ∈ dfs →
    (dfs.foldl VEnv.addDefEq e).defeqs d
  | [], _, _, h => nomatch h
  | d' :: dfs, _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_addDefEq_old dfs (Or.inl rfl)
    · exact foldl_addDefEq_new dfs h

theorem plain_defeqs {env env₁ : VEnv} {b : SBlock} (hadd : b.add env = some env₁) {d : VDefEq}
    (hd : d ∈ iotaList b ++ b.etaRules) : (b.addEta env₁).defeqs d := by
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨e₁, e₂, e₃, -, -, -, rfl⟩ := BlockModel.add_spec hadd
    rw [BlockModel.iotaFold_eq]
    exact foldl_addDefEq_old _ (foldl_addDefEq_new _ hd)
  · exact foldl_addDefEq_new _ hd

theorem plainK_defeqs {env env₁ : VEnv} {b : SBlock} {tys : List InductiveType} (hadd : b.add env = some env₁)
    {d : VDefEq} (hd : d ∈ iotaList b ++ plainEtas tys b) : (plainEnvK tys b env₁).defeqs d := by
  unfold plainEnvK plainEtas at *
  split
  · next hr =>
    rw [if_pos hr, List.append_nil] at hd
    obtain ⟨e₁, e₂, e₃, -, -, -, rfl⟩ := BlockModel.add_spec hadd
    rw [BlockModel.iotaFold_eq]
    exact foldl_addDefEq_new _ hd
  · next hr =>
    rw [if_neg hr] at hd
    exact plain_defeqs hadd hd

theorem LInv.cg_step {base : VEnv} {zNs : List Name} {s : LS} (hL : LInv base zNs s) {E' : List KDecl}
    {env' : VEnv} {rs' : List RBlock} (h : Step base s.E s.env s.rs E' env' rs') {cs : List Name}
    (hck : checkAt zNs E' env' rs' cs = true)
    (hcs : ∀ c, s.env.constants c = none → env'.constants c ≠ none → c ∈ cs) (hcore : ∀ c ∈ checkNames, c ∈ cs) :
    CG (fun c => c ∈ zNs) E' env' rs' :=
  CG.step hL.1.steps h hL.1.cg fun c hc hold => by
    refine checkAt_sound hck ?_ hc
    rcases newPAt hc hold with h' | h'
    · exact hcore c h'
    · exact hcs c h' hc.2.1

theorem stepCore_sound {base : VEnv} {zNs : List Name} {s s' : LS} {k : KDecl} (hL : LInv base zNs s)
    (hc : CoreLike base k.decl) (h : stepCore zNs s k = some s') : LInv base zNs s' ∧ s'.E = s.E ++ [k] := by
  unfold stepCore at h
  split at h
  · next hck =>
    cases h
    simp only [Bool.and_eq_true] at hck
    have hst : Step base s.E s.env s.rs (s.E ++ [k]) s.env (coreRecK k.decl s.rs) := .core hc hck.1
    exact ⟨⟨.core hL.1 hc hck.1 (hL.cg_step hst hck.2 (fun c h1 h2 => absurd h1 h2) fun c h => h), hL.2⟩, rfl⟩
  · cases h

theorem stepDefn_sound {base : VEnv} {zNs : List Name} {s s' : LS} {dv : DefinitionVal} (hL : LInv base zNs s)
    (h : stepDefn zNs s dv = some s') : LInv base zNs s' ∧ s'.E = s.E ++ [⟨.defnDecl dv, []⟩] := by
  unfold stepDefn at h
  split at h
  · next ty val hty hval =>
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.defn (base := base) (E := s.E) (rec := s.rs) (dv := dv) (ci := mkDV dv ty val) rfl hadd
          refine ⟨⟨.defn hL.1 (ci := mkDV dv ty val) rfl rfl hty hval (goodF_sound (fun _ h => PAtB_sound h) hg.1)
            (goodF_sound (fun _ h => PAtB_sound h) hg.2) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_cons.mpr (.inl (addConst_new hadd h1 h2)))
              fun c h => .tail _ h), ?_⟩, rfl⟩
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact Or.inr ((VEnv.addConst_le hadd).2 (hL.2 d hd))
          · rw [List.mem_singleton.mp hd]; exact Or.inl rfl
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepThm_sound {base : VEnv} {zNs : List Name} {s s' : LS} {tv : TheoremVal} (hL : LInv base zNs s)
    (h : stepThm zNs s tv = some s') : LInv base zNs s' ∧ s'.E = s.E ++ [⟨.thmDecl tv, []⟩] := by
  unfold stepThm at h
  split at h
  · next ty hty =>
    split at h
    · next hg =>
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.thm (base := base) (E := s.E) (rec := s.rs) (tv := tv) (dfs := []) rfl hadd rfl
          exact ⟨⟨.thm hL.1 (ci := ⟨tv.levelParams.length, ty⟩) rfl hty
            (goodF_sound (fun _ h => PAtB_sound h) hg) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_cons.mpr (.inl (addConst_new hadd h1 h2)))
              fun c h => .tail _ h),
            fun d hd => (VEnv.addConst_le hadd).2 (hL.2 d hd)⟩, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepOpaq_sound {base : VEnv} {zNs : List Name} {s s' : LS} {ov : OpaqueVal} (hL : LInv base zNs s)
    (h : stepOpaq zNs s ov = some s') : LInv base zNs s' ∧ s'.E = s.E ++ [⟨.opaqueDecl ov, []⟩] := by
  unfold stepOpaq at h
  split at h
  · next ty hty =>
    split at h
    · next hg =>
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.opaq (base := base) (E := s.E) (rec := s.rs) (ov := ov) rfl hadd
          exact ⟨⟨.opaq hL.1 (ci := ⟨ov.levelParams.length, ty⟩) rfl hty
            (goodF_sound (fun _ h => PAtB_sound h) hg) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_cons.mpr (.inl (addConst_new hadd h1 h2)))
              fun c h => .tail _ h),
            fun d hd => (VEnv.addConst_le hadd).2 (hL.2 d hd)⟩, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepPlain_sound {base : VEnv} {zNs : List Name} {s s' : LS} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (hL : LInv base zNs s)
    (h : stepPlain zNs s lps nps tys recs = some s') :
    LInv base zNs s' ∧ s'.E = s.E ++ [⟨.inductDecl lps nps tys false, recs⟩] := by
  unfold stepPlain at h
  split at h
  · next b hb =>
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.plain (base := base) (E := s.E) (rec := s.rs) (recs := recs) (lps := lps) (nps := nps)
            (buildK_names hb) hadd
          have hp : ∀ c, (PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) = true →
              PAt (fun c => c ∈ zNs) s.E s.env c ∨ c ∈ tys.map (·.name) := fun c hc => by
            rcases Bool.or_eq_true_iff.mp hc with hc | hc
            · exact .inl (PAtB_sound hc)
            · exact .inr (List.contains_iff_mem.mp hc)
          refine ⟨⟨.plain hL.1 hb hg.1 (fun t ht => ?_) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_append.mpr (.inl (plain_new hadd h1
              (by rw [addEta_constants]; rwa [plainEnvK_constants] at h2))))
              fun c h => List.mem_append.mpr (.inr h)), fun d hd => ?_⟩, rfl⟩
          · have := List.all_eq_true.mp hg.2 t ht
            simp only [Bool.and_eq_true] at this
            exact ⟨goodF_sound hp this.1, fun c hc => goodF_sound hp (List.all_eq_true.mp this.2 c hc)⟩
          · rcases List.mem_append.mp hd with hd | hd
            · exact hst.le.2 (hL.2 d hd)
            · exact plainK_defeqs hadd hd
        · cases h
      · cases h
    · cases h
  · cases h

/-- `stepPlain_sound`'s pattern, ending in `ZSteps.nested`; the equations are
`addNested`'s (`Nested.addNested_spec`) and `addCertified_nil`. -/
theorem stepNested_sound {base : VEnv} {zNs : List Name} {s s' : LS} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (hL : LInv base zNs s)
    (h : stepNested zNs s lps nps tys recs = some s') :
    LInv base zNs s' ∧ s'.E = s.E ++ [⟨.inductDecl lps nps tys false, recs⟩] := by
  have hpEq : (fun c => (PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) = true) =
      (fun c => PAt (fun c => c ∈ zNs) s.E s.env c ∨ c ∈ tys.map (·.name)) := by
    funext c
    apply propext
    constructor
    · intro hc
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact .inl (PAtB_sound hc)
      · exact .inr (List.contains_iff_mem.mp hc)
    · rintro (hc | hc)
      · rw [PAtB_of hc, Bool.true_or]
      · rw [List.contains_iff_mem.mpr hc, Bool.or_true]
  unfold stepNested at h
  split at h
  · next ud tr b fams hne =>
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hH⟩ := hg
      have haux : tr.aux ≠ [] := fun he => by simp [he] at hA
      have hnn : notNested s.E nps tys = false := by simpa using hB
      have hnm := beq_iff_eq.mp hC
      have hnu := of_decide_eq_true hD
      split at h
      · next env₁ hadd =>
        dsimp only at h
        split at h
        · next hck =>
          cases h
          have hst := Step.nested (base := base) (E := s.E) (rec := s.rs) (recs := recs) (lps := lps) (nps := nps)
            (fams := []) haux (nestedE_auxHeads hne) hnm hnu hadd
          have hp : ∀ c, (PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) = true →
              PAt (fun c => c ∈ zNs) s.E s.env c ∨ c ∈ tys.map (·.name) := fun c hc => by
            exact cast (congrFun hpEq c) hc
          refine ⟨⟨.nested hL.1 hne haux hnn hnm hnu (fun t ht => ?_) (hpEq ▸ indKClosedB_sound hF)
            (fun a ha => ?_) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_append.mpr (.inl (nested_new haux hadd h1 h2)))
              fun c h => List.mem_append.mpr (.inr h)), fun d hd => ?_⟩, rfl⟩
          · have := List.all_eq_true.mp hE t ht
            simp only [Bool.and_eq_true] at this
            exact ⟨goodF_sound hp this.1, fun c hc => goodF_sound hp (List.all_eq_true.mp this.2 c hc)⟩
          · obtain ⟨C, us, hh, hC'⟩ := auxRecsB_sound hH a ha
            exact ⟨C, us, hh, PAtB_sound hC'⟩
          · rcases List.mem_append.mp (show d ∈ s.ds ++ nestedIotas tr b ud.types.length from hd) with hd1 | hd1
            · exact hst.le.2 (hL.2 d hd1)
            · obtain ⟨e₁, e₂, e₃, -, -, -, rfl⟩ := Nested.addNested_spec hadd
              show (Nested.nIotaFold tr b ud.types.length e₃).defeqs d
              exact foldl_addDefEq_new _ hd1
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepB_sound {base : VEnv} {zNs : List Name} {s s' : LS} {k : KDecl} (hL : LInv base zNs s)
    (h : stepB base zNs s k = some s') : LInv base zNs s' ∧ s'.E = s.E ++ [k] := by
  unfold stepB at h
  split at h
  · next hc => exact stepCore_sound hL (coreLikeB_sound hc) h
  · split at h
    · exact stepDefn_sound hL h
    · exact stepThm_sound hL h
    · exact stepOpaq_sound hL h
    · split at h
      · next hp => cases h; exact stepPlain_sound hL hp
      · exact stepNested_sound hL h
    · cases h

theorem runB_sound {base : VEnv} {zNs : List Name} :
    ∀ {ks : List KDecl} {s s' : LS}, LInv base zNs s → runB base zNs s ks = some s' →
      LInv base zNs s' ∧ s'.E = s.E ++ ks
  | [], s, s', hL, h => by
    cases h; exact ⟨hL, (List.append_nil _).symm⟩
  | k :: ks, s, s', hL, h => by
    unfold runB at h
    split at h
    · next s₁ h₁ =>
      obtain ⟨hL₁, hE₁⟩ := stepB_sound hL h₁
      obtain ⟨hL', hE'⟩ := runB_sound hL₁ h
      exact ⟨hL', by rw [hE', hE₁, List.append_assoc, List.singleton_append]⟩
    · cases h

/-! ## The link over the printed data, `chain_agree`, `closureGoodB_sound`, and the consumer

`linkB` is the per-closure kernel decision: it runs the closure's entries in order (`runB`) and compares the final
stage with the printed `zRcs`, `zConsts` and `zDefs`. `chain_agree` needs nothing else of the closure: the
closedness of every stage, the final one included, is part of the run. -/

/-- A pinned constant is the environment's. -/
def constB (env : VEnv) (n : Name) (ci : VConstant) : Bool :=
  match env.constants n with
  | some ci' => ci'.uvars == ci.uvars && decide (ci'.type = ci.type)
  | none => false

theorem constB_sound {env : VEnv} {n : Name} {ci : VConstant} (h : constB env n ci = true) :
    env.constants n = some ci := by
  unfold constB at h
  split at h
  · next ci' hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [hc, vconstant_ext h.1 h.2]
  · cases h

def defEqB (d d' : VDefEq) : Bool :=
  d.uvars == d'.uvars && decide (d.lhs = d'.lhs) && decide (d.rhs = d'.rhs) && decide (d.type = d'.type)

theorem defEqB_sound {d d' : VDefEq} (h : defEqB d d' = true) : d = d' := by
  cases d; cases d'
  simp only [defEqB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- The closure check over the printed data: the closure's names are closed at the base, each entry is Spec_K's
step at its stage (`runB`), and the last stage's records, constants and equations are the printed ones, with every
printed name's core declaration among the entries. -/
def linkB (base : VEnv) (zE : List KDecl) (zConsts : List (Name × VConstant)) (zDefs : List (Name × VDefEq))
    (zRcs : List RBlock) : Bool :=
  checkAt (zConsts.map Prod.fst) [] base [] (zConsts.map Prod.fst) &&
  match runB base (zConsts.map Prod.fst) ⟨[], base, [], []⟩ zE with
  | some s => decide (s.rs = zRcs) && zConsts.all (fun p => constB s.env p.1 p.2 && coreClosedB zE p.1 && (typeDeps p.1).all (hasCoreDecl zE)) &&
      zDefs.all (fun p => s.ds.any (fun d => defEqB d p.2))
  | none => false

theorem lookup_mem' {α : Type} {n : Name} {c : α} :
    ∀ {l : List (Name × α)}, l.lookup n = some c → (n, c) ∈ l
  | [], h => nomatch h
  | (m, d) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      have := beq_iff_eq.mp hb
      cases h; cases this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem lookup_some_of_mem {α : Type} {n : Name} :
    ∀ {l : List (Name × α)}, n ∈ l.map Prod.fst → ∃ a, l.lookup n = some a
  | [], h => nomatch h
  | (m, d) :: l, h => by
    simp only [List.lookup]
    split
    · exact ⟨d, rfl⟩
    · rename_i hb
      rcases List.mem_cons.mp h with h | h
      · subst h; simp at hb
      · exact lookup_some_of_mem h

theorem lookup_eq_of_mem' {α : Type} {n : Name} {c : α} :
    ∀ {l : List (Name × α)}, (l.map Prod.fst).Nodup → (n, c) ∈ l → l.lookup n = some c
  | [], _, h => nomatch h
  | (m, d) :: l, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup]
    split
    · rename_i hb
      have hnm : n = m := beq_iff_eq.mp hb
      subst hnm
      rcases List.mem_cons.mp h with h | h
      · cases h; rfl
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hnd.1
    · rename_i hb
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hb
      · exact lookup_eq_of_mem' hnd.2 h

theorem lookup_append {α : Type} {n : Name} {l₂ : List (Name × α)} :
    ∀ {l₁ : List (Name × α)}, (l₁ ++ l₂).lookup n = (l₁.lookup n).or (l₂.lookup n)
  | [] => rfl
  | (m, d) :: l => by
    cases h : n == m <;> simp only [List.cons_append, List.lookup, h]
    · exact lookup_append
    · rfl

/-- `linkB` gives the closure chain at the printed records, an environment holding the printed one, and every printed
name in `PAt` at the last stage. -/
theorem linkB_sound {base : VEnv} {zE : List KDecl} {zConsts : List (Name × VConstant)}
    {zDefs : List (Name × VDefEq)} {zRcs : List RBlock} (h : linkB base zE zConsts zDefs zRcs = true) :
    ∃ zenv, ZSteps base (zNames zConsts) zE zenv zRcs ∧ zEnvOf zConsts zDefs ≤ zenv ∧
      ∀ c, zNames zConsts c → PAt (zNames zConsts) zE zenv c := by
  unfold linkB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  split at h1
  · next s hrun =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hrs, hcs⟩, hds⟩ := h1
    have hL0 : LInv base (zConsts.map Prod.fst) ⟨[], base, [], []⟩ :=
      ⟨.base (ClosedAt.of_one fun c hc => checkAt_sound h0 hc.1 hc), fun d hd => nomatch hd⟩
    obtain ⟨hL, hE⟩ := runB_sound hL0 hrun
    have hE' : s.E = zE := hE
    have hcs' := fun p (hp : p ∈ zConsts) => by
      have := List.all_eq_true.mp hcs p hp
      simp only [Bool.and_eq_true] at this
      exact this
    refine ⟨s.env, ?_, ⟨fun {n ci} hn => ?_, fun {d} hd => ?_⟩, fun c hc => ?_⟩
    · have := hL.1
      rw [hE', hrs] at this
      exact this
    · have hm := lookup_mem' (show zConsts.lookup n = some ci from hn)
      exact constB_sound (hcs' _ hm).1.1
    · obtain ⟨p, hp, rfl⟩ := hd
      obtain ⟨d', hd', heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hds p hp)
      rw [← defEqB_sound heq]
      exact hL.2 d' hd'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      refine ⟨hc, ?_, coreClosedB_sound (hcs' p hp).1.2, List.all_eq_true.mp (hcs' p hp).2⟩
      rw [constB_sound (hcs' p hp).1.1]
      exact Option.some_ne_none _
  · cases h1

theorem Agree.congr_typeOf {P : Name → Prop} {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf₂ typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (h : Agree P look look' kv kv' typeOf typeOf' site site') (he : ∀ c, P c → typeOf₂ c = typeOf c)
    (hr : ∀ s, litRoot (fun c => (typeOf₂ c).isSome) s = litRoot (fun c => (typeOf c).isSome) s) :
    Agree P look look' kv kv' typeOf₂ typeOf' site site' :=
  ⟨h.lookEq, h.lookGood, h.iotaEq, h.iotaGood, h.ctorEq, h.smallEq, h.coreEq, h.quotEq,
    fun c hc => (h.typeOfEq c hc).trans (he c hc).symm,
    fun c hc p hp => h.typeOfGood c hc p ((he c hc).symm.trans hp), h.siteEq, h.siteGood,
    fun s => (h.rootEq s).trans (hr s).symm⟩

/-- The closure's data agrees with any `AdmitsK` prefix holding the closure's entries in order, read at any
environment `env` above the prefix's `envP` (a step checks its declaration after `LitsPre` grows `envP`): the
hypotheses of `defImage_transfer` at the printed closure data, from the one decision `linkB`. `hN`: `env`
holds no `_litq` or `_litv` constant, so both sides read every literal under `_lit`. -/
theorem chain_agree {base : VEnv} (hbase : HBase base) {zE : List KDecl} {zConsts : List (Name × VConstant)}
    {zDefs : List (Name × VDefEq)} {zRcs : List RBlock} (hlink : linkB base zE zConsts zDefs zRcs = true)
    {E : List KDecl} {envP env : VEnv} {rec : List RBlock} (hA : AdmitsK base E envP rec) (hle' : envP ≤ env)
    (hsub : zE.Sublist E) (hcov : NestedIn zRcs → AuxCover zE E) (hN : NoNewRoots env) :
    Agree (zNames zConsts) (defValOf zE) (defValOf E) (recView zE zRcs) (recView E rec)
        (typeOfEnvV (recView zE zRcs).small (zEnvOf zConsts zDefs)) (typeOfEnvV (recView E rec).small env)
        (siteInfo (fun _ => true) zRcs) (siteInfo (fun _ => true) rec) ∧
      zEnvOf zConsts zDefs ≤ env ∧ (NatRec zRcs → NatRec rec) ∧
      (∀ S, zNames zConsts S → siteOf (fun _ => true) rec S = siteOf (fun _ => true) zRcs S) ∧
      (∀ S, zNames zConsts S → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zRcs S) ∧
      (∀ S, zNames zConsts S → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zRcs S) := by
  obtain ⟨zenv, hZ, hle, hP⟩ := linkB_sound hlink
  have hR := (chain_rel hbase hA (NoNewRoots.of_le hN hle') hZ hsub hcov).grow hle'
  have hPeq : PAt (zNames zConsts) zE zenv = zNames zConsts := funext fun c => propext ⟨fun h => h.1, hP c⟩
  have hAg := hR.agree hZ.cg hN
  rw [hPeq] at hAg
  have hty : ∀ c, zNames zConsts c → typeOfEnvV (recView zE zRcs).small (zEnvOf zConsts zDefs) c =
      typeOfEnvV (recView zE zRcs).small zenv c := by
    intro c hc
    obtain ⟨ci, hci⟩ := lookup_some_of_mem hc
    have h1 : (zEnvOf zConsts zDefs).constants c = some ci := hci
    simp only [typeOfEnvV, h1, hle.1 h1]
  have hNz := NoNewRoots.of_le hN hR.le
  exact ⟨hAg.congr_typeOf hty (rootEq_of_nnr hNz (NoNewRoots.of_le hNz hle)), hle.trans hR.le, hR.nat, fun S hS => hR.same.site S (hP S hS),
    fun S hS => hR.same.siteAll S (hP S hS), fun S hS => hR.same.piSite S (hP S hS)⟩

/-! ### `closureGoodB` (gate/GoodB.lean): the final closure's closedness and the item's `Good` facts

`Agree`'s closedness fields take `P c` (gate/Transfer.lean), so the iota and site parts need no check of
`kv.iota`'s or `siteInfo`'s domain against the names: `closureGoodB` reads them at the closure's names only. -/

theorem inPB_sound {P : List Name} {c : Name} (h : CheckerReach.GoodB.inPB P c = true) : c ∈ P :=
  List.contains_iff_mem.mp h

theorem goodB_sound {P : List Name} : ∀ {e : Expr}, CheckerReach.GoodB.goodB P e = true → Good (· ∈ P) e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, h => inPB_sound h
  | .app f a, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1, goodB_sound h.2⟩
  | .lam _ t b _, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1, goodB_sound h.2⟩
  | .forallE _ t b _, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1, goodB_sound h.2⟩
  | .letE _ t v b _, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1.1, goodB_sound h.1.2, goodB_sound h.2⟩
  | .mdata _ e, h => goodB_sound (e := e) h
  | .proj _ _ e, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨inPB_sound h.1, goodB_sound h.2⟩
  | .lit (.natVal _), h => by
    simp only [CheckerReach.GoodB.goodB, CheckerReach.GoodB.goodLB, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨inPB_sound h1, inPB_sound h2, inPB_sound h3⟩
  | .lit (.strVal _), h => by
    simp only [CheckerReach.GoodB.goodB, CheckerReach.GoodB.goodLB, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨inPB_sound h1, inPB_sound h2, inPB_sound h3, inPB_sound h4, inPB_sound h5, inPB_sound h6,
      inPB_sound h7, inPB_sound h8, inPB_sound h9⟩

/-- A spine's head constant passes `goodVB`'s constant test, so a hidden projection's structure is in `P`. -/
theorem goodVB_constArity {P : List Name} {f : VExpr} {c : Name} {n : Nat} {I : Name} {k i : Nat}
    (h : CheckerReach.GoodB.goodVB P f = true) (hc : constArity? f = some (c, n))
    (hd : piDecode? c = some (I, k, i)) : I ∈ P := by
  induction f generalizing n with
  | const c' us =>
    cases hc
    unfold CheckerReach.GoodB.goodVB at h
    cases hl : litC? c us with
    | some s => rcases (litC?_some hl).1 with rfl | rfl | rfl <;> cases hd
    | none =>
      rw [hl, hd] at h
      simp only [Bool.and_eq_true] at h
      exact inPB_sound h.2
  | app f a ihf _ =>
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    cases hf : constArity? f with
    | none => rw [constArity?, hf] at hc; cases hc
    | some p =>
      obtain ⟨c'', n''⟩ := p
      rw [constArity?, hf] at hc
      cases hc
      exact ihf h.1 hf
  | _ => cases hc

theorem goodVB_sound {P : List Name} {s : Name → Bool} :
    ∀ {v : VExpr}, CheckerReach.GoodB.goodVB P v = true → Good (· ∈ P) (toExprK s v)
  | .bvar _, _ => trivial
  | .sort _, _ => trivial
  | .const c us, h => by
    rw [toExprK_const]
    unfold CheckerReach.GoodB.goodVB at h
    cases hl : litC? c us with
    | some _ =>
      rw [hl] at h
      exact goodB_sound (e := .lit (.strVal _)) h
    | none =>
      rw [hl] at h
      simp only [Bool.and_eq_true] at h
      exact inPB_sound h.1
  | .app f a, h => by
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    cases hp : piHead? f with
    | none => simp only [toExprK, hp]; exact ⟨goodVB_sound h.1, goodVB_sound h.2⟩
    | some p =>
      obtain ⟨I, i⟩ := p
      simp only [toExprK, hp]
      obtain ⟨c, n, k, hc, hd⟩ := piHead?_some hp
      exact ⟨goodVB_constArity h.1 hc hd, goodVB_sound h.2⟩
  | .lam t b, h => by
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    exact ⟨goodVB_sound h.1, goodVB_sound h.2⟩
  | .forallE t b, h => by
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    exact ⟨goodVB_sound h.1, goodVB_sound h.2⟩

theorem defValOf_good {P : Name → Prop} {c : Name} (E : List KDecl)
    (hE : ∀ k ∈ E, (match k.decl with
      | .defnDecl v => Good P v.value
      | .thmDecl v => Good P v.value
      | _ => True)) :
    ∀ p, defValOf E c = some p → Good P p.2 := by
  induction E using list_snoc_induction with
  | nil => intro p hp; nomatch hp
  | snoc E k ih =>
    intro p hp
    have ih' := ih fun k' hk' => hE k' (List.mem_append_left _ hk')
    have hk := hE k (List.mem_append_right _ (List.mem_singleton_self k))
    rw [defValOf_append] at hp
    generalize k.decl = d at hp hk
    cases d with
    | defnDecl v =>
      dsimp only at hp hk
      by_cases hn : v.name = c
      · rw [if_pos hn] at hp; cases hp; exact hk
      · rw [if_neg hn] at hp; exact ih' p hp
    | thmDecl v =>
      dsimp only at hp hk
      by_cases hn : v.name = c
      · rw [if_pos hn] at hp; cases hp; exact hk
      · rw [if_neg hn] at hp; exact ih' p hp
    | _ => exact ih' p hp

/-- `closureGoodB` gives the closedness fields at the closure's names and the item's `Good` facts. -/
theorem closureGoodB_sound {zE : List KDecl} {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)}
    {zRcs : List RBlock} {ty val : Expr}
    (h : CheckerReach.GoodB.closureGoodB (zConsts.map Prod.fst) zE zRcs (recView zE zRcs) zConsts ty val = true) :
    ClosedAt (zNames zConsts) (defValOf zE) (recView zE zRcs)
        (typeOfEnvV (recView zE zRcs).small (zEnvOf zConsts zDefs)) (siteInfo (fun _ => true) zRcs) ∧
      Good (zNames zConsts) ty ∧ Good (zNames zConsts) val := by
  unfold CheckerReach.GoodB.closureGoodB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hE, hC⟩, hty⟩, hval⟩ := h
  have hC' := fun p (hp : p ∈ zConsts) => by
    have := List.all_eq_true.mp hC p hp
    simp only [Bool.and_eq_true] at this
    exact this
  refine ⟨⟨fun c _ p hp => ?_, fun c hc I hI r hr => ?_, fun c _ p hp => ?_, fun c hc r hr => ?_⟩,
    goodB_sound hty, goodB_sound hval⟩
  · refine defValOf_good zE (fun k hk => ?_) p hp
    have := List.all_eq_true.mp hE k hk
    revert this
    cases k.decl with
    | defnDecl v => exact goodB_sound
    | thmDecl v => exact goodB_sound
    | _ => intro _; trivial
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have := (hC' q hq).1.2
    rw [hI] at this
    have := List.all_eq_true.mp this r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨inPB_sound this.1, goodB_sound this.2⟩
  · obtain ⟨ci, hci⟩ : ∃ ci, zConsts.lookup c = some ci := by
      cases hl : zConsts.lookup c with
      | none => simp only [typeOfEnvV, zEnvOf, hl, Option.map_none] at hp; cases hp
      | some ci => exact ⟨ci, rfl⟩
    have hci' : (zEnvOf zConsts zDefs).constants c = some ci := hci
    simp only [typeOfEnvV, hci', Option.map_some, Option.some.injEq] at hp
    subst hp
    exact goodVB_sound (hC' _ (lookup_mem' hci)).1.1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have := (hC' q hq).2
    rw [recView_core, hr] at this
    exact inPB_sound this

/-- The item's own literal constants, as `TrK.litStr` reads them: the printed strings `zLits` the
item's image reaches, and the item's environment is `zEnvOf (zConsts ++ litConsts zLits) zDefs`. The closure's run
adds no literal constant, so these are looked up at the prefix (`hL` of `item_image_at_prefix`). -/
def litConsts (zLits : List String) : List (Name × VConstant) := zLits.map fun s => (litName s, ⟨0, strTy⟩)

theorem zEnvOf_lits_le {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {zLits : List String}
    {env : VEnv} (hle : zEnvOf zConsts zDefs ≤ env)
    (hL : ∀ s ∈ zLits, env.constants (litName s) = some ⟨0, strTy⟩) :
    zEnvOf (zConsts ++ litConsts zLits) zDefs ≤ env := by
  refine ⟨fun {n c} h => ?_, hle.2⟩
  change (zConsts ++ litConsts zLits).lookup n = some c at h
  rw [lookup_append] at h
  cases hz : zConsts.lookup n with
  | some a =>
    rw [hz] at h; cases h
    exact hle.1 hz
  | none =>
    rw [hz] at h
    obtain ⟨s, hs, he⟩ := List.mem_map.mp (lookup_mem' h)
    cases he
    exact hL s hs

/-- The consumer: the generated `zDefImage` (`DefImage zLook zKv zEnv zRcs …` with
`zLook := defValOf zE`, `zKv := recView zE zRcs`) moves to the environment at which `AdmitsK`'s step checks the
item, `env` after `LitsPre E d envP env` from the prefix's `envP`, and that environment holds the printed
closure environment (`ZCore`'s content, for `zItem_typed`). The item's own literals are `zLits`, looked up at the
prefix (`hL`); the closure's literals need no constant, since both sides read them under `_lit` (`hN`). -/
theorem item_image_at_prefix {base : VEnv} (hbase : HBase base) {zE : List KDecl}
    {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {zRcs : List RBlock}
    (hlink : linkB base zE zConsts zDefs zRcs = true) {n : Name} {lps : List Name} {ty val : Expr} {ci : VDefVal}
    (hgood : CheckerReach.GoodB.closureGoodB (zConsts.map Prod.fst) zE zRcs (recView zE zRcs) zConsts ty val = true)
    {zLits : List String}
    (hz : DefImage (defValOf zE) (recView zE zRcs) (zEnvOf (zConsts ++ litConsts zLits) zDefs) zRcs n lps ty val ci)
    {E : List KDecl} {d : Declaration} {envP env : VEnv} {rec : List RBlock} (hA : AdmitsK base E envP rec)
    (hP : LitsPre E d envP env) (hsub : zE.Sublist E) (hcov : NestedIn zRcs → AuxCover zE E)
    (hN : NoNewRoots env) (hL : ∀ s ∈ zLits, env.constants (litName s) = some ⟨0, strTy⟩) :
    DefImage (defValOf E) (recView E rec) env rec n lps ty val ci ∧
      zEnvOf (zConsts ++ litConsts zLits) zDefs ≤ env := by
  obtain ⟨-, hty, hval⟩ := closureGoodB_sound (zDefs := zDefs) hgood
  obtain ⟨hAg, hle, hnat, hs, hsa, hpa⟩ := chain_agree hbase hlink hA (litsPre_grow hP).1 hsub hcov hN
  have hleL := zEnvOf_lits_le hle hL
  have hAgL := hAg.congr_typeOf
    (typeOf₂ := typeOfEnvV (recView zE zRcs).small (zEnvOf (zConsts ++ litConsts zLits) zDefs))
    (fun c hc => by
      obtain ⟨a, ha⟩ := lookup_some_of_mem hc
      have h1 : (zEnvOf (zConsts ++ litConsts zLits) zDefs).constants c = some a := by
        change (zConsts ++ litConsts zLits).lookup c = some a
        rw [lookup_append, ha]; rfl
      have h2 : (zEnvOf zConsts zDefs).constants c = some a := ha
      simp only [typeOfEnvV, h1, h2])
    (rootEq_of_nnr (NoNewRoots.of_le hN hle) (NoNewRoots.of_le hN hleL))
  exact ⟨defImage_transfer hAgL hleL hnat hs hsa hpa hty hval hz, hleL⟩

/-- `ZCore`'s two halves from `zEnvOf ≤ env`, given distinct printed names (`zConsts_nodup`, ZCoreSat.lean). -/
theorem zcore_of_le {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {env : VEnv}
    (hnd : (zConsts.map Prod.fst).Nodup) (h : zEnvOf zConsts zDefs ≤ env) :
    (∀ p ∈ zConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ zDefs, env.defeqs p.2 :=
  ⟨fun p hp => h.1 (show zConsts.lookup p.1 = some p.2 from lookup_eq_of_mem' hnd hp),
    fun p hp => h.2 ⟨p, hp, rfl⟩⟩

theorem coreConsts_noUnderscore :
    (Core.coreConsts.map (·.1)).all (fun n => !(lastStr n).toList.contains '_') = true := by decide

/-- `Core.coreEnv` declares no auxiliary name. An `AuxName`'s root component starts with
`_nested` (`appendIdx (`_nested ++ J) i`), and none of `Core.coreEnv`'s names does: a `decide` over its names. -/
theorem base_auxFree : ∀ x, AuxName x → Core.coreEnv.constants x = none := by
  rintro x ⟨J, i, rfl⟩
  show Core.lookupC Core.coreConsts _ = none
  cases h : Core.lookupC Core.coreConsts (appendIdx (`_nested ++ J) i) with
  | none => rfl
  | some c =>
    have := List.all_eq_true.mp coreConsts_noUnderscore _ (List.mem_map.mpr ⟨_, Core.lookupC_mem h, rfl⟩)
    have h2 := appendIdx_last (`_nested ++ J) i
    have h3 : (lastStr (appendIdx (`_nested ++ J) i)).toList.contains '_' = true := List.elem_eq_true_of_mem h2
    rw [h3] at this; cases this

/-- `Core.coreEnv` holds the core names and no auxiliary name (`HBase`). -/
theorem hbase_coreEnv : HBase Core.coreEnv := by
  refine ⟨fun c hc => ?_, base_auxFree⟩
  simp only [coreNames, gatedNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Option.isSome_iff_ne_none.mp rfl

end Soulgem.SpecK.Transfer
