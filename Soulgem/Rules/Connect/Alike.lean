module

public import Soulgem.Rules.Connect.Class
public import Soulgem.Rules.Connect.Match
public import Soulgem.Rules.Connect.BlocksNear
public import Soulgem.Rules.Connect.ReadsOk
public import Soulgem.Rules.Connect.Swap
public import Soulgem.Rules.Connect.Follows

/-! Two blocks with the same constructors, fields and containers, and equal indices, make equal environments. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

structure AlikeCtor (c c' : LeanRules.Ctor) : Prop where
  name : c'.name = c.name
  types : c'.fields.map (·.type) = c.fields.map (·.type)
  indices : c'.indices = c.indices

structure AlikeFam (E : LeanRules.Env) (B B' : Block) (f f' : Family) : Prop where
  name : f'.name = f.name
  outer : f'.outer = f.outer
  type : DefEq E B.univs B.params.reverse (B.famType f) (B'.famType f')
  ctors : Pts AlikeCtor f.ctors f'.ctors

/-- The families differ at most in the level, in the indices, in the levels of the fields, in the stated forms of recursive fields and in their rights. -/
structure AlikeFams (E : LeanRules.Env) (B B' : Block) : Prop where
  univs : B'.univs = B.univs
  params : B'.params = B.params
  fams : Pts (AlikeFam E B B') B.fams B'.fams

/-- The rights are the same too. -/
structure Alike (E : LeanRules.Env) (B B' : Block) : Prop extends AlikeFams E B B' where
  large : B'.largeElim = B.largeElim
  own : Pts (fun f f' => f'.hasProj = f.hasProj ∧ f'.hasEta = f.hasEta) B.own B'.own

/-- The stated forms of the fields hold. -/
def Forms (E : LeanRules.Env) (B : Block) : Prop := ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, ∀ (p : Nat) a, c.fields[p]? = some a → match a.recur with
  | none => ∃ A : Term, DefEq E B.univs (B.ctorCtx c p) a.type (A.shift B.fams.length p)
  | some (γ, k, is) => k < B.fams.length ∧ DefEq E B.univs (B.ctorCtx c p) a.type (B.occurrence p γ k is)

theorem forms_of {E : LeanRules.Env} {B : Block} (h : Block.OK o E B) : Forms E B := fun j f hf c hc p a ha => ((h.ctors j f hf c hc).fields p a ha).positive

theorem Forms.swap {S E : LeanRules.Env} (K : ClosedEnv E) (hE : ScopedEnv E) (s : Swaps S E) {B : Block} (h : Forms S B) : Forms E B := fun j f hf c hc p a ha => by
  have := h j f hf c hc p a ha
  cases hr : a.recur with
  | none => rw [hr] at this; exact this.imp fun _ h => defEq_swap K hE s h
  | some x => rw [hr] at this; exact ⟨this.1, defEq_swap K hE s this.2⟩

/-! ### Contexts and telescopes -/

section
variable {E : LeanRules.Env} {n : Nat}

theorem defEq_shifts (K : ClosedEnv E) {Γ : Ctx} {e e' : Term} (h : DefEq E n Γ e e') : ∀ {Ξ : Ctx}, DefEq E n (Ξ ++ Γ) (e.shift Ξ.length 0) (e'.shift Ξ.length 0)
  | [] => by simpa [Term.shift_zero] using h
  | A :: Ξ => by
    have := defEq_shift' K (B := A) (defEq_shifts K h (Ξ := Ξ))
    rwa [Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _), Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _)] at this

theorem maps_conv (K : ClosedEnv E) {Γ Γ' : Ctx} {A A' : Term} (h : Maps E n Γ' Γ .var) (e : DefEq E n Γ A A') : Maps E n (A' :: Γ') (A :: Γ) .var := fun i C hC => by
  rw [subst_var]
  cases i with
  | zero => cases hC; exact .conv (.var rfl) (defEq_shift' K e)
  | succ i =>
    have := hasType_shift K (B := A) (h i C hC)
    rwa [subst_var, Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _)] at this

theorem maps_tele (K : ClosedEnv E) : ∀ {Δ Δ' : Tele} {Γ Γ' : Ctx}, Maps E n Γ' Γ .var → Δ.length = Δ'.length →
    (∀ (i : Nat) A A', Δ[i]? = some A → Δ'[i]? = some A' → DefEq E n ((Δ.take i).reverse ++ Γ) A A') → Maps E n (Δ'.reverse ++ Γ') (Δ.reverse ++ Γ) .var
  | [], [], _, _, h, _, _ => h
  | [], _ :: _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h
  | A :: Δ, A' :: Δ', Γ, Γ', h, hl, e => by
    have := maps_tele K (Δ := Δ) (Δ' := Δ') (maps_conv K h (e 0 A A' rfl rfl)) (Nat.succ.inj hl) fun i B B' hB hB' => by simpa using e (i + 1) B B' hB hB'
    simpa using this

theorem maps_ups (K : ClosedEnv E) : ∀ {Δ : Tele} {Γ Γ' : Ctx} {σ : Nat → Term}, Maps E n Γ Γ' σ → Maps E n (Δ.reverse ++ Γ) ((Tele.sub Δ σ).reverse ++ Γ') (upn Δ.length σ)
  | [], Γ, Γ', σ, h => by show Maps E n Γ Γ' (upn 0 σ); rw [upn_zero]; exact h
  | A :: Δ, Γ, Γ', σ, h => by
    have := maps_ups K (Δ := Δ) (h.up K A)
    rw [up_upn] at this
    rw [sub_cons]; simpa using this

theorem TeleAt.get : ∀ {Δ : Tele} {ls : List Level} {Γ : Ctx}, TeleAt E n Γ Δ ls → ∀ (i : Nat) A, Δ[i]? = some A → IsType E n ((Δ.take i).reverse ++ Γ) A
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, h, _, _, _ => h.elim
  | A :: Δ, l :: ls, Γ, h, i, C, hC => by
    cases i with
    | zero => cases hC; exact ⟨l, h.1⟩
    | succ i => simpa using TeleAt.get h.2 i C hC

theorem isTele_of : ∀ {Δ : Tele} {Γ : Ctx}, (∀ (i : Nat) A, Δ[i]? = some A → IsType E n ((Δ.take i).reverse ++ Γ) A) → IsTele E n Γ Δ
  | [], _, _ => trivial
  | A :: Δ, Γ, h => ⟨by simpa using h 0 A rfl, isTele_of fun i C hC => by simpa using h (i + 1) C hC⟩

theorem isTele_take : ∀ {Δ : Tele} {Γ : Ctx} (p : Nat), IsTele E n Γ Δ → IsTele E n Γ (Δ.take p)
  | [], _, _, _ => by simp only [List.take_nil]; trivial
  | _ :: _, _, 0, _ => trivial
  | _ :: _, _, p + 1, h => ⟨h.1, isTele_take p h.2⟩

theorem defEq_pis {t t' : Term} : ∀ {Δ : Tele} {Γ : Ctx}, IsTele E n Γ Δ → IsType E n (Δ.reverse ++ Γ) t → DefEq E n (Δ.reverse ++ Γ) t t' → DefEq E n Γ (pis Δ t) (pis Δ t')
  | [], _, _, _, h => h
  | A :: Δ, Γ, hΔ, ht, h =>
    have ⟨_, hA⟩ := hΔ.1
    have ht : IsType E n (Δ.reverse ++ (A :: Γ)) t := by simpa using ht
    have ⟨_, hB⟩ := isType_pis (Θ := Δ) hΔ.2 ht
    .pi hA (.refl hA) hB (defEq_pis (Δ := Δ) hΔ.2 ht (by simpa using h))

/-- More level parameters. -/
theorem hasType_univs (hE : ScopedEnv E) {m : Nat} (h : n ≤ m) {Γ : Ctx} (hΓ : CtxCnt E n Γ) {e A : Term} (ht : HasType E n Γ e A) : HasType E m Γ e A := by
  have := hasType_instL hE (us := Level.params n) (m := m) (by simp [Level.params]) (fun l hl => level_mono (TE.scoped_params l hl) h) hΓ ht
  rwa [Port.instL_id, Port.instL_id, show Γ.map (·.instL (Level.params n)) = Γ from (List.map_congr_left fun t _ => Port.instL_id).trans (List.map_id _)] at this

theorem defEq_univs (hE : ScopedEnv E) {m : Nat} (h : n ≤ m) {Γ : Ctx} (hΓ : CtxCnt E n Γ) {e e' : Term} (ht : DefEq E n Γ e e') : DefEq E m Γ e e' := by
  have := defEq_instL hE (us := Level.params n) (m := m) (by simp [Level.params]) (fun l hl => level_mono (TE.scoped_params l hl) h) hΓ ht
  rwa [Port.instL_id, Port.instL_id, show Γ.map (·.instL (Level.params n)) = Γ from (List.map_congr_left fun t _ => Port.instL_id).trans (List.map_id _)] at this

theorem ctxOK_univs (hE : ScopedEnv E) {m : Nat} (h : n ≤ m) {Γ : Ctx} (hΓ : CtxOK E n Γ) : CtxOK E m Γ := by
  induction hΓ with
  | nil => exact .nil
  | cons h1 h2 ih => exact ih.cons (h2.imp fun _ => hasType_univs hE h (ctxOK_cnt hE h1))

end

/-! ### The two blocks -/

theorem types_sub {B : Block} {c : LeanRules.Ctor} : B.types c = Tele.sub (c.fields.map (·.type)) (TE.clo B) := by
  refine List.ext_getElem? fun i => ?_
  simp only [Tele.sub, Block.types, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  cases c.fields[i]? <;> simp [close_ups]

theorem recUnivs_le {B : Block} : B.univs ≤ B.recUnivs := by unfold Block.recUnivs; split <;> omega

section
variable {E : LeanRules.Env} {B B' : Block} (A : AlikeFams E B B')
include A

theorem AlikeFams.nfams : B'.fams.length = B.fams.length := A.fams.1.symm

theorem AlikeFams.at_ {f f' : Family} (F : AlikeFam E B B' f f') (a : Name) : f'.at B' a = f.at B a := by
  unfold Family.at; rw [F.outer, A.univs, A.params]

theorem AlikeFams.famSub : TE.clo B' = TE.clo B := by
  funext i
  unfold TE.clo
  rw [A.nfams]
  cases h : B.fams[B.fams.length - 1 - i]? with
  | none =>
    have : B'.fams[B.fams.length - 1 - i]? = none := by rw [List.getElem?_eq_none_iff] at h ⊢; rw [A.nfams]; exact h
    rw [this]
  | some f =>
    have h1 := (List.getElem?_eq_some_iff.1 h).1
    have h2 := List.getElem?_eq_getElem (l := B'.fams) (i := B.fams.length - 1 - i) (by rw [A.nfams]; exact h1)
    have F := A.fams.2 _ _ _ h h2
    rw [h2]; simp only [F.name, A.at_ F]

theorem AlikeFams.types {c c' : LeanRules.Ctor} (C : AlikeCtor c c') : B'.types c' = B.types c := by
  rw [types_sub, types_sub, A.famSub, C.types]

omit A in
theorem AlikeCtor.length {c c' : LeanRules.Ctor} (C : AlikeCtor c c') : c'.fields.length = c.fields.length := by simpa using congrArg List.length C.types

variable (hE : Env.WF o E) (hB : Block.OK o E B)
include hE hB

/-- The contexts of a field are equal. -/
theorem ctx_alike {j : Nat} {f f' : Family} (hf : B.fams[j]? = some f) (hf' : B'.fams[j]? = some f') {c c' : LeanRules.Ctor} (hc : c ∈ f.ctors) (C : AlikeCtor c c') (p : Nat) :
    Maps E B.univs (B'.ctorCtx c' p) (B.ctorCtx c p) .var := by
  obtain ⟨K, R, I⟩ := whole _ hE
  have e (B : Block) (c : LeanRules.Ctor) : B.ctorCtx c p = (B.fams.mapIdx (fun j f => (B.famType f).shift j 0) ++ (c.fields.map (·.type)).take p).reverse ++ B.params.reverse := by
    simp [Block.ctorCtx, List.map_take]
  rw [e, e, A.params, C.types]
  refine maps_tele K.closed (fun i C hC => by rw [subst_var]; exact .var hC) (by simp [A.nfams]) fun i X X' hX hX' => ?_
  have hl : (B.fams.mapIdx fun j f => (B.famType f).shift j 0).length = B.fams.length := by simp
  have hl' : (B'.fams.mapIdx fun j f => (B'.famType f).shift j 0).length = B.fams.length := by simp [A.nfams]
  by_cases hi : i < B.fams.length
  · rw [List.getElem?_append_left (hl.symm ▸ hi)] at hX
    rw [List.getElem?_append_left (hl'.symm ▸ hi)] at hX'
    rw [List.take_append_of_le_length (by omega)]
    simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hX hX'
    obtain ⟨g, hg, rfl⟩ := hX
    obtain ⟨g', hg', rfl⟩ := hX'
    have := defEq_shifts K.closed (A.fams.2 i g g' hg hg').type (Ξ := ((B.fams.mapIdx fun j f => (B.famType f).shift j 0).take i).reverse)
    rwa [List.length_reverse, List.length_take, hl, Nat.min_eq_left (Nat.le_of_lt hi)] at this
  · rw [List.getElem?_append_right (by omega), hl] at hX
    rw [List.getElem?_append_right (by omega), hl'] at hX'
    cases hX.symm.trans hX'
    rw [List.getElem?_take] at hX
    split at hX
    · rename_i hp
      rw [List.getElem?_map, Option.map_eq_some_iff] at hX
      obtain ⟨a, ha, rfl⟩ := hX
      have h1 := ((hB.ctors j f hf c hc).fields _ a ha).typed
      refine (congrArg (DefEq E B.univs · a.type a.type) ?_).mp (.refl h1)
      have e1 : (B.fams.mapIdx (fun j f => (B.famType f).shift j 0) ++ (c.fields.map (·.type)).take p).take i =
          B.fams.mapIdx (fun j f => (B.famType f).shift j 0) ++ (c.fields.map (·.type)).take (i - B.fams.length) := by
        rw [List.take_append, List.take_of_length_le (l := List.mapIdx _ _) (by omega), hl, List.take_take, Nat.min_eq_left (by omega)]
      rw [e1, Block.ctorCtx, ← List.map_take]
      simp
    · cases hX

/-- The forms of one field. -/
theorem recur_alike (hB' : Forms E B') {j : Nat} {f f' : Family} (hf : B.fams[j]? = some f) (hf' : B'.fams[j]? = some f') {c c' : LeanRules.Ctor} (hc : c ∈ f.ctors) (hc' : c' ∈ f'.ctors)
    (C : AlikeCtor c c') {p : Nat} {a a' : Field} (ha : c.fields[p]? = some a) (ha' : c'.fields[p]? = some a') :
    a.recur = none ∧ a'.recur = none ∨ ∃ γ γ' k is is', a.recur = some (γ, k, is) ∧ a'.recur = some (γ', k, is') ∧ k < B.fams.length ∧
      HasType E B.univs (B.ctorCtx c p) (B.occurrence p γ k is) (.sort a.level) ∧ DefEq E B.univs (B.ctorCtx c p) (B.occurrence p γ k is) (B.occurrence p γ' k is') := by
  obtain ⟨K, R, I⟩ := whole _ hE
  have M := ctx_alike A hE hB hf hf' hc C p
  have h1 := (hB.ctors j f hf c hc).fields p a ha
  have et : a'.type = a.type := by
    have := congrArg (·[p]?) C.types
    simpa [ha, ha'] using this
  have hp := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1
  have back {X Z : Term} (h : DefEq E B'.univs (B'.ctorCtx c' p) X Z) : DefEq E B.univs (B.ctorCtx c p) X Z := by
    rw [A.univs] at h
    have := defEq_subst K.closed.sig M h
    rwa [subst_var, subst_var] at this
  have eo {γ k is} : B'.occurrence p γ k is = B.occurrence p γ k is := by unfold Block.occurrence; rw [A.nfams]
  have q1 := h1.positive
  have q2 := hB' j f' hf' c' hc' p a' ha'
  cases r1 : a.recur with
  | none =>
    cases r2 : a'.recur with
    | none => exact .inl ⟨rfl, rfl⟩
    | some x =>
      obtain ⟨γ, k, is⟩ := x
      rw [r1] at q1
      rw [r2] at q2
      obtain ⟨A₀, q1⟩ := q1
      obtain ⟨hk, q2⟩ := q2
      have q2 := back q2
      rw [et, eo] at q2
      exact (not_both hE hB hf hc hp h1.typed q1 (A.nfams ▸ hk) q2).elim
  | some x =>
    obtain ⟨γ, k, is⟩ := x
    rw [r1] at q1
    obtain ⟨hk, q1⟩ := q1
    cases r2 : a'.recur with
    | none =>
      rw [r2] at q2
      obtain ⟨A₀, q2⟩ := q2
      have q2 := back q2
      rw [et, A.nfams] at q2
      exact (not_both hE hB hf hc hp h1.typed q2 hk q1).elim
    | some y =>
      obtain ⟨γ', k', is'⟩ := y
      rw [r2] at q2
      obtain ⟨hk', q2⟩ := q2
      have q2 := back q2
      rw [et, eo] at q2
      have hk' := A.nfams ▸ hk'
      cases same_class hE hB hf hc hp h1.typed hk hk' q1 q2
      have hΓ : CtxOK E B.univs (B.ctorCtx c p) :=
        ctorCtx_ok K.closed hB.level hB.params hB.indices (fun q a hq => ((hB.ctors j f hf c hc).fields q a hq).typed) p
      obtain ⟨X, h3, h4⟩ := common K R I hΓ q1
      exact .inr ⟨γ, γ', k, is, is', rfl, rfl, hk, .conv h4 (K.uniq hΓ h3 h1.typed), .trans (.symm q1) q2⟩

end

end Soulgem.Conn
