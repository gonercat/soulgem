module

public import Soulgem.Rules.OwnFull
public import Soulgem.Rules.Connect.Rights
public import Soulgem.Theory.Blocks.Given

/-! The part of an inductive declaration that Lean is given fixes the block of the rules, up to equality. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Own

open Lean (Name)
open LeanRules hiding Ctor Const Decl
open LeanRules.Term LeanRules.Block OwnTheory Laws Needs Conn Rules

variable {o : Bool}
open Port (tm lv)

/-! ### New names -/

theorem mentions_substs {Ts : List Name} {t : Term} : ∀ {σ : Nat → Term}, t.Mentions Ts → (t.subst σ).Mentions Ts := by
  induction t with
  | var | sort | lit => exact fun h => h.elim
  | const => exact id
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact fun h => h.imp h1 h2
  | letE _ _ _ h1 h2 h3 => exact fun h => h.imp h1 (Or.imp h2 h3)
  | proj _ _ _ h1 => exact fun h => h.imp id h1

/-- A typed term mentions what is declared. -/
theorem typed_clean {E : LeanRules.Env} (hE : Env.WF o E) {n : Nat} {Ts : List Name} (hT : ∀ c ∈ E.consts, c.name ∉ Ts) {Γ : Ctx} {t A : Term} : HasType E n Γ t A → ¬ t.Mentions Ts
  | .var _ | .sort _ | .lit _ => id
  | .const h _ _ => hT _ h
  | .app h h' | .lam h h' | .pi h h' => not_or.2 ⟨typed_clean hE hT h, typed_clean hE hT h'⟩
  | .letE h h1 h2 => not_or.2 ⟨typed_clean hE hT h, not_or.2 ⟨typed_clean hE hT h1, fun h => typed_clean hE hT h2 (mentions_substs h)⟩⟩
  | .proj hp h => not_or.2 ⟨by obtain ⟨-, c, hc, e⟩ := projection_type hp; exact e ▸ hT c hc, typed_clean hE hT h⟩
  | .proofProj hp _ _ h => not_or.2 ⟨by obtain ⟨-, c, hc, e⟩ := proof_type hE hp; exact e ▸ hT c hc, typed_clean hE hT h⟩
  | .conv h _ => typed_clean hE hT h

theorem unmark_clean {ps : List Name} {r : Name} {t : Tree} : ¬ (tm ps t).Mentions [r] → t.unmark r = t := by
  induction t with
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 => intro h; have h := not_or.1 h; simp only [Tree.unmark, h1 h.1, h2 h.2]
  | letE a v b h1 h2 h3 => intro h; have h := not_or.1 h; have h' := not_or.1 h.2; simp only [Tree.unmark, h1 h.1, h2 h'.1, h3 h'.2]
  | proj S i e h1 =>
    intro h
    have h := not_or.1 h
    simp only [Tree.unmark, h1 h.2, show S ≠ r from fun e => h.1 (by simp [e]), ite_false]
  | _ => exact fun _ => rfl

theorem unmarkRest_clean {ps : List Name} {r : Name} : ∀ {n : Nat} {t : Tree}, ¬ (tm ps t).Mentions [r] → t.unmarkRest r n = t
  | 0, _, h => unmark_clean h
  | n + 1, .pi A b, h => congrArg (Tree.pi A) (unmarkRest_clean (n := n) (not_or.1 h).2)
  | _ + 1, .atom .., _ | _ + 1, .bvar _, _ | _ + 1, .sort _, _ | _ + 1, .const .., _ | _ + 1, .app .., _ | _ + 1, .lam .., _ | _ + 1, .letE .., _ | _ + 1, .proj .., _ | _ + 1, .lit _, _ => rfl

theorem unmark_record {k : RawBlock} {r : Name} (h : ∀ c ∈ k.ctors, ¬ (tm c.params c.type).Mentions [r]) : k.unmark r = k := by
  obtain ⟨ts, cs, rs⟩ := k
  simp only [RawBlock.unmark, RawBlock.mk.injEq, true_and, and_true]
  exact (List.map_congr_left fun c hc => by rw [unmarkRest_clean (h c hc)]; rfl).trans (List.map_id _)

/-! ### Equal texts -/

theorem pis_literal {X Y : Term} (hX : ∀ A b, X ≠ .pi A b) (hY : ∀ A b, Y ≠ .pi A b) : ∀ {Δ Δ' : Tele}, pis Δ X = pis Δ' Y → Δ = Δ' ∧ X = Y
  | [], [], h => ⟨rfl, h⟩
  | [], _ :: _, h => absurd h (hX _ _)
  | _ :: _, [], h => absurd h.symm (hY _ _)
  | A :: Δ, B :: Δ', h => by
    injection h with h1 h2
    obtain ⟨h3, h4⟩ := pis_literal hX hY (Δ := Δ) (Δ' := Δ') h2
    exact ⟨by rw [h1, h3], h4⟩

theorem pis_prefix {X Y : Term} : ∀ {Δ Δ' : Tele}, Δ.length = Δ'.length → pis Δ X = pis Δ' Y → Δ = Δ'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | A :: Δ, B :: Δ', h, e => by
    injection e with h1 h2
    rw [h1, pis_prefix (Δ := Δ) (Δ' := Δ') (Nat.succ.inj h) h2]

theorem fresh_ups {Ts : List Name} {k : Nat} {σ : Nat → Term} (h : Fresh Ts k σ) : ∀ p, Fresh Ts k (upn p σ)
  | 0 => by rw [upn_zero]; exact h
  | p + 1 => by rw [upn_add_one]; exact (fresh_ups h p).up

theorem flat_get {B : Block} {names : List Name} {j : Nat} (h : j < B.fams.length) :
    (B.flat names).fams[j]? = some { B.fams[j] with name := names.getD j .anonymous, outer := none } := by
  have : (B.flat names).fams = B.fams.mapIdx fun j f => { f with name := names.getD j .anonymous, outer := none } := List.append_nil _
  rw [this, List.getElem?_mapIdx, List.getElem?_eq_getElem h]; rfl

/-- The families as types of their own. -/
theorem fresh_flat {B : Block} {names : List Name} (hl : names.length = B.fams.length) (hn : names.Nodup) : Fresh names B.params.length (TE.clo (B.flat names)) := by
  have hf : (B.flat names).fams.length = B.fams.length := by simp [Block.flat, Block.fams]
  have low {i : Nat} (hi : i < B.fams.length) : TE.clo (B.flat names) i = apps (.const (names[B.fams.length - 1 - i]'(by omega)) (Level.params B.univs)) (vars B.params.length 0) := by
    have hj : B.fams.length - 1 - i < B.fams.length := by omega
    have h1 : (B.flat names).fams[B.fams.length - 1 - i]? = some { B.fams[B.fams.length - 1 - i] with name := names[B.fams.length - 1 - i]'(by omega), outer := none } := by
      rw [flat_get hj]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show B.fams.length - 1 - i < names.length by omega), Option.getD_some]
    unfold TE.clo
    rw [hf, h1]
    simp only [hi, ite_true]; rfl
  have high {i : Nat} (hi : ¬ i < B.fams.length) : TE.clo (B.flat names) i = .var (i - B.fams.length) := by
    simp only [TE.clo, hf, hi, ite_false]; split <;> rfl
  refine ⟨fun i => ?_, fun i j e => ?_⟩
  · by_cases hi : i < B.fams.length
    · exact .inr ⟨_, _, _, List.getElem_mem _, by simp [vars], low hi⟩
    · exact .inl ⟨_, high hi⟩
  · by_cases hi : i < B.fams.length <;> by_cases hj : j < B.fams.length
    · rw [low hi, low hj] at e
      have := (List.getElem_inj hn).1 (term_apps e).1
      omega
    · rw [low hi, high hj] at e
      have := congrArg Term.spine e
      simp [spine_apps, Term.spine] at this
    · rw [high hi, low hj] at e
      have := congrArg Term.spine e
      simp [spine_apps, Term.spine] at this
    · rw [high hi, high hj] at e
      injection e with e; omega

/-- Fields with one text are the same, whatever block they come from. -/
theorem flat_ctor {B B' : Block} {names : List Name} (hl : names.length = B.fams.length) (hl' : B'.fams.length = B.fams.length) (hn : names.Nodup)
    (hu : B'.univs = B.univs) (hp : B'.params = B.params) {f f' : Family} (hf : f.outer = none) (hf' : f'.outer = none) (en : f'.name = f.name) {c c' : LeanRules.Ctor}
    (hc : ∀ a ∈ c.fields, ¬ a.type.Mentions names) (hc' : ∀ a ∈ c'.fields, ¬ a.type.Mentions names)
    (e : (B.flat names).ctorType f c = (B'.flat names).ctorType f' c') : c'.fields.map (·.type) = c.fields.map (·.type) ∧ c'.indices = c.indices := by
  have hs : TE.clo (B'.flat names) = TE.clo (B.flat names) := by
    funext i
    have h1 (B : Block) : (B.flat names).fams.length = B.fams.length := by simp [Block.flat, Block.fams]
    unfold TE.clo
    rw [h1, h1, hl']
    by_cases hi : B.fams.length - 1 - i < B.fams.length
    · rw [flat_get hi, flat_get (hl'.symm ▸ hi)]
      simp only [Family.at, Block.flat, hu, hp]
    · rw [List.getElem?_eq_none (by rw [h1]; omega), List.getElem?_eq_none (by rw [h1]; omega)]
  obtain ⟨h1, h2⟩ := pis_literal at_ne at_ne e
  have hlen : c'.fields.length = c.fields.length := by
    have := congrArg List.length h1
    simpa [Block.types] using this.symm
  constructor
  · refine List.ext_getElem (by simpa using hlen) fun i h3 h4 => ?_
    simp only [List.length_map] at h3 h4
    have h5 := congrArg (·[i]?) h1
    simp only [Block.types, List.getElem?_mapIdx, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4, Option.map_some, Option.some.injEq, close_ups, hs] at h5
    simp only [List.getElem_map]
    exact ((fresh_ups (fresh_flat hl hn) i).cancel (hc _ (List.getElem_mem h4)) (hc' _ (List.getElem_mem h3)) h5).symm
  · simp only [Family.at, hf, hf', Block.flat, hu, hp, en, hlen, shift_apps, ← apps_append] at h2
    exact (List.append_cancel_left (term_apps (show apps (.const _ _) _ = apps (.const _ _) _ from h2)).2.2).symm

/-! ### One record -/

theorem flatMap_split {α β γ : Type} {g : α → List γ} {g' : β → List γ} : ∀ {l : List α} {l' : List β}, l.length = l'.length →
    (∀ (i : Nat) a a', l[i]? = some a → l'[i]? = some a' → (g a).length = (g' a').length) → l.flatMap g = l'.flatMap g' →
    ∀ (i : Nat) a a', l[i]? = some a → l'[i]? = some a' → g a = g' a'
  | [], _, _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by cases h
  | a :: l, a' :: l', h, hl, e, i, x, x', hx, hx' => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (hl 0 a a' rfl rfl)
    cases i with
    | zero => cases hx; cases hx'; exact e1
    | succ i => exact flatMap_split (Nat.succ.inj h) (fun i a a' ha ha' => hl (i + 1) a a' ha ha') e2 i x x' hx hx'

/-- No container has two places in the block. Lean lists one twice if two occurrences are written differently and the terms of the
rules are the same, as in `mk (p : (x : Nat) × T) (q : (y : Nat) × T)`, where the names of the binders are not read. -/
def Once (B : Block) : Prop := (B.nested.map fun f => f.at B f.name).Nodup

/-- The records of containers have types, and none has the mark of the block `b` in it. -/
def Plain (find : Name → Option RawBlock) (b : RawBlock) : Prop := ∀ c k, find c = some k → k.types ≠ [] ∧ k.unmark b.mark = k

/-- The names of the types of the block, each container with names of its own. -/
def allNames (b : RawBlock) : List Name := b.typeNames ++ (List.range b.nnested).map b.auxName

section
variable {find : Name → Option RawBlock} {E : LeanRules.Env} {b : RawBlock} {B : Block} (h : ReadsBlock find E b B) (hV : Env.WF o (.induct B :: E))
include h

theorem reads_nnested : B.nested.length = b.nnested := by
  have h1 := h.nested
  have h2 := h.ntypes
  simp only [Block.fams, List.length_append] at h1
  omega

theorem reads_names : B.own.map (·.name) = b.typeNames ∧ (B.own.flatMap fun f => f.ctors.map (·.name)) = b.ctors.map (·.name) := by
  have e := h.names
  simp only [LeanRules.Decl.consts, RawBlock.names, List.map_append] at e
  have hr : (B.recConsts.map (·.name)).length = (recNames (b.types.map (·.name)) b.nnested).length := by
    simp [Block.recConsts, recNames, h.nested]
  obtain ⟨e1, -⟩ := List.append_inj' e hr
  obtain ⟨e2, e3⟩ := List.append_inj e1 (by simp [Block.typeConsts, h.ntypes])
  constructor
  · simpa [Block.typeConsts, RawBlock.typeNames, Function.comp_def] using e2
  · rw [← e3]
    simp [Block.ctorConsts, List.map_flatMap, Function.comp_def]

include hV

theorem reads_nodup : b.names.Nodup ∧ ∀ c ∈ E.consts, c.name ∉ b.names := by
  cases hV with
  | cons _ _ hn =>
    rw [Env.consts, List.flatMap_cons, List.map_append, h.names, List.nodup_append] at hn
    exact ⟨hn.1, fun c hc h1 => hn.2.2 _ h1 _ (List.mem_map_of_mem hc) rfl⟩

omit hV h in
theorem allNames_sub : (allNames b).Sublist b.names ∨ b.types = [] := by
  cases hb : b.types with
  | nil => exact .inr rfl
  | cons t ts =>
    refine .inl ?_
    have e : (List.range b.nnested).map b.auxName = (List.range b.nnested).map fun i => (b.typeNames.headD Name.anonymous).str s!"rec_{i + 1}" := rfl
    rw [allNames, e, RawBlock.names, recNames, List.append_assoc]
    exact List.Sublist.append (List.Sublist.refl _) ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

theorem reads_fresh (hne : b.types ≠ []) : (allNames b).Nodup ∧ ∀ c ∈ E.consts, c.name ∉ allNames b := by
  obtain ⟨h1, h2⟩ := reads_nodup h hV
  have hs := allNames_sub.resolve_right hne
  exact ⟨h1.sublist hs, fun c hc h => h2 c hc (hs.subset h)⟩

/-- Without marks. -/
theorem reads_unnests (hne : b.types ≠ []) (hI : Once B) (hp : Plain find b) : ∃ L cs, b.Unnests find L cs ∧ Splits E b B L cs := by
  obtain ⟨b', L, cs, e, hu, hs⟩ := h.unnested
  have em : b'.mark = b.mark := (show b'.mark = (b'.unmark b.mark).mark from rfl).trans (congrArg RawBlock.mark e)
  have en : b'.typeNames = b.typeNames := (show b'.typeNames = (b'.unmark b.mark).typeNames from rfl).trans (congrArg RawBlock.typeNames e)
  refine ⟨_, _, ?_, hs⟩
  have := RawBlock.Unnests.unmark (find := find) (r := b.mark) (fun c => ?_) (by rw [em, en]; exact OneRecord.mark_fresh (reads_nodup h hV).1 hne) em.symm hu ?_
  · rwa [e] at this
  · cases hc : find c with
    | none => rfl
    | some k => exact congrArg some (hp c k hc).2
  · have h1 : ((L.map (·.unmark b.mark)).flatMap fun K => (List.range K.block.types.length).map K.type).Nodup := by
      have h2 := hI
      rw [Once, hs.nests] at h2
      exact List.Pairwise.of_map _ (fun _ _ h e => h (congrArg _ e)) h2
    have h2 := (List.nodup_flatMap.1 h1).2
    rw [List.pairwise_map] at h2
    rw [em]
    refine h2.imp_of_mem fun {K K'} hK hK' h3 e => ?_
    have pos {K : Nest} (hK : K ∈ L) : (K.unmark b.mark).type 0 ∈ (List.range (K.unmark b.mark).block.types.length).map (K.unmark b.mark).type := by
      obtain ⟨c, hc⟩ := hu.found K hK
      exact List.mem_map_of_mem (List.mem_range.2 (List.length_pos_iff.2 (hp c _ hc).1))
    exact h3 (pos hK) (e ▸ pos hK')

omit hV in
theorem split_names {L : List Nest} {cs} (hs : Splits E b B L cs) (hne : b.types ≠ []) : (b.unnestedTypes L).map (·.1) = allNames b := by
  have h1 : (b.unnestedTypes L).length = b.types.length + b.nnested := by
    have h2 := congrArg List.length hs.nests
    rw [List.length_map, List.length_map, reads_nnested h] at h2
    rw [h2]
    simp [RawBlock.unnestedTypes, RawBlock.self, List.length_flatMap, List.map_map, Function.comp_def]
  refine List.ext_getElem? fun j => ?_
  have hl : b.typeNames.length = b.types.length := by simp [RawBlock.typeNames]
  by_cases hj : j < b.types.length + b.nnested
  · simp only [RawBlock.unnestedTypes, List.length_mapIdx] at h1
    simp only [RawBlock.unnestedTypes, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem (h1.symm ▸ hj), Option.map_some, allNames]
    by_cases hj' : j < b.types.length
    · rw [List.getElem?_append_left (hl.symm ▸ hj'), List.getD_eq_getElem?_getD, List.getElem?_append_left (hl.symm ▸ hj'), List.getElem?_eq_getElem (hl.symm ▸ hj')]; rfl
    · have h2 := List.length_pos_iff.2 hne
      rw [List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, List.getElem?_map, List.getElem?_map,
        List.getElem?_range (by omega), List.getElem?_range (by omega)]
      rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_map]; omega), List.getElem?_eq_none (by simp only [allNames, List.length_append, List.length_map, List.length_range]; omega)]

end

/-! ### Two records -/

/-- Environments that judge the same, whose types of one name have constructors of the same names. -/
structure Twins (E₁ E₂ : LeanRules.Env) : Prop where
  to : Swaps E₁ E₂
  back : Swaps E₂ E₁
  ctors : ∀ B₁, .induct B₁ ∈ E₁ → ∀ B₂, .induct B₂ ∈ E₂ → ∀ f₁ ∈ B₁.own, ∀ f₂ ∈ B₂.own, f₁.name = f₂.name → f₁.ctors.map (·.name) = f₂.ctors.map (·.name)

theorem Twins.symm {E₁ E₂ : LeanRules.Env} (h : Twins E₁ E₂) : Twins E₂ E₁ := ⟨h.back, h.to, fun B₂ h2 B₁ h1 f₂ g2 f₁ g1 e => (h.ctors B₁ h1 B₂ h2 f₁ g1 f₂ g2 e.symm).symm⟩

/-- The records of one format state the rights of a type, those of the other do not. -/
theorem large_none {b : RawBlock} (h : b.filled = b) {t : IndType} (ht : t ∈ b.types) : b.isLarge = none ↔ ∃ x, t.flags = .v310 x := by
  have h1 := congrArg (·.types) h
  simp only [RawBlock.filled] at h1
  have h2 : t.flags = b.flagsOf t := congrArg (·.flags) (((List.map_inj_left.mp (h1.trans (List.map_id _).symm)) t ht).symm)
  obtain ⟨t₀, ts, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ht)
  have h3 : b.flags = some t₀.flags := by rw [RawBlock.flags, e]; rfl
  rw [RawBlock.flagsOf, h3] at h2
  rw [RawBlock.isLarge, h3]
  cases e1 : t₀.flags <;> cases e2 : t.flags <;> simp_all

/-- A recursor has a level parameter more than the types: it reaches every sort. -/
def Wide (b : RawBlock) : Prop := ∃ R ∈ b.recs, R.params.length = b.params.length + 1

/-- The records give Lean the same. Format 3.1.0 states no rights of a type (`isLarge` is `none`). There the recursors reach every sort in both, or in neither. -/
def SameParts (b₁ b₂ : RawBlock) : Prop := b₁.given = b₂.given ∧ (b₁.isLarge = none → (Wide b₁ ↔ Wide b₂))

theorem SameParts.symm {b₁ b₂ : RawBlock} (h : SameParts b₁ b₂) : SameParts b₂ b₁ :=
  ⟨h.1.symm, fun e => (h.2 ((OneRecord.isLarge_given (OneRecord.given_flags h.1)).trans e)).symm⟩

/-- What is asked of a record besides `ReadsBlock`. -/
structure Tidy (find : Name → Option RawBlock) (b : RawBlock) (B : Block) : Prop where
  agrees : b.Agrees
  types : b.types ≠ []
  once : Once B
  plain : Plain find b

theorem fam_at_name {f f' : Family} {B B' : Block} (e : f.at B f.name = f'.at B' f'.name) (hu : B'.params.length = B.params.length) (hn : f.outer = none ↔ f'.outer = none) :
    f.name = f'.name ∧ f'.outer = f.outer := by
  unfold Family.at at e
  cases h : f.outer with
  | none =>
    rw [h, hn.1 h] at e
    exact ⟨(term_apps e).1, by rw [hn.1 h]⟩
  | some x =>
    cases h' : f'.outer with
    | none => rw [hn.2 h'] at h; cases h
    | some y =>
      rw [h, h'] at e
      obtain ⟨e1, e2, e3⟩ := term_apps e
      exact ⟨e1, congrArg some (Prod.ext e2.symm e3.symm)⟩

section
variable {find₁ find₂ : Name → Option RawBlock} {E₁ E₂ : LeanRules.Env} {b₁ b₂ : RawBlock} {B₁ B₂ : Block}
  (hV₁ : Env.WF o (.induct B₁ :: E₁)) (hV₂ : Env.WF o (.induct B₂ :: E₂)) (T : Twins E₁ E₂)
  (h₁ : ReadsBlock find₁ E₁ b₁ B₁) (h₂ : ReadsBlock find₂ E₂ b₂ B₂) (t₁ : Tidy find₁ b₁ B₁) (t₂ : Tidy find₂ b₂ B₂)
  (hf : ∀ c, (find₁ c).map RawBlock.source = (find₂ c).map RawBlock.source) (hG : SameParts b₁ b₂)
include hV₁ hV₂ T h₁ h₂ t₁ t₂ hf hG

theorem alike_of : Alike E₁ B₁ B₂ := by
  have hg := hG.1
  have hp := OneRecord.given_params hg
  have hS := OneRecord.same_source t₁.agrees.filled t₂.agrees.filled hg
  obtain ⟨L₁, cs₁, u₁, s₁⟩ := reads_unnests h₁ hV₁ t₁.types t₁.once t₁.plain
  obtain ⟨L₂, cs₂, u₂, s₂⟩ := reads_unnests h₂ hV₂ t₂.types t₂.once t₂.plain
  obtain ⟨eL, rfl⟩ := RawBlock.Unnests.same hf b₁ u₁ ((RawBlock.unnests_source hS).2 u₂)
  have eT : b₂.unnestedTypes L₂ = b₁.unnestedTypes L₁ := by rw [← RawBlock.unnestedTypes_source hS, RawBlock.unnestedTypes_find b₁ eL]
  have nn₁ := split_names h₁ s₁ t₁.types
  obtain ⟨hE₁, hB₁⟩ : Env.WF o E₁ ∧ Block.OK o E₁ B₁ := by cases hV₁ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨hE₂, hB₂⟩ : Env.WF o E₂ ∧ Block.OK o E₂ B₂ := by cases hV₂ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨K, -, -⟩ := whole _ hE₁
  have hu : B₂.univs = B₁.univs := by rw [← h₂.univs, ← h₁.univs, hp]
  have eat : B₁.nested.map (fun f => f.at B₁ f.name) = B₂.nested.map fun f => f.at B₂ f.name := by
    rw [s₁.nests, s₂.nests, RawBlock.nestTypes_find eL, hp]
  have hln : B₁.nested.length = B₂.nested.length := by simpa using congrArg List.length eat
  have hlo : B₁.own.length = B₂.own.length := by rw [← h₁.ntypes, ← h₂.ntypes]; exact OneRecord.given_length hg
  have hl : B₂.fams.length = B₁.fams.length := by simp only [Block.fams, List.length_append]; omega
  have hN : (allNames b₁).length = B₁.fams.length := by
    rw [← h₁.nested]; simp [allNames, RawBlock.typeNames]
  have eN : allNames b₂ = allNames b₁ := by rw [← nn₁, ← eT, ← split_names h₂ s₂ t₂.types]
  obtain ⟨f₁, c₁⟩ := reads_fresh h₁ hV₁ t₁.types
  obtain ⟨-, c₂⟩ := reads_fresh h₂ hV₂ t₂.types
  rw [eN] at c₂
  have zero {b : RawBlock} (hb : b.types ≠ []) : ∃ t, b.types[0]? = some t := ⟨_, List.getElem?_eq_getElem (List.length_pos_iff.2 hb)⟩
  obtain ⟨t, ht⟩ := zero t₁.types
  obtain ⟨t', ht', -, ety, efl, -⟩ := OneRecord.given_at hg ht
  have tp : t.params = b₁.params := congrArg (fun t : IndType => t.params) (OneRecord.type_own t₁.agrees.filled (List.mem_of_getElem? ht))
  have tp' : t'.params = b₂.params := congrArg (fun t : IndType => t.params) (OneRecord.type_own t₂.agrees.filled (List.mem_of_getElem? ht'))
  have hP : B₂.params = B₁.params := by
    obtain ⟨X, h3⟩ := h₁.params t ht
    obtain ⟨X', h4⟩ := h₂.params t' ht'
    rw [tp, ety, hp, ← tp', h4] at h3
    exact pis_prefix (by rw [← h₁.nparams, ← h₂.nparams]; exact (OneRecord.given_nparams hg).symm) h3
  -- the constructors, with the containers as types of their own
  have flat : ∀ (j : Nat) f f', B₁.fams[j]? = some f → B₂.fams[j]? = some f' → f.ctors.map ((B₁.flat (allNames b₁)).ctorType { f with name := (allNames b₁).getD j .anonymous, outer := none }) =
      f'.ctors.map ((B₂.flat (allNames b₁)).ctorType { f' with name := (allNames b₁).getD j .anonymous, outer := none }) := fun j f f' hf hf' => by
    have e1 := s₁.ctors
    have e2 := s₂.ctors
    dsimp only at e1 e2
    rw [nn₁] at e1
    rw [eT, nn₁, ← hp, ← e1] at e2
    have e3 := congrArg (·[j]?) e2
    have g : ∀ B : Block, (B.flat (allNames b₁)).own = B.fams.mapIdx fun j f => { f with name := (allNames b₁).getD j .anonymous, outer := none } := fun _ => rfl
    simp only [g, List.getElem?_map, List.getElem?_mapIdx, hf, hf', Option.map_some, Option.some.injEq] at e3
    exact e3.symm
  have texts : ∀ (j : Nat) f f', B₁.fams[j]? = some f → B₂.fams[j]? = some f' → f.ctors.length = f'.ctors.length ∧
      ∀ (i : Nat) c c', f.ctors[i]? = some c → f'.ctors[i]? = some c' → c'.fields.map (·.type) = c.fields.map (·.type) ∧ c'.indices = c.indices := fun j f f' hf hf' => by
    have e := flat j f f' hf hf'
    refine ⟨by simpa using congrArg List.length e, fun i c c' hc hc' => ?_⟩
    have e := congrArg (·[i]?) e
    simp only [List.getElem?_map, hc, hc', Option.map_some, Option.some.injEq] at e
    have clean {E : LeanRules.Env} (hE : Env.WF o E) {B : Block} (hB : Block.OK o E B) {f : Family} {c : LeanRules.Ctor} (hc₀ : ∀ c ∈ E.consts, c.name ∉ allNames b₁) (hf : B.fams[j]? = some f) (hc : c ∈ f.ctors) :
        ∀ a ∈ c.fields, ¬ a.type.Mentions (allNames b₁) := fun a ha => by
      obtain ⟨p, hp⟩ := List.getElem?_of_mem ha
      exact typed_clean hE hc₀ ((hB.ctors j f hf c hc).fields p a hp).typed
    exact flat_ctor hN hl f₁ hu hP rfl rfl rfl (clean hE₁ hB₁ c₁ hf (List.mem_of_getElem? hc)) (clean hE₂ hB₂ c₂ hf' (List.mem_of_getElem? hc')) e
  have hctors : b₁.ctors = b₂.ctors := OneRecord.ctors_eq t₁.agrees.filled t₂.agrees.filled hg fun s t t' ht ht' i k k' hk hk' => by
    obtain ⟨f, hf⟩ : ∃ f, B₁.own[s]? = some f := ⟨_, List.getElem?_eq_getElem (h₁.ntypes ▸ (List.getElem?_eq_some_iff.1 ht).1)⟩
    obtain ⟨f', hf'⟩ : ∃ f', B₂.own[s]? = some f' := ⟨_, List.getElem?_eq_getElem (h₂.ntypes ▸ (List.getElem?_eq_some_iff.1 ht').1)⟩
    have hF : B₁.fams[s]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1, hf]
    have hF' : B₂.fams[s]? = some f' := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf').1, hf']
    obtain ⟨-, p2, p3⟩ := h₁.types s t f ht hf
    obtain ⟨-, q2, q3⟩ := h₂.types s t' f' ht' hf'
    obtain ⟨c, hc⟩ : ∃ c, f.ctors[i]? = some c := ⟨_, List.getElem?_eq_getElem (p2 ▸ (List.getElem?_eq_some_iff.1 hk).1)⟩
    obtain ⟨c', hc'⟩ : ∃ c', f'.ctors[i]? = some c' := ⟨_, List.getElem?_eq_getElem (q2 ▸ (List.getElem?_eq_some_iff.1 hk').1)⟩
    rw [(p3 i k c hk hc).nfields, (q3 i k' c' hk' hc').nfields]
    simpa using (congrArg List.length ((texts s f f' hF hF').2 i c c' hc hc').1).symm
  have cnames : (B₁.own.flatMap fun f => f.ctors.map (·.name)) = B₂.own.flatMap fun f => f.ctors.map (·.name) := by
    rw [(reads_names h₁).2, (reads_names h₂).2, hctors]
  have heads : ∀ (j : Nat) f f', B₁.fams[j]? = some f → B₂.fams[j]? = some f' → f.name = f'.name ∧ f'.outer = f.outer ∧ f.ctors.map (·.name) = f'.ctors.map (·.name) := fun j f f' hf hf' => by
    by_cases hj : j < B₁.own.length
    · have g : B₁.own[j]? = some f := by rwa [Block.fams, List.getElem?_append_left hj] at hf
      have g' : B₂.own[j]? = some f' := by rwa [Block.fams, List.getElem?_append_left (hlo ▸ hj)] at hf'
      refine ⟨?_, by rw [hB₁.own f (List.mem_of_getElem? g), hB₂.own f' (List.mem_of_getElem? g')], ?_⟩
      · have e := (reads_names h₁).1.trans ((OneRecord.given_names hg).trans (reads_names h₂).1.symm)
        have e := congrArg (·[j]?) e
        simpa only [List.getElem?_map, g, g', Option.map_some, Option.some.injEq] using e
      · refine flatMap_split hlo (fun i a a' ha ha' => ?_) cnames j f f' g g'
        rw [List.length_map, List.length_map]
        exact (texts i a a' (by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]) (by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha').1, ha'])).1
    · have g : B₁.nested[j - B₁.own.length]? = some f := by rwa [Block.fams, List.getElem?_append_right (by omega)] at hf
      have g' : B₂.nested[j - B₁.own.length]? = some f' := by rwa [Block.fams, List.getElem?_append_right (by omega), ← hlo] at hf'
      have e := congrArg (·[j - B₁.own.length]?) eat
      simp only [List.getElem?_map, g, g', Option.map_some, Option.some.injEq] at e
      obtain ⟨ls, Ds, B₀, d, o, N⟩ := hB₁.nested _ f g
      obtain ⟨ls', Ds', B₀', d', o', N'⟩ := hB₂.nested _ f' g'
      obtain ⟨e1, e2⟩ := fam_at_name e (by rw [hP]) (by rw [o, o']; simp)
      obtain ⟨_, _, _, k₀⟩ := wf_ok hE₁ N.outer.1
      obtain ⟨_, _, _, k₀'⟩ := wf_ok hE₂ N'.outer.1
      have n1 := (inst_own (k₀.own d N.outer.2) o N.inst).1
      have n2 := (inst_own (k₀'.own d' N'.outer.2) o' N'.inst).1
      exact ⟨e1, e2, N.inst.ctors.1.trans ((T.ctors B₀ N.outer.1 B₀' N'.outer.1 d N.outer.2 d' N'.outer.2 (n1.symm.trans (e1.trans n2))).trans N'.inst.ctors.1.symm)⟩
  have F : AlikeFams E₁ B₁ B₂ := by
    refine ⟨hu, hP, ⟨hl.symm, fun j f f' hf hf' => ?_⟩⟩
    obtain ⟨e1, e2, e3⟩ := heads j f f' hf hf'
    refine ⟨e1.symm, e2, ?_, (texts j f f' hf hf').1, fun i c c' hc hc' => ?_⟩
    · obtain ⟨x, hx, _, -, -, d1⟩ := s₁.types j f hf
      obtain ⟨x', hx', _, -, -, d2⟩ := s₂.types j f' hf'
      rw [eT] at hx'
      cases hx.symm.trans hx'
      rw [← hp, hu, hP] at d2
      exact .trans (.symm d1) (defEq_swap K.closed K.levels T.back d2)
    · obtain ⟨g1, g2⟩ := (texts j f f' hf hf').2 i c c' hc hc'
      refine ⟨?_, g1, g2⟩
      have := congrArg (·[i]?) e3
      simpa only [List.getElem?_map, hc, hc', Option.map_some, Option.some.injEq, eq_comm] using this
  have S := F.sameLevels hE₁ hB₁ ((sorted_of hB₂).swap K.closed K.levels T.back)
  have flags {s : Nat} {f f' : Family} (hf : B₁.own[s]? = some f) (hf' : B₂.own[s]? = some f') : B₂.largeElim = B₁.largeElim ∧ f'.hasProj = f.hasProj ∧ f'.hasEta = f.hasEta := by
    obtain ⟨t, ht⟩ : ∃ t, b₁.types[s]? = some t := ⟨_, List.getElem?_eq_getElem (h₁.ntypes.symm ▸ (List.getElem?_eq_some_iff.1 hf).1)⟩
    obtain ⟨t', ht', -, -, efl, -⟩ := OneRecord.given_at hg ht
    have g := (h₁.types s t f ht hf).1.flags
    have g' := (h₂.types s t' f' ht' hf').1.flags
    have own {B : Block} {f : Family} (h : B.own[s]? = some f) : B.fams[s]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
    cases e1 : t.flags with
    | v320 i k p e l =>
      cases e1' : t'.flags with
      | v310 => rw [e1, e1'] at efl; cases efl
      | v320 i' k' p' e' l' =>
        simp only [FlagsOK, e1] at g
        simp only [FlagsOK, e1'] at g'
        obtain ⟨e2, e3, e4, -⟩ := g
        obtain ⟨e2', e3', e4', -⟩ := g'
        rw [e1, e1'] at efl
        simp only [Flags.chosen, Flags.v320.injEq] at efl
        obtain ⟨-, -, rfl, rfl, rfl⟩ := efl
        exact ⟨e4'.trans e4.symm, e3'.trans e3.symm, e2'.trans e2.symm⟩
    | v310 x =>
      cases e1' : t'.flags with
      | v320 => rw [e1, e1'] at efl; cases efl
      | v310 x' =>
        simp only [FlagsOK, e1] at g
        simp only [FlagsOK, e1'] at g'
        have hr : t'.isRec = true ↔ t.isRec = true := (h₂.isRec t' (List.mem_of_getElem? ht')).trans ((OneRecord.recursive_iff hg hctors).symm.trans (h₁.isRec t (List.mem_of_getElem? ht)).symm)
        have hr : t'.isRec = t.isRec := Bool.eq_iff_iff.2 hr
        have hp : f'.hasProj = f.hasProj := Bool.eq_iff_iff.2 (g'.1.trans ((S.canProj (own hf) (own hf')).symm.trans g.1.symm))
        have hL := (large_none t₁.agrees.filled (List.mem_of_getElem? ht)).2 ⟨x, e1⟩
        exact ⟨Bool.eq_iff_iff.2 (g'.2.2.trans ((hG.2 hL).symm.trans g.2.2.symm)), hp, Bool.eq_iff_iff.2 (g'.2.1.trans (by rw [hp, hr]; exact g.2.1.symm))⟩
  have hown : B₁.own.length > 0 := List.length_pos_iff.2 hB₁.nonempty
  exact ⟨F, (flags (List.getElem?_eq_getElem hown) (List.getElem?_eq_getElem (hlo ▸ hown))).1, ⟨hlo, fun s f f' hf hf' => (flags hf hf').2⟩⟩

end

/-! ### What is the same in the two records -/

/-- Recursors that differ in the name of a level parameter and in the spelling of equal terms, and in format 3.1.0 (`old`) in `k` and in whether they state
their rules, which are then right (`ReadsRec`). -/
structure SameRec (E : LeanRules.Env) (old : Prop) (R₁ R₂ : Recursor) : Prop where
  fields : { R₁ with params := [], type := .sort .zero, rules := [], k := false } = { R₂ with params := [], type := .sort .zero, rules := [], k := false }
  k : R₁.k = R₂.k ∨ old
  levels : R₁.params.length = R₂.params.length
  type : DefEq E R₁.params.length ([]) (tm R₁.params R₁.type) (tm R₂.params R₂.type)
  rules : Pts (fun r₁ r₂ : Soulgem.Rule => r₁.ctor = r₂.ctor ∧ r₁.nfields = r₂.nfields ∧ DefEq E R₁.params.length ([]) (tm R₁.params r₁.rhs) (tm R₂.params r₂.rhs)) R₁.rules R₂.rules ∨
    old ∧ (R₁.rules = [] ∨ R₂.rules = [])

/-- Records that differ in the spelling of their recursors, and in `isImpredicative` for a proposition whose fields are all proofs. -/
structure SameUnit (E : LeanRules.Env) (b₁ b₂ : RawBlock) : Prop where
  types : (b₁.types.map fun t => { t with flags := t.flags.chosen }) = b₂.types.map fun t => { t with flags := t.flags.chosen }
  flags : ∀ (s : Nat) t₁ t₂, b₁.types[s]? = some t₁ → b₂.types[s]? = some t₂ → t₁.flags ≠ t₂.flags → b₁.isLarge = none ∨
    ∃ B, .induct B ∈ E ∧ (∃ f ∈ B.own, f.name = t₁.name) ∧ B.level.AlwaysProp ∧ B.AllFields (·.level.AlwaysProp)
  ctors : b₁.ctors = b₂.ctors
  recs : Pts (SameRec E (b₁.isLarge = none)) b₁.recs b₂.recs

section
variable {find₁ find₂ : Name → Option RawBlock} {E₁ E₂ : LeanRules.Env} {b₁ b₂ : RawBlock} {B₁ B₂ : Block}
  (hV₁ : Env.WF o (.induct B₁ :: E₁)) (hV₂ : Env.WF o (.induct B₂ :: E₂)) (sw : Swaps E₂ E₁) (A : Alike E₁ B₁ B₂)
  (h₁ : ReadsBlock find₁ E₁ b₁ B₁) (h₂ : ReadsBlock find₂ E₂ b₂ B₂) (t₁ : Tidy find₁ b₁ B₁) (t₂ : Tidy find₂ b₂ B₂) (hg : b₁.given = b₂.given)
include hV₁ hV₂ sw A h₁ h₂ t₁ t₂ hg

theorem sameUnit : SameUnit (.induct B₁ :: E₁) b₁ b₂ := by
  have hp := OneRecord.given_params hg
  obtain ⟨hE₁, hB₁⟩ : Env.WF o E₁ ∧ Block.OK o E₁ B₁ := by cases hV₁ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨hE₂, hB₂⟩ : Env.WF o E₂ ∧ Block.OK o E₂ B₂ := by cases hV₂ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨K₁, R₁, I₁⟩ := whole _ hE₁
  obtain ⟨K, R, I⟩ := whole _ hV₁
  have hF : Forms E₁ B₂ := (forms_of hB₂).swap K₁.closed K₁.levels sw
  have S := swaps A hV₁ hF sw
  obtain ⟨minors, recName, ctorsAt⟩ := counts_alike A hV₁ hF
  have L := A.toAlikeFams.sameLevels hE₁ hB₁ ((sorted_of hB₂).swap K₁.closed K₁.levels sw)
  have fam₁ {i : Nat} {f : Family} (h : B₁.own[i]? = some f) : B₁.fams[i]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  have fam₂ {i : Nat} {f : Family} (h : B₂.own[i]? = some f) : B₂.fams[i]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  have hnn : b₁.nnested = b₂.nnested := by
    rw [← reads_nnested h₁, ← reads_nnested h₂]
    have h3 := A.fams.1
    have h4 := A.own.1
    simp only [Block.fams, List.length_append] at h3
    omega
  have types : ∀ (s : Nat) t₁, b₁.types[s]? = some t₁ → ∃ t₂ f f', b₂.types[s]? = some t₂ ∧ B₁.own[s]? = some f ∧ B₂.own[s]? = some f' ∧ t₁.name = t₂.name ∧ t₁.type = t₂.type ∧
      t₁.flags.chosen = t₂.flags.chosen ∧ (b₁.ctorsOf t₁.name).map (fun k => (k.name, k.type)) = (b₂.ctorsOf t₂.name).map fun k => (k.name, k.type) := fun s t₁ ht => by
    obtain ⟨t₂, h3, h4, h5, h6, h7⟩ := OneRecord.given_at hg ht
    exact ⟨t₂, _, _, h3, List.getElem?_eq_getElem (h₁.ntypes ▸ (List.getElem?_eq_some_iff.1 ht).1), List.getElem?_eq_getElem (h₂.ntypes ▸ (List.getElem?_eq_some_iff.1 h3).1), h4, h5, h6, h7⟩
  have hc : b₁.ctors = b₂.ctors := OneRecord.ctors_eq t₁.agrees.filled t₂.agrees.filled hg fun s t t' ht ht' i k k' hk hk' => by
    obtain ⟨t'', f, f', h3, hf, hf', -⟩ := types s t ht
    cases ht'.symm.trans h3
    obtain ⟨-, p2, p3⟩ := h₁.types s t f ht hf
    obtain ⟨-, q2, q3⟩ := h₂.types s t' f' ht' hf'
    obtain ⟨c, hc⟩ : ∃ c, f.ctors[i]? = some c := ⟨_, List.getElem?_eq_getElem (p2 ▸ (List.getElem?_eq_some_iff.1 hk).1)⟩
    obtain ⟨c', hc'⟩ : ∃ c', f'.ctors[i]? = some c' := ⟨_, List.getElem?_eq_getElem (q2 ▸ (List.getElem?_eq_some_iff.1 hk').1)⟩
    rw [(p3 i k c hk hc).nfields, (q3 i k' c' hk' hc').nfields]
    exact (((A.fams.2 s f f' (fam₁ hf) (fam₂ hf')).ctors.2 i c c' hc hc').length).symm
  refine ⟨?_, ?_, hc, ?_⟩
  · refine List.ext_getElem? fun s => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases h3 : b₁.types[s]? with
    | none =>
      have h4 : b₂.types[s]? = none := by
        rw [List.getElem?_eq_none_iff] at h3 ⊢
        rw [← OneRecord.given_length hg]; exact h3
      rw [h4]
    | some u₁ =>
      obtain ⟨u₂, f, f', h4, hf, hf', e1, e2, e3, e4⟩ := types s u₁ h3
      have o₁ := OneRecord.type_own t₁.agrees.filled (List.mem_of_getElem? h3)
      have o₂ := OneRecord.type_own t₂.agrees.filled (List.mem_of_getElem? h4)
      have hi : u₁.nindices = u₂.nindices := by
        rw [(h₁.types s u₁ f h3 hf).1.nindices, (h₂.types s u₂ f' h4 hf').1.nindices]
        exact (L.fams.2 s f f' (fam₁ hf) (fam₂ hf')).1
      have hr : u₁.isRec = u₂.isRec := Bool.eq_iff_iff.mpr ((h₁.isRec u₁ (List.mem_of_getElem? h3)).trans ((OneRecord.recursive_iff hg hc).trans (h₂.isRec u₂ (List.mem_of_getElem? h4)).symm))
      have hk : (b₁.ctorsOf u₁.name).map (·.name) = (b₂.ctorsOf u₂.name).map (·.name) := by
        simpa [Function.comp_def] using congrArg (List.map (·.1)) e4
      rw [h4]
      exact congrArg some ((IndType.mk.injEq ..).mpr ⟨OneRecord.const_ext e1
        ((congrArg (·.toConst.params) o₁).trans (hp.trans (congrArg (·.toConst.params) o₂).symm)) e2,
        (congrArg IndType.nparams o₁).trans ((OneRecord.given_nparams hg).trans (congrArg IndType.nparams o₂).symm), hi,
        (congrArg IndType.all o₁).trans ((OneRecord.given_names hg).trans (congrArg IndType.all o₂).symm),
        (congrArg IndType.ctors o₁).trans (hk.trans (congrArg IndType.ctors o₂).symm),
        (congrArg IndType.nnested o₁).trans (hnn.trans (congrArg IndType.nnested o₂).symm), hr,
        (congrArg IndType.isUnsafe o₁).trans (congrArg IndType.isUnsafe o₂).symm, e3⟩)
  · intro s u₁ u₂ h3 h4 hne
    obtain ⟨u, f, f', h4', hf, hf', -, -, e3, -⟩ := types s u₁ h3
    cases h4.symm.trans h4'
    have name : f.name = u₁.name := by
      have := congrArg (·[s]?) (reads_names h₁).1
      simpa [RawBlock.typeNames, hf, h3] using this
    have g := (h₁.types s u₁ f h3 hf).1.flags
    have g' := (h₂.types s u₂ f' h4 hf').1.flags
    cases g1 : u₁.flags with
    | v310 x => exact .inl ((large_none t₁.agrees.filled (List.mem_of_getElem? h3)).2 ⟨x, g1⟩)
    | v320 i k p e l =>
      refine .inr ⟨B₁, .head _, ⟨f, List.mem_of_getElem? hf, name⟩, ?_⟩
      cases g1' : u₂.flags with
      | v310 => rw [g1, g1'] at e3; cases e3
      | v320 i' k' p' e' l' =>
        simp only [FlagsOK, g1] at g
        simp only [FlagsOK, g1'] at g'
        obtain ⟨-, -, -, -, -, -, -, g2⟩ := g
        obtain ⟨-, -, -, -, -, -, -, g2'⟩ := g'
        rw [g1, g1'] at e3 hne
        simp only [Flags.chosen, Flags.v320.injEq] at e3
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e3
        cases i <;> cases i'
        · exact absurd rfl hne
        · simp only [ite_true, Bool.false_eq_true, ite_false] at g2 g2'
          have := Conn.always_equiv L.level g2'.1
          exact ⟨this, g2 this⟩
        · simp only [ite_true, Bool.false_eq_true, ite_false] at g2 g2'
          exact ⟨g2.1, L.fields (g2' ((alwaysProp_iff L.level).1 g2.1))⟩
        · exact absurd rfl hne
  · have hrn : b₁.recs.map (·.name) = b₂.recs.map (·.name) := by
      rw [t₁.agrees.recs, t₂.agrees.recs, hnn, OneRecord.given_names hg]
    refine ⟨by simpa using congrArg List.length hrn, fun i r r' hr hr' => ?_⟩
    have en : r.name = r'.name := by
      have := congrArg (·[i]?) hrn
      simpa [hr, hr'] using this
    have m := List.mem_of_getElem? hr
    have m' := List.mem_of_getElem? hr'
    obtain ⟨j, f, hj, p⟩ := h₁.recs r m
    obtain ⟨j', f', hj', q⟩ := h₂.recs r' m'
    have hn : ((LeanRules.Decl.induct B₁).consts.map (·.name)).Nodup := h₁.names ▸ (reads_nodup h₁ hV₁).1
    have hrec : (B₁.recConsts.map (·.name)).Nodup := by
      rw [LeanRules.Decl.consts, List.map_append] at hn; exact (List.nodup_append.1 hn).2.1
    have at_ : ∀ {j : Nat}, j < B₁.fams.length → (B₁.recConsts.map (·.name))[j]? = some (B₁.recName j) := fun h => by
      simp [Block.recConsts, List.getElem?_eq_getElem h]
    have ej : j = j' := by
      obtain ⟨l₁, h3⟩ := List.getElem?_eq_some_iff.1 (at_ (List.getElem?_eq_some_iff.1 hj).1)
      obtain ⟨l₂, h4⟩ := List.getElem?_eq_some_iff.1 (at_ (A.fams.1 ▸ (List.getElem?_eq_some_iff.1 hj').1))
      exact (List.getElem_inj hrec).1 (h3.trans ((p.name.symm.trans (en.trans (q.name.trans (recName j')))).trans h4.symm))
    subst ej
    have F := A.fams.2 j f f' hj hj'
    have hru : B₂.recUnivs = B₁.recUnivs := by unfold Block.recUnivs; rw [A.large, A.univs]
    have hlev : r.params.length = r'.params.length := by rw [p.levels, q.levels, hru]
    have hfl := OneRecord.given_flags hg
    obtain ⟨t, ht⟩ : ∃ t, b₁.types[0]? = some t := ⟨_, List.getElem?_eq_getElem (List.length_pos_iff.2 t₁.types)⟩
    have hK : b₁.isK = b₂.isK := OneRecord.isK_given hfl (OneRecord.given_length hg)
    have hL : b₁.isLarge = b₂.isLarge := OneRecord.isLarge_given hfl
    have o₁ := OneRecord.rec_own t₁.agrees.filled m
    have o₂ := OneRecord.rec_own t₂.agrees.filled m'
    have hk : r.k = r'.k ∨ b₁.isLarge = none := by
      have k₁ := congrArg Recursor.k o₁
      have k₂ := congrArg Recursor.k o₂
      simp only at k₁ k₂
      cases hv : b₁.isK with
      | some v => rw [hv] at k₁ hK; rw [← hK] at k₂; exact .inl (k₁.trans k₂.symm)
      | none =>
        cases e : t.flags with
        | v310 x => exact .inr ((large_none t₁.agrees.filled (List.mem_of_getElem? ht)).2 ⟨x, e⟩)
        | v320 => rw [RawBlock.isK, RawBlock.flags, List.head?_eq_getElem?, ht, Option.map_some, e] at hv; cases hv
    have mot {B : Block} : B.motives.length = B.fams.length := by simp [Block.motives]
    refine ⟨(Recursor.mk.injEq ..).mpr ⟨OneRecord.const_ext en rfl rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩, hk, hlev, ?_, ?_⟩
    · exact (congrArg Recursor.all o₁).trans ((OneRecord.given_names hg).trans (congrArg Recursor.all o₂).symm)
    · exact p.nparams.trans ((congrArg List.length A.params).symm.trans q.nparams.symm)
    · exact p.nindices.trans ((L.fams.2 j f f' hj hj').1.trans q.nindices.symm)
    · rw [p.nmotives, q.nmotives, mot, mot]; exact A.fams.1
    · rw [p.nminors, q.nminors, minors]
    · exact (congrArg Recursor.isUnsafe o₁).trans (congrArg Recursor.isUnsafe o₂).symm
    · have mem {b : RawBlock} {r : Recursor} (h : r ∈ b.recs) : r.toConst ∈ b.members := List.mem_append_right _ (List.mem_map_of_mem h)
      obtain ⟨c, hc, n₁, u₁, _, _, _, d₁⟩ := h₁.typed _ (mem m)
      obtain ⟨c', hc', n₂, u₂, _, _, _, d₂⟩ := h₂.typed _ (mem m')
      have up {B : Block} {E : LeanRules.Env} {c : LeanRules.Const} (h : c ∈ (LeanRules.Decl.induct B).consts) : c ∈ Env.consts (.induct B :: E) := by
        rw [Env.consts, List.flatMap_cons]; exact List.mem_append_left _ h
      obtain ⟨c'', hc'', n₃, u₃, d₃⟩ := S.consts c' (up hc')
      have hnV : ((Env.consts (.induct B₁ :: E₁)).map (·.name)).Nodup := by cases hV₁ with | cons _ _ h => exact h
      cases TE.name_inj hnV hc'' (up hc) (n₃.trans (n₂.trans (en.symm.trans n₁.symm)))
      have d₂ := defEq_swap K.closed K.levels S d₂
      rw [← u₃] at d₂ d₃
      have e : c.univs = r.params.length := u₁
      rw [e] at d₁ d₂ d₃
      exact .trans d₁ (.symm (.trans d₂ (.symm d₃)))
    · have pts (hl : r.rules.length = r'.rules.length) : Pts (fun r₁ r₂ : Soulgem.Rule => r₁.ctor = r₂.ctor ∧ r₁.nfields = r₂.nfields ∧
          DefEq (.induct B₁ :: E₁) r.params.length ([]) (tm r.params r₁.rhs) (tm r'.params r₂.rhs)) r.rules r'.rules := by
        refine ⟨hl, fun x y y' hy hy' => ?_⟩
        obtain ⟨a, c, e, a1, a2, a3, a4, a5, a6⟩ := p.rules x y hy
        obtain ⟨a', c', e', b1, b2, b3, b4, b5, b6⟩ := q.rules x y' hy'
        have C := F.ctors.2 x c c' a1 b1
        obtain ⟨⟨j₀, f₀, c₀⟩, hz⟩ : ∃ z, B₁.allCtors[a']? = some z := ⟨_, List.getElem?_eq_getElem (ctorsAt.1 ▸ (List.getElem?_eq_some_iff.1 b2).1)⟩
        obtain ⟨z1, z2, z3⟩ := ctorsAt.2 a' _ _ hz b2
        cases (show j = j₀ from z1)
        cases hj.symm.trans z2
        obtain ⟨_, hS, -, -⟩ := _root_.Main.data hV₁
        obtain ⟨_, _, hB⟩ := hS.blk
        cases TE.allCtors_uniq hB.fam_names a2 hz (C.name.symm.trans z3)
        obtain ⟨w1, -, w2, -⟩ := iota_alike A hV₁ hF a3 b3
        have hu : e.univs = r.params.length := by
          rw [Block.iotaEqns, List.getElem?_mapIdx, a2] at a3
          cases a3; exact p.levels.symm
        refine ⟨a4.trans (C.name.symm.trans b4.symm), a5.trans (C.length.symm.trans b5.symm), ?_⟩
        obtain ⟨_, _, _, d₁⟩ := a6
        obtain ⟨_, _, _, d₂⟩ := b6
        have d₂ := defEq_swap K.closed K.levels S d₂
        rw [w1] at d₂
        rw [← hu]
        exact .trans d₁ (.trans w2 (.symm d₂))
      cases hv : b₁.isLarge with
      | none =>
        rcases p.count with c₁ | ⟨c₁, -⟩
        · rcases q.count with c₂ | ⟨c₂, -⟩
          · exact .inl (pts (by rw [c₁, c₂]; exact F.ctors.1))
          · exact .inr ⟨rfl, .inr c₂⟩
        · exact .inr ⟨rfl, .inl c₁⟩
      | some v =>
        refine .inl (pts ?_)
        cases v with
        | false => rw [OneRecord.rec_rules t₁.agrees.filled m hv, OneRecord.rec_rules t₂.agrees.filled m' (hL ▸ hv)]
        | true =>
          have g₁ : r.params.length = b₁.params.length + 1 := (congrArg (fun r : Recursor => r.params.length) o₁).trans (OneRecord.recParams_length hv)
          have g₂ : r'.params.length = b₂.params.length + 1 := (congrArg (fun r : Recursor => r.params.length) o₂).trans (OneRecord.recParams_length (hL ▸ hv))
          rcases p.count with c₁ | ⟨-, c₁⟩
          · rcases q.count with c₂ | ⟨-, c₂⟩
            · rw [c₁, c₂]; exact F.ctors.1
            · rw [g₂, h₂.univs] at c₂; omega
          · rw [g₁, h₁.univs] at c₁; omega

end

/-! ### Any containers -/

/-- Without `Once`, the constructors are the same, and the types but for `numNested` and `isImpredicative`. -/
theorem sameOwn {find₁ find₂ : Name → Option RawBlock} {E₁ E₂ : LeanRules.Env} {b₁ b₂ : RawBlock} {B₁ B₂ : Block}
    (hV₁ : Env.WF o (.induct B₁ :: E₁)) (hV₂ : Env.WF o (.induct B₂ :: E₂)) (sw : Swaps E₂ E₁)
    (h₁ : ReadsBlock find₁ E₁ b₁ B₁) (h₂ : ReadsBlock find₂ E₂ b₂ B₂) (a₁ : b₁.Agrees) (a₂ : b₂.Agrees) (hne : b₁.types ≠ []) (hg : b₁.given = b₂.given) :
    b₁.ctors = b₂.ctors ∧ (b₁.types.map fun t => { t with nnested := 0, flags := t.flags.chosen }) = b₂.types.map fun t => { t with nnested := 0, flags := t.flags.chosen } := by
  have hp := OneRecord.given_params hg
  obtain ⟨hE₁, hB₁⟩ : Env.WF o E₁ ∧ Block.OK o E₁ B₁ := by cases hV₁ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨hE₂, hB₂⟩ : Env.WF o E₂ ∧ Block.OK o E₂ B₂ := by cases hV₂ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨K₁, R₁, I₁⟩ := whole _ hE₁
  have own₁ {u : IndType} (h : u ∈ b₁.types) : u.params = b₁.params := congrArg (fun t : IndType => t.params) (OneRecord.type_own a₁.filled h)
  have own₂ {u : IndType} (h : u ∈ b₂.types) : u.params = b₂.params := congrArg (fun t : IndType => t.params) (OneRecord.type_own a₂.filled h)
  have hu : B₂.univs = B₁.univs := by rw [← h₂.univs, ← h₁.univs, hp]
  have hP : B₂.params = B₁.params := by
    have ht := List.getElem?_eq_getElem (List.length_pos_iff.2 hne)
    obtain ⟨t', ht', -, ety, -, -⟩ := OneRecord.given_at hg ht
    obtain ⟨X, h3⟩ := h₁.params _ ht
    obtain ⟨X', h4⟩ := h₂.params t' ht'
    rw [own₁ (List.mem_of_getElem? ht), ety, hp, ← own₂ (List.mem_of_getElem? ht'), h4] at h3
    exact pis_prefix (by rw [← h₁.nparams, ← h₂.nparams]; exact (OneRecord.given_nparams hg).symm) h3
  have rest (t : Tree) : b₁.rest t = b₂.rest t := by unfold RawBlock.rest; rw [OneRecord.given_nparams hg]
  have types : ∀ (s : Nat) u₁, b₁.types[s]? = some u₁ → ∃ u₂ f f', b₂.types[s]? = some u₂ ∧ B₁.own[s]? = some f ∧ B₂.own[s]? = some f' ∧ u₁.name = u₂.name ∧ u₁.type = u₂.type ∧
      u₁.flags.chosen = u₂.flags.chosen ∧ (b₁.ctorsOf u₁.name).map (fun k => (k.name, k.type)) = (b₂.ctorsOf u₂.name).map fun k => (k.name, k.type) := fun s t₁ ht => by
    obtain ⟨t₂, h3, h4, h5, h6, h7⟩ := OneRecord.given_at hg ht
    exact ⟨t₂, _, _, h3, List.getElem?_eq_getElem (h₁.ntypes ▸ (List.getElem?_eq_some_iff.1 ht).1), List.getElem?_eq_getElem (h₂.ntypes ▸ (List.getElem?_eq_some_iff.1 h3).1), h4, h5, h6, h7⟩
  have hc : b₁.ctors = b₂.ctors := OneRecord.ctors_eq a₁.filled a₂.filled hg fun s t t' ht ht' i k k' hk hk' => by
    obtain ⟨t'', f, f', h3, hf, hf', en, -, -, ek⟩ := types s t ht
    cases ht'.symm.trans h3
    obtain ⟨-, p2, p3⟩ := h₁.types s t f ht hf
    obtain ⟨-, q2, q3⟩ := h₂.types s t' f' ht' hf'
    obtain ⟨c, hc⟩ : ∃ c, f.ctors[i]? = some c := ⟨_, List.getElem?_eq_getElem (p2 ▸ (List.getElem?_eq_some_iff.1 hk).1)⟩
    obtain ⟨c', hc'⟩ : ∃ c', f'.ctors[i]? = some c' := ⟨_, List.getElem?_eq_getElem (q2 ▸ (List.getElem?_eq_some_iff.1 hk').1)⟩
    obtain ⟨g, as, r₁⟩ := (p3 i k c hk hc).result
    obtain ⟨g', as', r₂⟩ := (q3 i k' c' hk' hc').result
    rw [(OneRecord.pair_at ek hk hk').2] at r₁
    have := OneRecord.cut_unique r₁ r₂
    rw [OneRecord.given_nparams hg] at this
    omega
  refine ⟨hc, List.ext_getElem? fun s => ?_⟩
  rw [List.getElem?_map, List.getElem?_map]
  cases h3 : b₁.types[s]? with
  | none =>
    have h4 : b₂.types[s]? = none := by
      rw [List.getElem?_eq_none_iff] at h3 ⊢
      rw [← OneRecord.given_length hg]; exact h3
    rw [h4]
  | some u₁ =>
    obtain ⟨u₂, f, f', h4, hf, hf', e1, e2, e3, e4⟩ := types s u₁ h3
    have o₁ := OneRecord.type_own a₁.filled (List.mem_of_getElem? h3)
    have o₂ := OneRecord.type_own a₂.filled (List.mem_of_getElem? h4)
    have r₁ := (h₁.types s u₁ f h3 hf).1
    have r₂ := (h₂.types s u₂ f' h4 hf').1
    have hi : u₁.nindices = u₂.nindices := by
      obtain ⟨_, -, -, d₁⟩ := r₁.type
      obtain ⟨_, -, -, d₂⟩ := r₂.type
      have d₂ := defEq_swap K₁.closed K₁.levels sw d₂
      rw [own₂ (List.mem_of_getElem? h4), ← hp, ← own₁ (List.mem_of_getElem? h3), ← e2, ← rest, hu, hP] at d₂
      have base : CtxOK E₁ B₁.univs B₁.params.reverse := by have := isTele_ctx .nil hB₁.params; rwa [List.append_nil] at this
      rw [r₁.nindices, r₂.nindices]
      exact (sorts_alike hE₁ base (.trans (.symm d₁) d₂) (isType_pis (hB₁.indices f (List.mem_append_left _ (List.mem_of_getElem? hf))) ⟨_, .sort hB₁.level⟩)).1
    have hr : u₁.isRec = u₂.isRec := Bool.eq_iff_iff.mpr ((h₁.isRec u₁ (List.mem_of_getElem? h3)).trans ((OneRecord.recursive_iff hg hc).trans (h₂.isRec u₂ (List.mem_of_getElem? h4)).symm))
    have hk : (b₁.ctorsOf u₁.name).map (·.name) = (b₂.ctorsOf u₂.name).map (·.name) := by
      simpa [Function.comp_def] using congrArg (List.map (·.1)) e4
    rw [h4]
    exact congrArg some ((IndType.mk.injEq ..).mpr ⟨OneRecord.const_ext e1
      ((congrArg (·.toConst.params) o₁).trans (hp.trans (congrArg (·.toConst.params) o₂).symm)) e2,
      (congrArg IndType.nparams o₁).trans ((OneRecord.given_nparams hg).trans (congrArg IndType.nparams o₂).symm), hi,
      (congrArg IndType.all o₁).trans ((OneRecord.given_names hg).trans (congrArg IndType.all o₂).symm),
      (congrArg IndType.ctors o₁).trans (hk.trans (congrArg IndType.ctors o₂).symm), rfl, hr,
      (congrArg IndType.isUnsafe o₁).trans (congrArg IndType.isUnsafe o₂).symm, e3⟩)

/-! ### Two files -/

/-- The declarations give Lean the same. -/
def SameGiven : Decl → Decl → Prop
  | .inductive ts cs rs, .inductive ts' cs' rs' => SameParts ⟨ts, cs, rs⟩ ⟨ts', cs', rs'⟩
  | d, d' => d = d'

/-- As in the units of a file (`Short.Given`). -/
def Whole (us : List Decl) : Prop := ∀ ts cs rs, Decl.inductive ts cs rs ∈ us → ts ≠ [] ∧ RawBlock.Agrees ⟨ts, cs, rs⟩

theorem Grown.members {E : LeanRules.Env} {us : List Decl} (h : Grown o E us) : ∀ {ts cs rs}, Decl.inductive ts cs rs ∈ us → ∀ m ∈ RawBlock.members ⟨ts, cs, rs⟩,
    ∃ T, HasType E m.params.length ([]) (tm m.params m.type) T := by
  induction h with
  | nil => exact fun h => nomatch h
  | @cons E us u d _ hs ih =>
    intro ts cs rs h m hm
    rcases List.mem_cons.1 h with rfl | h
    · cases hs with
      | block r =>
        obtain ⟨k, _, _, e, _, t, _⟩ := r.typed m hm
        exact ⟨_, hasType_mono (Sub.of fun _ => grow_up) (e ▸ t)⟩
    · obtain ⟨T, h⟩ := ih h m hm
      exact ⟨T, hasType_mono (Sub.of fun d hd => grow_up (.tail _ hd)) h⟩

theorem recordIn_mem {us : List Decl} {a : Name} {k : RawBlock} (h : recordIn us a = some k) : Decl.inductive k.types k.ctors k.recs ∈ us := by
  obtain ⟨u, hu, e⟩ := List.exists_of_findSome?_eq_some h
  cases u with
  | «inductive» ts cs rs =>
    dsimp only at e
    split at e
    · cases e; exact hu
    · cases e
  | _ => cases e

theorem recordIn_source : ∀ {us us' : List Decl}, List.Forall₂ SameGiven us us' → Whole us → Whole us' → ∀ a, (recordIn us a).map RawBlock.source = (recordIn us' a).map RawBlock.source
  | _, _, .nil, _, _, _ => rfl
  | u :: us, u' :: us', .cons h hs, w, w', a => by
    have ih := recordIn_source hs (fun ts cs rs h => w ts cs rs (.tail _ h)) (fun ts cs rs h => w' ts cs rs (.tail _ h)) a
    unfold recordIn at ih ⊢
    rw [List.findSome?_cons, List.findSome?_cons]
    cases u with
    | «inductive» ts cs rs =>
      cases u' with
      | «inductive» ts' cs' rs' =>
        have hn : ts.map (·.name) = ts'.map (·.name) := OneRecord.given_names h.1
        have e := RawBlock.source_iff.2 (OneRecord.same_source (w ts cs rs (.head _)).2.filled (w' ts' cs' rs' (.head _)).2.filled h.1)
        dsimp only
        rw [hn]
        by_cases ha : a ∈ ts'.map (·.name)
        · simp only [ha, ite_true, Option.map_some, e]
        · simp only [ha, ite_false]; exact ih
      | _ => cases h
    | _ => cases h; exact ih

/-- The blocks have no container twice. -/
def Onces (E : LeanRules.Env) : Prop := ∀ B, .induct B ∈ E → Once B

theorem tidy_of {E : LeanRules.Env} {us : List Decl} {ts cs rs} {B : Block} (hb : Grown o E us) (r : ReadsBlock (recordIn us) E ⟨ts, cs, rs⟩ B) (hV : Env.WF o (.induct B :: E))
    (w : Whole (.inductive ts cs rs :: us)) (hO : Once B) : Tidy (recordIn us) ⟨ts, cs, rs⟩ B := by
  obtain ⟨w1, w2⟩ := w ts cs rs (.head _)
  refine ⟨w2, w1, hO, fun c k hk => ?_⟩
  have m := recordIn_mem hk
  refine ⟨(w _ _ _ (.tail _ m)).1, unmark_record fun x hx => ?_⟩
  obtain ⟨T, h⟩ := hb.members m x.toConst (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx)))
  refine typed_clean (by cases hV; assumption) (fun c hc e => ?_) h
  refine (reads_nodup r hV).2 c hc ?_
  rw [List.mem_singleton.1 e]
  obtain ⟨t, ts', ht⟩ := List.exists_cons_of_ne_nil w1
  subst ht
  exact List.mem_append_right _ (List.mem_append_left _ (.head _))

theorem SameRec.mono {E V : LeanRules.Env} (s : Sub E V) {R R' : Recursor} {old : Prop} (h : SameRec E old R R') : SameRec V old R R' :=
  ⟨h.fields, h.k, h.levels, defEq_mono s h.type, h.rules.imp (fun h => ⟨h.1, fun i r r' e e' => have h := h.2 i r r' e e'; ⟨h.1, h.2.1, defEq_mono s h.2.2⟩⟩) id⟩

theorem SameUnit.mono {E V : LeanRules.Env} (s : ∀ d ∈ E, d ∈ V) {b b' : RawBlock} (h : SameUnit E b b') : SameUnit V b b' :=
  ⟨h.types, fun i t t' e e' n => (h.flags i t t' e e' n).imp id fun ⟨B, h⟩ => ⟨B, s _ h.1, h.2⟩, h.ctors, h.recs.1, fun i r r' e e' => (h.recs.2 i r r' e e').mono (Sub.of s)⟩

/-- Declarations that are the same, or records with the same given part that agree in all else that matters. -/
def SameDecl (E : LeanRules.Env) : Decl → Decl → Prop
  | .inductive ts cs rs, .inductive ts' cs' rs' => SameUnit E ⟨ts, cs, rs⟩ ⟨ts', cs', rs'⟩
  | d, d' => d = d'

theorem SameDecl.mono {E V : LeanRules.Env} (s : ∀ d ∈ E, d ∈ V) {u u' : Decl} (h : SameDecl E u u') : SameDecl V u u' := by
  cases u <;> cases u' <;> first | exact SameUnit.mono s h | exact h

theorem twins_plain {E₁ E₂ : LeanRules.Env} {d : LeanRules.Decl} (hd : ∀ B, d ≠ .induct B) (T : Twins E₁ E₂) (w₁ : Env.WF o (d :: E₁)) (w₂ : Env.WF o (d :: E₂)) :
    Twins (d :: E₁) (d :: E₂) := by
  refine ⟨swaps_cons T.to w₂, swaps_cons T.back w₁, fun B₁ h₁ B₂ h₂ => ?_⟩
  rcases List.mem_cons.1 h₁ with e | h₁
  · exact absurd e.symm (hd _)
  · rcases List.mem_cons.1 h₂ with e | h₂
    · exact absurd e.symm (hd _)
    · exact T.ctors B₁ h₁ B₂ h₂

theorem twins_block {find₁ find₂ : Name → Option RawBlock} {E₁ E₂ : LeanRules.Env} {b₁ b₂ : RawBlock} {B₁ B₂ : Block}
    (hV₁ : Env.WF o (.induct B₁ :: E₁)) (hV₂ : Env.WF o (.induct B₂ :: E₂)) (T : Twins E₁ E₂)
    (h₁ : ReadsBlock find₁ E₁ b₁ B₁) (h₂ : ReadsBlock find₂ E₂ b₂ B₂) (t₁ : Tidy find₁ b₁ B₁) (t₂ : Tidy find₂ b₂ B₂)
    (hf : ∀ c, (find₁ c).map RawBlock.source = (find₂ c).map RawBlock.source) (hG : SameParts b₁ b₂) :
    Twins (grow o (.induct B₁) E₁) (grow o (.induct B₂) E₂) ∧ SameUnit (.induct B₁ :: E₁) b₁ b₂ := by
  suffices W : Twins (.induct B₁ :: E₁) (.induct B₂ :: E₂) ∧ SameUnit (.induct B₁ :: E₁) b₁ b₂ ∧ Alike E₁ B₁ B₂ ∧ Alike E₂ B₂ B₁ ∧ SameLevels B₁ B₂ by
    obtain ⟨T, U, A, A', S⟩ := W
    refine ⟨?_, U⟩
    by_cases h : o = true ∧ B₁.level.AlwaysProp
    · rw [grow, grow, if_pos h, if_pos ⟨h.1, (alwaysProp_iff S.level).1 h.2⟩]
      refine ⟨swaps_proofs A' S.symm T.to, swaps_proofs A S T.back, fun X hX X' hX' => T.ctors X ?_ X' ?_⟩
      · exact (List.mem_cons.1 hX).resolve_left nofun
      · exact (List.mem_cons.1 hX').resolve_left nofun
    · rw [grow, grow, if_neg h, if_neg fun h' => h ⟨h'.1, (alwaysProp_iff S.level).2 h'.2⟩]
      exact T
  have hg := hG.1
  have A := alike_of hV₁ hV₂ T h₁ h₂ t₁ t₂ hf hG
  have A' := alike_of hV₂ hV₁ T.symm h₂ h₁ t₂ t₁ (fun c => (hf c).symm) hG.symm
  obtain ⟨hE₁, hB₁⟩ : Env.WF o E₁ ∧ Block.OK o E₁ B₁ := by cases hV₁ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨hE₂, hB₂⟩ : Env.WF o E₂ ∧ Block.OK o E₂ B₂ := by cases hV₂ with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨K₁, -, -⟩ := whole _ hE₁
  obtain ⟨K₂, -, -⟩ := whole _ hE₂
  refine ⟨⟨swaps A' hV₂ ((forms_of hB₁).swap K₂.closed K₂.levels T.to) T.to, swaps A hV₁ ((forms_of hB₂).swap K₁.closed K₁.levels T.back) T.back, fun X h X' h' f hf f' hf' e => ?_⟩,
    sameUnit hV₁ hV₂ T.back A h₁ h₂ t₁ t₂ hg, A, A', A.toAlikeFams.sameLevels hE₁ hB₁ ((sorted_of hB₂).swap K₁.closed K₁.levels T.back)⟩
  have name {b : RawBlock} {B : Block} {find : Name → Option RawBlock} {E : LeanRules.Env} (h : ReadsBlock find E b B) {f : Family} (hf : f ∈ B.own) : f.name ∈ b.typeNames := by
    rw [← (reads_names h).1]; exact List.mem_map_of_mem hf
  have en : b₁.typeNames = b₂.typeNames := OneRecord.given_names hg
  have all {b : RawBlock} {n : Name} (h : n ∈ b.typeNames) : n ∈ b.names := List.mem_append_left _ (List.mem_append_left _ h)
  rcases List.mem_cons.1 h with h | h <;> rcases List.mem_cons.1 h' with h' | h'
  · cases h; cases h'
    have hn : (B₁.own.map (·.name)).Nodup := by
      rw [(reads_names h₁).1]
      exact (List.nodup_append.1 (List.nodup_append.1 (reads_nodup h₁ hV₁).1).1).1
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hf'
    obtain ⟨g, hg⟩ : ∃ g, B₁.own[i']? = some g := ⟨_, List.getElem?_eq_getElem (A.own.1 ▸ (List.getElem?_eq_some_iff.1 hi').1)⟩
    obtain ⟨F, -⟩ := A.owns.2 i' g f' hg hi'
    have : i = i' := by
      obtain ⟨l₁, e₁⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨l₂, e₂⟩ := List.getElem?_eq_some_iff.1 hg
      exact (List.getElem_inj (h₀ := by simpa using l₁) (h₁ := by simpa using l₂) hn).1 (by simp only [List.getElem_map, e₁, e₂, e, F.name])
    subst this
    cases hi.symm.trans hg
    exact (ctors_map F.ctors fun _ _ C => C.name).symm
  · cases h
    exact ((reads_nodup h₂ hV₂).2 _ (own_const h' hf') (all (en ▸ e ▸ name h₁ hf))).elim
  · cases h'
    exact ((reads_nodup h₁ hV₁).2 _ (own_const h hf) (all (en.symm ▸ e.symm ▸ name h₂ hf'))).elim
  · exact T.ctors X h X' h' f hf f' hf' e

theorem grown_given {us₁ us₂ : List Decl} (hs : List.Forall₂ SameGiven us₁ us₂) : ∀ {E₁ E₂ : LeanRules.Env}, Grown o E₁ us₁ → Grown o E₂ us₂ → E₁.WF o → E₂.WF o → Whole us₁ → Whole us₂ →
    Onces E₁ → Onces E₂ → Twins E₁ E₂ ∧ List.Forall₂ (SameDecl E₁) us₁ us₂ := by
  induction hs with
  | nil =>
    intro _ _ b₁ b₂ _ _ _ _ _ _
    cases b₁; cases b₂
    exact ⟨⟨⟨nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun, nofun⟩, nofun⟩, .nil⟩
  | @cons u u' us us' h hs ih =>
    intro _ _ b₁ b₂ w₁ w₂ a₁ a₂ o₁ o₂
    cases b₁ with
    | @cons E₁ _ _ d b₁ s₁ =>
    cases b₂ with
    | @cons E₂ _ _ d' b₂ s₂ =>
    have mid {E : LeanRules.Env} {d : LeanRules.Decl} (w : Env.WF o (grow o d E)) : Env.WF o (d :: E) := by
      rcases grow_is o d E with e | ⟨B, -, -, -, e⟩ <;> rw [e] at w
      · exact w
      · cases w; assumption
    have low {E : LeanRules.Env} {d : LeanRules.Decl} (w : Env.WF o (grow o d E)) : Env.WF o E := by cases mid w; assumption
    have tl {u : Decl} {us : List Decl} (h : Whole (u :: us)) : Whole us := fun ts cs rs m => h ts cs rs (.tail _ m)
    obtain ⟨T, ih⟩ := ih b₁ b₂ (low w₁) (low w₂) (tl a₁) (tl a₂) (fun B h => o₁ B (grow_up (.tail _ h))) fun B h => o₂ B (grow_up (.tail _ h))
    have up : List.Forall₂ (SameDecl (grow o d E₁)) us us' := ih.imp fun _ _ h => h.mono fun _ h => grow_up (.tail _ h)
    have w₁ := mid w₁
    have w₂ := mid w₂
    cases s₁ with
    | block r₁ =>
      cases s₂ with
      | block r₂ =>
        obtain ⟨T', S⟩ := twins_block w₁ w₂ T r₁ r₂ (tidy_of b₁ r₁ w₁ a₁ (o₁ _ (grow_up (.head _)))) (tidy_of b₂ r₂ w₂ a₂ (o₂ _ (grow_up (.head _)))) (recordIn_source hs (tl a₁) (tl a₂)) h
        exact ⟨T', .cons (S.mono fun _ => grow_up) up⟩
      | _ => cases h
    | quot =>
      cases h; cases s₂
      have is {q : Bool} {E : LeanRules.Env} (w : Env.WF o (.quot q :: E)) : q = o := by cases w with | cons _ k _ => exact k.1
      cases is w₁; cases is w₂
      exact ⟨twins_plain (fun _ h => by cases h) T w₁ w₂, .cons rfl up⟩
    | _ => cases h; cases s₂; exact ⟨twins_plain (fun _ h => by cases h) T w₁ w₂, .cons rfl up⟩

/-- **The part of the declarations that Lean is given fixes what the rules judge,** in both formats. Two files state declarations with the same given part, in one
order, and no container has two places in a block. Then the two environments, each with all projections to proofs that the rules allow, judge the same, and the
records differ in no more than `SameUnit` leaves out. -/
theorem built_given {us₁ us₂ : List Decl} {E₁ E₂ : LeanRules.Env} (h : List.Forall₂ SameGiven us₁ us₂) (b₁ : Built E₁ us₁) (b₂ : Built E₂ us₂) (w₁ : E₁.WF o) (w₂ : E₂.WF o)
    (a₁ : Whole us₁) (a₂ : Whole us₂) (o₁ : Onces E₁) (o₂ : Onces E₂) : Twins (full o E₁) (full o E₂) ∧ List.Forall₂ (SameDecl (full o E₁)) us₁ us₂ := by
  have up {E : LeanRules.Env} (w : E.WF o) (h : Onces E) : Onces (full o E) := fun B hB => h B (((full_wf w).2.2.1 _ hB).resolve_right fun ⟨_, h, _⟩ => nomatch h)
  exact grown_given h (b₁.grown w₁) (b₂.grown w₂) (full_wf w₁).1 (full_wf w₂).1 a₁ a₂ (up w₁ o₁) (up w₂ o₂)

/-- In format 3.2.0 nothing is added. -/
theorem full_same : ∀ {E : LeanRules.Env}, E.WF false → full false E = E
  | [], _ => rfl
  | d :: E, w => by
    cases w with
    | cons w k _ =>
      have ih := full_same w
      cases d with
      | proofProjs => cases k.1
      | induct B => rw [full, ih, grow, if_neg fun h => nomatch h.1]; nofun
      | _ => exact congrArg _ ih

/-- The two environments prove the same. -/
theorem Twins.judge {E₁ E₂ : LeanRules.Env} (h : Twins E₁ E₂) (w₁ : E₁.WF o) (w₂ : E₂.WF o) {n : Nat} {Γ : Ctx} {e e' A : Term} :
    (HasType E₁ n Γ e A ↔ HasType E₂ n Γ e A) ∧ (DefEq E₁ n Γ e e' ↔ DefEq E₂ n Γ e e') := by
  obtain ⟨K₁, -, -⟩ := whole _ w₁
  obtain ⟨K₂, -, -⟩ := whole _ w₂
  exact ⟨⟨hasType_swap K₂.closed K₂.levels h.to, hasType_swap K₁.closed K₁.levels h.back⟩, defEq_swap K₂.closed K₂.levels h.to, defEq_swap K₁.closed K₁.levels h.back⟩

end Soulgem.Own

#print axioms Soulgem.Own.built_given
#print axioms Soulgem.Own.sameOwn
