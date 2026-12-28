module

public import Soulgem.Rules.Truth.Acyc
public import Soulgem.Rules.Truth.ContainerSem

/-! The nested families of a block as instances of terms over the parameters and own types of their container. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)

universe u

/-! ### Names and the order of declarations -/

def declNames (d : Decl) : List Name := d.consts.map (·.name)
def envNames (E : Env) : List Name := E.consts.map (·.name)

theorem envNames_cons {d : Decl} {E : Env} : envNames (d :: E) = declNames d ++ envNames E := List.map_append

theorem mem_envNames {E : Env} {d : Decl} {c : Name} (hd : d ∈ E) (hc : c ∈ declNames d) : c ∈ envNames E := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
  exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨d, hd, hk⟩)

theorem decl_unique {E : Env} (hn : (envNames E).Nodup) {d d' : Decl} (hd : d ∈ E) (hd' : d' ∈ E) {c : Name}
    (hc : c ∈ declNames d) (hc' : c ∈ declNames d') : d = d' := by
  induction E with
  | nil => cases hd
  | cons e E ih =>
    rw [envNames_cons, List.nodup_append] at hn
    cases hd with
    | head =>
      cases hd' with
      | head => rfl
      | tail _ hd' => exact (hn.2.2 c hc c (mem_envNames hd' hc') rfl).elim
    | tail _ hd =>
      cases hd' with
      | head => exact (hn.2.2 c hc' c (mem_envNames hd hc) rfl).elim
      | tail _ hd' => exact ih hn.2.1 hd hd'

/-- The number of declarations up to the one that declares `c`. -/
def ordN : Env → Name → Nat
  | [], _ => 0
  | d :: E, c => if c ∈ declNames d then E.length + 1 else ordN E c

theorem ordN_le {E : Env} {c : Name} : ordN E c ≤ E.length := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons d E ih => simp only [ordN, List.length_cons]; split <;> omega

theorem ordN_append {E₁ E₀ : Env} (hn : (envNames (E₁ ++ E₀)).Nodup) {c : Name} (hc : c ∈ envNames E₀) : ordN (E₁ ++ E₀) c = ordN E₀ c := by
  induction E₁ with
  | nil => rfl
  | cons d E₁ ih =>
    rw [List.cons_append, envNames_cons, List.nodup_append] at hn
    have h1 : c ∈ envNames (E₁ ++ E₀) := by
      rw [envNames, Env.consts, List.flatMap_append, List.map_append]; exact List.mem_append_right _ hc
    rw [List.cons_append, ordN, ite_eq_right fun h => hn.2.2 c h c h1 rfl]
    exact ih hn.2.1

theorem own_declNames {B : Block} {f : Family} (hf : f ∈ B.own) : f.name ∈ declNames (.induct B) := by
  simp only [declNames, Decl.consts, Block.typeConsts, List.map_append, List.map_map, List.mem_append]
  exact .inl (.inl (List.mem_map.2 ⟨f, hf, rfl⟩))

/-! ### Constants of a term -/

section
variable {P : Name → Prop}

theorem consts_not_mentions {t : Term} {Ts : List Name} (h : Consts P t) (hm : ¬ t.Mentions Ts) : Consts (fun c => P c ∧ c ∉ Ts) t := by
  induction t with
  | var | sort | lit => trivial
  | const => exact ⟨h, hm⟩
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1 h.1 fun h => hm (.inl h), ih2 h.2 fun h => hm (.inr h)⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1 fun h => hm (.inl h), ih2 h.2.1 fun h => hm (.inr (.inl h)), ih3 h.2.2 fun h => hm (.inr (.inr h))⟩
  | proj _ _ _ ih => exact ⟨trivial, ih h.2 fun h => hm (.inr h)⟩

theorem loc_consts {C : Name → Nat → Prop} {n k : Nat} {t : Term} (h : Loc.{u} C n k t) : Consts (fun c => ∃ m, C c m) t := by
  induction t generalizing k with
  | var | sort | lit => trivial
  | const => exact ⟨_, h.1⟩
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ⟨trivial, ih h.2⟩
end

/-! ### Templates -/

theorem argσ_ge {As : List Term} {i : Nat} (h : As.length ≤ i) : argSub As i = .var (i - As.length) := by
  rw [argSub, List.getElem?_eq_none (by simpa using h)]; rfl

theorem atσ_shift {X Y : List Term} {p m k : Nat} {A : Term} (hm : m = X.length) (hk : k = Y.length + p) :
    atσ (X ++ Y) p (A.shift m k) = atσ Y p A := by
  subst hm hk
  rw [atσ, atσ, shift_subst]
  refine subst_congr fun i => ?_
  rw [upn_eq, upn_eq, upn_eq]
  split
  · split
    · rfl
    · rw [argσ_append, dite_eq_left (by omega)]
      have h2 := argσ_append (As := []) (Bs := Y) (i := i - p)
      rw [List.nil_append, dite_eq_left (by omega)] at h2
      rw [h2]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), argσ_append, dite_eq_right (by omega), argσ_ge (by omega), argσ_ge (by omega)]
    congr 2; omega

theorem instL_atσ {As : List Term} {p : Nat} {t : Term} {ls : List Level} : (atσ As p t).instL ls = atσ (As.map (·.instL ls)) p (t.instL ls) := by
  rw [atσ, atσ, instL_subst]
  refine subst_congr fun i => ?_
  rw [upn_eq, upn_eq]
  split
  · rfl
  · rw [instL_shift]
    congr 1
    rw [argSub, argSub, ← List.map_reverse, List.getElem?_map, List.length_map]
    cases As.reverse[i - p]? <;> rfl

/-- The families of `B₀` over its parameters and own types: own types are variables, nested families are written out. -/
structure Opened (E₀ : Env) (B₀ : Block) (O : List Term) : Prop where
  len : O.length = B₀.fams.length
  own : ∀ (k : Nat), k < B₀.own.length → O[k]? = some (.var (B₀.own.length - 1 - k))
  nested : ∀ (k : Nat) (f : Family) (ls : List Level) (Ds : List Term), B₀.own.length ≤ k → B₀.fams[k]? = some f → f.outer = some (ls, Ds) →
    ∃ Ds', O[k]? = some (apps (const f.name ls) Ds') ∧ Ds = Ds'.map (·.subst (argSub B₀.ownTypes))
  consts : ∀ A ∈ O, Consts (· ∈ envNames E₀) A

/-- A field type over the parameters, the own types and the earlier fields. -/
def tmpl (B₀ : Block) (O : List Term) (p : Nat) (A : Term) : Term := atσ O p (A.shift B₀.own.length (B₀.fams.length + p))

theorem exists_list {α : Type} {P : Nat → α → Prop} {n : Nat} (h : ∀ k, k < n → ∃ a, P k a) :
    ∃ l : List α, l.length = n ∧ ∀ k a, l[k]? = some a → P k a := by
  induction n with
  | zero => exact ⟨[], rfl, fun k a h => by cases h⟩
  | succ n ih =>
    obtain ⟨l, hl, h1⟩ := ih fun k hk => h k (by omega)
    obtain ⟨a, ha⟩ := h n (by omega)
    refine ⟨l ++ [a], by simp [hl], fun k b hb => ?_⟩
    by_cases hk : k < n
    · rw [List.getElem?_append_left (by omega)] at hb; exact h1 k b hb
    · rw [List.getElem?_append_right (by omega)] at hb
      have := (List.getElem?_eq_some_iff.1 hb).1
      simp only [List.length_singleton] at this
      obtain rfl : k = n := by omega
      rw [hl, Nat.sub_self] at hb; cases hb; exact ha

theorem ownTypes_length {B : Block} : B.ownTypes.length = B.own.length := List.length_map _

theorem close_tmpl {E₀ : Env} {B₀ : Block} {O : List Term} (hO : Opened E₀ B₀ O)
    (hn : ∀ (k : Nat) (f : Family), B₀.own.length ≤ k → B₀.fams[k]? = some f → ∃ ls Ds, f.outer = some (ls, Ds)) {p : Nat} {A : Term} :
    atσ B₀.ownTypes p (tmpl B₀ O p A) = B₀.close p A := by
  rw [tmpl, atσ_atσ, atσ_shift ownTypes_length.symm (by rw [List.length_map, hO.len]), close_atσ]
  congr 1
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_map]
  by_cases hk : k < B₀.fams.length
  · have hf := List.getElem?_eq_getElem hk
    rw [hf]
    by_cases hk' : k < B₀.own.length
    · rw [hO.own k hk']
      have hf' : B₀.own[k]? = some B₀.fams[k] := by rw [← hf, Block.fams, List.getElem?_append_left hk']
      simp only [Option.map_some, Term.subst, argSub]
      rw [List.getElem?_reverse (by rw [ownTypes_length]; omega), ownTypes_length,
        show B₀.own.length - 1 - (B₀.own.length - 1 - k) = k by omega, Block.ownTypes, List.getElem?_map, hf']
      rfl
    · obtain ⟨ls, Ds, h1⟩ := hn k _ (by omega) hf
      obtain ⟨Ds', h2, h3⟩ := hO.nested k _ ls Ds (by omega) hf h1
      rw [h2]
      simp only [Option.map_some, subst_apps, Term.subst]
      rw [Family.at, h1, ← h3]
  · rw [List.getElem?_eq_none (by have := hO.len; omega), List.getElem?_eq_none (by omega)]; rfl

/-- The arguments of a template: parameters, then the own types of the container. -/
def groupArgs (B₀ : Block) (ls : List Level) (Ds : List Term) : List Term := Ds ++ B₀.own.map fun g => apps (const g.name ls) Ds

theorem instAt_tmpl {E₀ : Env} {B₀ : Block} {O : List Term} (hO : Opened E₀ B₀ O) (ho : ∀ g ∈ B₀.own, g.outer = none)
    (hn : ∀ (k : Nat) (f : Family), B₀.own.length ≤ k → B₀.fams[k]? = some f → ∃ ls Ds, f.outer = some (ls, Ds)) {p : Nat} {A : Term}
    {ls : List Level} {Ds : List Term} (hl : ls.length = B₀.univs) (hd : Ds.length = B₀.params.length) :
    instAt ls Ds p (B₀.close p A) = atσ (groupArgs B₀ ls Ds) p ((tmpl B₀ O p A).instL ls) := by
  rw [instAt_atσ, ← close_tmpl hO hn, instL_atσ, atσ_atσ, groupArgs, Block.ownTypes, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun g hg => ?_
  have := at_inst (p := 0) (c := g.name) (ho g hg) hl hd
  rw [shift_zero, shift_zero, instAt_atσ] at this
  exact this
end OwnTheory
