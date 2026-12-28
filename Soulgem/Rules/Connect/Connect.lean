module

public import Soulgem.Rules.Connect.Uniform
public import Soulgem.Rules.Connect.MembersOk
public import Soulgem.Rules.Connect.Follows

/-! **The connection for blocks:** what the program shows of a block gives a block of the rules that reads the record. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift)

variable {o : Bool}

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

/-- **No container is among its own arguments beyond the place where it ends**, up to the spelling of levels. -/
def NotSelfArgs (Φ : Table) (r : RawBlock) (S : DSkel) : Prop :=
  ∀ J ∈ S.insts, NotSelf (recordOf Φ r J.head).typeNames (J.levels.map (lv r.params)) (J.params.map fun t => (tm r.params t).instMany (selves r S))

/-- `List T` meets the condition, and a container whose argument is the container at a lower level; a container with itself as its argument does not. -/
example {ls : List Level} : NotSelf ([`List]) ls ([.const `T ([])]) := fun n hn j l u _ hu h => by
  cases j with
  | zero =>
    cases hu
    obtain rfl := List.mem_singleton.1 hn
    cases l <;> simp_all [apps, EqUpToLevels]
  | succ j => cases hu

example : NotSelf ([`C]) ([.succ .zero]) ([.const `C ([.zero])]) := fun n _ j l u _ hu h => by
  cases j with
  | zero =>
    cases hu
    cases l with
    | zero => have := h.2 fun _ => 0; simp [Level.eval] at this
    | succ l => simp [apps, EqUpToLevels] at h
  | succ j => cases hu

example : ¬ NotSelf ([`C]) ([]) ([.const `C ([])]) := fun h => h `C (.head _) 0 0 _ (Nat.le_refl _) rfl ⟨rfl, fun _ => rfl⟩

/-- What the file and the program have to show of the block beside `Delivered`. -/
structure Beside (Φ : Table) (r : RawBlock) (S F : DSkel) : Prop where
  file : r.filled = r
  version : ∀ t ∈ r.types, t.flags.version = Φ.version
  notSelf : NotSelfArgs Φ r S

theorem wf_names : ∀ {E : LeanRules.Env}, LeanRules.Env.WF o E → (E.consts.map (·.name)).Nodup
  | _, .nil => .nil
  | _, .cons _ _ h => h

/-- The names of the block are new: the file declares no name twice. -/
theorem names_ok (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (rules Φ E) D c r S F Ms Gs) :
    ((LeanRules.Env.consts (.induct (blockOf Φ r S F) :: E)).map (·.name)).Nodup := by
  rw [LeanRules.Env.consts, List.flatMap_cons, List.map_append, block_names H]
  refine List.nodup_append.2 ⟨Φ.names_nodup hd, wf_names T.books.wf.choose_spec, fun a ha b hb e => ?_⟩
  subst e
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  exact hc (Φ.home_of_declares hd ha ▸ T.only k hk)

/-- The environment of the declarations `D`, with the ways of the fields of its blocks. -/
structure BuiltL (Φ : Table) (E : LeanRules.Env) (D : Set Name) : Prop extends Built Φ E D where
  leads : ∀ B, .induct B ∈ E → BlockLeads Φ B

section
variable (T : BuiltL Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (rules Φ E) D c r S F Ms Gs) (hN : NotSelfArgs Φ r S)
include T hd hc H hN

/-- **The clause `follows` holds for every nested family of a block that the program accepts.** -/
theorem follow_by {Conv : Ctx → Term → Term → Prop} (conv : ConvForms Conv (blockOf Φ r S F)) (h : Own.Walk E (blockOf Φ r S F)) : ∀ f ∈ (blockOf Φ r S F).nested, ∀ ls Ds B₀ g,
    f.outer = some (ls, Ds.map (·.instMany (blockOf Φ r S F).ownTypes)) → (∃ j, Own.InstWalk E (blockOf Φ r S F) j f ls Ds B₀ g) →
    FollowsBy Conv (blockOf Φ r S F) B₀ ls (Ds.map (·.instMany (blockOf Φ r S F).ownTypes)) := by
  rintro f hf ls Ds B₀ g ho ⟨_, W⟩
  have K := T.books
  obtain ⟨hB₀, hg, e, hl⟩ := W.block
  have h1 := (hasType_cnt K.levels (ctxOK_cnt K.levels (ownCtx_ok H T.toBuilt)) W.typed).1.scoped
  obtain ⟨hs, hD⟩ := all_apps.1 h1
  have hO : ∀ X ∈ (blockOf Φ r S F).ownTypes, X.LScoped (blockOf Φ r S F).univs := fun X hX => by
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hX
    rw [Family.at, h.own f' hf']
    refine all_apps.2 ⟨?_, fun a ha => by simp only [vars, List.mem_map] at ha; obtain ⟨_, -, rfl⟩ := ha; trivial⟩
    exact TE.scoped_params
  refine follows_of K conv (blockLeads_ok T.toBuilt hd hc H) (T.leads B₀ hB₀) hB₀ h (fun f' hf' g' hg' e' => ?_) W.levels (by simpa using hl) hs (fun X hX => ?_) ?_
  · have h2 : f'.name ∈ r.typeNames := own_names H ▸ List.mem_map_of_mem hf'
    have h3 := T.only _ (own_const hB₀ hg')
    simp only [e', home_type hd h2] at h3
    exact hc h3
  · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
    refine All.subst (hD Y hY) fun i => ?_
    cases h4 : (blockOf Φ r S F).ownTypes.reverse[i]? with
    | none => trivial
    | some X => exact hO X (List.mem_reverse.1 (List.mem_of_getElem? h4))
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    have hl : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
    have h3 : (blockOf Φ r S F).fams[(blockOf Φ r S F).own.length + i]? = some f := by
      rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hi]
    rcases fams_from H h3 with ⟨_, _, -, h4, -⟩ | ⟨g', s, J, -, -, hJ, -, h6, hs, h8, -⟩
    · omega
    obtain ⟨b', B₁, gF, t, X, P⟩ := place T.toBuilt H hJ hs
    have hn : f.name = gF.name := by
      rw [h8, (P.body.type s _ _ P.type P.fam).1]
      simp [famOf, DSkel.typeAt, h6, P.record, P.type]
    obtain ⟨rfl, -⟩ := own_unique K hB₀ P.block hg (List.mem_of_getElem? P.fam) (e.trans hn)
    have h9 := hN J (List.mem_of_getElem? hJ)
    rw [P.record] at h9
    rw [h8] at ho
    simp only [famOf, Option.some.injEq, Prod.mk.injEq] at ho
    rw [← ho.1, ← ho.2]
    refine fun n hn => h9 n ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    obtain ⟨s', hs'⟩ := List.getElem?_of_mem hx
    have ht := List.getElem?_eq_getElem (P.body.ntypes ▸ (List.getElem?_eq_some_iff.1 hs').1)
    rw [(P.body.type s' _ _ ht hs').1]
    exact List.mem_map_of_mem (List.getElem_mem _)

end

/-- **The block of the rules.** From an environment of the declarations `D` and what the program shows of the block `c`. -/
theorem block_ok (T : BuiltL Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (B : Beside Φ r S F) (H : Delivered (rules Φ E) D c r S F Ms Gs) :
    Block.OK Φ.version.legacy E (blockOf Φ r S F) ∧ Body r (blockOf Φ r S F) ∧ BlockLeads Φ (blockOf Φ r S F) := by
  have ⟨i, h1, h2⟩ := flags_ok H T.toBuilt hd hc B.file B.version
  have W := walk_of H T.toBuilt hd hc
  exact ⟨W.ok T.books.closed (fun f hf ls Ds B₀ g ho W' => followsBy_iff.2 (follow_by T hd hc H B.notSelf (convForms T.books T.regular T.inj W) W f hf ls Ds B₀ g ho W')) h1, body_ok hd hc H fun h3 => h1.predicative (h2 h3), blockLeads_ok T.toBuilt hd hc H⟩

end Soulgem.Conn
