module

public import Soulgem.Rules.Connect.Uniform
public import Soulgem.Rules.Connect.MembersOk
public import Soulgem.Rules.Connect.Follows

/-! What the file and the program show of a block beside its typing, and the clause `follows` of its containers. -/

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
  cases j <;> grind [apps, EqUpToLevels]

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

/-- The names of the block are new: the file declares no name twice. -/
theorem names_ok {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) :
    ((LeanRules.Env.consts (.induct (blockOf Φ r S F) :: E)).map (·.name)).Nodup := by
  rw [LeanRules.Env.consts, List.flatMap_cons, List.map_append, block_names Q.rules]
  refine List.nodup_append.2 ⟨Φ.names_nodup Q.decl, Q.built.ok.nodup, fun a ha b hb e => ?_⟩
  subst e
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  exact Q.new (Φ.home_of_declares Q.decl ha ▸ Q.built.only k hk)

/-- **The clause `follows` holds for every nested family of a block that the program accepts.** -/
theorem Seen.follows {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) (leads : ∀ B, .induct B ∈ E → BlockLeads Φ B) (hN : NotSelfArgs Φ r S)
    {Conv : Ctx → Term → Term → Prop} (conv : ConvForms Conv (blockOf Φ r S F)) {i j : Nat} {f : Family} (hf : (blockOf Φ r S F).nested[i]? = some f) {ls Ds B₀ g}
    (ho : f.outer = some (ls, Ds.map (·.instMany (blockOf Φ r S F).ownTypes))) (W : Own.InstWalk E (blockOf Φ r S F) j f ls Ds B₀ g) :
    FollowsBy Conv (blockOf Φ r S F) B₀ ls (Ds.map (·.instMany (blockOf Φ r S F).ownTypes)) := by
  obtain ⟨hB₀, hg, e, hl⟩ := W.block
  have h3 : (blockOf Φ r S F).fams[(blockOf Φ r S F).own.length + i]? = some f := by
    rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hf]
  rcases fams_from Q.rules h3 with ⟨_, _, -, h4, -⟩ | ⟨g', s, J, hk, -, hJ, -, h6, hs, h8, -⟩
  · grind [blockOf, ownFams]
  obtain ⟨b', B₁, gF, t, X, P⟩ := place Q.built Q.rules hJ hs
  have hn : f.name = gF.name := by
    rw [h8, (P.body.type s _ _ P.type P.fam).1]
    simp [famOf, DSkel.typeAt, h6, P.record, P.type]
  obtain ⟨rfl, -⟩ := own_unique Q.built.ok hB₀ P.block hg (List.mem_of_getElem? P.fam) (e.trans hn)
  obtain ⟨hs, hD⟩ := all_apps.1 (Q.nestJ h3 hk hJ P).levels.1
  have hw := W.levels
  rw [h8] at ho
  simp only [famOf, Option.some.injEq, Prod.mk.injEq] at ho
  rw [← ho.1] at hw ⊢
  have hl : (Ds.map (·.instMany (blockOf Φ r S F).ownTypes)).length = B₀.params.length := by simpa using hl
  rw [← ho.2] at hl ⊢
  refine follows_of Q.built.ok conv (blockLeads_ok Q) (leads B₀ hB₀) hB₀ own_none Q.nested (fun f' hf' g' hg' e' => ?_) hw hl hs (fun X hX => ?_) fun n hn => ?_
  · have h2 : f'.name ∈ r.typeNames := own_names Q.rules ▸ List.mem_map_of_mem hf'
    have h3 := Q.built.only _ (own_const hB₀ hg')
    simp only [e', home_type Q.decl h2] at h3
    exact Q.new h3
  · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
    refine All.subst (hD _ (List.mem_map_of_mem hY)) fun i => ?_
    rw [← ownTypes_eq Q.rules]
    cases h4 : (blockOf Φ r S F).ownTypes.reverse[i]? with
    | none => trivial
    | some X =>
      obtain ⟨f', hf', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_getElem? h4))
      rw [Option.getD_some, TE.own_at (own_none f' hf')]
      exact all_apps.2 ⟨Level.params_scoped, fun a ha => by simp only [LeanRules.Term.lst, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; trivial⟩
  · have h9 := hN J (List.mem_of_getElem? hJ)
    rw [P.record] at h9
    refine h9 n ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    obtain ⟨s', hs'⟩ := List.getElem?_of_mem hx
    have ht := List.getElem?_eq_getElem (P.body.ntypes ▸ (List.getElem?_eq_some_iff.1 hs').1)
    rw [(P.body.type s' _ _ ht hs').1]
    exact List.mem_map_of_mem (List.getElem_mem _)

end Soulgem.Conn
