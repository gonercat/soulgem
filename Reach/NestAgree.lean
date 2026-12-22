module

public import Reach.ElimK
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # The nested step's record at a closure's data is the prefix's -/
namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK


/-- `nestedE`'s user declaration, translation and block, without the families. -/
def nestedCore (r : Option (UDecl × Translated × SBlock × List Fam)) : Option (UDecl × Translated × SBlock) :=
  r.map fun x => (x.1, x.2.1, x.2.2.1)

def IndKClosed (P : Name → Prop) (E : List KDecl) : Prop :=
  ∀ c, P c → ∀ info, indKOf (E.map KDecl.decl) c = some info →
    (∀ J ∈ info.all, P J) ∧ Good P info.type ∧ ∀ ct ∈ info.ctors, Good P ct.2

def AuxHeadIn (rec : List RBlock) (a : Aux) : Prop :=
  ∃ C us, (headArgs a.key).1 = .const C us ∧ (RBlock.find rec C).isSome

def ReadersNone (km : Soulgem.SpecK.KMode) (core : Name → Bool) (E : List KDecl) (env : VEnv) (rec : List RBlock) (x : Name) : Prop :=
  defValOf E x = none ∧ (recViewG km core E rec).iota x = none ∧ (recViewG km core E rec).ctor x = none ∧
    (recViewG km core E rec).small x = false ∧ typeOfEnvV (recViewG km core E rec).small env x = none ∧
    siteOfAll km.prof core rec x = none ∧
    indOf rec x = none ∧ indKOf (E.map KDecl.decl) x = none

theorem nestedE_auxHeads {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedE km core n E env rec lps nps tys recs = some (ud, tr, b, fams)) : ∀ a ∈ tr.aux, AuxHeadIn rec a := by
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

theorem buildK_ctorNames {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {b : SBlock} {n : Nat} (h : buildK kp n look kv typeOf rec lps nps tys = some b) :
    b.types.map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)) := by
  unfold buildK at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨teles, hteles, _, _, _, _, types, htypes, _, _, _, _, rfl⟩ := h
  have hlen : teles.length = tys.length := by
    simpa using congrArg List.length
      (mapM_some_map (fun t => teleK (whnfK look kv _ (siteInfo kp kv.core rec) n) n [] t.type) (fun _ => ()) (fun _ => ())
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

theorem udOfK_ctorNames {kp : Soulgem.Spec.KProfile} {n : Nat} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {ud : UDecl} (h : udOfK kp n look kv typeOf rec lps nps tys = some ud) :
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

theorem nestedE_ctorNames {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedE km core n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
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

theorem nestedE_names {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedE km core n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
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
