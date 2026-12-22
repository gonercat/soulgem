module

public import Sgcheck.U.Walk
public import Sgcheck.U.PiInjMeta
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

/-! # `PiInjK` from the walk (D1) -/

namespace Sgcheck.U.Walk
open Lean Lean4Lean Soulgem Soulgem.Core Soulgem.Spec Soulgem.Nested Soulgem.BlockModel Soulgem.SpecK Lean4Lean.VEnv
  Lean4Lean.VEnv.Glued

theorem walk_of_checkEnvKR (hO : Owed km) {env : VEnv} {rec : List RBlock}
    (h : CheckEnvKR km env rec) : ∃ tbl, Inv0 km.prof tbl env ∧ PlainIn km.prof tbl rec env := by
  have typing : ∀ {env : VEnv}, TypingEnvKR km env rec → ∃ tbl, Inv0 km.prof tbl env ∧ PlainIn km.prof tbl rec env :=
    fun ⟨_, _, _, _, hA, hL⟩ => let ⟨tbl, h, hW⟩ := walk_of_admitsK hO hA
      ⟨tbl, Inv0.litsPre hL h, hW.plain.mono (fun _ => id) (le_litsPre hL)⟩
  rcases h with h | ⟨env₀, b, h0, hT, hw⟩ | hS | hS
  · exact typing h
  · obtain ⟨tbl, h1, hp⟩ := typing h0
    exact ⟨tbl, Inv0.types b.types h1 hT hw, hp.mono (fun _ => id) (le_withTypes hw)⟩
  · obtain ⟨_, E, envP, env₀, env', envπ, env₁, env₂, lps, nps, tys, recs, n, b, gs, hA, hp, hR, h1, h2, hgs, hty⟩ := hS
    obtain ⟨tbl, hI, hW⟩ := walk_of_admitsK hO hA
    have hP := hW.plain
    obtain ⟨-, -, -, -, -, -, -, -, hpre, -, -⟩ := id hp
    obtain ⟨tbl', hs, hI'⟩ := hO.plainStage hA (Inv0.litsPre hpre hI) hp hR h1 h2 hgs hty
    exact ⟨tbl', hI', hP.mono hs ((le_litsPre hpre).trans ((le_withTypes h1).trans
      (((addFold_spec h2).2.2.1).trans (typed_le hty))))⟩
  · obtain ⟨_, E, envP, env₀, env', envπ, lps, nps, tys, recs, n, ud, b, tr, fams, gs, hA, hp, hgs, hty, hD, hRef, hExt⟩ := hS
    obtain ⟨tbl, hI, hW⟩ := walk_of_admitsK hO hA
    have hP := hW.plain
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpre, -, -⟩ := id hp
    obtain ⟨tbl', hs, hI'⟩ := hO.nestedStage hA (Inv0.litsPre hpre hI) (hW.mono (fun _ => id) (le_litsPre hpre)) hp hgs hty hD hRef hExt
    exact ⟨tbl', hI', hP.mono hs ((le_litsPre hpre).trans (typed_le hty))⟩

theorem metaK_of_walk (hO : Owed km) : ∀ env, CheckEnvK km env → MetaK env := by
  intro env ⟨rec, h⟩
  obtain ⟨tbl, hI, -⟩ := walk_of_checkEnvKR hO h
  exact metaK_of_injChain (injChain_of_staged hI.ord hI.ok) hI.ord.ordered

theorem nonempty_names : ∀ t ∈ Core.nonemptyBlock.types, t.name = `Nonempty := by decide

theorem formerInjK_of_walk (hO : Owed km) : FormerInjK km := by
  intro env rec hE S ⟨b, hb, ⟨t, ht, hS⟩, hne⟩
  obtain ⟨tbl, hI, hp⟩ := walk_of_checkEnvKR hO hE
  have hbne : b ≠ Core.nonemptyBlock := by
    rintro rfl; exact hne (hS ▸ nonempty_names t ht)
  obtain ⟨hk, hBA⟩ := hp b hb hbne
  have N : BlockNames b := BlockAt.names hBA
  obtain ⟨d, hd, hdt⟩ := List.getElem_of_mem ht
  have hdn : d < b.ntypes := hd
  have hname : (b.types[d]!).name = S := by rw [getElem!_pos b.types d hd, hdt]; exact hS
  subst hname
  have hmem := types_mem hdn
  obtain ⟨env₀, envT, env₂, env₃, hwb, hwt, h2, h3, hle⟩ := hBA
  have hTE : envT ≤ env := ((addFold_spec h2).2.2.1).trans (((addFold_spec h3).2.2.1).trans hle)
  have hle0 : env₀ ≤ env := (le_withTypes hwt).trans hTE
  have hc : env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩ := by
    rw [withTypes_eq] at hwt
    have hx : ((b.types[d]!).name, ({ uvars := b.uvars, type := (b.types[d]!).type } : VConstant)) ∈ typeConsts b :=
      List.mem_map.2 ⟨_, hmem, rfl⟩
    exact hTE.1 (addFold_get hwt hx)
  have htys : DefEqTy env b.uvars [] (b.types[d]!).type
      (Spec.forallTel (b.params ++ (b.types[d]!).indices) (.sort b.level)) :=
    let ⟨u, hu⟩ := (hwb.types _ hmem).2
    ⟨u, VEnv.IsDefEq.mono hle0 hu⟩
  have hS' : (b.types[d]!).name ∈ (Kind.block km.prof b).names := by
    simp only [Kind.block, List.mem_append]
    exact .inl (.inl (List.mem_map_of_mem hmem))
  intro U Γ ls ls' as as' u hΓ hX
  exact injAt_of_staged hI.ord hI.ok hk hS' (fun K O ls => blockRows_type N hdn O ls) hc htys hΓ hX

theorem piInjK_of_walk (hO : Owed km) : PiInjK km :=
  ⟨metaK_of_walk hO, formerInjK_of_walk hO⟩

end Sgcheck.U.Walk
