import Soulgem.Rules.OwnShows
import Soulgem.Statement.TypedIff
import Soulgem.Theory.Gate.Derived

/-! An accepted file is typed by the rules in the words of the claim: `Own.Typed`. -/

namespace Soulgem.Rules

open Short (line value)

variable {f : File} {Φ : Table} {v : Version} {us : List Decl}

section
variable (hU : Short.Units f v us) (hl : Φ.lines = us.map line) (hv : Φ.version = v)
include hU hl hv

theorem heldRecord_in {V : LeanRules.Env} {ds : List Decl} (hs : ds ⊆ us) (hh : ∀ {c}, Holds Φ V c ↔ c ∈ ds.map fun u => (line u).1) : heldRecord Φ V = Own.recordIn ds := by
  funext a
  have some_of {b : RawBlock} (h : Own.recordIn ds a = some b) : heldRecord Φ V a = some b := by
    obtain ⟨u, hu, h⟩ := List.exists_of_findSome?_eq_some h
    cases u with
    | «inductive» ts cs rs =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨ha, rfl⟩ := h
      have hd := Short.unit_decl hU hl hv (hs hu)
      have e : Φ.home a = _ := (Short.home_iff hU hl hv (hs hu) a).1 (List.mem_append_left _ (List.mem_append_left _ ha))
      rw [heldRecord, if_pos (hh.2 (e ▸ List.mem_map.2 ⟨_, hu, rfl⟩)), Table.typeRecord, e, hd]
      exact if_pos ha
    | _ => cases h
  cases h : Own.recordIn ds a with
  | some b => exact some_of h
  | none =>
    cases h' : heldRecord Φ V a with
    | none => rfl
    | some b =>
      unfold heldRecord at h'
      split at h'
      · next h1 =>
        obtain ⟨u, hu, e⟩ := List.mem_map.1 (hh.1 h1)
        unfold Table.typeRecord at h'
        rw [← e, Short.unit_decl hU hl hv (hs hu)] at h'
        have h2 := List.findSome?_eq_none_iff.1 h u hu
        cases u with
        | «inductive» ts cs rs =>
          simp only [line, Option.ite_none_right_eq_some] at h'
          simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at h2
          exact absurd h'.1 h2
        | _ => cases h'
      · cases h'

theorem states_of {find : Lean.Name → Option RawBlock} {V : LeanRules.Env} (hf : heldRecord Φ V = find) {u : Decl} (hu : u ∈ us) {d : LeanRules.Decl}
    (h : Is Φ V (line u).1 (f.proofs (line u).1) d) : Own.States find V u d := by
  rw [Short.unit_value hU hu] at h
  simp only [Is, Short.unit_decl hU hl hv hu, hf] at h
  cases u with
  | «axiom» => obtain ⟨h1, rfl⟩ := h; exact .axiom h1
  | «def» => obtain ⟨h1, rfl⟩ := h; exact .def h1
  | «opaque» => obtain ⟨h1, _, e, rfl⟩ := h; cases e; exact .opaque h1
  | thm => obtain ⟨h1, _, e, rfl⟩ := h; cases e; exact .thm h1
  | quot => cases h; exact .quot
  | «inductive» => obtain ⟨B, rfl, h, -⟩ := h; exact .block h

theorem built_of {V : LeanRules.Env} {cs : List Lean.Name} (h : Lists Φ f.proofs V cs) (hc : ∀ c ∈ cs, c ∈ Φ.safe) :
    ∃ ds, Own.Built V ds ∧ ds ⊆ us ∧ ds.map (fun u => (line u).1) = cs := by
  induction h with
  | nil => exact ⟨_, .nil, nofun, rfl⟩
  | @cons V cs c d h hn _ _ hi ih =>
    obtain ⟨ds, h1, h2, rfl⟩ := ih fun c h => hc c (.tail _ h)
    obtain ⟨r, hd⟩ := safe_decl (hc c (.head _))
    obtain ⟨u, hu, e⟩ := Short.unit_of_decl hl hd
    obtain rfl : (line u).1 = c := congrArg Prod.fst e
    refine ⟨u :: ds, ?_, List.cons_subset.2 ⟨hu, h2⟩, rfl⟩
    have b := Own.Built.cons h1 (fun h => hn (List.mem_map.2 ⟨u, h, rfl⟩)) (states_of hU hl hv (heldRecord_in hU hl hv h2 h.holds) hu hi)
    rcases grow_is Φ.version.legacy d V with e | ⟨B, -, -, -, e⟩ <;> rw [e]
    · exact b
    · exact .proofs b
end

theorem Kepts.typed {B : Nat} (h : Kepts B f) : Own.Typed f := by
  obtain ⟨Φ, hp, -, H, -, -, hC, h, -⟩ := h
  have hpf : f.proofs = f.proof := hp.proofs
  obtain ⟨us, hU, hl⟩ := Short.units_of_holds hp.holds
  have hs {c} : c ∈ Φ.safe ↔ ∃ u ∈ us, (line u).1 = c := by simp [Table.safe, hl]
  refine ⟨_, us, hU, (Short.closed_iff hU hl rfl (List.Subset.refl _)).2 fun c hc a ha => ?_, fun S hS hc => ?_⟩
  · exact List.mem_map.2 (hs.1 (hC c (hs.2 (List.mem_map.1 hc)) a (hpf ▸ ha)))
  · obtain ⟨V, cs, U⟩ := h (fun c => c ∈ S.map fun u => (line u).1) (fun c h => hs.2 (by obtain ⟨u, h, e⟩ := List.mem_map.1 h; exact ⟨u, hS h, e⟩))
      fun c h a ha => (Short.closed_iff hU hl rfl hS).1 hc c h a (hpf ▸ ha)
    obtain ⟨ds, h1, h2, e⟩ := built_of hU hl rfl (hpf ▸ U.lists) fun c h => by
      obtain ⟨u, h, e⟩ := List.mem_map.1 ((U.mem c).1 h); exact hs.2 ⟨u, hS h, e⟩
    have key {S T : List Decl} (hS : S ⊆ us) (hT : T ⊆ us) (h : ∀ c, c ∈ S.map (fun u => (line u).1) → c ∈ T.map fun u => (line u).1) : ∀ u ∈ S, u ∈ T := fun u hu => by
      obtain ⟨w, h1, h2⟩ := List.mem_map.1 (h _ (List.mem_map.2 ⟨u, hu, rfl⟩))
      exact Short.unit_inj hU (hT h1) (hS hu) h2 ▸ h1
    exact ⟨V, ds, U.kept.wf, h1, fun u => ⟨key h2 hS (fun c h => (U.mem c).1 (e ▸ h)) u, key hS h2 (fun c h => e ▸ (U.mem c).2 h) u⟩⟩

end Soulgem.Rules

#print axioms Soulgem.Rules.Kepts.typed
