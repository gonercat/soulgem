module

public import Soulgem.Rules.Truth.QuotStep

/-! An accepted environment with heights has a model. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

/-! ### Models -/

theorem exists_model [Bd] {E : Env} {o : Bool} (hE : E.WF o) (ha : StdAxioms E) (hc : Costs Bd.H E) :
    ∃ 𝓘 : Itps.{u}, Holds (fun M I => QuotSem (M := M) I) E 𝓘 := by
  induction hE with
  | nil =>
    refine ⟨fun _ _ _ => default, ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, fun 𝓘 _ => ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun⟩⟩
  | @cons E d _ hd hn ih =>
    cases d with
    | «axiom» c n A =>
      obtain ⟨𝓘, h⟩ := ih ha.2 hc.2
      rcases ha.1 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, o', rfl, h1, h2⟩
      · exact holds_propext h hc.1.1 hc.1.2 h1 h2 hn
      · exact holds_choice h hc.1.1 hc.1.2 h1 hn
      · exact holds_sound h hc.1.1 hc.1.2 h1 h2 hn
    | «def» c n A e =>
      obtain ⟨𝓘, h⟩ := ih ha hc.2
      have h1 := typed_value h hc.1
      exact ⟨_, holds_value h rfl h1.1 h1.2 (fun q hq => List.mem_singleton.1 hq) rfl nofun nofun hn⟩
    | «opaque» c n A e | «theorem» c n A e =>
      obtain ⟨𝓘, h⟩ := ih ha hc.2
      have h1 := typed_value h hc.1
      exact ⟨_, holds_value h rfl h1.1 h1.2 nofun rfl nofun nofun hn⟩
    | quot p =>
      obtain ⟨𝓘, h⟩ := ih ha hc.2
      exact ⟨_, holds_quot h hc.1.1 hc.1.2 hd.2 hn⟩
    | proofProjs B =>
      obtain ⟨𝓘, h⟩ := ih ha hc.2
      exact ⟨_, holds_proofs h hd.2.2 hn⟩
    | induct B =>
      obtain ⟨𝓘, h⟩ := ih ha hc.2
      obtain ⟨t, hx⟩ := hc.1
      exact ⟨_, holds_block h hd hx hn⟩

theorem room_zero [Bd] {m : Nat} (h : m + 3 ≤ Bd.N) : Room m fun _ => 0 := ⟨0, fun _ => Nat.zero_le _, by omega⟩

end OwnTheory
