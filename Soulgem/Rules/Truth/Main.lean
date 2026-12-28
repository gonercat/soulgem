module

public import Soulgem.Rules.Truth.QuotStep

/-! An accepted environment with heights has a model. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model
open Inj TE

universe u

/-! ### Models -/

theorem exists_model [Bd] {E : Env} (hE : Steps Bd.base E) (hl : Lows Bd.base E) (ha : StdAxioms E) : ∃ 𝓘 : Itps.{u}, Holds (fun M I => QuotSem (M := M) I) E 𝓘 := by
  induction hE with
  | nil => exact ⟨fun _ _ _ => default, fun 𝓘 _ => ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun⟩⟩
  | @cons E d hS hT hd hn ih =>
    cases d with
    | «axiom» c n A =>
      obtain ⟨𝓘, h⟩ := ih hl.2 ha.2
      rcases ha.1 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, o', rfl, h1, h2⟩
      · exact holds_propext h hT hS.keys hl.1 hd h1 h2 hn
      · exact holds_choice h hT hS.keys hl.1 hd h1 hn
      · exact holds_sound h hT hS.keys hl.1 hd h1 h2 hn
    | «def» c n A e =>
      obtain ⟨𝓘, h⟩ := ih hl ha
      exact ⟨_, holds_value h hT hS.keys rfl hd.2 (fun q hq => List.mem_singleton.1 hq) rfl nofun nofun hn⟩
    | «opaque» c n A e | «theorem» c n A e =>
      obtain ⟨𝓘, h⟩ := ih hl ha
      exact ⟨_, holds_value h hT hS.keys rfl hd.2 nofun rfl nofun nofun hn⟩
    | quot p =>
      obtain ⟨𝓘, h⟩ := ih hl.2 ha
      exact ⟨_, holds_quot h hl.1 (fun c hc => Nat.le_of_eq (congrArg (· + 2) (hd.2.1 c hc).symm)) hd.1 hn⟩
    | proofProjs B =>
      obtain ⟨𝓘, h⟩ := ih hl ha
      exact ⟨_, holds_proofs h hd.2.1⟩
    | induct B =>
      obtain ⟨𝓘, h⟩ := ih hl ha
      obtain ⟨t, Con, hb⟩ := (hS.cons hT hd hn).blk
      exact ⟨_, holds_block h hb⟩

theorem room_zero [Bd] {m : Nat} (h : m + 3 ≤ Bd.N) : Room m fun _ => 0 := ⟨0, fun _ => Nat.zero_le _, by omega⟩

end OwnTheory
