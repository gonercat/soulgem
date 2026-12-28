module

public import Soulgem.Rules.OwnBlocks
public import Soulgem.Rules.OwnKernel
public import Soulgem.Rules.Connect.ArgsApart
public import Soulgem.Theory.Gate.Derived
public import Soulgem.Rules.OwnRelevels
public import Soulgem.Rules.Within.Costs
public import Soulgem.Rules.Within.Reads
public import Soulgem.Checker.Blocks.BlockRule

/-! The rule for blocks, over the rules within a budget. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level LevelsEquiv)
open Inj OwnTheory Conn

variable {Φ : Table}

theorem own_earlier {H : Heights} : (own Φ H).Earlier where
  levels w a b h hb := by obtain ⟨d, hd, e, -⟩ := h; exact (w.at_.file.records d hd b (e ▸ hb)).1
  record w a b h hb := by obtain ⟨d, hd, e, -⟩ := h; exact (w.at_.file.records d hd b (e ▸ hb)).2

/-- What the reader of the file ensures of every block. -/
structure Read (Φ : Table) : Prop where
  filled : ∀ q b, (q, .block b) ∈ Φ.lines → b.filled = b
  version : ∀ q b, (q, .block b) ∈ Φ.lines → ∀ t ∈ b.types, t.flags.version = Φ.version

theorem _root_.Soulgem.Passed.read {f : File} (h : Passed f Φ) : Read Φ := ⟨h.filled, fun _ _ => h.block_version⟩

theorem beside_ok (hR : Read Φ) {c : Lean.Name} {r : RawBlock} (hd : Φ.decl c = some (.block r)) {D : Set Lean.Name} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}
    {Y : Judgements Φ} (Z : Soulgem.Delivered Y D c r S F Ms Gs) : Beside Φ r S F :=
  have hm := Φ.mem_of_decl hd
  ⟨hR.filled _ _ hm, hR.version _ _ hm, notSelf_ok Z⟩

open Classical in
theorem reads_block {H : Lean.Name → Nat} {V : LeanRules.Env} {c : Lean.Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}
    (Q : Met Φ H V c r S F Ms Gs) (hv : ∀ t ∈ r.types, t.flags.version = Φ.version) :
    Own.ReadsBlock (heldRecord Φ V) V r (Conn.blockOf Φ r S F) := by
  have e : heldRecord Φ V = Φ.recordAt fun a => if Holds Φ V a then some 0 else none := by
    funext a
    unfold heldRecord Table.recordAt Table.typeRecord
    by_cases h : Holds Φ V (Φ.home a) <;> simp only [h, ite_true, ite_false, Option.isSome_some, Option.isSome_none] <;> rfl
  rw [e]
  exact Q.reads hv (fun a ha => by simp [ha]) (by simp [Q.new])

/-- What a run shows of a block extends every environment that has what the block refers to. -/
theorem own_block (hP : Φ.Proper) (hR : Read Φ) {D : Bounds} {c : Lean.Name} {r : RawBlock} (hd : Φ.decl c = some (.block r))
    (h : ∀ w : World (own Φ (D.heights Φ)), w.Declares (ext Φ c none) → ¬ (own Φ (D.heights Φ)).Declared w.at_ c → ∃ S F Ms Gs,
      Soulgem.Delivered (Worlds.says ⟨own Φ (D.heights Φ), D.At Φ c⟩) (Needs (own Φ (D.heights Φ)) c \ {c}) c r S F Ms Gs) : OwnOk Φ (D.heights Φ) c none := by
  intro V K low hu hn
  have hc : Φ.home c = c := Table.Proper.home_self hP hd
  let w : World (own Φ (D.heights Φ)) :=
    ⟨⟨V, K.steps, K.typed, K.file, D.height Φ c + 2, Nat.add_le_add_right (Nat.le_add_right _ _) 2, low, r.params.length, [], trivial, nameLevel r.params, nameLevel_scoped, fun _ => .var 0⟩⟩
  have hw : w.Declares (ext Φ c none) := fun a ha => by
    obtain ⟨k, hk, e, hh⟩ := hu a ha
    exact ⟨k, hk, e, Nat.add_le_add_right hh 2⟩
  obtain ⟨S, F, Ms, Gs, X⟩ := h w hw fun ⟨k, hk, e, _⟩ => hn ⟨k, hk, e⟩
  have hD : ∀ a ∈ Needs (own Φ (D.heights Φ)) c \ {c}, ∃ d ∈ V.consts, Φ.home d.name = a ∧ D.height Φ d.name + 2 ≤ D.height Φ c + 2 := fun a ha =>
    ha.1.elim (fun e => absurd e ha.2) fun h => h w hw
  have R := ownReads (Φ := Φ) (ps := r.params) (D := Needs (own Φ (D.heights Φ)) c \ {c}) (D' := {a | Holds Φ V a}) (At := D.At Φ c) K.steps K.typed K.file (Nat.add_le_add_right (Nat.le_add_right _ _) 2) low
    (fun a ha => have ⟨d, h1, h2, _⟩ := hD a ha; ⟨d, h1, h2⟩) (fun w' _ e2 e3 => by
    have e : D.height Φ c = D.line c := congrArg D.line hc
    have e2 : w'.at_.M = D.line c + 2 := e2.trans (congrArg (· + 2) e)
    refine ⟨by rw [e2], fun u => ?_⟩
    rw [e2, e3, show D.line c + 2 + 1 - (D.line c + 2) = 1 by omega]
    intro b v hv
    unfold nameLevel; split
    · exact hv _
    · exact Nat.zero_le _) hD
  have Y := delivered_reads R hn X
  have Q : Met Φ (D.height Φ) V c r S F Ms Gs := ⟨K, hP, hd, hn, Y, delivered_reads (R.le (within_le (Inj.ready K.steps K.typed).cl K.steps.keys)) hn X, beside_ok hR hd Y⟩
  refine ⟨_, K.cons hP hd (Q.stands fun a ha ne => hu a ?_) hn ?_ Q.declJ Q.fits.1 ⟨_, Q.costs⟩ ?_, ?_⟩
  · simp only [ext, hd]; exact ⟨ha, ne⟩
  · have := Q.names
    rw [LeanRules.Env.consts, List.flatMap_cons, List.map_append] at this
    exact (List.nodup_append.1 this).1
  · obtain ⟨k, hk⟩ := (Q.stands fun a ha ne => hu a (by simp only [ext, hd]; exact ⟨ha, ne⟩)).ne
    exact K.blocks.block (fun k hk => Q.const_home hk) ⟨k, hk⟩ hd Q.fits.2.1 Q.fits.2.2
  · simp only [Is, hd]
    exact ⟨_, rfl, reads_block Q (hR.version _ _ (Φ.mem_of_decl hd)),
      fun e => fixed_nat Q.rules Q.fits.2.1 e (Φ.home_of_declares hd (by subst e; simp [RawDecl.declares, RawBlock.names, natRaw])), fun e => fixed_false Q.rules Q.fits.2.1 e⟩

/-- **The rules within the bounds `D` accept a block that a run shows.** -/
theorem ownKernel_blocks (hP : Φ.Proper) (hR : Read Φ) (D : Bounds) : (ownKernel hP D).Blocks where
  relevels c := own_relevels D c
  earlier := own_earlier
  accept hd h := own_block hP hR hd h

end Soulgem.Rules

#print axioms Soulgem.Rules.ownKernel_blocks
