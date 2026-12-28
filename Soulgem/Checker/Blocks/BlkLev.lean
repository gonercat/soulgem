module

public import Soulgem.Checker.Blocks.BlkOk
public import Soulgem.Checker.Records.Lev

@[expose] public section

namespace Soulgem.R.Blk

open Levels

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {nm pn : Nat → Name} {P : Fn → Stmt} {n : Nat}

theorem leqv_step (hP : ∀ f ∈ ops, P f = Levels.prog f) (hT : Fits nm pn B) (inj : Function.Injective pn) : LeqvSpec B P n := by
  intro m G a b x y h ha hb
  obtain ⟨s, ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨t, hb⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨h1, rfl⟩ := sort_some (hT.has h.tabs) ha
  obtain ⟨h2, rfl⟩ := sort_some (hT.has h.tabs) hb
  refine wp_mono (runs_in hP (by decide) (leqv_level (hT.has h.tabs).lists.lev inj h1 h2)) ?_
  rintro m' r ⟨rfl, -, h3⟩
  exact ⟨rfl, fun h4 => ⟨_, _, ha, hb, h3.mp h4⟩⟩

theorem lle_step {C : Fixed Φ} [Tabs C.B] (H : RecHost nm C) (hP : ∀ f ∈ ops, P f = Levels.prog f) (hT : Fits nm pn C.B)
    (inj : Function.Injective pn) : LleSpec C.B P n := by
  intro m G a b x u h ha
  obtain ⟨h1, h2⟩ := sort_some (hT.has h.tabs) ha
  cases h2
  refine ⟨fun v y hb => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := sort_some (hT.has h.tabs) hb
    cases h4
    exact wp_mono (runs_in hP (by decide) (lle_level (hT.has h.tabs).lists.lev inj h1 h3)) fun _ _ ⟨h4, _, h5⟩ => ⟨h4, h5.mp⟩
  · have h0 := (hT.has h.tabs).lists.lev.pos.1
    have h3 : G.leaf 1 0 0 = some (.sort ((lev m 0).raw pn)) := by rw [(hT.has h.tabs).sort, sorts, ite_eq_left h0]
    have h4 := H.zero h.tabs h3
    injection h4 with h4
    exact wp_mono (runs_in hP (by decide) (lle_level (hT.has h.tabs).lists.lev inj h1 h0)) fun _ _ ⟨h5, _, h6⟩ => ⟨h5, h4 ▸ h6.mp⟩

theorem linst_at {C : Fixed Φ} [Tabs C.B] (H : RecHost nm C) (hP : ∀ f ∈ ops, P f = Levels.prog f) (hT : Fits nm pn C.B) (inj : Function.Injective nm) :
    LinstAt C.B P n := fun m G t l I ps ls h h1 h2 h3 => by
  obtain ⟨h4, h5⟩ := (H.get h.tabs).sort t _ h1 h2
  cases h5
  exact wp_mono (Levels.linst_spec hP hT inj m G _ I ps ls h h3 h4) fun _ _ ⟨G', S, _, h6, h7⟩ => ⟨G', S, h6, h7⟩

end Soulgem.R.Blk
