module

public import Soulgem.Checker.Records.Tabs

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {nm pn : Nat → Name} {C : Fixed Φ} {P : Fn → Stmt} {n : Nat}

section
variable [Tabs C.B] (H : RecHost nm C) (hT : Levels.Fits nm pn C.B) (hP : ∀ f ∈ Levels.ops, P f = Levels.prog f)
include hT hP

theorem levelsSeen (inj : Function.Injective nm) : LevelsSeen C.B P n := fun m G l I us ps ls h h1 h2 =>
  wp_mono (Levels.levels_all hP hT inj m G l I us ps ls h h1 h2) fun _ _ ⟨G', S, _, h3, _⟩ => ⟨⟨G', S⟩, h3⟩

include H in
theorem linstSeen (inj : Function.Injective nm) : LinstSeen C.B P n := fun m G t l I ps ls h h1 h2 h3 => by
  obtain ⟨h4, h5⟩ := (H.get h.tabs).sort t _ h1 h2
  cases h5
  exact wp_mono (Levels.linst_spec hP hT inj m G _ I ps ls h h3 h4) fun _ _ ⟨G', S, _, h6, _⟩ => ⟨⟨G', S⟩, h6⟩

theorem inst_lt {m : Mem} {G : Ghost} {I : Nat} {x} (h : Inv m G C.B) (hI : G.inst I = some x) : I < 2 ^ 32 := by
  have h1 := ((hT.has h.tabs).instOf hI).1
  have h2 := (hT.has h.tabs).lists.few.2
  omega

theorem instOf : InstOf nm C.B P n := fun m G a l c us o h h1 _ =>
  wp_mono (Levels.inst_spec hP hT m G o l a c us h h1) fun _ _ ⟨G', S, h2, h3⟩ =>
    ⟨G', S, inst_lt hT hP (S 0).inv h3, h2, h3⟩

theorem selfSpec (inj : Function.Injective nm) (inj' : Function.Injective pn) : SelfSpec nm C.B P n := fun m G o h _ =>
  wp_mono (Levels.self_spec hP hT inj m G o h) fun _ _ ⟨G', S, h1, _, us, h2, h3⟩ =>
    ⟨G', us, S, inst_lt hT hP (S 0).inv h2, h2, by
      have e := h3.length_eq
      simp only [List.length_map, List.length_range] at e
      refine ⟨by simp [Levels.names, e], h1, pn, inj', fun j hj => ?_⟩
      have h4 : LevelEq _ _ := (List.forall₂_iff_get.mp h3).2 j (by simpa [e] using hj) hj
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at h4
      exact fun lv => (h4 lv).symm⟩

end

theorem recs_free : (recs nm C).Free := fun c _ K M q h =>
  h.fwd c K M.name (q.gl 4 (by decide) (by decide)) (Nat.le_of_eq (q.gl 2 (by decide) (by decide)).symm)
    ⟨Nat.le_of_eq (q.gl 8 (by decide) (by decide)).symm, fun j _ => ⟨q.col .oa rfl (by decide) j, q.col .ob rfl (by decide) j⟩⟩
    (fun c hc => q.col c (by revert hc; cases c <;> decide) (by rintro rfl; revert hc; decide))
    (fun i hi => q.gl i (by revert i; decide) (by revert i; decide)) fun i h1 h2 => q.gl i (by omega) (by omega)

theorem levels_bears : Bears C (Levels.tabs nm pn C.B) := fun {m G m'} _ (h : Levels.Holds nm pn m G) e => by
  refine h.of_eq (fun c i hc => e.col c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) i)
    (fun i h1 h2 => e.gl i (by omega) (by omega) (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun I hI hk => ?_
  rw [e.col .ik (by decide) (by decide), show epoch m' = epoch m from e.gl 4 (by decide) (by decide) (by decide)] at hk
  rw [e.col .ik (by decide) (by decide)]; exact h.key I hI hk

theorem levels_bearsInfer {B : Judge Φ} [B.Lawful] : BearsInfer B (Levels.tabs nm pn B) :=
  fun {m G m'} _ _ _ (h : Levels.Holds nm pn m G) a b => by
    refine h.of_eq (fun c i hc => a c (by revert hc; cases c <;> decide) (by rintro rfl; revert hc; decide) i)
      (fun i h1 h2 => b i (by omega) (by omega) (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun I hI hk => ?_
    rw [a .ik (by decide) (by decide), show epoch m' = epoch m from b 4 (by decide) (by decide) (by decide)] at hk
    rw [a .ik (by decide) (by decide)]; exact h.key I hI hk

variable {ι : Type} {B : Judge Φ} [B.Lawful]

@[reducible] def Tabs.ex (T : ι → Tabs B) : Tabs B where
  holds m G := ∃ i, (T i).holds m G
  keep h h' K e s q l := .imp fun i => (T i).keep h h' K e s q l
  drop h h' D := .imp fun i => (T i).drop h h' D

theorem opOk_ex {T : ι → Tabs C.B} {f : Fn} (h : ∀ i, @OpOk Φ P C ((marks C).and (T i)) f) :
    @OpOk Φ P C ((marks C).and (.ex T)) f := by
  intro m G as n hI
  obtain ⟨c, h1, i, h2⟩ := hI
  refine wp_mono (@h i m G as n (@Inv.mk Φ m G C.B ((marks C).and (T i)) c ⟨h1, h2⟩)) ?_
  rintro m' l' ⟨G', hG⟩
  have t := @Inv.tabs Φ m' G' C.B ((marks C).and (T i)) hG
  exact ⟨G', @Inv.mk Φ m' G' C.B ((marks C).and (.ex T)) (@Inv.toCore Φ m' G' C.B ((marks C).and (T i)) hG) ⟨t.1, i, t.2⟩⟩

end Soulgem.R
