import Soulgem.Checker.RowTabs
import Soulgem.Checker.Recursors.RedTabs
import Soulgem.Whole.RealParts
import Soulgem.Checker.File.Worker

namespace Soulgem.C

open R Reader
open GateR (ownRecord rowOf outAt constName)

variable {M m m' : Mem} {Φ : Table} {C : Fixed Φ} {f : File} {w : Nat → Tree} {nm pn : Nat → Name}

theorem points_same {ci : Nat → Nat} (e : ∀ c ∈ [Col.gl, .gc, .gd, .ct, .cp], ∀ i, rd m c i = rd M c i) (P : GateR.Points M ci) : GateR.Points m ci := by
  obtain ⟨a, b⟩ := P
  constructor
  · simpa only [lastName, constCount, R.flag, gcAt, e .gl (by decide), e .gc (by decide)] using a
  · simpa only [lastName, constCount, R.flag, gcAt, e .gl (by decide), e .gc (by decide)] using b

theorem brought_same {ci : Nat → Nat} {G : Ghost} (e : ∀ c ∈ [Col.gl, .gc, .gd, .ct, .cp], ∀ i, rd m c i = rd M c i) (B : GateR.Brought M w ci G) :
    GateR.Brought m w ci G := by
  obtain ⟨a, b⟩ := B
  constructor
  · simpa only [constCount, gcAt, e .gl (by decide), e .gc (by decide), e .ct (by decide)] using a
  · simpa only [declCount, gcAt, gdAt, e .gl (by decide), e .gc (by decide), e .gd (by decide), e .cp (by decide)] using b

def withNames (m m' : Mem) : Mem := fun c i => if c = .ci then m' .ci i else m c i

theorem withNames_ne {c : Col} (h : c ≠ .ci) (i : Nat) : rd (withNames m m') c i = rd m c i := by simp only [rd, withNames, h, ite_false]

theorem filled_names (h : GateR.Red.Filled M m) : GateR.Red.Filled M (withNames m m') := by
  have r : GateR.Red.cellR (withNames m m') = GateR.Red.cellR m := rfl
  have u : GateR.Red.cellU (withNames m m') = GateR.Red.cellU m := rfl
  exact ⟨fun c h1 h2 h3 i => (withNames_ne h3 i).trans (h.same c h1 h2 h3 i), h.first, fun j hj => ⟨(h.rows j hj).type, fun h' => ((h.rows j hj).rule h').imp id fun ⟨a, b, q⟩ => ⟨a, b, q.row, q.tag, q.rule, q.fields, q.side⟩⟩, h.owned, h.values⟩

theorem rows_supply {G : Ghost} (K : Gated M f w Φ) (S : Says C M f) (hB : C.B = theBlocks Φ) (pr : Φ.Proper) (fr : Fresh M) (Rw : Rowed M)
    (h : SharedBut M m) (v : SameValues M m False) (N : FileNames M nm G)
    (Pt : GateR.Points M (rd m .ci)) (Br : GateR.Brought M w (rd m .ci) G) :
    ((∀ v, 1 < v → R.Is m v → FormOk m G C.B v) → RedRows m G C.B) ∧ TypeTab Φ m G := by
  obtain ⟨M₀, e0, Fl, L⟩ := Rw
  have S₀ : Stores M₀ w f.decls := K.stores.same fun c hc => funext (e0 c (by revert c; decide))
  have K₀ : Fixes M M₀ := .of (fun c hc i => e0 c (by revert c; decide) i) fun i _ => e0 .gl (by decide) i
  have nM : nameOf M₀ = nameOf M := funext K₀.name
  have lM : lastName M₀ = lastName M := e0 .gl (by decide) _
  have low : ∀ t < 2 ^ 30, ∀ i ≤ t, SameCells M₀ M i := fun t ht i hi =>
    Fixes.cells_low (.of (fun c hc i => (e0 c (by revert c; decide) i).symm) fun i _ => (e0 .gl (by decide) i).symm) (by omega) ⟨(e0 .nd (by decide) i).symm, (e0 .mk (by decide) i).symm⟩
  have K₁ : Fixes M₀ M := .of (fun c hc i => (e0 c (by revert c; decide) i).symm) fun i _ => (e0 .gl (by decide) i).symm
  have F₀ : GateW.Found (GateR.V M₀) (GateR.V M₀ 119 0) (GateR.V M₀ 119 1) (GateR.V M₀ 119 2) (nameOf M₀) := by rw [V_congr e0, nM]; exact K.found
  have T₀ : GateW.Marked (GateR.V M₀) (GateR.V M₀ 119 0) (GateR.V M₀ 119 1) (nameOf M₀) f := by rw [V_congr e0, nM]; exact K.marked
  have Rd : GateR.Reads M₀ nm G := ⟨fun a => by rw [lM, nM]; exact N.1.name a,
    fun t ht W => by rw [← K₁.tree W (low t ht)]; exact N.1.term t ht (K₁.wf W (low t ht)), fun i hi => by rw [nM]; exact N.1.list i (lM ▸ hi)⟩
  have Pt := points_same (m := M₀) (fun c hc => e0 c (by revert c; decide)) Pt
  have Br := brought_same (m := M₀) (fun c hc => e0 c (by revert c; decide)) Br
  replace Fl := filled_names (m' := m) Fl
  have e1 : ∀ c, c ≠ .ci → ∀ i, rd (withNames M m) c i = rd M c i := fun c h i => withNames_ne h i
  replace Pt : GateR.Points M₀ (rd (withNames M m) .ci) := Pt
  replace Br : GateR.Brought M₀ w (rd (withNames M m) .ci) G := Br
  have ci : ∀ i, rd m .ci i = rd (withNames M m) .ci i := fun _ => rfl
  generalize withNames M m = m₁ at *
  have cells : ∀ c ∈ ([.rr, .ru, .ci, .ck] : List Col), ∀ i, rd m c i = rd m₁ c i := fun c hc i => by
    by_cases g : c = .ci
    · subst g; exact ci i
    · exact (h.col c (by revert g; revert c; decide) i).trans (e1 c g i).symm
  have gl : ∀ i, rd m₁ .gl i = rd M .gl i := e1 .gl (by decide)
  have cp : ∀ a c, G.name a = some c → rd m₁ .ck (rd m₁ .ci a) = 4 → rd m .cp (rd m₁ .ci a) = rd m₁ .cp (rd m₁ .ci a) := fun a c hn h4 => by
    have ha : a ≤ lastName M₀ := by
      rw [Rd.name] at hn; split at hn
      · assumption
      · cases hn
    have ck : ∀ r, rd m₁ .ck r = rd M .ck r := e1 .ck (by decide)
    have n0 : rd m₁ .ci a ≠ 0 := fun z => by
      rw [z, ck] at h4
      have := GateR.col (M := M) (a := 120) (c := .ck) rfl rfl 0
      rw [K.marked.row0] at this
      have e : rd M .ck 0 = 0 := this.symm
      omega
    obtain ⟨j, hj, e, -⟩ := Pt.lead a ha n0
    have hc : constCount M₀ = constCount M := e0 .gl (by decide) _
    rw [ck] at h4
    rw [e] at h4 ⊢
    exact (v (j + 1) (by omega) (by omega) (by omega) (.inr fun o => by unfold OfProof at o; omega)).trans (e1 .cp (by decide) _).symm
  constructor
  · rw [hB]; intro hf
    have R₁ := GateR.Red.red_rows (C := C) S₀ rfl K.passed F₀ T₀ Rd Fl Pt pr Rd Br S.pf fun v h1 hv => by
      have := hv.2; rw [R.nv, gl, fr.counters.eval.1] at this; omega
    refine SameRows.defs (m := m₁) (G := G) ⟨funext₂ fun a i => ?_, funext₂ fun a i => cells .ru (by decide) _, rfl, rfl⟩
      (fun c hc => cells c (by revert c; decide)) cp R₁ hf
    · rw [rr, rr, cells .rr (by decide), cells .ci (by decide)]
  · have T := GateR.Red.type_tab S₀ rfl K.passed F₀ T₀ Rd Fl Pt Br L (C := C) S.pf fun _ a ha => by rw [nM]; exact N.2 a (lM ▸ ha)
    have g : ∀ k < 3, rd m .gl (16 + k) = rd m₁ .gl (16 + k) := fun k hk =>
      (h.count _ ((by decide : ∀ k < 3, 16 + k ∈ sharedGl ∧ 16 + k ∉ claimGls) k hk)).trans (gl _).symm
    refine ⟨fun k hk => ?_, fun a S => ?_, fun a c hn h4 h1 => ?_⟩
    · rw [g k hk]; exact T.lit k hk
    · simp only [cells .rr (by decide), cells .ci (by decide)]; exact T.struct a S
    · rw [cells .ci (by decide), cells .ck (by decide)] at h4
      rw [cells .ci (by decide)] at h1 ⊢
      rw [cp a c hn h4] at h1 ⊢; exact T.defn a c hn h4 h1

end Soulgem.C
