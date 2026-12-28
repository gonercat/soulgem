module

public import Soulgem.Checker.StoreBlocks
public import Soulgem.Checker.Recursors.RowMean
public import Soulgem.Checker.Blocks.BlkSee
public import Soulgem.Theory.Native.NamesOk
public import Soulgem.Checker.Blocks.FlatMap

@[expose] public section

namespace Soulgem

theorem Passed.block_proof {f : File} {Φ : Table} (hP : Passed f Φ) {q : Name} {r : RawBlock} (h : Φ.decl q = some (.block r)) : f.proof q = none := by
  unfold File.proof
  split
  · next c d p hl =>
    obtain ⟨h1, h2⟩ := hP.of_look hl
    have h2 : c.name = q := h2
    have h3 := (hP.plain h1).1
    rw [h2, h] at h3
    cases h3
    obtain ⟨d', _, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp h1)
    cases Decl.infos_statement h4
  · rfl

namespace R

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name} {m : Mem} {G : Ghost}

theorem file_of (h : (full o pn).holds m G) : FileTab o.M m G := h.2.2.2.2.2.2.2.2.2.1

theorem stated_of (h : (full o pn).holds m G) : Stated o.nm C m G := (h.2.1 : Recs o.nm C m G).toStated

theorem file_full : @Blk.FileHost Φ C.B (full o pn) o.M o.f :=
  @Blk.FileHost.mk Φ C.B (full o pn) o.M o.f o.passed ⟨o.w, o.stores⟩ (fun h c hc => (file_of h).cells c (by revert hc; cases c <;> decide))
    (fun h => (file_of h).counts 145 (by decide)) (fun h => (file_of h).term _) fun h ha => by rw [(file_of h).name, ite_eq_left ha]

theorem lev_full : @Blk.LevHost Φ o.nm C.B (full o pn) :=
  @Blk.LevHost.mk Φ o.nm C.B (full o pn) o.inj (fun h e => by
      rw [(file_of h).name] at e
      split at e
      · next ha => cases e; exact (o.list _ ha).symm
      · cases e)
    (fun h e k => ((stated_of h).sort _ _ e k).2) (fun h => (h.2.2.2.2.2.2.2.1 : LitTab C.B _ _).str _ _) fun h e => ((h.2.2.2.1 : Levels.Holds o.nm pn _ _).list _ _ e).2

theorem Origin.row (o : Origin C) (h : FileTab o.M m G) {a : Nat} {c : Name} (hn : G.name a = some c) (h0 : rd m .ci a ≠ 0) :
    ∃ j < constCount o.M, rd m .ci a = j + 1 ∧ flag o.M j 0 = false ∧ a = gcAt o.M j 0 ∧ c = GateR.constName o.M j := by
  rw [h.name] at hn
  split at hn
  · obtain ⟨j, hj, e, hf, ea⟩ := h.points.lead a ‹_› h0
    cases hn
    exact ⟨j, hj, e, hf, ea, by rw [ea]⟩
  · cases hn

theorem Origin.siblings (o : Origin C) {i j k : Nat} (hi : i < declCount o.M) (hj : GateR.Red.Within o.M i j) (hk : GateR.Red.Within o.M i k)
    (fj : flag o.M j 0 = false) (fk : flag o.M k 0 = false) :
    Φ.home (GateR.constName o.M j) = Φ.home (GateR.constName o.M k) := by
  have own {j : Nat} (hj : GateR.Red.Within o.M i j) : (GateR.V o.M 98 (.ofNat 32 j)).toNat = i := by
    obtain ⟨i', hi', e, -, ⟨r, hr, e'⟩, -⟩ := GateR.decl_at o.stores rfl o.found (hj.count o.stores hi)
    rw [e]
    exact GateR.Red.Within.unique o.stores hi' hi ⟨by omega, by omega⟩ hj
  obtain ⟨a, -, e1, -, -, a1, a2⟩ := GateR.home_row o.stores rfl o.passed o.found o.marked (hj.count o.stores hi) fj
  obtain ⟨b, -, e2, -, -, b1, b2⟩ := GateR.home_row o.stores rfl o.passed o.found o.marked (hk.count o.stores hi) fk
  rw [own hj] at a1 a2
  rw [own hk] at b1 b2
  rw [e1, e2]
  by_cases q : gdAt o.M i 0 = 1
  · rw [(a2 q).2, (b2 q).2]
  · rw [a1 q, b1 q]

theorem kin_full : @KinHost Φ C.B (full o pn) := by
  refine @KinHost.mk Φ C.B (full o pn) (fun {m G a} h ha => ?_) fun {m G a b x y} h hx hy ha hb e => ?_
  · have F := file_of h
    rw [F.counts 144 (by decide)] at ha
    exact ⟨_, (F.name a).trans (ite_eq_left ha)⟩
  · have F := file_of h
    obtain ⟨j, hj, ej, fj, -, rfl⟩ := o.row F hx ha
    obtain ⟨k, hk, ek, fk, -, rfl⟩ := o.row F hy hb
    have small := o.stores.small.2.1
    have v : ∀ {j}, j < constCount o.M → (GateR.V o.M 98 (.ofNat 32 j)).toNat = rd m .gc ((j + 1) * 16 - 3) := fun {j} hj => by
      rw [GateR.V_gc _ rfl (by decide), show (BitVec.ofNat 32 j).toNat = j from Nat.mod_eq_of_lt (by omega), F.cells .gc (by decide), gcAt]
      congr 1; omega
    obtain ⟨i, hi, e1, -, ⟨r, hr, er⟩, -⟩ := GateR.decl_at o.stores rfl o.found hj
    obtain ⟨i', hi', e2, -, ⟨r', hr', er'⟩, -⟩ := GateR.decl_at o.stores rfl o.found hk
    rw [v hj] at e1; rw [v hk] at e2
    rw [ej, ek] at e
    obtain rfl : i = i' := by omega
    exact o.siblings hi ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ fj fk

theorem cont_full : @Blk.ContHost Φ C.B (full o pn) o.M := by
  refine @Blk.ContHost.mk Φ C.B (full o pn) o.M (fun h => (stated_of h).atoms _ _) (fun h h1 h2 => ?_)
    (fun {m G a c i j} h h1 hi l1 l2 l3 l4 h0 => ?_) (fun {m G p us} h hp => ?_) fun {m G a c j} h h1 h0 h2 h3 _ e => ?_
  · obtain ⟨A, h3, h4⟩ := (stated_of h).type _ _ h1 h2
    exact ⟨_, A, h3, h4⟩
  · have F := file_of h
    have gd : ∀ x y, gdAt m x y = gdAt o.M x y := fun _ _ => F.cells .gd (by decide) _
    have gc : ∀ x y, gcAt m x y = gcAt o.M x y := fun _ _ => F.cells .gc (by decide) _
    rw [F.counts 146 (by decide)] at hi
    simp only [gd, gc] at l1 l2 l3 l4 h0 ⊢
    rw [(o.stores.wf i hi).next] at l2 l4
    have wj : GateR.Red.Within o.M i j := ⟨l3, l4⟩
    obtain ⟨j₀, hj₀, e0, f0, -, rfl⟩ := o.row F h1 (by omega)
    have w0 : GateR.Red.Within o.M i j₀ := ⟨by omega, by omega⟩
    have hj := wj.count o.stores hi
    have hn : G.name (gcAt o.M j 0) = some (GateR.constName o.M j) := by
      rw [F.name, ite_eq_left (GateR.info_name o.stores hj).2]
    obtain ⟨j₁, hj₁, -, f1, -, e1⟩ := o.row F hn h0
    cases GateR.name_inj o.stores o.found hj hj₁ e1
    exact ⟨_, hn, o.siblings hi wj w0 f1 f0⟩
  · have F := file_of h
    obtain ⟨-, rfl⟩ := (h.2.2.2.1 : Levels.Holds o.nm pn m G).list p us hp
    refine ⟨by simp, fun i hi => ?_⟩
    intro i' h0 h1
    simp only [List.length_map, List.length_range] at hi
    have ei : p + (i + 1) = p + 1 + i := by omega
    have W := F.levels i' (Nat.pos_of_ne_zero h0) (F.list p _ hp i' (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    unfold LevelWf at W
    simp only [h1, ite_true] at W
    rw [lastName, F.counts 144 (by decide)] at W
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, ei]
    have e : Levels.flev m i' = .param (Levels.fa (rd m .rl i')) := by
      rw [Levels.flev, Levels.tr_eq _ h0, Levels.mkNode, ite_eq_right (by rw [Levels.kd, h1]; decide), ite_eq_left (show Levels.kd _ = 1 from h1)]
    show some ((Levels.flev m i').raw o.nm) = _
    rw [e]
    exact congrArg (fun x => some (RawLevel.param x)) (o.list _ W)
  · have F := file_of h
    obtain ⟨-, r, -⟩ := (stated_of h).home a c h1 h0
    rw [e, o.rank] at r
    have := GateR.rowOf_const o.stores o.found h3
    rw [GateR.constName] at this
    omega

end R

end Soulgem
