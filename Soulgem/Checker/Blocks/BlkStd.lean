module

public import Soulgem.Checker.Blocks.BlkSee
public import Soulgem.Checker.Blocks.BlkRecs

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {M : Mem} {f : File}

theorem name_Eq {w : Nat → Tree} {ds : List Decl} (h : Stores M w ds) {a : Nat} (ha : a ≤ lastName M) (e : nameOf M a = `Eq) :
    rd M .nm (4 * a + 1) = 0 ∧ rd M .nm (4 * a + 3) = 2 ∧ rd M .nb (rd M .nm (4 * a + 2)) = 69 ∧ rd M .nb (rd M .nm (4 * a + 2) + 1) = 113 := by
  have h0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · rw [h.anonymous] at e; cases e
    · exact h0
  obtain ⟨h1, h2⟩ := h.names a h0 ha
  rcases h2 with h2 | ⟨h2, h3⟩
  · rw [nameOf] at e
    simp only [h2, h1, ite_true, show ¬ (2 : Nat) = 1 by decide, ite_false] at e
    cases e
  rw [Blk.name_str h ha h2] at e
  injection e with e1 e2
  constructor
  · by_contra g
    obtain ⟨g1, g2⟩ := h.names _ (Nat.pos_of_ne_zero g) (by omega)
    rcases g2 with g2 | ⟨g2, -⟩
    · rw [nameOf] at e1
      simp only [g2, g1, ite_true, show ¬ (2 : Nat) = 1 by decide, ite_false] at e1
      cases e1
    · rw [Blk.name_str h (by omega) g2] at e1; cases e1
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h3
  generalize rd M .nm (4 * a + 2) = o at *
  generalize rd M .nm (4 * a + 3) = n at *
  rw [textOf, ht, Option.getD_some] at e2
  subst e2
  have e3 : ("Eq" : String).toByteArray = ⟨(bytesOf M o n).toArray⟩ := by
    unfold String.fromUTF8? at ht
    split at ht
    · exact (congrArg String.toByteArray (Option.some.inj ht)).symm
    · cases ht
  have e4 : bytesOf M o n = [69, 113] := by
    have := congrArg (fun b : ByteArray => b.data.toList) e3
    simpa using this.symm.trans (by decide +kernel)
  have n2 : n = 2 := by simpa [bytesOf] using congrArg List.length e4
  subst n2
  have b (i : Nat) := rd_lt M .nb i
  simp only [bytesOf, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.cons.injEq, and_true, Nat.add_zero] at e4
  have k (i v : Nat) (hv : v < 256) (e : UInt8.ofNat (rd M .nb i) = UInt8.ofNat v) : rd M .nb i = v := by
    have h1 := congrArg UInt8.toNat e
    have h2 : rd M .nb i < 256 := b i
    simpa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hv] using h1
  exact ⟨rfl, k _ 69 (by decide) e4.1, k _ 113 (by decide) e4.2⟩

namespace Blk

theorem eqName_of (hP : Passed f Φ) {b : Nat → Nat} {h n p : Nat} {r : RawBlock} (hd : Φ.decl (nameOf M h) = some (.block r))
    (hL : LinkOk b Φ M h n p) (hc : ∀ i < ctorCount b p 0, nameOf M (gcAt M (ctorRow b p 0 i) 0) ≠ `Eq) :
    Φ.home `Eq = nameOf M h → nameOf M h = `Eq ∨ r.types.length ≠ 1 := by
  intro e
  by_cases h1 : r.types.length = 1
  case neg => exact .inr h1
  obtain ⟨g, r', h2, W⟩ := hL
  cases hd.symm.trans h2
  have n1 : n = 1 := W.length.symm.trans h1
  subst n1
  have hm := hP.mem_declares hd e
  simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map] at hm
  rcases hm with (⟨t, h3, h4⟩ | ⟨k, h3, h4⟩) | hm
  · rw [W.types] at h3
    obtain ⟨s, h5, rfl⟩ := List.mem_map.mp h3
    obtain rfl : s = 0 := by simpa using h5
    exact .inl (g ▸ h4)
  · rw [W.ctors] at h3
    obtain ⟨s, h5, h6⟩ := List.mem_flatMap.mp h3
    obtain rfl : s = 0 := by simpa using h5
    obtain ⟨i, h7, rfl⟩ := List.mem_map.mp h6
    exact absurd h4 (hc i (List.mem_range.mp h7))
  · rw [recNames_eq] at hm
    obtain ⟨x, -, h5⟩ := List.mem_map.mp hm
    split at h5
    · injection h5 with _ h6; exact absurd h6 (by decide)
    · injection h5 with _ h6
      have h7 := congrArg String.length h6
      have e4 : ∀ a : String, ("rec_" ++ a).length = 4 + a.length := fun a => by rw [String.length_append]; rfl
      change ("rec_" ++ _).length = 2 at h7
      rw [e4] at h7
      omega

def stdP : Stmt :=
  forP 3 (at' (at' (&0) 4) 3) (4 ≔ gcE (at' (nth (at' (at' (&0) 4) 4) (&3)) 12) 0 ;; 5 ≔ nmE (&4) 2 ;;
    need (.not (nmE (&4) 1 ≐ #0 ⋏ nmE (&4) 3 ≐ #2 ⋏ L .nb (&5) ≐ #69 ⋏ L .nb (&5 ⊞ #1) ≐ #113)))

theorem stdP_ok {B : Judge Φ} [B.Lawful] [Tabs B] [H : FileHost B M f] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {b : Nat → Nat} {q h : Nat} {r : RawBlock}
    (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (h0 : l 0 = q) (hq : q < 2 ^ 32) (hd : Φ.decl (nameOf M h) = some (.block r))
    (hL : LinkOk b Φ M h (b (q + 3)) (b (q + 4))) :
    Shows P m 3 stdP l (Φ.home `Eq = nameOf M h → nameOf M h = `Eq ∨ r.types.length ≠ 1) := by
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have nm : ∀ i, rd m .nm i = rd M .nm i := H.cells hT .nm (by decide)
  have nb : ∀ i, rd m .nb i = rd M .nb i := H.cells hT .nb (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨w, S⟩ := H.rows
  refine Shows.weaken (F := ∀ i < ctorCount b (b (q + 4)) 0, nameOf M (gcAt M (ctorRow b (b (q + 4)) 0 i) 0) ≠ `Eq) ?_ (eqName_of H.passed hd hL)
  have p4 := b32 (q + 4)
  have v : Val m 3 l (at' (&0) 4) (b (q + 4)) := (Val.loc h0 (by decide)).at_ hb (by omega) 4
  have v3 := v.at_ hb (by omega) 3
  have v4 := v.at_ hb (by omega) 4
  refine .all (Nat.le_refl _) v3 (Nat.lt_trans (b32 _) (by decide)) fun i hi l1 L1 e1 => ?_
  have i32 : i < 2 ^ 32 := Nat.lt_trans hi (b32 _)
  have g32 := b32 (b (q + 4) + 4)
  have vi : Val m 4 l1 (&3) i := .loc e1 (by decide)
  have vr := (((v4.on L1 (Nat.le_refl _)).up (y := 4) (by decide)).nth vi g32 i32).at_ hb (by omega) 12
  refine .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .need fun g e => g ?_
  have hW : CtorWf M (ctorRow b (b (q + 4)) 0 i) := by
    obtain ⟨-, r', -, W⟩ := hL
    exact W.ctorWf 0 W.pos i hi
  have ha := hW.name
  have e2 : l2 4 = gcAt M (ctorRow b (b (q + 4)) 0 i) 0 := by
    rw [e2, (vr.gc 0).now, gc]; rfl
  generalize gcAt M (ctorRow b (b (q + 4)) 0 i) 0 = a at *
  have e5 : l3 4 = a := (L3 4 (by decide)).trans e2
  have e3 : l3 5 = rd M .nm (4 * a + 2) := by
    rw [e3, nmE_eval, nm]; exact congrArg (fun a => rd M .nm (4 * a + 2)) e2
  obtain ⟨g1, g2, g3, g4⟩ := name_Eq S (a := a) ha e
  have o32 : rd M .nm (4 * a + 2) < 2 ^ 32 := rd_lt M .nm _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (nmE (&4) 1).eval m l3 = 0
    rw [nmE_eval, nm]; simpa [Exp.eval, e5] using g1
  · show (nmE (&4) 3).eval m l3 = 2
    rw [nmE_eval, nm]; simpa [Exp.eval, e5] using g2
  · show rd m .nb (l3 5) = 69
    rw [nb, e3, g3]
  · show rd m .nb ((l3 5 + 1) % 2 ^ 64) = 113
    rw [nb, e3, Nat.mod_eq_of_lt (by omega), g4]

end Blk

end Soulgem.R
