module

public import Soulgem.Checker.Gate.Repeats

@[expose] public section

namespace Soulgem.GateW

open RO

/-- Entries of array 119: 2 is the number of declarations, 4 to 8 come from the search. -/
def pass : Stmt :=
  twice ;; spelled ;; blocks ;; .set 113 (.peek 119 (.lit 2)) ;; .set 114 (.peek 119 (.lit 4)) ;;
  .set 115 (.peek 119 (.lit 5)) ;; .set 116 (.peek 119 (.lit 6)) ;; .set 117 (.peek 119 (.lit 7)) ;;
  .set 118 (.peek 119 (.lit 8)) ;; owners ;; repeats ;; quotes ;; rest

structure Found (z : Scr) (n nc nd : Word) (N : Nat → Name) : Prop where
  injective : ∀ a b : Word, a.toNat ≤ n.toNat → b.toNat ≤ n.toNat → N a.toNat = N b.toNat → a = b
  back : ∀ j < nc, z 66 j ≤ n ∧ z 67 (z 66 j) = j
  owner : ∀ j < nc, OwnerAt z nd nc j

structure Told (z : Scr) (n : Word) (N : Nat → Name) (f : File) : Prop where
  coded : Coded z n.toNat N
  usual : ∀ i : Word, ∀ h : i.toNat < f.decls.length, z 129 i ≠ 0 → f.decls[i.toNat].usual

theorem pass_ok {f : File} {v : Version} {m : Mem} {z : Scr} {l : Loc} {N : Nat → Name}
    {I : Nat → Bool × Info} {spell : String → List Nat}
    (hN : Named spell z (l 100).toNat N) (hv : f.version = some v) (hc : (z 119 3).toNat = code v)
    (h100 : (l 100).toNat < 2 ^ 32 - 1)
    (hr : Read m z (l 100).toNat (l 107).toNat (z 119 2).toNat N I f) :
    pass.wp T (fun m' z' l' => (m' = m ∧ z' = z ∧ l' 100 = l 100 ∧ l' 107 = l 107 ∧ l' 113 = z 119 2) ∧
      Found z (l 100) (l 107) (z 119 2) N ∧ Told z (l 100) N f ∧ ∃ Φ, Φ.version = v ∧ Passed f Φ) m z l := by
  simp only [pass, wp_seq]
  refine wp_mono (fun m1 z1 l1 ⟨⟨e1, e2, e3, e4⟩, inj, nodup, back⟩ => ?_) (twice_ok hN.names)
  subst e1 e2
  refine wp_mono (fun m1 z1 l1' ⟨⟨e1, e2, e3', e4'⟩, hC⟩ => ?_)
    (spelled_ok (N := N) (sp := spell) (by rw [e3]; exact hN.names) hN.spelling (by rwa [e3]) (by rwa [e3]))
  subst e1 e2
  rw [e3] at hC e3'
  rw [e4] at e4'
  replace e3 := e3'
  replace e4 := e4'
  refine wp_mono (fun m1 z1 l2 ⟨⟨e1, e2, e5, e6⟩, hb⟩ => ?_) blocks_ok
  subst e1 e2
  rw [e4] at hb e6
  have inj' : ∀ a b : Word, a.toNat ≤ (l 100).toNat → b.toNat ≤ (l 100).toNat →
      N a.toNat = N b.toNat → a = b := fun a b ha hb => inj a b (BitVec.le_def.mpr ha) (BitVec.le_def.mpr hb)
  have hn : ∀ j < l 107, (z1 66 j).toNat ≤ (l 100).toNat := fun j hj => BitVec.le_def.mp (back j hj).1
  have ht : (f.infos.map (·.2.name)).Nodup := by
    rw [hr.infos, List.map_map]
    refine (List.map_congr_left fun j hj => ?_) ▸ nodup
    have hj := List.mem_range.mp hj
    have hw := (l 107).isLt
    have := (hr.consts.const (.ofNat 32 j) (by bv_omega)).2.1
    rw [show (BitVec.ofNat 32 j).toNat = j by bv_omega] at this
    exact this.symm
  have hA := blocksOK hN.spelling hN.names hr.consts hr.infos inj back hb
  simp only [wp_set, Exp.eval]
  refine wp_mono (fun m1 z1 l3 ⟨e1, e2, s3, ho⟩ => ?_) owners_ok
  subst e1 e2
  have s3 (x : Nat) (hx : x ∉ [101, 102, 103]) := s3 x hx
  have e3' : l3 107 = l 107 := (s3 107 (by simp)).trans (by simp [updL, e6])
  have e13 : l3 113 = z1 119 2 := (s3 113 (by simp)).trans (by simp [updL])
  simp only [updL, Nat.reduceEqDiff, ite_false, ite_true, e6] at ho
  have hD := declsOK hN.names hr.consts hr.infos ht hr.decls inj back hb ho
  have hB := safe_blocks ht hA hD
  refine wp_mono (fun m1 z1 l3' ⟨e1, e2, sF, hF⟩ => ?_) repeats_ok
  subst e1 e2
  rw [e3'] at hF
  have hRep := (repeats_records hN.names hr inj back hb hF).sub
    fun i h => List.mem_map.mpr ⟨_, File.mem_safe.mp h, rfl⟩
  have e3' : l3' 107 = l 107 := (sF 107 (by simp)).trans e3'
  have e13 : l3' 113 = z1 119 2 := (sF 113 (by simp)).trans e13
  refine wp_mono (fun m1 z1 l4 ⟨e1, e2, s4, hq⟩ => ?_) (quotes_ok hC (e3' ▸ hr) (e3' ▸ hn))
  subst e1 e2
  have hQ : f.QuotOK := fun h i hi hi' hn => by
    have := hq h _ (File.mem_safe.mp hi) hn
    simp only [hi'] at this
    cases this
  obtain ⟨Φ, hP, rfl⟩ := table_of_blocks ht hB (safe_recs ht hA hD) hQ hv
  have e4' : l4 107 = l 107 := (s4 107 (by simp)).trans e3'
  have e14 : l4 113 = z1 119 2 := (s4 113 (by simp)).trans e13
  refine wp_mono (fun m1 z1 l5 ⟨e1, e2, s5, h1, h2, h3, h4, hu, hf⟩ => ?_) (rest_ok hC hN.below inj' hc hP
    (e4' ▸ e14 ▸ hr) (e4' ▸ hn) (e4' ▸ e14 ▸ ho))
  subst e1 e2
  refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ⟨inj', back, ho⟩, ⟨hC, hf⟩, Φ, rfl, ?_⟩
  · rw [s5 100 (by omega) (by omega), s4 100 (by simp), sF 100 (by simp), s3 100 (by simp)]
    simp only [updL, Nat.reduceEqDiff, ite_false]; exact e5.trans e3
  · rw [s5 107 (by omega) (by omega), e4']
  · rw [s5 113 (by omega) (by omega), e14]
  · exact ⟨hP, h1, h2, hu, h3, fun d hd => ⟨whole_of_decls ht hA hD hd, hD.pure d hd⟩, hq, h4,
      fun q b h => hP.filled h1 hRep h⟩

/-- Entries of array 119: 0 the number of names, 1 of constants, 3 the format. -/
def gate : Stmt :=
  .set 100 (.peek 119 (.lit 0)) ;; .set 107 (.peek 119 (.lit 1)) ;;
  RO.need (.or (is (.peek 119 (.lit 3)) 310) (is (.peek 119 (.lit 3)) 320)) ;; pass

theorem gate_ok {f : File} {v : Version} {m : Mem} {z : Scr} {l : Loc} {N : Nat → Name}
    {I : Nat → Bool × Info} {spell : String → List Nat} (hN : Named spell z (z 119 0).toNat N)
    (hv : f.version = some v) (hc : (z 119 3).toNat = code v) (hs : (z 119 0).toNat < 2 ^ 32 - 1)
    (hr : Read m z (z 119 0).toNat (z 119 1).toNat (z 119 2).toNat N I f) :
    gate.wp T (fun m' z' l' => (m' = m ∧ z' = z ∧ l' 100 = z 119 0 ∧ l' 107 = z 119 1 ∧ l' 113 = z 119 2) ∧
      Found z (z 119 0) (z 119 1) (z 119 2) N ∧ Told z (z 119 0) N f ∧ ∃ Φ, Φ.version = v ∧ Passed f Φ) m z l := by
  simp only [gate, wp_seq, wp_set, wp_test]
  refine fun _ => ?_
  have := pass_ok (m := m) (l := updL (updL l 100 ((Exp.peek 119 (.lit 0)).eval m z l)) 107
    ((Exp.peek 119 (.lit 1)).eval m z (updL l 100 ((Exp.peek 119 (.lit 0)).eval m z l)))) (N := N) (I := I) (spell := spell)
    (by simpa [updL, Exp.eval] using hN) hv hc (by simpa [updL, Exp.eval] using hs) (by simpa [updL, Exp.eval] using hr)
  simpa only [updL, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false] using this

end Soulgem.GateW
