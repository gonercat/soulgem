module

public import Soulgem.Rules.Connect.RecB
public import Soulgem.Rules.Connect.BlocksNear

/-! The block of the program's recursors is near the block of the rules. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

theorem eqL_args : ∀ {as bs : List Term} {f g : Term}, (apps f as).EqUpToLevels (apps g bs) → as.length = bs.length → f.EqUpToLevels g ∧ Pts EqUpToLevels as bs
  | [], [], _, _, h, _ => ⟨h, .nil⟩
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | a :: as, b :: bs, f, g, h, h' =>
    have ⟨h1, h2⟩ := eqL_args (as := as) (bs := bs) (f := .app f a) (g := .app g b) h (Nat.succ.inj h')
    ⟨h1.1, .cons h1.2 h2⟩

theorem filterMap_pts {α β γ δ : Type} {P : γ → δ → Prop} {f : α × Nat → Option γ} {g : β × Nat → Option δ} : ∀ {l : List α} {l' : List β} {n : Nat}, l.length = l'.length →
    (∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → match f (a, n + i), g (b, n + i) with | none, none => True | some x, some y => P x y | _, _ => False) →
    (((l.zipIdx n).filterMap f).length = ((l'.zipIdx n).filterMap g).length ∧ ∀ (i : Nat) x y, ((l.zipIdx n).filterMap f)[i]? = some x → ((l'.zipIdx n).filterMap g)[i]? = some y → P x y)
  | [], [], _, _, _ => ⟨rfl, nofun⟩
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | a :: l, b :: l', n, hl, h => by
    have h1 := filterMap_pts (f := f) (g := g) (P := P) (l := l) (l' := l') (n := n + 1) (Nat.succ.inj hl) fun i a b ha hb => by
      have := h (i + 1) a b ha hb
      rwa [show n + (i + 1) = n + 1 + i by omega] at this
    have h2 := h 0 a b rfl rfl
    simp only [Nat.add_zero] at h2
    simp only [List.zipIdx_cons, List.filterMap_cons]
    revert h2
    cases f (a, n) <;> cases g (b, n) <;> intro h2
    · exact h1
    · exact h2.elim
    · exact h2.elim
    · refine ⟨by simp [h1.1], fun i x y hx hy => ?_⟩
      cases i with
      | zero => cases hx; cases hy; exact h2
      | succ i => exact h1.2 i x y hx hy

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {X X' : Inj.Sig} {Con : Inj.TyD → Prop}

section
variable (H : Delivered (within Φ X) D c r S F Ms Gs) (H' : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D) (Q : Sits E X X' Con (blockOf Φ r S F))
include H H' T Q

theorem ctor_near {p i : Nat} {k : Nat × Nat} {f : Family} {q : Soulgem.Ctor} {C : LeanRules.Ctor} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hq : (S.ctorsAt Φ r k)[i]? = some q) (hC : f.ctors[i]? = some C) :
    CtorNear X' (blockOf Φ r S F).recUnivs (blockOf Φ r S F) (recB Φ r S F) C (ctorB Φ r S k i q) := by
  obtain ⟨Δ, hΔ⟩ := side_of H H' T Q hk hq
  obtain ⟨h1, h2, h3⟩ := field_near H H' T Q hk hf hq hC hΔ
  obtain ⟨g1, g2, g3, g4⟩ := ctorB_read H' T hk hf hq
  have g5 := ctorText_block H' hk hf hq hC
  rw [g1] at g4 g5
  have hu : r.params.length ≤ (blockOf Φ r S F).recUnivs := by unfold Block.recUnivs; split <;> simp [blockOf]
  have hl : C.fields.length = (ctorB Φ r S k i q).fields.length := by
    have e1 : ((blockOf Φ r S F).types C).length = Δ.length := h1.1
    rw [Block.types, List.length_mapIdx] at e1
    rw [e1, ← hΔ.length, g2]
    obtain ⟨_, -, -, g7, -⟩ := H.formsOK.ctor k (List.mem_of_getElem? hk) i q hq
    exact g7
  obtain ⟨e1, e2⟩ := pis_eqL_len (by simp [Block.types, hl]) g5
  obtain ⟨l1, l2⟩ := pis_lscoped g4
  have e3 : Pts EqUpToLevels C.indices (ctorB Φ r S k i q).indices := by
    rw [recB_at, hl] at e2
    refine (eqL_args e2 ?_).2
    obtain ⟨k', o, a, e, h5, h6⟩ := fams_get H hf
    cases hk.symm.trans h5
    obtain ⟨Cs, c1, c2⟩ := H.flat.nctors p _ hk
    have c3 : i < Cs.length := by rw [c2]; exact (List.getElem?_eq_some_iff.1 hq).1
    have hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp [DGroup.ctor, c1, c3]
    rw [h6] at hC
    simp only [famOf, List.getElem?_mapIdx, hq, Option.map_some, Option.some.injEq, hG, Option.getD_some] at hC
    obtain ⟨ix, c4, c5⟩ := H.flat.indices p k hk
    rw [← hC, g3, ← c5]
    simpa [ctorOf] using (H.flatTyping.targets p i _ ix hG c4).1
  refine ⟨?_, ⟨e1.1, fun j X X' hX hX' => ⟨e1.2 j X X' hX hX', Port.LScoped_mono (l1 _ (List.mem_of_getElem? hX')) hu⟩⟩,
    ⟨e3.1, fun j X X' hX hX' => ⟨e3.2 j X X' hX hX', Port.LScoped_mono ((apps_lscoped l2).2 _ (List.mem_of_getElem? hX')) hu⟩⟩, ?_⟩
  · obtain ⟨k', o, a, e, h5, h6⟩ := fams_get H hf
    cases hk.symm.trans h5
    rw [h6] at hC
    simp only [famOf, List.getElem?_mapIdx, hq, Option.map_some, Option.some.injEq] at hC
    rw [← hC]; rfl
  · refine filterMap_pts (n := 0) hl fun j a a' ha ha' => ?_
    rw [Nat.zero_add]
    have hj : j < C.fields.length := (List.getElem?_eq_some_iff.1 ha).1
    have hφl : j < (S.formsAt k i).length := by rw [hΔ.length, ← h1.1]; simpa [Block.types] using hj
    have hψ := List.getElem?_eq_getElem hφl
    have h4 := h3 j a _ ha hψ
    have ea : a'.recur = (formS r.params (Port.ntypes S Φ r k.1) j (S.formsAt k i)[j]).map fun (γ, k', is) => (γ, (S.classes Φ r).idxOf k', is) := by
      simp only [ctorB, List.getElem?_mapIdx, Option.map_eq_some_iff] at ha'
      obtain ⟨_, -, rfl⟩ := ha'
      simp [hψ]
    simp only [RecPair] at h4
    simp only [ea]
    revert h4
    cases a.recur <;> cases formS r.params (Port.ntypes S Φ r k.1) j (S.formsAt k i)[j] <;> intro h4
    · trivial
    · exact h4.elim
    · exact h4.elim
    · obtain ⟨h5, h6⟩ := h4
      simp only [Option.map_some, Port.idxOf_get Port.classes_nodup h5]
      exact h6 _ hu

theorem block_near : BlockNear X' (blockOf Φ r S F) (recB Φ r S F) where
  univs := rfl
  large := rfl
  params := rfl
  lsc A hA := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    obtain ⟨_, h1⟩ := Inj.IsTel.get Q.params hi
    exact Port.LScoped_mono (h1.levels.1) (by unfold Block.recUnivs; split <;> simp [blockOf])
  names := by
    simp only [Block.names, recB]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl
  fams := by
    refine ⟨recB_length.symm, fun p f f' hf hf' => ?_⟩
    rw [recB_fams, hf, Option.map_some, Option.some.injEq] at hf'
    obtain ⟨k, o, a, e, hk, h6⟩ := fams_get H hf
    rw [List.getD_eq_getElem?_getD, hk, Option.getD_some] at hf'
    subst hf'
    have hu : r.params.length ≤ (blockOf Φ r S F).recUnivs := by unfold Block.recUnivs; split <;> simp [blockOf]
    obtain ⟨Δ, X, h1, h2, h3, h4, -⟩ := type_read H' T hk hf
    have hi : (famB Φ r S f k).indices = Δ := by simp only [famB, h1, ← h2, cutPis_pis]
    refine ⟨rfl, fun n => rfl, fun n => ?_, ?_, ?_⟩
    · have G : GroupOK (F := F) E k := group_ok H' T hk
      rw [G.at_ p f hk hf]
      refine all_apps.2 ⟨?_, fun a ha => ?_⟩
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        exact level_mono (Port.lv_scoped (G.levels l' hl')) hu
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact Port.LScoped_mono (Port.tm_lscoped (G.params t ht)) hu
    · rw [hi]
      exact (Pts.ntel ⟨h4.1, fun j Y Y' hY hY' => ⟨h4.2 j Y Y' hY hY', Port.LScoped_mono (h3 _ (List.mem_of_getElem? hY')) hu⟩⟩)
    · have hl : f.ctors.length = (S.ctorsAt Φ r k).length := by rw [h6]; simp [famOf]
      refine ⟨by simp [famB, hl], fun i C C' hC hC' => ?_⟩
      simp only [famB, List.getElem?_mapIdx, Option.map_eq_some_iff] at hC'
      obtain ⟨q, hq, rfl⟩ := hC'
      exact ctor_near H H' T Q hk hf hq hC

end

end Soulgem.Conn
