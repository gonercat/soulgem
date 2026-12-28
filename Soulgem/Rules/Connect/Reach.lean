module

public import Soulgem.Rules.Connect.Clean

/-! What the scan gives for the order of the nested families. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

section
variable {find : Name → Option RawBlock} {κ : Nat → Option (Nat × Nat)} {g : Nat}

theorem heads_new {d n n' : Nat} {t : Tree} (h : RawBlock.Heads κ d t n n') : n ≤ g → g < n' → ∃ i s, t.reads (d + i) ∧ κ i = some (g + 1, s) := by
  induction h with
  | old => intro h1 h2; omega
  | @new i s n h => intro h1 h2; obtain rfl : n = g := by omega
                    exact ⟨i, s, rfl, h⟩
  | arg _ _ ih => intro h1 h2; exact have ⟨i, s, h, h'⟩ := ih h1 h2; ⟨i, s, .inl h, h'⟩

/-- The scan counts `g` where a variable of the container `g + 1` stands. -/
theorem scans_new {d n n' : Nat} {t : Tree} (h : RawBlock.Scans find κ d t n n') : n ≤ g → g < n' → ∃ i s, t.reads (d + i) ∧ κ i = some (g + 1, s) := by
  induction h with
  | bound | plain | own | sort | const | lit => intro h1 h2; omega
  | nest h => exact heads_new h
  | @app d f a n m n' _ _ _ i1 i2 =>
    intro h1 h2
    rcases Nat.lt_or_ge g m with h | h
    · exact have ⟨i, s, h, h'⟩ := i1 h1 h; ⟨i, s, .inl h, h'⟩
    · exact have ⟨i, s, h, h'⟩ := i2 h h2; ⟨i, s, .inr h, h'⟩
  | @lam d f a n m n' _ _ i1 i2 | @pi d f a n m n' _ _ i1 i2 =>
    intro h1 h2
    rcases Nat.lt_or_ge g m with h | h
    · exact have ⟨i, s, h, h'⟩ := i1 h1 h; ⟨i, s, .inl h, h'⟩
    · exact have ⟨i, s, h, h'⟩ := i2 h h2; ⟨i, s, .inr (Nat.add_right_comm .. ▸ h), h'⟩
  | @letE d A v t n m m' n' _ _ _ i1 i2 i3 =>
    intro h1 h2
    rcases Nat.lt_or_ge g m with h | h
    · exact have ⟨i, s, h, h'⟩ := i1 h1 h; ⟨i, s, .inl h, h'⟩
    rcases Nat.lt_or_ge g m' with h' | h'
    · exact have ⟨i, s, h, h'⟩ := i2 h h'; ⟨i, s, .inr (.inl h), h'⟩
    · exact have ⟨i, s, h, h'⟩ := i3 h' h2; ⟨i, s, .inr (.inr (Nat.add_right_comm .. ▸ h)), h'⟩
  | proj _ ih => exact ih

theorem run_new {α : Type} {R : α → Nat → Nat → Prop} {l : List α} {n n' : Nat} (h : RawBlock.Run R l n n') : n ≤ g → g < n' →
    ∃ (i : Nat) (a : α) (k k' : Nat), l[i]? = some a ∧ R a k k' ∧ k ≤ g ∧ g < k' := by
  induction h with
  | nil => intro h1 h2; omega
  | @cons a as n m n' h _ ih =>
    intro h1 h2
    rcases Nat.lt_or_ge g m with h3 | h3
    · exact ⟨0, a, _, _, rfl, h, h1, h3⟩
    · exact have ⟨i, x, h⟩ := ih h3 h2; ⟨i + 1, x, h⟩

theorem step_new {N : Nat → Nat} : ∀ {n : Nat}, N 0 ≤ g → g < N n → ∃ m < n, N m ≤ g ∧ g < N (m + 1)
  | 0, h, h' => by omega
  | n + 1, h, h' => by
    rcases Nat.lt_or_ge g (N n) with h1 | h1
    · exact have ⟨m, h2, h3⟩ := step_new h h1; ⟨m, by omega, h3⟩
    · exact ⟨n, by omega, h1, h'⟩

end

theorem foldr_reads {t : Tree} : ∀ {As : List Tree} {i : Nat}, (As.foldr .pi t).reads i →
    (∃ (j : Nat) (A : Tree), As[j]? = some A ∧ A.reads (j + i)) ∨ t.reads (As.length + i)
  | [], i, h => .inr (by simpa using h)
  | A :: As, i, h => by
    rcases h with h | h
    · exact .inl ⟨0, A, rfl, by simpa using h⟩
    · rcases foldr_reads h with ⟨j, B, h1, h2⟩ | h1
      · exact .inl ⟨j + 1, B, h1, by rwa [Nat.add_assoc, Nat.add_comm 1]⟩
      · exact .inr (by rwa [List.length_cons, Nat.add_assoc, Nat.add_comm 1])

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {Y : Judgements Φ}

theorem first_mono {g : Nat} : ∀ {n : Nat}, S.first Φ r g ≤ S.first Φ r (g + n)
  | 0 => Nat.le_refl _
  | n + 1 => by
    refine Nat.le_trans (first_mono (n := n)) ?_
    rw [← Nat.add_assoc, DSkel.first, DSkel.first, List.take_add_one, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _

theorem class_lt {p p' g g' s s' : Nat} (h : (S.classes Φ r)[p]? = some (g, s)) (h' : (S.classes Φ r)[p']? = some (g', s')) (hg : g < g') : p < p' := by
  obtain ⟨h1, h2, rfl⟩ := DSkel.class_pos h
  obtain ⟨h3, h4, rfl⟩ := DSkel.class_pos h'
  obtain ⟨n, rfl⟩ : ∃ n, g' = g + 1 + n := ⟨g' - g - 1, by omega⟩
  have := first_mono (S := S) (Φ := Φ) (r := r) (g := g + 1) (n := n)
  have e : S.first Φ r (g + 1) = S.first Φ r g + (S.record Φ r g).types.length := by
    obtain ⟨K, hK⟩ := S.groups_some (Φ := Φ) (b := r) h1
    rw [DSkel.first, List.take_add_one, List.map_append, List.sum_append, hK]
    simp [DSkel.first, (DSkel.groups_get hK).1]
  omega

section
variable (H : Delivered Y D c r S F Ms Gs)
include H

theorem class_famOf {p g s : Nat} (hk : (S.classes Φ r)[p]? = some (g + 1, s)) : ∃ J, S.insts[g]? = some J ∧ (recordOf Φ r J.head) = S.record Φ r (g + 1) ∧
    (blockOf Φ r S F).fams[p]? = some (famOf Φ r S F (some (J.levels.map (lv r.params), J.params.map fun t => (tm r.params t).instMany (selves r S))) false false p (g + 1, s)) ∧
    famOf Φ r S F (some (J.levels.map (lv r.params), J.params.map fun t => (tm r.params t).instMany (selves r S))) false false p (g + 1, s) ∈ (blockOf Φ r S F).nested := by
  have hp : p < (blockOf Φ r S F).fams.length := by rw [fams_length H, H.flat.count]; exact (List.getElem?_eq_some_iff.1 hk).1
  have hf := List.getElem?_eq_getElem hp
  rcases fams_from H hf with ⟨a, e, h1, -⟩ | ⟨g', s', J, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · cases h1.symm.trans hk
  · cases h1.symm.trans hk
    exact ⟨J, h3, h5.symm, h7 ▸ hf, h7 ▸ List.mem_of_getElem? h8⟩

/-- A field of family `p` that reads the variable for family `k`. -/
theorem occurs_of {p k i j : Nat} {f : Family} {G : DCtor} {t : Tree} (hf : (blockOf Φ r S F).fams[p]? = some f) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G)
    (ht : G.fields[j]? = some t) (h : t.reads (j + (F.own.length - 1 - k))) : (blockOf Φ r S F).occursIn k f = true := by
  obtain ⟨c, o, a, e, h1, rfl⟩ := fams_get H hf
  obtain ⟨Cs, h2, h3⟩ := H.flat.nctors p c h1
  have hi : i < Cs.length := by simp only [DGroup.ctor, h2, Option.bind_some] at hG; exact (List.getElem?_eq_some_iff.1 hG).1
  have hq := List.getElem?_eq_getElem (l := S.ctorsAt Φ r c) (i := i) (h3 ▸ hi)
  have h4 : ∃ a : Field, (ctorOf r F p i ((S.ctorsAt Φ r c)[i]'(h3 ▸ hi)) G).fields[j]? = some a ∧ a.type = tm r.params t := by
    simp only [ctorOf, List.getElem?_mapIdx, ht, Option.map_some]; exact ⟨_, rfl, rfl⟩
  obtain ⟨x, h4, h5⟩ := h4
  simp only [Block.occursIn, List.any_eq_true, Prod.exists, List.mem_zipIdx_iff_getElem?]
  refine ⟨ctorOf r F p i ((S.ctorsAt Φ r c)[i]'(h3 ▸ hi)) G, List.mem_of_getElem? (i := i) (by simp only [famOf, List.getElem?_mapIdx, hq, Option.map_some, hG, Option.getD_some]), x, j, h4, ?_⟩
  rw [fams_length H, h5]; exact hasVar_reads.2 h

/-- **A container stands after a family that uses it.** -/
theorem reached_ok {p g s : Nat} (hk : (S.classes Φ r)[p]? = some (g + 1, s)) : ∃ (p' k s' i j : Nat) (G : DCtor) (t : Tree), p' < p ∧ (S.classes Φ r)[k]? = some (g + 1, s') ∧
    DGroup.ctor ⟨F.own, F.ctors⟩ p' i = some G ∧ G.fields[j]? = some t ∧ t.reads (j + (F.own.length - 1 - k)) := by
  obtain ⟨N, h1, h2, h3⟩ := H.texts.scans
  obtain ⟨hg, -, -⟩ := DSkel.class_pos hk
  obtain ⟨g', h4, h5, h6⟩ := step_new (N := N) (g := g) (n := S.insts.length + 1) (by omega) (by omega)
  obtain ⟨h7, h8⟩ := h3 g' (by omega)
  obtain ⟨s₀, Ts, _, _, h9, h10, h11, h12⟩ := run_new h8 h5 h6
  obtain ⟨i, T, _, _, h13, h14, h15, h16⟩ := run_new h10 h11 h12
  obtain ⟨v, s', h17, h18⟩ := scans_new h14 h15 h16
  simp only [DSkel.flatCtors, List.getElem?_map, Option.map_eq_some_iff] at h9
  obtain ⟨s₁, h19, rfl⟩ := h9
  have hs : s₁ < (S.record Φ r g').types.length := by simpa using List.mem_of_getElem? h19
  have hp := DSkel.class_get' (S := S) (Φ := Φ) (b := r) (by omega) hs
  obtain ⟨Cs, h20, h21⟩ := H.flat.nctors _ _ hp
  simp only [DSkel.ctorTrees, List.getD_eq_getElem?_getD, h20, Option.getD_some, List.getElem?_map, Option.map_eq_some_iff] at h13
  obtain ⟨G, h22, rfl⟩ := h13
  have hG : DGroup.ctor ⟨F.own, F.ctors⟩ (S.first Φ r g' + s₁) i = some G := by simp [DGroup.ctor, h20, h22]
  have hv : v < F.own.length := by
    by_contra hv
    rw [DSkel.flatClass, ite_eq_right hv] at h18; cases h18
  rw [DSkel.flatClass, ite_eq_left hv] at h18
  have hlt := class_lt hp hk (by omega)
  have hlt' := class_lt hp h18 (by omega)
  rw [Nat.zero_add, DSkel.ctorTree] at h17
  rcases foldr_reads h17 with ⟨j, t, h23, h24⟩ | h23
  · exact ⟨_, _, s', i, j, G, t, hlt, h18, hG, h23, by rwa [show F.own.length - 1 - (F.own.length - 1 - v) = v by omega]⟩
  · exfalso
    have hpl : S.first Φ r g' + s₁ < F.own.length := by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 hp).1
    rcases Tree.reads_apps _ _ h23 with h24 | ⟨t, h24, h25⟩
    · have h24 : _ = _ := h24
      omega
    · have h4 := H.flatGroups.own
      obtain ⟨φ, -, h6, -, h7'⟩ := h4 _ i G hG
      have hR := base_roles (F := F) (C := G) h6 (Nat.le_refl _)
      have := hR.free (P := RRole.Fixed) (fun _ h => h) (h7' t h24).2 _ h25
      omega

theorem reached_block {p g s : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) : (blockOf Φ r S F).reached B₀ p f = true := by
  obtain ⟨p', k, s', i, j, G, x, h1, h2, h3, h4, h5⟩ := reached_ok H hk
  obtain ⟨J₁, e1, -, h6, -⟩ := class_famOf H hk
  cases e1.symm.trans hJ
  cases h6.symm.trans hf
  obtain ⟨J₁, e1, e2, h7, -⟩ := class_famOf H h2
  cases e1.symm.trans hJ
  have hp' : p' < (blockOf Φ r S F).fams.length := Nat.lt_trans h1 (List.getElem?_eq_some_iff.1 h6).1
  have hs' : s' < b'.types.length := by rw [← P.record, e2]; exact (DSkel.class_pos h2).2.1
  simp only [Block.reached, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists, List.mem_zipIdx_iff_getElem?, List.contains_iff_mem]
  refine ⟨_, k, h7, ⟨rfl, ?_⟩, _, List.mem_of_getElem? (i := p') (by rw [List.getElem?_take, ite_eq_left h1, List.getElem?_eq_getElem hp']),
    occurs_of H (List.getElem?_eq_getElem hp') h3 h4 h5⟩
  have h8 := List.getElem?_eq_getElem (l := B₀.own) (i := s') (by rw [P.body.ntypes]; exact hs')
  have h9 := (P.body.type s' _ _ (List.getElem?_eq_getElem hs') h8).1
  refine List.mem_map.2 ⟨_, List.mem_of_getElem? h8, ?_⟩
  rw [h9]
  simp [famOf, DSkel.typeAt, ← e2, P.record, hs']

theorem together_ok {p g s : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) : (blockOf Φ r S F).together B₀ f = true := by
  obtain ⟨J₁, e1, e2, h6, -⟩ := class_famOf H hk
  cases e1.symm.trans hJ
  cases h6.symm.trans hf
  simp only [Block.together, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  intro g' hg'
  obtain ⟨s', h1⟩ := List.getElem?_of_mem hg'
  have hs' : s' < b'.types.length := by rw [← P.body.ntypes]; exact (List.getElem?_eq_some_iff.1 h1).1
  have h2 := DSkel.class_get' (S := S) (Φ := Φ) (b := r) (g := g + 1) (s := s') (DSkel.class_pos hk).1 (by rw [← e2, P.record]; exact hs')
  obtain ⟨J₁, e1, -, -, h7⟩ := class_famOf H h2
  cases e1.symm.trans hJ
  refine ⟨_, h7, ?_, rfl⟩
  rw [(P.body.type s' _ _ (List.getElem?_eq_getElem hs') h1).1]
  simp [famOf, DSkel.typeAt, ← e2, P.record, hs']

/-- An argument of a container has the variable of a declared type. -/
theorem inst_reads (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) {J : DInst} (hJ : J ∈ S.insts) :
    ∃ X ∈ J.params.map (tm r.params), ∃ i < (blockOf Φ r S F).own.length, X.hasVar i = true := by
  obtain ⟨a, h1, n, h2, h3⟩ := H.flat.named _ (List.mem_map_of_mem hJ)
  obtain ⟨t, h4, rfl⟩ := List.mem_map.1 h1
  rcases (Tree.names_part.put _ _).mp h3 with h5 | ⟨i, h5, h6⟩
  · exact (names_far H hd hc ((inst_consts H hd hc hJ).2 t h4) n h2 h5).elim
  · refine ⟨_, List.mem_map_of_mem h4, i, ?_, hasVar_reads.2 (by simpa using h5)⟩
    unfold ownPut at h6
    split at h6
    · next h => simpa [blockOf, ownFams, RawBlock.typeNames] using h
    · cases h6

end

end Soulgem.Conn
