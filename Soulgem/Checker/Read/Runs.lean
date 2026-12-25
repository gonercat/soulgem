module

public import Soulgem.Checker.Read.Loop

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {M m m0 m' : Mem} {l l' : Loc} {F n0 p0 : Nat} {σ τ : State}

structure Point where
  node : Nat
  frozen : Nat
  name : Nat
  level : Nat
  decl : Nat

structure Agree (M : Mem) (p : Point) (τ : State) : Prop where
  few : p.node ≤ 10 ^ 9 ∧ p.frozen ≤ 2 ^ 30
  dense : ∀ v, τ.terms[v]?.isSome ↔ v < p.node
  old : ∀ v < p.node, Frozen M v → placeOf M v < 2 ^ 30 → ∃ t, τ.terms[v]? = some t ∧ Held M (placeOf M v) t
  used : ∀ e < p.frozen, ∃ v < p.node, Frozen M v ∧ placeOf M v = e
  names : Names M τ.names p.name
  levels : ∀ v, τ.levels[v]? = if v < p.level then some (levelOf M v) else none
  bounds : 0 < p.level ∧ p.level ≤ levelCount M
  levelsOk : ∀ i < p.level, i ≠ 0 → LevelOk M i
  decls : Declared M τ p.decl

structure Start (M : Mem) (p q : Point) (m : Mem) (l : Loc) : Prop where
  like : Like M m
  count : rd m .gl 37 = 2 ^ 30 + (q.node - p.node)
  size : l 34 ≤ high
  first : l 30 = p.node ∧ l 31 = 0 ∧ l 32 = p.frozen ∧ l 33 = p.name ∧ l 26 = p.level ∧ l 25 = p.decl
  last : l 28 = q.node ∧ l 29 = q.frozen ∧ l 27 = q.name ∧ l 24 = q.level ∧ l 23 = q.decl

theorem bytes_inj {a b : List Char} (h : bytes a = bytes b) : a = b := by
  have h : enc a = enc b := (List.map_inj_right fun x y e => UInt8.toNat_inj.mp e).mp h
  have : String.ofList a = String.ofList b := by
    rw [← String.toByteArray_inj, String.toByteArray_ofList, String.toByteArray_ofList,
      List.utf8Encode_eq_toByteArray, List.utf8Encode_eq_toByteArray]
    exact congrArg _ h
  simpa using congrArg String.toList this

structure Own (M : Mem) (F : Nat) (m : Mem) (v : Nat) (t : Tree) : Prop where
  held : Held m (rd m .rn (v - F)) t
  id : Frozen M v ∧ rd m .rn (v - F) = placeOf M v ∧ placeOf M v < 2 ^ 30 ∨
    ¬ Frozen M v ∧ rd m .rn (v - F) = 2 ^ 30 + (v - F)

structure RunRead (M : Mem) (p q : Point) (s : List Char) (σ τ : State) (m : Mem) : Prop where
  cut : ∀ t, lines (s ++ t) = lines s ++ lines t
  read : (lines s).foldlM State.lineText σ = some τ
  agree : Agree M q τ
  like : Like M m
  rest : ∀ e < rd m .gl 37, 2 ^ 30 ≤ e → rd m .nd e ≠ 0 → ∃ t, Held m e t
  rows : ∀ j, 2 ^ 30 + j < rd m .gl 37 → rd m .nd (2 ^ 30 + j) / 2 ^ 58 = 51 ∨ rd m .nd (2 ^ 30 + j) / 2 ^ 58 = 52 → row (rd m .nd (2 ^ 30 + j)) = j
  own : ∀ v, p.node ≤ v → v < q.node → ∃ t, τ.terms[v]? = some t ∧ Own M p.node m v t

theorem Good.turn (G : Good M m0 F n0 τ m l) (hm : ∀ c, c ≠ .tx → c ≠ .wm → ∀ i, rd m' c i = rd m c i)
    (hl : ∀ y ∈ [30, 31, 32, 33, 26, 25], l' y = l y) : Good M (fun c => if c = .tx ∨ c = .wm then m' c else m0 c) F n0 τ m' l' := by
  generalize e : (fun c => if c = .tx ∨ c = .wm then m' c else m0 c : Mem) = m1
  have o : ∀ c, c ≠ .tx → c ≠ .wm → ∀ i, rd m1 c i = rd m0 c i := fun c h1 h2 i => by rw [← e]; simp [rd, h1, h2]
  have n : ∀ c, c = .tx ∨ c = .wm → ∀ i, rd m1 c i = rd m' c i := fun c h i => by rw [← e]; simp [rd, h]
  have q : ∀ c ∈ .rl :: frozenCols, c ≠ .tx ∧ c ≠ .wm := by decide
  have L : Like m0 m1 := ⟨fun c hc => o c (q c (.tail _ hc)).1 (q c (.tail _ hc)).2, fun i _ => o .rl (by decide) (by decide) i, fun i _ => o .gl (by decide) (by decide) i,
    fun i _ => ⟨o .nd (by decide) (by decide) i, o .mk (by decide) (by decide) i⟩⟩
  have L' : Like m m' := ⟨fun c hc => hm c (q c (.tail _ hc)).1 (q c (.tail _ hc)).2, fun i _ => hm .rl (by decide) (by decide) i, fun i _ => hm .gl (by decide) (by decide) i,
    fun i _ => ⟨hm .nd (by decide) (by decide) i, hm .mk (by decide) (by decide) i⟩⟩
  have N := G.nodes
  have h30 := hl 30 (by decide); have h31 := hl 31 (by decide); have h32 := hl 32 (by decide)
  have h33 := hl 33 (by decide); have h26 := hl 26 (by decide); have h25 := hl 25 (by decide)
  have g1 : lastName m1 = lastName m0 := L.gl 144 (by decide)
  have g2 : levelCount m1 = levelCount m0 := L.gl 35 (by decide)
  have held : ∀ {e t}, Held m e t → Held m' e t := fun h => h.move L'.toKept fun i _ =>
    ⟨⟨hm _ (by decide) (by decide) _, hm _ (by decide) (by decide) _⟩, fun _ j _ => by simp only [letCell, hm .nd (by decide) (by decide)]; split <;> exact hm _ (by decide) (by decide) _,
      fun _ j _ => by simp only [projCell, hm .nd (by decide) (by decide)]; split <;> exact hm _ (by decide) (by decide) _⟩
  refine ⟨⟨h30.trans N.first, h31 ▸ N.few, fun v => by rw [h31]; exact N.dense v, fun c hc i => ?_, fun i hi => ?_, fun j hj => ?_, fun j hj hf => ?_, fun j hj => ?_,
    fun v hv hf hp => ?_, ?_⟩, h33 ▸ G.names.like L, fun v => ?_, ?_, fun i hi h0 => ?_, h25 ▸ G.decls, L.trans G.like⟩
  · by_cases h : c = .tx ∨ c = .wm
    · exact (n c h i).symm
    · have h1 : c ≠ .tx := fun e => h (.inl e)
      have h2 : c ≠ .wm := fun e => h (.inr e)
      rw [hm c h1 h2, o c h1 h2]; exact N.kept c hc i
  · rw [hm _ (by decide) (by decide), hm _ (by decide) (by decide), o _ (by decide) (by decide), o _ (by decide) (by decide)]; exact N.low i hi
  · rw [hm _ (by decide) (by decide)]; exact N.own j (h31 ▸ hj)
  · rw [hm _ (by decide) (by decide)]; exact N.blank j (h31 ▸ hj) ((L.frozen _).1.mp hf)
  · obtain ⟨t, a1, a2, a3⟩ := N.ids j (h31 ▸ hj)
    refine ⟨t, a1, ?_, ?_⟩
    · rw [hm _ (by decide) (by decide)]; exact held a2
    · rw [hm _ (by decide) (by decide), (L.frozen _).1, (L.frozen _).2]; exact a3
  · rw [(L.frozen v).1] at hf; rw [(L.frozen v).2] at hp ⊢
    obtain ⟨t, a1, a2⟩ := N.old v hv hf hp
    exact ⟨t, a1, L.held hp a2⟩
  · obtain ⟨a1, a2, a3⟩ := N.next
    refine ⟨h32 ▸ a1, h32 ▸ a2, fun e b1 b2 => ?_⟩
    obtain ⟨j, c1, c2, c3⟩ := a3 e b1 (h32 ▸ b2)
    exact ⟨j, h31 ▸ c1, (L.frozen _).1.mpr c2, (L.frozen _).2.trans c3⟩
  · rw [G.levels, h26]; split
    · next h => rw [L.toKept.level (Nat.lt_of_lt_of_le h G.bounds.2)]
    · rfl
  · rw [h26, g2]; exact G.bounds
  · have hi := h26 ▸ hi
    simpa only [LevelOk, g1, L.rl i (Nat.lt_of_lt_of_le hi G.bounds.2)] using G.levelsOk i hi h0

theorem Start.upto {p q : Point} (S : Start M p q m l) (A : Agree M p σ) :
    Upto M m (l 40) p.node p.frozen σ [] σ m l := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := S.first
  have K := S.like.toKept
  have few := A.few
  have g1 : lastName m = lastName M := S.like.gl 144 (by decide)
  have g2 : levelCount m = levelCount M := S.like.gl 35 (by decide)
  refine ⟨trivial, rfl, fun t => by simp [lines], by simp [lines], ⟨⟨b1, by omega, fun v => ?_, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
    fun j hj => by omega, fun j hj => by omega, fun j hj => by omega, fun v hv hf hp => ?_, ⟨by omega, by omega, fun e h1 h2 => by omega⟩⟩,
    ?_, fun v => ?_, ?_, fun i hi h0 => ?_, ?_, ?_⟩⟩
  · rw [A.dense, b2]; rfl
  · rw [(S.like.frozen v).1] at hf; rw [(S.like.frozen v).2] at hp ⊢
    obtain ⟨t, h1, h2⟩ := A.old v hv hf hp
    exact ⟨t, h1, S.like.held hp h2⟩
  · rw [b4]; exact A.names.like S.like
  · rw [A.levels, b5]; split
    · next h => rw [K.level (Nat.lt_of_lt_of_le h A.bounds.2)]
    · rfl
  · rw [b5, g2]; exact A.bounds
  · simpa only [LevelOk, g1, S.like.rl i (Nat.lt_of_lt_of_le (b5 ▸ hi) A.bounds.2)] using A.levelsOk i (b5 ▸ hi) h0
  · rw [b6]; exact A.decls
  · exact S.like

/-- Counts: 28 nodes, 29 frozen ids, 27 names, 24 levels, 23 declarations. -/
def counts : Stmt :=
  need (.and (.eq (.add (x 30) (x 31)) (x 28)) (.and (.eq (x 32) (x 29)) (.and (.eq (x 33) (x 27)) (.and (.eq (x 26) (x 24)) (.eq (x 25) (x 23))))))

theorem counts_ok {p q : Point} {s : List Char} (G : Good M m p.node p.frozen τ m' l') (A : Agree M p σ) (cut : ∀ t, lines (s ++ t) = lines s ++ lines t)
    (read : (lines s).foldlM State.lineText σ = some τ) (count' : rd m' .gl 37 = 2 ^ 30 + (q.node - p.node))
    (last : l' 28 = q.node ∧ l' 29 = q.frozen ∧ l' 27 = q.name ∧ l' 24 = q.level ∧ l' 23 = q.decl) :
    Ends Pr k counts (fun m₁ l₁ => m' = m₁ ∧ l' = l₁ ∧ RunRead M p q s σ τ m' ∧ rd m' .gl 37 = 2 ^ 30 + l' 31 ∧ l' 25 = q.decl) m' l' := by
  refine wp_need ?_
  simp only [Cnd.holds, Exp.eval, x]
  rintro ⟨h2, h3, h4, h5, h6⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := last
  have few := G.nodes.few
  have first := G.nodes.first
  replace h2 : p.node + l' 31 = q.node := by omega
  rw [c2] at h3; rw [c3] at h4; rw [c4] at h5; rw [c5] at h6
  have N := G.nodes
  have L := G.like
  have L' : Like M m' := N.like.trans L
  have K := L.toKept
  have g1 : lastName m = lastName M := L.gl 144 (by decide)
  have g2 : levelCount m = levelCount M := L.gl 35 (by decide)
  have own : ∀ v, p.node ≤ v → v < q.node → ∃ t, τ.terms[v]? = some t ∧ Own M p.node m' v t := by
    intro v h7 h8
    obtain ⟨t, d1, d2, d3⟩ := N.ids (v - p.node) (by omega)
    rw [Nat.add_sub_cancel' h7] at d1 d3
    rw [(L.frozen v).1, (L.frozen v).2] at d3
    refine ⟨t, d1, d2, ?_⟩
    rcases d3 with ⟨e1, e2, e3⟩ | e
    · exact .inl ⟨e1, e2, e2 ▸ e3⟩
    · exact .inr e
  refine ⟨trivial, trivial, ?_, by omega, h6⟩
  refine ⟨cut, read, ⟨by have := N.few; have := N.next; omega, fun v => by rw [N.dense, h2], fun v hv hf hp => ?_, fun e he => ?_,
    ?_, fun v => ?_, ?_, fun i hi h0 => ?_, ?_⟩, L', fun e h1 h2 h3 => ?_, fun j h => N.own j (by omega), own⟩
  rotate_right
  · obtain ⟨j, rfl⟩ : ∃ j, e = 2 ^ 30 + j := ⟨e - 2 ^ 30, by omega⟩
    have hj : j < l' 31 := by omega
    obtain ⟨t, -, d2, ⟨d3, -⟩ | ⟨-, d3⟩⟩ := N.ids j hj
    · exact absurd (N.blank j hj d3) h3
    · exact ⟨t, d3 ▸ d2⟩
  · by_cases hv' : v < p.node
    · obtain ⟨t, d1, d2⟩ := N.old v hv' ((L.frozen v).1.mpr hf) (by rw [(L.frozen v).2]; exact hp)
      rw [(L.frozen v).2] at d2
      exact ⟨t, d1, L.symm.held hp d2⟩
    · obtain ⟨t, d1, d2, ⟨_, d3, _⟩ | ⟨d3, _⟩⟩ := own v (by omega) hv
      · exact ⟨t, d1, L'.symm.held hp (d3 ▸ d2)⟩
      · exact absurd hf d3
  · by_cases he' : e < p.frozen
    · obtain ⟨v, d1, d2⟩ := A.used e he'; exact ⟨v, by omega, d2⟩
    · obtain ⟨j, d1, d2, d3⟩ := N.next.2.2 e (by omega) (by omega)
      rw [(L.frozen _).1] at d2; rw [(L.frozen _).2] at d3
      exact ⟨_, by omega, d2, d3⟩
  · rw [← h4]; exact G.names.like L.symm
  · have := G.bounds.2
    rw [G.levels, h5]; split
    · next h => rw [K.level (by omega)]
    · rfl
  · rw [← h5, ← g2]; exact G.bounds
  · have := G.bounds.2
    simpa only [LevelOk, g1, L.rl i (by omega)] using G.levelsOk i (h5 ▸ hi) h0
  · exact h6 ▸ G.decls

theorem line_terms {j : Json} (h : σ.line j = some τ) {v : Nat} {t : Tree} (ht : σ.terms[v]? = some t) :
    τ.terms[v]? = some t := by
  have entry : ∀ {key kind i v'}, σ.entry key i kind v' = some τ → τ.terms[v]? = some t := by
    intro key kind i v' h
    unfold State.entry at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h; split at h <;> cases h; exact ht
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h; split at h <;> cases h; exact ht
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      split at h
      · cases h
      · next hn =>
        cases h
        have : i ≠ v := by
          rintro rfl
          exact hn (Std.HashMap.isSome_getElem?_iff_mem.mp (by rw [ht]; rfl))
        show (σ.terms.insert i _)[v]? = _
        rw [Std.HashMap.getElem?_insert]; simp [this, ht]
    · cases h
  unfold State.line at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; cases h; exact ht
  · split at h <;> (simp only [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; exact entry h)
  · cases h

theorem lines_terms {v : Nat} {t : Tree} : ∀ {ls : List (List Char)} {σ : State}, ls.foldlM State.lineText σ = some τ →
    σ.terms[v]? = some t → τ.terms[v]? = some t
  | [], σ, h, ht => by cases h; exact ht
  | a :: ls, σ, h, ht => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨υ, h1, h2⟩ := h
    simp only [State.lineText, Option.bind_eq_some_iff] at h1
    obtain ⟨j, _, h1⟩ := h1
    exact lines_terms h2 (line_terms h1 ht)

def _root_.Soulgem.State.Le (σ τ : State) : Prop := ∀ (v : Nat) (t : Tree), σ.terms[v]? = some t → τ.terms[v]? = some t

theorem runs_ok {p : Nat → Point} {s : Nat → List Char} {X : Nat → State → Prop} {m : Nat → Mem} {r : Nat}
    (h : ∀ k < r, ∀ σ, Agree M (p k) σ → ∃ τ, RunRead M (p k) (p (k + 1)) (s k) σ τ (m k) ∧ X k τ) (A : Agree M (p 0) σ) :
    ∃ τ, (∀ t, lines ((List.range r).flatMap s ++ t) = lines ((List.range r).flatMap s) ++ lines t) ∧
      (lines ((List.range r).flatMap s)).foldlM State.lineText σ = some τ ∧ Agree M (p r) τ ∧
      ∀ k < r, ∃ σ υ, Agree M (p k) σ ∧ RunRead M (p k) (p (k + 1)) (s k) σ υ (m k) ∧ X k υ ∧ υ.Le τ := by
  induction r with
  | zero => exact ⟨σ, by simp [lines], by simp [lines], A, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ r ih =>
    obtain ⟨τ, cut, h1, h2, h3⟩ := ih fun k hk => h k (by omega)
    obtain ⟨υ, R, x⟩ := h r (by omega) τ h2
    refine ⟨υ, fun t => ?_, ?_, R.agree, fun k hk => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.append_assoc, cut, cut]; simp [R.cut]
    · rw [List.range_succ, List.flatMap_append, cut, List.foldlM_append, h1]; simpa using R.read
    · by_cases hk' : k = r
      · subst hk'; exact ⟨τ, υ, h2, R, x, fun _ _ h => h⟩
      · obtain ⟨σ', υ', a0, a1, a2, a3⟩ := h3 k (by omega)
        exact ⟨σ', υ', a0, a1, a2, fun v t h => lines_terms R.read (a3 v t h)⟩

end Soulgem.Reader
