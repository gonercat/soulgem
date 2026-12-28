module

public import Soulgem.Checker.Gate.Blocks
public import Soulgem.Checker.Gate.BlocksOk

@[expose] public section

namespace Soulgem.GateW

open RO

def namesAt (z : Scr) (N : Nat → Name) (a n : Word) : List Name :=
  (List.range n.toNat).map fun i => N (z 73 (a + .ofNat 32 i)).toNat

def kind : Bool × Info → Word
  | (false, _) => 0
  | (_, .plain ..) => 1
  | (_, .type _) => 2
  | (_, .ctor _) => 3
  | (_, .recursor _) => 4
  | (_, .quot ..) => 5

def rawKind (i : Info) : Word := kind (true, i)

structure Consts (z : Scr) (n nc : Nat) (N : Nat → Name) (I : Nat → Bool × Info) : Prop where
  const : ∀ j : Word, j.toNat < nc → z 70 j = kind (I j.toNat) ∧ (I j.toNat).2.name = N (z 66 j).toNat ∧
    ∀ t, (I j.toNat).2 = .type t → t.all = namesAt z N (z 71 j) (z 72 j) ∧
      t.ctors = namesAt z N (z 74 j) (z 75 j) ∧ t.nnested = (z 76 j).toNat ∧
      (∀ i < z 72 j, (z 73 (z 71 j + i)).toNat ≤ n) ∧ ∀ i < z 75 j, (z 73 (z 74 j + i)).toNat ≤ n
  raw : ∀ j : Word, j.toNat < nc → z 104 j = rawKind (I j.toNat).2

structure Spelling (spell : String → List Nat) : Prop where
  injective : ∀ s t, spell s = spell t → s = t
  plain : ∀ s : String, (∀ c ∈ s.toList, c.isAlphanum ∨ c = '_') → spell s = s.toList.map (·.toNat)

theorem mem_namesAt {z : Scr} {N : Nat → Name} {a n : Word} {x : Name} :
    x ∈ namesAt z N a n ↔ ∃ i < n, x = N (z 73 (a + i)).toNat := by
  simp only [namesAt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨.ofNat 32 i, by bv_omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.toNat, by bv_omega, by simp⟩

theorem recText (i : Nat) : (s!"rec_{i + 1}").toList = 'r' :: 'e' :: 'c' :: '_' :: Nat.toDigits 10 (i + 1) := by
  simp [toString, Nat.toList_repr]

theorem recPlain (i : Nat) : ∀ c ∈ (s!"rec_{i + 1}").toList, c.isAlphanum ∨ c = '_' := by
  intro c hc
  rw [recText] at hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | rfl | hc
  · decide
  · decide
  · decide
  · decide
  · exact .inl (by simp [Char.isAlphanum, Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc])

section
variable {z : Scr} {n nc : Word} {N : Nat → Name} {I : Nat → Bool × Info} {f : File}
  {spell : String → List Nat} (hs : Spelling spell) (hN : Names spell z n.toNat N)
  (hc : Consts z n.toNat nc.toNat N I) (hf : f.infos = (List.range nc.toNat).map I)
  (inj : ∀ a b : Word, a ≤ n → b ≤ n → N a.toNat = N b.toNat → a = b)
  (back : ∀ j < nc, z 66 j ≤ n ∧ z 67 (z 66 j) = j)
  (hb : ∀ j < nc, (z 104 j = 2 → TypeOk z nc j) ∧ (z 104 j = 3 → CtorOk z nc j) ∧
    NameOk z nc j)

include hc hf in
theorem record_const {i : Info} (hi : i ∈ f.records) : ∃ j < nc, (I j.toNat).2 = i ∧
    z 104 j = rawKind i ∧ i.name = N (z 66 j).toNat := by
  rw [File.records, hf, List.map_map] at hi
  obtain ⟨j, hj, h⟩ := List.mem_map.mp hi
  have hj := List.mem_range.mp hj
  have e : (BitVec.ofNat 32 j).toNat = j := by bv_omega
  have h1 := hc.raw (.ofNat 32 j) (by bv_omega)
  have h2 := (hc.const (.ofNat 32 j) (by bv_omega)).2.1
  rw [e, show (I j).2 = i from h] at h1 h2
  exact ⟨.ofNat 32 j, by bv_omega, by rw [e]; exact h, h1, h2⟩

include hf in
theorem const_mem {j : Word} (hj : j < nc) : (I j.toNat).2 ∈ f.records := by
  rw [File.records, hf, List.map_map]
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr hj, rfl⟩

include hc hf in
theorem const_type {j : Word} (hj : j < nc) (h : z 104 j = 2) : ∃ t, .type t ∈ f.records ∧
    (I j.toNat).2 = .type t ∧ t.name = N (z 66 j).toNat := by
  have h1 := const_mem hf hj
  have h2 := (hc.const j hj).2.1
  have h3 := h.symm.trans (hc.raw j hj)
  generalize (I j.toNat).2 = i at h1 h2 h3
  cases i with
  | type t => exact ⟨t, h1, rfl, h2⟩
  | _ => simp [rawKind, kind] at h3

include hc hf in
theorem const_ctor {j : Word} (hj : j < nc) (h : z 104 j = 3) : ∃ t, .ctor t ∈ f.records ∧
    t.name = N (z 66 j).toNat := by
  have h1 := const_mem hf hj
  have h2 := (hc.const j hj).2.1
  have h3 := h.symm.trans (hc.raw j hj)
  generalize (I j.toNat).2 = i at h1 h2 h3
  cases i with
  | ctor t => exact ⟨t, h1, h2⟩
  | _ => simp [rawKind, kind] at h3

theorem head_namesAt {a n : Word} (h0 : 0 < n) : (namesAt z N a n).head? = some (N (z 73 a).toNat) := by
  obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by bv_omega⟩
  simp [namesAt, hk, List.range_succ_eq_map]

include inj in
theorem Listed.unique {j j' a a' m m' κ κ' : Word} (h : Listed z nc j a m κ) (h' : Listed z nc j' a' m' κ')
    (hn : ∀ i < m, z 73 (a + i) ≤ n) (hn' : ∀ i < m', z 73 (a' + i) ≤ n) {i i' : Word} (hi : i < m)
    (hi' : i' < m') (e : N (z 73 (a + i)).toNat = N (z 73 (a' + i')).toNat) : j = j' ∧ i = i' := by
  have e := inj _ _ (hn i hi) (hn' i' hi') e
  have ⟨_, _, _, h1, h2⟩ := h i hi
  have ⟨_, _, _, h3, h4⟩ := h' i' hi'
  rw [e] at h1 h2
  exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩

include inj in
theorem Listed.nodup {j a m κ : Word} (h : Listed z nc j a m κ) (hn : ∀ i < m, z 73 (a + i) ≤ n) :
    (namesAt z N a m).Nodup := by
  refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
  refine List.Pairwise.imp_of_mem (fun {i k} hi hk hne e => hne ?_) List.nodup_range
  have hi := List.mem_range.mp hi
  have hk := List.mem_range.mp hk
  have := (Listed.unique inj h h hn hn (i := .ofNat 32 i) (i' := .ofNat 32 k) (by bv_omega) (by bv_omega) e).2
  bv_omega

include hs hN in
theorem name_of_generated {i : Word} (hi : 0 < i) (hi' : i ≤ n) (h : Generated z nc i)
    (h' : z 63 i ≠ 3 → Nested z i) : N i.toNat = (N (z 60 i).toNat).str "rec" ∨
      (0 < z 72 (z 67 (z 60 i)) ∧ z 73 (z 71 (z 67 (z 60 i))) = z 60 i) ∧
        ∃ k < (z 76 (z 67 (z 60 i))).toNat, N i.toNat = (N (z 60 i).toNat).str s!"rec_{k + 1}" := by
  obtain ⟨p1, ⟨s, p2, p3, p4⟩ | ⟨p2, _⟩⟩ := hN.name i hi hi'
  rotate_left; · rw [h.1.2.2] at p2; cases p2
  obtain ⟨_, ⟨c0, c1, c2⟩, c⟩ := h
  by_cases e : z 63 i = 3
  · left
    rw [p4, hs.injective s "rec" ?_]
    rw [← p3, e, hs.plain "rec" (by decide)]
    show [(z 64 (z 62 i + 0)).toNat, (z 64 (z 62 i + 1)).toNat, (z 64 (z 62 i + 2)).toNat] = _
    rw [c0, c1, c2]; decide
  · right
    obtain ⟨g1, g2, x, x1, x2, x3⟩ := h' e
    obtain ⟨c3, c4, _⟩ := c.resolve_left e
    refine ⟨⟨g2, g1⟩, x - 1, by omega, ?_⟩
    rw [p4, hs.injective s s!"rec_{x - 1 + 1}" ?_]
    have : (run (z 64) (z 62 i) (z 63 i).toNat).take 4 = run (z 64) (z 62 i) 4 := by
      refine List.ext_getElem (by simp [run]; bv_omega) fun k h1 h2 => by simp [run]
    rw [hs.plain _ (recPlain _), recText, ← p3, ← List.take_append_drop 4 (run _ _ _), x3, this,
      show x - 1 + 1 = x by omega]
    show [(z 64 (z 62 i + 0)).toNat, (z 64 (z 62 i + 1)).toNat, (z 64 (z 62 i + 2)).toNat,
      (z 64 (z 62 i + 3)).toNat] ++ _ = _
    rw [c0, c1, c2, c4]; rfl

include hs hN hc hf inj back hb in
theorem blocksOK : BlocksOK f.records := by
  have same {j k : Word} (hj : j < nc) (hk : k < nc) (e : N (z 66 j).toNat = N (z 66 k).toNat) : j = k := by
    have ⟨a1, a2⟩ := back j hj
    have ⟨b1, b2⟩ := back k hk
    exact a2.symm.trans ((congrArg (z 67) (inj _ _ a1 b1 e)).trans b2)
  have ty {j : Word} (hj : j < nc) (h2 : z 104 j = 2) {t : IndType} (e : (I j.toNat).2 = .type t) :
      TypeOk z nc j ∧ t.all = namesAt z N (z 71 j) (z 72 j) ∧ t.ctors = namesAt z N (z 74 j) (z 75 j) ∧
        t.nnested = (z 76 j).toNat ∧ (∀ i < z 72 j, z 73 (z 71 j + i) ≤ n) ∧
        ∀ i < z 75 j, z 73 (z 74 j + i) ≤ n :=
    have ⟨a, b, c, d, e⟩ := (hc.const j hj).2.2 t e
    ⟨(hb j hj).1 h2, a, b, c, d, e⟩
  have isHead {j : Word} (hj : j < nc) (h2 : z 104 j = 2) {t : IndType} (e : (I j.toNat).2 = .type t)
      (ht : t.all.head? = some t.name) : z 77 j = j := by
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, _⟩, b1, _, _, b4, _⟩ := ty hj h2 e
    have h0 : 0 < z 72 j := by bv_omega
    have hn := (hc.const j hj).2.1
    rw [e] at hn
    rw [b1, head_namesAt h0] at ht
    have := a7 0 h0
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, a6] at this
    rw [this, show t.name = N (z 66 j).toNat from hn] at ht
    exact same a1 hj (Option.some.inj ht)
  have allSame {j k : Word} (h3 : z 72 k = z 72 j)
      (h7 : ∀ i < z 72 j, z 73 (z 71 j + i) = z 73 (z 71 k + i)) :
      namesAt z N (z 71 j) (z 72 j) = namesAt z N (z 71 k) (z 72 k) := by
    rw [h3]
    exact List.map_congr_left fun i hi => by
      rw [h7 (.ofNat 32 i) (by have := List.mem_range.mp hi; bv_omega)]
  refine ⟨fun t ht => ?_, fun h hh h1 => ?_, fun c hc' => ?_, fun t ht => ?_, fun r hr => ?_⟩
  · obtain ⟨j, hj, e, h2, hn⟩ := record_const hc hf ht
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, _⟩, b1, _⟩ := ty hj h2 e
    obtain ⟨h, c1, c2, c3⟩ := const_type hc hf a1 a2
    obtain ⟨_, d1, _⟩ := ty a1 a2 c2
    have h0 : 0 < z 72 (z 77 j) := by bv_omega
    refine ⟨h, c1, by rw [d1, head_namesAt h0, a6, c3], by rw [b1, d1, allSame a3 a7], ?_⟩
    rw [d1, a3]
    exact mem_namesAt.mpr ⟨_, a4, by rw [a5]; exact hn⟩
  · obtain ⟨j, hj, e, h2, hn⟩ := record_const hc hf hh
    obtain ⟨⟨_, _, _, _, _, _, _, a8, _⟩, b1, _, _, b4, _⟩ := ty hj h2 e
    have a8 := a8 (isHead hj h2 e h1)
    refine ⟨b1 ▸ a8.nodup inj b4, fun x hx => ?_⟩
    rw [b1] at hx
    obtain ⟨i, hi, rfl⟩ := mem_namesAt.mp hx
    obtain ⟨c1, c2, c3, c4, _⟩ := a8 i hi
    obtain ⟨u, d1, d2, d3⟩ := const_type hc hf c1 c3
    obtain ⟨⟨_, _, f3, _, _, _, f7, _⟩, g1, _⟩ := ty c1 c3 d2
    refine ⟨u, d1, by rw [d3, c2], ?_⟩
    rw [c4] at f3 f7
    rw [g1, b1, allSame f3 f7]
  · obtain ⟨j, hj, e, h3, hn⟩ := record_const hc hf hc'
    obtain ⟨a1, a2, a3, a4⟩ := (hb j hj).2.1 h3
    obtain ⟨t, c1, c2, _⟩ := const_type hc hf a1 a2
    obtain ⟨_, _, b2, _⟩ := ty a1 a2 c2
    exact ⟨t, c1, b2 ▸ mem_namesAt.mpr ⟨_, a3, by rw [a4]; exact hn⟩⟩
  · obtain ⟨j, hj, e, h2, hn⟩ := record_const hc hf ht
    obtain ⟨⟨_, _, _, _, _, _, _, _, a9⟩, _, b2, _, _, b5⟩ := ty hj h2 e
    refine ⟨b2 ▸ a9.nodup inj b5, fun x hx => ⟨?_, fun u hu hx' => ?_⟩⟩ <;> rw [b2] at hx <;>
      obtain ⟨i, hi, rfl⟩ := mem_namesAt.mp hx
    · obtain ⟨c1, c2, c3, _⟩ := a9 i hi
      obtain ⟨c, d1, d2⟩ := const_ctor hc hf c1 c3
      exact ⟨c, d1, by rw [d2, c2]⟩
    · obtain ⟨k, hk, e', h2', _⟩ := record_const hc hf hu
      obtain ⟨⟨_, _, _, _, _, _, _, _, c9⟩, _, d2, _, _, d5⟩ := ty hk h2' e'
      rw [d2] at hx'
      obtain ⟨i', hi', ex⟩ := mem_namesAt.mp hx'
      obtain ⟨rfl, _⟩ := Listed.unique inj a9 c9 b5 d5 hi hi' ex
      rw [e] at e'
      cases e'
      rfl
  · obtain ⟨j, hj, e, h4, hn⟩ := record_const hc hf hr
    obtain ⟨a0, a1, a2⟩ := (hb j hj).2.2 h4
    have ⟨⟨⟨g1, g2⟩, g3, _⟩, _⟩ := id a1
    obtain ⟨t, c1, c2, c3⟩ := const_type hc hf g1 g3
    obtain ⟨_, b1, _, b3, _⟩ := ty g1 g3 c2
    rw [g2] at c3
    refine ⟨t, c1, ?_⟩
    rw [show r.name = _ from hn, c3]
    refine (name_of_generated hs hN a0 (back j hj).1 a1 a2).imp_right fun ⟨⟨h0, h1⟩, k, hk, h3⟩ =>
      ⟨?_, k, b3 ▸ hk, h3⟩
    rw [b1, head_namesAt h0, h1]

end

end Soulgem.GateW
