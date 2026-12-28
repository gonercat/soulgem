module

public import Soulgem.Theory.Native.NatTable

/-! A run of the table's test that ends well: every hint cell holds an id of what its entry means. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)

variable {Φ : Table} {V : Name → Prop} {P : Fn → Stmt} {n : Nat} {m : Mem} {l : Loc} {σ : Nat → Tree}

abbrev hintOf (m : Mem) (i : Nat) : Nat := rd m .st (hintBase + i)

theorem st_lt (m : Mem) (i : Nat) : rd m .st i < 2 ^ 32 := Nat.mod_lt _ (by decide)
theorem nm_lt (m : Mem) (i : Nat) : rd m .nm i < 2 ^ 32 := Nat.mod_lt _ (by decide)

structure EntLocals (m : Mem) (l v : Loc) (i w c a b : Nat) : Prop where
  flag : v 0 = l 0
  one : v 1 = i
  last : ∀ x, 12 ≤ x → v x = l x
  word : v 2 = w
  hint : v 3 = c
  kind : v 4 = w / 2 ^ 28
  fa : v 5 = a
  fb : v 6 = b
  ha : v 7 = hintOf m a
  hb : v 8 = hintOf m b
  node : v 9 = rd m .nd c

theorem name_str {c p : Nat} {x : Name} {s : String} (h1 : rd m .nm (4 * c) = 1) (h2 : rd m .nm (4 * c + 1) = p) (hp : p < c)
    (hx : nameOf m p = x) (h3 : bytesOf m (rd m .nm (4 * c + 2)) (rd m .nm (4 * c + 3)) = s.toByteArray.data.toList) :
    nameOf m c = .str x s := by
  have e : (String.fromUTF8? ⟨s.toByteArray.data.toList.toArray⟩).getD "" = s := by
    rw [Array.toArray_toList]
    show (String.fromUTF8? s.toByteArray).getD "" = s
    rw [String.fromUTF8?, dite_eq_left s.isValidUTF8]; rfl
  rw [nameOf]
  simp only [h1, h2, ite_true, ite_eq_left hp, hx, textOf, h3, e]

theorem replicate_items {c k u : Nat} (hk : k ≤ 2) (h : rd m .dw c = k) (h1 : k = 0 ∨ rd m .dw (c + 1) = u) (h2 : k < 2 ∨ rd m .dw (c + 2) = u) :
    items m c = List.replicate k u := by
  rw [items, h]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rfl
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, h1.resolve_left (by decide)]; rfl
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Nat.add_zero,
      h1.resolve_left (by decide), show rd m .dw (c + 1 + 1) = u from h2.resolve_left (by decide)]; rfl

theorem down_small {k : Nat} (h : k < 2 ^ 30) : down k = k / 2 ^ 1 := by
  rw [down, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.zero_mul, Nat.or_zero]

theorem or_small {a b : Nat} (h : (a ||| b) / 2 ^ 30 = 0) : a < 2 ^ 30 ∧ b < 2 ^ 30 := by
  have := @Nat.left_le_or a b; have := @Nat.right_le_or a b; omega

theorem no30 {k : Nat} (h : k < 2 ^ 30) : k.testBit 30 = false := Nat.testBit_lt_two_pow h

theorem Noted.appOr {a b : Nat} {x y : Tree} (hx : Noted a x) (hy : Noted b y) (h : (a ||| b) / 2 ^ 30 = 0) : Noted (a ||| b) (.app x y) :=
  .app (hx.or hy (no30 (by omega)))

theorem Vars.binder {a b : Nat} {x y : Tree} (hx : Noted a x) (hy : Noted b y) (h : (a ||| b) / 2 ^ 30 = 0) :
    Vars (a ||| b / 2 ^ 1) (fun i => x.reads i ∨ y.reads (i + 1)) ((∀ ps us, x.instL ps us = x) ∧ ∀ ps us, y.instL ps us = y) := by
  obtain ⟨h1, h2⟩ := or_small h
  have := hy.down (no30 h2)
  rw [down_small h2] at this
  exact hx.or this (no30 (Nat.or_lt_two_pow h1 (by omega)))

theorem noted_closed {t : Tree} (h : ∀ i, ¬ t.reads i) (hl : ∀ ps us, t.instL ps us = t) : Noted 0 t :=
  ⟨by decide, fun _ i => by simp [h], fun e => absurd e (by decide), fun _ => hl⟩

theorem noted_bvar {i : Nat} (h : i < 30) : Noted (2 ^ i) (.bvar i) := by
  refine ⟨Nat.pow_lt_pow_right (by decide) (by omega), fun _ j => ?_, fun e => ?_, fun _ _ _ => rfl⟩
  · rw [Nat.testBit_two_pow, decide_eq_true_eq]; simp only [Tree.reads]; omega
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at e; omega

theorem utf8_some {b : List UInt8} {s : String} (h : (String.fromUTF8? ⟨b.toArray⟩).getD "" = s) (hs : s ≠ "") : b = s.toByteArray.data.toList := by
  rw [String.fromUTF8?] at h
  split at h
  · subst h; rfl
  · exact absurd h.symm hs

def Match (m : Mem) (B : List Nat) (p k o a : Nat) : Prop := rd m .nm (4 * a) = 1 ∧ rd m .nm (4 * a + 1) = p ∧ rd m .nm (4 * a + 3) = k ∧
  ∀ j < k, rd m .nb (rd m .nm (4 * a + 2) + j) = byteAt B o j

theorem bytes_match {B : List Nat} {s : String} {k o a c : Nat} (hs : s.toByteArray.data.toList.map UInt8.toNat = (List.range k).map (byteAt B o))
    (h : bytesOf m a c = s.toByteArray.data.toList) : c = k ∧ ∀ j < k, rd m .nb (a + j) = byteAt B o j := by
  rw [← h] at hs
  have hc : c = k := by simpa [bytesOf] using congrArg List.length hs
  refine ⟨hc, fun j hj => ?_⟩
  have := congrArg (fun l : List Nat => l[j]?) hs
  simp only [bytesOf, List.map_map, List.getElem?_map, List.getElem?_range (hc ▸ hj), List.getElem?_range hj, Option.map_some, Option.some.injEq,
    Function.comp] at this
  rw [← this]
  have b : rd m .nb (a + j) < 2 ^ 8 := Nat.mod_lt _ (by decide)
  exact (Nat.mod_eq_of_lt b).symm

theorem str_match {B : List Nat} {s : String} {x : Name} {k o a p : Nat} (hN : NamesOk Φ V m) (ha : a ≤ rd m .gl 144)
    (hs : s.toByteArray.data.toList.map UInt8.toNat = (List.range k).map (byteAt B o)) (hk : 0 < k) (h : nameOf m a = .str x s)
    (hp : p ≤ rd m .gl 144) (hx : nameOf m p = x) : Match m B p k o a := by
  have up := hN.up a ha (by rw [h]; exact nofun)
  have ne : s ≠ "" := by
    rintro rfl
    have := congrArg List.length hs
    rw [List.length_map, List.length_map, List.length_range] at this
    have e : ("" : String).toByteArray.data.toList.length = 0 := rfl
    omega
  rw [nameOf] at h
  simp only [up, ite_true] at h
  split at h
  · next h1 =>
    injection h with h2 h3
    have e := hN.inj _ (by omega) p hp (h2.trans hx.symm)
    obtain ⟨b1, b2⟩ := bytes_match (B := B) (o := o) hs (utf8_some h3 ne)
    exact ⟨h1, e, b1, b2⟩
  · split at h <;> cases h

theorem no_child {x : Name} {s : String} (hN : NamesOk Φ V m) (h : ∀ a ≤ rd m .gl 144, nameOf m a ≠ x) : ∀ a ≤ rd m .gl 144, nameOf m a ≠ .str x s := by
  intro a ha e
  have up := hN.up a ha (by rw [e]; exact nofun)
  rw [nameOf] at e
  simp only [up, ite_true] at e
  split at e
  · injection e with e1; exact h _ (by omega) e1
  · split at e <;> cases e

theorem scan_ok {B : List Nat} {k o p : Nat} (hB : TabAt m byteBase B) (hk : k < 32) (ho : o < 2 ^ 9) (hl : o + (k + 3) / 4 ≤ B.length)
    (l6 : l 6 = o * 32 + k) (l7 : l 7 = p) {Q : Mem → Loc → Prop}
    (hQ : ∀ v, (∀ x, x ≠ 0 → x ≠ 10 → x ≠ 11 → v x = l x) → (v 0 ≠ 0 → l 0 ≠ 0 ∧ ∀ a ≤ rd m .gl 144, ¬ Match m B p k o a) → Q m v) :
    wp P (fun _ => True) n scanP Q m l := by
  have len : (o * 32 + k) % 2 ^ 5 = k := by omega
  refine wp_seq (wp_set (wp_loop (fun m' v => m' = m ∧ (∀ x, x ≠ 0 → x ≠ 10 → x ≠ 11 → v x = l x) ∧
    (v 0 ≠ 0 → l 0 ≠ 0 ∧ ∀ a < v 10, ¬ Match m B p k o a)) ⟨rfl, fun x _ h _ => by simp only [set, h, ite_false], fun h => ⟨h, fun a ha => absurd ha (Nat.not_lt_zero a)⟩⟩ ?_ ?_))
  · rintro r - m x ⟨rfl, x0, hx⟩ -
    have x6 := (x0 6 (by decide) (by decide) (by decide)).trans l6
    have x7 := (x0 7 (by decide) (by decide) (by decide)).trans l7
    have cell : ∀ j, rd m .nm ((x 10 * 2 ^ 2 % 2 ^ 64 + j) % 2 ^ 64) = rd m .nm (4 * x 10 + j) := fun j => by
      rw [← rd_wrap .nm (4 * x 10 + j)]; congr 1; omega
    have next : ∀ v : Loc, (∀ y, y ≠ 0 → y ≠ 10 → y ≠ 11 → v y = l y) → v 10 = x 10 → (v 0 ≠ 0 → x 0 ≠ 0 ∧ ¬ Match m B p k o (x 10)) →
        wp P (fun _ => True) r (10 ≔ &10 ⊞ #1) (fun m' v => m' = m ∧ (∀ x, x ≠ 0 → x ≠ 10 → x ≠ 11 → v x = l x) ∧
          (v 0 ≠ 0 → l 0 ≠ 0 ∧ ∀ a < v 10, ¬ Match m B p k o a)) m v := fun v v0 v10 hv => by
      refine wp_set ⟨rfl, fun y h1 h2 h3 => by simp only [set, h2, ite_false]; exact v0 y h1 h2 h3, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hv h
      obtain ⟨h3, h4⟩ := hx h1
      refine ⟨h3, fun a ha => ?_⟩
      have ha : a < (v 10 + 1) % 2 ^ 64 := ha
      by_cases e : a = x 10
      · exact e ▸ h2
      · exact h4 a (by omega)
    refine wp_seq (wp_ite (fun hc => ?_) fun hc => wp_skip (next x x0 rfl fun h => ⟨h, fun M => hc ?_⟩))
    · simp only [Cnd.holds, Exp.eval, cell, x6, x7, len, Nat.add_zero] at hc
      obtain ⟨c1, c2, c3⟩ := hc
      generalize hs : rd m .nm (4 * x 10 + 2) = start at *
      have es : start < 2 ^ 32 := hs ▸ nm_lt ..
      refine wp_seq (wp_set (wp_seq (wp_loop (fun m' v => m' = m ∧ (∀ y, y ≠ 11 → v y = x y) ∧ v 11 ≤ k)
        ⟨rfl, fun y hy => by simp only [set, hy, ite_false], Nat.zero_le _⟩ ?_ ?_)))
      · rintro - - _ v ⟨rfl, v0, v11⟩ hv
        refine wp_set ⟨rfl, fun y hy => by simp only [set, hy, ite_false]; exact v0 y hy, ?_⟩
        have hv := hv.1
        simp only [Cnd.holds, Exp.eval, v0 6 (by decide), x6, len] at hv
        show (v 11 + 1) % 2 ^ 64 ≤ k; omega
      · rintro _ v ⟨rfl, v0, v11⟩ hv
        have v6 := (v0 6 (by decide)).trans x6
        refine wp_ite (fun h => wp_set (next _ (fun y h1 h2 h3 => by simp only [set, h1, ite_false]; exact (v0 y h3).trans (x0 y h1 h2 h3))
          (v0 10 (by decide)) fun h => absurd rfl h)) fun h => wp_skip (next v (fun y h1 h2 h3 => (v0 y h3).trans (x0 y h1 h2 h3)) (v0 10 (by decide))
            fun h0 => ⟨v0 0 (by decide) ▸ h0, fun M => hv ?_⟩)
        have h : v 11 < v 6 % 2 ^ 5 := Classical.not_not.mp h
        refine ⟨h, ?_⟩
        rw [v6, len] at h
        have := M.2.2.2 (v 11) h
        rw [hs] at this
        simp only [Cnd.holds, byteE, Exp.eval, v0 10 (by decide), v6, rd_wrap, cell, hs]
        rw [this, show (byteBase + (o * 32 + k) / 2 ^ 5) % 2 ^ 64 + v 11 / 2 ^ 2 = byteBase + (o + v 11 / 4) by unfold byteBase; omega,
          hB _ (by omega), show v 11 % 2 ^ 2 * 2 ^ 3 % 2 ^ 64 % 64 = 8 * (v 11 % 4) by omega]
        unfold byteAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · simp only [Cnd.holds, Exp.eval, cell, x6, x7, len, Nat.add_zero]
      exact ⟨by rw [rd_wrap, rd_wrap, Nat.mul_comm]; exact M.1, M.2.1, M.2.2.1⟩
  · rintro m x ⟨rfl, x0, hx⟩ hc
    have hc : rd m .gl 144 < x 10 := Classical.not_not.mp hc
    exact hQ x x0 fun h => ⟨(hx h).1, fun a ha => (hx h).2 a (Nat.lt_of_le_of_lt ha hc)⟩

theorem owner_ok {a : Nat} (hs : rd m .gl 145 < 2 ^ 28) (l7 : l 7 = a) {Q : Mem → Loc → Prop}
    (hQ : ∀ v, (∀ x, x ≠ 0 → x ≠ 10 → v x = l x) → (v 0 ≠ 0 → l 0 ≠ 0 ∧ ∀ j < rd m .gl 145, rd m .gc (16 * j) ≠ a) → Q m v) :
    wp P (fun _ => True) n ownerP Q m l := by
  refine wp_seq (wp_set (wp_loop (fun m' v => m' = m ∧ (∀ x, x ≠ 0 → x ≠ 10 → v x = l x) ∧
    (v 0 ≠ 0 → l 0 ≠ 0 ∧ ∀ j < v 10, rd m .gc (16 * j) ≠ a)) ⟨rfl, fun x _ h => by simp only [set, h, ite_false], fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩ ?_ ?_))
  · rintro r - m x ⟨rfl, x0, hx⟩ c
    have c : x 10 < rd m .gl 145 := c
    have cell : rd m .gc (x 10 * 2 ^ 4 % 2 ^ 64) = rd m .gc (16 * x 10) := by congr 1; omega
    have next : ∀ v : Loc, (∀ y, y ≠ 0 → y ≠ 10 → v y = l y) → v 10 = x 10 → (v 0 ≠ 0 → x 0 ≠ 0 ∧ rd m .gc (16 * x 10) ≠ a) →
        wp P (fun _ => True) r (10 ≔ &10 ⊞ #1) (fun m' v => m' = m ∧ (∀ x, x ≠ 0 → x ≠ 10 → v x = l x) ∧
          (v 0 ≠ 0 → l 0 ≠ 0 ∧ ∀ j < v 10, rd m .gc (16 * j) ≠ a)) m v := fun v v0 v10 hv => by
      refine wp_set ⟨rfl, fun y h1 h2 => by simp only [set, h2, ite_false]; exact v0 y h1 h2, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hv h
      obtain ⟨h3, h4⟩ := hx h1
      refine ⟨h3, fun j hj => ?_⟩
      have hj : j < (v 10 + 1) % 2 ^ 64 := hj
      by_cases e : j = x 10
      · exact e ▸ h2
      · exact h4 j (by omega)
    refine wp_seq (wp_ite (fun _ => wp_set (next _ (fun y h1 h2 => by simp only [set, h1, ite_false]; exact x0 y h1 h2) rfl fun h => absurd rfl h))
      fun hc => wp_skip (next x x0 rfl fun h => ⟨h, fun e => hc ?_⟩))
    simp only [Cnd.holds, Exp.eval, cell]
    rw [e, x0 7 (by decide) (by decide), l7]
  · rintro m x ⟨rfl, x0, hx⟩ hc
    have hc : rd m .gl 145 ≤ x 10 := Nat.le_of_not_lt hc
    exact hQ x x0 fun h => ⟨(hx h).1, fun j hj => (hx h).2 j (Nat.lt_of_lt_of_le hj hc)⟩

theorem absent_ok {B : List Nat} {env : List Mean} {i : Nat} {e : Ent} {v : Loc} (hN : NamesOk Φ V m) (hB : TabAt m byteBase B) (hf : e.fits B i = true)
    (hd : l 0 ≠ 0 → ∀ a < i, HintSays Φ V m σ (hintOf m a) (env.getD (i - 1 - a) .none)) (hσ : ∀ k, hintOf m (1 + k) = absent → ∃ h ∈ (σ k).consts Φ, V h)
    (hP : ∀ a < i, ∀ x, env.getD (i - 1 - a) .none = .name x → x ∉ quotNames)
    (F : EntLocals m l v i e.code (hintOf m i) (e.code / 2 ^ 14 % 2 ^ 14) (e.code % 2 ^ 14)) (hi : i < 2 ^ 14) (hc : hintOf m i = absent)
    {Q : Mem → Loc → Prop} (hQ : ∀ v, v 1 = i → (∀ x, 12 ≤ x → v x = l x) → (v 0 ≠ 0 → l 0 ≠ 0 ∧ Gone Φ V m σ (e.mean env i)) → Q m v) :
    wp P (fun _ => True) n absentP Q m v := by
  obtain ⟨f0, f1, f12, f2, f3, f4, f5, f6, f7, f8, f9⟩ := F
  have tree : ∀ {a}, l 0 ≠ 0 → a < i → hintOf m a = absent → ∀ t, env.getD (i - 1 - a) .none = .tree t → ∃ h ∈ (t.fillIn σ).consts Φ, V h :=
    fun h0 ha h t ht => by have := (hd h0 _ ha).gone h; rw [ht] at this; exact this
  have rest : e.code / 2 ^ 28 ≠ 13 → (l 0 ≠ 0 → ((e.code / 2 ^ 28 < 3 ∧ (hintOf m (e.code / 2 ^ 14 % 2 ^ 14) = absent ∨ hintOf m (e.code % 2 ^ 14) = absent)) ∨
      (e.code / 2 ^ 28 = 7 ∧ hintOf m (e.code % 2 ^ 14) = absent) ∨ (e.code / 2 ^ 28 = 5 ∧ (hintOf m (e.code / 2 ^ 14 % 2 ^ 14) = absent ∨
        (hintOf m (e.code / 2 ^ 14 % 2 ^ 14) ≤ rd m .gl 144 ∧ ∀ j < rd m .gl 145, rd m .gc (16 * j) ≠ hintOf m (e.code / 2 ^ 14 % 2 ^ 14)))) ∨ e.code / 2 ^ 28 = 8) →
      Gone Φ V m σ (e.mean env i)) → wp P (fun _ => True) n absentP Q m v := fun h13 h => by
    refine wp_ite (fun c => absurd (f4.symm.trans c) h13) fun _ => wp_seq (wp_askC fun v' h0 h1 => ?_)
    have v4 := (h1 4 (by decide)).trans f4
    have v7 := (h1 7 (by decide)).trans f7
    have t0 : v' 0 ≠ 0 → _ := fun h' => by
      have := (h0 h').2
      simp only [Cnd.holds, Exp.eval, f4, f7, f8, Nat.not_lt] at this
      exact this
    refine wp_ite (fun _ => owner_ok hN.count v7 fun u u0 hu => ?_) fun c => wp_skip ?_
    · refine hQ u ((u0 1 (by decide) (by decide)).trans ((h1 1 (by decide)).trans f1)) (fun x hx => (u0 x (by omega) (by omega)).trans ((h1 x (by omega)).trans (f12 x hx))) fun h' => ?_
      obtain ⟨z, g⟩ := hu h'
      refine ⟨f0 ▸ (h0 z).1, h (f0 ▸ (h0 z).1) ?_⟩
      rcases t0 z with t | t | ⟨t, t' | t'⟩ | t
      · exact .inl t
      · exact .inr (.inl t)
      · exact .inr (.inr (.inl ⟨t, .inl t'⟩))
      · exact .inr (.inr (.inl ⟨t, .inr ⟨t', g⟩⟩))
      · exact .inr (.inr (.inr t))
    · refine hQ v' ((h1 1 (by decide)).trans f1) (fun x hx => (h1 x (by omega)).trans (f12 x hx)) fun h' => ?_
      refine ⟨f0 ▸ (h0 h').1, h (f0 ▸ (h0 h').1) ?_⟩
      simp only [Cnd.holds, Exp.eval, v4, v7] at c
      rcases t0 h' with t | t | ⟨t, t' | t'⟩ | t
      · exact .inl t
      · exact .inr (.inl t)
      · exact .inr (.inr (.inl ⟨t, .inl t'⟩))
      · exact absurd ⟨t, by have := hN.small; unfold absent; omega⟩ c
      · exact .inr (.inr (.inr t))
  have pair : ∀ {k a b : Nat} {f : Tree → Tree → Tree}, k < 3 → e.code = pack k a b → a < i → b < i →
      e.mean env i = (match env.getD (i - 1 - a) .none, env.getD (i - 1 - b) .none with
        | .tree x, .tree y => .tree (f x y)
        | _, _ => .none) →
      (∀ x y, ((f x y).fillIn σ).consts Φ = (x.fillIn σ).consts Φ ∪ (y.fillIn σ).consts Φ) → wp P (fun _ => True) n absentP Q m v := by
    intro k a b f hk he ha hb hM hF
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := k) (a := a) (b := b) (by omega) (by omega)
    rw [he, p1, p2, p3] at rest
    refine rest (by omega) fun z t => ?_
    rw [hM]
    split
    · next x y ex ey =>
      show ∃ h ∈ ((f x y).fillIn σ).consts Φ, V h
      rw [hF]
      rcases t with ⟨-, t | t⟩ | ⟨t, -⟩ | ⟨t, -⟩ | t
      · obtain ⟨h, h1, h2⟩ := tree z ha t x ex; exact ⟨h, .inl h1, h2⟩
      · obtain ⟨h, h1, h2⟩ := tree z hb t y ey; exact ⟨h, .inr h1, h2⟩
      all_goals omega
    · trivial
  have no : ∀ {k : Nat}, e.code / 2 ^ 28 = k → ¬ k < 3 → k ≠ 7 → k ≠ 5 → k ≠ 8 → k ≠ 13 → wp P (fun _ => True) n absentP Q m v := fun h h1 h2 h3 h4 h5 =>
    rest (h ▸ h5) fun _ t => by rw [h] at t; exact absurd t (by simp only [h1, h2, h3, h4, false_and, or_false, not_false_eq_true])
  cases e with
  | app a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact pair (f := .app) (by decide) rfl hf.1 hf.2 rfl fun _ _ => rfl
  | lam a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact pair (f := .lam) (by decide) rfl hf.1 hf.2 rfl fun _ _ => rfl
  | pi a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact pair (f := .pi) (by decide) rfl hf.1 hf.2 rfl fun _ _ => rfl
  | bvar j =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact no (k := 3) (by simp only [Ent.code, pack]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  | sort a =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact no (k := 4) (by simp only [Ent.code, pack]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  | const a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 5) (a := a) (b := b) (by omega) (by omega)
    simp only [Ent.code, p1, p2, p3] at rest
    refine rest (by decide) fun z t => ?_
    simp only [Ent.mean]
    split
    · next c us ec eu =>
      refine ⟨Φ.home c, rfl, hN.free c (hP a hf.1 c ec) fun x hx ex => ?_⟩
      rcases t with ⟨t, -⟩ | ⟨t, -⟩ | ⟨-, t | ⟨t1, t2⟩⟩ | t
      · omega
      · omega
      · have := (hd z a hf.1).gone t; rw [ec] at this; exact absurd ex (this x hx)
      · have := (hd z a hf.1).id (by have := hN.small; unfold absent; omega)
        rw [ec] at this
        rw [hN.inj x hx _ t1 (ex.trans this.2.symm)]; exact t2
      · omega
    · trivial
  | nat k =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact no (k := 6) (by simp only [Ent.code]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  | proj a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 7) (a := a) (b := b) (by omega) (by omega)
    simp only [Ent.code, p1, p2, p3] at rest
    refine rest (by decide) fun z t => ?_
    simp only [Ent.mean]
    split
    · next S x es ex =>
      rcases t with ⟨t, -⟩ | ⟨-, t⟩ | ⟨t, -⟩ | t
      · omega
      · obtain ⟨h, h1, h2⟩ := tree z hf.2 t x ex; exact ⟨h, .inr h1, h2⟩
      · omega
      · omega
    · trivial
  | hole k =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    refine rest (by simp only [Ent.code, pack]; omega) fun _ _ => ?_
    exact hσ (i - 1) (by rw [show 1 + (i - 1) = i by omega]; exact hc)
  | zero => exact no (k := 9) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ a =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact no (k := 10) (by simp only [Ent.code, pack]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  | reps a k =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact no (k := 11) (by simp only [Ent.code, pack]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  | anon => exact no (k := 12) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  | str a s k o =>
    simp only [Ent.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨⟨g1, g0, g2, g3, g4⟩, -⟩, g5⟩ := hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 13) (a := a) (b := o * 32 + k) (by omega) (by omega)
    simp only [Ent.code, p1, p2, p3] at f4 f5 f6 f7 f8
    have fin : l 0 ≠ 0 → (∀ y, env.getD (i - 1 - a) .none = .name y → ∀ x ≤ rd m .gl 144, nameOf m x ≠ .str y s) →
        Gone Φ V m σ ((Ent.str a s k o).mean env i) := fun _ h => by
      simp only [Ent.mean]
      split
      · next y ey => exact h y ey
      · trivial
    refine wp_ite (fun _ => wp_ite (fun h7 => wp_skip (hQ v f1 f12 fun h0 => ?_)) fun h7 => wp_seq (wp_askC fun u h0 h1 => ?_)) fun h => absurd f4 h
    · have z : l 0 ≠ 0 := f0 ▸ h0
      refine ⟨z, fin z fun y ey => no_child hN ?_⟩
      have := (hd z a g1).gone (f7.symm.trans h7)
      rw [ey] at this; exact this
    · refine scan_ok hB g2 g3 g4 ((h1 6 (by decide)).trans f6) ((h1 7 (by decide)).trans f7) fun w w0 hw => ?_
      refine hQ w ((w0 1 (by decide) (by decide) (by decide)).trans ((h1 1 (by decide)).trans f1))
        (fun x hx => (w0 x (by omega) (by omega) (by omega)).trans ((h1 x (by omega)).trans (f12 x hx))) fun h => ?_
      obtain ⟨a1, a2⟩ := hw h
      obtain ⟨a3, a4⟩ := h0 a1
      have z : l 0 ≠ 0 := f0 ▸ a3
      have a4 : ¬ rd m .gl 144 < v 7 := a4
      rw [f7] at a4
      refine ⟨z, fin z fun y ey x hx ex => a2 x hx ?_⟩
      have := (hd z a g1).id fun e => h7 (f7.trans e)
      rw [ey] at this
      exact str_match hN hx g5 g0 ex (Nat.le_of_not_lt a4) this.2

theorem ent_ok {B : List Nat} {env : List Mean} {i : Nat} {e : Ent} (hW : l 0 ≠ 0 → TermsTo m ((rd m .gl 36 + rd m .st madeCell) % 2 ^ 64)) (hN : NamesOk Φ V m) (hB : TabAt m byteBase B) (hi : i < 2 ^ 14) (hf : e.fits B i = true)
    (hw : rd m .st (entBase + i) = e.code) (l1 : l 1 = i)
    (hd : l 0 ≠ 0 → ∀ a < i, HintSays Φ V m σ (hintOf m a) (env.getD (i - 1 - a) .none)) {g : Name} (hg : V (Φ.home g)) (hσ : ∀ k, σ k = holeAt g m k)
    (hP : ∀ a < i, ∀ x, env.getD (i - 1 - a) .none = .name x → x ∉ quotNames)
    {Q : Mem → Loc → Prop} (hQ : ∀ v, v 1 = i → (∀ x, 12 ≤ x → v x = l x) → (v 0 ≠ 0 → l 0 ≠ 0 ∧ HintSays Φ V m σ (hintOf m i) (e.mean env i) ∧
      ∀ k, e = .hole k → hintOf m i ≠ absent → rd m .mk (hintOf m i) % 2 ^ 31 ≤ k) → Q m v) :
    wp P (fun _ => True) n entP Q m l := by
  have start : ∀ {s : Stmt}, (∀ v, EntLocals m l v i e.code (hintOf m i) (e.code / 2 ^ 14 % 2 ^ 14) (e.code % 2 ^ 14) → wp P (fun _ => True) n s Q m v) →
      wp P (fun _ => True) n (2 ≔ L .st (#entBase ⊞ &1) ;; 3 ≔ L .st (#hintBase ⊞ &1) ;; 4 ≔ .shr 28 &2 ;; 5 ≔ .low 14 (.shr 14 &2) ;; 6 ≔ .low 14 &2 ;;
        7 ≔ L .st (#hintBase ⊞ &5) ;; 8 ≔ L .st (#hintBase ⊞ &6) ;; 9 ≔ L .nd &3 ;; s) Q m l := fun h => by
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (h _ ?_))))))))))))))))
    constructor
    case last =>
      intro x hx
      simp only [set, show ¬ x = 2 by omega, show ¬ x = 3 by omega, show ¬ x = 4 by omega, show ¬ x = 5 by omega, show ¬ x = 6 by omega,
        show ¬ x = 7 by omega, show ¬ x = 8 by omega, show ¬ x = 9 by omega, ite_false]
    all_goals simp only [set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, l1, rd_wrap, hw]
  refine start fun v F => wp_ite (fun ha => ?_) fun ha => ?_
  · have ha : hintOf m i = absent := F.hint.symm.trans ha
    refine absent_ok hN hB hf hd (fun k hk => ?_) hP F hi ha fun v' h1 h2 h3 => hQ v' h1 h2 fun h => ?_
    · rw [hσ, holeAt, ite_eq_left hk]; exact ⟨_, rfl, hg⟩
    · exact ⟨(h3 h).1, ⟨fun h' => absurd ha h', fun _ => (h3 h).2⟩, fun _ _ h' => absurd ha h'⟩
  have ha : hintOf m i ≠ absent := fun e => ha (F.hint.trans e)
  obtain ⟨f0, f1, f12, f2, f3, f4, f5, f6, f7, f8, f9⟩ := F
  have fin : ∀ {c : Cnd} {M : Mean}, e.mean env i = M → (∀ k, e ≠ .hole k) → (c.holds m v → l 0 ≠ 0 → IdOf m σ (hintOf m i) M) →
      wp P (fun _ => True) n (askC c) Q m v := fun hM hh hc => wp_askC fun v' h0 h1 =>
    hQ v' ((h1 1 (by decide)).trans f1) (fun x hx => (h1 x (by omega)).trans (f12 x hx)) fun h => by
      obtain ⟨a, b⟩ := h0 h
      rw [f0] at a
      exact ⟨a, ⟨fun _ => hM ▸ hc b a, fun h => absurd h ha⟩, fun k hk => absurd hk (hh k)⟩
  have kid : ∀ a < i, l 0 ≠ 0 → HintSays Φ V m σ (hintOf m a) (env.getD (i - 1 - a) .none) := fun a ha h => hd h a ha
  have pairs : ∀ {k a b : Nat} {f : Tree → Tree → Tree} {K : Exp} {g : Nat → Nat → Nat}, (∀ v : Loc, K.eval m v = g (rd m .mk (v 7)) (rd m .mk (v 8))) →
      (∀ {a b x y}, Noted a x → Noted b y → (a ||| b) / 2 ^ 30 = 0 → Noted (g a b) (f x y)) →
      k < 3 → e.code = pack k a b → a < i → b < i → (∀ k, e ≠ .hole k) →
      e.mean env i = (match env.getD (i - 1 - a) .none, env.getD (i - 1 - b) .none with
        | .tree x, .tree y => .tree (f x y)
        | _, _ => .none) →
      (∀ x y, (f x y).fillIn σ = f (x.fillIn σ) (y.fillIn σ)) →
      (∀ c, rd m .nd c / 2 ^ 62 = k → left (rd m .nd c) < c → right (rd m .nd c) < c →
        treeOf m c = f (treeOf m (left (rd m .nd c))) (treeOf m (right (rd m .nd c)))) →
      wp P (fun _ => True) n (askC ((&3 ≺ #(2 ^ 30) ⋏ L .mk &3 ≐ K) ⋏ &9 ≐ .shl 62 &4 ⊞ .shl 31 &7 ⊞ &8 ⋏ &7 ≺ &3 ⋏ &8 ≺ &3 ⋏
        .shr 30 (.or (L .mk &7) (L .mk &8)) ≐ #0)) Q m v := by
    intro k a b f K g hK hN hk hc ha hb hh hM hF hT
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := k) (a := a) (b := b) (by omega) (by omega)
    rw [hc] at f4 f5 f6 f7 f8
    rw [p1] at f4; rw [p2] at f5 f7; rw [p3] at f6 f8
    refine fin hM hh fun ht h0 => ?_
    have A := kid a ha h0
    have B := kid b hb h0
    have eK := hK v
    simp only [Cnd.holds, Exp.eval, f3, f9, f4, f7, f8] at ht eK
    obtain ⟨⟨t1, t2⟩, t3, t4, t5, t6⟩ := ht
    rw [eK] at t2
    have A := A.id (by unfold absent; omega)
    have B := B.id (by unfold absent; omega)
    split
    · next x y ex ey =>
      rw [ex] at A; rw [ey] at B
      have a1 := A.1; have b1 := B.1
      have w1 : rd m .nd (hintOf m i) / 2 ^ 62 = k := by omega
      have w2 : left (rd m .nd (hintOf m i)) = hintOf m a := by unfold left; omega
      have w3 : right (rd m .nd (hintOf m i)) = hintOf m b := by unfold right; omega
      have T := hT _ w1 (w2 ▸ t4) (w3 ▸ t5)
      rw [w2, w3] at T
      refine ⟨t1, .pair ?_ (by omega) (w2 ▸ t4) (w3 ▸ t5) (w2 ▸ A.2.1) (w3 ▸ B.2.1), by rw [T, A.2.2, B.2.2, hF]⟩
      rw [T, t2]; exact hN A.2.1.note B.2.1.note t6
    · trivial
  have leaf : ∀ {w K x : Nat}, w = K * 2 ^ 58 + x → x < 2 ^ 58 → 48 ≤ K → K < 64 → K ≠ 51 → K ≠ 52 → rd m .nd (hintOf m i) = w →
      treeOf m (hintOf m i) = leafOf m w ∧ w / 2 ^ 58 = K ∧ w % 2 ^ 58 = x ∧ ∀ t, leafOf m w = t → Noted (rd m .mk (hintOf m i)) t → LeafOk m w → Wf m (hintOf m i) := fun h1 h2 h3 h4 h5 h6 h7 => by
    subst h7
    have T : treeOf m (hintOf m i) = _ := tree_leaf (by omega) (by omega) (by omega)
    exact ⟨T, by omega, by omega, fun t e hn hl => .leaf (by rw [T, e]; exact hn) (by omega) (by omega) (by omega) hl⟩
  cases e with
  | app a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact wp_among (j := 0) (by decide) (by rw [f4]; simp only [Ent.code, pack]; omega)
      (pairs (f := .app) (g := (· ||| ·)) (fun _ => rfl) (fun hx hy h => hx.appOr hy h) (by decide) rfl hf.1 hf.2 nofun rfl (fun _ _ => rfl) fun _ => tree_app)
  | lam a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact wp_among (j := 1) (by decide) (by rw [f4]; simp only [Ent.code, pack]; omega)
      (pairs (f := .lam) (g := (fun a b => a ||| b / 2 ^ 1)) (fun _ => rfl) (fun hx hy h => .lam (Vars.binder hx hy h)) (by decide) rfl hf.1 hf.2 nofun rfl (fun _ _ => rfl) fun _ => tree_lam)
  | pi a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    exact wp_among (j := 2) (by decide) (by rw [f4]; simp only [Ent.code, pack]; omega)
      (pairs (f := .pi) (g := (fun a b => a ||| b / 2 ^ 1)) (fun _ => rfl) (fun hx hy h => .pi (Vars.binder hx hy h)) (by decide) rfl hf.1 hf.2 nofun rfl (fun _ _ => rfl) fun _ => tree_pi)
  | bvar j =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 3) (a := j) (b := 0) (by omega) (by omega)
    simp only [Ent.code] at f4 f5; rw [p1] at f4; rw [p2] at f5
    refine wp_among (j := 3) (by decide) f4 (fin rfl nofun fun ht _ => ?_)
    simp only [Cnd.holds, Exp.eval, f3, f9, f5] at ht
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := ht
    obtain ⟨q1, q2, q3, q4⟩ := leaf (K := 48) (x := j * 2 ^ 27) (by rw [t3]; omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
    have L : leafOf m (rd m .nd (hintOf m i)) = .bvar j := by rw [leafOf, ite_eq_left q2, show row _ = j by unfold row; omega]
    refine ⟨t1, q4 _ L ?_ ⟨by omega, by omega, by omega, by omega⟩, q1.trans L⟩
    rw [t2, show 1 * 2 ^ (j % 64) % 2 ^ 64 = 2 ^ j by rw [Nat.one_mul, Nat.mod_eq_of_lt (show j < 64 by omega), Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]]
    exact noted_bvar t4
  | sort a =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 4) (a := a) (b := 0) (by omega) (by omega)
    simp only [Ent.code] at f4 f7; rw [p1] at f4; rw [p2] at f7
    refine wp_among (j := 4) (by decide) f4 (fin rfl nofun fun ht h0 => ?_)
    simp only [Cnd.holds, Exp.eval, f3, f9, f7] at ht
    have A := kid a hf h0
    simp only [Ent.mean]
    split
    · next u eu =>
      have A := A.id fun h => by have := A.gone h; rw [eu] at this; exact this
      rw [eu] at A
      split
      · trivial
      · next hu =>
        have a1 := A.1
        obtain ⟨⟨t1, t2⟩, t3, t4⟩ := ht
        obtain ⟨q1, q2, q3, q4⟩ := leaf (K := 49) (x := hintOf m a * 2 ^ 27) (by rw [t3]; omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
        have r : row (rd m .nd (hintOf m i)) = hintOf m a := by unfold row; omega
        have L : leafOf m (rd m .nd (hintOf m i)) = .sort u := by rw [leafOf, ite_eq_right (by omega), ite_eq_left q2, r, A.2.1]
        refine ⟨t1, q4 _ L (t2 ▸ noted_closed (fun _ => id) fun ps us => by rw [Tree.instL, A.2.2.1]) ⟨by omega, fun _ => by rw [r]; exact ⟨t4, by rw [A.2.1]; exact Nat.le_trans A.2.2.2 (by decide)⟩, by omega, by omega⟩, ?_⟩
        rw [q1, L]; simp only [Tree.fillIn, hu]
    · trivial
  | const a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 5) (a := a) (b := b) (by omega) (by omega)
    simp only [Ent.code] at f4 f7 f8; rw [p1] at f4; rw [p2] at f7; rw [p3] at f8
    refine wp_among (j := 5) (by decide) f4 (fin rfl nofun fun ht h0 => ?_)
    simp only [Cnd.holds, Exp.eval, f3, f9, f7, f8] at ht
    have A := kid a hf.1 h0
    have B := kid b hf.2 h0
    simp only [Ent.mean]
    split
    · next c us ec eu =>
      obtain ⟨⟨t1, t2⟩, t3, t4, t5, t6, t7⟩ := ht
      have A := A.id (by have := hN.small; unfold absent; omega)
      have B := B.id fun h => by have := B.gone h; rw [eu] at this; exact this
      rw [ec] at A; rw [eu] at B
      have a1 := A.1; have b1 := B.1
      obtain ⟨q1, q2, q3, q4⟩ := leaf (K := 50) (x := hintOf m a * 2 ^ 27 + hintOf m b) (by rw [t3]; omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
      have r : row (rd m .nd (hintOf m i)) = hintOf m a := by unfold row; omega
      have o : rd m .nd (hintOf m i) % 2 ^ 27 = hintOf m b := by omega
      have L : leafOf m (rd m .nd (hintOf m i)) = .const c us := by
        rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left q2, r, A.2, o, B.2.1]
      refine ⟨t1, q4 _ L (t2 ▸ noted_closed (fun _ => id) fun ps vs => ?_) ⟨by omega, by omega, fun _ => ⟨r ▸ Nat.le_of_not_lt t4, fun x hx => ?_⟩, by omega⟩, q1.trans L⟩
      · rw [Tree.instL]; exact congrArg _ ((List.map_congr_left fun u hu => (B.2.2 u hu).1 ps vs).trans (List.map_id' _))
      · rw [o] at hx
        refine ⟨?_, Nat.le_trans (B.2.2 _ (B.2.1 ▸ List.mem_map_of_mem hx)).2 (Nat.le_add_left _ _)⟩
        rw [items] at hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj := List.mem_range.mp hj
        simp only [rd_wrap] at t6 t7
        have : (rd m .dw (hintOf m b) + 1) % 2 ^ 64 = rd m .dw (hintOf m b) + 1 := by omega
        rw [this] at t6 t7
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact t6.resolve_left (by omega)
        · exact t7.resolve_left (by omega)
    · trivial
  | nat k =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    refine wp_among (j := 6) (by decide) (by rw [f4]; simp only [Ent.code]; omega) (fin rfl nofun fun ht h0 => ?_)
    simp only [Cnd.holds, Exp.eval, f3, f9, f2, Ent.code, show (6 * 2 ^ 28 + k) % 2 ^ 28 = k by omega] at ht
    obtain ⟨⟨t1, t2⟩, t3⟩ := ht
    obtain ⟨q1, q2, q3, q4⟩ := leaf (K := 53) (x := k * 2 ^ 27) (by rw [t3]; omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
    have L : leafOf m (rd m .nd (hintOf m i)) = .lit (.nat k) := by
      rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left q2, ite_eq_left (by omega),
        show row _ = k by unfold row; omega]
    exact ⟨t1, q4 _ L (t2 ▸ noted_closed (fun _ => id) fun _ _ => rfl) ⟨by omega, by omega, by omega, by omega⟩, q1.trans L⟩
  | proj a b =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 7) (a := a) (b := b) (by omega) (by omega)
    simp only [Ent.code] at f4 f7 f8; rw [p1] at f4; rw [p2] at f7; rw [p3] at f8
    refine wp_among (j := 7) (by decide) f4 (wp_seq (wp_set (wp_askC fun v' h0 h1 => ?_)))
    refine hQ v' ((h1 1 (by decide)).trans f1) (fun x hx => (h1 x (by omega)).trans ((show R.set v 10 _ x = v x by
      simp only [set, show ¬ x = 10 by omega, ite_false]).trans (f12 x hx))) fun h => ?_
    obtain ⟨z, t⟩ := h0 h
    have z : l 0 ≠ 0 := f0 ▸ z
    refine ⟨z, ⟨fun _ => ?_, fun h => absurd h ha⟩, nofun⟩
    have A := kid a hf.1 z
    have B := kid b hf.2 z
    have r : row (rd m .nd (hintOf m i)) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    simp only [Cnd.holds, Exp.eval, idxE, set, Nat.reduceEqDiff, ite_true, ite_false, f3, f9, f7, f8, rd_wrap] at t
    obtain ⟨⟨t1, u1⟩, u2, u3, t2, t3, t4, t5⟩ := t
    have r' : row (rd m .nd (hintOf m i)) * 3 % 2 ^ 64 = row (rd m .nd (hintOf m i)) * 3 := by omega
    have cell : ∀ j, projCell m (hintOf m i) j = rd m .jt (row (rd m .nd (hintOf m i)) * 3 + j) := fun j => by rw [projCell, ite_eq_left t1]
    have t3 := (cell 0).trans t3
    have t4 : rd m .jt (row (rd m .nd (hintOf m i)) * 3 % 2 ^ 64 + 1) = 0 := t4
    have t5 : rd m .jt (row (rd m .nd (hintOf m i)) * 3 % 2 ^ 64 + 2) = _ := t5
    rw [r', ← cell] at t4 t5
    simp only [Ent.mean]
    split
    · next S x es ex =>
      have A := A.id (by have := hN.small; unfold absent; omega)
      have B := B.id (by unfold absent; omega)
      rw [es] at A; rw [ex] at B
      have T : treeOf m (hintOf m i) = .proj S 0 (x.fillIn σ) := by rw [tree_proj t2 (t5 ▸ u2), t3, t4, t5, A.2, B.2.2]
      refine ⟨t1, .proj ?_ t2 (t3 ▸ Nat.le_of_not_lt u3) (t5 ▸ u2) (t5 ▸ B.2.1), T⟩
      rw [T, u1, ← B.2.2]; exact B.2.1.note.proj
    · trivial
  | hole k =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 8) (a := k) (b := 0) (by omega) (by omega)
    simp only [Ent.code] at f4 f5; rw [p1] at f4; rw [p2] at f5
    refine wp_among (j := 8) (by decide) f4 (wp_askC fun v' h0 h1 => ?_)
    refine hQ v' ((h1 1 (by decide)).trans f1) (fun x hx => (h1 x (by omega)).trans (f12 x hx)) fun h => ?_
    obtain ⟨z, t⟩ := h0 h
    simp only [Cnd.holds, Exp.eval, f3, f9, f5] at t
    obtain ⟨w1, w2⟩ := hW (f0 ▸ z) _ t.1 t.2.1
    refine ⟨f0 ▸ z, ⟨fun _ => ⟨w1, w2, ?_⟩, fun h => absurd h ha⟩, fun k' e _ => by cases e; omega⟩
    show _ = σ (i - 1)
    rw [hσ, holeAt, show 1 + (i - 1) = i by omega, ite_eq_right ha]
  | zero =>
    refine wp_among (j := 9) (by decide) (by rw [f4]; rfl) (fin rfl nofun fun ht _ => ?_)
    simp only [Cnd.holds, Exp.eval, f3] at ht
    refine ⟨by omega, ?_, fun _ _ => rfl, Nat.zero_le _⟩
    rw [ht, levelOf]; simp
  | succ a =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 10) (a := a) (b := 0) (by omega) (by omega)
    simp only [Ent.code] at f4 f7; rw [p1] at f4; rw [p2] at f7
    refine wp_among (j := 10) (by decide) f4 (fin rfl nofun fun ht h0 => ?_)
    simp only [Cnd.holds, Exp.eval, f3, f7] at ht
    obtain ⟨t1, t2, t3⟩ := ht
    have A := kid a hf h0
    simp only [Ent.mean]
    split
    · next eu =>
      have A := A.id fun h => by have := A.gone h; rw [eu] at this; exact this
      rw [eu] at A
      refine ⟨t2, ?_, fun ps us => congrArg RawLevel.succ (A.2.2.1 ps us), Nat.le_refl _⟩
      have a1 := A.1
      have e : left (rd m .rl (hintOf m i)) = hintOf m a := by unfold left; omega
      have e' : rd m .rl (hintOf m i) / 2 ^ 62 = 0 := by omega
      rw [levelOf]
      simp only [e, e', ite_eq_left t1, ite_eq_right (show ¬ hintOf m i = 0 by omega), ite_true, A.2.1]
    · trivial
  | reps a k =>
    simp only [Ent.fits, decide_eq_true_eq] at hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 11) (a := a) (b := k) (by omega) (by omega)
    simp only [Ent.code] at f4 f6 f7; rw [p1] at f4; rw [p2] at f7; rw [p3] at f6
    refine wp_among (j := 11) (by decide) f4 (fin rfl nofun fun ht h0 => ?_)
    simp only [Cnd.holds, Exp.eval, f3, f7, f6, rd_wrap] at ht
    obtain ⟨t1, t2, t3, t4⟩ := ht
    have A := kid a hf.1 h0
    simp only [Ent.mean]
    split
    · next u eu =>
      have A := A.id fun h => by have := A.gone h; rw [eu] at this; exact this
      rw [eu] at A
      refine ⟨t1, ?_, fun x hx => List.eq_of_mem_replicate hx ▸ A.2.2⟩
      rw [replicate_items hf.2 t2 t3 t4, List.map_replicate, A.2.1]
    · trivial
  | anon =>
    refine wp_among (j := 12) (by decide) (by rw [f4]; rfl) (fin rfl nofun fun ht _ => ?_)
    simp only [Cnd.holds, Exp.eval, f3] at ht
    refine ⟨by omega, ?_⟩
    rw [ht.1, nameOf]; simp only [Nat.mul_zero, ht.2]; rfl
  | str a s k o =>
    simp only [Ent.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨⟨g1, -, g2, g3, g4⟩, -⟩, g5⟩ := hf
    obtain ⟨p1, p2, p3⟩ := pack_fields (k := 13) (a := a) (b := o * 32 + k) (by omega) (by omega)
    simp only [Ent.code] at f4 f6 f7; rw [p1] at f4; rw [p2] at f7; rw [p3] at f6
    refine wp_among (j := 13) (by decide) f4 (wp_seq (wp_askC fun u h0 h1 => wp_seq (wp_set (wp_seq (wp_set ?_)))))
    have e3 := (h1 3 (by decide)).trans f3
    have e7 := (h1 7 (by decide)).trans f7
    have ck : hintOf m i < 2 ^ 32 := st_lt ..
    have cell : ∀ j, rd m .nm ((hintOf m i * 2 ^ 2 % 2 ^ 64 + j) % 2 ^ 64) = rd m .nm (4 * hintOf m i + j) := fun j => by
      rw [rd_wrap]; congr 1; omega
    rw [show Exp.eval m u (L .nm (.shl 2 &3 ⊞ #2)) = rd m .nm (4 * hintOf m i + 2) by simp only [Exp.eval, e3, cell]]
    generalize hs : rd m .nm (4 * hintOf m i + 2) = start
    have es : start < 2 ^ 32 := hs ▸ nm_lt ..
    have len : (o * 32 + k) % 2 ^ 5 = k := by omega
    refine wp_loop (fun m' x => m' = m ∧ x 1 = i ∧ (∀ z, 12 ≤ z → x z = l z) ∧ x 6 = o * 32 + k ∧ x 10 = start ∧ x 11 ≤ k ∧
      (x 0 ≠ 0 → u 0 ≠ 0 ∧ ∀ j < x 11, rd m .nb (start + j) = byteAt B o j))
      ⟨rfl, (h1 1 (by decide)).trans f1, fun x hx => (show R.set (R.set u 10 _) 11 _ x = u x by
        simp only [set, show ¬ x = 11 by omega, show ¬ x = 10 by omega, ite_false]).trans ((h1 x (by omega)).trans (f12 x hx)), (h1 6 (by decide)).trans f6, rfl, Nat.zero_le _,
        fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩ ?_ ?_
    · rintro _ - _ x ⟨rfl, x1, x12, x6, x10, x11, hx⟩ hj
      have hj : x 11 < x 6 % 2 ^ 5 := hj
      rw [x6, len] at hj
      refine wp_seq (wp_askC fun y y0 y1 => wp_set ?_)
      have e11 := y1 11 (by decide)
      refine ⟨rfl, (y1 1 (by decide)).trans x1, fun z hz => (show R.set y 11 _ z = y z by simp only [set, show ¬ z = 11 by omega, ite_false]).trans ((y1 z (by omega)).trans (x12 z hz)), (y1 6 (by decide)).trans x6, (y1 10 (by decide)).trans x10, ?_, ?_⟩
      · show (y 11 + 1) % 2 ^ 64 ≤ k
        omega
      · intro h
        obtain ⟨h2, h3⟩ := y0 h
        obtain ⟨h4, h5⟩ := hx h2
        refine ⟨h4, fun j hj' => ?_⟩
        have hj' : j < (y 11 + 1) % 2 ^ 64 := hj'
        by_cases hlt : j < x 11
        · exact h5 j hlt
        · obtain rfl : j = x 11 := by omega
          simp only [Cnd.holds, byteE, Exp.eval, x10, x6, rd_wrap] at h3
          rw [h3, show (byteBase + (o * 32 + k) / 2 ^ 5) % 2 ^ 64 + x 11 / 2 ^ 2 = byteBase + (o + x 11 / 4) by unfold byteBase; omega,
            hB _ (by omega), show x 11 % 2 ^ 2 * 2 ^ 3 % 2 ^ 64 % 64 = 8 * (x 11 % 4) by omega]
          unfold byteAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · rintro _ x ⟨rfl, x1, x12, x6, x10, x11, hx⟩ hj
      have hj : ¬ x 11 < x 6 % 2 ^ 5 := hj
      rw [x6, len] at hj
      refine hQ x x1 x12 fun h => ?_
      obtain ⟨h2, h5⟩ := hx h
      obtain ⟨z, t⟩ := h0 h2
      have z : l 0 ≠ 0 := f0 ▸ z
      refine ⟨z, ⟨fun _ => ?_, fun h => absurd h ha⟩, nofun⟩
      simp only [Cnd.holds, Exp.eval, f3, f7, f6, cell, len, Nat.add_zero] at t
      obtain ⟨t1, t2, t3, t4, t5⟩ := t
      have A := (kid a g1 z).id (by unfold absent; omega)
      simp only [Ent.mean]
      split
      · next y ey =>
        rw [ey] at A
        refine ⟨t2, name_str (by rw [← t3, Nat.mod_mod, rd_wrap, Nat.mul_comm]) t4 t1 A.2 ?_⟩
        rw [hs, t5]
        have : s.toByteArray.data.toList = (s.toByteArray.data.toList.map UInt8.toNat).map UInt8.ofNat := by
          rw [List.map_map]; exact (List.map_id' _).symm.trans (List.map_congr_left fun b _ => (UInt8.ofNat_toNat (x := b)).symm)
        rw [this, g5, List.map_map]
        exact List.map_congr_left fun j hj => congrArg UInt8.ofNat (h5 j (by have := List.mem_range.mp hj; omega))
      · trivial

theorem small_level {i : Nat} (h : rd m .rl i / 2 ^ 31 = 0) : NoParam (levelOf m i) := by
  have z : levelOf m 0 = .zero := by rw [levelOf]; simp
  by_cases h0 : i = 0
  · subst h0; rw [z]; exact ⟨fun _ _ => rfl, Nat.zero_le _⟩
  · have a : left (rd m .rl i) = 0 := by unfold left; omega
    have b : rd m .rl i / 2 ^ 62 = 0 := by omega
    rw [levelOf]
    simp only [a, b, ite_eq_right h0, ite_eq_left (Nat.pos_of_ne_zero h0), ite_true, z]
    exact ⟨fun _ _ => rfl, Nat.le_refl _⟩

theorem made_node {c : Nat} (hW : l 0 ≠ 0 → TermsTo m c) (h1 : l 1 = c) (hc : l 0 ≠ 0 → c < 2 ^ 30) {Q : Mem → Loc → Prop}
    (hQ : ∀ v, v 1 = c → v 2 = l 2 → (∀ x, 12 ≤ x → v x = l x) → (v 0 ≠ 0 → l 0 ≠ 0 ∧ Wf m c) → Q m v) : wp P (fun _ => True) n nodeP Q m l := by
  have nd64 : rd m .nd c < 2 ^ 64 := rd_lt m .nd c
  have ask : ∀ {k : Cnd} {v : Loc}, v 0 = l 0 → v 1 = c → v 2 = l 2 → (∀ x, 12 ≤ x → v x = l x) → (l 0 ≠ 0 → k.holds m v → Wf m c) →
      wp P (fun _ => True) n (askC k) Q m v := fun e0 e1 e2 e12 hk => wp_askC fun v' h0 h =>
    hQ v' ((h 1 (by decide)).trans e1) ((h 2 (by decide)).trans e2) (fun x hx => (h x (by omega)).trans (e12 x hx)) fun h' => ⟨e0 ▸ (h0 h').1, hk (e0 ▸ (h0 h').1) (h0 h').2⟩
  have far : ∀ {a b d e : Nat} {x : Nat}, 12 ≤ x → set (set (set (set l 9 a) 10 b) 7 d) 8 e x = l x := fun {_ _ _ _ x} hx => by
    simp only [set, show ¬ x = 8 by omega, show ¬ x = 7 by omega, show ¬ x = 10 by omega, show ¬ x = 9 by omega, ite_false]
  have far' : ∀ {a d e : Nat} {x : Nat}, 12 ≤ x → set (set (set l 9 a) 7 d) 8 e x = l x := fun {_ _ _ x} hx => by
    simp only [set, show ¬ x = 8 by omega, show ¬ x = 7 by omega, show ¬ x = 9 by omega, ite_false]
  have e9 : (L .nd &1).eval m l = rd m .nd c := by simp only [Exp.eval, h1]
  refine wp_seq (wp_set ?_)
  rw [e9]
  have pair : ∀ {K : Exp} {g : Nat → Nat → Nat} {f : Tree → Tree → Tree}, (∀ v : Loc, K.eval m v = g (rd m .mk (v 7)) (rd m .mk (v 8))) →
      (∀ {a b x y}, Noted a x → Noted b y → (a ||| b) / 2 ^ 30 = 0 → Noted (g a b) (f x y)) →
      (left (rd m .nd c) < c → right (rd m .nd c) < c → treeOf m c = f (treeOf m (left (rd m .nd c))) (treeOf m (right (rd m .nd c)))) → rd m .nd c / 2 ^ 62 < 3 →
      wp P (fun _ => True) n (askC (L .mk &1 ≐ K ⋏ &7 ≺ &1 ⋏ &8 ≺ &1 ⋏ .not (L .nd &7 ≐ #0) ⋏ .not (L .nd &8 ≐ #0) ⋏ .shr 30 (.or (L .mk &7) (L .mk &8)) ≐ #0)) Q m
        (set (set (set l 9 (rd m .nd c)) 7 (left (rd m .nd c))) 8 (right (rd m .nd c))) := fun hK hN hT h3 =>
    ask rfl h1 rfl (fun _ => far') fun f ⟨t1, t2, t3, t4, t5, t6⟩ => by
      have t2 : left (rd m .nd c) < l 1 := t2
      have t3 : right (rd m .nd c) < l 1 := t3
      rw [h1] at t2 t3
      have t1 : rd m .mk (l 1) = _ := t1.trans (hK _)
      rw [h1] at t1
      have A := hW f _ t2 t4
      have B := hW f _ t3 t5
      exact .pair (by rw [hT t2 t3, t1]; exact hN A.2.note B.2.note t6) h3 t2 t3 A.2 B.2
  refine wp_ite (fun h3 => ?_) fun h3 => ?_
  · have h3 : rd m .nd c < 3 * 2 ^ 62 := h3
    refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h0 => ?_) fun h0 => ?_))))
    · have h0 : rd m .nd c < 2 ^ 62 := h0
      exact pair (f := .app) (g := (· ||| ·)) (fun _ => rfl) (fun hx hy h => hx.appOr hy h) (tree_app (by omega)) (by omega)
    · have h0 : ¬ rd m .nd c < 2 ^ 62 := h0
      by_cases h2 : rd m .nd c / 2 ^ 62 = 1
      · exact pair (f := .lam) (g := (fun a b => a ||| b / 2 ^ 1)) (fun _ => rfl) (fun hx hy h => .lam (Vars.binder hx hy h)) (tree_lam h2) (by omega)
      · exact pair (f := .pi) (g := (fun a b => a ||| b / 2 ^ 1)) (fun _ => rfl) (fun hx hy h => .pi (Vars.binder hx hy h)) (tree_pi (by omega)) (by omega)
  have h3 : ¬ rd m .nd c < 3 * 2 ^ 62 := h3
  have er : row (rd m .nd c) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  refine wp_ite (fun h52 => ?_) fun h52 => ?_
  · have h52 : rd m .nd c / 2 ^ 58 = 52 := h52
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (ask rfl h1 rfl (fun _ => far) fun f ⟨t1, t2, t3, t4⟩ => ?_))))))
    have cell : ∀ j, projCell m c j = rd m .jt (row (rd m .nd c) * 3 + j) := fun j => by rw [projCell, ite_eq_left (hc f)]
    have r3 : row (rd m .nd c) * 3 % 2 ^ 64 = row (rd m .nd c) * 3 := by omega
    have c0 : rd m .jt (row (rd m .nd c) * 3 % 2 ^ 64) = projCell m c 0 := by rw [cell, r3]; rfl
    have c2 : rd m .jt ((row (rd m .nd c) * 3 % 2 ^ 64 + 2) % 2 ^ 64) = projCell m c 2 := by rw [rd_wrap, cell, r3]
    have t2 : rd m .jt ((row (rd m .nd c) * 3 % 2 ^ 64 + 2) % 2 ^ 64) < l 1 := t2
    have t1 : rd m .mk (l 1) = rd m .mk (rd m .jt ((row (rd m .nd c) * 3 % 2 ^ 64 + 2) % 2 ^ 64)) := t1
    have t3 : ¬ rd m .nd (rd m .jt ((row (rd m .nd c) * 3 % 2 ^ 64 + 2) % 2 ^ 64)) = 0 := t3
    have t4 : ¬ rd m .gl 144 < rd m .jt (row (rd m .nd c) * 3 % 2 ^ 64) := t4
    rw [c2] at t1 t2 t3; rw [c0] at t4; rw [h1] at t1 t2
    have B := hW f _ t2 t3
    exact .proj (by rw [tree_proj h52 t2, t1]; exact B.2.note.proj) h52 (Nat.le_of_not_lt t4) t2 B.2
  · have h52 : ¬ rd m .nd c / 2 ^ 58 = 52 := h52
    refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h48 => ?_) fun h48 => ?_))))
    · have h48 : rd m .nd c / 2 ^ 58 = 48 := h48
      refine ask rfl h1 rfl (fun _ => far') fun _ ⟨t1, t2⟩ => ?_
      have t1 : row (rd m .nd c) < 30 := t1
      have t2 : rd m .mk (l 1) = 1 * 2 ^ (row (rd m .nd c) % 64) % 2 ^ 64 := t2
      rw [h1, Nat.one_mul, Nat.mod_eq_of_lt (show row (rd m .nd c) < 64 by omega), Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at t2
      have T : treeOf m c = .bvar (row (rd m .nd c)) := by rw [tree_leaf (by omega) (by omega) (by omega), leafOf, ite_eq_left h48]
      exact .leaf (by rw [T, t2]; exact noted_bvar t1) (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩
    · refine ask rfl h1 rfl (fun _ => far') fun _ ⟨t0, t1, t2, t3, t4, t5⟩ => ?_
      have t0 : rd m .nd c / 2 ^ 58 = 50 := t0
      have t1 : rd m .mk (l 1) = 0 := t1
      have t2 : ¬ rd m .gl 144 < row (rd m .nd c) := t2
      have t3 : rd m .dw (rd m .nd c % 2 ^ 27) < 3 := t3
      rw [h1] at t1
      have t4 : ¬ 1 < (rd m .dw (rd m .nd c % 2 ^ 27) + 1) % 2 ^ 64 ∨ rd m .dw ((rd m .nd c % 2 ^ 27 + 1) % 2 ^ 64) < rd m .gl 35 ∧
        rd m .rl (rd m .dw ((rd m .nd c % 2 ^ 27 + 1) % 2 ^ 64)) / 2 ^ 31 = 0 := t4
      have t5 : ¬ 2 < (rd m .dw (rd m .nd c % 2 ^ 27) + 1) % 2 ^ 64 ∨ rd m .dw ((rd m .nd c % 2 ^ 27 + 2) % 2 ^ 64) < rd m .gl 35 ∧
        rd m .rl (rd m .dw ((rd m .nd c % 2 ^ 27 + 2) % 2 ^ 64)) / 2 ^ 31 = 0 := t5
      generalize ho : rd m .nd c % 2 ^ 27 = o at *
      rw [rd_wrap] at t4 t5
      have small : ∀ j < rd m .dw o, rd m .dw (o + 1 + j) < rd m .gl 35 ∧ rd m .rl (rd m .dw (o + 1 + j)) / 2 ^ 31 = 0 := fun j hj => by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact t4.resolve_left (by omega)
        · exact t5.resolve_left (by omega)
      have np : ∀ x ∈ items m o, x < rd m .gl 35 ∧ NoParam (levelOf m x) := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have := small j (List.mem_range.mp hj)
        exact ⟨this.1, small_level this.2⟩
      have T : treeOf m c = .const (nameOf m (row (rd m .nd c))) ((items m o).map (levelOf m)) := by
        rw [tree_leaf (by omega) (by omega) (by omega), leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left t0, ho]
      refine .leaf (by
        rw [T, t1]
        refine noted_closed (fun _ => id) fun ps vs => ?_
        rw [Tree.instL]
        refine congrArg _ ((List.map_congr_left fun u hu => ?_).trans (List.map_id' _))
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        exact (np x hx).2.1 ps vs) (by omega) (by omega) (by omega) ⟨by omega, by omega, fun _ => ⟨Nat.le_of_not_lt t2, fun x hx => ?_⟩, by omega⟩
      rw [ho] at hx
      exact ⟨(np x hx).1, Nat.le_trans (np x hx).2.2 (Nat.le_add_left _ _)⟩

theorem made_ok (hW : TermsAt m) {Q : Mem → Loc → Prop}
    (hQ : ∀ v, (∀ x, 12 ≤ x → v x = l x) → (v 0 ≠ 0 → l 0 ≠ 0 ∧ TermsTo m ((rd m .gl 36 + rd m .st madeCell) % 2 ^ 64)) → Q m v) : wp P (fun _ => True) n madeP Q m l := by
  have a1 := rd_lt m .gl 36
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_askC fun v h0 h => ?_)))))
  have v1 : v 1 = rd m .gl 36 := h 1 (by decide)
  have v2 : v 2 = (rd m .gl 36 + rd m .st madeCell) % 2 ^ 64 := h 2 (by decide)
  have v12 : ∀ x, 12 ≤ x → v x = l x := fun x hx => (h x (by omega)).trans (by simp only [set, show ¬ x = 1 by omega, show ¬ x = 2 by omega, ite_false])
  refine wp_loop (fun m' x => m' = m ∧ x 2 = v 2 ∧ (∀ z, 12 ≤ z → x z = l z) ∧ rd m .gl 36 ≤ x 1 ∧ x 1 < 2 ^ 64 ∧ (x 0 ≠ 0 → v 0 ≠ 0 ∧ TermsTo m (x 1)))
    ⟨rfl, rfl, v12, Nat.le_of_eq v1.symm, v1 ▸ a1, fun h => ⟨h, v1.symm ▸ hW⟩⟩ ?_ ?_
  · rintro k - m x ⟨rfl, x2, x12, x1, x64, hx⟩ hi
    have hi : x 1 < x 2 := hi
    refine wp_seq (made_node (fun h => (hx h).2) rfl (fun h => ?_) fun u u1 u2 u12 hu => wp_set ?_)
    · have : v 2 < 2 ^ 30 := v2 ▸ (h0 (hx h).1).2
      omega
    · have e : Exp.eval m u (&1 ⊞ #1) = x 1 + 1 := by
        have := x2.trans v2
        show (u 1 + 1) % 2 ^ 64 = _; rw [u1]; omega
      rw [e]
      refine ⟨rfl, (show set u 1 _ 2 = u 2 from rfl).trans (u2.trans x2), fun z hz => (show set u 1 _ z = u z by
        simp only [set, show ¬ z = 1 by omega, ite_false]).trans ((u12 z hz).trans (x12 z hz)), Nat.le_succ_of_le x1, ?_, fun h => ?_⟩
      · have := x2.trans v2
        show x 1 + 1 < 2 ^ 64; omega
      · obtain ⟨g1, g2⟩ := hu h
        obtain ⟨g3, g4⟩ := hx g1
        refine ⟨g3, fun c hc hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show c < x 1 + 1 from hc) with hc | rfl
        · exact g4 c hc hn
        · have : v 2 < 2 ^ 30 := v2 ▸ (h0 g3).2
          exact ⟨by omega, g2⟩
  · rintro m x ⟨rfl, x2, x12, x1, x64, hx⟩ hi
    have hi : ¬ x 1 < x 2 := hi
    refine hQ x x12 fun h => ?_
    obtain ⟨g1, g2⟩ := hx h
    exact ⟨(h0 g1).1, fun c hc hn => g2 c (by omega) hn⟩

end Soulgem.R
