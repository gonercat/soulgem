module

public import Soulgem.Checker.Recursors.RowMean
public import Soulgem.Checker.Recursors.RowProg
public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

namespace Soulgem.GateR.Red

open R R.Rows

variable {M : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table} {P : Fn → Stmt} {n : Nat} {l : Loc}
  {Q : Mem → Loc → Prop}

def NameBytes (M : Mem) (a up : Nat) (bs : List Nat) : Prop :=
  rd M .nm (4 * a) = 1 ∧ rd M .nm (4 * a + 1) = up ∧ rd M .nm (4 * a + 3) = bs.length ∧
    bytesOf M (rd M .nm (4 * a + 2)) bs.length = bs.map UInt8.ofNat

structure LitCtor (M : Mem) (a j : Nat) (bs : List Nat) (n : Nat) : Prop where
  lt : j < constCount M
  stored : gcAt M j 6 < 2 ^ 31
  checked : flag M j 0 = false
  name : NameBytes M (gcAt M j 0) a bs
  params : rd M .dw (gcAt M j 5) = 0
  type : ∃ t, down M (gcAt M j 6) n = some t ∧ rd M .nd t / 2 ^ 58 = 50 ∧ row (rd M .nd t) = a ∧ rd M .dw (rd M .nd t % 2 ^ 27) = 0

structure LitAt (M : Mem) (k : Nat) (bs : List Nat) (cs : List (List Nat × Nat)) : Prop where
  name : NameBytes M (rd M .gl (16 + k)) 0 bs
  le : rd M .gl (16 + k) ≤ lastName M
  empty : rd M .dw 0 = 0
  ctors : ∀ c ∈ cs, ∃ j, LitCtor M (rd M .gl (16 + k)) j c.1 c.2

structure Lits (M : Mem) : Prop where
  nat : rd M .gl 16 ≠ 0 → LitAt M 0 natB ([(zeroB, 0), (succB, 1)])
  str : rd M .gl 17 ≠ 0 → LitAt M 1 strB ([(ofB, 2)])
  bytes : rd M .gl 18 ≠ 0 → LitAt M 2 bytesB ([(mkB, 1)])

theorem bytesE_holds {e : Exp} : ∀ {bs : List Nat} {i : Nat}, (bytesE e i bs).holds M l → e.eval M l + i + bs.length < 2 ^ 64 →
    (List.range bs.length).map (fun k => UInt8.ofNat (rd M .nb (e.eval M l + i + k))) = bs.map UInt8.ofNat
  | [], _, _, _ => rfl
  | b :: bs, i, ⟨h1, h2⟩, lt => by
    simp only [List.length_cons] at lt
    have ih := bytesE_holds h2 (by omega)
    simp only [Cnd.holds, Exp.eval] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, Nat.add_zero, h1, ← ih]
    refine congrArg _ (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]
    rw [show e.eval M l + i + (k + 1) = e.eval M l + (i + 1) + k by omega]

theorem nameE_holds {a up : Exp} {bs : List Nat} (h : (nameE a up bs).holds M l) (hl : bs.length < 2 ^ 32) :
    NameBytes M (a.eval M l) (up.eval M l) bs := by
  obtain ⟨h0, h1, h3, h2⟩ := h
  simp only [Cnd.holds, Exp.eval] at h0 h1 h3
  have e (k : Nat) : rd M .nm ((a.eval M l * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) = rd M .nm (4 * a.eval M l + k) := rd_congr _ (by omega)
  rw [e] at h0 h1 h3
  have b := bytesE_holds h2 (by have := rd_lt M .nm ((a.eval M l * 2 ^ 2 % 2 ^ 64 + 2) % 2 ^ 64); simp only [Exp.eval]; simp only [Col.size] at this; omega)
  simp only [Exp.eval, e, Nat.add_zero] at b
  exact ⟨h0, h1, h3, b⟩

theorem pisE_down : ∀ {n : Nat} {t : Exp}, (pisE n t).holds M l → down M (t.eval M l) n = some ((underE n t).eval M l)
  | 0, _, _ => rfl
  | n + 1, t, ⟨h1, h2⟩ => by
    simp only [topE, Cnd.holds, Exp.eval] at h1
    unfold down
    rw [ite_eq_left h1]
    exact pisE_down h2

theorem litCtorE_holds {a j : Exp} {bs : List Nat} {n : Nat} (h : (litCtorE a j bs n).holds M l) (hl : bs.length < 2 ^ 32) :
    LitCtor M (a.eval M l) (j.eval M l) bs n := by
  obtain ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have g (k : Nat) : (gcE j k).eval M l = gcAt M (j.eval M l) k := by
    simp only [gcE, Exp.eval]; exact rd_congr _ (by omega)
  have h3 := nameE_holds h3 hl
  have h5 := pisE_down h5
  rw [g] at h3 h5
  simp only [Cnd.holds, bitE, Exp.eval, g, tagE, idxE, listE] at h1 h0 h2 h4 h6 h7 h8
  refine ⟨h1, h0, ?_, h3, h4, _, h5, h6, h7, h8⟩
  simp only [flag, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  omega

theorem lit_wp {k : Nat} {bs : List Nat} {cs : Cnd} (L' : List (List Nat × Nat)) (hl : bs.length < 2 ^ 32)
    (hc : ∀ l : Loc, l 0 = rd M .gl (16 + k) → cs.holds M l → ∀ c ∈ L', ∃ j, LitCtor M (rd M .gl (16 + k)) j c.1 c.2)
    (hQ : ∀ l, (rd M .gl (16 + k) ≠ 0 → LitAt M k bs L') → Q M l) :
    wp P (fun _ => True) n (litS k bs cs) Q M l := by
  refine wp_seq (wp_set (wp_when (fun h0 => wp_seq (wp_set (wp_need fun h1 => hQ _ fun _ => ?_))) fun h0 => hQ _ fun h => absurd h h0))
  obtain ⟨h1, h2, h3, h4⟩ := h1
  have h3 := nameE_holds h3 hl
  exact ⟨h3, Nat.le_of_not_lt h1, h2, hc _ rfl h4⟩

theorem lits_wp (hQ : ∀ l, Lits M → Q M l) : wp P (fun _ => True) n litsS Q M l := by
  refine wp_seq (lit_wp ([(zeroB, 0), (succB, 1)]) (by decide) (fun l e h => ?_) fun _ h1 =>
    wp_seq (lit_wp ([(ofB, 2)]) (by decide) (fun l e h => ?_) fun _ h2 =>
      lit_wp ([(mkB, 1)]) (by decide) (fun l e h => ?_) fun _ h3 => hQ _ ⟨h1, h2, h3⟩))
  · have a := litCtorE_holds h.1 (by decide)
    have b := litCtorE_holds h.2 (by decide)
    rw [show Exp.eval M l &0 = _ from e] at a b
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, a⟩, _, b⟩
  · have a := litCtorE_holds h (by decide)
    rw [show Exp.eval M l &0 = _ from e] at a
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨_, a⟩
  · have a := litCtorE_holds h (by decide)
    rw [show Exp.eval M l &0 = _ from e] at a
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨_, a⟩

section
variable (h : Stores M w ds)
include h

theorem NameBytes.eq {a up : Nat} {bs : List Nat} {s : String} (H : NameBytes M a up bs)
    (hs : String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩ = some s) (ha : up < a ∨ up = 0) : nameOf M a = .str (nameOf M up) s := by
  obtain ⟨h0, h1, h3, h2⟩ := H
  rw [nameOf]
  dsimp only
  rw [ite_eq_left h0, h1, h3, textOf, h2, hs, Option.getD_some]
  rcases ha with ha | rfl
  · rw [ite_eq_left ha]
  · split
    · rfl
    · rw [h.anonymous]

theorem NameBytes.under {a up : Nat} {bs : List Nat} (H : NameBytes M a up bs) (ha : a ≤ lastName M) : up < a ∨ up = 0 := by
  by_cases a0 : a = 0
  · subst a0
    have := h.anonymous
    rw [nameOf] at this
    dsimp only at this
    rw [ite_eq_left H.1] at this
    cases this
  · have W := h.names a (by omega) ha
    left; rw [← H.2.1]; exact W.1

variable (hf : f.decls = ds) (hP : Passed f Φ) (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
  (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f)
include hf hP F K

theorem LitCtor.typed {a j n : Nat} {bs : List Nat} {s : String} {T : Name} (H : LitCtor M a j bs n) (hT : nameOf M a = T)
    (hs : String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩ = some s) :
    ∃ A, Φ.typeOf (.str T s) = some (([]), A) ∧ A.strip n = some (.const T ([])) := by
  obtain ⟨t, d, t1, t2, t3⟩ := H.type
  obtain ⟨-, -, -, W⟩ := safe_at h hf F H.lt H.checked
  have W := W H.stored
  have e := safe_type h hf hP F K H.lt H.checked H.stored
  have nm : constName M j = .str T s := by
    rw [constName, H.name.eq h hs (H.name.under h (info_name h H.lt).2), hT]
  obtain ⟨w1, w2⟩ := down_ok d W.2
  refine ⟨_, by rw [← nm, e]; simp [constOf, namesOf, items, H.params], w2.trans ?_⟩
  rw [tree_leaf (by omega) (by omega) (by omega), leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left t1, t2, hT]
  simp [items, t3]

theorem lit_rows (H : Lits M) {G : Ghost} (hG : rd M .dw 0 = 0 → ∀ a ≤ lastName M, G.con a 0 = some (nameOf M a, ([]))) :
    ∀ k < 3, rd M .gl (16 + k) ≠ 0 → rd M .gl (16 + k) < 2 ^ 32 ∧
      G.con (rd M .gl (16 + k)) 0 = some (([`Nat, `String, `ByteArray]).getD k .anonymous, ([])) ∧
      LitRow Φ (·.kind = k) (([`Nat, `String, `ByteArray]).getD k .anonymous) := by
  have small := h.small
  have key {k bs cs s} (L : LitAt M k bs cs) (hs : String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩ = some s) :
      rd M .gl (16 + k) < 2 ^ 32 ∧ G.con (rd M .gl (16 + k)) 0 = some (.str .anonymous s, ([])) ∧ nameOf M (rd M .gl (16 + k)) = .str .anonymous s := by
    have e : nameOf M (rd M .gl (16 + k)) = .str .anonymous s := by rw [L.name.eq h hs (.inr rfl), h.anonymous]
    exact ⟨by have := L.le; omega, by rw [hG L.empty _ L.le, e], e⟩
  intro k hk h0
  match k, hk with
  | 0, _ =>
    have L := H.nat h0
    obtain ⟨a, b, c⟩ := key L (s := "Nat") (by decide +kernel)
    refine ⟨a, b, fun l hl => ?_⟩
    rcases l with (_ | v) | _ | _ <;> [skip; skip; cases hl; cases hl]
    · obtain ⟨j, C⟩ := L.ctors (zeroB, 0) (by simp)
      exact C.typed h hf hP F K c (s := "zero") (by decide +kernel)
    · obtain ⟨j, C⟩ := L.ctors (succB, 1) (by simp)
      exact C.typed h hf hP F K c (s := "succ") (by decide +kernel)
  | 1, _ =>
    have L := H.str h0
    obtain ⟨a, b, c⟩ := key L (s := "String") (by decide +kernel)
    refine ⟨a, b, fun l hl => ?_⟩
    rcases l with _ | _ | _ <;> [cases hl; skip; cases hl]
    obtain ⟨j, C⟩ := L.ctors (ofB, 2) (by simp)
    exact C.typed h hf hP F K c (s := "ofByteArray") (by decide +kernel)
  | 2, _ =>
    have L := H.bytes h0
    obtain ⟨a, b, c⟩ := key L (s := "ByteArray") (by decide +kernel)
    refine ⟨a, b, fun l hl => ?_⟩
    rcases l with _ | _ | _ <;> [cases hl; cases hl; skip]
    obtain ⟨j, C⟩ := L.ctors (mkB, 1) (by simp)
    exact C.typed h hf hP F K c (s := "mk") (by decide +kernel)

end

end Soulgem.GateR.Red
