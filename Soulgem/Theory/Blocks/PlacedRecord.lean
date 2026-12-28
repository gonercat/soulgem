module

public import Soulgem.Theory.Blocks.Nums
public import Soulgem.Theory.Blocks.Annot
public import Soulgem.Theory.Blocks.Scope
public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Blocks.Join
public import Soulgem.Checker.Blocks.BlkMatch
public import Soulgem.Theory.Typing.Raw
public import Soulgem.Judge.Laws

/-! What follows from the reading of a placed record, and from the terms of a skeleton compared with a new one. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

namespace Tree

theorem reads_foldr {R : Tree} : ∀ {As : List Tree} {i : Nat}, (As.foldr .pi R).reads i →
    (∃ (k : Nat) (A : Tree), As[k]? = some A ∧ A.reads (i + k)) ∨ R.reads (i + As.length)
  | [], _, h => .inr h
  | A :: As, i, .inl h => .inl ⟨0, A, rfl, h⟩
  | A :: As, i, .inr h => by
    rcases reads_foldr h with ⟨k, B, h1, h2⟩ | h1
    · exact .inl ⟨k + 1, B, h1, by rwa [show i + (k + 1) = i + 1 + k by omega]⟩
    · exact .inr (by rwa [List.length_cons, show i + (As.length + 1) = i + 1 + As.length by omega])

variable {Ss ps : List Name} {np : Nat}

def ownStep (Ss ps : List Name) (np d : Nat) : Tree → Tree
  | app f a => .app (f.own Ss ps np d) (a.own Ss ps np d)
  | lam A b => .lam (A.own Ss ps np d) (b.own Ss ps np (d + 1))
  | pi A b => .pi (A.own Ss ps np d) (b.own Ss ps np (d + 1))
  | letE A v b => .letE (A.own Ss ps np d) (v.own Ss ps np d) (b.own Ss ps np (d + 1))
  | proj S i e => .proj S i (e.own Ss ps np d)
  | t => t

theorem own_cases (t : Tree) (d : Nat) :
    (∃ i < Ss.length, t = ownApp (Ss.getD i .anonymous) ps np d ∧ t.own Ss ps np d = .atom i (.sort .zero)) ∨
      t.own Ss ps np d = t.ownStep Ss ps np d := by
  cases h : (List.range Ss.length).find? fun i => decide (t = ownApp (Ss.getD i .anonymous) ps np d) with
  | some i =>
    refine .inl ⟨i, List.mem_range.mp (List.mem_of_find?_eq_some h), of_decide_eq_true (p := t = _) (List.find?_some (p := fun i => decide (t = ownApp (Ss.getD i .anonymous) ps np d)) h), ?_⟩
    unfold own; rw [h]
  | none =>
    refine .inr ?_
    unfold own; rw [h]
    cases t <;> rfl

theorem put_of_own : ∀ {G t : Tree} {d : Nat}, G.atoms = ∅ → t.atoms = ∅ → t.own Ss ps np (np + d) = G.put (ownAtom Ss.length) d →
    t = G.put (ownPut Ss ps np) d := by
  have key {G t : Tree} {d : Nat} (hG : ∀ i, G ≠ .bvar i) (ha : G.atoms = ∅)
      (h : t.own Ss ps np (np + d) = G.put (ownAtom Ss.length) d) : t.ownStep Ss ps np (np + d) = G.put (ownAtom Ss.length) d := by
    rcases own_cases t (np + d) with ⟨i, _, _, h1⟩ | h1
    · rw [h1] at h
      cases G <;> first | exact absurd rfl (hG _) | cases h
      exact absurd ha (Set.Nonempty.ne_empty ⟨_, .inl rfl⟩)
    · exact h1 ▸ h
  intro G
  induction G with
  | atom k A => intro t d h; exact absurd h (Set.Nonempty.ne_empty ⟨_, .inl rfl⟩)
  | bvar i =>
    intro t d _ ht h
    by_cases hi : i < d
    · have e (W : Nat → Tree) : (Tree.bvar i).put W d = .bvar i := by simp [put, hi]
      rw [e] at h ⊢
      rcases own_cases t (np + d) with ⟨_, _, _, h1⟩ | h1
      · rw [h1] at h; cases h
      · rw [h1] at h; cases t <;> cases h; rfl
    · by_cases hj : i - d < Ss.length
      · have e : (Tree.bvar i).put (ownAtom Ss.length) d = .atom (Ss.length - 1 - (i - d)) (.sort .zero) := by
          simp only [put, ite_eq_right hi, ownAtom, ite_eq_left hj, lift]
        rw [e] at h
        rcases own_cases t (np + d) with ⟨j, _, h2, h1⟩ | h1
        · rw [h1] at h; cases h
          simp only [put, ite_eq_right hi, ownPut, ite_eq_left hj, ownApp_lift]
          exact h2
        · rw [h1] at h
          cases t <;> cases h
          exact absurd ht (Set.Nonempty.ne_empty ⟨_, .inl rfl⟩)
      · have e (W : Nat → Tree) (h : W (i - d) = .bvar (i - d - Ss.length)) : (Tree.bvar i).put W d = .bvar (i - d - Ss.length + d) := by
          simp only [put, ite_eq_right hi, h, lift, Nat.not_lt_zero, ite_false]
        rw [e _ (by simp [ownAtom, hj])] at h
        rw [e _ (by simp [ownPut, hj])]
        rcases own_cases t (np + d) with ⟨_, _, _, h1⟩ | h1
        · rw [h1] at h; cases h
        · rw [h1] at h; cases t <;> cases h; rfl
  | sort l | const c us | lit l =>
    intro t d ha _ h
    have h := key (fun _ e => by cases e) ha h
    cases t <;> cases h; rfl
  | app f a h1 h2 =>
    intro t d ha ht h
    have h := key (fun _ e => by cases e) ha h
    cases t <;> simp only [ownStep, put, app.injEq, reduceCtorEq] at h
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ha
    obtain ⟨b1, b2⟩ := Set.union_empty_iff.mp ht
    rw [h1 a1 b1 h.1, h2 a2 b2 h.2]; rfl
  | lam f a h1 h2 | pi f a h1 h2 =>
    intro t d ha ht h
    have h := key (fun _ e => by cases e) ha h
    cases t <;> simp only [ownStep, put, lam.injEq, pi.injEq, reduceCtorEq] at h
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ha
    obtain ⟨b1, b2⟩ := Set.union_empty_iff.mp ht
    rw [h1 a1 b1 h.1, h2 (d := d + 1) a2 b2 h.2]; rfl
  | letE A v b h1 h2 h3 =>
    intro t d ha ht h
    have h := key (fun _ e => by cases e) ha h
    cases t <;> simp only [ownStep, put, letE.injEq, reduceCtorEq] at h
    obtain ⟨a0, a3⟩ := Set.union_empty_iff.mp ha
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a0
    obtain ⟨b0, b3⟩ := Set.union_empty_iff.mp ht
    obtain ⟨b1, b2⟩ := Set.union_empty_iff.mp b0
    rw [h1 a1 b1 h.1, h2 a2 b2 h.2.1, h3 (d := d + 1) a3 b3 h.2.2]; rfl
  | proj S i e h1 =>
    intro t d ha ht h
    have h := key (fun _ e => by cases e) ha h
    cases t <;> simp only [ownStep, put, proj.injEq, reduceCtorEq] at h
    rw [h1 ha (by exact ht) h.2.2, h.1, h.2.1]; rfl

theorem ownApp_eq (S : Name) (n : Nat) : ownApp S ps np (np + n) = (Tree.const S (ps.map .param)).apps (varsAt (np + n) 0 np) := by
  simp [ownApp, varsAt]

end Tree

end Soulgem
