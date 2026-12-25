module

public import Soulgem.Checker.Report.Nodes

@[expose] public section

namespace Soulgem.Layout

open R (Exp Cnd Stmt Mem Loc rd listE)

variable {m : Mem} {j N : Nat} {U : Name → Prop}

structure Base where
  name : Nat → Option Name
  level : Nat → Option RawLevel
  list : Nat → Option (List RawLevel)

variable {bs : Base}

inductive T (bs : Base) (m : Mem) : Nat → Tree → Prop
  | app {e f a} : rd m .nd e < 2 ^ 62 → T bs m (rd m .nd e / 2 ^ 31 % 2 ^ 31) f →
      T bs m (rd m .nd e % 2 ^ 31) a → T bs m e (.app f a)
  | lam {e A b} : rd m .nd e / 2 ^ 62 = 1 → T bs m (rd m .nd e / 2 ^ 31 % 2 ^ 31) A →
      T bs m (rd m .nd e % 2 ^ 31) b → T bs m e (.lam A b)
  | pi {e A b} : rd m .nd e / 2 ^ 62 = 2 → T bs m (rd m .nd e / 2 ^ 31 % 2 ^ 31) A →
      T bs m (rd m .nd e % 2 ^ 31) b → T bs m e (.pi A b)
  | bvar {e} : rd m .nd e / 2 ^ 58 = 48 → T bs m e (.bvar (rd m .nd e / 2 ^ 27 % 2 ^ 31))
  | sort {e l} : rd m .nd e / 2 ^ 58 = 49 → bs.level (rd m .nd e / 2 ^ 27 % 2 ^ 31) = some l → T bs m e (.sort l)
  | const {e c us} : rd m .nd e / 2 ^ 58 = 50 → bs.name (rd m .nd e / 2 ^ 27 % 2 ^ 31) = some c →
      bs.list (rd m .nd e % 2 ^ 27) = some us → T bs m e (.const c us)
  | other {e t} : 51 ≤ rd m .nd e / 2 ^ 58 → T bs m e t

section
variable {e : Exp} {v : Loc} {t : Tree}

theorem app_inv (h : (isApp e).holds m v) (ht : T bs m (e.eval m v) t) :
    ∃ f a, t = .app f a ∧ T bs m ((lft e).eval m v) f ∧ T bs m ((rgt e).eval m v) a := by
  have h : rd m .nd (e.eval m v) < 2 ^ 62 := h
  cases ht with
  | app _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

theorem lam_inv (h : (isLam e).holds m v) (ht : T bs m (e.eval m v) t) :
    ∃ A b, t = .lam A b ∧ T bs m ((lft e).eval m v) A ∧ T bs m ((rgt e).eval m v) b := by
  have h : rd m .nd (e.eval m v) / 2 ^ 62 = 1 := h
  cases ht with
  | lam _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

theorem pi_inv (h : (isPi e).holds m v) (ht : T bs m (e.eval m v) t) :
    ∃ A b, t = .pi A b ∧ T bs m ((lft e).eval m v) A ∧ T bs m ((rgt e).eval m v) b := by
  have h : rd m .nd (e.eval m v) / 2 ^ 62 = 2 := h
  cases ht with
  | pi _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

theorem bvar_inv (h : (isLeaf 48 e).holds m v) (ht : T bs m (e.eval m v) t) : t = .bvar ((idx e).eval m v) := by
  have h : rd m .nd (e.eval m v) / 2 ^ 58 = 48 := h
  cases ht with
  | bvar _ => rfl
  | _ => omega

theorem sort_inv (h : (isLeaf 49 e).holds m v) (ht : T bs m (e.eval m v) t) :
    ∃ l, t = .sort l ∧ bs.level ((idx e).eval m v) = some l := by
  have h : rd m .nd (e.eval m v) / 2 ^ 58 = 49 := h
  cases ht with
  | sort _ h1 => exact ⟨_, rfl, h1⟩
  | _ => omega

theorem const_inv (h : (isLeaf 50 e).holds m v) (ht : T bs m (e.eval m v) t) :
    ∃ c us, t = .const c us ∧ bs.name ((idx e).eval m v) = some c ∧
      bs.list ((listE (node e)).eval m v) = some us := by
  have h : rd m .nd (e.eval m v) / 2 ^ 58 = 50 := h
  cases ht with
  | const _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

end

def ownNames : List Name := [`Nat, `Nat.zero, `Nat.succ, `Nat.rec, `False, `Eq]

structure Owns (bs : Base) (m : Mem) (U : Name → Prop) : Prop where
  none : bs.list 0 = some []
  one : ∀ us, bs.list (view m 85 6) = some us → us = [.succ .zero]
  zero : ∀ l, bs.level (view m 85 7) = some l → l = .zero
  name : ∀ i c, ownNames[i]? = some c → ∀ c', bs.name (view m 85 i) = some c' → c' = c ∧ U c

theorem own_inv (O : Owns bs m U) {e : Exp} {i : Nat} {one : Bool} {v : Loc} {c : Name}
    (h : (isOwn e i one).holds m v) (hc : ownNames[i]? = some c) {t : Tree} (ht : T bs m (e.eval m v) t) :
    t = .const c (if one then [.succ .zero] else []) ∧ U c := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c', us, rfl, h4, h5⟩ := const_inv h1 ht
  have h2 : (idx e).eval m v = view m 85 i := h2
  obtain ⟨rfl, hu⟩ := O.name i c hc c' (h2 ▸ h4)
  refine ⟨?_, hu⟩
  cases one with
  | false => have h3 : (listE (node e)).eval m v = 0 := h3; rw [h3, O.none] at h5; cases h5; rfl
  | true => have h3 : (listE (node e)).eval m v = view m 85 6 := h3; rw [O.one us (h3 ▸ h5)]; rfl

def sp (ws : List Word) : Bytes := (spaced ws).map byte

theorem sp_nil : sp .nil = [] := rfl
theorem sp_cons (w : Word) (ws) : sp (w :: ws) = w.map byte ++ byte ' ' :: sp ws := by simp [sp, spaced]
theorem sp_append (a b) : sp (a ++ b) = sp a ++ sp b := by simp [sp, spaced]

def wordTree : Nat → Tree
  | 0 => (Op.add.core (Γ := [])).enc id
  | 1 => (Op.sub.core (Γ := [])).enc id
  | 2 => (Op.mul.core (Γ := [])).enc id
  | 3 => (Op.div.core (Γ := [])).enc id
  | 4 => (Op.mod.core (Γ := [])).enc id
  | 5 => (Op.pow.core (Γ := [])).enc id
  | 6 => (Op.gcd.core (Γ := [])).enc id
  | 7 => (Op.le.core (Γ := [])).enc id
  | 8 => (Op.lt.core (Γ := [])).enc id
  | 9 => (Op.dvd.core (Γ := [])).enc id
  | 10 => (Op.prime.core (Γ := [])).enc id
  | 11 => (Op.and.core (Γ := [])).enc id
  | 12 => (Op.or.core (Γ := [])).enc id
  | 13 => (Core.pred (Γ := [])).enc id
  | _ => (Core.ifZero (Γ := [])).enc id

def Pat.tree : Pat → Tree
  | app f a => .app f.tree a.tree
  | lam A b => .lam A.tree b.tree
  | pi A b => .pi A.tree b.tree
  | bvar i => .bvar i
  | prop => .sort .zero
  | const i one => .const (ownNames.getD i .anonymous) (if one then [.succ .zero] else [])
  | ref _ w => wordTree w

def Pat.fine : Pat → Bool
  | app f a | lam f a | pi f a => f.fine && a.fine
  | const i _ => i < 6
  | _ => true

theorem words_fine : ∀ w ∈ words, w.2.fine ∧ w.1.toList.length ≤ 10 ∧ low (w.1.toList.map some) := by decide

theorem words_tree (i : Nat) (w) (h : words[i]? = some w) : w.2.tree = wordTree i := by
  have e : words.map (fun w => w.2.tree) = (List.range 15).map wordTree := by
    simp [words, Pat.tree, Pat.fn, Pat.rec_, Pat.two, Pat.eq, Pat.not, Pat.and, Pat.nat, Pat.zero, Pat.succ, ownNames,
      List.range_succ, wordTree, Op.core, Core.add, Core.pred, Core.sub, Core.mul, Core.pow, Core.le, Core.lt,
      Core.dvd, Core.and, Core.or, Core.prime, Core.ifZero, Core.mod, Core.div, Core.gcd, Tm.enc, Ty.enc,
      Var.index, underBinder]
  have hi : i < 15 := (List.getElem?_eq_some_iff.mp h).1
  have := congrArg (·[i]?) e
  simpa [h, hi] using this

theorem pat_ok (O : Owns bs m U) (hw : ∀ i, view m 70 i = 12 → i < j →
      ∀ t, T bs m (view m 71 i) t → t = wordTree (view m 72 i) ∧ ∀ c ∈ t.uses, U c) :
    ∀ (p : Pat) (e : Exp), p.fine → (p.cnd e).holds m (fun _ => j) → ∀ t, T bs m (e.eval m fun _ => j) t →
      t = p.tree ∧ ∀ c ∈ t.uses, U c
  | .app f a, e, hp, h, t, ht | .lam f a, e, hp, h, t, ht | .pi f a, e, hp, h, t, ht => by
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Pat.fine, Bool.and_eq_true] at hp
    obtain ⟨f', a', rfl, hf, ha⟩ := by first | exact app_inv h1 ht | exact lam_inv h1 ht | exact pi_inv h1 ht
    obtain ⟨rfl, u⟩ := pat_ok O hw f _ hp.1 h2 _ hf
    obtain ⟨rfl, u'⟩ := pat_ok O hw a _ hp.2 h3 _ ha
    exact ⟨rfl, by simpa [Tree.uses, or_imp, forall_and] using ⟨u, u'⟩⟩
  | .bvar i, e, _, h, t, ht => by
    cases bvar_inv h.1 ht
    rw [show (idx e).eval m (fun _ => j) = i from h.2]
    exact ⟨rfl, by simp [Tree.uses]⟩
  | .prop, e, _, h, t, ht => by
    obtain ⟨l, rfl, h4⟩ := sort_inv h.1 ht
    have h3 : (idx e).eval m (fun _ => j) = view m 85 7 := h.2
    cases O.zero l (h3 ▸ h4)
    exact ⟨rfl, by simp [Tree.uses]⟩
  | .const i one, e, hp, h, t, ht => by
    have hi : i < ownNames.length := of_decide_eq_true hp
    obtain ⟨rfl, hu⟩ := own_inv O h (List.getElem?_eq_getElem hi) ht
    exact ⟨by simp [Pat.tree, hi], by simpa [Tree.uses] using hu⟩
  | .ref k w, e, _, h, t, ht => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have h3 : view m 71 (view m (73 + k) j) = _ := h3
    have h4 : view m 72 (view m (73 + k) j) = w := h4
    exact h4 ▸ hw _ h2 h1 t (h3 ▸ ht)

theorem varWord_bytes (k : Nat) : (varWord k).map byte = byte 'x' :: digits k := by simp [varWord, digits]

def tyOf (I : Items) (j : Nat) : Ty :=
  if h : I 0 j = chr '(' ∧ I 2 j < j ∧ I 6 j < j then
    .fn (tyOf I (I 2 j)) (tyOf I (I 6 j)) else if I 0 j = chr 'N' then .nat else .prop
termination_by j
decreasing_by exacts [h.2.1, h.2.2]

abbrev tyAt (m : Mem) (j : Nat) : Ty := tyOf (itemsOf m) j

theorem tyAt_prop (h : view m 60 j = chr 'P') : tyAt m j = .prop := by
  rw [tyAt, tyOf]; simp only [itemsOf, Nat.add_zero, h]; rfl

theorem tyAt_nat (h : view m 60 j = chr 'N') : tyAt m j = .nat := by
  rw [tyAt, tyOf]; simp only [itemsOf, Nat.add_zero, h]; rfl

variable (H : ∀ j < N, Good m j)
include H

theorem tyAt_fn (hj : j < N) (hk : view m 70 j = 5) (h : view m 60 j = chr '(') :
    tyAt m j = .fn (tyAt m (view m 62 j)) (tyAt m (view m 66 j)) := by
  have h1 := (H j hj).is (k := 5) (c := type) hk (by simp [rules])
  rw [tyAt, tyOf, dite_eq_left ⟨h, h1.below 2 (by decide), h1.below 6 (by decide)⟩]

theorem type_text : ∀ j, j < N → view m 70 j = 5 → text (itemsOf m) j = sp (tyAt m j).words := by
  refine ind fun j ih hj hk => ?_
  have h := (H j hj).is (k := 5) (c := type) hk (by simp [rules])
  rcases h.holds with h1 | h1 | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
  · rw [h.text h1, show tyAt m j = _ from tyAt_prop h1.1]; simp [pieces, sp, spaced, Ty.words, word]
  · rw [h.text h1, show tyAt m j = _ from tyAt_nat h1.1]; simp [pieces, sp, spaced, Ty.words, word]
  · rw [h.text h5, tyAt_fn H hj hk h5.1]
    have t1 := ih _ h1 (Nat.lt_trans h1 hj) h2
    have t2 := ih _ h3 (Nat.lt_trans h3 hj) h4
    simp only [Exp.eval, peek_eval, it, item, Layout.j] at t1 t2
    simp [pieces, t1, t2, Ty.words, sp_cons, sp_append, sp_nil, word]

omit H in
theorem isProp_ty {e : Exp} {v : Loc} (h : (isProp e).holds m v) : tyAt m (e.eval m v) = .prop := tyAt_prop h.2

omit H in
theorem isNat_ty {e : Exp} {v : Loc} (h : (isNat e).holds m v) : tyAt m (e.eval m v) = .nat := tyAt_nat h.2

theorem isArrow_ty {e : Exp} (hj : j < N) (h : (isArrow e).holds m fun _ => j) :
    tyAt m (e.eval m fun _ => j) = .fn (tyAt m ((item 2 e).eval m fun _ => j)) (tyAt m ((item 6 e).eval m fun _ => j)) :=
  tyAt_fn H (Nat.lt_trans h.1.1 hj) h.1.2 h.2

theorem isFn_ty {e a b : Exp} (hj : j < N) (h : (isFn e a b).holds m fun _ => j) :
    tyAt m (e.eval m fun _ => j) = .fn (tyAt m (a.eval m fun _ => j)) (tyAt m (b.eval m fun _ => j)) := by
  rw [isArrow_ty H hj h.1, show (item 2 e).eval m _ = _ from h.2.1, show (item 6 e).eval m _ = _ from h.2.2]

theorem spells_ty (O : Owns bs m U) : ∀ j, j < N → view m 70 j = 6 → ∀ t, T bs m (view m 71 j) t →
    t = (tyAt m (view m 72 j)).enc ∧ ∀ c ∈ t.uses, U c := by
  refine ind fun j ih hj hk t ht => ?_
  have h := (H j hj).is (k := 6) (c := spells) hk (by simp [rules])
  rcases h.holds with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, ⟨h3, h4⟩, h5, ⟨h6, h7⟩, h8⟩
  · obtain ⟨l, rfl, h4⟩ := sort_inv h2 ht
    have h3 : (idx (fA Layout.j)).eval m (fun _ => j) = view m 85 7 := h3
    cases O.zero l (h3 ▸ h4)
    rw [show tyAt m (view m 72 j) = .prop from isProp_ty h1]
    exact ⟨rfl, by simp [Tree.uses]⟩
  · obtain ⟨rfl, hu⟩ := own_inv O h2 rfl ht
    rw [show tyAt m (view m 72 j) = .nat from isNat_ty h1]
    exact ⟨rfl, by simpa [Tree.uses] using hu⟩
  · obtain ⟨A, b, rfl, h9, h10⟩ := pi_inv h2 ht
    obtain ⟨rfl, u1⟩ := ih _ h3 (Nat.lt_trans h3 hj) h4 A (by rwa [show view m 71 _ = _ from h5])
    obtain ⟨rfl, u2⟩ := ih _ h6 (Nat.lt_trans h6 hj) h7 b (by rwa [show view m 71 _ = _ from h8])
    rw [show tyAt m (view m 72 j) = _ from isFn_ty H hj h1]
    refine ⟨rfl, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h | h
    · exact u1 c h
    · exact u2 c h

abbrev Binders := List (Option Ty)

def Binders.types : Binders → List Ty
  | [] => []
  | none :: Δ => types Δ
  | some a :: Δ => a :: types Δ

def Binders.raw : Binders → Nat → Nat
  | [] => id
  | none :: Δ => fun i => raw Δ i + 1
  | some _ :: Δ => underBinder (raw Δ)

omit H in
def binders (m : Mem) (j : Nat) : Binders :=
  if h : j ≠ 0 ∧ view m 71 j < j then
    (if view m 72 j = 0 then none else some (tyAt m (view m 72 j))) :: binders m (view m 71 j) else []
termination_by j
decreasing_by exact h.2

omit H in
theorem binders_zero : binders m 0 = [] := by rw [binders]; simp

theorem binders_step (hj : j < N) (hk : view m 70 j = 7) : binders m j =
    (if view m 72 j = 0 then none else some (tyAt m (view m 72 j))) :: binders m (view m 71 j) := by
  have h := (H j hj).is (k := 7) (c := context) hk (by simp [rules])
  rw [binders, dite_eq_left ⟨fun h0 => h.high (by simp [h0]), h.holds.1.1⟩]

theorem count : ∀ j, j < N → j = 0 ∨ view m 70 j = 7 → view m 73 j = (binders m j).types.length := by
  refine ind fun j ih hj hk => ?_
  rcases hk with rfl | hk
  · rw [binders_zero]
    rcases H 0 hj with h | h
    · rw [show view m 73 0 = 0 from h.2.2]; rfl
    · exact (h.1 (show (0 : Nat) < 128 by decide)).elim
  · have h := (H j hj).is (k := 7) (c := context) hk (by simp [rules])
    rw [binders_step H hj hk]
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.holds
    have t := ih _ h1 (Nat.lt_trans h1 hj) h2
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, fC, Layout.j, n] at h3 t
    rcases h3 with ⟨h3, h4⟩ | ⟨-, h3, h4, h5⟩
    · rw [ite_eq_left h3, h4, t]; rfl
    · have h4 : view m 73 (view m 71 j) < 2 ^ 31 := h4
      rw [ite_eq_right h3, h5, Binders.types, List.length_cons, ← t]; omega

theorem variable_ok : ∀ j, j < N → view m 70 j = 8 → ∃ v : Var (binders m (view m 71 j)).types (tyAt m (view m 73 j)),
    (binders m (view m 71 j)).raw v.index = view m 72 j ∧
    (binders m (view m 71 j)).types.length - 1 - v.index = view m 74 j := by
  refine ind fun j ih hj hk => ?_
  have h := (H j hj).is (k := 8) (c := variable_) hk (by simp [rules])
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.holds
  have hg := Nat.lt_trans h1 hj
  have hb : binders m (view m 71 j) = (if view m 72 (view m 71 j) = 0 then none else
      some (tyAt m (view m 72 (view m 71 j)))) :: binders m (view m 71 (view m 71 j)) := binders_step H hg h2
  have h' := (H _ hg).is (k := 7) (c := context) h2 (by simp [rules])
  have hc := count H _ (Nat.lt_trans h'.holds.1.1 hg) h'.holds.1.2
  simp only [Exp.eval, peek_eval, fA, fB, fC, fD, fE, Layout.j, n] at hc h2
  rw [hb]
  rcases h3 with ⟨h3, h4, h5, h6⟩ | ⟨⟨h3, h4⟩, h5, h6, h7, h8, h9⟩
  · simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, fC, fD, fE, Layout.j, n] at h3 h4 h5 h6
    rw [ite_eq_right h3, h4, h5, h6]
    exact ⟨.here, rfl, by simp [Binders.types, Var.index, hc]⟩
  · have t := ih _ h3 (Nat.lt_trans h3 hj) h4
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, fC, fD, fE, Layout.j, n] at h5 h6 h7 h8 h9 t
    rw [h5, h6, h7] at t
    obtain ⟨v, h10, h11⟩ := t
    have h8 : view m 72 (view m 75 j) < 2 ^ 31 := h8
    have e : view m 72 j = view m 72 (view m 75 j) + 1 := by rw [h9]; omega
    by_cases h0 : view m 72 (view m 71 j) = 0
    · rw [ite_eq_left h0]
      exact ⟨v, by rw [e, ← h10]; rfl, h11⟩
    · rw [ite_eq_right h0]
      refine ⟨.there v, by rw [e, ← h10]; rfl, ?_⟩
      rw [← h11]; simp only [Binders.types, Var.index, List.length_cons]; omega

theorem word_ok (O : Owns bs m U) : ∀ j, j < N → view m 70 j = 12 →
    (∀ t, T bs m (view m 71 j) t → t = wordTree (view m 72 j) ∧ ∀ c ∈ t.uses, U c) ∧
    ∃ w, words[view m 72 j]? = some w ∧ text (itemsOf m) j = w.1.toList.map byte := by
  refine ind fun j ih hj hk => ?_
  have h := (H j hj).is (k := 12) (c := wordRule) hk (by simp [rules])
  obtain ⟨c, hc, h0⟩ := any_holds h.holds
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hc
  obtain ⟨h1, h2, h3⟩ := h0
  have h1 : view m 72 j = i := h1
  have f := words_fine _ (List.getElem_mem hi)
  rw [h1]
  refine ⟨fun t ht => ?_, _, List.getElem?_eq_getElem hi, ?_⟩
  · rw [← words_tree i _ (List.getElem?_eq_getElem hi)]
    exact pat_ok O (fun i h1 h2 => (ih i h2 (Nat.lt_trans h2 hj) h1).1) _ _ f.1 h2 t ht
  · rw [h.text h3 (by simpa using f.2.1) f.2.2, pieces_some]

def Rep (U : Name → Prop) (Δ : Binders) (a : Ty) (t : Tree) (w : Bytes) (E : Nat) : Prop :=
  (∃ s : Tm Op Δ.types a, s.expand.enc Δ.raw = t ∧ (E ≠ 1 → w = sp (s.words true)) ∧ (E ≠ 2 → w = sp (s.words false)) ∧
    (E = 1 → s.words true = word "(" :: (s.words false ++ [word ")"])) ∧ (E ≠ 3 → s.numeral = none)) ∧
  ∀ c ∈ t.uses, U c

omit H in
theorem Rep.plain {Δ : Binders} {a : Ty} {t : Tree} {w : Bytes} (s : Tm Op Δ.types a) (h : s.expand.enc Δ.raw = t)
    (hb : s.words false = s.words true) (hn : s.numeral = none) (hw : w = sp (s.words true)) (hu : ∀ c ∈ t.uses, U c) :
    Rep U Δ a t w 0 :=
  ⟨⟨s, h, fun _ => hw, fun _ => hb ▸ hw, nofun, fun _ => hn⟩, hu⟩

omit H in
theorem word_two {i : Nat} (hi : i < 7) : ∃ o : Op (.fn .nat (.fn .nat .nat)),
    wordTree i = o.core.enc (Γ := []) id ∧ ∀ w, words[i]? = some w → w.1.toList = o.word ++ [' '] := by
  match i, hi with
  | 0, _ => exact ⟨.add, rfl, fun _ h => by cases h; rfl⟩
  | 1, _ => exact ⟨.sub, rfl, fun _ h => by cases h; rfl⟩
  | 2, _ => exact ⟨.mul, rfl, fun _ h => by cases h; rfl⟩
  | 3, _ => exact ⟨.div, rfl, fun _ h => by cases h; rfl⟩
  | 4, _ => exact ⟨.mod, rfl, fun _ h => by cases h; rfl⟩
  | 5, _ => exact ⟨.pow, rfl, fun _ h => by cases h; rfl⟩
  | 6, _ => exact ⟨.gcd, rfl, fun _ h => by cases h; rfl⟩

omit H in
theorem word_rel {i : Nat} (h0 : ¬ i < 7) (hi : i < 10) : ∃ o : Op (.fn .nat (.fn .nat .prop)),
    wordTree i = o.core.enc (Γ := []) id ∧ ∀ w, words[i]? = some w → w.1.toList = o.word ++ [' '] := by
  match i, h0, hi with
  | 7, _, _ => exact ⟨.le, rfl, fun _ h => by cases h; rfl⟩
  | 8, _, _ => exact ⟨.lt, rfl, fun _ h => by cases h; rfl⟩
  | 9, _, _ => exact ⟨.dvd, rfl, fun _ h => by cases h; rfl⟩

omit H in
theorem word_prop {i : Nat} (h0 : ¬ i < 11) (hi : i < 13) : ∃ o : Op (.fn .prop (.fn .prop .prop)),
    wordTree i = o.core.enc (Γ := []) id ∧ ∀ w, words[i]? = some w → w.1.toList = o.word ++ [' '] := by
  match i, h0, hi with
  | 11, _, _ => exact ⟨.and, rfl, fun _ h => by cases h; rfl⟩
  | 12, _, _ => exact ⟨.or, rfl, fun _ h => by cases h; rfl⟩

theorem numeral_ok (O : Owns bs m U) (Γ : List Ty) : ∀ j, j < N → view m 70 j = 13 → ∀ t, T bs m (view m 71 j) t →
    (∃ s : Tm Op Γ .nat, (∀ σ, s.expand.enc σ = t) ∧ s.numeral = some (view m 72 j) ∧
      ∀ i, s.words i = [(view m 72 j).repr.toList]) ∧ ∀ c ∈ t.uses, U c := by
  refine ind fun j ih hj hk t ht => ?_
  have h := (H j hj).is (k := 13) (c := numeral) hk (by simp [rules])
  rcases h.holds with ⟨h1, h2⟩ | ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩
  · obtain ⟨rfl, hu⟩ := own_inv O h1 rfl ht
    have h2 : view m 72 j = 0 := h2
    rw [h2]
    exact ⟨⟨.zero, fun _ => rfl, rfl, fun _ => by simp [Tm.words, word, Nat.toList_repr]⟩, by simpa [Tree.uses] using hu⟩
  · obtain ⟨f, a, rfl, hf, ha⟩ := app_inv h1 ht
    obtain ⟨rfl, hu⟩ := own_inv O h2 rfl hf
    have h5 : view m 71 (view m 73 j) = _ := h5
    obtain ⟨⟨s, hs, hn, -⟩, u⟩ := ih _ h3 (Nat.lt_trans h3 hj) h4 a (h5 ▸ ha)
    have h6 : view m 72 (view m 73 j) < 2 ^ 32 := h6
    have h7 : view m 72 j = (view m 72 (view m 73 j) + 1) % 2 ^ 64 := h7
    have h7 : view m 72 j = view m 72 (view m 73 j) + 1 := by omega
    rw [h7]
    exact ⟨⟨.succ s, fun σ => by rw [Tm.expand, Tm.enc, hs]; rfl, by rw [Tm.numeral, hn]; rfl,
      fun _ => by simp only [Tm.words, hn]; rfl⟩, by simpa [Tree.uses, or_imp, forall_and] using ⟨hu, u⟩⟩

theorem under_ok {g b : Exp} (hj : j < N) (h : (under g b).holds m fun _ => j) :
    binders m (g.eval m fun _ => j) = (if (b.eval m fun _ => j) = 0 then none else
      some (tyAt m (b.eval m fun _ => j))) :: binders m (view m 71 j) ∧
    view m 73 (view m 71 j) = (binders m (view m 71 j)).types.length := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hg := Nat.lt_trans h1 hj
  have h5 := ((H _ hg).is (k := 7) (c := context) h2 (by simp [rules])).holds.1
  have h3 : view m 71 (g.eval m fun _ => j) = view m 71 j := h3
  have h4 : view m 72 (g.eval m fun _ => j) = _ := h4
  have hc := count H _ (Nat.lt_trans h5.1 hg) h5.2
  simp only [Exp.eval, peek_eval, fA, Layout.j] at hc
  exact ⟨by rw [binders_step H hg h2, h3, h4], h3 ▸ hc⟩

theorem small_text {p : Nat} {v : Exp} (hj : j < N) (h : (small p v).holds m fun _ => j) :
    text (itemsOf m) (itemsOf m p j) = digits (v.eval m fun _ => j) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 : view m 71 (view m (60 + p) j) = _ := h3
  have := number_text H _ (Nat.lt_trans h1 hj) h2
  simp only [Exp.eval, peek_eval, it, item, Layout.j, h3] at this
  exact this

theorem tok_text {p t : Nat} {s : String} {c : Cnd} (hj : j < N) (h : Is m j c) (hp : p < 10)
    (h1 : (tok p t).holds m fun _ => j) (ht : tokens[t]? = some s) :
    text (itemsOf m) (itemsOf m p j) = s.toList.map byte :=
  token H (Nat.lt_trans (h.below p hp) hj) h1 ht

theorem typed_ok (O : Owns bs m U) {e b : Exp} (hj : j < N) (h : (typed e b).holds m fun _ => j) {t : Tree}
    (ht : T bs m (e.eval m fun _ => j) t) : t = (tyAt m (b.eval m fun _ => j)).enc ∧ ∀ c ∈ t.uses, U c := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h3 : view m 71 (view m 74 j) = _ := h3
  have h4 : view m 72 (view m 74 j) = _ := h4
  have := spells_ty H O _ (Nat.lt_trans h1 hj) h2 t (h3 ▸ ht)
  exact h4 ▸ this

theorem term_ok (O : Owns bs m U) : ∀ j, j < N → view m 70 j = 9 → ∀ t, T bs m (view m 72 j) t →
    Rep U (binders m (view m 71 j)) (tyAt m (view m 73 j)) t (text (itemsOf m) j) (view m 75 j) := by
  refine ind fun j ih hj hk t ht => ?_
  have h := (H j hj).is (k := 9) (c := term) hk (by simp [rules])
  have part {p : Nat} {g e : Exp} (h : (sub p g e).holds m fun _ => j) {t : Tree}
      (ht : T bs m (e.eval m fun _ => j) t) : Rep U (binders m (g.eval m fun _ => j))
        (tyAt m ((fC (it p)).eval m fun _ => j)) t (text (itemsOf m) (itemsOf m p j)) (view m 75 (itemsOf m p j)) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have h3 : view m 71 (view m (60 + p) j) = _ := h3
    have h4 : view m 72 (view m (60 + p) j) = _ := h4
    exact h3 ▸ ih _ h1 (Nat.lt_trans h1 hj) h2 t (h4 ▸ ht)
  have operg {p : Nat} {g e : Exp} (h : (operand p g e).holds m fun _ => j) {t : Tree}
      (ht : T bs m (e.eval m fun _ => j) t) : (∃ s : Tm Op (binders m (g.eval m fun _ => j)).types
        (tyAt m ((fC (it p)).eval m fun _ => j)), s.expand.enc (binders m (g.eval m fun _ => j)).raw = t ∧
        text (itemsOf m) (itemsOf m p j) = sp (s.words true)) ∧ ∀ c ∈ t.uses, U c :=
    have ⟨⟨s, h1, h2, _⟩, u⟩ := part h.1 ht
    ⟨⟨s, h1, h2 h.2⟩, u⟩
  have oper {p : Nat} {e : Exp} (h : (operand p (fA Layout.j) e).holds m fun _ => j) {t : Tree}
      (ht : T bs m (e.eval m fun _ => j) t) : (∃ s : Tm Op (binders m (view m 71 j)).types
        (tyAt m ((fC (it p)).eval m fun _ => j)), s.expand.enc (binders m (view m 71 j)).raw = t ∧
        text (itemsOf m) (itemsOf m p j) = sp (s.words true)) ∧ ∀ c ∈ t.uses, U c := operg h ht
  have wrd {p : Nat} (h : (before (it p) 12).holds m fun _ => j) :
      (∀ t, T bs m (view m 71 (itemsOf m p j)) t → t = wordTree (view m 72 (itemsOf m p j)) ∧ ∀ c ∈ t.uses, U c) ∧
      ∃ w, words[view m 72 (itemsOf m p j)]? = some w ∧
        text (itemsOf m) (itemsOf m p j) = w.1.toList.map byte := word_ok H O _ (Nat.lt_trans h.1 hj) h.2
  have eqn {q : Nat} {ty : Exp → Cnd} {l : List (Option Char)} {w : Word}
      (h0 : (equation q ty l).holds m fun _ => j) (hl : l.length ≤ 10) (hc : low l)
      (hp : pieces (itemsOf m) j 0 l = sp ([word "("]) ++ text (itemsOf m) (itemsOf m 2 j) ++ sp ([w]) ++
        text (itemsOf m) (itemsOf m q j) ++ sp ([word ")"]))
      (hw : ∀ e : Exp, (ty e).holds m (fun _ => j) → (tyAt m (e.eval m fun _ => j)).equals = w) :
      Rep U (binders m (view m 71 j)) (tyAt m (view m 73 j)) t (text (itemsOf m) j) 0 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h0
    obtain ⟨f, y, rfl, hf, hy⟩ := app_inv h1 ht
    obtain ⟨f, x, rfl, hf, hx⟩ := app_inv h2 hf
    obtain ⟨f, A, rfl, hf, hA⟩ := app_inv h3 hf
    obtain ⟨rfl, hu⟩ := own_inv O h4 rfl hf
    obtain ⟨rfl, u⟩ := typed_ok H O hj h6 hA
    have hw := hw _ h5
    obtain ⟨⟨s, rfl, w1⟩, u1⟩ := oper h7 hx
    have r := oper h8 hy
    rw [show Exp.eval m _ (fC (it q)) = _ from h9] at r
    obtain ⟨⟨s', rfl, w2⟩, u2⟩ := r
    rw [show tyAt m (view m 73 j) = _ from isProp_ty h10]
    refine .plain (.eq s s') rfl rfl rfl ?_ (by simpa [Tree.uses, or_imp, forall_and, and_assoc] using ⟨hu, u, u1, u2⟩)
    rw [h.text h11 hl hc, hp, w1, w2]
    simp only [Tm.words, hw, sp_cons, sp_append, sp_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  have infx {lo hi : Nat} {x c : Exp → Cnd} {a b : Ty} (h0 : (infix_ lo hi x c).holds m fun _ => j)
      (hx : ∀ e : Exp, (x e).holds m (fun _ => j) → tyAt m (e.eval m fun _ => j) = a)
      (hc : ∀ e : Exp, (c e).holds m (fun _ => j) → tyAt m (e.eval m fun _ => j) = b)
      (hw : ∀ {i}, ¬ i < lo → i < hi → ∃ o : Op (.fn a (.fn a b)), wordTree i = o.core.enc (Γ := []) id ∧
        ∀ w, words[i]? = some w → w.1.toList = o.word ++ [' ']) :
      Rep U (binders m (view m 71 j)) (tyAt m (view m 73 j)) t (text (itemsOf m) j) 0 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h0
    obtain ⟨f, y, rfl, hf, hy⟩ := app_inv h1 ht
    obtain ⟨f, x, rfl, hf, hx'⟩ := app_inv h2 hf
    obtain ⟨g1, v, g2, g3⟩ := wrd h3
    have h4 : view m 71 (itemsOf m 3 j) = _ := h4
    obtain ⟨rfl, hu⟩ := g1 f (h4 ▸ hf)
    obtain ⟨o, o1, o2⟩ := hw h5 h6
    have r1 := oper h7 hx'
    have r2 := oper h8 hy
    rw [hx _ h9] at r1
    rw [hx _ h10] at r2
    obtain ⟨⟨s, rfl, w1⟩, u1⟩ := r1
    obtain ⟨⟨s', rfl, w2⟩, u2⟩ := r2
    rw [show tyAt m (view m 73 j) = _ from hc _ h11]
    have o1 : wordTree (view m 72 (itemsOf m 3 j)) = _ := o1
    refine .plain (.bin o s s') (by rw [Tm.expand, Tm.enc, Tm.enc, Op.core_enc, o1]) rfl rfl ?_
      (by simpa [Tree.uses, or_imp, forall_and, and_assoc] using ⟨hu, u1, u2⟩)
    rw [h.text h12]
    simp only [pieces, Nat.zero_add, Nat.reduceAdd]
    rw [g3, w1, w2, o2 v g2]
    simp [Tm.words, sp_cons, sp_append, sp_nil, word]
  rcases h.holds with ⟨hE, h0⟩ | ⟨hE, h0⟩ | ⟨hE, h1, h2, h3, h4⟩ | ⟨hE, ⟨h1, h2⟩, h3, h4, h5, h6⟩
  · rw [show view m 75 j = 0 from hE]
    obtain ⟨c, hc, h0⟩ := any_holds h0
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- variable
      obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6, h7, h8⟩ := h0
      have v := variable_ok H _ (Nat.lt_trans h2 hj) h3
      have w := small_text H hj h7
      simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, fC, fD, Layout.j] at h1 h4 h5 h6 w v
      rw [h4, h6] at v
      obtain ⟨v, h9, h10⟩ := v
      cases bvar_inv h1 ht
      rw [h.text h8]
      exact .plain (.var v) (by rw [Tm.expand, Tm.enc, h9, h5]) rfl rfl
        (by simp [pieces, w, ← h10, Tm.words, sp_cons, sp_nil, varWord_bytes]) (by simp [Tree.uses])
    · obtain ⟨h1, h2, h3⟩ := h0
      obtain ⟨rfl, hu⟩ := own_inv O h1 rfl ht
      rw [h.text h3, show tyAt m (view m 73 j) = _ from isProp_ty h2]
      exact .plain .false rfl rfl rfl (by simp [pieces, Tm.words, sp, spaced, word]) (by simpa [Tree.uses] using hu)
    · -- successor
      obtain ⟨h1, h2, h3, hE', h4, h5, h6⟩ := h0
      obtain ⟨f, a, rfl, hf, ha⟩ := app_inv h1 ht
      obtain ⟨rfl, hu⟩ := own_inv O h2 rfl hf
      have r : Rep U (binders m (view m 71 j)) _ _ _ _ := part h3 ha
      rw [isNat_ty h4, show view m 75 (itemsOf m 7 j) = 0 from hE'] at r
      obtain ⟨⟨s, rfl, w, -, -, hn⟩, u⟩ := r
      have hn := hn (by decide)
      rw [h.text h6, show tyAt m (view m 73 j) = _ from isNat_ty h5]
      exact .plain (.succ s) rfl (by simp only [Tm.words, hn]) (by simp [Tm.numeral, hn])
        (by simp [pieces, w, hn, Tm.words, sp_cons, sp_append, sp_nil, word])
        (by simpa [Tree.uses, or_imp, forall_and] using ⟨hu, u⟩)
    · -- application
      obtain ⟨h1, h2, h3, h4, h5⟩ := h0
      obtain ⟨f, a, rfl, hf, ha⟩ := app_inv h1 ht
      have r := oper h2 hf
      rw [isFn_ty H hj h4] at r
      obtain ⟨⟨s, rfl, w⟩, u⟩ := r
      obtain ⟨⟨s', rfl, w'⟩, u'⟩ := oper h3 ha
      rw [h.text h5]
      exact .plain (.app s s') rfl rfl rfl
        (by simp [pieces, w, w', Tm.words, sp_cons, sp_append, sp_nil, word]; rfl)
        (by simpa [Tree.uses, or_imp, forall_and] using ⟨u, u'⟩)
    · -- implication
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
      obtain ⟨A, b, rfl, hA, hb⟩ := pi_inv h1 ht
      have r := oper h2 hA
      rw [isProp_ty h5] at r
      obtain ⟨⟨s, rfl, w⟩, u⟩ := r
      have r := operg h4 hb
      rw [(under_ok H hj h3).1, ite_eq_left (show ((n 0).eval m fun _ => j) = 0 from rfl), isProp_ty h6] at r
      obtain ⟨⟨s', rfl, w'⟩, u'⟩ := r
      rw [h.text h8, show tyAt m (view m 73 j) = _ from isProp_ty h7]
      exact .plain (.imp s s') rfl rfl rfl
        (by simp [pieces, w, w', Tm.words, sp_cons, sp_append, sp_nil, word]; rfl)
        (by simpa [Tree.uses, or_imp, forall_and] using ⟨u, u'⟩)
    · -- negation
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h0
      obtain ⟨A, b, rfl, hA, hb⟩ := pi_inv h1 ht
      obtain ⟨rfl, hu⟩ := own_inv O h3 rfl hb
      have r := oper h2 hA
      rw [isProp_ty h4] at r
      obtain ⟨⟨s, rfl, w⟩, u⟩ := r
      rw [h.text h6, show tyAt m (view m 73 j) = _ from isProp_ty h5]
      exact .plain (.not s) rfl rfl rfl (by simp [pieces, w, Tm.words, sp_cons, word])
        (by simpa [Tree.uses, or_imp, forall_and] using ⟨u, hu⟩)
    · refine eqn (w := word "=") h0 (by decide) (by decide) (by simp [pieces, sp, spaced, word]) fun e he => ?_
      rcases he with he | he
      · rw [isNat_ty he]; rfl
      · rw [isArrow_ty H hj he]; rfl
    · exact eqn (w := word "<->") h0 (by decide) (by decide) (by simp [pieces, sp, spaced, word]) fun e he => by
        rw [isProp_ty he]; rfl
    · exact infx h0 (fun _ => isNat_ty) (fun _ => isNat_ty) fun _ => word_two
    · exact infx h0 (fun _ => isNat_ty) (fun _ => isProp_ty) word_rel
    · exact infx h0 (fun _ => isProp_ty) (fun _ => isProp_ty) word_prop
    · -- prime
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
      obtain ⟨f, a, rfl, hf, ha⟩ := app_inv h1 ht
      obtain ⟨g1, v, g2, g3⟩ := wrd h2
      have h3 : view m 71 (itemsOf m 0 j) = _ := h3
      have h4 : view m 72 (itemsOf m 0 j) = 10 := h4
      obtain ⟨rfl, hu⟩ := g1 f (h3 ▸ hf)
      rw [h4] at g2 hu ⊢
      cases g2
      have r := oper h5 ha
      rw [isNat_ty h6] at r
      obtain ⟨⟨s, rfl, w⟩, u⟩ := r
      rw [show tyAt m (view m 73 j) = _ from isProp_ty h7]
      refine .plain (.un .prime s) (by rw [Tm.expand, Tm.enc, Op.core_enc]; rfl) rfl rfl ?_
        (by simpa [Tree.uses, or_imp, forall_and] using ⟨hu, u⟩)
      rw [h.text h8]
      simp [pieces, g3, w, Tm.words, Op.word, sp_cons, word]
    · -- recursion
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, k0, k4, h17⟩ := h0
      obtain ⟨f, k, rfl, hf, hk⟩ := app_inv h1 ht
      obtain ⟨f, s, rfl, hf, hs⟩ := app_inv h2 hf
      obtain ⟨f, o, rfl, hf, ho⟩ := app_inv h3 hf
      obtain ⟨f, M, rfl, hf, hM⟩ := app_inv h4 hf
      obtain ⟨rfl, hu⟩ := own_inv O h5 rfl hf
      obtain ⟨A, b, rfl, hA, hb⟩ := lam_inv h6 hM
      obtain ⟨rfl, hu'⟩ := own_inv O h7 rfl hA
      obtain ⟨rfl, u⟩ := typed_ok H O hj h8 hb
      have r1 := oper h9 ho
      rw [show Exp.eval m _ (fC (it 1)) = _ from h10] at r1
      have r2 := oper h11 hs
      rw [isArrow_ty H hj h12, isNat_ty h13, isFn_ty H hj h14] at r2
      have r3 := oper h15 hk
      rw [isNat_ty h16] at r3
      obtain ⟨⟨s1, rfl, w1⟩, u1⟩ := r1
      obtain ⟨⟨s2, rfl, w2⟩, u2⟩ := r2
      obtain ⟨⟨s3, rfl, w3⟩, u3⟩ := r3
      rw [h.text h17]
      refine .plain (.natRec s1 s2 s3) rfl rfl rfl ?_
        (by simpa [Tree.uses, or_imp, forall_and, and_assoc] using ⟨hu, hu', u, u1, u2, u3⟩)
      simp only [pieces, tok_text H hj h (by decide) k0 rfl, tok_text H hj h (by decide) k4 rfl, w1, w2, w3]
      simp [Tm.words, sp_cons, sp_append, sp_nil, word]
      rfl
  · -- binders
    rw [show view m 75 j = 1 from hE]
    have bnd {t' u : Nat} {A b : Exp} (h0 : (binder t' u A b).holds m fun _ => j) {tA tb : Tree}
        (hA : T bs m (A.eval m fun _ => j) tA) (hb : T bs m (b.eval m fun _ => j) tb) :
        let a := tyAt m (view m (60 + 3) j)
        let Δ := binders m (view m 71 j)
        tA = a.enc ∧ (∀ c ∈ tA.uses, U c) ∧ (∀ c ∈ tb.uses, U c) ∧
        ∃ s : Tm Op (a :: Δ.types) (tyAt m ((fC (it 5)).eval m fun _ => j)),
          s.expand.enc (underBinder Δ.raw) = tb ∧ ∀ x y : String, tokens[t']? = some x → tokens[u]? = some y →
          text (itemsOf m) j = x.toList.map byte ++ (digits Δ.types.length ++ (" : ".toList.map byte ++
            (sp a.words ++ (y.toList.map byte ++ sp (s.words Bool.false))))) := by
      obtain ⟨⟨h2, h3⟩, h4, h5, h6, h7, h9, k0, k2, k4, h10⟩ := h0
      obtain ⟨rfl, u1⟩ := typed_ok H O hj h4 hA
      obtain ⟨g1, g2⟩ := under_ok H hj h5
      obtain ⟨⟨s, h8, -, w', -⟩, u2⟩ := part h7.1 hb
      have w := w' h7.2
      clear w'
      revert s
      rw [g1, ite_eq_right (show ¬ ((it 3).eval m fun _ => j) = 0 from h6)]
      intro s h8 w
      refine ⟨rfl, u1, u2, s, h8, fun x y hx hy => ?_⟩
      have w1 := small_text H hj h9
      have w3 := type_text H _ (Nat.lt_trans h2 hj) h3
      simp only [Exp.eval, peek_eval, fA, fC, it, item, Layout.j] at w1 w3
      rw [g2] at w1
      rw [h.text h10]
      simp only [pieces, tok_text H hj h (by decide) k0 hx, tok_text H hj h (by decide) k2 rfl,
        tok_text H hj h (by decide) k4 hy, w, w1, w3, List.append_nil]
      rfl
    have fin {t : Tree} (s : Tm Op (binders m (view m 71 j)).types (tyAt m (view m 73 j)))
        (h1 : s.expand.enc (binders m (view m 71 j)).raw = t) (h2 : text (itemsOf m) j = sp (s.words Bool.false))
        (h3 : s.words true = word "(" :: (s.words Bool.false ++ [word ")"])) (h4 : s.numeral = none)
        (h5 : ∀ c ∈ t.uses, U c) : Rep U (binders m (view m 71 j)) (tyAt m (view m 73 j)) t (text (itemsOf m) j) 1 :=
      ⟨⟨s, h1, fun h => absurd rfl h, fun _ => h2, fun _ => h3, fun _ => h4⟩, h5⟩
    obtain ⟨c, hc, h0⟩ := any_holds h0
    simp only [binders_, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := h0
      obtain ⟨A, b, rfl, hA, hb⟩ := lam_inv h1 ht
      obtain ⟨rfl, u, u', s, rfl, w⟩ := bnd h2 hA hb
      rw [show tyAt m (view m 73 j) = _ from isFn_ty H hj h3] at fin ⊢
      refine fin (.lam s) rfl ?_ rfl rfl (by simpa [Tree.uses, or_imp, forall_and] using ⟨u, u'⟩)
      rw [w _ _ rfl rfl]
      simp [Tm.words, bracket, sp_cons, sp_append, varWord_bytes, word]
      rfl
    · obtain ⟨h1, h2, h3, h4⟩ := h0
      obtain ⟨A, b, rfl, hA, hb⟩ := pi_inv h1 ht
      obtain ⟨rfl, u, u', r⟩ := bnd h2 hA hb
      rw [isProp_ty h3] at r
      obtain ⟨s, rfl, w⟩ := r
      rw [show tyAt m (view m 73 j) = _ from isProp_ty h4] at fin ⊢
      refine fin (.all _ s) rfl ?_ rfl rfl (by simpa [Tree.uses, or_imp, forall_and] using ⟨u, u'⟩)
      rw [w _ _ rfl rfl]
      simp [Tm.words, bracket, sp_cons, sp_append, varWord_bytes, word]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
      obtain ⟨f, a, rfl, hf, ha⟩ := pi_inv h1 ht
      obtain ⟨rfl, hu⟩ := own_inv O h2 rfl ha
      obtain ⟨A, f, rfl, hA, hf⟩ := pi_inv h3 hf
      obtain ⟨p, f, rfl, hp, hf⟩ := pi_inv h4 hf
      obtain ⟨rfl, -⟩ := own_inv O h5 rfl hf
      obtain ⟨rfl, u, u', r⟩ := bnd h6 hA hp
      rw [isProp_ty h7] at r
      obtain ⟨s, rfl, w⟩ := r
      rw [show tyAt m (view m 73 j) = _ from isProp_ty h8] at fin ⊢
      refine fin (.ex _ s) rfl ?_ rfl rfl (by simpa [Tree.uses, or_imp, forall_and, and_assoc] using ⟨u, u', hu⟩)
      rw [w _ _ rfl rfl]
      simp [Tm.words, bracket, sp_cons, sp_append, varWord_bytes, word]
  · -- brackets
    rw [show view m 75 j = 2 from hE]
    have r : Rep U (binders m (view m 71 j)) (tyAt m (view m 73 (itemsOf m 2 j))) _ _ _ := part h1 ht
    obtain ⟨⟨s, r1, -, r2, r3, r4⟩, u⟩ := r
    have h2 : view m 75 (itemsOf m 2 j) = 1 := h2
    rw [h2] at r2 r3 r4
    have h3 : view m 73 j = view m 73 (itemsOf m 2 j) := h3
    rw [h3, h.text h4]
    refine ⟨⟨s, r1, fun _ => ?_, fun h => absurd rfl h, nofun, fun _ => r4 (by decide)⟩, u⟩
    rw [r3 rfl]
    simp [pieces, r2 (by decide), sp_cons, sp_append, sp_nil, word]
  · -- numerals
    rw [show view m 75 j = 3 from hE]
    have h3 : view m 71 (view m 74 j) = _ := h3
    obtain ⟨⟨s, r1, r2, r3⟩, u⟩ := numeral_ok H O (binders m (view m 71 j)).types _ (Nat.lt_trans h1 hj) h2 t (h3 ▸ ht)
    have w := small_text H hj h5
    have w : text (itemsOf m) (itemsOf m 0 j) = digits (view m 72 (view m 74 j)) := w
    rw [h.text h6, show tyAt m (view m 73 j) = _ from isNat_ty h4]
    have w' : ∀ i, pieces (itemsOf m) j 0 ([none, some ' ']) = sp (s.words i) := fun i => by
      rw [r3]; simp [pieces, w, sp_cons, sp_nil, digits]; rfl
    exact ⟨⟨s, r1 _, fun _ => w' _, fun _ => w' _, nofun, nofun⟩, u⟩

end Soulgem.Layout
