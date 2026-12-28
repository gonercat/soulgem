module

public import Soulgem.Rules.OwnFacts
public import Soulgem.Theory.Typing.Literals

/-! Declared constants, their types and their values, over the rules within a budget. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

/-! ### The constants of a term -/

section
variable {P : Name → Prop}

theorem uses_nat {n : Nat} {lv : Lean.Name → Level} {v : Nat × Tree → Term} {d : Nat} : ∀ {k : Nat}, litNat P (.nat k) → Uses P (tr n lv v d (natTree k))
  | 0, h => h
  | k + 1, h => ⟨h.2, uses_nat (by cases k with | zero => exact h.1 | succ => exact h)⟩

theorem uses_list {α : Type} {n : Nat} {lv : Lean.Name → Level} {v : Nat × Tree → Term} {d : Nat} {T c : Lean.Name} {k : α → Nat} : ∀ {l : List α},
    (LeanRules.Literal.list (.const T []) (l.map fun a => .app (.const c []) (.lit (.nat (k a))))).All (Used P (litNat P)) →
      Uses P (tr n lv v d (Tree.list (.const T []) (l.map fun a => .app (.const c []) (natTree (k a)))))
  | [], h => h
  | _ :: _, ⟨⟨⟨h, h1⟩, h2, h3⟩, h4⟩ => ⟨⟨⟨h, h1⟩, h2, uses_nat h3⟩, uses_list h4⟩

variable {Φ : Table} {n : Nat} {lv : Lean.Name → Level} {v : Nat × Tree → Term}

theorem uses_tree_of {t : Tree} : ∀ {d : Nat}, (∀ l ∈ t.lits, Uses P (.lit l.term) → ∀ c ∈ (Tree.lit l).consts Φ, ∃ a, P a ∧ Φ.home a = c) → t.atoms = ∅ →
    Uses P (tr n lv v d t) → ∀ c ∈ t.consts Φ, ∃ a, P a ∧ Φ.home a = c := by
  induction t with
  | atom k A => intro d _ h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar | sort => exact fun _ _ _ _ h => h.elim
  | const c ls => intro d _ _ h c' hc; exact ⟨c, h, hc.symm⟩
  | app a b i1 i2 =>
    intro d hl h ⟨u, u'⟩ c hc
    have h := Set.union_empty_iff.1 h; exact hc.elim (i1 (fun l h => hl l (.inl h)) h.1 u c) (i2 (fun l h => hl l (.inr h)) h.2 u' c)
  | lam a b i1 i2 =>
    intro d hl h ⟨u, u'⟩ c hc
    have h := Set.union_empty_iff.1 h; exact hc.elim (i1 (fun l h => hl l (.inl h)) h.1 u c) (i2 (fun l h => hl l (.inr h)) h.2 u' c)
  | pi a b i1 i2 =>
    intro d hl h ⟨u, u'⟩ c hc
    have h := Set.union_empty_iff.1 h; exact hc.elim (i1 (fun l h => hl l (.inl h)) h.1 u c) (i2 (fun l h => hl l (.inr h)) h.2 u' c)
  | letE A e b i1 i2 i3 =>
    intro d hl h ⟨u, u', u''⟩ c hc
    have h := Set.union_empty_iff.1 h; have h1 := Set.union_empty_iff.1 h.1
    rcases hc with (hc | hc) | hc
    · exact i1 (fun l h => hl l (.inl (.inl h))) h1.1 u c hc
    · exact i2 (fun l h => hl l (.inl (.inr h))) h1.2 u' c hc
    · exact i3 (fun l h => hl l (.inr h)) h.2 u'' c hc
  | proj S i e i1 =>
    intro d hl h ⟨u, u'⟩ c hc; exact hc.elim (fun hc => ⟨S, u, hc.symm⟩) (i1 hl h u' c)
  | lit l => exact fun hl _ hu => hl l rfl hu

/-- The constants of a tree are those of its term. -/
theorem uses_tree {t : Tree} {d : Nat} (h : t.atoms = ∅) (hu : Uses P (tr n lv v d t)) : ∀ c ∈ t.consts Φ, ∃ a, P a ∧ Φ.home a = c := by
  refine uses_tree_of (t := t) (d := d) (fun l _ hu => ?_) h hu
  have u : Uses P (tr n lv v 0 (Φ.expand l)) := by
    cases l with
    | nat k => exact uses_nat hu
    | bytes bs => exact ⟨hu.1, hu.2.1, uses_list hu.2.2⟩
    | str s => exact ⟨hu.1, uses_list hu.2⟩
  have hl := (Φ.plain_expand l).2.1
  rw [lit_consts Φ l hl]
  exact uses_tree_of (fun l' h' => by rw [hl] at h'; exact h'.elim) (Φ.plain_expand l).2.2 u
end

/-! ### Declared constants -/

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env} {M n : Nat}

/-- A constant of `V` whose height fits the budget. -/
def Has (H : Lean.Name → Nat) (V : LeanRules.Env) (M : Nat) (a : Name) : Prop := ∃ k ∈ V.consts, k.name = a ∧ H a + 2 ≤ M

/-- A typed term uses constants whose heights fit the budget. -/
theorem uses_of {Γ : Ctx} {e A : Term} (h : J (TE.sg H M V) n Γ e e A) : Uses (Has H V M) e :=
  (h.all (Q := Used (Has H V M) (litUses (Has H V M))) { sort := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩, const := fun h _ _ _ _ hf => ⟨⟨_, h, rfl, hf.1⟩, _, h, rfl, hf.1⟩, imax := fun _ _ => trivial, equiv := fun _ _ _ => trivial, proj := id, lit := uses_expand }).1
end

section
variable {Φ : Table} {c : Name} {d : RawDecl} {ps : List Name} {A : Tree}

theorem bare (h : Φ.Proper) (hd : Φ.decl c = some d) : ∀ t ∈ d.trees, t.atoms = ∅ := h.atoms _ (Φ.mem_of_decl hd)

theorem typeOf_decl (h : (Φ.typeOf c).isSome) : ∃ d, Φ.decl (Φ.home c) = some d := by
  unfold Table.typeOf at h
  split at h <;> first | exact ⟨_, ‹_›⟩ | cases h

/-- The type of a constant is a tree of its declaration, or that of `Quot` and its operations. -/
theorem typeOf_trees (h : Φ.typeOf c = some (ps, A)) (hd : Φ.decl (Φ.home c) = some d) : A ∈ d.trees ∨ d = .quot ∧ quotType Φ.version c = some (ps, A) := by
  unfold Table.typeOf at h
  rw [hd] at h
  cases d with
  | block b =>
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact .inl (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hx)))
  | quot => exact .inr ⟨rfl, h⟩
  | _ => cases h; exact .inl (.head _)

theorem trees_consts : ∀ t ∈ d.trees, t.consts Φ ⊆ d.consts Φ := by
  intro t ht c hc
  cases d with
  | block b => exact ⟨t, ht, hc⟩
  | quot => cases ht
  | «def» ps A v =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl hc
    · cases List.mem_singleton.1 ht; exact .inr hc
  | _ => cases List.mem_singleton.1 ht; exact hc

theorem quotType_plain {v : Version} (h : quotType v c = some (ps, A)) (hq : ∀ a ∈ quotNames, Φ.home a = Φ.home c) :
    A.atoms = ∅ ∧ A.consts Φ ⊆ {Φ.home `Eq, Φ.home c} := by
  simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq
  unfold quotType at h
  dsimp only at h
  split at h
  · cases h; simp [Tree.atoms, Tree.consts]
  split at h
  · cases h; simp [Tree.atoms, Tree.consts, hq]
  split at h
  · cases h; simp [Tree.atoms, Tree.consts, hq]
  split at h
  · cases h; simp [Tree.atoms, Tree.consts, hq]
  · cases h

theorem typeOf_plain (hA : Φ.Proper) (h : Φ.typeOf c = some (ps, A)) (hd : Φ.decl (Φ.home c) = some d) : A.atoms = ∅ ∧ A.consts Φ ⊆ d.consts Φ ∪ {Φ.home c} := by
  rcases typeOf_trees h hd with h1 | ⟨rfl, h1⟩
  · exact ⟨bare hA hd _ h1, fun c hc => .inl (trees_consts _ h1 hc)⟩
  · have hc : c ∈ quotNames := by
      unfold quotType at h1; dsimp only at h1
      simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false]
      split at h1; · exact .inl ‹_›
      split at h1; · exact .inr (.inl ‹_›)
      split at h1; · exact .inr (.inr (.inl ‹_›))
      split at h1; · exact .inr (.inr (.inr ‹_›))
      cases h1
    exact quotType_plain h1 fun a ha => Φ.home_of_declares hd (c := a) ha
end

section
variable {Φ : Table} {H : Heights} {w : World (own Φ H)} {c : Name} {ps : List Name} {A : Tree} {ls : List RawLevel}

theorem declares_has (h : Has H w.at_.V w.at_.M c) : (own Φ H).Declared w.at_ (Φ.home c) :=
  have ⟨k, h1, e, h2⟩ := h; ⟨k, h1, by rw [e], by rw [e]; exact h2⟩

theorem has_declared (h : (own Φ H).Declared w.at_ (Φ.home c)) (ht : (Φ.typeOf c).isSome) : Has H w.at_.V w.at_.M c :=
  have ⟨k, h1, e, h2⟩ := h
  have ⟨k', h3, e'⟩ := w.at_.file.whole k h1 c e.symm ht
  ⟨k', h3, e', by rw [w.at_.file.height e.symm]; exact h2⟩

theorem own_decl (w : World (own Φ H)) (c : Name) (h : (own Φ H).Declared w.at_ c) : (Φ.decl c).isSome := by
  obtain ⟨k, h1, rfl, -⟩ := h
  obtain ⟨_, _, h2, -⟩ := w.at_.file.const k h1
  obtain ⟨d, hd⟩ := typeOf_decl (by rw [h2]; rfl)
  rw [hd]; rfl

theorem own_uses (w : World (own Φ H)) (c : Name) (d : RawDecl) (h : (own Φ H).Declared w.at_ c) (hd : Φ.decl c = some d) : w.Declares (d.consts Φ) := fun a ha => by
  obtain ⟨k, h1, rfl, h2⟩ := h
  obtain ⟨k', h3, e, h4⟩ := w.at_.file.uses k h1 d hd a ha
  exact ⟨k', h3, e, by omega⟩

theorem own_declared (w : World (own Φ H)) (t : Tree) (ha : t.atoms = ∅) (h : w.IsTyped t) : w.Declares (t.consts Φ) := fun c hc => by
  obtain ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
  obtain ⟨a, h1, rfl⟩ := uses_tree ha (uses_of h) c hc
  exact declares_has h1

/-- A typed constant, as the rules have it. -/
theorem const_of {us : List Level} {T : Term} (h : J w.at_.E w.at_.n w.at_.Γ (.const c us) (.const c us) T) : ∃ k ∈ w.at_.V.consts, k.name = c ∧ LvOK w.at_.E w.at_.n k us := by
  cases h.gen w.at_.ready w.at_.ctx with
  | const hc e h1 h2 h3 _ => exact ⟨_, hc, e, h1, h2, h3⟩

theorem const_typed (h : w.IsTyped (.const c ls)) : ∃ k ∈ w.at_.V.consts, k.name = c ∧ LvOK w.at_.E w.at_.n k (ls.map (lev w.at_.lv)) :=
  have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h; const_of (us := ls.map (lev w.at_.lv)) h

theorem own_levels (w : World (own Φ H)) (c : Name) (ps : List Name) (A : Tree) (ls : List RawLevel) (ht : Φ.typeOf c = some (ps, A)) (h : w.Good (.const c ls)) : ls.length = ps.length := by
  obtain ⟨k, h1, e, l⟩ := const_typed h.2
  obtain ⟨_, _, h2, h3, -⟩ := w.at_.file.const k h1
  rw [e, ht] at h2; cases h2
  simpa using l.len.trans h3

theorem own_const (hA : Φ.Proper) : ConstLaw (own Φ H) := fun c ps A ls ht => by
  obtain ⟨d, hd⟩ := typeOf_decl (Φ := Φ) (c := c) (by rw [ht]; rfl)
  have hp := typeOf_plain hA ht hd
  refine ⟨⟨by rw [Tree.atoms_instL_eq, hp.1]; exact fun _ h => h.elim, fun w h a ha => ?_⟩, fun w hs he => ?_⟩
  · rw [Tree.consts_instL_eq] at ha
    have h0 := h _ rfl
    rcases hp.2 ha with ha | rfl
    · exact own_uses w _ d h0 hd a ha
    · exact h0
  · obtain ⟨k, h1, e, l⟩ := const_typed (.inl he)
    obtain ⟨_, _, h2, h3, h4⟩ := w.at_.file.const k h1
    rw [e, ht] at h2; cases h2
    have R := w.at_.ready
    have hl : ls.length = ps.length := by simpa using l.len.trans h3
    obtain ⟨-, T, h5⟩ := h4.at_ (Γ := w.at_.Γ) (v := w.at_.val) R (Inj.ready w.at_.steps w.at_.typed) hl w.at_.lvs l.fit
    have hc : J w.at_.E w.at_.n w.at_.Γ _ _ _ := J.cst R.typed.sig h1 (R.typed.const _ h1) l.len l.sc l.fit
    obtain ⟨_, t0⟩ := R.typed.const _ h1
    have t1 : J w.at_.E w.at_.n w.at_.Γ (k.type.instL (ls.map (lev w.at_.lv))) (k.type.instL (ls.map (lev w.at_.lv))) _ :=
      (J.lv (n := w.at_.n) R.cl R.typed.sig.lev l.len l.sc l.sc .rfl l.fit (Γ := []) trivial t0).anywhere R.cl
    have h6 := at_type' R w.at_.ctx h5 t1
    subst e
    exact ⟨hc.conv (.symmS h6), _, self_left R w.at_.ctx h6⟩

/-- A definition unfolds. -/
theorem own_delta (hA : Φ.Proper) (c : Name) (ps : List Name) (A v : Tree) (ls : List RawLevel) (hd : Φ.decl c = some (.def ps A v)) (hl : ls.length = ps.length) :
    Red (own Φ H) (.const c ls) (v.instL ps ls) := by
  have eh : Φ.home c = c := Φ.home_eq hd rfl
  refine ⟨⟨by rw [Tree.atoms_instL_eq, bare hA hd v (.tail _ (.head _))]; exact fun _ h => h.elim, fun w h a ha => ?_⟩, fun w _ h => ?_⟩
  · rw [Tree.consts_instL_eq] at ha
    exact own_uses w _ (.def ps A v) (h _ rfl) (by rw [eh]; exact hd) a (.inr ha)
  · obtain ⟨k, h1, rfl, l⟩ := const_typed h
    obtain ⟨T, h2⟩ := w.at_.file.defs k h1 ps A v hd
    have R := w.at_.ready
    let q : LeanRules.Eqn := ⟨ps.length, .const k.name (Level.params ps.length), named ps v⟩
    have hq : q ∈ w.at_.V.eqns := List.mem_flatMap.2 ⟨_, h2, .head _⟩
    have ht := w.at_.typed.eqn q hq
    have hl' : (ls.map (lev w.at_.lv)).length = ps.length := by simpa using hl
    obtain ⟨_, _, _, -, h3⟩ := ht.typed (w.at_.typed.at _).closed
    obtain ⟨U, e, -⟩ := eqn_step R w.at_.ctx hq (k := H k.name + 2) rfl ht (Θ := []) (l := .const k.name (Level.params ps.length)) (r := named ps v) rfl rfl (fun _ _ => Term.noConfusion) hl' l.sc l.fit (as := []) trivial
    have a := tr_below (h3.free (w.at_.typed.at _).closed).1
    have e1 := tr_instL (lv := w.at_.lv) hl (n := w.at_.n) (v := w.at_.val) a h3.levels.1
    refine ⟨U, ?_⟩
    show J _ _ _ (.const k.name (ls.map (lev w.at_.lv))) (tr _ _ _ 0 _) U
    rw [e1]
    have e2 : pushes Term.var ([] : List Term) = Term.var := rfl
    rw [e2, subst_var, subst_var, Term.instL, params_inst hl'] at e
    exact e

theorem quot_of {q c : Name} (hd : Φ.decl q = some .quot) (hc : c ∈ quotNames) {us : List Level} {T : Term} (h : J w.at_.E w.at_.n w.at_.Γ (.const c us) (.const c us) T) : .quot Φ.version.legacy ∈ w.at_.V := by
  obtain ⟨k, h1, rfl, -⟩ := const_of h
  exact w.at_.file.quot k h1 (by rw [Φ.home_of_declares hd (c := k.name) hc]; exact hd)

theorem own_quotLift {q : Name} (hd : Φ.decl q = some .quot) (ls ls' : List RawLevel) (α r β f h α' r' a : Tree) :
    Red (own Φ H) (.apps (.const `Quot.lift ls) [α, r, β, f, h, .apps (.const `Quot.mk ls') [α', r', a]]) (.app f a) := by
  refine ⟨⟨fun x hx => ?_, fun w h c hc => h c ?_⟩, fun w _ t => ?_⟩
  · simp only [Tree.apps, List.foldl, Tree.atoms, Set.mem] at hx ⊢; grind
  · simp only [Tree.apps, List.foldl, Tree.consts, Set.mem] at hc ⊢; grind
  · have R := w.at_.ready
    obtain ⟨T, t⟩ := of_typed R w.at_.ctx t
    have t : J w.at_.E w.at_.n w.at_.Γ (apps (.const `Quot.lift (ls.map (lev w.at_.lv))) [w.tm α, w.tm r, w.tm β, w.tm f, w.tm h, apps (.const `Quot.mk (ls'.map (lev w.at_.lv))) [w.tm α', w.tm r', w.tm a]]) _ T := t
    obtain ⟨_, t0⟩ := apps_head R.cl w.at_.ctx t
    obtain ⟨_, _, -, hm⟩ := J.app_inv R.cl w.at_.ctx (f := apps (.const `Quot.lift _) [_, _, _, _, _]) t
    exact ⟨T, quot_iota w.at_.steps w.at_.typed w.at_.ctx (quot_of hd (by simp [quotNames]) t0) t hm⟩

theorem own_quotInd {q : Name} (hd : Φ.decl q = some .quot) (ls ls' : List RawLevel) (α r β f α' r' a : Tree) :
    Red (own Φ H) (.apps (.const `Quot.ind ls) [α, r, β, f, .apps (.const `Quot.mk ls') [α', r', a]]) (.app f a) := by
  refine ⟨⟨fun x hx => ?_, fun w h c hc => h c ?_⟩, fun w _ t => ?_⟩
  · simp only [Tree.apps, List.foldl, Tree.atoms, Set.mem] at hx ⊢; grind
  · simp only [Tree.apps, List.foldl, Tree.consts, Set.mem] at hc ⊢; grind
  · have R := w.at_.ready
    obtain ⟨T, t⟩ := of_typed R w.at_.ctx t
    have t : J w.at_.E w.at_.n w.at_.Γ (apps (.const `Quot.ind (ls.map (lev w.at_.lv))) [w.tm α, w.tm r, w.tm β, w.tm f, apps (.const `Quot.mk (ls'.map (lev w.at_.lv))) [w.tm α', w.tm r', w.tm a]]) _ T := t
    obtain ⟨_, t0⟩ := apps_head R.cl w.at_.ctx t
    exact ⟨T, quot_ind w.at_.steps w.at_.typed w.at_.ctx (quot_of hd (by simp [quotNames]) t0) t⟩

theorem tm_apps (w : World (own Φ H)) (as : List Tree) : ∀ f : Tree, w.at_.tm (f.apps as) = apps (w.at_.tm f) (as.map w.at_.tm) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)
end

end Soulgem.Rules
