module

public import Soulgem.Theory.Blocks.AtSyn
public import Soulgem.Theory.Blocks.Counted
public import Soulgem.Theory.Blocks.Annot
public import Soulgem.Theory.Blocks.SkelBlock
public import Soulgem.Theory.Blocks.Join
public import Soulgem.Checker.Blocks.BlkMatch
public import Soulgem.Theory.Blocks.TrClosed

/-! What follows from the reading of a placed record, and from the terms of a skeleton compared with a new one. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {ℓ n : Nat}

namespace Tree

theorem reads_foldr {R : Tree} : ∀ {As : List Tree} {i : Nat}, (As.foldr .pi R).reads i →
    (∃ (k : Nat) (A : Tree), As[k]? = some A ∧ A.reads (i + k)) ∨ R.reads (i + As.length)
  | [], _, h => .inr h
  | A :: As, i, .inl h => .inl ⟨0, A, rfl, h⟩
  | A :: As, i, .inr h => by
    rcases reads_foldr h with ⟨k, B, h1, h2⟩ | h1
    · exact .inl ⟨k + 1, B, h1, by rwa [show i + (k + 1) = i + 1 + k by omega]⟩
    · exact .inr (by rwa [List.length_cons, show i + (As.length + 1) = i + 1 + As.length by omega])

theorem reads_under {R : Tree} : ∀ {As : List Tree} {i : Nat}, R.reads (i + As.length) → (As.foldr .pi R).reads i
  | [], _, h => h
  | A :: As, i, h => .inr (reads_under (As := As) (by rwa [show i + 1 + As.length = i + (As.length + 1) by omega]))

theorem Closed.cut {k : Nat} {t f r : Tree} (h : t.Closed) (hc : t.cut k = some (f, r)) {i : Nat} (hi : r.reads i) : i < k := by
  obtain ⟨ds, rfl, rfl, -⟩ := cut_foldr hc
  by_contra h1
  exact h (i - ds.length) (reads_under (by rwa [Nat.sub_add_cancel (by omega)]))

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

section

variable {Ss ps : List Name} {np : Nat} {I : Interp ζ ℓ}

def Val.IsVars (v : Val ζ ℓ n) : Prop := ∀ x e, v x = some e → ∃ i, e = .var i

theorem Val.IsVars.up {v : Val ζ ℓ n} (h : v.IsVars) : v.up.IsVars := fun x e he => by
  obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨i, rfl⟩ := h x a h1
  exact ⟨_, rfl⟩

theorem ownVal_vars (np ns : Nat) : (ownVal np ns : Val ζ ℓ _).IsVars := fun x e h => by
  unfold ownVal at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem closed_spine {r : Fin 0 → Fin n} {i : Fin n} : ∀ {j : Nat} {e : Expr ζ ℓ 0} {xs : Fin j → Expr ζ ℓ n}, e.rename r ≠ (Expr.var i).apps xs
  | 0, e, xs, h => by
    rw [Expr.apps_zero] at h
    cases e <;> simp only [Expr.rename, reduceCtorEq] at h
    rename_i a; exact a.elim0
  | j + 1, e, xs, h => by
    rw [Expr.apps_last] at h
    cases e <;> simp only [Expr.rename, reduceCtorEq] at h
    exact closed_spine (Expr.app.inj h).1

def SpineAt (j : Nat) : Nat → {n : Nat} → Expr ζ ℓ n → Prop
  | 0, n, e => ∃ (i : Fin n) (xs : Fin j → Expr ζ ℓ n), e = (Expr.var i).apps xs
  | k + 1, _, e => ∃ A b, e = .forallE A b ∧ SpineAt j k b

theorem SpineAt.pi {j k n : Nat} (Δ : Ctx ζ ℓ n (n + k)) : ∀ {l : Nat} {e : Expr ζ ℓ (n + k)}, SpineAt j l e → SpineAt j (l + k) (Δ.pi e) := by
  induction Δ using Tele.addInduction with
  | nil => exact fun h => h
  | snoc k Δ A ih =>
    intro l e h
    have := ih (l := l + 1) (e := .forallE A e) ⟨_, _, rfl, h⟩
    rwa [show l + 1 + k = l + (k + 1) by omega] at this

theorem own_spine {v : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)} (hv : v.IsVars) {S : Name} {us : List RawLevel} {d : Nat} (as : List Tree) :
    ∀ {j : Nat} {i : Fin n} {xs : Fin j → Expr ζ ℓ n},
      go I v bv (((Tree.const S us).apps as).own Ss ps np d) = some ((Expr.var i).apps xs) →
      ∃ T as', (Tree.const S us).apps as = (Tree.ownApp T ps np d).apps as' ∧ as'.length = j := by
  have root {t : Tree} {j : Nat} {i : Fin n} {xs : Fin j → Expr ζ ℓ n} {k : Nat} (h1 : t.own Ss ps np d = .atom k (.sort .zero))
      (h : go I v bv (t.own Ss ps np d) = some ((Expr.var i).apps xs)) : j = 0 := by
    rw [h1] at h
    obtain ⟨x, h2⟩ := hv _ _ h
    cases j with
    | zero => rfl
    | succ j => rw [Expr.apps_last] at h2; cases h2
  induction as using List.reverseRecOn with
  | nil =>
    intro j i xs h
    rcases Tree.own_cases (Ss := Ss) (ps := ps) (np := np) (Tree.const S us) d with ⟨k, _, h2, h1⟩ | h1
    · exact ⟨_, [], h2, (root h1 h).symm⟩
    · change go I v bv ((Tree.const S us).own Ss ps np d) = _ at h
      rw [h1] at h
      simp only [Tree.ownStep, go, Option.map_eq_some_iff] at h
      obtain ⟨e, _, h⟩ := h
      rw [wkClosed_eq_rename] at h
      exact absurd h closed_spine
  | append_singleton as a ih =>
    intro j i xs h
    have e : (Tree.const S us).apps (as ++ [a]) = .app ((Tree.const S us).apps as) a := by simp [Tree.apps]
    rw [e] at h ⊢
    rcases Tree.own_cases (Ss := Ss) (ps := ps) (np := np) (.app ((Tree.const S us).apps as) a) d with ⟨k, _, h2, h1⟩ | h1
    · exact ⟨_, [], h2, (root h1 h).symm⟩
    · rw [h1] at h
      simp only [Tree.ownStep, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨f', h2, a', -, h3⟩ := h
      cases j with
      | zero => rw [Expr.apps_zero] at h3; cases h3
      | succ j =>
        rw [Expr.apps_last] at h3
        cases h3
        obtain ⟨T, as', h4, h5⟩ := ih h2
        exact ⟨T, as' ++ [a], by rw [h4]; simp [Tree.apps], by simp [h5]⟩

theorem own_cut {S : Name} {us : List RawLevel} {as : List Tree} {j : Nat} : ∀ {k n : Nat} {d : Nat} {v : Val ζ ℓ n}
    {bv : List (Expr ζ ℓ n)} {t f : Tree} {e : Expr ζ ℓ n}, v.IsVars → t.cut k = some (f, (Tree.const S us).apps as) →
      go I v bv (t.own Ss ps np d) = some e → SpineAt j k e →
      ∃ T as', (Tree.const S us).apps as = (Tree.ownApp T ps np (d + k)).apps as' ∧ as'.length = j
  | 0, _, d, v, bv, t, f, _, hv, hc, h, ⟨i, xs, e⟩ => by
    simp only [Tree.cut, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact own_spine hv as (e ▸ h)
  | k + 1, n, d, v, bv, .pi A b, f, e, hv, hc, h, ⟨A', b', e1, h1⟩ => by
    obtain ⟨⟨g, r⟩, h2, h3⟩ := Option.map_eq_some_iff.mp hc
    obtain rfl : r = _ := congrArg Prod.snd h3
    subst e1
    rcases Tree.own_cases (Ss := Ss) (ps := ps) (np := np) (.pi A b) d with ⟨_, _, h4, _⟩ | h4
    · have := congrArg Tree.head h4
      rw [Tree.ownApp_head] at this
      cases this
    · rw [h4] at h
      simp only [Tree.ownStep, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, h5, h6⟩ := h
      cases h6
      have := own_cut (k := k) (f := g) hv.up h2 h5 h1
      rwa [show d + (k + 1) = d + 1 + k by omega]

end

theorem Tree.cut_split {a k : Nat} : ∀ {t f r g e : Tree}, t.cut a = some (f, r) → t.cut (a + k) = some (g, e) → ∃ g', r.cut k = some (g', e) := by
  induction a with
  | zero => intro t f r g e h1 h2; cases h1; exact ⟨g, by rwa [Nat.zero_add] at h2⟩
  | succ a ih =>
    intro t f r g e h1 h2
    cases t with
    | pi A b =>
      rw [Nat.add_right_comm] at h2
      obtain ⟨x, h3, h4⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨y, h5, h6⟩ := Option.map_eq_some_iff.mp h2
      cases h4; cases h6
      exact ih (f := x.1) (g := y.1) h3 h5
    | _ => cases h1

theorem Builds.reads_record {E : Env ζ} {pl : Place} (hE : Builds (theBlocks Φ) E pl) {c : Name} {b : RawBlock}
    (hd : Φ.decl c = some (.block b)) (hc : (pl c).isSome) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pl₀ : Place) (ι : IndSig) (I : Inductive ζ₀ ι), Reads Φ E₀ pl₀ c b ⟨ι, I⟩ := by
  induction hE with
  | nil => cases hc
  | @snoc ζ E pl c₀ d₀ sig₀ e₀ hE' hn hd₀ he _ ih =>
    by_cases h : c = c₀
    · subst h
      rw [hd] at hd₀; cases hd₀
      simp only [trEntry] at he
      split at he
      · obtain ⟨⟨ι, I⟩, h1, -⟩ := Option.map_eq_some_iff.mp he
        exact ⟨_, _, _, _, _, (theBlocks_entry h1).1⟩
      · cases he
    · rw [Function.update_of_ne h] at hc
      exact ih hc

theorem Builds.recordOK {E : Env ζ} {pl : Place} (hE : Builds (theBlocks Φ) E pl) {c : Name} {b : RawBlock} (hd : Φ.decl c = some (.block b))
    (hc : (pl c).isSome) : RecordOK b := by
  obtain ⟨ζ₀, E₀, pl₀, ι, I, R⟩ := hE.reads_record hd hc
  have sh := R.at_.shape
  have n0 : b.types.length = ι.nsorts := sh.types
  have closed (m) (hm : m ∈ b.members) : m.type.atoms = ∅ ∧ m.type.Closed := by
    obtain ⟨_, _, -, h1, -⟩ := R.at_.typed m hm
    unfold trClosed at h1
    split at h1
    · exact ⟨atoms_of_go _ _ _ _ h1, fun j hj => absurd (reads_of_go _ _ _ _ h1 j hj) (Nat.not_lt_zero j)⟩
    · cases h1
  have rest {t f r : Tree} (h : t.cut ι.nparams = some (f, r)) : b.rest t = r := by rw [RawBlock.rest, sh.nparams, h]; rfl
  have low {t f r : Tree} (h : t.cut ι.nparams = some (f, r)) (h1 : t.atoms = ∅ ∧ t.Closed) :
      (b.rest t).atoms = ∅ ∧ ∀ i, (b.rest t).reads i → i < b.nparams := by
    rw [rest h, sh.nparams]
    exact ⟨Tree.cut_rest_atoms h h1.1, fun i => h1.2.cut h⟩
  constructor
  · intro t ht
    have hm : t.toConst ∈ b.members := List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht))
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ht
    have hs0 : s < ι.nsorts := n0 ▸ hs
    obtain ⟨f, r, A, h1, -⟩ := R.exact.types ⟨s, hs0⟩ _ (List.getElem?_eq_getElem hs)
    exact low h1 (closed _ hm)
  · intro t ht q hq
    have hm : q.toConst ∈ b.members := List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_of_mem_filter (show q ∈ b.ctors.filter _ from hq))))
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ht
    have hs0 : s < ι.nsorts := n0 ▸ hs
    have ht' := List.getElem?_eq_getElem hs
    obtain ⟨n1, n2, n3⟩ := sh.ctors ⟨s, hs0⟩ _ ht'
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hq
    have hc0 : c < ι.nctors ⟨s, hs0⟩ := n2 ▸ hc
    have hq' := List.getElem?_eq_getElem hc
    obtain ⟨n4, g, as, n5⟩ := n3 ⟨c, hc0⟩ _ hq'
    obtain ⟨f, r, Θ, h1, -, h2⟩ := R.exact.ctors ⟨s, hs0⟩ ⟨c, hc0⟩ _ _ ht' hq'
    unfold readAt at h2
    split at h2
    swap; · cases h2
    next hi =>
    obtain ⟨g', h3⟩ := Tree.cut_split h1 n5
    obtain ⟨T, as', h4, h5⟩ := own_cut (ownVal_vars _ _) h3 h2 (by
      have := SpineAt.pi (l := 0) (e := (Expr.var (((⟨s, hs0⟩ : Fin ι.nsorts).natAdd ι.nparams).castAdd _)).apps (I.types.target ⟨s, hs0⟩ ⟨c, hc0⟩)) (I.types.tele ⟨s, hs0⟩ ⟨c, hc0⟩ _ le_rfl) ⟨_, _, rfl⟩
      rwa [Nat.zero_add] at this)
    have h6 := congrArg Tree.head h4
    rw [Tree.head_apps, Tree.head_apps, Tree.ownApp_head] at h6
    cases h6
    refine ⟨(low h1 (closed _ hm)).1, (low h1 (closed _ hm)).2, hi.2.2.trans sh.levels.symm, hi.2.1, g', as', h5.trans n1.symm, ?_⟩
    rw [rest h1, n4, h3, h4, Tree.ownApp_eq, sh.nparams]
    simp [Tree.apps]

end Soulgem
