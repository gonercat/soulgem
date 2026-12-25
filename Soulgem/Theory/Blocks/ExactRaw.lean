module

public import Soulgem.Theory.Blocks.Unbind
public import Soulgem.Theory.Blocks.Members
public import Soulgem.Theory.Blocks.FieldForms

/-! `Exact` from conditions on raw terms and from the readings of the opened binders. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m : Nat}

theorem ReadsTele.val {I : Interp ζ ℓ} {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m}
    (h : ReadsTele I v xs v' Δ) (hn : xs.Nodup) : ∀ (i : Nat) x, xs[i]? = some x →
    ∃ j : Fin m, j.val + i + 1 = m ∧ v' x = some (.var j) := by
  induction h with
  | nil => intro i x h; simp at h
  | @cons xs m v' Δ A y _ _ ih =>
    rw [List.nodup_cons] at hn
    intro i x hx
    cases i with
    | zero =>
      cases hx
      exact ⟨Fin.last _, by simp, by simp [pushVal]⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hx
      obtain ⟨j, h1, h2⟩ := ih hn.2 i x hx
      refine ⟨j.castSucc, by simp; omega, ?_⟩
      rw [pushVal, ite_eq_right fun e => hn.1 (by rw [← show x = y from e]; exact List.mem_of_getElem? hx)]
      simp [Val.up, h2]

theorem ReadsTele.old {I : Interp ζ ℓ} {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m}
    (h : ReadsTele I v xs v' Δ) {x : Nat × Tree} (hx : x ∉ xs) {j : Fin n} (hv : v x = some (.var j)) :
    ∃ j' : Fin m, j'.val = j.val ∧ v' x = some (.var j') := by
  induction h with
  | nil => exact ⟨j, rfl, hv⟩
  | @cons xs m v' Δ A y _ _ ih =>
    rw [List.mem_cons, not_or] at hx
    obtain ⟨j', h1, h2⟩ := ih hx.2
    refine ⟨j'.castSucc, h1, ?_⟩
    rw [pushVal, ite_eq_right hx.1]
    simp [Val.up, h2]

theorem renames_levelAt {ps lps : List Name} (hn : ps.Nodup) (hl : ps.length = ℓ) (hn' : lps.Nodup) (hl' : lps.length = ℓ) :
    Renames ps (lps.map .param) (interp (blockTerms Φ) E pl (levelAt ps) : Interp ζ ℓ)
      (interp (blockTerms Φ) E pl (levelAt lps)) where
  lv l h := by
    have hs : (lps.map RawLevel.param).map (·.eval (levelAt lps : Name → Level ℓ)) = List.ofFn (Level.param : Param ℓ → Level ℓ) := by
      subst hl'
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi : i < lps.length := by simpa using h1
      simp only [List.getElem_map, RawLevel.eval, levelAt, List.getElem_ofFn, List.Nodup.idxOf_getElem hn' i hi, hi, dite_true]
    exact (level_fill hs hl h).trans (by simp [interp])
  const := rfl
  lit := rfl
  proj := rfl

theorem Tree.own_atoms (Ss ps : List Name) (np : Nat) (t : Tree) : ∀ (d : Nat), t.atoms = ∅ →
    ∀ y ∈ (t.own Ss ps np d).atoms, y.1 < Ss.length := by
  induction t with
  | atom j A => intro d h; exact absurd h (Set.Nonempty.ne_empty ⟨(j, A), .inl rfl⟩)
  | bvar | sort | const | lit =>
    intro d _ y hy
    unfold Tree.own at hy
    split at hy
    · next i hi =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      rcases hy with hy | hy
      · cases hy; exact this
      · exact hy.elim
    · exact hy.elim
  | app a b iha ihb =>
    intro d h y hy
    obtain ⟨h1, h2⟩ := Set.union_empty_iff.mp h
    unfold Tree.own at hy
    split at hy
    · next i hi =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      rcases hy with hy | hy
      · cases hy; exact this
      · exact hy.elim
    · rcases hy with hy | hy
      exacts [iha d h1 y hy, ihb d h2 y hy]
  | lam A b hA hb | pi A b hA hb =>
    intro d h y hy
    obtain ⟨h1, h2⟩ := Set.union_empty_iff.mp h
    unfold Tree.own at hy
    split at hy
    · next i hi =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      rcases hy with hy | hy
      · cases hy; exact this
      · exact hy.elim
    · rcases hy with hy | hy
      exacts [hA d h1 y hy, hb (d + 1) h2 y hy]
  | letE A a b hA ha hb =>
    intro d h y hy
    obtain ⟨h1, h3⟩ := Set.union_empty_iff.mp h
    obtain ⟨h1, h2⟩ := Set.union_empty_iff.mp h1
    unfold Tree.own at hy
    split at hy
    · next i hi =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      rcases hy with hy | hy
      · cases hy; exact this
      · exact hy.elim
    · rcases hy with (hy | hy) | hy
      exacts [hA d h1 y hy, ha d h2 y hy, hb (d + 1) h3 y hy]
  | proj S i e he =>
    intro d h y hy
    unfold Tree.own at hy
    split at hy
    · next i hi =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      rcases hy with hy | hy
      · cases hy; exact this
      · exact hy.elim
    · exact he d h y hy

def Tree.unbind (ps : List Name) (ls : List RawLevel) (own : List (Nat × Tree)) :
    List (Nat × Tree) → List (Nat × Tree) → Tree → Option Tree
  | σ, [], t => some (t.opens ps ls own σ 0)
  | σ, x :: xs, .pi A b =>
    if A.opens ps ls own σ 0 = x.2 ∧ x ∉ own ++ σ then Tree.unbind ps ls own (x :: σ) xs b else none
  | _, _ :: _, _ => none

theorem Tree.unbind_sound {ps : List Name} {ls : List RawLevel} {own : List (Nat × Tree)} :
    ∀ {xs σ : List (Nat × Tree)} {t u : Tree}, t.unbind ps ls own σ xs = some u → Unbinds ps ls own σ t xs u
  | [], σ, t, u, h => by
    simp only [Tree.unbind, Option.some.injEq] at h
    exact h ▸ .nil
  | x :: xs, σ, t, u, h => by
    cases t with
    | pi A b =>
      simp only [Tree.unbind, Option.ite_none_right_eq_some] at h
      exact .cons h.1.1 (fun y hy e => h.1.2 (e ▸ hy)) (Tree.unbind_sound h.2)
    | _ => simp [Tree.unbind] at h

theorem Tree.cut_atoms : ∀ {k : Nat} {t f r : Tree}, t.cut k = some (f, r) → t.atoms = ∅ → f.atoms = ∅
  | 0, _, _, _, h, _ => by cases h; rfl
  | k + 1, t, f, r, h, ht => by
    cases t with
    | pi A b =>
      obtain ⟨⟨g, u⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨h3, h4⟩ := Set.union_empty_iff.mp ht
      exact Set.union_empty_iff.mpr ⟨h3, Tree.cut_atoms h1 h4⟩
    | _ => cases h

theorem own_pos {np ns : Nat} {P own : List (Nat × Tree)} {I : Interp ζ ℓ} {v₀ : Val ζ ℓ np} {v₁ : Val ζ ℓ (np + ns)} {Δ}
    (hf : (P ++ own).Nodup ∧ P.length = np ∧ own.length = ns) (hown : ReadsTele I v₀ own.reverse v₁ Δ) (i : Nat) (y) (hy : own[i]? = some y) :
    ∃ j : Fin (np + ns), j.val = np + i ∧ v₁ y = some (.var j) := by
  have hi : i < own.length := (List.getElem?_eq_some_iff.mp hy).1
  have e : own.reverse[own.length - 1 - i]? = some y := by
    rw [List.getElem?_reverse (by omega), show own.length - 1 - (own.length - 1 - i) = i by omega, hy]
  obtain ⟨j, e1, e2⟩ := hown.val (List.nodup_reverse.mpr hf.1.of_append_right) _ y e
  have := hf.2.2
  exact ⟨j, by omega, e2⟩

theorem own_vals {np ns : Nat} {P own : List (Nat × Tree)} {I : Interp ζ ℓ} {v₀ : Val ζ ℓ np} {v₁ : Val ζ ℓ (np + ns)} {Δ} {Δ' : Ctx ζ ℓ 0 np}
    (hf : (P ++ own).Nodup ∧ P.length = np ∧ own.length = ns) (hP : ReadsTele I noVal P.reverse v₀ Δ') (hown : ReadsTele I v₀ own.reverse v₁ Δ)
    {t : Tree} (hw : ∀ y ∈ t.atoms, y.1 < ns) : SameVals own P.reverse t (ownVal np ns) v₁ (paramVars np ns : List (Expr ζ ℓ _)) := by
  have hdis := List.nodup_append.mp hf.1
  refine ⟨fun y hy => ?_, fun i => ?_⟩
  · have hy' := hw y hy
    obtain ⟨z, hz⟩ : ∃ z, own[y.1]? = some z := ⟨_, List.getElem?_eq_getElem (hf.2.2.symm ▸ hy')⟩
    obtain ⟨j, e1, e2⟩ := own_pos hf hown _ z hz
    refine ⟨z, hz, ?_⟩
    rw [ownVal, dite_eq_left hy', e2]
    exact congrArg (some ∘ Expr.var) (Fin.ext e1.symm)
  · by_cases hi : i < P.reverse.length
    · obtain ⟨y, hy⟩ : ∃ y, P.reverse[i]? = some y := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨j, e1, e2⟩ := hP.val (List.nodup_reverse.mpr hf.1.of_append_left) i y hy
      have hyo : y ∉ own.reverse := fun h => hdis.2.2 y (List.mem_reverse.mp (List.mem_of_getElem? hy)) y
        (List.mem_reverse.mp h) rfl
      obtain ⟨j', e3, e4⟩ := hown.old hyo e2
      rw [hy, Option.bind_some, e4]
      rw [List.length_reverse, hf.2.1] at hi
      rw [paramVars, List.getElem?_ofFn, dite_eq_left hi]
      exact congrArg (some ∘ Expr.var) (Fin.ext (by simp; omega))
    · rw [List.getElem?_eq_none (Nat.not_lt.mp hi), Option.bind_none]
      exact List.getElem?_eq_none (by simpa [paramVars, hf.2.1] using hi)

theorem par_vals {np : Nat} {P : List (Nat × Tree)} {I : Interp ζ ℓ} {v₀ : Val ζ ℓ np} {Δ : Ctx ζ ℓ 0 np} (hf : P.Nodup ∧ P.length = np)
    (hP : ReadsTele I noVal P.reverse v₀ Δ) {t : Tree} (ht : t.atoms = ∅) : SameVals [] P.reverse t noVal v₀ (paramVars np 0 : List (Expr ζ ℓ _)) :=
  have h := own_vals (ns := 0) (own := []) (t := t) ⟨by simpa using hf.1, hf.2, rfl⟩ hP .nil fun y hy => by rw [ht] at hy; exact hy.elim
  ⟨fun y hy => by rw [ht] at hy; exact hy.elim, h.bound⟩

theorem ctor_go {J : Inductive ζ ι} {lps ps : List Name} {P own fs : List (Nat × Tree)} {ts : List Tree} {v₀ : Val ζ ι.nlevels ι.nparams}
    {v₁ : Val ζ ι.nlevels (ι.nparams + ι.nsorts)} {Δ} (hlps : lps.Nodup ∧ lps.length = ι.nlevels)
    (hf : (P ++ own).Nodup ∧ P.length = ι.nparams ∧ own.length = ι.nsorts)
    (hP : ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) noVal P.reverse v₀ J.params)
    (hown : ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) v₀ own.reverse v₁ Δ) (h1 : ps.Nodup) (h2 : ps.length = ι.nlevels) {t : Tree}
    (h6 : t.levelsIn ps) (hw : ∀ y ∈ t.atoms, y.1 < ι.nsorts) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {x} (hx : own[s.val]? = some x)
    (h7 : t.unbind ps (lps.map .param) own P.reverse fs = some ((toAtom x).apps ts)) {v}
    (h10 : ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) v₁ fs.reverse v (J.types.tele s c _ le_rfl))
    (h11 : ReadsArgs (interp (blockTerms Φ) E pl (levelAt lps)) v ts (J.types.target s c)) (hfresh : x ∉ fs) :
    readAt Φ E pl ps (ownVal ι.nparams ι.nsorts) (paramVars ι.nparams ι.nsorts) t =
      some ((J.types.tele s c _ le_rfl).pi ((Expr.var ((s.natAdd ι.nparams).castAdd _)).apps (J.types.target s c))) := by
  have hA := own_vals hf hP hown hw
  rw [readAt, ite_eq_left ⟨h6, h1, h2⟩]
  refine (Tree.unbind_sound h7).reads (renames_levelAt h1 h2 hlps.1 hlps.2) h6 hA h10 ?_
  obtain ⟨j, e1, e2⟩ := own_pos hf hown _ x hx
  obtain ⟨j', e3, e4⟩ := h10.old (fun h => hfresh (List.mem_reverse.mp h)) e2
  refine h11.apps (t := toAtom x) (e4.trans ?_)
  exact congrArg (some ∘ Expr.var) (Fin.ext (e3.trans e1))

structure Spells (b : RawBlock) (ι : IndSig) (lps : List Name) (P own : List (Nat × Tree)) (level : RawLevel)
    (ix : Fin ι.nsorts → List (Nat × Tree)) (fs : ∀ s, Fin (ι.nctors s) → List (Nat × Tree))
    (ts : ∀ s, Fin (ι.nctors s) → List Tree) : Prop where
  lpsOK : lps.Nodup ∧ lps.length = ι.nlevels
  names : b.types.length = ι.nsorts
  fresh : (P ++ own).Nodup ∧ P.length = ι.nparams ∧ own.length = ι.nsorts
  levels : (∀ t ∈ b.types, t.params.Nodup ∧ t.params.length = ι.nlevels ∧ t.type.atoms = ∅) ∧
    ∀ k ∈ b.ctors, k.params.Nodup ∧ k.params.length = ι.nlevels ∧ k.type.levelsIn k.params ∧ k.type.atoms = ∅
  params : ∀ t, b.types[0]? = some t → ∃ f r, t.type.cut ι.nparams = some (f, r) ∧ f.levelsIn t.params ∧
    f.unbind t.params (lps.map .param) ([]) ([]) P = some (.sort .zero)
  spelled : ∀ (s : Fin ι.nsorts) t f r g l, b.types[s.val]? = some t → t.type.cut ι.nparams = some (f, r) →
    r.cut (ι.nindices s) = some (g, .sort l) → g.levelsIn t.params ∧
    g.unbind t.params (lps.map .param) ([]) P.reverse (ix s) = some (.sort .zero) ∧
      l.subst t.params (lps.map .param) = level
  ctors : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) t k, b.types[s.val]? = some t →
    (b.ctorsOf t.name)[c.val]? = some k → ∃ f r x, k.type.cut ι.nparams = some (f, r) ∧ own[s.val]? = some x ∧
    (r.own (b.types.map (·.name)) k.params ι.nparams ι.nparams).levelsIn k.params ∧
    (r.own (b.types.map (·.name)) k.params ι.nparams ι.nparams).unbind k.params (lps.map .param) own P.reverse (fs s c) =
      some ((toAtom x).apps (ts s c))

section

variable {b : RawBlock} {J : Inductive ζ ι} {lps : List Name} {P own : List (Nat × Tree)} {level : RawLevel}
  {ix : Fin ι.nsorts → List (Nat × Tree)} {fs : ∀ s, Fin (ι.nctors s) → List (Nat × Tree)}
  {ts : ∀ s, Fin (ι.nctors s) → List Tree} (hS : Spells b ι lps P own level ix fs ts)
  {v₀ : Val ζ ι.nlevels ι.nparams} (hP : ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) noVal P.reverse v₀ J.params)
include hS hP

theorem Spells.agrees_params (t : Tree) (ht : t.atoms = ∅) : SameVals [] P.reverse t noVal v₀ (paramVars ι.nparams 0) :=
  par_vals ⟨hS.fresh.1.of_append_left, hS.fresh.2.1⟩ hP ht

theorem Spells.exact
    (hix : ∀ s, ∃ v, ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) v₀ (ix s).reverse v (J.indices s))
    (hlv : level.eval (levelAt lps) = J.level)
    {v₁ : Val ζ ι.nlevels (ι.nparams + ι.nsorts)} {Δ}
    (hown : ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) v₀ own.reverse v₁ Δ)
    (hfs : ∀ s c, ∃ v, ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) v₁ (fs s c).reverse v (J.types.tele s c _ le_rfl) ∧
      ReadsArgs (interp (blockTerms Φ) E pl (levelAt lps)) v (ts s c) (J.types.target s c))
    (hfresh : ∀ s c, ∀ x ∈ own, x ∉ fs s c)
    (htypes : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → ∃ f r A, t.type.cut ι.nparams = some (f, r) ∧
      readAt Φ E pl t.params noVal (paramVars ι.nparams 0) r = some A ∧
      E[J.params] ⊢ A ≡ (J.indices s).pi (.sort J.level) typ)
    (hsame : ∀ k ∈ b.ctors, SameParams Φ E pl J k.params k.type) : Exact Φ E pl b J where
  params t ht := by
    obtain ⟨h1, h2, h7⟩ := hS.levels.1 t (List.mem_of_getElem? ht)
    obtain ⟨f, r, h4, h5, h6⟩ := hS.params t ht
    refine ⟨f, r, h4, ?_⟩
    rw [readAt, ite_eq_left ⟨h5, h1, h2⟩]
    exact (Tree.unbind_sound h6).reads (renames_levelAt h1 h2 hS.lpsOK.1 hS.lpsOK.2) h5 (bv := []) (v₂ := noVal)
      ⟨fun y hy => by rw [Tree.cut_atoms h4 h7] at hy; exact hy.elim, fun i => by simp⟩ hP rfl
  types := htypes
  spelled s t g l ht hc := by
    obtain ⟨h1, h2, _⟩ := hS.levels.1 t (List.mem_of_getElem? ht)
    obtain ⟨f, r, A, h4, h5, _⟩ := htypes s t ht
    rw [h4, Option.bind_some] at hc
    obtain ⟨h6, h7, h8⟩ := hS.spelled s t f r g l ht h4 hc
    obtain ⟨Δ', h9, _⟩ := go_cut _ hc (readAt_go h5).2
    obtain ⟨v, h10⟩ := hix s
    have hR := renames_levelAt (Φ := Φ) (E := E) (pl := pl) h1 h2 hS.lpsOK.1 hS.lpsOK.2
    refine ⟨?_, ?_⟩
    · rw [readAt, ite_eq_left ⟨h6, h1, h2⟩]
      exact (Tree.unbind_sound h7).reads hR h6 (hS.agrees_params hP g (atoms_of_go _ g _ _ h9)) h10 rfl
    · have hl : l.levelsIn t.params := Tree.cut_levelsIn hc (readAt_go h5).1
      rw [← hlv, ← h8]
      exact (hR.lv l hl).symm
  ctors s c t k ht hk := by
    have hk' : k ∈ b.ctors := List.mem_of_mem_filter (List.mem_of_getElem? hk)
    obtain ⟨h1, h2, h3, h4⟩ := hS.levels.2 k hk'
    obtain ⟨f, r, x, h5, hx, h6, h7⟩ := hS.ctors s c t k ht hk
    obtain ⟨f', r', Θ, h8, h9, _⟩ := hsame k hk'
    rw [h5] at h8; cases h8
    refine ⟨f, r, Θ, h5, h9, ?_⟩
    obtain ⟨v, h10, h11⟩ := hfs s c
    have hw := Tree.own_atoms (b.types.map (·.name)) k.params ι.nparams r ι.nparams (Tree.cut_rest_atoms h5 h4)
    rw [List.length_map, hS.names] at hw
    exact ctor_go hS.lpsOK hS.fresh hP hown h1 h2 h6 hw hx h7 h10 h11 (hfresh s c x (List.mem_of_getElem? hx))

end

end Soulgem
