module

public import Soulgem.Theory.Blocks.Recs
public import Soulgem.Theory.Blocks.Check
public import Soulgem.Theory.Blocks.Container
public import Soulgem.Theory.Blocks.Members

/-! The major premise of a recursor: from the opened type to the type with bound variables. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ n m : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n}

def openBv : List (Nat × Tree) → Nat → Tree → Tree
  | [], _, r => r
  | x :: xs, j, r => Tree.instAt (.atom x.1 x.2) j (openBv xs (j + 1) r)

theorem Peel.cut_openBv {t t' : Tree} {xs ds} (h : Peel .pi t xs ds t') : ∀ {j : Nat} {f r : Tree},
    t.cut (xs.length + j) = some (f, r) → ∃ f', t'.cut j = some (f', openBv xs j r) := by
  induction h with
  | nil => intro j f r h; exact ⟨f, by simpa [Soulgem.openBv] using h⟩
  | @cons xs ds A b x _ _ ih =>
    intro j f r h
    obtain ⟨f', h2⟩ := ih (j := j + 1) (by rw [← h]; congr 1; simp only [List.length_cons]; omega)
    obtain ⟨⟨g, e⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    have := Tree.cut_instAt (.atom x.1 x.2) j 0 b g _ h3
    rw [Nat.zero_add] at this
    exact ⟨_, this⟩

theorem go_openBv {w : Val ζ ℓ n} {val : Nat × Tree → Expr ζ ℓ n} : ∀ {xs : List (Nat × Tree)} (_ : ∀ x ∈ xs, w x = some (val x))
    (bv : List (Expr ζ ℓ n)) (r : Tree), go I w bv (openBv xs bv.length r) = go I w (bv ++ xs.map val) r
  | [], _, bv, r => by simp [openBv]
  | x :: xs, h, bv, r => by
    have h1 := go_instAt I (.atom x.1 x.2) (openBv xs (bv.length + 1) r) w (val x) bv ([]) (h x List.mem_cons_self)
    rw [List.append_nil] at h1
    have h2 := go_openBv (fun y hy => h y (List.mem_cons_of_mem _ hy)) (bv ++ [val x]) r
    rw [List.length_append, List.length_singleton] at h2
    rw [openBv, h1, h2, List.append_assoc]
    rfl

theorem instAt_apps_inv {k j : Nat} {A : Tree} {c : Name} {ls : List RawLevel} {l : List Tree} : ∀ {t : Tree},
    Tree.instAt (.atom k A) j t = (Tree.const c ls).apps l →
    ∃ l', t = (Tree.const c ls).apps l' ∧ l'.map (Tree.instAt (.atom k A) j) = l := by
  induction l using List.reverseRecOn with
  | nil =>
    intro t h
    cases t with
    | const c' ls' => cases h; exact ⟨[], rfl, rfl⟩
    | bvar i => simp only [Tree.instAt, Tree.apps, List.foldl_nil] at h; split at h <;> [cases h; split at h <;> cases h]
    | _ => cases h
  | append_singleton l a ih =>
    intro t h
    simp only [Tree.apps, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases t with
    | app f x =>
      simp only [Tree.instAt, Tree.app.injEq] at h
      obtain ⟨l', rfl, h2⟩ := ih h.1
      exact ⟨l' ++ [x], by simp [Tree.apps], by simp [h2, h.2]⟩
    | bvar i => simp only [Tree.instAt] at h; split at h <;> [cases h; split at h <;> cases h]
    | _ => cases h

theorem openBv_apps_inv {c : Name} {ls : List RawLevel} : ∀ {xs : List (Nat × Tree)} {j : Nat} {l : List Tree} {t : Tree},
    openBv xs j t = (Tree.const c ls).apps l → ∃ l', t = (Tree.const c ls).apps l' ∧ l'.map (openBv xs j) = l
  | [], j, l, t, h => ⟨l, h, by simp [openBv]⟩
  | x :: xs, j, l, t, h => by
    obtain ⟨l₁, h1, rfl⟩ := instAt_apps_inv h
    obtain ⟨l', h3, rfl⟩ := openBv_apps_inv h1
    exact ⟨l', h3, by simp [openBv]⟩

theorem openBv_pi : ∀ {xs : List (Nat × Tree)} {j : Nat} {t A b : Tree}, openBv xs j t = .pi A b →
    ∃ A' b', t = .pi A' b' ∧ openBv xs j A' = A
  | [], j, t, A, b, h => ⟨A, b, h, rfl⟩
  | x :: xs, j, t, A, b, h => by
    have : ∃ A₁ b₁, openBv xs (j + 1) t = .pi A₁ b₁ ∧ Tree.instAt (.atom x.1 x.2) j A₁ = A := by
      rw [openBv] at h
      cases h2 : openBv xs (j + 1) t with
      | pi A₁ b₁ => rw [h2] at h; cases h; exact ⟨_, _, rfl, rfl⟩
      | bvar i => rw [h2] at h; simp only [Tree.instAt] at h; split at h <;> [cases h; split at h <;> cases h]
      | _ => rw [h2] at h; cases h
    obtain ⟨A₁, b₁, h1, rfl⟩ := this
    obtain ⟨A', b', rfl, h3⟩ := openBv_pi h1
    exact ⟨A', b', rfl, by rw [openBv, h3]⟩

theorem args_bound {v₀ : Val ζ ℓ 0} {v' : Val ζ ℓ n} {ys xs : List (Nat × Tree)} (hn : ys.Nodup) (hv : Pushed v₀ ys v')
    (z : Expr ζ ℓ n) {t : Tree} (ht : t.atoms = ∅) (hx : ∀ x ∈ xs, x ∉ (openBv (xs ++ ys) 0 t).atoms) (hxy : ∀ x ∈ xs, x ∉ ys)
    {e} (h : go I v' ([]) (openBv (xs ++ ys) 0 t) = some e) :
    go I noVal (List.replicate xs.length z ++ List.ofFn fun i : Fin n => .var ⟨n - 1 - i.val, by omega⟩) t = some e := by
  classical
  have hl := hv.length
  rw [Nat.zero_add] at hl
  let val : Nat × Tree → Expr ζ ℓ n := fun x => if x ∈ xs then z else (v' x).getD .prop
  let w : Val ζ ℓ n := fun x => if x ∈ xs then some z else v' x
  have hw : ∀ x ∈ xs ++ ys, w x = some (val x) := by
    intro x hx
    by_cases h1 : x ∈ xs
    · simp [w, val, h1]
    · have h2 := (List.mem_append.mp hx).resolve_left h1
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h2
      obtain ⟨y, h3, h4⟩ := hv.get_at hn ⟨n - 1 - i, by omega⟩ (Nat.zero_le _)
      have h5 : n - 1 - (n - 1 - i) = i := by omega
      simp only [h5, List.getElem?_eq_getElem hi, Option.some.injEq] at h3
      subst h3
      simp [w, val, h1, h4]
  have h1 := go_openBv (I := I) hw ([]) t
  rw [List.nil_append, List.length_nil] at h1
  have h2 : go I w ([]) (openBv (xs ++ ys) 0 t) = some e := by
    rw [← h]
    refine go_congr I _ _ _ _ fun x h3 => ?_
    have h4 : x ∉ xs := fun h4 => hx x h4 h3
    simp [w, h4]
  rw [h1, go_congr I t w noVal _ (by simp [ht])] at h2
  rw [← h2]
  congr 1
  rw [List.map_append]
  congr 1
  · refine (List.eq_replicate_iff.mpr ⟨by simp, fun e he => ?_⟩).symm
    obtain ⟨x, h3, rfl⟩ := List.mem_map.mp he
    simp [val, h3]
  · refine List.ext_getElem (by simp [hl]) fun i h3 h4 => ?_
    have hi : i < ys.length := by simpa using h4
    obtain ⟨y, h5, h6⟩ := hv.get_at hn ⟨n - 1 - i, by omega⟩ (Nat.zero_le _)
    have h7 : n - 1 - (n - 1 - i) = i := by omega
    simp only [h7, List.getElem?_eq_getElem hi, Option.some.injEq] at h5
    have h8 : ys[i] ∉ xs := fun h => hxy _ h (List.getElem_mem hi)
    rw [h5] at h8
    simp only [List.getElem_ofFn, List.getElem_map, val, h5, h6, ite_eq_right h8, Option.getD_some]

theorem Tree.cut_pi : ∀ {k : Nat} {t f A b : Tree}, t.cut k = some (f, .pi A b) → ∃ f', t.cut (k + 1) = some (f', b)
  | 0, t, f, A, b, h => by cases h; exact ⟨_, rfl⟩
  | k + 1, .pi X r, f, A, b, h => by
    obtain ⟨⟨f', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    obtain ⟨g, h3⟩ := cut_pi h1
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨_, h3, rfl⟩⟩

theorem Peel.cut_open {t t' : Tree} {xs ds} (h : Peel .pi t xs ds t') : ∃ f r, t.cut xs.length = some (f, r) ∧ t' = openBv xs 0 r := by
  induction h with
  | nil => exact ⟨_, _, rfl, rfl⟩
  | @cons xs ds A b x h1 hx ih =>
    obtain ⟨f, r, h2, h3⟩ := ih
    obtain ⟨A', b', rfl, -⟩ := openBv_pi h3.symm
    obtain ⟨f', h4⟩ := Tree.cut_pi h2
    obtain ⟨g, h5⟩ := (h1.cons x hx).cut_openBv (j := 0) h4
    simp only [Tree.cut, Option.some.injEq, Prod.mk.injEq] at h5
    exact ⟨f', b', h4, h5.2⟩

theorem Peel.append {c : Tree → Tree → Tree} {t t₁ t₂ : Tree} {xs ys ds es} (h1 : Peel c t xs ds t₁) (h2 : Peel c t₁ ys es t₂) :
    Peel c t (ys ++ xs) (es ++ ds) t₂ := by
  induction h2 with
  | nil => exact h1
  | cons x _ hx ih => exact ih.cons x hx

theorem Tree.apps_levelsIn {ps : List Name} {as : List Tree} : ∀ {f : Tree}, (f.apps as).levelsIn ps → f.levelsIn ps ∧ ∀ a ∈ as, a.levelsIn ps := by
  induction as with
  | nil => exact fun h => ⟨h, nofun⟩
  | cons a as ih =>
    intro f h
    obtain ⟨h1, h2⟩ := ih (f := .app f a) h
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1
    exact ⟨h1.1, List.forall_mem_cons.mpr ⟨h1.2, h2⟩⟩

theorem Tree.apps_atoms {as : List Tree} : ∀ {f : Tree}, (f.apps as).atoms = ∅ → f.atoms = ∅ ∧ ∀ a ∈ as, a.atoms = ∅ := by
  induction as with
  | nil => exact fun h => ⟨h, nofun⟩
  | cons a as ih =>
    intro f h
    obtain ⟨h1, h2⟩ := ih (f := .app f a) h
    obtain ⟨h3, h4⟩ := Set.union_empty_iff.mp h1
    exact ⟨h3, List.forall_mem_cons.mpr ⟨h4, h2⟩⟩

variable {Φ : Table} {pl : Place}

theorem majorOK_of (hE : EnvWF E) {η : Head ζ (.inductive ι)} {k : ι.Cls} {R : Recursor} {x}
    (hx : recLevels ι R.params.length = some x) (hu : (E.get η).block.RecAllowed x.2) (hl : R.type.levelsIn R.params)
    (ha : R.type.atoms = ∅) {ys ds} {R' : Tree} (h1 : Peel .pi R.type ys ds R') (hy : ys.Nodup)
    {vM : Val ζ R.params.length ι.nbefore} (hv : Pushed (noVal : Val ζ R.params.length 0) ys vM) {J : Name} {lj : List RawLevel} {ps : List Tree}
    {xs dx b} (h2 : Peel .pi R' xs dx (.pi ((Tree.const J lj).apps (ps ++ atomsOf xs)) b)) (hn : xs.length = ι.ar k)
    (hxp : ∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms) (hxy : ∀ x ∈ xs, x ∉ ys)
    (hj : lj.map (·.eval (ownLevel R.params)) = List.ofFn ((η.elim x.1 x.2).args.grp E k.1).levels)
    (hp : Matches.Args E (interp (blockTerms Φ) E pl (ownLevel R.params)) (η.elimCtx E x.1 x.2) vM ps
      ((η.elim x.1 x.2).args.grp E k.1).params) : MajorOK Φ E pl η k R := by
  obtain ⟨hok, he⟩ := η.elim_ok hE x.1 x.2 hu
  have hg := he.args.grp hE k.1
  generalize hG : (η.elim x.1 x.2).args.grp E k.1 = G at hg hj hp
  have hyl : ys.length = ι.nbefore := by have := hv.length; omega
  obtain ⟨f, r, h3, h4⟩ := (h1.append h2).cut_open
  obtain ⟨A', b', rfl, h5⟩ := openBv_pi h4.symm
  obtain ⟨l, rfl, h6⟩ := openBv_apps_inv h5
  have h7 := Tree.cut_levelsIn h3 hl
  simp only [Tree.levelsIn, Bool.and_eq_true] at h7
  have h8 := (Tree.apps_levelsIn h7.1).2
  have h9 := (Tree.apps_atoms (Set.union_empty_iff.mp (Tree.cut_rest_atoms h3 ha)).1).2
  have hpl : ps.length = (ι.sigOf k.1).nparams := by have := List.Forall₂.length_eq hp; simpa using this
  have hll : l.length = ps.length + xs.length := by rw [← List.length_map (f := openBv (xs ++ ys) 0), h6]; simp [atomsOf]
  have key : ∀ p : Fin (ι.sigOf k.1).nparams, ∃ (hp' : p.val < l.length) (e : Expr ζ R.params.length ι.nbefore),
      go (interp (blockTerms Φ) E pl (ownLevel R.params)) noVal
        (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι) l[p.val] = some e ∧
      E[η.elimCtx E x.1 x.2] ⊢ e ≡ G.params p : (G.block E).paramType G.levels G.params p := fun p => by
    have h10 : p.val < ps.length := by rw [hpl]; exact p.isLt
    have h11 : p.val < l.length := by omega
    have h12 := List.Forall₂.get hp h10 (by simp)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h12
    obtain ⟨e, h13, h14⟩ := h12.at_type hE hok (hg.params p)
    have h15 : openBv (xs ++ ys) 0 l[p.val] = ps[p.val] := by
      have := congrArg (fun q => q[p.val]?) h6
      simpa [h10, h11, List.getElem?_append_left] using this
    refine ⟨h11, e, ?_, h14⟩
    rw [← hn]
    exact args_bound hy hv _ (h9 _ (List.getElem_mem h11)) (fun z hz h => hxp z hz _ (List.getElem_mem h10) (by rw [← h15]; exact h))
      hxy (by rw [h15]; exact h13)
  choose hp' e h10 h11 using key
  refine ⟨x, hx, f, J, lj, l.take ps.length, l.drop ps.length, b', ?_, by simp [hll, hn], ⟨G.head, G.levels, e⟩, hj, ?_, ?_⟩
  · rw [List.take_append_drop, ← h3]
    congr 1
    simp [hyl, hn, Nat.add_comm]
  · refine List.forall₂_iff_get.mpr ⟨by simp [hll, hpl], fun i hi hi' => ?_⟩
    have hj : i < (ι.sigOf k.1).nparams := by simpa using hi'
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
    exact ⟨h8 _ (List.getElem_mem _), h10 ⟨i, hj⟩⟩
  · rw [hG]
    exact (show IndArgsEq E _ G ⟨G.head, G.levels, e⟩ from ⟨rfl, rfl, fun p => (h11 p).symm⟩).symm hE

end Soulgem
