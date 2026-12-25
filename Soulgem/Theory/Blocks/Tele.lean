module

public import Soulgem.Theory.Blocks.FieldForms

/-! Opened binders as telescopes, and variables of raw terms replaced by terms. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {I : Interp ζ ℓ} {v : Val ζ ℓ n}

def swapAt (f : Nat × Tree → Option Tree) (x : Nat × Tree) : Tree := (f x).getD (.atom x.1 x.2)

def Tree.swap (f : Nat × Tree → Option Tree) : Tree → Tree
  | atom k A => swapAt f (k, A)
  | bvar i => bvar i
  | sort l => sort l
  | const c us => const c us
  | lit l => lit l
  | app a b => app (a.swap f) (b.swap f)
  | lam A b => lam (A.swap f) (b.swap f)
  | pi A b => pi (A.swap f) (b.swap f)
  | letE A v b => letE (A.swap f) (v.swap f) (b.swap f)
  | proj S i e => proj S i (e.swap f)

def Swaps (I : Interp ζ ℓ) (f : Nat × Tree → Option Tree) (v : Val ζ ℓ n) (w : Val ζ ℓ m) (τ : Subst ζ ℓ n m) : Prop :=
  ∀ x a, v x = some a → go I w ([]) (swapAt f x) = some (a.subst τ)

theorem Swaps.up {f} {w : Val ζ ℓ m} {τ : Subst ζ ℓ n m} (h : Swaps I f v w τ) : Swaps I f v.up w.up τ.lift := by
  intro x a hx
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
  have := go_wk I (swapAt f x) w ([])
  rw [h x b hb] at this
  refine this.trans (congrArg some ?_)
  simp

theorem go_swap (f : Nat × Tree → Option Tree) (t : Tree) {n m : Nat} {v : Val ζ ℓ n} {w : Val ζ ℓ m}
    {bv : List (Expr ζ ℓ n)} {τ : Subst ζ ℓ n m} (h : Swaps I f v w τ) {e} (ht : go I v bv t = some e) :
    go I w (bv.map (·.subst τ)) (t.swap f) = some (e.subst τ) := by
  induction t generalizing n m with
  | atom k A => exact go_append I _ w ([]) (bv.map (·.subst τ)) _ (h _ _ ht)
  | bvar i => simp only [go] at ht; simp [Tree.swap, go, ht]
  | sort => cases ht; rfl
  | const | lit =>
    simp only [Tree.swap, go, Option.map_eq_some_iff] at ht ⊢
    obtain ⟨a, h1, rfl⟩ := ht
    exact ⟨a, h1, (wkClosed_subst a τ).symm⟩
  | app a b iha ihb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨a', h3, b', h4, rfl⟩ := ht
    simp [Tree.swap, go, iha h h3, ihb h h4, Expr.subst]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, b', h4, rfl⟩ := ht
    simp [Tree.swap, go, hA h h3, upBv_sub, hb h.up h4, Expr.subst]
  | letE A a b hA ha hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, a', h4, b', h5, rfl⟩ := ht
    simp [Tree.swap, go, hA h h3, ha h h4, upBv_sub, hb h.up h5, Expr.subst]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at ht
    obtain ⟨h3, a', h4, rfl⟩ := ht
    simp [Tree.swap, go, h3, he h h4, Expr.subst]

theorem swap_atoms (f : Nat × Tree → Option Tree) (t : Tree) {n : Nat} {v : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)} {e}
    (ht : go I v bv t = some e) : ∀ y ∈ (t.swap f).atoms, ∃ z a, v z = some a ∧ y ∈ (swapAt f z).atoms := by
  have up {n : Nat} {v : Val ζ ℓ n} {y : Nat × Tree} (h : ∃ z a, v.up z = some a ∧ y ∈ (swapAt f z).atoms) :
      ∃ z a, v z = some a ∧ y ∈ (swapAt f z).atoms := by
    obtain ⟨z, a, h1, h2⟩ := h
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp h1
    exact ⟨z, b, hb, h2⟩
  induction t generalizing n with
  | atom k A => exact fun y hy => ⟨_, e, ht, hy⟩
  | bvar | sort | const | lit => exact fun y hy => hy.elim
  | app a b iha ihb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨a', h3, b', h4, rfl⟩ := ht
    rintro y (hy | hy)
    exacts [iha h3 y hy, ihb h4 y hy]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, b', h4, rfl⟩ := ht
    rintro y (hy | hy)
    exacts [hA h3 y hy, up (hb h4 y hy)]
  | letE A a b hA ha hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, a', h4, b', h5, rfl⟩ := ht
    rintro y ((hy | hy) | hy)
    exacts [hA h3 y hy, ha h4 y hy, up (hb h5 y hy)]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at ht
    obtain ⟨h3, a', h4, rfl⟩ := ht
    exact he h4

namespace RForm

def swap (f : Nat × Tree → Option Tree) : RForm → RForm
  | const => const
  | pi x φ => pi (x.1, x.2.swap f) (φ.swap (Function.update f x (some (.atom x.1 (x.2.swap f)))))
  | recur k is => recur k (is.map (·.swap f))

def nums : RForm → List Nat
  | pi x φ => x.1 :: φ.nums
  | _ => []

end RForm

theorem pushVal_self' (x : Nat × Tree) (v : Val ζ ℓ n) : pushVal x.1 x.2 v x = some (.var (Fin.last n)) := by
  simp [pushVal]

theorem ReadsArgs.swap {j : Nat} {f} {w : Val ζ ℓ m} {τ : Subst ζ ℓ n m} (h : Swaps I f v w τ) {ts : List Tree}
    {xs : Fin j → Expr ζ ℓ n} (hr : ReadsArgs I v ts xs) : ReadsArgs I w (ts.map (·.swap f)) fun i => (xs i).subst τ := by
  unfold ReadsArgs at *
  rw [show (List.ofFn fun i => (xs i).subst τ) = (List.ofFn xs).map (·.subst τ) by simp [List.map_ofFn, Function.comp_def]]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hr.imp fun t x h1 => by simpa using go_swap f t h h1

theorem ReadsForm.swap {I : Interp ζ ι.nlevels} {φ : RForm} : ∀ {n m : Nat} {v : Val ζ ι.nlevels n} {w : Val ζ ι.nlevels m}
    {τ : Subst ζ ι.nlevels n m} {f} {φ' : Form ζ ι.nlevels ι.ar n}, ReadsForm I v φ φ' → Swaps I f v w τ → φ.nums.Nodup →
    (∀ x a, v x = some a → ∀ y ∈ (swapAt f x).atoms, y.1 ∉ φ.nums) → ReadsForm I w (φ.swap f) (φ'.subst τ) := by
  induction φ with
  | const => intro n m v w τ f φ' h _ _ _; cases h; exact .const
  | recur k is =>
    intro n m v w τ f φ' h hs _ _
    cases h with
    | recur k h => exact .recur k (h.swap hs)
  | pi x φ ih =>
    intro n m v w τ f φ' h hs hn hf
    cases h with
    | @pi _ _ _ _ A φ' h1 h2 =>
    have h3 := go_swap f x.2 hs h1
    simp only [RForm.nums, List.nodup_cons, List.mem_cons, not_or] at hn hf
    refine .pi h3 (ih h2 (fun y a hy => ?_) hn.2 fun y a hy z hz => ?_)
    · by_cases hx : y = x
      · subst hx
        rw [pushVal_self'] at hy
        cases hy
        simp only [swapAt, Function.update_self, Option.getD_some, go]
        refine (pushVal_self' (y.1, y.2.swap f) w).trans ?_
        simp [Expr.subst]
      · rw [pushVal, ite_eq_right hx] at hy
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
        have h4 : swapAt (Function.update f x (some (.atom x.1 (x.2.swap f)))) y = swapAt f y := by
          simp [swapAt, Function.update_of_ne hx]
        rw [h4, go_congr I _ _ _ ([]) (pushVal_eq (k := x.1) (A := x.2.swap f) w fun h5 => (hf y b hb _ h5).1 rfl)]
        exact hs.up y _ hy
    · by_cases hx : y = x
      · subst hx
        simp only [swapAt, Function.update_self, Option.getD_some, Tree.atoms] at hz
        rcases hz with hz | hz
        · cases hz; exact hn.1
        · obtain ⟨u, b, h5, h6⟩ := swap_atoms f y.2 h1 z hz
          exact (hf u b h5 z h6).2
      · rw [pushVal, ite_eq_right hx] at hy
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
        simp only [swapAt, Function.update_of_ne hx] at hz
        exact (hf y b hb z hz).2

inductive OpensTo (t : Tree) : List (Nat × Tree) → Tree → Prop
  | nil : OpensTo t ([]) t
  | cons {xs : List (Nat × Tree)} {b : Tree} (x : Nat × Tree) :
    OpensTo t xs (.pi x.2 b) → x ∉ b.atoms → OpensTo t (x :: xs) (b.inst (.atom x.1 x.2))

theorem Ctx.self_nil (Δ : Ctx ζ ℓ n n) : Δ = .nil := by
  cases Δ with
  | nil => rfl
  | snoc Δ _ => have := Δ.le; omega

theorem OpensTo.reads {t u : Tree} {xs} (h : OpensTo t xs u) : ∀ {m : Nat} {Δ : Ctx ζ ℓ n m} {T}, m = n + xs.length →
    go I v ([]) t = some (Δ.pi T) → ∃ v' : Val ζ ℓ m, ReadsTele I v xs v' Δ ∧ go I v' ([]) u = some T := by
  induction h with
  | nil =>
    intro m Δ T hm ht
    obtain rfl : m = n := by simpa using hm
    obtain rfl := Ctx.self_nil Δ
    exact ⟨v, .nil, ht⟩
  | @cons xs b x _ hx ih =>
    intro m Δ T hm ht
    simp only [List.length_cons] at hm
    cases Δ with
    | nil => omega
    | snoc Δ A =>
      obtain ⟨v', h1, h2⟩ := ih (Δ := Δ) (T := .forallE A T) (by omega) ht
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h2
      obtain ⟨A', h3, b', h4, h5⟩ := h2
      cases h5
      exact ⟨pushVal x.1 x.2 v', .cons x h1 h3, (go_open I v' hx).trans h4⟩

theorem ReadsTele.length {xs : List (Nat × Tree)} {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m} (h : ReadsTele I v xs v' Δ) :
    m = n + xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_cons]; omega

theorem args_of_go {f : Tree} {i i' : Fin n} (hf : go I v ([]) f = some (.var i')) : ∀ {j : Nat} {ts : List Tree} {xs : Fin j → Expr ζ ℓ n},
    go I v ([]) (f.apps ts) = some ((Expr.var i).apps xs) → ReadsArgs I v ts xs := by
  intro j
  induction j with
  | zero =>
    intro ts xs h
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, t, rfl⟩
    · simp [ReadsArgs]
    · simp only [Tree.apps, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, go,
        Option.bind_eq_some_iff, Option.map_eq_some_iff, Expr.apps_zero] at h
      obtain ⟨_, _, _, _, h⟩ := h
      cases h
  | succ j ih =>
    intro ts xs h
    rw [Expr.apps_last] at h
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, t, rfl⟩
    · rw [Tree.apps, List.foldl_nil, hf] at h; cases h
    · simp only [Tree.apps, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, go,
        Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨g, h1, a, h2, h3⟩ := h
      cases h3
      have := ih h1
      unfold ReadsArgs at *
      rw [List.concat_eq_append, List.ofFn_succ_last]
      exact List.Forall₂.append this (.cons h2 .nil)

end Soulgem
