module

public import Soulgem.Theory.Blocks.Container

/-! Binders of a record opened one by one: the closed term reads as the telescope of its opened binders. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n m : Nat}

abbrev toAtom (x : Nat × Tree) : Tree := .atom x.1 x.2

def Tree.opens (ps : List Name) (ls : List RawLevel) (own σ : List (Nat × Tree)) (k : Nat) (t : Tree) : Tree :=
  t.fill ps ls (fun x => (own[x.1]?).map toAtom) (σ.map toAtom) k

structure Renames (ps : List Name) (ls : List RawLevel) (I₁ I₂ : Interp ζ ℓ) : Prop where
  lv : ∀ l : RawLevel, l.levelsIn ps → (l.subst ps ls).eval I₂.lv = l.eval I₁.lv
  const : I₁.const = I₂.const
  lit : I₁.lit = I₂.lit
  proj : I₁.proj = I₂.proj

structure SameVals (own σ : List (Nat × Tree)) (t : Tree) (v₁ v₂ : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)) : Prop where
  atoms : ∀ y ∈ t.atoms, ∃ z, own[y.1]? = some z ∧ v₁ y = v₂ z
  bound : ∀ i : Nat, bv[i]? = (σ[i]?).bind v₂

theorem SameVals.up {own σ : List (Nat × Tree)} {t : Tree} {v₁ v₂ : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)}
    (h : SameVals own σ t v₁ v₂ bv) : SameVals own σ t v₁.up v₂.up (bv.map Expr.wk) where
  atoms y hy := by
    obtain ⟨z, h1, h2⟩ := h.atoms y hy
    exact ⟨z, h1, by simp only [Val.up, h2]⟩
  bound i := by
    rw [List.getElem?_map, h.bound i]
    cases σ[i]? <;> rfl

theorem SameVals.sub {own σ : List (Nat × Tree)} {t u : Tree} {v₁ v₂ : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)}
    (h : SameVals own σ t v₁ v₂ bv) (hs : ∀ y ∈ u.atoms, y ∈ t.atoms) : SameVals own σ u v₁ v₂ bv :=
  ⟨fun y hy => h.atoms y (hs y hy), h.bound⟩

theorem SameVals.push {own σ : List (Nat × Tree)} {t : Tree} {v₁ v₂ : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)}
    (h : SameVals own σ t v₁ v₂ bv) {x : Nat × Tree} (hx : ∀ y ∈ own ++ σ, y ≠ x) :
    SameVals own (x :: σ) t v₁.up (pushVal x.1 x.2 v₂) (upBv bv) := by
  have old : ∀ z ∈ own ++ σ, pushVal x.1 x.2 v₂ z = v₂.up z := fun z hz => by
    rw [pushVal, ite_eq_right (hx z hz)]
  refine ⟨fun y hy => ?_, fun i => ?_⟩
  · obtain ⟨z, e1, e2⟩ := h.atoms y hy
    exact ⟨z, e1, by rw [old z (List.mem_append_left _ (List.mem_of_getElem? e1))]; simp only [Val.up, e2]⟩
  · cases i with
    | zero => simp [upBv, pushVal]
    | succ i =>
      simp only [upBv, List.getElem?_cons_succ, List.getElem?_map, h.bound i]
      cases hs : σ[i]? with
      | none => rfl
      | some z => simp [old z (List.mem_append_right _ (List.mem_of_getElem? hs)), Val.up]

theorem go_opens {ps : List Name} {ls : List RawLevel} {I₁ I₂ : Interp ζ ℓ} (hI : Renames ps ls I₁ I₂)
    {own σ : List (Nat × Tree)} (t : Tree) (hl : t.levelsIn ps) {n k : Nat} {v₁ v₂ : Val ζ ℓ n}
    {bs bv : List (Expr ζ ℓ n)} (hk : bs.length = k) (hm : SameVals own σ t v₁ v₂ bv) :
    go I₁ v₁ (bs ++ bv) t = go I₂ v₂ bs (t.opens ps ls own σ k) := by
  unfold Tree.opens
  induction t generalizing n k with
  | atom j A =>
    obtain ⟨z, h1, h2⟩ := hm.atoms (j, A) (by simp [Tree.atoms])
    simp only [go, Tree.fill, h1, Option.map_some, Option.getD_some, h2, toAtom]
  | bvar i =>
    simp only [Tree.fill]
    split
    · next hi => simp only [go]; exact List.getElem?_append_left (by omega)
    · next hi =>
      simp only [go]
      rw [List.getElem?_append_right (by omega), hk, hm.bound, List.getElem?_map]
      cases σ[i - k]? with
      | none =>
        simp only [Option.bind_none, Option.map_none, Option.getD_none, go]
        exact (List.getElem?_eq_none (by omega)).symm
      | some z => rfl
  | sort l => simp only [go, Tree.fill, hI.lv l hl]
  | const c us =>
    simp only [Tree.levelsIn, List.all_eq_true] at hl
    have hu : (us.map (·.subst ps ls)).map (·.eval I₂.lv) = us.map (·.eval I₁.lv) := by
      rw [List.map_map]
      exact List.map_congr_left fun u hu => hI.lv u (hl u hu)
    simp only [Tree.fill, go, hu, hI.const]
  | lit l => simp only [go, Tree.fill, hI.lit]
  | app a b iha ihb =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    simp only [Tree.fill, go, iha hl.1 hk (hm.sub fun _ h => .inl h), ihb hl.2 hk (hm.sub fun _ h => .inr h)]
  | lam A b hA hb | pi A b hA hb =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    have h1 := hb hl.2 (k := k + 1) (bs := upBv bs) (by simp [upBv, hk])
      ((hm.sub (u := b) fun _ h => .inr h).up)
    rw [← upBv_append] at h1
    simp only [Tree.fill, go, hA hl.1 hk (hm.sub fun _ h => .inl h), h1]
  | letE A a b hA ha hb =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    have h1 := hb hl.2 (k := k + 1) (bs := upBv bs) (by simp [upBv, hk])
      ((hm.sub (u := b) fun _ h => .inr h).up)
    rw [← upBv_append] at h1
    simp only [Tree.fill, go, hA hl.1.1 hk (hm.sub fun _ h => .inl (.inl h)),
      ha hl.1.2 hk (hm.sub fun _ h => .inl (.inr h)), h1]
  | proj S i e he =>
    simp only [Tree.levelsIn] at hl
    simp only [Tree.fill, go, he hl hk (hm.sub fun _ h => h), hI.proj]

inductive Unbinds (ps : List Name) (ls : List RawLevel) (own : List (Nat × Tree)) :
    List (Nat × Tree) → Tree → List (Nat × Tree) → Tree → Prop
  | nil {σ t} : Unbinds ps ls own σ t ([]) (t.opens ps ls own σ 0)
  | cons {σ A b x xs u} : A.opens ps ls own σ 0 = x.2 → (∀ y ∈ own ++ σ, y ≠ x) →
    Unbinds ps ls own (x :: σ) b xs u → Unbinds ps ls own σ (.pi A b) (x :: xs) u

theorem ReadsTele.split {I : Interp ζ ℓ} {v : Val ζ ℓ n} {xs : List (Nat × Tree)} : ∀ {ys : List (Nat × Tree)} {m : Nat}
    {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m}, ReadsTele I v (ys ++ xs) v' Δ →
    ∃ (j : Nat) (v₁ : Val ζ ℓ j) (Δ₁ : Ctx ζ ℓ n j) (Δ₂ : Ctx ζ ℓ j m), ReadsTele I v xs v₁ Δ₁ ∧ ReadsTele I v₁ ys v' Δ₂ ∧
      Δ = Δ₁ ++ Δ₂
  | [], _, _, _, h => ⟨_, _, _, .nil, h, .nil, rfl⟩
  | y :: ys, _, _, _, h => by
    cases h with
    | cons _ h ha =>
      obtain ⟨j, v₁, Δ₁, Δ₂, h1, h2, rfl⟩ := ReadsTele.split h
      exact ⟨j, v₁, Δ₁, Δ₂.snoc _, h1, .cons y h2 ha, rfl⟩

theorem ReadsTele.uncons {I : Interp ζ ℓ} {v : Val ζ ℓ n} {x : Nat × Tree} {xs : List (Nat × Tree)} {v' : Val ζ ℓ m}
    {Δ : Ctx ζ ℓ n m} (h : ReadsTele I v (x :: xs).reverse v' Δ) : ∃ (A : Expr ζ ℓ n) (Δ' : Ctx ζ ℓ (n + 1) m),
      go I v ([]) x.2 = some A ∧ ReadsTele I (pushVal x.1 x.2 v) xs.reverse v' Δ' ∧ Δ = Tele.snoc .nil A ++ Δ' := by
  rw [List.reverse_cons] at h
  obtain ⟨j, v₁, Δ₁, Δ₂, h1, h2, rfl⟩ := h.split
  cases h1 with
  | cons _ h1 ha =>
    cases h1
    exact ⟨_, Δ₂, ha, h2, rfl⟩

theorem Unbinds.reads {ps : List Name} {ls : List RawLevel} {I₁ I₂ : Interp ζ ℓ} (hI : Renames ps ls I₁ I₂)
    {own σ xs : List (Nat × Tree)} {t u : Tree} (h : Unbinds ps ls own σ t xs u) (hl : t.levelsIn ps) {n : Nat}
    {v₁ v₂ : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)} {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m} {e : Expr ζ ℓ m}
    (hm : SameVals own σ t v₁ v₂ bv) (hx : ReadsTele I₂ v₂ xs.reverse v' Δ) (he : go I₂ v' ([]) u = some e) :
    go I₁ v₁ bv t = some (Δ.pi e) := by
  induction h generalizing n with
  | nil =>
    cases hx
    have := go_opens hI _ hl (k := 0) (bs := []) rfl hm
    rw [List.nil_append] at this
    exact this.trans he
  | @cons σ A b x xs u hA hn _ ih =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    obtain ⟨A', Δ', h1, h2, h3⟩ := hx.uncons
    have h4 := go_opens hI A hl.1 (k := 0) (bs := []) rfl (hm.sub fun _ h => .inl h)
    rw [List.nil_append, hA, h1] at h4
    have hm' := (hm.sub (u := b) fun _ h => .inr h).push hn
    subst h3
    rw [Ctx.append_pi]
    simp only [go, h4, Option.bind_some, ih hl.2 hm' h2 he, Option.map_some]
    rfl

end Soulgem
