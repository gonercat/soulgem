module

public import Soulgem.Theory.Blocks.ExactRaw
public import Soulgem.Theory.Typing.Laws

/-! Binders of a member that equal those of the block up to conversion. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

theorem Tree.fill_consts (ps : List Name) (ls : List RawLevel) (σ : List Tree) (t : Tree) (k : Nat) :
    ∀ c ∈ (t.fill ps ls (fun _ => none) σ k).consts Φ, c ∈ t.consts Φ ∨ ∃ D ∈ σ, c ∈ D.consts Φ := by
  induction t generalizing k with
  | bvar i =>
    intro c hc
    simp only [Tree.fill] at hc
    split at hc
    · exact .inl hc
    · cases h : σ[i - k]? with
      | none => rw [h] at hc; exact .inl hc
      | some D => rw [h] at hc; exact .inr ⟨D, List.mem_of_getElem? h, hc⟩
  | atom | sort | const | lit => exact fun c hc => .inl hc
  | app a b iha ihb =>
    rintro c (hc | hc)
    exacts [(iha k c hc).imp_left .inl, (ihb k c hc).imp_left .inr]
  | lam A b hA hb | pi A b hA hb =>
    rintro c (hc | hc)
    exacts [(hA k c hc).imp_left .inl, (hb (k + 1) c hc).imp_left .inr]
  | letE A a b hA ha hb =>
    rintro c ((hc | hc) | hc)
    exacts [(hA k c hc).imp_left fun h => .inl (.inl h), (ha k c hc).imp_left fun h => .inl (.inr h),
      (hb (k + 1) c hc).imp_left .inr]
  | proj S i e he =>
    rintro c (hc | hc)
    exacts [.inl (.inl hc), (he k c hc).imp_left .inr]

theorem go_supp {ζ : Sigs} {ℓ : Nat} (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) (R : Set (Nat × Tree)) (t : Tree) :
    ∀ {n : Nat} {v : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)} {e}, go (interp B E pl lv) v bv t = some e →
    (∀ x a, v x = some a → (∀ c ∈ x.2.consts Φ, (pl c).isSome) ∧ (Tree.atom x.1 x.2).atoms ⊆ R) →
    (∀ c ∈ t.consts Φ, (pl c).isSome) ∧ t.atoms ⊆ R := by
  have up {n : Nat} {v : Val ζ ℓ n} (hv : ∀ x a, v x = some a →
      (∀ c ∈ x.2.consts Φ, (pl c).isSome) ∧ (Tree.atom x.1 x.2).atoms ⊆ R) (x a) (h : v.up x = some a) :
      (∀ c ∈ x.2.consts Φ, (pl c).isSome) ∧ (Tree.atom x.1 x.2).atoms ⊆ R := by
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp h
    exact hv x b hb
  induction t with
  | atom k A => exact fun h hv => hv (k, A) _ h
  | bvar | sort => exact fun _ _ => ⟨fun c hc => hc.elim, fun y hy => hy.elim⟩
  | const c us => exact fun h _ => ⟨consts_declared E pl lv (.const c us) ([]) _ h, fun y hy => hy.elim⟩
  | lit l => exact fun h _ => ⟨consts_declared E pl lv (.lit l) ([]) _ h, fun y hy => hy.elim⟩
  | app a b iha ihb =>
    intro n v bv e h hv
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    exact ⟨fun c hc => hc.elim ((iha h1 hv).1 c) ((ihb h2 hv).1 c), Set.union_subset (iha h1 hv).2 (ihb h2 hv).2⟩
  | lam A b hA hb | pi A b hA hb =>
    intro n v bv e h hv
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    exact ⟨fun c hc => hc.elim ((hA h1 hv).1 c) ((hb h2 (up hv)).1 c), Set.union_subset (hA h1 hv).2 (hb h2 (up hv)).2⟩
  | letE A a b hA ha hb =>
    intro n v bv e h hv
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, a', h2, b', h3, rfl⟩ := h
    exact ⟨fun c hc => hc.elim (fun hc => hc.elim ((hA h1 hv).1 c) ((ha h2 hv).1 c)) ((hb h3 (up hv)).1 c),
      Set.union_subset (Set.union_subset (hA h1 hv).2 (ha h2 hv).2) (hb h3 (up hv)).2⟩
  | proj S i e he =>
    intro n v bv r h hv
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, e', h2, rfl⟩ := h
    refine ⟨fun c hc => hc.elim (fun hc => ?_) ((he h2 hv).1 c), (he h2 hv).2⟩
    cases hc
    exact canProj_declared h1

namespace World

variable (w : World B)

def Full : Prop := ∀ x a, w.val x = some a → w.Sat (.atom x.1 x.2)

variable {w}

theorem Full.sat (hw : w.Full) {t : Tree} {e} (h : w.tr t = some e) : w.Sat t :=
  go_supp w.env w.place w.lv {x | w.HasType (.atom x.1 x.2) x.2} t h fun x a hx => hw x a hx

theorem HasType.value {x : Nat × Tree} {A} (h : w.HasType (.atom x.1 x.2) A) : ∃ a, w.val x = some a :=
  have ⟨a, _, h, _⟩ := h
  ⟨a, h⟩

theorem Full.push (hw : w.Full) {x : Nat × Tree} {A'} (hA : w.env[w.Γ] ⊢ A' typ) (hAt : w.tr x.2 = some A') (hx : w.val x = none) :
    (w.push x.1 x.2 hA).Full := by
  have hs := hw.sat hAt
  intro y a hy
  by_cases e : y = x
  · subst e
    have := w.push_sat (k := y.1) (b := .bvar 0) hA hAt hs ⟨fun c hc => hc.elim, fun z hz => hz.elim⟩ fun h => h.elim
    exact this
  · have hy' : Val.up w.val y = some a := (ite_eq_right (show ¬ y = (x.1, x.2) from e)).symm.trans hy
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp hy'
    have h1 := hw y b hb
    have h2 : (x.1, x.2) ∉ (Tree.atom y.1 y.2).atoms := fun h => by
      obtain ⟨a, ha⟩ := HasType.value (h1.2 _ h)
      rw [hx] at ha; cases ha
    refine ⟨h1.1, fun z hz => w.push_hasType hA ?_ ?_ (h1.2 z hz)⟩
    · rintro (h | h)
      · exact h2 (h ▸ hz)
      · exact h2 (Tree.atoms_trans hz h)
    · exact fun h => h2 (Tree.atoms_trans hz h)

theorem Full.opened (hw : w.Full) {ps ls} {σ : List (Nat × Tree)} (hσ : ∀ x ∈ σ, ∃ a, w.val x = some a) {t : Tree}
    (ht : t.atoms = ∅) (hc : w.Declares (t.consts Φ)) : w.Sat (t.opens ps ls ([]) σ 0) := by
  refine ⟨fun c h => ?_, fun y h => ?_⟩
  · rcases Tree.fill_consts ps ls (σ.map toAtom) t 0 c h with h | ⟨D, h1, h2⟩
    · exact hc c h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
      obtain ⟨a, ha⟩ := hσ x hx
      exact (hw x a ha).1 c h2
  · rcases Tree.fill_atoms ps ls (σ.map toAtom) t 0 y h with h | ⟨D, h1, h2⟩
    · rw [ht] at h; exact h.elim
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
      obtain ⟨a, ha⟩ := hσ x hx
      exact (hw x a ha).2 y h2

end World

inductive Binds (B : Blocks Φ) (ps : List Name) (ls : List RawLevel) : List (Nat × Tree) → Tree → List (Nat × Tree) → Prop
  | nil {σ} : Binds B ps ls σ (.sort .zero) ([])
  | cons {σ A b x xs} : (A.opens ps ls ([]) σ 0 = x.2 ∨
      ∃ l, Typed B (A.opens ps ls ([]) σ 0) (.sort l) ∧ EqF B (A.opens ps ls ([]) σ 0) x.2) → x ∉ σ →
    Binds B ps ls (x :: σ) b xs → Binds B ps ls σ (.pi A b) (x :: xs)

theorem TeleWF.cons_inv {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {P} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {Δ : Ctx ζ ℓ (n + 1) m}
    (h : TeleWF E P Γ (Tele.snoc .nil A ++ Δ)) : E[Γ] ⊢ A typ ∧ TeleWF E P (Γ.snoc A) Δ := by
  induction Δ with
  | nil =>
    cases h with
    | snoc _ h => exact ⟨h.imp fun _ h => h.2, .nil⟩
  | snoc Δ B ih =>
    cases h with
    | snoc h1 h2 =>
      refine ⟨(ih h1).1, .snoc (ih h1).2 ?_⟩
      have e : (Γ.snoc A) ++ Δ = Γ ++ (Tele.snoc .nil A ++ Δ) :=
        (congrArg (· ++ Δ) (show Γ.snoc A = Γ ++ Tele.snoc .nil A from rfl)).trans
          (Tele.append_assoc Γ (Tele.snoc .nil A) Δ)
      rw [e]
      exact h2

theorem Binds.reads {ps : List Name} {ls : List RawLevel} {σ xs : List (Nat × Tree)} {f : Tree} (h : Binds B ps ls σ f xs) :
    ∀ (w : World B) {I₁ : Interp w.ζ w.ℓ} (_ : Renames ps ls I₁ (interp B w.env w.place w.lv)) (_ : f.levelsIn ps)
      (_ : f.atoms = ∅) (_ : w.Declares (f.consts Φ)) {v₁ : Val w.ζ w.ℓ w.n} {bv : List (Expr w.ζ w.ℓ w.n)}
      (_ : SameVals ([]) σ f v₁ w.val bv) (_ : w.Full) (_ : ∀ x, (∃ a, w.val x = some a) ↔ x ∈ σ)
      {m : Nat} {v' : Val w.ζ w.ℓ m} {Δ : Ctx w.ζ w.ℓ w.n m}
      (_ : ReadsTele (interp B w.env w.place w.lv) w.val xs.reverse v' Δ) (_ : TeleWF w.env (fun _ => True) w.Γ Δ),
      ∃ Θ : Ctx w.ζ w.ℓ w.n m, go I₁ v₁ bv f = some (Θ.pi .prop) ∧ TeleEq w.env w.Γ Δ Θ := by
  induction h with
  | nil =>
    intro w I₁ _ _ _ _ v₁ bv _ _ _ m v' Δ hx _
    cases hx
    exact ⟨.nil, rfl, .nil⟩
  | @cons σ A b x xs hD hn _ ih =>
    intro w I₁ hI hl ha hc v₁ bv hm hw hσ m v' Δ hx hΔ
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    obtain ⟨ha1, ha2⟩ := Set.union_empty_iff.mp ha
    obtain ⟨A', Δ', h1, h2, rfl⟩ := hx.uncons
    obtain ⟨hA, hΔ'⟩ := TeleWF.cons_inv hΔ
    have hsD := hw.opened (ps := ps) (ls := ls) (fun x h => (hσ x).mpr h) ha1 fun c h => hc c (.inl h)
    obtain ⟨D', h4, u, h5⟩ : ∃ D', w.tr (A.opens ps ls ([]) σ 0) = some D' ∧ ∃ u, w.env[w.Γ] ⊢ A' ≡ D' : .sort u := by
      rcases hD with hD | ⟨l, hT, hE⟩
      · exact ⟨A', by rw [hD]; exact h1, hA⟩
      · obtain ⟨D', s, e1, e2, e3⟩ := hT.2 w hsD
        cases e2
        obtain ⟨u, hu⟩ := hA
        exact ⟨D', e1, _, (hE w hsD (hw.sat h1) D' A' _ _ e1 h1 e3 hu).symm⟩
    have h6 := go_opens hI A hl.1 (k := 0) (bs := []) rfl (hm.sub (u := A) fun _ h => .inl h)
    have hx0 : w.val x = none := by
      cases h : w.val x with
      | none => rfl
      | some a => exact absurd ((hσ x).mp ⟨a, h⟩) hn
    obtain ⟨Θ, h7, h8⟩ := ih (w.push x.1 x.2 hA) hI hl.2 ha2 (fun c h => hc c (.inr h))
      ((hm.sub (u := b) fun _ h => .inr h).push fun y hy e => hn (e ▸ hy)) (hw.push hA h1 hx0) (fun y => by
        rw [List.mem_cons, ← hσ y]
        by_cases e : y = x
        · subst e; simp [World.push, pushVal]
        · have : pushVal x.1 x.2 w.val y = Val.up w.val y := ite_eq_right e
          simp only [World.push, this, e, false_or, Val.up]
          cases w.val y <;> simp) h2 hΔ'
    change Ctx w.ζ w.ℓ (w.n + 1) m at Θ
    refine ⟨Tele.snoc .nil D' ++ Θ, ?_, TeleEq.append (.snoc .nil ⟨u, h5⟩) h8⟩
    rw [List.nil_append] at h6
    rw [Ctx.append_pi]
    have h9 : go I₁ v₁.up (upBv bv) b = some (Θ.pi .prop) := h7
    simp only [go, h6.trans h4, Option.bind_some, h9, Option.map_some]
    rfl

section

variable {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig}

def World.atLevels {ℓ : Nat} (hE : Builds B E pl) (lv : Name → Level ℓ) : World B where
  env := E
  place := pl
  builds := hE
  Γ := .nil
  ctxWF := .nil
  lv := lv
  val := noVal

theorem Binds.sameParams (hE : Builds (theBlocks Φ) E pl) {J : Inductive ζ ι} {ps lps : List Name} {P : List (Nat × Tree)} {t f r : Tree}
    (hps : ps.Nodup ∧ ps.length = ι.nlevels) (hl : lps.Nodup ∧ lps.length = ι.nlevels)
    (hc : t.cut ι.nparams = some (f, r)) (hf : f.levelsIn ps) (ht : t.atoms = ∅) (hd : ∀ c ∈ f.consts Φ, (pl c).isSome)
    (h : Binds (theBlocks Φ) ps (lps.map .param) ([]) f P) {v₀ : Val ζ ι.nlevels ι.nparams}
    (hP : ReadsTele (interp (blockTerms Φ) E pl (levelAt lps)) noVal P.reverse v₀ J.params)
    (hJ : TeleWF E (fun _ => True) .nil J.params) : SameParams Φ E pl J ps t := by
  obtain ⟨Θ, h1, h2⟩ := h.reads (World.atLevels hE (levelAt lps)) (renames_levelAt hps.1 hps.2 hl.1 hl.2) hf
    (Tree.cut_atoms hc ht) hd (v₁ := noVal) (bv := [])
    ⟨fun y hy => by rw [Tree.cut_atoms hc ht] at hy; exact hy.elim, fun i => by simp⟩
    (fun x a h => by cases h) (fun x => ⟨fun h => h.elim fun a h => (by cases h), fun h => (by cases h)⟩) hP hJ
  exact ⟨f, r, Θ, hc, by rw [readAt, ite_eq_left ⟨hf, hps⟩]; exact h1, h2⟩

end

end Soulgem
