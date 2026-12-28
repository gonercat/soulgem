module

public import Soulgem.Rules.Truth.Rec
public import Soulgem.Rules.Truth.Loc

/-! What the rules for inductive types say about the model. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

theorem telTy_iff {Δ : Tele} {ρ : Nat → M.V} : TelTy I v ρ Δ ↔ ∀ i A xs, Δ[i]? = some A →
    TelSat I v ρ (Δ.take i) xs → Ty (val I v A (ext ρ xs)) := by
  induction Δ generalizing ρ with
  | nil => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ => trivial⟩
  | cons A Δ ih =>
    constructor
    · rintro ⟨h1, h2⟩ i B xs hB hx
      cases i with
      | zero => cases hB; cases hx; exact h1
      | succ i => obtain ⟨x, ys, rfl, hx, hy⟩ := hx; exact ih.1 (h2 x hx) i B ys hB hy
    · intro h
      exact ⟨h 0 A [] rfl rfl, fun x hx => ih.2 fun i B ys hB hy => h (i + 1) B (x :: ys) hB ⟨x, ys, rfl, hx, hy⟩⟩

theorem shift_cons {A : Term} {Δ : Tele} {m k : Nat} : Tele.shift (A :: Δ) m k = A.shift m k :: Tele.shift Δ m (k + 1) := by
  simp only [Tele.shift, List.mapIdx_cons, Nat.add_zero, List.cons.injEq, true_and]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_mapIdx]
  rw [show k + (i + 1) = k + 1 + i by omega]

theorem ext_snoc {ρ : Nat → M.V} {ys : List M.V} {x : M.V} : cons x (ext ρ ys) = ext ρ (ys ++ [x]) := by
  rw [ext_append]; rfl

section
variable {ρ : Nat → M.V} {xs : List M.V}

theorem piT_shift {Δ : Tele} {ys : List M.V} {B : List M.V → M.V} :
    piT I v (ext (ext ρ xs) ys) (Tele.shift Δ xs.length ys.length) B = piT I v (ext ρ ys) Δ B := by
  induction Δ generalizing ys B with
  | nil => rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine Pi_congr (val_shift_ext rfl rfl) fun x _ => ?_
    have := ih (ys := ys ++ [x]) (B := fun xs => B (x :: xs))
    rwa [← ext_snoc, ← ext_snoc, List.length_append] at this

theorem telSat_shift {Δ : Tele} {ys zs : List M.V} :
    TelSat I v (ext (ext ρ xs) ys) (Tele.shift Δ xs.length ys.length) zs ↔ TelSat I v (ext ρ ys) Δ zs := by
  induction Δ generalizing ys zs with
  | nil => exact .rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine exists_congr fun x => exists_congr fun zs => and_congr_right fun _ =>
      and_congr (by rw [val_shift_ext rfl rfl]) ?_
    have := ih (ys := ys ++ [x]) (zs := zs)
    rwa [← ext_snoc, ← ext_snoc, List.length_append] at this

theorem telTy_shift {Δ : Tele} {ys : List M.V} :
    TelTy I v (ext (ext ρ xs) ys) (Tele.shift Δ xs.length ys.length) ↔ TelTy I v (ext ρ ys) Δ := by
  induction Δ generalizing ys with
  | nil => exact .rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine and_congr (by rw [val_shift_ext rfl rfl]) ?_
    rw [val_shift_ext rfl rfl]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    have := ih (ys := ys ++ [x])
    rwa [← ext_snoc, ← ext_snoc, List.length_append] at this

end

/-! ### Arguments of a well-typed application -/

/-- A function of type `T` takes the arguments `as` to a value of type `T'`. -/
inductive Spine : M.V → List M.V → M.V → Prop
  | nil {T} : Spine T [] T
  | cons {T A a T'} {B : M.V → M.V} {as : List M.V} : T = Pi A B → a ∈ A → Spine (B a) as T' → Spine T (a :: as) T'

theorem one_not_trace : ¬ Trace (one : M.V) := fun h =>
  Raw.empty_not_pair (h empty ((mem_code_raw (Raw.single_top Raw.Top.empty)).2 (.inl rfl)))

theorem one_ne_empty : (one : M.V) ≠ empty := code_ne (Raw.single_top Raw.Top.empty)

theorem one_mem_U {k : Nat} (hk : k ≤ M.N) : (one : M.V) ∈ U k := U_mono hk (Nat.zero_le _) (mem_U_zero.2 (.inr rfl))

open Classical in
/-- A function can be changed at one argument. -/
theorem Pi_update {A f a y : M.V} {B : M.V → M.V} (hf : f ∈ Pi A B) (ha : a ∈ A) (hy : y ∈ B a) :
    ∃ g ∈ Pi A B, ap g a = y := by
  obtain ⟨hA, hB, _⟩ := mem_Pi.1 hf
  have h : ∀ x ∈ A, (if x = a then y else ap f x) ∈ B x := fun x hx => by
    split
    · rename_i e; exact e ▸ hy
    · exact ap_mem_Pi hf hx
  refine ⟨_, Lam_mem_Pi hA hB h, ?_⟩
  rw [ap_Lam hA.1 (fun x hx => .of_mem (h x hx) (hB x hx).1) ha, ite_eq_left rfl]

theorem Spine.nonempty {T T' f : M.V} {as : List M.V} (h : Spine T as T') (hf : f ∈ T)
    (hT : ∃ y ∈ T', y ≠ empty) : ∃ g ∈ T, g ≠ empty := by
  induction h generalizing f with
  | nil => exact hT
  | cons e ha _ ih =>
    subst e
    obtain ⟨y, hy, hne⟩ := ih (ap_mem_Pi hf ha) hT
    obtain ⟨g, hg, e⟩ := Pi_update hf ha hy
    exact ⟨g, hg, fun h => hne (by rw [← e, h, ap_empty])⟩

/-- Equal sets of functions have the same codomain at a common argument. -/
theorem Pi_codomain {A A' f a : M.V} {B B' : M.V → M.V} (h : Pi A B = Pi A' B') (hf : f ∈ Pi A B) (ha : a ∈ A)
    (ha' : a ∈ A') : B a = B' a := by
  refine ext' ((mem_Pi.1 hf).2.1 a ha) ((mem_Pi.1 (h ▸ hf)).2.1 a ha') fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Pi_update hf ha hy
    exact ap_mem_Pi (h ▸ hg) ha'
  · obtain ⟨g, hg, rfl⟩ := Pi_update (h ▸ hf) ha' hy
    exact ap_mem_Pi (h ▸ hg) ha

/-- The arguments of a function on a telescope that lead to a universe satisfy the telescope. -/
theorem Spine.telSat {Δ : Tele} {ρ : Nat → M.V} {C : List M.V → M.V} {T' f : M.V} {as : List M.V}
    (h : Spine (piT I v ρ Δ C) as T') (hf : f ∈ piT I v ρ Δ C) (hC : ∀ xs, TelSat I v ρ Δ xs → one ∈ C xs)
    (hT : one ∈ T') : TelSat I v ρ Δ as ∧ T' = C as := by
  have hne : ∃ y ∈ T', y ≠ empty := ⟨_, hT, one_ne_empty⟩
  induction Δ generalizing ρ C f as with
  | nil =>
    cases as with
    | nil => cases h; exact ⟨rfl, rfl⟩
    | cons a as =>
      cases h with
      | cons e =>
        have h0 : one ∈ piT I v ρ [] C := hC [] rfl
        rw [e] at h0
        exact (one_not_trace (Pi_trace h0).1).elim
  | cons A Δ ih =>
    cases as with
    | nil => cases h; exact (one_not_trace (Pi_trace hT).1).elim
    | cons a as =>
      cases h with
      | @cons _ A' _ _ B' _ e ha h1 =>
        have hT₀ : Pi (val I v A ρ) (fun x => piT I v (OwnTheory.cons x ρ) Δ fun xs => C (x :: xs)) = Pi A' B' := e
        have hf : f ∈ Pi (val I v A ρ) (fun x => piT I v (OwnTheory.cons x ρ) Δ fun xs => C (x :: xs)) := hf
        have hf' := hT₀ ▸ hf
        have ha' : a ∈ val I v A ρ := by
          obtain ⟨y, hy, hy0⟩ := h1.nonempty (ap_mem_Pi hf' ha) hne
          obtain ⟨g, hg, rfl⟩ := Pi_update hf' ha hy
          exact ap_dom (hT₀ ▸ hg) hy0
        have hc := Pi_codomain hT₀ hf ha' ha
        rw [← hc] at h1
        obtain ⟨h2, h3⟩ := ih h1 (ap_mem_Pi hf ha') (fun xs hx => hC _ ⟨a, xs, rfl, ha', hx⟩)
        exact ⟨⟨a, as, rfl, ha', h2⟩, h3⟩
end

section
variable {E : Env} {n : Nat}

/-- `T` is a type of `e` given by the rule for the head symbol of `e`, or converts to one. -/
def Gen [Bd] (m : Nat) (E : Env) (n : Nat) (Γ : Ctx) (T : Term) : Term → Prop
  | .app f a => ∃ A B, HTb Bd.H m E n Γ f (.pi A B) ∧ HTb Bd.H m E n Γ a A ∧ (B.inst a = T ∨ DEb Bd.H m E n Γ (B.inst a) T)
  | .var i => ∃ A, Γ[i]? = some A ∧ (A.shift (i + 1) 0 = T ∨ DEb Bd.H m E n Γ (A.shift (i + 1) 0) T)
  | .const c ls => ∃ k ∈ E.consts, k.name = c ∧ ls.length = k.univs ∧
      (k.type.instL ls = T ∨ DEb Bd.H m E n Γ (k.type.instL ls) T)
  | _ => True

variable [Bd] {m : Nat}

theorem hasType_gen {Γ : Ctx} {e T : Term} : HTb Bd.H m E n Γ e T → Gen m E n Γ T e
  | .var h => ⟨_, h, .inl rfl⟩
  | .const h h' _ _ => ⟨_, h, rfl, h', .inl rfl⟩
  | .app hf ha => ⟨_, _, hf, ha, .inl rfl⟩
  | .conv he hT => by
    have h := hasType_gen he
    have tr {A B : Term} (h : A = B ∨ DEb Bd.H m E n Γ A B) (hT : DEb Bd.H m E n Γ B T) : A = T ∨ DEb Bd.H m E n Γ A T :=
      .inr (h.elim (fun h => h ▸ hT) fun h => h.trans hT)
    cases e with
    | var => exact h.imp fun _ h => ⟨h.1, tr h.2 hT⟩
    | const => exact h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, tr h.2.2.2 hT⟩
    | app => obtain ⟨A, B, h1, h2, h3⟩ := h; exact ⟨A, B, h1, h2, tr h3 hT⟩
    | _ => trivial
  | .sort _ _ | .lam _ _ _ | .pi _ _ _ _ | .letE _ _ _ | .proj _ _ _ _ | .proofProj _ _ _ _ _ _ | .lit _ => trivial

theorem app_inv {Γ : Ctx} {f a T : Term} (h : HTb Bd.H m E n Γ (.app f a) T) : Gen m E n Γ T (.app f a) := hasType_gen h
theorem var_inv {Γ : Ctx} {i : Nat} {T : Term} (h : HTb Bd.H m E n Γ (.var i) T) : Gen m E n Γ T (.var i) := hasType_gen h
theorem const_inv {Γ : Ctx} {c : Name} {ls : List Level} {T : Term} (h : HTb Bd.H m E n Γ (.const c ls) T) :
    Gen m E n Γ T (.const c ls) := hasType_gen h

variable {𝓘 : Itps.{u}} (h : Models E 𝓘) (v : Nat → Nat) (hv : Room m v)
include h hv

theorem conv_val {Γ : Ctx} {A T : Term} (hT : A = T ∨ DEb Bd.H m E n Γ A T) :
    Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ → val (𝓘 M) v A ρ = val (𝓘 M) v T ρ :=
  hT.elim (fun e => .of_all fun _ _ _ => e ▸ rfl) (defEq_sound h v hv)

theorem spine_of_typed {Γ : Ctx} {as : List Term} {f T : Term} (ht : HTb Bd.H m E n Γ (f.apps as) T) :
    ∃ T₀, HTb Bd.H m E n Γ f T₀ ∧ Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ →
      Spine (val (𝓘 M) v T₀ ρ) (as.map (val (𝓘 M) v · ρ)) (val (𝓘 M) v T ρ) := by
  induction as generalizing f with
  | nil => exact ⟨T, ht, .of_all fun _ _ _ => .nil⟩
  | cons a as ih =>
    obtain ⟨T₁, h1, h2⟩ := ih ht
    obtain ⟨A, B, h3, h4, h5⟩ := app_inv h1
    refine ⟨_, h3, ((h2.and (hasType_sound h v hv h4)).and (conv_val h v hv h5)).mono fun M hM ρ hρ => ?_⟩
    refine .cons (B := fun x => val (𝓘 M) v B (cons x ρ)) rfl (hM.1.2 ρ hρ).2 ?_
    have := hM.2 ρ hρ
    rw [val_inst] at this
    rw [this]; exact hM.1.1 ρ hρ

/-! ### Blocks -/

def famTele (B : Block) : Tele := B.fams.mapIdx fun j f => (B.famType f).shift j 0

omit [Bd] h hv in
theorem ctorCtx_eq {B : Block} {c : Ctor} {p : Nat} :
    B.ctorCtx c p = ((c.fields.take p).map (·.type)).reverse ++ ((famTele B).reverse ++ (B.params.reverse ++ [])) := by
  simp only [Block.ctorCtx, famTele, List.reverse_append, List.append_nil]
end

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {B : Block} {ρ : Nat → M.V}

theorem famType_Ty {f : Family} (hN : B.level.eval v + 2 ≤ M.N) (hi : TelTy I v ρ f.indices) :
    Ty (val I v (B.famType f) ρ) := by
  rw [Block.famType, val_pis]
  exact piT_Ty hi fun _ _ => U_Ty (k := B.level.eval v + 1) (by omega) (U_mem_U (by omega))

theorem famTele_get {j : Nat} {A : Term} (h : (famTele B)[j]? = some A) :
    ∃ f, B.fams[j]? = some f ∧ A = (B.famType f).shift j 0 := by
  simp only [famTele, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  exact h.imp fun f h => ⟨h.1, h.2.symm⟩

theorem famTele_ty (hN : B.level.eval v + 2 ≤ M.N)
    (hi : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → TelTy I v ρ f.indices) : TelTy I v ρ (famTele B) := by
  refine telTy_iff.2 fun j A xs hA hx => ?_
  obtain ⟨f, hf, rfl⟩ := famTele_get hA
  have hl := hx.length
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at hl
  rw [val_shift_ext0 hl.symm]
  exact famType_Ty hN (hi j f hf)

theorem famTele_sat {Fs : List M.V} (hF : FamOK I v B ρ Fs) : TelSat I v ρ (famTele B) Fs := by
  refine telSat_iff.2 ⟨by rw [hF.1, famTele, List.length_mapIdx], fun j A F hA hF' => ?_⟩
  obtain ⟨f, hf, rfl⟩ := famTele_get hA
  have hj := (List.getElem?_eq_some_iff.1 hF').1
  rw [val_shift_ext0 (by rw [List.length_take]; omega), Block.famType, val_pis]
  exact hF.2 j f F hf hF'
end

end OwnTheory
