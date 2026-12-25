module

public import Soulgem.Theory.Blocks.Nested
public import Metalean.Typing.Inductive.Hypotheses

/-! Readings of telescopes from facts about the types of their variables, and existence of the forms. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}

theorem Fits.top (hE : EnvWF E) (hp : TypedTele (typing E) .nil I.params) (hI : E[I.ctx] ⊢ ok)
    (hf : ∀ s c f, E[I.ctx ++ I.types.tele s c f.val f.isLt.le] ⊢ I.types.type s c f : .sort (I.types.fieldLevel s c f))
    (ht : ∀ s c i, ∃ t, E[I.ctx ++ I.types.tele s c _ le_rfl] ⊢ I.types.target s c i : t)
    (hins : ∀ g, IndArgsEq E I.ctx (I.inst g) (I.inst g))
    (hlev : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level) (g : ι.Grp) :
    Fits E I (by cases g <;> simp [Inductive.amb]) (I.ambCtx g) (Inductive.ambRoles g) g (I.group E g) Subst.id := by
  have hP : E[I.params] ⊢ ok := (TypedTele.teleWF hp).ctxWF
  have hok s c k hk : E[I.ctx ++ I.types.tele s c k hk] ⊢ ok :=
    (TeleWF.ofEntries (P := fun _ => True) fun i => ⟨_, trivial, hf s c (i.castLE hk)⟩).appendCtxWF hI
  have hnf : ∀ (v : Var ι.nparams) φ, (Role.param v : Role ζ ι ι.nparams) ≠ .field φ := nofun
  have hclose : I.close E (Roles.bind (.param : Roles ζ ι ι.nparams) none) = Subst.id := by
    rw [close_bind]
    funext v
    cases v using Fin.addCases with
    | left v => exact Fin.append_left _ _ v
    | right s => exact Fin.append_right _ _ s
  cases g with
  | none =>
    refine ⟨hnf, fun w => rfl, ?_, hf, ht, hok, hok, fun s c k hk => ?_, ?_⟩
    · exact hclose ▸ SubstWF.id hI
    · rw [Subst.liftN_id, Subst.liftN_id]
      exact .id (hok s c k hk)
    · rw [Subst.liftN_id]
      have he : (Inductive.embed ζ ι none 0) = Subst.id := by funext v; rfl
      rw [he]
      refine ⟨hI, .id hI, .id hI, fun v w hv => ?_, fun v k hv => ?_⟩
      · cases v using Fin.addCases with
        | left v => rw [Roles.bind_cast] at hv; cases hv; rfl
        | right s => rw [Roles.bind_new] at hv; cases hv
      · cases v using Fin.addCases with
        | left v => rw [Roles.bind_cast] at hv; cases hv
        | right s =>
          rw [Roles.bind_new] at hv
          cases hv
          have := hI.var (s.natAdd ι.nparams)
          rw [Inductive.ctx, Group.fams, Ctx.get_append_ofTypes] at this
          refine this.castTy ?_
          rw [← Expr.subst_wkN, Ctx.pi_subst]
          rfl
  | some g =>
    have hnf' : ∀ v φ, (Inductive.ambRoles (ζ := ζ) (some g : ι.Grp)) v ≠ .field φ := by
      intro v φ
      cases v using Fin.addCases with
      | left v =>
        rw [show Inductive.ambRoles (ζ := ζ) (some g : ι.Grp) (v.castAdd _) = .param v from Roles.bind_cast _ _ v]
        nofun
      | right s =>
        rw [show Inductive.ambRoles (ζ := ζ) (some g : ι.Grp) (Fin.natAdd _ s) = .type ⟨none, s⟩ from
          Roles.bind_new .param (none : ι.Grp) s]
        nofun
    have hc : I.close E (Inductive.ambRoles (some g : ι.Grp)) = Subst.id := hclose
    have := Fits.open (hm := Nat.le_add_right _ _) hE hI hins hlev hI hnf' (fun w => Roles.bind_cast _ _ w)
      (hc ▸ SubstWF.id hI) (hins g) (by rw [hc, IndArgs.subst_id]; exact hins g)
    rwa [hc] at this

theorem Ctx.ofEntries_proj {ℓ n k : Nat} (Δ : Ctx ζ ℓ n (n + k)) : (Ctx.ofEntries fun i : Fin k => Δ.proj i) = Δ :=
  Ctx.ext _ _ fun i => by simp

end Metalean

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {S : Skel}

theorem OpensTo.back {I : Interp ζ ℓ} {v : Val ζ ℓ n} {t u : Tree} {xs} (h : OpensTo t xs u) : ∀ {m : Nat} {Δ : Ctx ζ ℓ n m} {T}
    {v' : Val ζ ℓ m}, ReadsTele I v xs v' Δ → go I v' ([]) u = some T → go I v ([]) t = some (Δ.pi T) := by
  induction h with
  | nil => intro m Δ T v' hr hu; cases hr; exact hu
  | @cons xs b x _ hx ih =>
    intro m Δ T v' hr hu
    cases hr with
    | @cons _ _ w Δ A _ hr hA =>
    have h1 : go I w ([]) (.pi x.2 b) = some (.forallE A T) := by
      simp only [go, hA, ← go_open I w hx, hu, Option.bind_some, Option.map_some]
    have h2 := ih hr h1
    exact h2

def RForm.Arity (ar : Nat × Nat → Option Nat) : RForm → Prop
  | .const => True
  | .pi _ φ => φ.Arity ar
  | .recur k is => ar k = some is.length

namespace Scope

variable {v : Val ζ ι.nlevels n} {L : Locals} {R : Roles ζ ι n} {Γ : Ctx ζ ι.nlevels 0 n} {lv : Name → Level ι.nlevels}

theorem build (hE : Builds (theBlocks Φ) E pl) (h : Scope (interp (theBlocks Φ) E pl lv) E Γ v L R) :
    ∀ {zs : Locals} {k : Nat} {R' : Roles ζ ι (n + k)}, zs.length = k → L.Extends zs →
      (∀ z ∈ zs, (∃ l, Typed (theBlocks Φ) z.1.2 (.sort l)) ∧ ∀ c ∈ z.1.2.consts Φ, (pl c).isSome) →
      (∀ i r, RRole.Is r (R i) → RRole.Is r (R' (i.castAdd k))) →
      (∀ (j : Fin k) z, zs[k - 1 - j.val]? = some z → z.2.Is (R' (j.natAdd n))) →
      ∃ (v' : Val ζ ι.nlevels (n + k)) (Δ : Ctx ζ ι.nlevels n (n + k)),
        ReadsTele (interp (theBlocks Φ) E pl lv) v (zs.map Prod.fst) v' Δ ∧ TypedTele (typing E) Γ Δ ∧
          Scope (interp (theBlocks Φ) E pl lv) E (Γ ++ Δ) v' (zs ++ L) R' ∧
          ∀ (j : Fin k) z l, zs[k - 1 - j.val]? = some z → Typed (theBlocks Φ) z.1.2 (.sort l) →
            E[Γ ++ Ctx.ofEntries fun i : Fin j.val => Δ.proj (i.castLE j.isLt.le)] ⊢ Δ.proj j : .sort (l.eval lv)
  | [], k, R', hk, _, _, hR, _ => by
    obtain rfl : 0 = k := hk
    refine ⟨v, .nil, .nil, .nil, ⟨h.wf, fun x r hx => ?_, h.types⟩, fun j => j.elim0⟩
    obtain ⟨i, h1, h2, h3⟩ := h.sees x r hx
    exact ⟨i, h1, hR i r h2, h3⟩
  | z :: zs, 0, R', hk, _, _, _, _ => by simp at hk
  | z :: zs, k + 1, R', hk, ⟨hz, hf, hh⟩, ht, hR, hn => by
    let R₀ : Roles ζ ι (n + k) := fun i => (R' i.castSucc).subst (Subst.id.extend .prop)
    obtain ⟨v₁, Δ, h1, h2, h3, h8⟩ := build hE h (R' := R₀) (by simpa using hk) hz (fun y hy => ht y (List.mem_cons_of_mem _ hy))
      (fun i r hi => (RRole.is_subst _).mpr (hR i r hi)) (fun j y hy => (RRole.is_subst _).mpr (hn j.castSucc y (by
        rw [show k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 by simp; omega]; exact hy)))
    obtain ⟨⟨l, h4⟩, h5⟩ := ht z List.mem_cons_self
    obtain ⟨A, h6, h7⟩ := h3.typed_sort hE ⟨h5, hh⟩ h4
    refine ⟨pushVal z.1.1 z.1.2 v₁, Δ.snoc A, .cons _ h1 h6, .snoc h2 ⟨_, h7⟩,
      h3.push hf hh h6 ⟨_, h7⟩ (fun i r hi => (RRole.is_subst _).mp hi) (hn (Fin.last k) z (by simp)), fun j y l' hy hl => ?_⟩
    cases j using Fin.lastCases with
    | last =>
      obtain rfl : z = y := by simpa using hy
      obtain ⟨A', h9, h10⟩ := h3.typed_sort hE ⟨h5, hh⟩ hl
      cases h6.symm.trans h9
      have e : (Ctx.ofEntries fun i : Fin k => (Δ.snoc A).proj (i.castLE (Nat.le_succ k))) = Δ :=
        (congrArg Ctx.ofEntries (funext fun i => Ctx.proj_castSucc Δ A i)).trans (Ctx.ofEntries_proj Δ)
      rw [Ctx.proj_last]
      exact e.symm ▸ h10
    | cast j =>
      rw [show k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 by simp; omega] at hy
      have e : (fun i : Fin j.val => (Δ.snoc A).proj (i.castLE j.castSucc.isLt.le)) = fun i : Fin j.val => Δ.proj (i.castLE j.isLt.le) :=
        funext fun i => Ctx.proj_castSucc Δ A (i.castLE j.isLt.le)
      rw [Ctx.proj_castSucc]
      exact (congrArg (fun ts => E[Γ ++ Ctx.ofEntries ts] ⊢ Δ.proj j : .sort (l'.eval lv)) e).mpr (h8 j y l' hy hl)

theorem form_exists (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome) {F : Nat → Nat → Option Tree}
    {opens : Nat → List Tree → Prop} {ar : Nat × Nat → Option Nat} (har : ∀ k j, ar k = some j → ∃ k' : ι.Cls, clsNo k' = k ∧ ι.ar k' = j)
    {φ : RForm} : ∀ {n m : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {w : Val ζ ι.nlevels n} {L : Locals} {R : Roles ζ ι n} {t : Tree}
      {vK : Val ζ ι.nlevels m} {τ : Subst ζ ι.nlevels m n}, Scope (interp (theBlocks Φ) E pl lv) E Γ w L R →
      (∀ x r, (x, r) ∈ L → r.Fixed → ∃ a, vK x = some a ∧ w x = some (a.subst τ)) →
      φ.Holds (theBlocks Φ) D F opens L t → φ.Arity ar → ∃ φ', ReadsForm (interp (theBlocks Φ) E pl lv) vK φ φ' := by
  have pull {n m : Nat} {w : Val ζ ι.nlevels n} {L : Locals} {vK : Val ζ ι.nlevels m} {τ : Subst ζ ι.nlevels m n}
      (hp : ∀ x r, (x, r) ∈ L → r.Fixed → ∃ a, vK x = some a ∧ w x = some (a.subst τ)) {t : Tree} (ht : L.Over RRole.Fixed t) {e}
      (h : go (interp (theBlocks Φ) E pl lv) w ([]) t = some e) :
      ∃ a, go (interp (theBlocks Φ) E pl lv) vK ([]) t = some a ∧ e = a.subst τ := by
    refine go_pull _ t (bv := []) (fun x hx e he => ?_) h
    obtain ⟨r, h1, h2⟩ := ht.2 x hx
    obtain ⟨a, h3, h4⟩ := hp x r h1 h2
    exact ⟨a, h3, Option.some.inj (he.symm.trans h4)⟩
  induction φ with
  | const => exact fun _ _ _ _ => ⟨_, .const⟩
  | pi x φ ih =>
    intro n m Γ w L R t vK τ h hp hφ hA
    obtain ⟨b, h1, h3, h4, _, h5⟩ := hφ
    obtain ⟨_, hT⟩ := h1.typed
    obtain ⟨p, _, hp', _, hp''⟩ := h.typed hE (h1.here hD) hT
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp'
    obtain ⟨X, h6, _, _, rfl⟩ := hp'
    obtain ⟨_, _, h7, _⟩ := hp''.forallE_ty_inv
    have h3' : L.Over RRole.Fixed x.2 :=
      ⟨h3.1, fun y hy => (h3.2 y hy).imp fun r hr => ⟨hr.1, by cases r <;> first | trivial | exact hr.2.elim⟩⟩
    obtain ⟨X', h8, rfl⟩ := pull hp h3' h6
    have hs := h.push (r := .plain) (R' := R.snoc) h4 h3.has h6 ⟨_, h7⟩
      (fun i r hi => Roles.snoc_cast R i ▸ (RRole.is_subst _).mpr hi) (by rw [Roles.snoc_last]; trivial)
    obtain ⟨φ', h9⟩ := ih (vK := pushVal x.1 x.2 vK) (τ := τ.lift) hs (fun y r hy hr => by
      by_cases hx : y = x
      · subst hx
        exact ⟨_, pushVal_self' y vK, by rw [pushVal_self']; simp [Expr.subst]⟩
      · rcases List.mem_cons.mp hy with hy | hy
        · cases hy; exact absurd rfl hx
        · obtain ⟨a, h9, h10⟩ := hp y r hy hr
          refine ⟨a.wk, ?_, ?_⟩
          · rw [pushVal, ite_eq_right hx, Val.up, h9]; rfl
          · rw [pushVal, ite_eq_right hx, Val.up, h10]; simp) h5 hA
    exact ⟨_, .pi h8 h9⟩
  | recur k is =>
    intro n m Γ w L R t vK τ h hp hφ hA
    obtain ⟨k', rfl, hk⟩ := har k _ hA
    have key : ∃ f as, Meets (theBlocks Φ) D L t (Tree.apps f (as ++ is)) := by
      rcases hφ.2 with ⟨x, _, h1⟩ | ⟨g, s, C, Ds, _, _, _, h1⟩
      · exact ⟨_, [], h1⟩
      · exact ⟨_, Ds, h1⟩
    obtain ⟨f, as, h1⟩ := key
    obtain ⟨_, hT⟩ := h1.typed
    obtain ⟨u, _, h4, _⟩ := h.typed hE (h1.here hD) hT
    rw [Tree.apps, List.foldl_append] at h4
    obtain ⟨_, xs, _, h5, _⟩ := args_exist (f := Tree.apps f as) hk.symm h4
    have h6 : ∀ i : Fin (ι.ar k'), ∃ a, ∃ t, is[i.val]? = some t ∧ go (interp (theBlocks Φ) E pl lv) vK ([]) t = some a := by
      intro i
      obtain ⟨t, h7, h8, h9⟩ := h5.get i
      obtain ⟨a, h10, _⟩ := pull hp (hφ.1 t h8) h9
      exact ⟨a, t, h7, h10⟩
    choose ys hys using h6
    refine ⟨.recur k' ys, .recur k' ?_⟩
    refine List.forall₂_iff_get.mpr ⟨by simp [hk], fun i h1 h2 => ?_⟩
    obtain ⟨t, h7, h8⟩ := hys ⟨i, by simpa using h2⟩
    rw [List.getElem?_eq_getElem h1] at h7
    cases h7
    simpa using h8

end Scope

end Soulgem
