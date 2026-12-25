module

public import Soulgem.Theory.Blocks.Build

/-! The facts about a skeleton that make it a block of the theory. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem Ctx.args_open (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {σ : Subst ζ ℓ k n} : ∀ {j : Nat} (ts : (i : Fin j) → Expr ζ ℓ (k + i.val))
    {f X : Expr ζ ℓ n} {T : Expr ζ ℓ (k + j)} {xs : Subst ζ ℓ j n}, E[Γ] ⊢ f : ((Ctx.ofEntries ts).pi T).subst σ →
      E[Γ] ⊢ f.apps xs : X →
      (∀ i, E[Γ] ⊢ xs i : (ts i).subst (Fin.append σ fun l : Fin i.val => xs (l.castLE i.isLt.le))) ∧
        E[Γ] ⊢ f.apps xs : T.subst (Fin.append σ xs)
  | 0, ts, f, X, T, xs, hf, _ => by
    refine ⟨fun i => i.elim0, ?_⟩
    rw [Expr.apps_zero]
    have e : Fin.append σ xs = σ := funext fun i => Fin.append_left σ xs i
    rw [e]; exact hf
  | j + 1, ts, f, X, T, xs, hf, h => by
    rw [Expr.apps_last] at h ⊢
    obtain ⟨C, D, h1, h2, _⟩ := h.app_inv
    obtain ⟨h3, h4⟩ := Ctx.args_open hE hΓ (fun i => ts i.castSucc) (T := .forallE (ts (Fin.last j)) T)
      (xs := fun i => xs i.castSucc) hf h1
    have h5 := (Defeq.uniqTy hE hΓ h1 h4).forallE_inj hE hΓ
    have h6 := h5.1.conv h2
    refine ⟨fun i => ?_, ?_⟩
    · cases i using Fin.lastCases with
      | last => exact h6
      | cast i => exact h3 i
    · have h7 := h4.app h6
      rw [Expr.inst_subst_lift] at h7
      convert h7 using 2
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (Fin.append_right σ xs (Fin.last j)).trans (Subst.extend_last ..).symm
      · refine Eq.trans ?_ (Subst.extend_castSucc ..).symm
        cases i using Fin.addCases with
        | left i => exact (Fin.append_left σ xs i).trans (Fin.append_left ..).symm
        | right i => exact (Fin.append_right σ xs i.castSucc).trans (Fin.append_right _ (fun i : Fin j => xs i.castSucc) i).symm

end Metalean

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {S : Skel}

def RawLevel.Le (l₁ l₂ : RawLevel) : Prop := ∀ {ℓ : Nat} (lv : Name → Level ℓ), l₁.eval lv ≤ l₂.eval lv

def TypedVar (Φ : Table) (D : Set Name) (y : (Nat × Tree) × RawLevel) : Prop :=
  Typed (theBlocks Φ) y.1.2 (.sort y.2) ∧ y.1.2.consts Φ ⊆ D

def RType.locals (T : RType) : Locals := (T.indices.map fun y => (y.1, RRole.plain)).reverse

namespace Skel

variable (S : Skel) (Φ : Table) (D : Set Name)

def paramLocals : Locals := (S.params.map fun y => (y.1, RRole.param)).reverse

def ogroup : OGroup := ⟨S.own, S.types.map fun T => T.ctors.map raw⟩

def arity : Nat × Nat → Option Nat
  | (0, s) => (S.types[s]?).map (·.indices.length)
  | (g + 1, s) => (S.insts[g]?).bind fun J => match Φ.decl J.head with
    | some (.block b) => (b.types[s]?).map (·.nindices)
    | _ => none

structure InstGood (g : Nat) (J : RInst) : Prop where
  head : J.head ∈ D
  sizes : ∀ b, Φ.decl J.head = some (.block b) → b.params.length = J.levels.length ∧ b.nparams = J.params.length
  group : ∃ own depth, S.InstAt Φ D S.locals g J J.params ⟨own, J.ctors⟩ ∧
    S.GHolds Φ D depth S.locals (g + 1) ⟨own, J.ctors⟩
  level : ∀ b, Φ.decl J.head = some (.block b) → ∃ (s : Nat) (t : IndType) (f : Tree) (l : RawLevel), b.types[s]? = some t ∧
    ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort l) ∧ LevelEq (l.subst t.params J.levels) S.level

structure Good : Prop where
  params : Locals.Extends ([]) S.paramLocals ∧ ∀ y ∈ S.params, TypedVar Φ D y
  own : S.own.length = S.types.length ∧ S.paramLocals.Extends (typesOf 0 S.own) ∧ ∀ x ∈ S.own, S.paramLocals.Has x.2
  types : ∀ (s : Nat) T x, S.types[s]? = some T → S.own[s]? = some x →
    OpensTo x.2 (T.indices.map Prod.fst).reverse (.sort S.level) ∧ S.paramLocals.Extends T.locals ∧
      ∀ y ∈ T.indices, TypedVar Φ D y
  fields : ∀ T ∈ S.types, ∀ C ∈ T.ctors, ∀ y ∈ C.fields, TypedVar Φ D y ∧ (LevelEq S.level .zero ∨ y.2.Le S.level)
  targets : ∀ (s : Nat) T x, S.types[s]? = some T → S.own[s]? = some x → ∀ C ∈ T.ctors, C.targets.length = T.indices.length ∧
    (∀ t ∈ C.targets, t.consts Φ ⊆ D) ∧ ∃ X, Typed (theBlocks Φ) ((Tree.atom x.1 x.2).apps C.targets) X
  group : ∃ depth, S.GHolds Φ D depth S.paramLocals 0 S.ogroup
  renames : ∀ s c K, S.canon 0 s c = some K → S.Renames K K
  insts : ∀ (g : Nat) J, S.insts[g]? = some J → S.InstGood Φ D g J
  arity : ∀ g s c K, S.canon g s c = some K → ∀ φ ∈ K.forms, φ.Arity (S.arity Φ)
  eta : ∀ (s : Nat) T, S.types[s]? = some T → S.eta.getD s false = true → T.ctors.length = 1 ∧ T.indices = ([]) ∧
    ∀ C ∈ T.ctors, (∀ φ ∈ C.forms, φ = .const) ∧ ∀ y ∈ C.fields, y.2.Le S.level

end Skel

theorem typesOf_concat (g : Nat) (ys : List (Nat × Tree)) (y) :
    typesOf g (ys ++ [y]) = (y, .type (g, ys.length)) :: typesOf g ys := by simp [typesOf, List.zipIdx_append]

theorem ReadsTele.ofTypes {I : Interp ζ ℓ} {v : Val ζ ℓ n} {L : Locals} {g : Nat} : ∀ {k : Nat} {own : List (Nat × Tree)}
    {ts : Fin k → Expr ζ ℓ n}, own.length = k → (∀ (j : Fin k) x, own[j.val]? = some x → go I v ([]) x.2 = some (ts j)) →
      L.Extends (typesOf g own) → (∀ x ∈ own, L.Has x.2) → ∃ v', ReadsTele I v own.reverse v' (Ctx.ofTypes ts)
  | 0, own, ts, hl, _, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨v, .nil⟩
  | k + 1, own, ts, hl, h, hx, hL => by
    rcases List.eq_nil_or_concat own with rfl | ⟨ys, y, rfl⟩
    · simp at hl
    rw [List.concat_eq_append] at *
    have hk : ys.length = k := by simpa using hl
    rw [typesOf_concat] at hx
    obtain ⟨w, h1⟩ := ReadsTele.ofTypes (own := ys) (ts := fun j => ts j.castSucc) hk (fun j x hj => h j.castSucc x (by
      rw [Fin.val_castSucc, List.getElem?_append_left (by omega)]; exact hj)) hx.1 fun x hx => hL x (List.mem_append_left _ hx)
    have h2 : go I w ([]) y.2 = some ((ts (Fin.last k)).wkN k) := by
      have h3 := h (Fin.last k) y (by simp [← hk])
      have h4 := go_wkN I y.2 v k
      rw [h3] at h4
      refine Eq.trans (go_congr I y.2 _ _ ([]) fun z hz => ?_) h4
      have h5 : ReadsTele I v ((typesOf g ys).map Prod.fst) w _ := typesOf_fst g ys ▸ h1
      exact (h5.values hx.1).1 z _ (hL y (by simp) z hz).choose_spec.1
    rw [List.reverse_append]
    exact ⟨_, .cons y h1 h2⟩

theorem locals_map_fst {α : Type} (ys : List ((Nat × Tree) × α)) (r : RRole) :
    ((ys.map fun y => (y.1, r)).reverse).map Prod.fst = (ys.map Prod.fst).reverse := by
  simp [List.map_reverse, List.map_map, Function.comp_def]

theorem get_locals {α : Type} {ys : List ((Nat × Tree) × α)} {r : RRole} (hl : ys.length = k) (j : Fin k) {z}
    (h : ((ys.map fun y => (y.1, r)).reverse)[k - 1 - j.val]? = some z) : ∃ y, ys[j.val]? = some y ∧ z = (y.1, r) := by
  have h1 := take_reverse_get (xs := ys.map fun y => (y.1, r)) (f := k) (by simp [hl]) j
  rw [List.take_of_length_le (by simp [hl]), h, List.getElem?_map] at h1
  obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.mp h1.symm
  exact ⟨y, h2, h3.symm⟩

theorem raw_get {C : RCtor} (hl : C.forms.length = (Skel.raw C).fields.length) (j : Fin C.fields.length) :
    ∃ y, ∃ φ : RForm, C.fields[j.val]? = some y ∧
      ((Skel.raw C).locals (Skel.raw C).fields.length)[C.fields.length - 1 - j.val]? = some (y.1, φ.role) := by
  have hn : (Skel.raw C).fields.length = C.fields.length := by simp [Skel.raw]
  obtain ⟨x, φ, e1, _, e⟩ := locals_get (C := Skel.raw C) hl le_rfl ⟨j.val, by omega⟩
  refine ⟨C.fields[j.val], φ, List.getElem?_eq_getElem _, ?_⟩
  obtain rfl : C.fields[j.val].1 = x := by simpa [Skel.raw] using e1
  rw [show C.fields.length - 1 - j.val = (Skel.raw C).fields.length - 1 - j.val by rw [hn]]
  exact e

namespace Skel.Good

variable (hG : S.Good Φ D) (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome)
include hG hE hD

theorem reads_params (hn : S.params.length = ι.nparams) : ∃ (vP : Val ζ ι.nlevels ι.nparams) (Δ : Ctx ζ ι.nlevels 0 ι.nparams),
    ReadsTele (S.int Φ E pl ι.nlevels) noVal (S.params.map Prod.fst).reverse vP Δ ∧ TypedTele (typing E) .nil Δ ∧
      Scope (S.int Φ E pl ι.nlevels) E Δ vP S.paramLocals (.param : Roles ζ ι ι.nparams) ∧
      ∀ (w : Fin ι.nparams) y, S.params[w.val]? = some y → vP y.1 = some (.var w) := by
  have key : ∀ {k m : Nat} (e : 0 + k = m) (R : Roles ζ ι m), S.params.length = k → (∀ i, RRole.param.Is (R i)) →
      ∃ (vP : Val ζ ι.nlevels m) (Δ : Ctx ζ ι.nlevels 0 m),
        ReadsTele (S.int Φ E pl ι.nlevels) noVal (S.params.map Prod.fst).reverse vP Δ ∧ TypedTele (typing E) .nil Δ ∧
        Scope (S.int Φ E pl ι.nlevels) E Δ vP S.paramLocals R ∧
        ∀ (w : Fin m) y, S.params[w.val]? = some y → vP y.1 = some (.var w) := by
    rintro k _ rfl R hk hR
    have h0 : Scope (S.int Φ E pl ι.nlevels) E .nil (noVal : Val ζ ι.nlevels 0) ([]) (fun i => i.elim0 : Roles ζ ι 0) :=
      ⟨.nil, fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩
    obtain ⟨v, Δ, h1, h2, h3, _⟩ := h0.build hE (zs := S.paramLocals) (R' := R) (by simp [paramLocals, hk]) hG.params.1
      (fun z hz => by
        simp only [paramLocals, List.mem_reverse, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨h1, h2⟩ := hG.params.2 y hy
        exact ⟨⟨_, h1⟩, fun c hc => hD c (h2 hc)⟩)
      (fun i => i.elim0) (fun j z hz => by obtain ⟨y, _, rfl⟩ := get_locals hk j hz; exact hR _)
    rw [Tele.nil_append, List.append_nil] at h3
    have h4 := h1.values hG.params.1
    rw [paramLocals, locals_map_fst] at h1
    refine ⟨v, Δ, h1, h2, h3, fun w y hy => ?_⟩
    have hw := w.isLt
    have h5 := h4.2 ⟨w.val, by omega⟩ (y.1, .param) (by
      have := take_reverse_get (xs := S.params.map fun y => (y.1, RRole.param)) (f := k) (by simp [hk]) ⟨w.val, by omega⟩
      rw [List.take_of_length_le (by simp [hk])] at this
      exact this.trans (by simp [hy]))
    exact h5.trans (congrArg (fun i => some (Expr.var i)) (Fin.ext (by simp)))
  exact key (Nat.zero_add _) _ hn fun _ => trivial

theorem reads_indices {Γ : Ctx ζ ι.nlevels 0 ι.nparams} {vP : Val ζ ι.nlevels ι.nparams}
    (hP : Scope (S.int Φ E pl ι.nlevels) E Γ vP S.paramLocals (.param : Roles ζ ι ι.nparams)) {s : Nat} {T x}
    (hT : S.types[s]? = some T) (hx : S.own[s]? = some x) :
    ∃ v' Δ, ReadsTele (S.int Φ E pl ι.nlevels) vP (T.indices.map Prod.fst).reverse v' Δ ∧ TypedTele (typing E) Γ Δ ∧
      go (S.int Φ E pl ι.nlevels) vP ([]) x.2 =
        some ((Δ : Ctx ζ ι.nlevels ι.nparams (ι.nparams + T.indices.length)).pi (.sort (S.level.eval (levelAt S.lps)))) := by
  obtain ⟨h1, h2, h3⟩ := hG.types s T x hT hx
  obtain ⟨v', Δ, h4, h5, _, _⟩ := hP.build hE (zs := T.locals) (k := T.indices.length)
    (R' := Fin.append .param fun _ => .field .const) (by simp [RType.locals]) h2
    (fun z hz => by
      simp only [RType.locals, List.mem_reverse, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := h3 y hy
      exact ⟨⟨_, h1⟩, fun c hc => hD c (h2 hc)⟩)
    (fun i r hi => by rw [Fin.append_left]; cases r <;> exact hi) (fun j z hz => by
      obtain ⟨y, _, rfl⟩ := get_locals rfl j hz; rw [Fin.append_right]; trivial)
  rw [RType.locals, locals_map_fst] at h4
  exact ⟨v', Δ, h4, h5, h1.back h4 rfl⟩

theorem reads_ctor {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nsorts)} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}
    (hT : Scope (S.int Φ E pl ι.nlevels) E Γ vT S.locals (Roles.bind .param none)) {s c : Nat} {T x C}
    (hs : S.types[s]? = some T) (hx : S.own[s]? = some x) (hc : T.ctors[c]? = some C) :
    ∃ (v' : _) (Δ : Ctx ζ ι.nlevels (ι.nparams + ι.nsorts) (ι.nparams + ι.nsorts + C.fields.length))
        (xs : Fin T.indices.length → Expr ζ ι.nlevels (ι.nparams + ι.nsorts + C.fields.length)),
      ReadsTele (S.int Φ E pl ι.nlevels) vT (C.fields.map Prod.fst).reverse v' Δ ∧
      (∀ (j : Fin C.fields.length) y, C.fields[j.val]? = some y →
        E[Γ ++ Ctx.ofEntries fun i : Fin j.val => Δ.proj (i.castLE j.isLt.le)] ⊢ Δ.proj j : .sort (y.2.eval (levelAt S.lps))) ∧
      ReadsArgs (S.int Φ E pl ι.nlevels) v' C.targets xs ∧ (E[Γ ++ Δ] ⊢ ok) ∧
      ∀ i, vT x = some (.var i) → ∃ X, E[Γ ++ Δ] ⊢ (Expr.var (i.castAdd _)).apps xs : X := by
  obtain ⟨depth, hg⟩ := hG.group
  match depth, hg with
  | depth + 1, hg =>
  obtain ⟨hl, hext, _, hfix⟩ := hg s c (raw C) (by simp [OGroup.ctor, ogroup, hs, hc])
  have hTm := List.mem_of_getElem? hs
  have hCm := List.mem_of_getElem? hc
  have hn : (raw C).fields.length = C.fields.length := by simp [raw]
  obtain ⟨v', Δ, h1, _, h3, h4⟩ := hT.build hE (zs := (raw C).locals (raw C).fields.length) (k := C.fields.length)
    (R' := Fin.append (fun v => (Roles.bind .param none v).subst (Subst.wkN _)) fun _ => .field .const)
    (by simp only [RICtor.locals, List.length_reverse, List.length_take, List.length_map, List.length_zip]; omega) hext
    (fun z hz => by
      have hz' : z.1 ∈ (raw C).fields := by
        have := List.mem_map_of_mem (f := Prod.fst) hz
        rw [locals_fst hl] at this
        exact List.mem_of_mem_take (List.mem_reverse.mp this)
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hz'
      obtain ⟨⟨h1, h2⟩, _⟩ := hG.fields T hTm C hCm y hy
      exact ⟨⟨_, e ▸ h1⟩, fun c hc => hD c (h2 (e ▸ hc))⟩)
    (fun i r hi => by rw [Fin.append_left]; exact (RRole.is_subst _).mpr hi)
    (fun j z hz => by
      obtain ⟨x, φ, _, e⟩ := raw_get hl j
      cases hz.symm.trans e
      rw [Fin.append_right]; cases φ <;> trivial)
  obtain ⟨hlen, hcon, X, hX⟩ := hG.targets s T x hs hx C hCm
  have hxL : (x, RRole.type (0, s)) ∈ S.locals := List.mem_append_left _ (typesOf_mem hx)
  have hhas : Locals.Has ((raw C).locals (raw C).fields.length ++ S.locals) ((Tree.atom x.1 x.2).apps C.targets) := by
    intro y hy
    rw [Tree.atoms_apps] at hy
    rcases hy with hy | ⟨t, ht, hy⟩
    · rcases hy with rfl | hy
      · exact ⟨_, List.mem_append_right _ hxL, trivial⟩
      · obtain ⟨r, h5, _⟩ := hT.types x _ hxL y hy
        exact ⟨r, List.mem_append_right _ h5, trivial⟩
    · exact (hfix t ht).1 y hy
  have hcon' : ∀ c ∈ ((Tree.atom x.1 x.2).apps C.targets).consts Φ, (pl c).isSome := by
    intro c hc
    rw [Tree.consts_apps] at hc
    rcases hc with hc | ⟨t, ht, hc⟩
    · obtain ⟨i, _, _, h5⟩ := hT.sees x _ hxL
      exact hT.placed (hT.types x _ hxL) h5 c hc
    · exact hD c (hcon t ht hc)
  obtain ⟨t', A, h5, _, h6⟩ := h3.typed hE ⟨hcon', hhas⟩ hX
  obtain ⟨f', xs, h7, h8, rfl⟩ := args_exist hlen h5
  have h9 := h1.values hext
  refine ⟨v', Δ, xs, ?_, fun j y hy => ?_, h8, h3.wf, fun i hi => ⟨A, ?_⟩⟩
  · rw [locals_fst hl, List.take_of_length_le le_rfl] at h1
    exact h1
  · obtain ⟨z, φ, e1, e⟩ := raw_get hl j
    cases e1.symm.trans hy
    exact h4 j _ y.2 e (hG.fields T hTm C hCm y (List.mem_of_getElem? hy)).1.1
  · have h10 := h9.1 x _ hxL
    rw [hi] at h10
    have h11 : go (S.int Φ E pl ι.nlevels) v' ([]) (.atom x.1 x.2) = v' x := rfl
    rw [h11, h10, Option.map_some, Expr.var_wkN] at h7
    cases h7
    exact h6

end Skel.Good

end Soulgem
