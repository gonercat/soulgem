/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Quot

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean

universe u

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ}

variable (E) in
theorem Eq.wf : InductiveWF E Eq.block where
  params := (Tele.Forall.nil.snoc ⟨_, .sortDF⟩).snoc ⟨.param 0, .var (l := .succ (.param 0)) .sortDF⟩
  indices _ := Tele.Forall.nil.snoc ⟨.param 0, .var (l := .succ (.param 0)) .sortDF⟩
  fields _ _ f := f.elim0
  levelOK _ _ f := f.elim0
  targets
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => .var (v := 1) (l := .param 0) (.var (v := 0) (l := .succ (.param 0)) .sortDF)
  insts g := g.elim0
  levels g := g.elim0
  positive
    | none => .mk (fun _ _ f => f.elim0) (fun _ _ f => f.elim0)
        (fun
          | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨.var 1, _,
            .var (v := 1) (l := .param 0) (.var (v := 0) (l := .succ (.param 0)) .sortDF),
            1, fun _ => 1, .var 0, rfl, fun _ => trivial⟩)
        (fun _ _ f => f.elim0)
    | some g => g.elim0
  eta _ h := nomatch h

theorem Roles.plain_param {ι : IndSig} {count : Nat} {φ} (v : Fin ι.nparams) :
    ((Roles.bind (ζ := ζ) (ι := ι) .param none).fields count φ ((v.castAdd ι.nsorts).castAdd count)).Plain := by
  simp [Roles.fields, Roles.bind, Role.subst, Role.Plain]

theorem Inductive.positive_of_const {ι : IndSig} {I : Inductive ζ ι} (h₀ : ι.ninsts = 0)
    (hi : ∀ s, ι.nindices s = 0) (hc : ∀ s c f, I.forms none s c f = .const)
    (ht : ∀ s c f, E[I.ctx ++ I.types.tele s c f.val f.isLt.le] ⊢ I.types.type s c f : .sort (I.types.fieldLevel s c f))
    (ho : ∀ s c f, (I.types.type s c f).Only fun v => ((Roles.bind (ζ := ζ) .param none).fields f.val (fun _ => .const) v).Plain) :
    ∀ g, I.GroupPos E (typing E) (I.ambCtx g) (Inductive.ambRoles g) g (I.group E g) Subst.id
  | none => .mk (fun _ _ _ => .const) (fun s c f => .const _ (ht s c f) (ho s c f))
      (fun s _ i => ((hi s ▸ i : Fin 0)).elim0) fun s c f => by
        have h : I.groupForm none s c f = .const := by
          simp only [Inductive.groupForm, hc]
          rfl
        rw [h]
        exact .const
  | some g => (h₀ ▸ g : Fin 0).elim0

namespace Iff

@[reducible] def sig : IndSig :=
  .mk 0 2 ⟨1, fun _ => 0, fun _ => 1, fun _ _ => 2⟩ (fun _ => true) (fun _ => true) true (ninsts := 0) nofun

@[reducible] def block : Inductive ζ sig where
  params := #t[.prop, .prop]
  types := {
    indices _ := #t[]
    level := .zero
    fieldLevel _ _ _ := .zero
    type _ _
      | ⟨0, _⟩ => .forallE (.var ⟨0, by simp⟩) (.var ⟨1, by simp⟩)
      | ⟨1, _⟩ => .forallE (.var ⟨1, by simp⟩) (.var ⟨0, by simp⟩)
    target _ _ := nofun }
  inst := nofun
  forms
    | none => fun _ _ _ => .const
    | some g => g.elim0

@[simp] theorem block_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  simp only [Inductive.map, block, Group.map]
  congr 1
  · congr 1
    · funext s c f
      match f with
      | ⟨0, _⟩ | ⟨1, _⟩ => rfl
    · funext s c i
      exact i.elim0
  · funext g; exact g.elim0
  · funext g s c f
    match g with
    | none => rfl
    | some g => exact g.elim0

variable (E) in
theorem wf : InductiveWF E block :=
  have hf : ∀ s c f, E[block.ctx ++ block.types.tele s c f.val f.isLt.le] ⊢ block.types.type s c f :
      .sort (block.types.fieldLevel s c f)
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => show E[#t[.prop, .prop, .prop]] ⊢ .forallE (.var 0) (.var 1) : .prop by typing
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => show E[#t[.prop, .prop, .prop, .forallE (.var 0) (.var 1)]] ⊢
        .forallE (.var 1) (.var 0) : .prop by typing
  { params := (Tele.Forall.nil.snoc ⟨_, .sortDF⟩).snoc ⟨_, .sortDF⟩
    indices _ := .nil
    fields := hf
    levelOK _ _ _ := .inl rfl
    targets _ _ i := i.elim0
    insts g := g.elim0
    levels g := g.elim0
    positive := Inductive.positive_of_const rfl (fun _ => rfl) (fun _ _ _ => rfl) hf fun
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨sig.nparams, fun v => (v.castAdd 1).castAdd _, .forallE (.var 0) (.var 1), rfl, Roles.plain_param⟩
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨sig.nparams, fun v => (v.castAdd 1).castAdd _, .forallE (.var 1) (.var 0), rfl, Roles.plain_param⟩
    eta _ _ := ⟨rfl, rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩ }

end Iff

namespace Nonempty

@[reducible] def sig (r : Bool) : IndSig :=
  .mk 1 1 ⟨1, fun _ => 0, fun _ => 1, fun _ _ => 1⟩ (fun _ => false) (fun _ => r) r (ninsts := 0) nofun

@[reducible] def block (r : Bool) : Inductive ζ (sig r) where
  params := #t[.sort (.param 0)]
  types := {
    indices _ := #t[]
    level := .zero
    fieldLevel _ _ _ := .param 0
    type _ _ _ := .var ⟨0, by simp⟩
    target _ _ := nofun }
  inst := nofun
  forms
    | none => fun _ _ _ => .const
    | some g => g.elim0

@[simp] theorem block_map (r : Bool) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (block (ζ := ζ₁) r).map pre = block r := by
  simp only [Inductive.map, block, Group.map]
  congr 1
  · congr 1
    funext s c i
    exact i.elim0
  · funext g; exact g.elim0
  · funext g s c f
    match g with
    | none => rfl
    | some g => exact g.elim0

variable (E) in
theorem wf (r : Bool) : InductiveWF E (block r) :=
  have hf : ∀ s c f, E[(block r).ctx ++ (block r).types.tele s c f.val f.isLt.le] ⊢ (block r).types.type s c f :
      .sort ((block r).types.fieldLevel s c f)
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => .var (v := 0) (l := .succ (.param 0)) .sortDF
  { params := Tele.Forall.nil.snoc ⟨_, .sortDF⟩
    indices _ := .nil
    fields := hf
    levelOK _ _ _ := .inl rfl
    targets _ _ i := i.elim0
    insts g := g.elim0
    levels g := g.elim0
    positive := Inductive.positive_of_const rfl (fun _ => rfl) (fun _ _ _ => rfl) hf fun
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨(sig r).nparams, fun v => (v.castAdd 1).castAdd _, .var 0, rfl, Roles.plain_param⟩
    eta _ h := nomatch h }

end Nonempty

namespace ClassicalEnv

variable {r : Bool} {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot}
  {ηiff : Head ζ (.inductive Iff.sig)} {η : Head ζ (.inductive (Nonempty.sig r))}

recall Quot.sound : ∀ {α : Sort u} {r : α → α → Prop} {a b : α},
  r a b → @Quot.mk.{u} α r a = @Quot.mk.{u} α r b

variable (ηeq ηquot) in
def quotSoundType (l : Level 1) : Expr ζ 1 0 :=
  let r : Expr ζ 1 5 := .var 1
  .forallE (.sort (.param ⟨0, by decide⟩)) <|
    .forallE (.forallE (.var 0) (.forallE (.var 0) .prop)) <|
      .forallE (.var 0) <|
        .forallE (.var 0) <|
          .forallE (.appList (.var 1) [.var 2, .var 3]) <|
            Quot.eqApp ηeq l
              (.quot ηquot (.param ⟨0, by decide⟩) (.var 0) r)
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 2))
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 3))

recall propext : ∀ {a b : Prop}, Iff a b → @Eq.{1} Prop a b

variable (ηeq ηiff) in
def propextType : Expr ζ 0 0 :=
  .forallE .prop <| .forallE .prop <| .forallE
      (.ind ηiff 0 nofun ![.var 0, .var 1] nofun) <|
        Quot.eqApp ηeq .one .prop (.var 0) (.var 1)

recall Classical.choice : ∀ {α : Sort u}, Nonempty.{u} α → α

variable (η) in
def classicalChoiceType : Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) <|
    .forallE (.ind η 0 (fun _ => .param 0) (fun _ => .var 0) nofun) (.var 0)

section

variable (pre : Sigs.Prefix ζ₁ ζ₂)

@[simp] theorem quotSoundType_map (ηeq : Head ζ₁ (.inductive Eq.sig)) (ηquot : Head ζ₁ .init_quot) (l : Level 1) :
    (quotSoundType ηeq ηquot l).map pre = quotSoundType (ηeq.map pre) (ηquot.map pre) l := by
  simp [quotSoundType, Quot.eqApp, funext_iff, Fin.forall_fin_two]

@[simp] theorem propextType_map (ηeq : Head ζ₁ (.inductive Eq.sig)) (ηiff : Head ζ₁ (.inductive Iff.sig)) :
    (propextType ηeq ηiff).map pre = propextType (ηeq.map pre) (ηiff.map pre) := by
  simp [propextType, Quot.eqApp, funext_iff, Fin.forall_fin_two]
  exact fun i => i.elim0

@[simp] theorem classicalChoiceType_map (η : Head ζ₁ (.inductive (Nonempty.sig r))) :
    (classicalChoiceType η).map pre = classicalChoiceType (η.map pre) := by
  simp [classicalChoiceType, funext_iff]
  exact fun i => i.elim0

end

abbrev env₁ := Env.nil.snoc (.inductive Eq.block)
theorem wf₁ : EnvWF env₁ := EnvWF.nil.snoc (.inductive (Eq.wf _))

abbrev env₂ := env₁.snoc (.quot (by repeat constructor) false)
theorem wf₂ : EnvWF env₂ := wf₁.snoc (.quot (Eq.block_map _))

abbrev env₃ := env₂.snoc (.inductive Iff.block)
theorem wf₃ : EnvWF env₃ := wf₂.snoc (.inductive (Iff.wf _))

abbrev env₄ := env₃.snoc (.inductive (Nonempty.block false))
theorem wf₄ : EnvWF env₄ := wf₃.snoc (.inductive (Nonempty.wf _ _))

abbrev env₅ := env₄.snoc (.axiom (quotSoundType (by repeat constructor) (by repeat constructor) (.max .one (.param 0))))
theorem wf₅ : EnvWF env₅ := wf₄.snoc (.axiom (by typing))

abbrev env₆ := env₅.snoc (.axiom (propextType (by repeat constructor) (by repeat constructor)))
theorem wf₆ : EnvWF env₆ := wf₅.snoc (.axiom (by typing))

abbrev env₇ := env₆.snoc (.axiom (classicalChoiceType (r := false) (by repeat constructor)))
theorem wf₇ : EnvWF env₇ := wf₆.snoc (.axiom (by typing))

protected abbrev E := env₇

end Metalean.ClassicalEnv
