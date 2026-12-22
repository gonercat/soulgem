namespace V436

@[pp_using_anonymous_constructor]
structure PSigma {α : Sort u} (β : α → Sort v) where
  mk ::
  fst : α
  snd : β fst

section
variable {α : Sort _} {β : α → Sort _} {γ : (a : α) → β a → Sort _}
  {C₃ : (a : α) → (b : β a) → γ a b → Sort _}

def WellFounded.extrinsicFix₃ [∀ a b c, Nonempty (C₃ a b c)]
    (R : PSigma (fun a : α => PSigma (fun b : β a => γ a b)) →
      PSigma (fun a : α => PSigma (fun b : β a => γ a b)) → Prop)
    (F : ∀ (a b c), (∀ (a' b' c'), R ⟨a', b', c'⟩ ⟨a, b, c⟩ → C₃ a' b' c') → C₃ a b c)
    (a : α) (b : β a) (c : γ a b) :
    C₃ a b c :=
  let F' (x : PSigma (fun a : α => PSigma (fun b : β a => γ a b)))
      (G : (y : PSigma (fun a : α => PSigma (fun b : β a => γ a b))) → R y x → C₃ y.1 y.2.1 y.2.2) :
      C₃ x.1 x.2.1 x.2.2 :=
    F x.1 x.2.1 x.2.2 (fun a b c => G ⟨a, b, c⟩)
  _root_.WellFounded.extrinsicFix (C := fun x : PSigma (fun a : α => PSigma (fun b : β a => γ a b)) =>
    C₃ x.1 x.2.1 x.2.2) R F' ⟨a, b, c⟩
end

end V436

namespace V436.Std
open _root_.Std _root_.Std.Internal _root_.Std.Iterators

def IterM.DefaultConsumers.forIn' {m : Type w → Type w'} {α : Type w} {β : Type w}
    [Iterator α m β]
    {n : Type x → Type x'} [Monad n]
    (lift : ∀ γ δ, (γ → n δ) → m γ → n δ) (γ : Type x)
    (PlausibleForInStep : β → γ → ForInStep γ → Prop)
    (it : IterM (α := α) m β) (init : γ)
    (P : β → Prop) (hP : ∀ b, it.IsPlausibleIndirectOutput b → P b)
    (f : (b : β) → P b → (c : γ) → n (Subtype (PlausibleForInStep b c))) : n γ :=
  haveI : Nonempty γ := ⟨init⟩
  V436.WellFounded.extrinsicFix₃ (C₃ := fun _ _ _ => n γ) (InvImage (IteratorLoop.rel α m PlausibleForInStep) (fun x => (x.1, x.2.1)))
    (fun it acc (hP : ∀ b, it.IsPlausibleIndirectOutput b → P b) recur => (lift _ _ · it.step) fun s => do
      match s.inflate with
      | .yield it' out h =>
        match ← f out (hP out <| .direct ⟨_, h⟩) acc with
        | ⟨.yield c, h'⟩ => recur it' c (fun _ h' => hP _ <| .indirect ⟨_, rfl, h⟩ h') (Or.inl ⟨out, ‹_›, ‹_›⟩)
        | ⟨.done c, h⟩ => return c
      | .skip it' h => recur it' acc (fun _ h' => hP _ <| .indirect ⟨_, rfl, h⟩ h') (Or.inr ⟨‹_›, rfl⟩)
      | .done _ => return acc) it init hP

@[always_inline, inline, expose, instance_reducible]
def IteratorLoop.defaultImplementation {α : Type w} {m : Type w → Type w'} {n : Type x → Type x'}
    [Monad n] [Iterator α m β] :
    IteratorLoop α m n where
  forIn lift γ Pl it init := IterM.DefaultConsumers.forIn' lift γ Pl it init _ (fun _ => id)

end V436.Std

namespace V436.Std.Iterators.Types
open _root_.Std _root_.Std.Iterators _root_.Std.Iterators.Types

@[instance_reducible]
def Map.instIteratorLoop {α β γ : Type w} {m : Type w → Type w'}
    {n : Type w → Type w''} {o : Type x → Type x'} [Monad n] [Monad o] [Iterator α m β]
    {lift : ⦃α : Type w⦄ → m α → n α}
    {f : β → PostconditionT n γ} :
    IteratorLoop (Map α m n lift f) n o :=
  V436.Std.IteratorLoop.defaultImplementation

end V436.Std.Iterators.Types

namespace V436.String.Slice.RevByteIterator

@[instance_reducible]
def instForInCharOfMonad {m : Type u → Type v} [Monad m] : ForIn m _root_.String.Slice Char where
  forIn s b f :=
    letI := @V436.Std.Iterators.Types.Map.instIteratorLoop
    ForIn.forIn s.chars b f

end V436.String.Slice.RevByteIterator

namespace V436.String.Slice

def isNat (s : _root_.String.Slice) : Bool :=
  letI := @V436.String.Slice.RevByteIterator.instForInCharOfMonad
  Id.run do
  let mut lastWasDigit := false

  for c in s do
    if c = '_' then
      if !lastWasDigit then
        return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else
      return false

  return lastWasDigit

end V436.String.Slice

namespace V436

section
variable {α : Sort _} {β : α → Sort _} {γ : (a : α) → β a → Sort _}
  {C₃ : (a : α) → (b : β a) → γ a b → Sort _}

theorem WellFounded.extrinsicFix₃_eq_core [∀ a b c, Nonempty (C₃ a b c)]
    (R : (a : α) ×' (b : β a) ×' γ a b → (a : α) ×' (b : β a) ×' γ a b → Prop) (wf : _root_.WellFounded R)
    (F : ∀ (a b c), (∀ (a' b' c'), R ⟨a', b', c'⟩ ⟨a, b, c⟩ → C₃ a' b' c') → C₃ a b c)
    (a : α) (b : β a) (c : γ a b) :
    V436.WellFounded.extrinsicFix₃ (C₃ := C₃) (fun x y => R ⟨x.1, x.2.1, x.2.2⟩ ⟨y.1, y.2.1, y.2.2⟩) F a b c =
      _root_.WellFounded.extrinsicFix₃ R F a b c := by
  unfold V436.WellFounded.extrinsicFix₃ _root_.WellFounded.extrinsicFix₃
  exact _root_.WellFounded.extrinsicFix_invImage (C := fun x : (a : α) ×' (b : β a) ×' γ a b => C₃ x.1 x.2.1 x.2.2)
    R (fun x : V436.PSigma (fun a : α => V436.PSigma (fun b : β a => γ a b)) => ⟨x.1, x.2.1, x.2.2⟩) _ _
    (fun _ _ => rfl) ⟨a, b, c⟩ wf
end

open _root_.Std _root_.Std.Iterators _root_.Std.Iterators.Types in
theorem Std.IterM.DefaultConsumers.forIn'_eq_core {m : Type w → Type w'} {α : Type w} {β : Type w} [Iterator α m β]
    {n : Type x → Type x'} [Monad n]
    (lift : ∀ γ δ, (γ → n δ) → m γ → n δ) (γ : Type x)
    (Pl : β → γ → ForInStep γ → Prop) (wf : IteratorLoop.WellFounded α m Pl)
    (it : IterM (α := α) m β) (init : γ)
    (P : β → Prop) (hP : ∀ b, it.IsPlausibleIndirectOutput b → P b)
    (f : (b : β) → P b → (c : γ) → n (Subtype (Pl b c))) :
    V436.Std.IterM.DefaultConsumers.forIn' lift γ Pl it init P hP f =
      _root_.Std.IterM.DefaultConsumers.forIn' lift γ Pl it init P hP f := by
  unfold V436.Std.IterM.DefaultConsumers.forIn' _root_.Std.IterM.DefaultConsumers.forIn'
  haveI : Nonempty γ := ⟨init⟩
  exact WellFounded.extrinsicFix₃_eq_core (β := fun _ => γ) (γ := fun it _ => ∀ b, it.IsPlausibleIndirectOutput b → P b)
    (C₃ := fun _ _ _ => n γ)
    (InvImage (IteratorLoop.rel α m Pl) fun x => (x.1, x.2.1)) (InvImage.wf _ wf) _ it init hP

open _root_.Std _root_.Std.Iterators _root_.Std.Iterators.Types in
theorem Std.Iterators.Types.Map.instIteratorLoop_eq_core {α β γ : Type w} {m : Type w → Type w'}
    {n : Type w → Type w''} {o : Type x → Type x'} [Monad n] [Monad o] [Iterator α m β]
    {lift : ⦃α : Type w⦄ → m α → n α} {f : β → PostconditionT n γ} [Finite α m] :
    @V436.Std.Iterators.Types.Map.instIteratorLoop α β γ m n o _ _ _ lift f =
      @_root_.Std.Iterators.Types.Map.instIteratorLoop α β γ m n o _ _ _ lift f := by
  apply _root_.Std.IteratorLoop.ext
  funext lift' γ' Pl it init f'
  exact Std.IterM.DefaultConsumers.forIn'_eq_core _ _ _ _root_.Std.IteratorLoop.wellFounded_of_finite _ _ _ _ _

theorem String.Slice.RevByteIterator.instForInCharOfMonad_eq_core :
    @V436.String.Slice.RevByteIterator.instForInCharOfMonad =
      @_root_.String.Slice.RevByteIterator.instForInCharOfMonad := by
  funext m _
  unfold V436.String.Slice.RevByteIterator.instForInCharOfMonad
    _root_.String.Slice.RevByteIterator.instForInCharOfMonad
  congr 1
  funext β s b f
  rw [Std.Iterators.Types.Map.instIteratorLoop_eq_core]

theorem String.Slice.isNat.eq436 : @V436.String.Slice.isNat = @_root_.String.Slice.isNat := by
  funext s
  unfold V436.String.Slice.isNat _root_.String.Slice.isNat
  rw [String.Slice.RevByteIterator.instForInCharOfMonad_eq_core]

end V436
