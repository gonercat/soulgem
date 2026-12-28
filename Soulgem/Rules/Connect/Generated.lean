module

public import Soulgem.Rules.Connect.Levels

/-! What a declaration generates is typed once, at its declaration, by the run. Every use of an equation then has its premise. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {S E : Env} {n k : Nat} {Γ : Ctx}

/-! ### Later declarations keep what was typed -/

structure Sub (S E : Env) : Prop where
  consts : ∀ c ∈ S.consts, c ∈ E.consts
  eqns : ∀ q ∈ S.eqns, q ∈ E.eqns
  projections : ∀ p ∈ S.projections, p ∈ E.projections
  proofProjections : ∀ p ∈ S.proofProjections, p ∈ E.proofProjections

theorem Sub.of (h : ∀ d ∈ S, d ∈ E) : Sub S E := by
  constructor <;> intro x hx <;> obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hx <;> exact List.mem_flatMap.2 ⟨d, h d h1, h2⟩

mutual

theorem hasType_mono (s : Sub S E) {Γ : Ctx} {e A : Term} : HasType S n Γ e A → HasType E n Γ e A
  | .var h => .var h
  | .sort h => .sort h
  | .const h h1 h2 => .const (s.consts _ h) h1 h2
  | .app hf ha => .app (hasType_mono s hf) (hasType_mono s ha)
  | .lam hA hb => .lam (hasType_mono s hA) (hasType_mono s hb)
  | .pi hA hB => .pi (hasType_mono s hA) (hasType_mono s hB)
  | .letE hA he hb => .letE (hasType_mono s hA) (hasType_mono s he) (hasType_mono s hb)
  | .proj hp h => .proj (s.projections _ hp) (hasType_mono s h)
  | .proofProj hp h0 h1 h => .proofProj (s.proofProjections _ hp) h0 (hasType_mono s h1) (hasType_mono s h)
  | .lit h => .lit (hasType_mono s h)
  | .conv h h' => .conv (hasType_mono s h) (defEq_mono s h')

theorem defEq_mono (s : Sub S E) {Γ : Ctx} {e e' : Term} : DefEq S n Γ e e' → DefEq E n Γ e e'
  | .refl h => .refl (hasType_mono s h)
  | .symm h => .symm (defEq_mono s h)
  | .trans h h' => .trans (defEq_mono s h) (defEq_mono s h')
  | .sort h h' e => .sort h h' e
  | .const h h' e => .const (hasType_mono s h) (hasType_mono s h') e
  | .app hf hf' h ha ha' h' => .app (hasType_mono s hf) (hasType_mono s hf') (defEq_mono s h) (hasType_mono s ha) (hasType_mono s ha') (defEq_mono s h')
  | .lam hA h h' => .lam (hasType_mono s hA) (defEq_mono s h) (defEq_mono s h')
  | .pi hA h hB h' => .pi (hasType_mono s hA) (defEq_mono s h) (hasType_mono s hB) (defEq_mono s h')
  | .proj h h' e => .proj (hasType_mono s h) (hasType_mono s h') (defEq_mono s e)
  | .beta hb ha => .beta (hasType_mono s hb) (hasType_mono s ha)
  | .eta h => .eta (hasType_mono s h)
  | .proofIrrel hP h h' => .proofIrrel (hasType_mono s hP) (hasType_mono s h) (hasType_mono s h')
  | .zeta hA he hb => .zeta (hasType_mono s hA) (hasType_mono s he) (hasType_mono s hb)
  | .lit h => .lit (hasType_mono s h)
  | .eqn hq h1 h2 => .eqn (s.eqns _ hq) h1 h2

end

/-! ### Telescopes -/

theorem hasType_lams {b R : Term} : ∀ {Θ : Tele} {Γ : Ctx}, IsTele E n Γ Θ → HasType E n (Θ.reverse ++ Γ) b R → HasType E n Γ (lams Θ b) (pis Θ R)
  | [], _, _, h => h
  | _ :: Θ, _, ⟨⟨_, hA⟩, hΘ⟩, h => .lam hA (hasType_lams (Θ := Θ) hΘ (by simpa using h))

theorem isType_pis {R : Term} : ∀ {Θ : Tele} {Γ : Ctx}, IsTele E n Γ Θ → IsType E n (Θ.reverse ++ Γ) R → IsType E n Γ (pis Θ R)
  | [], _, _, h => h
  | A :: Θ, Γ, hΘ, h => have ⟨_, hA⟩ := hΘ.1; have ⟨_, h⟩ := isType_pis (Θ := Θ) hΘ.2 (by simpa using h); ⟨_, .pi hA h⟩

/-! ### Propositions with projections -/

theorem level_le_inst {a b : Level} (h : a.LE b) (ls : List Level) : (a.inst ls).LE (b.inst ls) := fun v => by
  rw [Level.eval_inst, Level.eval_inst]; exact h _

/-- So at levels where the structure is a proposition, each field is one too. -/
theorem field_prop {a b : Level} (h : a.LE b) {ls : List Level} (h0 : (b.inst ls).AlwaysProp) : (a.inst ls).AlwaysProp := fun v =>
  Nat.le_zero.1 (h0 v ▸ level_le_inst h ls v)

end Laws
