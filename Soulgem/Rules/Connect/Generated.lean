module

public import Soulgem.Rules.TAdds
public import Soulgem.Rules.Connect.Inversion

/-! What a declaration generates is typed once, at its declaration, by the run. Every use of an equation then has its premise. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {S E : Env} {n k : Nat} {Γ : Ctx}

/-! ### From one environment into another -/

/-- Projections that differ in how the levels of their proofs are spelled. -/
def SameProjection (p p' : ProofProjection) : Prop :=
  { p' with proofs := [] } = { p with proofs := [] } ∧ ∀ ls, (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) → ∀ l ∈ p'.proofs, (l.inst ls).AlwaysProp

/-- `E` types the constants of `S`, proves its equations and has its projections. -/
structure Into (S E : Env) : Prop where
  const : ∀ c ∈ S.consts, ∀ {n Γ ls}, ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) → HasType E n Γ (.const c.name ls) (c.type.instL ls)
  eqn : ∀ q ∈ S.eqns, ∀ {n Γ ls}, ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → DefEq E n Γ (q.lhs.instL ls) (q.rhs.instL ls)
  proj : ∀ p ∈ S.projections, p ∈ E.projections
  prf : ∀ p ∈ S.proofProjections, ∃ p' ∈ E.proofProjections, SameProjection p p'

theorem Into.of (h : ∀ d ∈ S, d ∈ E) : Into S E :=
  have up {β : Type _} {f : Decl → List β} {x : β} (hx : x ∈ S.flatMap f) : x ∈ E.flatMap f := have ⟨d, h1, h2⟩ := List.mem_flatMap.1 hx; List.mem_flatMap.2 ⟨d, h d h1, h2⟩
  ⟨fun _ hc => .const (up hc), fun _ hq => .eqn (up hq), fun _ => up, fun p hp => ⟨p, up hp, rfl, fun _ => id⟩⟩

mutual

theorem hasType_into (s : Into S E) {Γ : Ctx} {e A : Term} : HasType S n Γ e A → HasType E n Γ e A
  | .var h => .var h
  | .sort h => .sort h
  | .const h h1 h2 => s.const _ h h1 h2
  | .app hf ha => .app (hasType_into s hf) (hasType_into s ha)
  | .lam hA hb => .lam (hasType_into s hA) (hasType_into s hb)
  | .pi hA hB => .pi (hasType_into s hA) (hasType_into s hB)
  | .letE hA he hb => .letE (hasType_into s hA) (hasType_into s he) (hasType_into s hb)
  | .proj hp h => .proj (s.proj _ hp) (hasType_into s h)
  | .proofProj hp h0 h1 h => by
    obtain ⟨_, hp', e, he⟩ := s.prf _ hp
    obtain ⟨e1, e2, -, e3, e4, -⟩ := (ProofProjection.mk.injEq ..).mp e
    have := HasType.proofProj hp' (he _ h0) (e3 ▸ e4 ▸ hasType_into s h1) (e1 ▸ hasType_into s h)
    rwa [e1, e2, e3] at this
  | .lit h => .lit (hasType_into s h)
  | .conv h h' => .conv (hasType_into s h) (defEq_into s h')

theorem defEq_into (s : Into S E) {Γ : Ctx} {e e' : Term} : DefEq S n Γ e e' → DefEq E n Γ e e'
  | .refl h => .refl (hasType_into s h)
  | .symm h => .symm (defEq_into s h)
  | .trans h h' => .trans (defEq_into s h) (defEq_into s h')
  | .sort h h' e => .sort h h' e
  | .const h h' e => .const (hasType_into s h) (hasType_into s h') e
  | .app hf hf' h ha ha' h' => .app (hasType_into s hf) (hasType_into s hf') (defEq_into s h) (hasType_into s ha) (hasType_into s ha') (defEq_into s h')
  | .lam hA h h' => .lam (hasType_into s hA) (defEq_into s h) (defEq_into s h')
  | .pi hA h hB h' => .pi (hasType_into s hA) (defEq_into s h) (hasType_into s hB) (defEq_into s h')
  | .proj h h' e => .proj (hasType_into s h) (hasType_into s h') (defEq_into s e)
  | .beta hb ha => .beta (hasType_into s hb) (hasType_into s ha)
  | .eta h => .eta (hasType_into s h)
  | .proofIrrel hP h h' => .proofIrrel (hasType_into s hP) (hasType_into s h) (hasType_into s h')
  | .zeta hA he hb => .zeta (hasType_into s hA) (hasType_into s he) (hasType_into s hb)
  | .lit h => .lit (hasType_into s h)
  | .eqn hq h1 h2 => s.eqn _ hq h1 h2

end

/-! ### Telescopes -/

theorem isType_pis {R : Term} : ∀ {Θ : Tele} {Γ : Ctx}, IsTele E n Γ Θ → IsType E n (Θ.reverse ++ Γ) R → IsType E n Γ (pis Θ R)
  | [], _, _, h => h
  | A :: Θ, Γ, hΘ, h => have ⟨_, hA⟩ := hΘ.1; have ⟨_, h⟩ := isType_pis (Θ := Θ) hΘ.2 (by simpa using h); ⟨_, .pi hA h⟩

theorem isTele_ctx : ∀ {Θ : Tele} {Γ : Ctx}, CtxOK E n Γ → IsTele E n Γ Θ → CtxOK E n (Θ.reverse ++ Γ)
  | [], _, h, _ => h
  | A :: Θ, Γ, h, ht => by have := isTele_ctx (Θ := Θ) (h.cons ht.1) ht.2; simpa using this

/-! ### More level parameters -/

section
variable {o : Bool} (hE : Env.WF o E)
include hE

theorem hasType_univs {m : Nat} (h : n ≤ m) {Γ : Ctx} (hΓ : CtxOK E n Γ) {e A : Term} (ht : HasType E n Γ e A) : HasType E m Γ e A := by
  have := hE.instL hΓ (us := Level.params n) (m := m) (by simp [Level.params]) (fun l hl => Level.Scoped.mono (Level.params_scoped l hl) h) ht
  rwa [instL_params, instL_params, show Γ.map (·.instL (Level.params n)) = Γ from (List.map_congr_left fun t _ => instL_params).trans (List.map_id _)] at this

theorem defEq_univs {m : Nat} (h : n ≤ m) {Γ : Ctx} (hΓ : CtxOK E n Γ) {e e' : Term} (ht : DefEq E n Γ e e') : DefEq E m Γ e e' := by
  have := hE.eq_instL hΓ (us := Level.params n) (m := m) (by simp [Level.params]) (fun l hl => Level.Scoped.mono (Level.params_scoped l hl) h) ht
  rwa [instL_params, instL_params, show Γ.map (·.instL (Level.params n)) = Γ from (List.map_congr_left fun t _ => instL_params).trans (List.map_id _)] at this

theorem ctxOK_univs {m : Nat} (h : n ≤ m) {Γ : Ctx} (hΓ : CtxOK E n Γ) : CtxOK E m Γ := by
  induction hΓ with
  | nil => exact .nil
  | cons h1 h2 ih => exact ih.cons (h2.imp fun _ => hasType_univs hE h h1)

end

theorem recUnivs_le {B : Block} : B.univs ≤ B.recUnivs := by unfold Block.recUnivs; split <;> omega

/-! ### Propositions with projections -/

theorem level_le_inst {a b : Level} (h : a.LE b) (ls : List Level) : (a.inst ls).LE (b.inst ls) := fun v => by
  rw [Level.eval_inst, Level.eval_inst]; exact h _

/-- So at levels where the structure is a proposition, each field is one too. -/
theorem field_prop {a b : Level} (h : a.LE b) {ls : List Level} (h0 : (b.inst ls).AlwaysProp) : (a.inst ls).AlwaysProp := fun v =>
  Nat.le_zero.1 (h0 v ▸ level_le_inst h ls v)

/-! ### Names -/

theorem unique_mem {α β : Type _} {g : α → List β} {l : List α} (h : (l.flatMap g).Nodup) {a b : α} {x : β} (ha : a ∈ l) (hb : b ∈ l)
    (h1 : x ∈ g a) (h2 : x ∈ g b) : a = b := by
  induction l <;> grind

theorem nodup_mem {α β : Type _} {g : α → List β} {l : List α} (h : (l.flatMap g).Nodup) {a : α} (ha : a ∈ l) : (g a).Nodup := by
  grind

theorem _root_.LeanRules.Env.WF.nodup {o : Bool} (h : Env.WF o E) : (E.consts.map (·.name)).Nodup := by
  cases h with
  | nil => exact .nil
  | cons _ _ h => exact h

theorem own_const {B : Block} (hB : .induct B ∈ E) {f : Family} (hf : f ∈ B.own) : ⟨f.name, B.univs, pis B.params (B.famType f)⟩ ∈ E.consts :=
  List.mem_flatMap.2 ⟨_, hB, by simp only [Decl.consts, Block.typeConsts, List.mem_append, List.mem_map]; exact .inl (.inl ⟨f, hf, rfl⟩)⟩

end Laws

namespace Soulgem.Conn
abbrev IsTyCon := _root_.Main.IsTyCon
end Soulgem.Conn
