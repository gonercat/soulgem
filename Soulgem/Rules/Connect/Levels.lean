module

public import Soulgem.Rules.Connect.Check
public import Soulgem.Rules.Leaves

/-! The judgements at instances of the level parameters. The evaluator needs it for each closure of a polymorphic term. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

/-- What an environment declares uses its own level parameters and the declared numbers of levels. Every clause is a test on terms. -/
structure ScopedEnv (E : Env) : Prop where
  const : ∀ c ∈ E.consts, Cnt E c.univs c.type
  eqn : ∀ q ∈ E.eqns, Cnt E q.univs q.lhs ∧ Cnt E q.univs q.rhs
  proj : ∀ p ∈ E.projections, Cnt E p.univs p.type ∧ ∀ d ∈ E.consts, d.name = p.typeName → d.univs = p.univs
  prf : ∀ p ∈ E.proofProjections, (Cnt E p.univs p.type ∧ p.family.LScoped p.univs ∧ ∀ l ∈ p.proofs, l.Scoped p.univs) ∧ ∀ d ∈ E.consts, d.name = p.typeName → d.univs = p.univs

def CtxCnt (E : Env) (n : Nat) (Γ : Ctx) : Prop := ∀ A ∈ Γ, Cnt E n A

theorem ctxCnt_nil {E : Env} {n : Nat} : CtxCnt E n [] := fun _ h => nomatch h

theorem CtxCnt.cons {E : Env} {n : Nat} {Γ : Ctx} {A : Term} (h : CtxCnt E n Γ) (h' : Cnt E n A) : CtxCnt E n (A :: Γ) := fun B hB => by
  cases hB with
  | head => exact h'
  | tail _ hB => exact h B hB

theorem ScopedEnv.leaves {E : Env} (hE : ScopedEnv E) (n : Nat) : LeafEnv E n (cntLeaf E n) False where
  sort h := h
  imax h h' := ⟨h, h'⟩
  const hc _ h h' := ⟨⟨⟨_, hc, rfl, h⟩, h'⟩, (hE.const _ hc).instL h h', nofun⟩
  eqn hq _ h h' := ⟨⟨(hE.eqn _ hq).1.instL h h', nofun⟩, (hE.eqn _ hq).2.instL h h', nofun⟩
  proj hp _ h := have ⟨⟨d, h2, h3, h4⟩, h5⟩ := h; ⟨trivial, (hE.proj _ hp).1.instL (h4.trans ((hE.proj _ hp).2 d h2 h3)) h5, nofun⟩
  prf hp _ h := have ⟨⟨d, h2, h3, h4⟩, h5⟩ := h; ⟨trivial, (hE.prf _ hp).1.1.instL (h4.trans ((hE.prf _ hp).2 d h2 h3)) h5, nofun⟩
  lit _ := trivial

theorem _root_.OwnTheory.ClosedEnv.leaves {E : Env} (hE : ClosedEnv E) (n : Nat) : LeafEnv E n {} True where
  sort _ := trivial
  imax _ _ := trivial
  const hc _ _ _ := ⟨trivial, all_true _, fun _ => below_instL.2 (hE.const _ hc)⟩
  eqn hq _ _ _ := ⟨⟨all_true _, fun _ => below_instL.2 (hE.eqn _ hq).1⟩, all_true _, fun _ => below_instL.2 (hE.eqn _ hq).2⟩
  proj hp _ _ := ⟨trivial, all_true _, fun _ => below_instL.2 (hE.proj _ hp)⟩
  prf hp _ _ := ⟨trivial, all_true _, fun _ => below_instL.2 (hE.prf _ hp)⟩
  lit _ := trivial

theorem hasType_cnt {E : Env} {n : Nat} (hE : ScopedEnv E) {Γ : Ctx} {e A : Term} (hΓ : CtxCnt E n Γ) (h : HasType E n Γ e A) : Cnt E n e ∧ Cnt E n A :=
  (hasType_in (hE.leaves n) ⟨hΓ, nofun⟩ h).imp And.left And.left

theorem defEq_cnt {E : Env} {n : Nat} (hE : ScopedEnv E) {Γ : Ctx} {e e' : Term} (hΓ : CtxCnt E n Γ) (h : DefEq E n Γ e e') : Cnt E n e ∧ Cnt E n e' :=
  (defEq_in (hE.leaves n) ⟨hΓ, nofun⟩ h).imp And.left And.left

theorem hasType_closed {E : Env} {n : Nat} (K : ClosedEnv E) {e A : Term} (h : HasType E n [] e A) : e.Below 0 :=
  (hasType_in (K.leaves n) (Γ := []) ⟨fun _ h => (nomatch h), fun _ => True.intro⟩ h).1.2 trivial

theorem ctxOK_cnt {E : Env} {n : Nat} (hE : ScopedEnv E) {Γ : Ctx} (h : CtxOK E n Γ) : CtxCnt E n Γ := by
  induction h with
  | nil => exact nofun
  | cons _ hA ih => exact ih.cons (hasType_cnt hE ih hA.choose_spec).1

variable {E : Env} {n m : Nat} {us : List Level} (hE : ScopedEnv E) (hn : us.length = n) (hs : ∀ u ∈ us, u.Scoped m)
include hE hn hs

theorem map_scoped {ls : List Level} (h : ∀ l ∈ ls, l.Scoped n) : ∀ l ∈ ls.map (·.inst us), l.Scoped m := fun l hl => by
  obtain ⟨l, h1, rfl⟩ := List.mem_map.1 hl
  exact Level.inst_scoped (h l h1) hn hs

mutual

theorem hasType_instL {Γ : Ctx} {e A : Term} (hΓ : CtxCnt E n Γ) : HasType E n Γ e A → HasType E m (Γ.map (·.instL us)) (e.instL us) (A.instL us)
  | .var h => by rw [instL_shift]; exact .var (by rw [List.getElem?_map, h]; rfl)
  | .sort h => .sort (Level.inst_scoped h hn hs)
  | .const h1 h2 h3 => by
    rw [instL_instL (h2 ▸ (hE.const _ h1).scoped)]
    exact .const h1 (by rw [List.length_map, h2]) (map_scoped hE hn hs h3)
  | .app hf ha => by rw [instL_inst]; exact .app (hasType_instL hΓ hf) (hasType_instL hΓ ha)
  | .lam hA hb => .lam (hasType_instL hΓ hA) (hasType_instL (hΓ.cons (hasType_cnt hE hΓ hA).1) hb)
  | .pi hA hB => .pi (hasType_instL hΓ hA) (hasType_instL (hΓ.cons (hasType_cnt hE hΓ hA).1) hB)
  | .letE hA he hb => .letE (hasType_instL hΓ hA) (hasType_instL hΓ he) (by have := hasType_instL hΓ hb; rwa [instL_inst] at this)
  | .proj hp h => by
    have := hasType_instL hΓ h
    obtain ⟨⟨d, h1, h2, h3⟩, _⟩ := (all_apps.1 (hasType_cnt hE hΓ h).2).1
    have hl := h3.trans ((hE.proj _ hp).2 d h1 h2)
    rw [instL_apps] at this
    rw [instL_apps, instL_instL (hl ▸ (hE.proj _ hp).1.scoped), List.map_append]
    exact .proj hp this
  | .proofProj hp h0 h1 h => by
    have := hasType_instL hΓ h
    have h1 := hasType_instL ctxCnt_nil h1
    obtain ⟨⟨d, h2, h3, h4⟩, _⟩ := (all_apps.1 (hasType_cnt hE hΓ h).2).1
    obtain ⟨⟨h5, h6, h7⟩, h8⟩ := hE.prf _ hp
    have hl := h4.trans (h8 d h2 h3)
    rw [instL_apps] at this
    rw [instL_instL (hl ▸ h5.scoped), instL_instL (hl ▸ h6)] at h1
    rw [instL_apps, instL_instL (hl ▸ h5.scoped), List.map_append]
    exact .proofProj hp (fun l hl' => by rw [← Level.inst_inst (hl ▸ h7 l hl')]; exact fun v => by rw [Level.eval_inst]; exact h0 l hl' _) h1 this
  | .lit h => .lit (by have := hasType_instL hΓ h; rwa [expand_instL] at this)
  | .conv h h' => .conv (hasType_instL hΓ h) (defEq_instL hΓ h')

theorem defEq_instL {Γ : Ctx} {e e' : Term} (hΓ : CtxCnt E n Γ) : DefEq E n Γ e e' → DefEq E m (Γ.map (·.instL us)) (e.instL us) (e'.instL us)
  | .refl h => .refl (hasType_instL hΓ h)
  | .symm h => .symm (defEq_instL hΓ h)
  | .trans h h' => .trans (defEq_instL hΓ h) (defEq_instL hΓ h')
  | .sort h h' e => .sort (Level.inst_scoped h hn hs) (Level.inst_scoped h' hn hs) e.map_inst
  | .const h h' e => .const (hasType_instL hΓ h) (hasType_instL hΓ h') e.map_inst
  | .app hf hf' h ha ha' h' => .app (hasType_instL hΓ hf) (hasType_instL hΓ hf') (defEq_instL hΓ h) (hasType_instL hΓ ha) (hasType_instL hΓ ha') (defEq_instL hΓ h')
  | .lam hA h h' => .lam (hasType_instL hΓ hA) (defEq_instL hΓ h) (defEq_instL (hΓ.cons (hasType_cnt hE hΓ hA).1) h')
  | .pi hA h hB h' =>
    have h1 := hΓ.cons (hasType_cnt hE hΓ hA).1
    .pi (hasType_instL hΓ hA) (defEq_instL hΓ h) (hasType_instL h1 hB) (defEq_instL h1 h')
  | .proj h h' e => .proj (hasType_instL hΓ h) (hasType_instL hΓ h') (defEq_instL hΓ e)
  | .beta hb ha => by rw [instL_inst]; exact .beta (hasType_instL (hΓ.cons (hasType_cnt hE hΓ ha).2) hb) (hasType_instL hΓ ha)
  | .eta h => by simp only [instL, instL_shift]; exact .eta (hasType_instL hΓ h)
  | .proofIrrel hP h h' => .proofIrrel (hasType_instL hΓ hP) (hasType_instL hΓ h) (hasType_instL hΓ h')
  | .zeta hA he hb => by rw [instL_inst]; exact .zeta (hasType_instL hΓ hA) (hasType_instL hΓ he) (by have := hasType_instL hΓ hb; rwa [instL_inst] at this)
  | .lit h => by rw [expand_instL]; exact .lit (by have := hasType_instL hΓ h; rwa [expand_instL] at this)
  | .eqn hq h1 h2 => by
    rw [instL_instL (h1 ▸ (hE.eqn _ hq).1.scoped), instL_instL (h1 ▸ (hE.eqn _ hq).2.scoped)]
    exact .eqn hq (by rw [List.length_map, h1]) (map_scoped hE hn hs h2)

end

omit hE hn hs

/-! ### Typed at every level instance: what the run knows of a term, whatever levels a constant brings -/

variable {k : Nat} {us' : List Level}

end Laws
