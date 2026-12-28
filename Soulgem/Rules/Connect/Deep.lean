module

public import Soulgem.Rules.Connect.Adds

/-! Route A: the deep theorem supplies every comparison. Two premises are open: `Regular` and `Injective`. `Books` is about declarations. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {o : Bool}

/-- A type of a term is a type. The rule of conversion does not ask it. -/
def Regular (E : Env) : Prop := ∀ {n Γ e A}, CtxOK E n Γ → HasType E n Γ e A → IsType E n Γ A

/-- A former determines its arguments, and a sort is no function type: sorts, function types, and the types of blocks and `Quot`, parameters and indices. -/
structure Injective (E : Env) : Prop where
  sort {n Γ l l'} : CtxOK E n Γ → DefEq E n Γ (.sort l) (.sort l') → LevelsEquiv [l] [l']
  pi {n Γ A B A' B'} : CtxOK E n Γ → IsType E n Γ (.pi A B) → IsType E n Γ (.pi A' B') → DefEq E n Γ (.pi A B) (.pi A' B') →
    DefEq E n Γ A A' ∧ DefEq E n (A :: Γ) B B'

/-- What is known of declarations. `closed` and `levels` are tests on terms, `wf` gives the names. -/
structure Books (E : Env) : Prop where
  wf : ∃ o, Env.WF o E
  closed : ClosedEnv E
  levels : ScopedEnv E
  adds : Adds E
  uniq : ∀ {n Γ e A A'}, CtxOK E n Γ → HasType E n Γ e A → HasType E n Γ e A' → DefEq E n Γ A A'

variable {E : Env} {n : Nat} {Γ : Ctx}

/-! ### The type of a projection, from the type of the structure -/

theorem mem_projections {B : Block} {p : Projection} (h : p ∈ B.projections) : p.univs = B.univs ∧ p.typeName ∈ B.names := by
  simp only [Block.projections, List.mem_flatMap] at h
  obtain ⟨f, hf, h⟩ := h
  split at h
  · cases h
  · obtain ⟨c, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    exact ⟨rfl, List.mem_map.2 ⟨f, hf, rfl⟩⟩

theorem unique_mem {α β : Type _} {g : α → List β} {l : List α} (h : (l.flatMap g).Nodup) {a b : α} {x : β} (ha : a ∈ l) (hb : b ∈ l)
    (h1 : x ∈ g a) (h2 : x ∈ g b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, h3, h4⟩ := h
    rcases List.mem_cons.1 ha with e | ma <;> rcases List.mem_cons.1 hb with e' | mb
    · exact e.trans e'.symm
    · exact (h4 _ (e ▸ h1) _ (List.mem_flatMap.2 ⟨_, mb, h2⟩) rfl).elim
    · exact (h4 _ (e' ▸ h2) _ (List.mem_flatMap.2 ⟨_, ma, h1⟩) rfl).elim
    · exact ih h3 ma mb

theorem nodup_mem {α β : Type _} {g : α → List β} {l : List α} (h : (l.flatMap g).Nodup) {a : α} (ha : a ∈ l) : (g a).Nodup := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.1 ha with e | ma
    · exact e ▸ h.1
    · exact ih h.2.1 ma

theorem wf_nodup (h : Env.WF o E) : (E.flatMap fun d => d.consts.map (·.name)).Nodup := by
  cases h with
  | nil => exact .nil
  | cons _ _ h => rwa [Env.consts, List.map_flatMap] at h

theorem Books.names (K : Books E) {c c' : Const} (h : c ∈ E.consts) (h' : c' ∈ E.consts) (e : c.name = c'.name) : c = c' := by
  have := wf_nodup K.wf.choose_spec
  rw [← List.map_flatMap] at this
  exact unique_mem (g := fun c : Const => [c.name]) (by rw [← List.map_eq_flatMap]; exact this) h h' (List.mem_singleton.2 rfl) (List.mem_singleton.2 e)

theorem own_const {B : Block} (hB : .induct B ∈ E) {f : Family} (hf : f ∈ B.own) : ⟨f.name, B.univs, pis B.params (B.famType f)⟩ ∈ E.consts :=
  List.mem_flatMap.2 ⟨_, hB, by simp only [Decl.consts, Block.typeConsts, List.mem_append, List.mem_map]; exact .inl (.inl ⟨f, hf, rfl⟩)⟩

/-- `b` has at least the types of `a`, and is equal to it. -/
def Red (E : Env) (n : Nat) (Γ : Ctx) (a b : Term) : Prop := ∀ {T}, HasType E n Γ a T → HasType E n Γ b T ∧ DefEq E n Γ a b

variable (K : Books E) (R : Regular E) (J : Injective E)

include K in
theorem Red.const {c : Lean.Name} {ls ls' : List Level} (e : LevelsEquiv ls ls') (hs : ∀ d ∈ E.consts, d.name = c → ls'.length = d.univs)
    (h2 : ∀ l ∈ ls', l.Scoped n) (hΓ : CtxOK E n Γ) : Red E n Γ (.const c ls) (.const c ls') := fun t => by
  obtain ⟨d, hd, rfl, i⟩ := const_ty t rfl
  have ⟨⟨d', h3, h4, h5⟩, h6⟩ := (hasType_cnt K.levels (ctxOK_cnt K.levels hΓ) t).1
  cases K.names h3 hd h4
  have h := Adds.const_eq (Γ := Γ) K.closed K.levels K.adds hd h5 (hs _ hd rfl) h6 h2 e
  exact ⟨i.elim (fun e => e ▸ h.right) (.conv h.right), h.eq⟩

theorem head_ty {as : List Term} : ∀ {g X : Term}, HasType E n Γ (Term.apps g as) X → ∃ T, HasType E n Γ g T := by
  induction as with
  | nil => exact fun h => ⟨_, h⟩
  | cons a as ih =>
    intro g X h
    obtain ⟨_, h⟩ := ih (g := .app g a) h
    obtain ⟨_, _, h, _⟩ := app_ty h rfl
    exact ⟨_, h⟩

/-! ### Unique types -/

include K R J

omit K J in
theorem inst_congr {A B a a' : Term} {l : Level} (hΓ : CtxOK E n Γ) (hB : HasType E n (A :: Γ) B (.sort l)) (ha : HasType E n Γ a A)
    (ha' : HasType E n Γ a' A) (e : DefEq E n Γ a a') : DefEq E n Γ (B.inst a) (B.inst a') :=
  have ⟨_, hA⟩ := R hΓ ha
  have hl : HasType E n Γ (.lam A B) (.pi A (.sort l)) := .lam hA hB
  .trans (.symm (.beta hB ha)) (.trans (.app hl hl (.refl hl) ha ha' e) (.beta hB ha'))

/-- Equal terms have a common type. -/
theorem common {Γ : Ctx} {e e' : Term} (hΓ : CtxOK E n Γ) : DefEq E n Γ e e' → ∃ T, HasType E n Γ e T ∧ HasType E n Γ e' T
  | .refl h => ⟨_, h, h⟩
  | .symm h => have ⟨T, h1, h2⟩ := common hΓ h; ⟨T, h2, h1⟩
  | .trans h h' =>
    have ⟨T, h1, h2⟩ := common hΓ h
    have ⟨_, h3, h4⟩ := common hΓ h'
    ⟨T, h1, .conv h4 (K.uniq hΓ h3 h2)⟩
  | .sort (l := l) (l' := l') h h' e => ⟨.sort l.succ, .sort h, .conv (.sort h') (.sort h' h fun v => by
      have := e v
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this ⊢
      simp only [Level.eval, this])⟩
  | .const h h' e => by
    have ⟨⟨d', h3, h4, h5⟩, h6⟩ := (hasType_cnt K.levels (ctxOK_cnt K.levels hΓ) h').1
    exact ⟨_, h, (Red.const K e (fun d hd hn => K.names hd h3 (hn.trans h4.symm) ▸ h5) h6 hΓ h).1⟩
  | .app hf hf' h ha ha' h' => by
    have ⟨_, hP⟩ := R hΓ hf
    obtain ⟨_, _, _, hB, _⟩ := pi_ty hP rfl
    exact ⟨_, .app hf ha, .conv (.app hf' ha') (.symm (inst_congr R hΓ hB ha ha' h'))⟩
  | .lam hA h h' => by
    obtain ⟨S, h1, h2⟩ := common hΓ h
    have hA' := HasType.conv h2 (K.uniq hΓ h1 hA)
    have hΔ := hΓ.cons ⟨_, hA⟩
    obtain ⟨T, h3, h4⟩ := common hΔ h'
    have ⟨_, hT⟩ := R hΔ h3
    exact ⟨_, .lam hA h3, .conv (.lam hA' (retype_ctx' K.closed (.symm h) h4)) (.symm (.pi hA h hT (.refl hT)))⟩
  | .pi hA h hB h' => by
    obtain ⟨S, h1, h2⟩ := common hΓ h
    have hA' := HasType.conv h2 (K.uniq hΓ h1 hA)
    have hΔ := hΓ.cons ⟨_, hA⟩
    obtain ⟨T, h3, h4⟩ := common hΔ h'
    exact ⟨_, .pi hA hB, .pi hA' (retype_ctx' K.closed (.symm h) (.conv h4 (K.uniq hΔ h3 hB)))⟩
  | .proj h h' hs => by
    obtain ⟨ls, P, Ps, hp, h1, _⟩ := proj_ty h rfl
    obtain ⟨S, h3, h4⟩ := common hΓ hs
    have h5 := HasType.conv h4 (K.uniq hΓ h3 h1)
    have ⟨_, h6⟩ := R hΓ (hp.typed h1)
    simp only [apps, List.foldl_append, List.foldl_cons, List.foldl_nil] at h6
    obtain ⟨A, B, hf, ha, _⟩ := app_ty h6 rfl
    have ha' := HasType.conv h5 (K.uniq hΓ h1 ha)
    have e := DefEq.app hf hf (.refl hf) ha ha' hs
    refine ⟨_, hp.typed h1, .conv (hp.typed h5) ?_⟩
    simp only [apps, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact .symm e
  | .beta hb ha => have ⟨_, hA⟩ := R hΓ ha; ⟨_, .app (.lam hA hb) ha, hasType_inst K.closed hb ha⟩
  | .eta (A := A) (B := B) h => by
    have ⟨_, hP⟩ := R hΓ h
    obtain ⟨_, _, hA, _, _⟩ := pi_ty hP rfl
    refine ⟨.pi A B, .lam hA ?_, h⟩
    have := HasType.app (hasType_shift K.closed (B := A) h) (.var rfl)
    rwa [show (B.shift 1 1).inst (.var 0) = B from ?_] at this
    rw [inst_eq, shift_subst]
    refine (subst_congr fun i => ?_).trans subst_var
    cases i with
    | zero => rfl
    | succ i => rfl
  | .proofIrrel _ h h' => ⟨_, h, h'⟩
  | .zeta hA he hb => ⟨_, .letE hA he hb, hb⟩
  | .lit h => ⟨_, .lit h, h⟩
  | .eqn (q := q) (ls := ls) hq h1 h2 => by
    obtain ⟨Θ, l, r, R, e1, e2, -, hΘ, hR, hl, hr, -⟩ := (K.adds.eqn _ hq).sides
    obtain ⟨_, hT⟩ : IsType E q.univs [] (pis Θ R) := isType_pis hΘ (by simpa using hR)
    have side {f : Term} (hf : HasType E q.univs Θ.reverse f R) : HasType E n Γ ((lams Θ f).instL ls) ((pis Θ R).instL ls) := by
      have h := hasType_lams hΘ (by simpa using hf)
      exact hasType_nil K.closed (by rw [below_instL]; exact hasType_closed K.closed h) (by rw [below_instL]; exact hasType_closed K.closed hT)
        (hasType_instL K.levels h1 h2 ctxCnt_nil h)
    exact ⟨_, e1 ▸ side hl, e2 ▸ side hr⟩

/-- Equal terms have equal types. -/
theorem unique {e e' A A' : Term} (hΓ : CtxOK E n Γ) (h : HasType E n Γ e A) (h' : HasType E n Γ e' A') (e0 : DefEq E n Γ e e') : DefEq E n Γ A A' :=
  have ⟨_, h1, h2⟩ := common K R J hΓ e0
  .trans (K.uniq hΓ h h1) (K.uniq hΓ h2 h')

/-! ### The comparisons of the laws -/

/-- `neutral` and `At.exposed`. -/
theorem A.domain {g D C D' C' : Term} (hΓ : CtxOK E n Γ) (h : HasType E n Γ g (.pi D C)) (h' : HasType E n Γ g (.pi D' C')) : DefEq E n Γ D D' :=
  (J.pi hΓ (R hΓ h) (R hΓ h') (K.uniq hΓ h h')).1

end Laws
