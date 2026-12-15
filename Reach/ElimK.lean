import Reach.GoodB
/-!
# `elimK` as the reach chain reads it

`nestedE` (Defs.lean) translates a nested declaration with `elimK`, the kernel's `elim_nested_inductive_fn` on the
kernel's `Expr` with lets kept, its containers read from the log by `indKOf`. The chain needs two facts about it:
it keeps the user types' constructor names (`elimK_ctorNames`, read by `nestedE_ctorNames`), and it runs equal at
two container readers and two freshness tests that agree where it reads (`elimK_cg`, read by `nestedE_agree`). They
replace the lemmas the chain proved of Spec's `elim` on `VExpr`, which `nestedE` no longer runs.
-/
namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-! ## Invariants of `EMK` computations -/

section
variable (I : ElimStK → Prop)

/-- `x` keeps `I`: from an `I` state, a success ends in an `I` state. -/
def PresK {α : Type} (x : EMK α) : Prop :=
  ∀ s, I s → match x.run s with
    | .ok (_, s') => I s'
    | .error _ => True

end

/-- What `x` returns when it succeeds. -/
def PostK {α : Type} (P : α → Prop) (x : EMK α) : Prop :=
  ∀ s, match x.run s with
    | .ok (a, _) => P a
    | .error _ => True

section
variable {I : ElimStK → Prop}

theorem PresK.pure' {α : Type} (a : α) : PresK I (pure a : EMK α) := fun _ h => h

theorem PresK.bind' {α β : Type} {x : EMK α} {f : α → EMK β} (hx : PresK I x) (hf : ∀ a, PresK I (f a)) :
    PresK I (x >>= f) := fun s hs => by
  have h1 := hx s hs
  simp only [StateT.run_bind]
  revert h1
  cases x.run s with
  | error e => intro; trivial
  | ok p => intro h1; exact hf p.1 p.2 h1

theorem PresK.bind_post {α β : Type} {x : EMK α} {P : α → Prop} {f : α → EMK β} (hx : PresK I x)
    (hp : PostK P x) (hf : ∀ a, P a → PresK I (f a)) : PresK I (x >>= f) := fun s hs => by
  have h1 := hx s hs
  have h2 := hp s
  simp only [StateT.run_bind]
  revert h1 h2
  cases x.run s with
  | error e => intro _ _; trivial
  | ok p => intro h1 h2; exact hf p.1 h2 p.2 h1

theorem PresK.get_bind' {β : Type} {f : ElimStK → EMK β} (hf : ∀ s₀, I s₀ → PresK I (f s₀)) :
    PresK I (get >>= f) := fun s hs => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; exact hf s hs s hs

theorem PresK.modify' {f : ElimStK → ElimStK} (hf : ∀ s, I s → I (f s)) :
    PresK I (modify f : EMK Unit) := fun s hs => hf s hs

theorem PresK.throw' {α : Type} (e : String) : PresK I (throw e : EMK α) := fun _ _ => trivial

theorem PresK.mapM' {α β : Type} {f : α → EMK β} (hf : ∀ a, PresK I (f a)) :
    ∀ l : List α, PresK I (l.mapM f)
  | [] => by simpa using PresK.pure' []
  | a :: l => by
    simp only [List.mapM_cons]
    exact PresK.bind' (hf a) fun b => PresK.bind' (PresK.mapM' hf l) fun _ => PresK.pure' _

theorem PresK.forIn' {α β : Type} {f : α → β → EMK (ForInStep β)} (hf : ∀ a b, PresK I (f a b)) :
    ∀ (l : List α) (b : β), PresK I (forIn l b f)
  | [], b => by simpa using PresK.pure' b
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine PresK.bind' (hf a b) fun r => ?_
    cases r with
    | done b => exact PresK.pure' b
    | yield b => exact PresK.forIn' hf l b

/-- `uniqueNameK` changes only `nextIdx`. -/
theorem uniqueNameK_pres (hI : ∀ s k, I s → I { s with nextIdx := k }) (contains : Name → Bool) (base : Name) :
    PresK I (uniqueNameK contains base) := fun s hs => by
  unfold uniqueNameK
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases uniqueNameK.loop contains base 10000 s.nextIdx with
  | ok p =>
    obtain ⟨r, i⟩ := p
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
    exact hI s _ hs
  | error e => exact trivial

end

theorem PostK.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : PostK P (pure a : EMK α) := fun _ => h

theorem PostK.throw' {α : Type} {P : α → Prop} (e : String) : PostK P (throw e : EMK α) := fun _ => trivial

theorem PostK.bind' {α β : Type} {P : β → Prop} {x : EMK α} {f : α → EMK β} (hf : ∀ a, PostK P (f a)) :
    PostK P (x >>= f) := fun s => by
  simp only [StateT.run_bind]
  cases x.run s with
  | error e => trivial
  | ok p => exact hf p.1 p.2

theorem PostK.bind_post {α β : Type} {P : α → Prop} {Q : β → Prop} {x : EMK α} {f : α → EMK β}
    (hx : PostK P x) (hf : ∀ a, P a → PostK Q (f a)) : PostK Q (x >>= f) := fun s => by
  have h1 := hx s
  simp only [StateT.run_bind]
  revert h1
  cases x.run s with
  | error e => intro; trivial
  | ok p => intro h1; exact hf p.1 h1 p.2

theorem mapM_name {f : Constructor → EMK Constructor} (hf : ∀ x, PostK (fun y => y.name = x.name) (f x)) :
    ∀ l : List Constructor, PostK (fun ys => ys.map (·.name) = l.map (·.name)) (l.mapM f)
  | [] => PostK.pure' rfl
  | a :: l => by
    simp only [List.mapM_cons]
    exact PostK.bind_post (hf a) fun b hb => PostK.bind_post (mapM_name hf l) fun bs hbs =>
      PostK.pure' (by simp only [List.map_cons, hb, hbs])

/-! ## `elimK` keeps the user types' names and constructor names -/

/-- The first `ts.length` types of the state carry `ts`'s names and constructor names. -/
def CInvK (ts : List InductiveType) (s : ElimStK) : Prop :=
  ts.length ≤ s.types.size ∧ ∀ i (h : i < ts.length),
    (s.types[i]!).name = ts[i].name ∧ (s.types[i]!).ctors.map (·.name) = ts[i].ctors.map (·.name)

section
variable {ts : List InductiveType}

theorem CInvK.push {s : ElimStK} (h : CInvK ts s) (t : InductiveType) :
    CInvK ts { s with types := s.types.push t } := by
  refine ⟨by simp; have := h.1; omega, fun i hi => ?_⟩
  have hs : i < s.types.size := by have := h.1; omega
  simp only [getElem!_pos (s.types.push t) i (by simp; omega), Array.getElem_push_lt hs,
    ← getElem!_pos s.types i hs]
  exact h.2 i hi

theorem CInvK.set {s s₀ : ElimStK} (h : CInvK ts s) {i : Nat} (hi : i < s₀.types.size) (h₀ : CInvK ts s₀)
    (cs : List Constructor) (hcs : cs.map (·.name) = (s₀.types[i]).ctors.map (·.name)) :
    CInvK ts { s with types := s.types.set! i { s₀.types[i] with ctors := cs } } := by
  refine ⟨by simp; exact h.1, fun k hk => ?_⟩
  have hks : k < s.types.size := by have := h.1; omega
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hik : i = k
  · subst hik
    rw [getElem!_pos _ i (by simp; exact hks), Array.getElem_setIfInBounds_self (by simp; exact hks)]
    show s₀.types[i].name = _ ∧ cs.map (·.name) = _
    rw [hcs, ← getElem!_pos s₀.types i hi]
    exact h₀.2 i hk
  · rw [getElem!_pos _ k (by simp; exact hks), Array.getElem_setIfInBounds_ne hks hik,
      ← getElem!_pos s.types k hks]
    exact h.2 k hk

variable (indK : Name → Option IndK) (contains : Name → Bool) (lvls : List Level) (nps : Nat)

theorem replaceIfNestedK_presC (Ps : List (Name × Expr × BinderInfo)) (d : Nat) (e : Expr) :
    PresK (CInvK ts) (replaceIfNestedK indK contains lvls Ps d e) := by
  unfold replaceIfNestedK
  simp only []
  repeat' (first
    | (with_reducible refine PresK.bind' (uniqueNameK_pres (fun _ _ h => h) _ _) fun _ => ?_)
    | (with_reducible refine PresK.get_bind' fun _ _ => ?_)
    | ((with_reducible refine PresK.modify' ?_); intro _ h; first | exact h | exact h.push _)
    | (with_reducible refine PresK.bind' (PresK.forIn' (fun _ _ => ?_) _ _) fun _ => ?_)
    | (with_reducible refine PresK.bind' (PresK.mapM' (fun _ => ?_) _) fun _ => ?_)
    | (with_reducible refine PresK.bind' ?_ fun _ => ?_)
    | (with_reducible exact PresK.pure' _)
    | (with_reducible exact PresK.throw' _)
    | split
    | (simp only []))

theorem replaceAllK_presC (Ps : List (Name × Expr × BinderInfo)) : ∀ (e : Expr) (d : Nat),
    PresK (CInvK ts) (replaceAllK indK contains lvls Ps e d)
  | e, d => by
    unfold replaceAllK
    refine PresK.bind' (replaceIfNestedK_presC indK contains lvls Ps d e) fun r => ?_
    split
    · exact PresK.pure' _
    · split <;>
        first
        | exact PresK.pure' _
        | exact PresK.bind' (replaceAllK_presC Ps _ _) fun _ => PresK.pure' _
        | exact PresK.bind' (replaceAllK_presC Ps _ _) fun _ =>
            PresK.bind' (replaceAllK_presC Ps _ _) fun _ => PresK.pure' _
        | exact PresK.bind' (replaceAllK_presC Ps _ _) fun _ =>
            PresK.bind' (replaceAllK_presC Ps _ _) fun _ =>
              PresK.bind' (replaceAllK_presC Ps _ _) fun _ => PresK.pure' _

theorem elimLoopK_presC : ∀ (fuel i : Nat), PresK (CInvK ts) (elimLoopK indK contains lvls nps fuel i)
  | 0, _ => by unfold elimLoopK; exact PresK.throw' _
  | fuel + 1, i => by
    unfold elimLoopK
    refine PresK.get_bind' fun s₀ h₀ => ?_
    split
    · rename_i hi
      refine PresK.bind_post (PresK.mapM' (fun x => ?_) _) (mapM_name (fun x => ?_) _) fun cs hcs =>
        PresK.bind' (PresK.modify' fun s h => h.set hi h₀ cs hcs) fun _ => elimLoopK_presC fuel (i + 1)
      · try dsimp only
        split <;> first
          | exact PresK.throw' _
          | exact PresK.bind' (replaceAllK_presC indK contains lvls _ _ _) fun _ => PresK.pure' _
      · try dsimp only
        split <;> first
          | exact PostK.throw' _
          | exact PostK.bind' fun _ => PostK.pure' rfl
    · exact PresK.pure' _
end

/-- `elimK` keeps the user types first, with their constructor names. -/
theorem elimK_ctorNames {indK : Name → Option IndK} {contains : Name → Bool} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {ov : List Expr × List Expr} {fuel : Nat} {et : ElimK}
    (h : elimK indK contains lps nps tys ov fuel = .ok et) :
    tys.length ≤ et.types.length ∧ ∀ i (hi : i < tys.length),
      (et.types[i]!).name = tys[i].name ∧ (et.types[i]!).ctors.map (·.name) = tys[i].ctors.map (·.name) := by
  unfold elimK at h
  have hp := elimLoopK_presC (ts := tys) indK contains (lps.map .param) nps fuel 0 { types := tys.toArray, ov }
    ⟨by simp, fun i hi => by simp [getElem!_pos tys.toArray i (by simpa using hi)]⟩
  revert h hp
  simp only [bind, StateT.run, Except.bind]
  cases elimLoopK indK contains (lps.map .param) nps fuel 0 { types := tys.toArray, ov } with
  | error e => intro h; cases h
  | ok p =>
    intro h hp
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨by simpa using hp.1, fun i hi => ?_⟩
    have := hp.2 i hi
    rwa [← Array.getElem!_toList] at this

/-! ## `elimK` runs equal at two readers that agree where it reads (`elimK_cg`)

The port of the chain's congruence for Spec's `elim` (Chain.lean, `elim_cg`) to `elimK` on `Expr`: the state's
types, auxiliary keys and auxiliary names stay over `Q`, the two container readers agree on `Q` and are closed there,
and the two freshness tests agree at the auxiliary names, where an absent one is in `Q`. -/

/-- The names `uniqueNameK` asks about: `appendIdx (`_nested ++ J) i`. -/
def AuxName (x : Name) : Prop := ∃ J i, x = appendIdx (`_nested ++ J) i

theorem rootS_str {a : Name} {r : String} (h : rootS a = some r) (s : String) : rootS (.str a s) = some r := by
  cases a with
  | anonymous => cases h
  | str p t => simpa only [rootS] using h
  | num p k => simpa only [rootS] using h

theorem rootS_num {a : Name} {r : String} (h : rootS a = some r) (k : Nat) : rootS (.num a k) = some r := by
  simpa only [rootS] using h

theorem rootS_appendCore {a : Name} {r : String} (h : rootS a = some r) :
    ∀ b, rootS (Name.appendCore a b) = some r
  | .anonymous => h
  | .str p s => rootS_str (rootS_appendCore h p) s
  | .num p k => rootS_num (rootS_appendCore h p) k

theorem rootS_foldl_mkNum {a : Name} {r : String} (h : rootS a = some r) :
    ∀ l : List Nat, rootS (l.foldl Name.mkNum a) = some r
  | [] => h
  | k :: l => rootS_foldl_mkNum (rootS_num h k) l

theorem rootS_nested (J : Name) : rootS (`_nested ++ J) = some "_nested" := by
  show rootS (Name.append `_nested J) = _
  unfold Name.append
  have h0 : (`_nested : Name).hasMacroScopes = false := rfl
  rw [h0]
  cases J.hasMacroScopes with
  | false => exact rootS_appendCore rfl J
  | true =>
    simp only []
    unfold MacroScopesView.review
    split
    · exact rootS_appendCore rfl _
    · exact rootS_foldl_mkNum (rootS_str (rootS_appendCore (rootS_appendCore
        (rootS_str (rootS_appendCore rfl _) _) _) _) _) _

/-- An auxiliary name is no `_litq` or `_litv` name: its root is `_nested` (`EIK`'s names). -/
theorem auxName_qv {x : Name} (h : AuxName x) : QVName x := by
  obtain ⟨J, i, rfl⟩ := h
  have hr := rootS_nested J
  intro s
  unfold appendIdx
  split
  · next p t heq =>
    rw [heq] at hr
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> (injection h with h1 _; subst h1; simp [rootS] at hr)
  · next hb =>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> (injection h with h1 _; exact hb _ _ (by rw [h1]))

section
variable {P : Name → Prop}

theorem good_lowerE {d : Nat} : ∀ {e : Expr} {k : Nat}, Good P e → Good P (lowerE d e k) := by
  intro e
  induction e <;> intro k h <;> simp_all [lowerE, Good]

theorem good_forallTelK {Ps : List (Name × Expr × BinderInfo)} (hPs : ∀ p ∈ Ps, Good P p.2.1) {e : Expr}
    (he : Good P e) : Good P (forallTelK Ps e) := by
  induction Ps with
  | nil => exact he
  | cons p Ps ih =>
    obtain ⟨x, t, bi⟩ := p
    simp only [forallTelK, List.foldr, Good] at ih ⊢
    exact ⟨hPs _ (.head _), ih fun q hq => hPs q (.tail _ hq)⟩

theorem good_paramsK : ∀ (n : Nat) {e : Expr} {Ps : List (Name × Expr × BinderInfo)} {body : Expr}, Good P e →
    paramsK n e = some (Ps, body) → (∀ p ∈ Ps, Good P p.2.1) ∧ Good P body
  | 0, e, Ps, body, he, h => by
    simp only [paramsK, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => (nomatch h), he⟩
  | n + 1, e, Ps, body, he, h => by
    cases e with
    | forallE x t b bi =>
      simp only [paramsK, Option.map_eq_some_iff] at h
      obtain ⟨⟨Ps', e'⟩, h', he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      obtain ⟨h1, h2⟩ := good_paramsK n he.2 h'
      refine ⟨fun p hp => ?_, h2⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact he.1
      · exact h1 p hp
    | _ => simp [paramsK] at h

theorem good_instPisK : ∀ {e : Expr} {Ds : List Expr} {r : Expr}, Good P e → (∀ D ∈ Ds, Good P D) →
    instPisK e Ds = some r → Good P r
  | e, [], r, he, _, h => by simp only [instPisK, Option.some.injEq] at h; exact h ▸ he
  | e, D :: Ds, r, he, hDs, h => by
    cases e with
    | forallE x t b bi =>
      simp only [instPisK] at h
      exact good_instPisK (good_instE he.2 (hDs D (.head _))) (fun D' hD' => hDs D' (.tail _ hD')) h
    | _ => simp [instPisK] at h

theorem good_vars (d n : Nat) : ∀ x ∈ (List.range n).reverse.map fun j => Expr.bvar (d + j), Good P x := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  trivial

/-! The kernel's levels (`ovTypeK`, g39 r3) change levels only, and `Good` reads no level. -/

theorem good_ovK : ∀ {e : Expr} {k : Expr}, Good P e → Good P (ovK e k) := by
  intro e
  induction e <;> intro k h <;> simp_all [ovK, Good]

theorem good_ovArgsK : ∀ {e : Expr} {ks : List Expr}, Good P e → Good P (ovArgsK e ks) := by
  intro e
  induction e <;> intro ks h <;> simp_all [ovArgsK, Good, good_ovK]

theorem good_ovCtorK : ∀ {e : Expr} {k : Expr}, Good P e → Good P (ovCtorK e k) := by
  intro e
  induction e with
  | forallE x t b bi _ ihb =>
    intro k h; simp only [ovCtorK, Good] at h ⊢; exact ⟨good_ovK h.1, ihb h.2⟩
  | letE x t v b nd _ _ ihb =>
    intro k h; simp only [ovCtorK, Good] at h ⊢
    split
    · exact ⟨good_ovK h.1, good_ovK h.2.1, ihb h.2.2⟩
    · exact ⟨h.1, h.2.1, ihb h.2.2⟩
  | mdata m e ih => intro k h; simp only [ovCtorK, Good] at h ⊢; exact ih h
  | _ => intro k h; simp only [ovCtorK]; exact good_ovArgsK h

theorem good_ovSkipK {f : Expr → Expr} (hf : ∀ e, Good P e → Good P (f e)) :
    ∀ (n : Nat) {e : Expr}, Good P e → Good P (ovSkipK f n e)
  | 0, _, h => hf _ h
  | n + 1, e, h => by
    cases e <;> simp only [ovSkipK] <;> try exact h
    simp only [Good] at h ⊢; exact ⟨h.1, good_ovSkipK hf n h.2⟩

theorem good_ovCtorsK {nps : Nat} : ∀ {ms : List Expr} {cs : List Constructor}, (∀ c ∈ cs, Good P c.type) →
    ∀ c ∈ ovCtorsK nps ms cs, Good P c.type
  | _, [], _ => by simp [ovCtorsK]
  | ms, c :: cs, h => by
    simp only [ovCtorsK, List.mem_cons, forall_eq_or_imp]
    exact ⟨good_ovSkipK (fun _ he => good_ovCtorK he) nps (h c List.mem_cons_self),
      good_ovCtorsK (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

theorem good_ovTypeK {ov : List Expr × List Expr} {nps : Nat} {ts : Array InductiveType} {t : InductiveType}
    (ht : Good P t.type) (hc : ∀ c ∈ t.ctors, Good P c.type) :
    Good P (ovTypeK ov nps ts t).type ∧ ∀ c ∈ (ovTypeK ov nps ts t).ctors, Good P c.type :=
  ⟨good_ovSkipK (fun _ he => good_ovK he) nps ht, good_ovCtorsK hc⟩

end

section
variable (Q : Name → Prop)

/-- What `elimK`'s state carries: every type and constructor type, every auxiliary key and name, over `Q`; and no
type named under `_litq` or `_litv` (`agree_withTys` reads it). -/
def EIK (s : ElimStK) : Prop :=
  (∀ t ∈ s.types.toList, Good Q t.type ∧ ∀ c ∈ t.ctors, Good Q c.type) ∧ (∀ a ∈ s.aux.toList, Good Q a.1 ∧ Q a.2) ∧
    QVFree s.types.toList

/-- Two computations that run equal from every `EIK` state, keep `EIK`, and return values satisfying `R`. -/
def CgK {α : Type} (R : α → Prop) (x x' : EMK α) : Prop :=
  ∀ s, EIK Q s → x.run s = x'.run s ∧ match x.run s with
    | .ok (a, s') => EIK Q s' ∧ R a
    | .error _ => True

variable {Q}

theorem CgK.pure' {α : Type} {R : α → Prop} {a : α} (h : R a) : CgK Q R (pure a : EMK α) (pure a) :=
  fun _ hs => ⟨rfl, hs, h⟩

theorem CgK.throw' {α : Type} {R : α → Prop} (e : String) : CgK Q R (throw e : EMK α) (throw e) :=
  fun _ _ => ⟨rfl, trivial⟩

theorem CgK.bind' {α β : Type} {R : α → Prop} {S : β → Prop} {x x' : EMK α} {f f' : α → EMK β}
    (hx : CgK Q R x x') (hf : ∀ a, R a → CgK Q S (f a) (f' a)) : CgK Q S (x >>= f) (x' >>= f') := fun s hs => by
  obtain ⟨he, hp⟩ := hx s hs
  simp only [StateT.run_bind]
  rw [← he]
  revert hp
  cases x.run s with
  | error e => intro; exact ⟨rfl, trivial⟩
  | ok p => intro hp; exact hf p.1 hp.2 p.2 hp.1

theorem CgK.get_bind' {β : Type} {S : β → Prop} {f f' : ElimStK → EMK β}
    (hf : ∀ s₀, EIK Q s₀ → CgK Q S (f s₀) (f' s₀)) : CgK Q S (get >>= f) (get >>= f') := fun s hs => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; exact hf s hs s hs

theorem CgK.modify' {f : ElimStK → ElimStK} (hf : ∀ s, EIK Q s → EIK Q (f s)) :
    CgK Q (fun _ => True) (modify f : EMK Unit) (modify f) := fun s hs => ⟨rfl, hf s hs, trivial⟩

theorem CgK.mapM' {α β : Type} {R : β → Prop} {f f' : α → EMK β} :
    ∀ (l : List α), (∀ a ∈ l, CgK Q R (f a) (f' a)) → CgK Q (fun bs => ∀ b ∈ bs, R b) (l.mapM f) (l.mapM f')
  | [], _ => by simpa using CgK.pure' (Q := Q) (R := fun bs : List β => ∀ b ∈ bs, R b) (a := []) (by simp)
  | a :: l, hf => by
    simp only [List.mapM_cons]
    exact CgK.bind' (hf a List.mem_cons_self) fun b hb =>
      CgK.bind' (CgK.mapM' l fun x hx => hf x (List.mem_cons_of_mem _ hx)) fun bs hbs =>
        CgK.pure' fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hb
          · exact hbs y hy

theorem CgK.forIn' {α β : Type} {R : β → Prop} {f f' : α → β → EMK (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, R b → CgK Q (fun r => R r.value) (f a b) (f' a b)) →
      ∀ b, R b → CgK Q R (forIn l b f) (forIn l b f')
  | [], _, b, hb => by simpa using CgK.pure' (Q := Q) hb
  | a :: l, hf, b, hb => by
    simp only [List.forIn_cons]
    refine CgK.bind' (hf a List.mem_cons_self b hb) fun r hr => ?_
    cases r with
    | done b => exact CgK.pure' hr
    | yield b => exact CgK.forIn' l (fun x hx => hf x (List.mem_cons_of_mem _ hx)) b hr

theorem CgK.throw_bind {α β : Type} {S : β → Prop} (e : String) {f f' : α → EMK β} :
    CgK Q S ((throw e : EMK α) >>= f) ((throw e : EMK α) >>= f') :=
  CgK.bind' (CgK.throw' (R := fun _ => False) e) fun _ h => h.elim

theorem EIK.pushAux {s : ElimStK} (h : EIK Q s) {k : Expr} {nm : Name} (hk : Good Q k) (hq : Q nm) :
    EIK Q { s with aux := s.aux.push (k, nm) } := by
  refine ⟨h.1, fun a ha => ?_, h.2.2⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact h.2.1 a ha
  · exact ⟨hk, hq⟩

theorem EIK.pushType {s : ElimStK} (h : EIK Q s) {t : InductiveType} (ht : Good Q t.type)
    (hc : ∀ c ∈ t.ctors, Good Q c.type) (hq : QVName t.name) : EIK Q { s with types := s.types.push t } := by
  refine ⟨fun u hu => ?_, h.2.1, fun u hu => ?_⟩ <;>
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu <;> rcases hu with hu | rfl
  · exact h.1 u hu
  · exact ⟨ht, hc⟩
  · exact h.2.2 u hu
  · exact hq

theorem EIK.setT {s : ElimStK} (h : EIK Q s) {i : Nat} {t : InductiveType} (ht : Good Q t.type)
    (hc : ∀ c ∈ t.ctors, Good Q c.type) (hq : QVName t.name) : EIK Q { s with types := s.types.set! i t } := by
  refine ⟨fun u hu => ?_, h.2.1, fun u hu => ?_⟩ <;>
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hu <;>
    rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · exact h.1 u hu
  · exact ⟨ht, hc⟩
  · exact h.2.2 u hu
  · exact hq

end

/-- What `elimK` needs of two container readers and two freshness tests to run equal: the readers agree on `Q` and
are closed there, and the tests agree at the auxiliary names, where an absent one is in `Q`. -/
structure ECongK (Q : Name → Prop) (indK indK' : Name → Option IndK) (contains contains' : Name → Bool) : Prop where
  ind : ∀ c, Q c → indK' c = indK c
  cl : ∀ c, Q c → ∀ info, indK c = some info →
    (∀ J ∈ info.all, Q J) ∧ Good Q info.type ∧ ∀ ct ∈ info.ctors, Good Q ct.2
  con : ∀ x, AuxName x → contains' x = contains x
  cQ : ∀ x, AuxName x → contains x = false → Q x

section
variable {Q : Name → Prop} {indK indK' : Name → Option IndK} {contains contains' : Name → Bool}

theorem loopK_cg (hE : ECongK Q indK indK' contains contains') (J : Name) :
    ∀ fuel i, uniqueNameK.loop contains' (`_nested ++ J) fuel i = uniqueNameK.loop contains (`_nested ++ J) fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [uniqueNameK.loop]
    rw [hE.con _ ⟨J, i, rfl⟩, loopK_cg hE J fuel (i + 1)]

theorem loopK_out (J : Name) : ∀ fuel i r k, uniqueNameK.loop contains (`_nested ++ J) fuel i = .ok (r, k) →
    contains r = false ∧ AuxName r
  | 0, _, _, _, h => by simp [uniqueNameK.loop] at h
  | fuel + 1, i, r, k, h => by
    simp only [uniqueNameK.loop] at h
    split at h
    · exact loopK_out J fuel (i + 1) r k h
    · rename_i hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hc, J, i, rfl⟩

theorem uniqueNameK_cg (hE : ECongK Q indK indK' contains contains') (J : Name) :
    CgK Q (fun r => Q r ∧ AuxName r) (uniqueNameK contains (`_nested ++ J)) (uniqueNameK contains' (`_nested ++ J)) :=
    fun s hs => by
  unfold uniqueNameK
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [loopK_cg hE J]
  refine ⟨rfl, ?_⟩
  cases h : uniqueNameK.loop contains (`_nested ++ J) 10000 s.nextIdx with
  | error e => exact trivial
  | ok p =>
    obtain ⟨r, i⟩ := p
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
    exact ⟨hs, hE.cQ r (loopK_out J 10000 _ r i h).2 (loopK_out J 10000 _ r i h).1, (loopK_out J 10000 _ r i h).2⟩

variable (lvls : List Level)

theorem replaceIfNestedK_cg (hE : ECongK Q indK indK' contains contains') (Ps : List (Name × Expr × BinderInfo))
    (d : Nat) (e : Expr) (hPs : ∀ p ∈ Ps, Good Q p.2.1) (he : Good Q e) :
    CgK Q (fun r => ∀ v, r = some v → Good Q v) (replaceIfNestedK indK contains lvls Ps d e)
      (replaceIfNestedK indK' contains' lvls Ps d e) := by
  have hh := good_spine he
  unfold replaceIfNestedK
  generalize spine e = p at hh
  obtain ⟨h, args⟩ := p
  try dsimp only
  split
  · exact CgK.pure' (by simp)
  cases h
  case const I I_lvls =>
    have hI : Q I := hh.1
    try dsimp only
    rw [hE.ind I hI]
    cases hi : indK I with
    | none => exact CgK.pure' (by simp)
    | some info =>
    try dsimp only
    split
    · exact CgK.pure' (by simp)
    have hDs : ∀ D ∈ args.take info.nparams, Good Q D := fun D hD => hh.2 D (List.mem_of_mem_take hD)
    have hrest : ∀ D ∈ args.drop info.nparams, Good Q D := fun D hD => hh.2 D (List.mem_of_mem_drop hD)
    have hDsN : ∀ D ∈ (args.take info.nparams).map (lowerE d), Good Q D := by
      intro D hD
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hD
      exact good_lowerE (hDs x hx)
    have hall := (hE.cl I hI info hi).1
    refine CgK.get_bind' fun s₀ _ => ?_
    try dsimp only
    split
    case isFalse => exact CgK.pure' (by simp)
    split
    · exact CgK.throw_bind _
    refine CgK.get_bind' fun s₁ hs₁ => ?_
    try dsimp only
    cases hf : s₁.aux.toList.find? (fun x => eqK x.1 (appsK (.const I I_lvls) ((args.take info.nparams).map
        (lowerE d)))) with
    | some a =>
      try dsimp only
      refine CgK.pure' fun v hv => ?_
      cases hv
      refine good_foldl_app (hs₁.2.1 a (List.mem_of_find?_eq_some hf)).2 fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact good_vars d Ps.length x hx
      · exact hrest x hx
    | none =>
    try dsimp only
    refine CgK.bind' (R := fun r => ∀ v, r = some v → Good Q v)
      (CgK.forIn' info.all (fun J hJ b hb => ?_) none (by simp)) fun r hr => CgK.pure' hr
    try dsimp only
    rw [hE.ind J (hall J hJ)]
    cases hj : indK J with
    | none => exact CgK.throw_bind _
    | some Jinfo =>
    obtain ⟨-, hJty, hJc⟩ := hE.cl J (hall J hJ) Jinfo hj
    try dsimp only
    refine CgK.bind' (uniqueNameK_cg hE J) fun auxJ hauxJ => ?_
    cases hp : instPisK (instLE Jinfo.lps I_lvls Jinfo.type) ((args.take info.nparams).map (lowerE d)) with
    | none => exact CgK.throw_bind _
    | some Jty =>
    try dsimp only
    have hJty' := good_instPisK (good_instLE hJty) hDsN hp
    have hJ : Q J := hall J hJ
    refine CgK.bind' (CgK.modify' fun s hs => hs.pushAux (good_foldl_app (P := Q) (f := .const J I_lvls) hJ hDsN)
      hauxJ.1) fun _ _ => ?_
    split
    all_goals
      refine CgK.bind' (R := fun cs : List Constructor => ∀ c ∈ cs, Good Q c.type)
        (CgK.mapM' Jinfo.ctors fun x hx => ?_) fun ctors hctors =>
          CgK.bind' (CgK.modify' fun s hs => hs.pushType (good_ovTypeK (good_forallTelK hPs hJty') hctors).1
            (good_ovTypeK (good_forallTelK hPs hJty') hctors).2 (auxName_qv hauxJ.2)) fun _ _ => CgK.pure' ?_
      · obtain ⟨c, cty⟩ := x
        try dsimp only
        cases hq : instPisK (instLE Jinfo.lps I_lvls cty) ((args.take info.nparams).map (lowerE d)) with
        | none => first | exact CgK.throw' _ | exact CgK.throw_bind _
        | some body => exact CgK.pure' (good_forallTelK hPs (good_instPisK (good_instLE (hJc _ hx)) hDsN hq))
    · intro v hv
      cases hv
      exact good_foldl_app (P := Q) (f := .const auxJ lvls) hauxJ.1 fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact good_vars d Ps.length x hx
        · exact hrest x hx
    · exact hb
  all_goals (try dsimp only); exact CgK.pure' (by simp)

theorem replaceAllK_cg (hE : ECongK Q indK indK' contains contains') (Ps : List (Name × Expr × BinderInfo))
    (hPs : ∀ p ∈ Ps, Good Q p.2.1) :
    ∀ (e : Expr) (d : Nat), Good Q e →
      CgK Q (Good Q) (replaceAllK indK contains lvls Ps e d) (replaceAllK indK' contains' lvls Ps e d)
  | .app f a, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs f d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs a d he.2) fun _ h2 => CgK.pure' ⟨h1, h2⟩
  | .lam x t b bi, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs t d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs b (d + 1) he.2) fun _ h2 => CgK.pure' ⟨h1, h2⟩
  | .forallE x t b bi, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs t d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs b (d + 1) he.2) fun _ h2 => CgK.pure' ⟨h1, h2⟩
  | .letE x t v b nd, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs t d he.1) fun _ h1 =>
        CgK.bind' (replaceAllK_cg hE Ps hPs v d he.2.1) fun _ h2 =>
          CgK.bind' (replaceAllK_cg hE Ps hPs b (d + 1) he.2.2) fun _ h3 => CgK.pure' ⟨h1, h2, h3⟩
  | .mdata m e, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs e d he) fun _ h1 => CgK.pure' h1
  | .proj S i e, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.bind' (replaceAllK_cg hE Ps hPs e d he.2) fun _ h1 => CgK.pure' ⟨he.1, h1⟩
  | .bvar _, d, he | .fvar _, d, he | .mvar _, d, he | .sort _, d, he | .const _ _, d, he | .lit _, d, he => by
    unfold replaceAllK
    refine CgK.bind' (replaceIfNestedK_cg lvls hE Ps d _ hPs he) fun r hr => ?_
    split
    · exact CgK.pure' (hr _ rfl)
    · exact CgK.pure' he

variable (nps : Nat)

theorem elimLoopK_cg (hE : ECongK Q indK indK' contains contains') : ∀ (fuel i : Nat),
    CgK Q (fun _ => True) (elimLoopK indK contains lvls nps fuel i) (elimLoopK indK' contains' lvls nps fuel i)
  | 0, _ => by unfold elimLoopK; exact CgK.throw' _
  | fuel + 1, i => by
    unfold elimLoopK
    refine CgK.get_bind' fun s₀ h₀ => ?_
    split
    · rename_i hi
      have ht := h₀.1 _ (Array.getElem_mem_toList hi)
      refine CgK.bind' (R := fun cs : List Constructor => ∀ c ∈ cs, Good Q c.type)
        (CgK.mapM' _ fun x hx => ?_) fun cs hcs =>
          CgK.bind' (CgK.modify' fun s hs => hs.setT ht.1 hcs (h₀.2.2 _ (Array.getElem_mem_toList hi) : QVName s₀.types[i].name))
            fun _ _ => elimLoopK_cg hE fuel (i + 1)
      try dsimp only
      cases hs : paramsK nps x.type with
      | none => exact CgK.throw' _
      | some p =>
        obtain ⟨Ps, body⟩ := p
        try dsimp only
        have hg := good_paramsK nps (ht.2 _ hx) hs
        exact CgK.bind' (replaceAllK_cg lvls hE Ps hg.1 body 0 hg.2) fun r hr => CgK.pure' (good_forallTelK hg.1 hr)
    · exact CgK.pure' trivial

end

/-- `elimK` at two reader pairs agreeing where it reads: equal, and its types and auxiliary keys are over `Q`. -/
theorem elimK_cg {Q : Name → Prop} {indK indK' : Name → Option IndK} {contains contains' : Name → Bool}
    (hE : ECongK Q indK indK' contains contains') {lps : List Name} {nps : Nat} {tys : List InductiveType}
    (htys : ∀ t ∈ tys, Good Q t.type ∧ ∀ c ∈ t.ctors, Good Q c.type) (htq : QVFree tys) (ov : List Expr × List Expr)
    (fuel : Nat) :
    elimK indK' contains' lps nps tys ov fuel = elimK indK contains lps nps tys ov fuel ∧
      ∀ et, elimK indK contains lps nps tys ov fuel = .ok et →
        (∀ t ∈ et.types, Good Q t.type ∧ ∀ c ∈ t.ctors, Good Q c.type) ∧ (∀ a ∈ et.aux, Good Q a.1 ∧ Q a.2) ∧
          QVFree et.types := by
  have h0 : EIK Q ({ types := tys.toArray, ov } : ElimStK) :=
    ⟨fun t ht => htys t (by simpa using ht), fun a ha => by simp at ha, fun t ht => htq t (by simpa using ht)⟩
  obtain ⟨heq, hp⟩ := elimLoopK_cg (lps.map .param) nps hE fuel 0 _ h0
  unfold elimK
  simp only [bind, StateT.run, Except.bind] at heq hp ⊢
  rw [← heq]
  refine ⟨rfl, ?_⟩
  revert hp
  cases elimLoopK indK contains (lps.map .param) nps fuel 0 { types := tys.toArray, ov } with
  | error e => intro _ et h; cases h
  | ok p =>
    intro hp et h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun t ht => hp.1.1 t (by simpa using ht), fun a ha => hp.1.2.1 a (by simpa using ha),
      fun t ht => hp.1.2.2 t (by simpa using ht)⟩

end Soulgem.SpecK.Transfer
