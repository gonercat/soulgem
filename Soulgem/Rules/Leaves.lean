module

public import Soulgem.Rules.Sub

/-! One predicate for what the levels, constants, projections and literals of a term satisfy. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules
open Lean (Name)

/-! ### Lists that are related place by place -/

/-- Lists of one length with related entries. -/
def Pts {α β : Type} (P : α → β → Prop) (l : List α) (l' : List β) : Prop := l.length = l'.length ∧ ∀ (i : Nat) a a', l[i]? = some a → l'[i]? = some a' → P a a'

section
variable {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop}

theorem Pts.nil : Pts P [] [] := ⟨rfl, nofun⟩

theorem Pts.cons {a : α} {a' : β} {l : List α} {l' : List β} (h : P a a') (h' : Pts P l l') : Pts P (a :: l) (a' :: l') :=
  ⟨congrArg (· + 1) h'.1, fun i b b' hb hb' => by cases i with
    | zero => cases hb; cases hb'; exact h
    | succ i => exact h'.2 i b b' hb hb'⟩

theorem Pts.tail {a : α} {a' : β} {l : List α} {l' : List β} (h : Pts P (a :: l) (a' :: l')) : Pts P l l' := ⟨Nat.succ.inj h.1, fun i => h.2 (i + 1)⟩

theorem Pts.append {l m : List α} {l' m' : List β} (h : Pts P l l') (h' : Pts P m m') : Pts P (l ++ m) (l' ++ m') := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, h'.1], fun i a a' ha ha' => ?_⟩
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at ha
    rw [List.getElem?_append_left (h.1 ▸ hi)] at ha'
    exact h.2 i a a' ha ha'
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at ha
    rw [List.getElem?_append_right (h.1 ▸ Nat.le_of_not_lt hi), ← h.1] at ha'
    exact h'.2 _ a a' ha ha'

theorem Pts.split : ∀ {l m : List α} {l' m' : List β}, Pts P (l ++ m) (l' ++ m') → l.length = l'.length → Pts P l l' ∧ Pts P m m'
  | [], _, [], _, h, _ => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, h, hl => have ⟨h1, h2⟩ := Pts.split h.tail (Nat.succ.inj hl); ⟨.cons (h.2 0 _ _ rfl rfl) h1, h2⟩

theorem Pts.mapIdx {f : Nat → α → γ} {f' : Nat → β → δ} {l : List α} {l' : List β} (h : Pts P l l') (h' : ∀ (i : Nat) a a', l[i]? = some a → P a a' → Q (f i a) (f' i a')) :
    Pts Q (l.mapIdx f) (l'.mapIdx f') :=
  ⟨by simpa using h.1, fun i b b' hb hb' => by
    rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at hb hb'
    obtain ⟨a, ha, rfl⟩ := hb
    obtain ⟨a', ha', rfl⟩ := hb'
    exact h' _ _ _ ha (h.2 i a a' ha ha')⟩

theorem Pts.map {f : α → γ} {f' : β → δ} {l : List α} {l' : List β} (h : Pts P l l') (h' : ∀ a a', P a a' → Q (f a) (f' a')) : Pts Q (l.map f) (l'.map f') := by
  have e {α γ : Type} {f : α → γ} {l : List α} : l.map f = l.mapIdx fun _ => f := List.ext_getElem? fun i => by simp
  rw [e, e]; exact h.mapIdx fun _ _ _ _ => h' _ _

theorem Pts.refl {P : α → α → Prop} {l : List α} (h : ∀ a ∈ l, P a a) : Pts P l l := ⟨rfl, fun i a a' ha ha' => by cases ha.symm.trans ha'; exact h a (List.mem_of_getElem? ha)⟩
end

/-! ### Levels at instances -/

theorem Level.inst_inst {l : Level} {ls us : List Level} (h : l.Scoped ls.length ∨ us.length ≤ ls.length) : (l.inst ls).inst us = l.inst (ls.map (·.inst us)) := by
  induction l <;> grind [inst, Scoped]

theorem Level.inst_scoped {l : Level} {us : List Level} {n m : Nat} (h : l.Scoped n) (hn : us.length = n) (hs : ∀ u ∈ us, u.Scoped m) :
    (l.inst us).Scoped m := by
  induction l <;> simp_all [Level.inst, Level.Scoped]

theorem Level.eval_congr {l : Level} {m : Nat} (h : l.Scoped m) {v w : Nat → Nat} (hv : ∀ i, i < m → v i = w i) : l.eval v = l.eval w := by
  induction l <;> simp_all [Level.eval, Level.Scoped]

theorem Level.params_scoped {u : Nat} : ∀ l ∈ Level.params u, l.Scoped u := fun l h => by
  obtain ⟨i, h1, rfl⟩ := List.mem_map.1 h; exact List.mem_range.1 h1

theorem Level.eval_inst {l : Level} {us : List Level} {v : Nat → Nat} :
    (l.inst us).eval v = l.eval fun i => (us[i]?.getD (.param i)).eval v := by
  induction l <;> simp_all [Level.inst, Level.eval]

theorem Level.Scoped.mono {l : Level} {m n : Nat} (h : l.Scoped m) (hm : m ≤ n) : l.Scoped n := by
  induction l <;> simp_all [Level.Scoped]; omega

theorem Level.inst_params {u : Nat} {l : Level} : l.inst (Level.params u) = l := by
  induction l with
  | param i => by_cases h : i < u <;> simp_all [Level.inst, Level.params]
  | _ => simp_all [Level.inst]

theorem Level.insts_params {u : Nat} {ls : List Level} : ls.map (·.inst (Level.params u)) = ls := by simp [Level.inst_params]

theorem LevelsEquiv.len {ls ls' : List Level} (h : LevelsEquiv ls ls') : ls.length = ls'.length := by
  have := congrArg List.length (h fun _ => 0); simpa using this

theorem LevelsEquiv.get {ls ls' : List Level} (h : LevelsEquiv ls ls') (i : Nat) (v : Nat → Nat) : (ls[i]?.getD (.param i)).eval v = (ls'[i]?.getD (.param i)).eval v := by
  have h1 := congrArg (·[i]?) (h v)
  grind

theorem LevelsEquiv.rfl {ls : List Level} : LevelsEquiv ls ls := fun _ => Eq.refl _

theorem LevelsEquiv.symm {ls ls' : List Level} (h : LevelsEquiv ls ls') : LevelsEquiv ls' ls := fun v => (h v).symm

theorem LevelsEquiv.trans {ls ls' ls'' : List Level} (h : LevelsEquiv ls ls') (h' : LevelsEquiv ls' ls'') : LevelsEquiv ls ls'' := fun v => (h v).trans (h' v)

theorem LevelsEquiv.inst {us us' ls ls' : List Level} (h : LevelsEquiv us us') (h' : LevelsEquiv ls ls') :
    LevelsEquiv (us.map (·.inst ls)) (us'.map (·.inst ls')) := fun v => by
  have e {us ls : List Level} : (us.map (·.inst ls)).map (·.eval v) = us.map (·.eval fun i => (ls[i]?.getD (.param i)).eval v) := by
    rw [List.map_map]; exact List.map_congr_left fun l _ => Level.eval_inst
  rw [e, e, funext fun i => LevelsEquiv.get h' i v]; exact h _

/-! ### Leaves -/

/-- A condition on the parts of a term that are no terms. -/
structure Leaf where
  sort : Level → Prop := fun _ => True
  const : Name → List Level → Prop := fun _ _ => True
  proj : Name → Nat → Prop := fun _ _ => True
  lit : Literal → Prop := fun _ => True

/-- The condition at the instances by `ls`. -/
def Leaf.at (Q : Leaf) (ls : List Level) : Leaf := { Q with sort := fun l => Q.sort (l.inst ls), const := fun c us => Q.const c (us.map (·.inst ls)) }

/-- Every level in a term satisfies `P`. -/
abbrev Leaf.levels (P : Level → Prop) : Leaf := { sort := P, const := fun _ ls => ∀ l ∈ ls, P l }

namespace Term

def All (Q : Leaf) : Term → Prop
  | .var _ => True
  | .sort l => Q.sort l
  | .const c ls => Q.const c ls
  | .app a b | .lam a b | .pi a b => All Q a ∧ All Q b
  | .letE A e b => All Q A ∧ All Q e ∧ All Q b
  | .proj T i s => Q.proj T i ∧ All Q s
  | .lit l => Q.lit l

/-- The levels in a term have parameters below `n`. -/
abbrev LScoped (n : Nat) (t : Term) : Prop := t.All (.levels (·.Scoped n))

abbrev cntLeaf (E : Env) (n : Nat) : Leaf where
  sort := (·.Scoped n)
  const c ls := (∃ d ∈ E.consts, d.name = c ∧ ls.length = d.univs) ∧ ∀ l ∈ ls, l.Scoped n

/-- Each constant occurs with its declared number of levels, and levels use `n` parameters. -/
abbrev Cnt (E : Env) (n : Nat) (t : Term) : Prop := t.All (cntLeaf E n)

variable {Q : Leaf} {t : Term}

theorem All.mono {Q' : Leaf} (h : t.All Q) (hs : ∀ l, Q.sort l → Q'.sort l := by first | exact fun _ h => h | exact fun _ _ => trivial)
    (hc : ∀ c ls, Q.const c ls → Q'.const c ls := by first | exact fun _ _ h => h | exact fun _ _ _ => trivial)
    (hp : ∀ T i, Q.proj T i → Q'.proj T i := by first | exact fun _ _ h => h | exact fun _ _ _ => trivial)
    (hl : ∀ l, Q.lit l → Q'.lit l := by first | exact fun _ h => h | exact fun _ _ => trivial) : t.All Q' := by
  induction t with
  | var => trivial
  | sort => exact hs _ h
  | const => exact hc _ _ h
  | lit => exact hl _ h
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | letE _ _ _ i1 i2 i3 => exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩
  | proj _ _ _ i1 => exact ⟨hp _ _ h.1, i1 h.2⟩

theorem all_true (t : Term) : t.All {} := by
  induction t <;> simp_all [All]

theorem all_instL {ls : List Level} : (t.instL ls).All Q ↔ t.All (Q.at ls) := by
  induction t <;> simp_all [instL, All, Leaf.at]

theorem hasVar_shift {t : Term} {m : Nat} : ∀ {k i : Nat}, (t.shift m k).hasVar i = true ↔ ∃ j, t.hasVar j = true ∧ i = if j < k then j else j + m := by
  have up {b : Term} {k i : Nat} : (∃ j, b.hasVar j = true ∧ i + 1 = if j < k + 1 then j else j + m) ↔ ∃ j, b.hasVar (j + 1) = true ∧ i = if j < k then j else j + m :=
    ⟨fun ⟨j, h, e⟩ => by
      cases j with
      | zero => cases e
      | succ j => exact ⟨j, h, by split at e <;> split <;> omega⟩,
    fun ⟨j, h, e⟩ => ⟨j + 1, h, by split at e <;> split <;> omega⟩⟩
  induction t with
  | var j => intro k i; simp only [shift]; split <;> simp [hasVar, *]
  | _ => simp_all [shift, hasVar, or_and_right, exists_or]

theorem hasVar_subst {t : Term} : ∀ {σ : Nat → Term} {i : Nat}, (t.subst σ).hasVar i = true ↔ ∃ j, t.hasVar j = true ∧ (σ j).hasVar i = true := by
  have up {b : Term} {σ : Nat → Term} {i : Nat} : (∃ j, b.hasVar j = true ∧ (Term.up σ j).hasVar (i + 1) = true) ↔ ∃ j, b.hasVar (j + 1) = true ∧ (σ j).hasVar i = true :=
    ⟨fun ⟨j, h, h'⟩ => by
      cases j with
      | zero => cases h'
      | succ j => obtain ⟨i', h1, e⟩ := hasVar_shift.1 h'; cases e; exact ⟨j, h, h1⟩,
    fun ⟨j, h, h'⟩ => ⟨j + 1, h, hasVar_shift.2 ⟨i, h', rfl⟩⟩⟩
  induction t with
  | var => simp [subst, hasVar]
  | _ => simp_all [subst, hasVar, or_and_right, exists_or]

theorem hasVar_instL {t : Term} {ls : List Level} : ∀ {i : Nat}, (t.instL ls).hasVar i = t.hasVar i := by
  induction t <;> simp_all [instL, hasVar]

theorem all_shift {m : Nat} : ∀ {k : Nat}, (t.shift m k).All Q ↔ t.All Q := by
  induction t with
  | var => intro k; simp only [shift]; split <;> exact .rfl
  | _ => simp_all [shift, All]

/-- Variables are no leaves, so a substitution only adds. -/
theorem all_subst : ∀ {σ : Nat → Term}, (t.subst σ).All Q ↔ t.All Q ∧ ∀ i, t.hasVar i = true → (σ i).All Q := by
  have up {b : Term} {σ : Nat → Term} : (∀ i, b.hasVar i = true → (Term.up σ i).All Q) ↔ ∀ i, b.hasVar (i + 1) = true → (σ i).All Q :=
    ⟨fun h i hi => all_shift.1 (h (i + 1) hi), fun h i hi => by cases i with | zero => trivial | succ i => exact all_shift.2 (h i hi)⟩
  induction t with
  | var => simp [subst, hasVar, All]
  | _ => simp_all [subst, hasVar, All, or_imp, forall_and] <;> grind

theorem All.of_subst {σ : Nat → Term} (h : (t.subst σ).All Q) : t.All Q := (all_subst.1 h).1

theorem All.shift {m k : Nat} (h : t.All Q) : (t.shift m k).All Q := all_shift.2 h

theorem All.subst {σ : Nat → Term} (h : t.All Q) (hσ : ∀ i, (σ i).All Q) : (t.subst σ).All Q := all_subst.2 ⟨h, fun i _ => hσ i⟩

theorem All.inst {a : Term} (h : t.All Q) (ha : a.All Q) : (t.inst a).All Q := by
  rw [Inj.inst_eq]; exact h.subst fun i => by cases i <;> first | exact ha | trivial

theorem All.of_inst {a : Term} (h : (t.inst a).All Q) : t.All Q := h.of_subst

theorem all_apps {as : List Term} : ∀ {f : Term}, (f.apps as).All Q ↔ f.All Q ∧ ∀ a ∈ as, a.All Q := by
  induction as with
  | nil => simp [apps]
  | cons a as ih => exact ih.trans (by simp [All, and_assoc])

theorem all_pis {Δ : Tele} : (pis Δ t).All Q ↔ (∀ A ∈ Δ, A.All Q) ∧ t.All Q := by
  induction Δ with
  | nil => simp [pis]
  | cons A Δ ih => exact (and_congr_right fun _ => ih).trans (by simp [and_assoc])

theorem All.eqL (h : t.All Q) (hs : ∀ l l', LevelsEquiv [l] [l'] → Q.sort l → Q.sort l') (hc : ∀ c ls ls', LevelsEquiv ls ls' → Q.const c ls → Q.const c ls') :
    ∀ {u : Term}, t.EqUpToLevels u → u.All Q := by
  induction t with
  | var | lit => intro u e; cases u <;> cases e; exact h
  | sort => intro u e; cases u <;> first | exact hs _ _ e h | cases e
  | const => intro u e; cases u <;> first | exact e.1 ▸ hc _ _ _ e.2 h | cases e
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => intro u e; cases u <;> first | exact ⟨i1 h.1 e.1, i2 h.2 e.2⟩ | cases e
  | letE _ _ _ i1 i2 i3 => intro u e; cases u <;> first | exact ⟨i1 h.1 e.1, i2 h.2.1 e.2.1, i3 h.2.2 e.2.2⟩ | cases e
  | proj _ _ _ i1 => intro u e; cases u <;> first | exact ⟨e.1 ▸ e.2.1 ▸ h.1, i1 h.2 e.2.2⟩ | cases e

/-! ### The constants of a term -/

/-- The leaves that are no names of `Ts`. -/
abbrev without (Ts : List Name) : Leaf where
  const c _ := c ∉ Ts
  proj T _ := T ∉ Ts

theorem mentions_iff {Ts : List Name} : t.Mentions Ts ↔ ¬ t.All (without Ts) := by
  induction t <;> simp_all [Mentions, All, Classical.or_iff_not_imp_left]

theorem mentions_shift {Ts : List Name} {m k : Nat} : (t.shift m k).Mentions Ts ↔ t.Mentions Ts := by rw [mentions_iff, all_shift, mentions_iff]

theorem mentions_subst {Ts : List Name} {σ : Nat → Term} : (t.subst σ).Mentions Ts ↔ t.Mentions Ts ∨ ∃ i, t.hasVar i = true ∧ (σ i).Mentions Ts := by
  simp [mentions_iff, all_subst, Classical.or_iff_not_imp_left]

theorem mentions_apps {Ts : List Name} {f : Term} {as : List Term} : (f.apps as).Mentions Ts ↔ f.Mentions Ts ∨ ∃ a ∈ as, a.Mentions Ts := by
  simp [mentions_iff, all_apps, Classical.or_iff_not_imp_left]

/-! ### Levels of a term at an instance -/

theorem Cnt.scoped {E : Env} {n : Nat} (h : t.Cnt E n) : t.LScoped n := h.mono (hc := fun _ _ h => h.2)

theorem LScoped.le {n m : Nat} (h : t.LScoped m) (hm : m ≤ n) : t.LScoped n := All.mono h (fun _ h => h.mono hm) fun _ _ h l hl => (h l hl).mono hm

theorem LScoped.instL {n m : Nat} {ls : List Level} (h : t.LScoped m) (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) : (t.instL ls).LScoped n :=
  all_instL.2 (h.mono (fun _ h => Level.inst_scoped h hl hs) fun _ us h l h' => by obtain ⟨u, h1, rfl⟩ := List.mem_map.1 h'; exact Level.inst_scoped (h u h1) hl hs)

theorem Cnt.instL {E : Env} {n m : Nat} {ls : List Level} (h : t.Cnt E m) (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) : (t.instL ls).Cnt E n :=
  all_instL.2 (h.mono (fun _ h => Level.inst_scoped h hl hs) fun _ us h => ⟨by simpa using h.1, fun l h' => by obtain ⟨u, h1, rfl⟩ := List.mem_map.1 h'; exact Level.inst_scoped (h.2 u h1) hl hs⟩)

theorem instL_instL {ls us : List Level} (h : t.LScoped ls.length ∨ us.length ≤ ls.length) : (t.instL ls).instL us = t.instL (ls.map (·.inst us)) := by
  induction t <;> simp_all [instL, Level.inst_inst, All] <;> grind [instL, Level.inst_inst, All]

theorem instL_params {u : Nat} : t.instL (Level.params u) = t := by
  induction t <;> simp_all [Term.instL, Level.inst_params]

theorem instL_inst {b a : Term} {ls : List Level} : (b.inst a).instL ls = (b.instL ls).inst (a.instL ls) := by
  rw [Inj.inst_eq, Inj.inst_eq, instL_subst]; exact subst_congr fun i => by cases i <;> rfl

theorem list_instL {α : Term} {xs : List Term} {ls : List Level} : (Literal.list α xs).instL ls = Literal.list (α.instL ls) (xs.map (·.instL ls)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show Term.app (.app (.app _ _) _) ((Literal.list α xs).instL ls) = _
    rw [ih]; rfl

theorem expand_instL {l : Literal} {ls : List Level} : l.expand.instL ls = l.expand := by
  match l with
  | .nat 0 | .nat (n + 1) => rfl
  | .str s => simp only [Literal.expand, instL, list_instL, List.map_map]; rfl
  | .bytes bs => simp only [Literal.expand, instL, instL_apps, list_instL, List.map_map, List.map_cons, List.map_nil]; rfl

end LeanRules.Term

namespace Inj
export LeanRules.Term (instL_instL instL_inst instL_params expand_instL)
export LeanRules.Level (inst_params)
end Inj
