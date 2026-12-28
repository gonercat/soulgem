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

theorem Level.inst_inst {l : Level} {ls us : List Level} (h : l.Scoped ls.length) : (l.inst ls).inst us = l.inst (ls.map (·.inst us)) := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [Level.inst, ih h]
  | max a b iha ihb | imax a b iha ihb => simp only [Level.inst, iha h.1, ihb h.2]
  | param i =>
    have h : i < ls.length := h
    simp [Level.inst, h]

theorem Level.inst_scoped {l : Level} {us : List Level} {n m : Nat} (h : l.Scoped n) (hn : us.length = n) (hs : ∀ u ∈ us, u.Scoped m) :
    (l.inst us).Scoped m := by
  induction l with
  | zero => trivial
  | succ l ih => exact ih h
  | max a b iha ihb | imax a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | param i =>
    have h : i < us.length := hn ▸ h
    simp only [Level.inst, List.getElem?_eq_getElem h, Option.getD_some]
    exact hs _ (List.getElem_mem h)

theorem Level.eval_congr {l : Level} {m : Nat} (h : l.Scoped m) {v w : Nat → Nat} (hv : ∀ i, i < m → v i = w i) : l.eval v = l.eval w := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [Level.eval, ih h]
  | max a b i1 i2 | imax a b i1 i2 => simp only [Level.eval, i1 h.1, i2 h.2]
  | param i => exact hv i h

theorem Level.params_scoped {u : Nat} : ∀ l ∈ Level.params u, l.Scoped u := fun l h => by
  obtain ⟨i, h1, rfl⟩ := List.mem_map.1 h; exact List.mem_range.1 h1

theorem Level.eval_inst {l : Level} {us : List Level} {v : Nat → Nat} :
    (l.inst us).eval v = l.eval fun i => (us[i]?.getD (.param i)).eval v := by
  induction l with
  | zero | param => rfl
  | succ l ih => simp only [Level.inst, Level.eval, ih]
  | max a b iha ihb | imax a b iha ihb => simp only [Level.inst, Level.eval, iha, ihb]

theorem LevelsEquiv.map_inst {ls ls' us : List Level} (h : LevelsEquiv ls ls') : LevelsEquiv (ls.map (·.inst us)) (ls'.map (·.inst us)) := fun v => by
  have := h fun i => (us[i]?.getD (.param i)).eval v
  simpa only [List.map_map, Function.comp_def, Level.eval_inst] using this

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
  induction t with
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact ⟨i1, i2⟩
  | letE _ _ _ i1 i2 i3 => exact ⟨i1, i2, i3⟩
  | proj _ _ _ i1 => exact ⟨trivial, i1⟩
  | _ => trivial

theorem all_instL {ls : List Level} : (t.instL ls).All Q ↔ t.All (Q.at ls) := by
  induction t with
  | var | sort | const | lit => exact .rfl
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact and_congr i1 i2
  | letE _ _ _ i1 i2 i3 => exact and_congr i1 (and_congr i2 i3)
  | proj _ _ _ i1 => exact and_congr_right fun _ => i1

/-- Variables are no leaves, so a substitution only adds. -/
theorem All.of_subst {σ : Nat → Term} (h : (t.subst σ).All Q) : t.All Q := by
  induction t generalizing σ with
  | var => trivial
  | sort | const | lit => exact h
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | letE _ _ _ i1 i2 i3 => exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩
  | proj _ _ _ i1 => exact ⟨h.1, i1 h.2⟩

theorem all_shift {m k : Nat} : (t.shift m k).All Q ↔ t.All Q := by
  refine ⟨fun h => by rw [shift_eq_subst] at h; exact h.of_subst, fun h => ?_⟩
  induction t generalizing k with
  | var => simp only [shift]; split <;> trivial
  | sort | const | lit => exact h
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | letE _ _ _ i1 i2 i3 => exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩
  | proj _ _ _ i1 => exact ⟨h.1, i1 h.2⟩

theorem All.shift {m k : Nat} (h : t.All Q) : (t.shift m k).All Q := all_shift.2 h

theorem All.subst {σ : Nat → Term} (h : t.All Q) (hσ : ∀ i, (σ i).All Q) : (t.subst σ).All Q := by
  have up {σ : Nat → Term} (hσ : ∀ i, (σ i).All Q) : ∀ i, (up σ i).All Q
    | 0 => trivial
    | i + 1 => (hσ i).shift
  induction t generalizing σ with
  | var i => exact hσ i
  | sort | const | lit => exact h
  | app _ _ i1 i2 => exact ⟨i1 h.1 hσ, i2 h.2 hσ⟩
  | lam _ _ i1 i2 | pi _ _ i1 i2 => exact ⟨i1 h.1 hσ, i2 h.2 (up hσ)⟩
  | letE _ _ _ i1 i2 i3 => exact ⟨i1 h.1 hσ, i2 h.2.1 hσ, i3 h.2.2 (up hσ)⟩
  | proj _ _ _ i1 => exact ⟨h.1, i1 h.2 hσ⟩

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

/-! ### Levels of a term at an instance -/

theorem Cnt.scoped {E : Env} {n : Nat} (h : t.Cnt E n) : t.LScoped n := h.mono (hc := fun _ _ h => h.2)

theorem LScoped.instL {n m : Nat} {ls : List Level} (h : t.LScoped m) (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) : (t.instL ls).LScoped n :=
  all_instL.2 (h.mono (fun _ h => Level.inst_scoped h hl hs) fun _ us h l h' => by obtain ⟨u, h1, rfl⟩ := List.mem_map.1 h'; exact Level.inst_scoped (h u h1) hl hs)

theorem Cnt.instL {E : Env} {n m : Nat} {ls : List Level} (h : t.Cnt E m) (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) : (t.instL ls).Cnt E n :=
  all_instL.2 (h.mono (fun _ h => Level.inst_scoped h hl hs) fun _ us h => ⟨by simpa using h.1, fun l h' => by obtain ⟨u, h1, rfl⟩ := List.mem_map.1 h'; exact Level.inst_scoped (h.2 u h1) hl hs⟩)

theorem instL_instL {ls us : List Level} (h : t.LScoped ls.length) : (t.instL ls).instL us = t.instL (ls.map (·.inst us)) := by
  induction t with
  | var | lit => rfl
  | sort l => simp only [Term.instL, Level.inst_inst h]
  | const c vs => simp only [Term.instL, List.map_map]; congr 1; exact List.map_congr_left fun l hl => Level.inst_inst (h l hl)
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => simp only [Term.instL, i1 h.1, i2 h.2]
  | letE _ _ _ i1 i2 i3 => simp only [Term.instL, i1 h.1, i2 h.2.1, i3 h.2.2]
  | proj _ _ _ i1 => simp only [Term.instL, i1 h.2]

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
export LeanRules.Term (instL_instL instL_inst expand_instL)
end Inj
