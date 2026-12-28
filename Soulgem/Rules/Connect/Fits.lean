module

public import Soulgem.Rules.Connect.Trans
public import Soulgem.Rules.Args

/-! When a skeleton and a record spell a block of the rules, and what the program's generated parts are then. -/

@[expose] public section

set_option autoImplicit false
attribute [-instance] Soulgem.instDecidableNodupName_soulgem

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term Laws
open Soulgem (RawLevel Tree RawBlock Table DSkel DForm GroupAt varsAt argsAt)

/-- A constant applied to arguments, as written. -/
def _root_.Soulgem.Tree.headed : Tree → Bool
  | .const .. => true
  | .app f _ => f.headed
  | _ => false

/-- `t` has level names of `qs` and variables below `n`. -/
def Fine (qs : List Name) (n : Nat) (t : Tree) : Prop := t.levelsIn qs ∧ (tm qs t).Below n

section

variable (S : DSkel) (Φ : Table) (b : RawBlock) (B : Block)

/-- The levels of the block at itself. -/
def self : List RawLevel := b.params.map .param

/-- The group `g` as it stands below the parameters. -/
def grp (g : Nat) : GroupAt := S.groupAt Φ b (self b) S.np g

/-- The type of class `k` below its parameters, with its level names. -/
def typeRaw (k : Nat × Nat) : List Name × Tree :=
  if k.1 = 0 then (b.params, S.own.getD k.2 (.sort .zero)) else ((S.typeAt Φ b k).params, (grp S Φ b k.1).block.rest (S.typeAt Φ b k).type)

/-- The form `φ`, below `e` binders after `p` fields and `m` types, is `∀ γ, Fⱼ is`. -/
def FormFits (m p : Nat) : Nat → DForm → Tele → Nat → List Term → Prop
  | e, .pi A φ, G :: γ, j, is => A.levelsIn b.params ∧ tm b.params A = G.shift m (p + e) ∧ G.Below (S.np + p + e) ∧ FormFits m p (e + 1) φ γ j is
  | e, .recur k ts, [], j, is => (S.classes Φ b)[j]? = some k ∧ (∀ t ∈ ts, t.levelsIn b.params) ∧ ts.map (tm b.params) = is.map (·.shift m (p + e)) ∧
      ∀ i ∈ is, i.Below (S.np + p + e)
  | _, _, _, _, _ => False

def FieldFits (m p : Nat) : DForm → Option (Tele × Nat × List Term) → Prop
  | .const, none => True
  | φ, some (γ, j, is) => FormFits S Φ b m p 0 φ γ j is
  | _, none => False

/-- The number of types before the fields of group `g`. -/
def ntypes (g : Nat) : Nat := (S.record Φ b g).types.length + if g = 0 then 0 else b.types.length

structure CtorFits (k : Nat × Nat) (f : Family) (q : Soulgem.Ctor) (φs : List DForm) (C : Ctor) : Prop where
  name : q.name = C.name
  nfields : q.nfields = C.fields.length
  nindices : C.indices.length = f.indices.length
  levels : q.params.length = (grp S Φ b k.1).levels.length
  fine : Fine q.params (grp S Φ b k.1).params.length ((grp S Φ b k.1).block.rest q.type)
  ends : ∃ x, ((grp S Φ b k.1).block.rest q.type).cut q.nfields = some x ∧ x.2.headed
  type : tm b.params (DSkel.restIn (grp S Φ b k.1) q.params q.type) = B.ctorType f C
  nforms : φs.length = C.fields.length
  forms : ∀ (p : Nat) φ a, φs[p]? = some φ → C.fields[p]? = some a → FieldFits S Φ b (ntypes S Φ b k.1) p φ a.recur

structure ClassFits (k : Nat × Nat) (f : Family) : Prop where
  at_ : ∀ n, f.at B n = apps (.const n ((grp S Φ b k.1).levels.map (lv b.params))) ((grp S Φ b k.1).params.map (tm b.params))
  name : (S.typeAt Φ b k).name = f.name
  nindices : (S.typeAt Φ b k).nindices = f.indices.length
  levels : (typeRaw S Φ b k).1.length = (grp S Φ b k.1).levels.length
  fine : Fine (typeRaw S Φ b k).1 (grp S Φ b k.1).params.length (typeRaw S Φ b k).2
  type : ∃ X, tm b.params (S.typeIn Φ b (self b) S.np k (S.typeAt Φ b k)) = pis f.indices X
  nctors : (S.ctorsAt Φ b k).length = f.ctors.length
  ctors : ∀ (c : Nat) q C, (S.ctorsAt Φ b k)[c]? = some q → f.ctors[c]? = some C → CtorFits S Φ b B k f q (S.formsAt k c) C

/-- **The skeleton `S` and the record `b` spell the block `B`.** -/
structure Fits : Prop where
  nodup : b.params.Nodup
  np : S.np = B.params.length
  params : (b.types.getD 0 default).params = b.params ∧ (b.types.getD 0 default).type.levelsIn b.params ∧
    ∃ X, tm b.params (b.types.getD 0 default).type = pis B.params X
  insts : ∀ J ∈ S.insts, (∀ t ∈ J.params, Fine b.params (b.types.length + S.np) t) ∧ ∀ l ∈ J.levels, l.levelsIn b.params
  nclasses : (S.classes Φ b).length = B.fams.length
  classes : ∀ (j : Nat) k f, (S.classes Φ b)[j]? = some k → B.fams[j]? = some f → ClassFits S Φ b B k f

end

/-! ### Terms -/

theorem pis_shift {m : Nat} {B : Term} : ∀ {Δ : Tele} {k : Nat}, (pis Δ B).shift m k = pis (Tele.shift Δ m k) (B.shift m (k + Δ.length))
  | [], k => rfl
  | A :: Δ, k => by
    simp only [Tele.shift, List.mapIdx_cons, List.length_cons]
    refine (congrArg (Term.pi _) (pis_shift (Δ := Δ) (k := k + 1))).trans ?_
    simp only [Tele.shift, pis, List.foldr, Nat.add_assoc, Nat.add_comm 1]
    rfl

theorem tele_shift_instL {Δ : Tele} {m k : Nat} {L : List Level} : (Tele.shift Δ m k).map (·.instL L) = Tele.shift (Δ.map (·.instL L)) m k := by
  refine List.ext_getElem? fun i => ?_
  simp [Tele.shift, instL_shift, Option.map_map, Function.comp_def]

theorem tele_shift_length {Δ : Tele} {m k : Nat} : (Tele.shift Δ m k).length = Δ.length := by simp [Tele.shift]

theorem vars_shift {n m s k : Nat} (h : k ≤ m) : (vars n m).map (·.shift s k) = vars n (m + s) := by
  simp only [vars, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Term.shift, ite_eq_right (show ¬ i + m < k by omega), Nat.add_assoc]

theorem varsAt_vars {ps : List Name} {D a k : Nat} (h : a + k ≤ D) : (varsAt D a k).map (tm ps) = vars k (D - a - k) := by
  rw [tm_varsAt]
  refine List.ext_getElem (by simp [vars]) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [vars, List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
  congr 1; omega

theorem varsAt_length {D a k : Nat} : (varsAt D a k).length = k := by simp [varsAt]

/-! ### Moving to deeper binders and other levels -/

/-- `t` at the levels `L`, below `s` more binders. -/
def mv (L : List Level) (s k : Nat) (t : Term) : Term := (t.instL L).shift s k

theorem mv_apps {L : List Level} {s k : Nat} {f : Term} {as : List Term} : mv L s k (apps f as) = apps (mv L s k f) (as.map (mv L s k)) := by
  simp only [mv, instL_apps, shift_apps, List.map_map]; rfl

theorem mv_pis {L : List Level} {s k : Nat} {Δ : Tele} {X : Term} :
    mv L s k (pis Δ X) = pis (Tele.shift (Δ.map (·.instL L)) s k) (mv L s (k + Δ.length) X) := by
  simp only [mv, instL_pis, pis_shift, List.length_map]

theorem mv_vars {L : List Level} {s k n m : Nat} (h : k ≤ m) : (vars n m).map (mv L s k) = vars n (m + s) := by
  have : mv L s k = fun t => (t.instL L).shift s k := rfl
  rw [this, show (fun t => (Term.instL L t).shift s k) = (Term.shift s k) ∘ (Term.instL L) from rfl, ← List.map_map, vars_instL, vars_shift h]

/-- The result of a constructor is still a constant applied to arguments when its type is opened. -/
theorem headed_cut {qs : List Name} {us : List RawLevel} {W : Nat → Tree} : ∀ {k d : Nat} {t : Tree} {x y : Tree × Tree}, t.cut k = some x → x.2.headed →
    ((t.instL qs us).put W d).cut k = some y → y.2.headed
  | 0, d, t, x, y, h, h1, h2 => by
    cases h; cases h2
    have key : ∀ {t : Tree}, t.headed → ((t.instL qs us).put W d).headed := by
      intro t
      induction t with
      | const => exact id
      | app f a ih _ => exact ih
      | _ => exact nofun
    exact key h1
  | k + 1, d, t, x, y, h, h1, h2 => by
    cases t with
    | pi A t =>
      obtain ⟨x', h3, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨y', h4, rfl⟩ := Option.map_eq_some_iff.1 h2
      exact headed_cut (d := d + 1) (x := x') (y := y') h3 h1 h4
    | _ => cases h

/-- A raw term at levels and arguments; both change by `mv`. -/
theorem raw_mv {ps qs ps' : List Name} {us us₀ : List RawLevel} {as as₀ : List Tree} {L : List Level} {s : Nat} {x : Tree}
    (hu : us.map (lv ps') = (us₀.map (lv ps)).map (·.inst L)) (ha : as.map (tm ps') = (as₀.map (tm ps)).map (mv L s 0))
    (hq : qs.length = us₀.length) (hx : Fine qs as₀.length x) :
    tm ps' ((x.instL qs us).put (argsAt as) 0) = mv L s 0 (tm ps ((x.instL qs us₀).put (argsAt as₀) 0)) := by
  have hl : us.length = qs.length := by have := congrArg List.length hu; simp at this; omega
  have hs : (tm qs x).LScoped (us₀.map (lv ps)).length := by simpa [← hq] using tm_lscoped hx.1
  have e1 := tm_instL (ps := ps') (rest := []) hl hx.1
  have e2 := tm_instL (ps := ps) (rest := []) hq.symm hx.1
  simp only [List.append_nil] at e1 e2
  rw [tm_put0, tm_put0, e1, e2, hu, mv, instL_subst, subst_shift, instL_instL hs]
  refine Below.congr (k := as₀.length) (below_instL.2 (hx.2)) fun i hi => ?_
  have hi' : i < (as₀.map (tm ps)).reverse.length := by simpa
  rw [tm_argsAt, tm_argsAt, ha, ← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem hi']
  rfl

section

variable {S : DSkel} {Φ : Table} {b : RawBlock} {B : Block} {ps' : List Name} {ls : List RawLevel} {rest : List Level}

theorem self_levels (hn : b.params.Nodup) (hl : ls.length = b.params.length) :
    ls.map (lv ps') = ((self b).map (lv b.params)).map (·.inst (ls.map (lv ps') ++ rest)) := by
  refine List.ext_getElem (by simp [self, hl]) fun i h1 h2 => ?_
  have hi : i < b.params.length := by simpa [hl] using h1
  simp only [self, List.getElem_map, lv, hn.idxOf_getElem, Level.inst]
  rw [List.getElem?_append_left (by simpa using h1), List.getElem?_eq_getElem h1]
  simp

variable (F : Fits S Φ b B) (hl : ls.length = b.params.length) {D : Nat} (hD : S.np ≤ D)

omit F hl in
include hD in
theorem args_mv {L : List Level} : (varsAt D 0 S.np).map (tm ps') = ((varsAt S.np 0 S.np).map (tm b.params)).map (mv L (D - S.np) 0) := by
  rw [varsAt_vars (by omega), varsAt_vars (by omega), mv_vars (Nat.zero_le _)]
  congr 1; omega

include F hl hD

theorem base_mv {i : Nat} (hi : i < b.types.length + S.np) :
    tm ps' (S.baseAt b ls D i) = mv (ls.map (lv ps') ++ rest) (D - S.np) 0 (tm b.params (S.baseAt b (self b) S.np i)) := by
  unfold DSkel.baseAt
  split
  · rw [tm_apps, tm_apps, mv_apps, args_mv hD]
    congr 1
    exact congrArg (Term.const _) (self_levels F.nodup hl)
  · have h1 := args_mv (b := b) (ps' := ps') hD (L := ls.map (lv ps') ++ rest)
    have h2 : i - b.types.length < ((varsAt S.np 0 S.np).map (tm b.params)).reverse.length := by simp [varsAt_length]; omega
    rw [tm_argsAt, tm_argsAt, h1, ← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem h2]
    rfl

theorem group_mv (g : Nat) : ((S.groupAt Φ b ls D g).levels.map (lv ps') = ((grp S Φ b g).levels.map (lv b.params)).map (·.inst (ls.map (lv ps') ++ rest)) ∧
    (S.groupAt Φ b ls D g).params.map (tm ps') = ((grp S Φ b g).params.map (tm b.params)).map (mv (ls.map (lv ps') ++ rest) (D - S.np) 0)) ∧
    (S.groupAt Φ b ls D g).block = (grp S Φ b g).block := by
  have h0 := self_levels (ps' := ps') F.nodup hl (rest := rest)
  have own := And.intro (And.intro h0 (args_mv (b := b) (ps' := ps') hD (L := ls.map (lv ps') ++ rest))) (rfl (a := b))
  cases g with
  | zero => exact own
  | succ g =>
    simp only [grp, DSkel.groupAt]
    split
    · next J hJ =>
      obtain ⟨h1, h2⟩ := F.insts J (List.mem_of_getElem? hJ)
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · simp only [List.map_map]
        refine List.map_congr_left fun l hl' => ?_
        have e1 := lv_subst (ps := ps') (rest := []) hl (h2 l hl')
        have e2 := lv_subst (ps := b.params) (us := self b) (rest := []) (by simp [self]) (h2 l hl')
        simp only [List.append_nil] at e1 e2
        simp only [Function.comp_apply]
        rw [e1, e2, Level.inst_inst (by simpa [self] using lv_scoped (h2 l hl')), ← h0]
      · simp only [List.map_map]
        refine List.map_congr_left fun t ht => ?_
        obtain ⟨h3, h4⟩ := h1 t ht
        have e1 := tm_instL (ps := ps') (rest := []) hl h3
        have e2 := tm_instL (ps := b.params) (us := self b) (rest := []) (by simp [self]) h3
        simp only [List.append_nil] at e1 e2
        simp only [Function.comp_apply]
        rw [tm_put0, tm_put0, e1, e2, mv, instL_subst, subst_shift, instL_instL (by simpa [self] using tm_lscoped h3), ← h0]
        exact Below.congr (below_instL.2 (h4)) fun i hi => base_mv F hl hD hi
    · exact own

variable {j : Nat} {k : Nat × Nat} {f : Family} (h : ClassFits S Φ b B k f)
include h

theorem at_mv (n : Name) : tm ps' ((Tree.const n (S.groupAt Φ b ls D k.1).levels).apps (S.groupAt Φ b ls D k.1).params) =
    mv (ls.map (lv ps') ++ rest) (D - S.np) 0 (f.at B n) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := group_mv (ps' := ps') (rest := rest) F hl hD k.1
  rw [tm_apps, h2, h.at_, mv_apps]
  congr 1
  exact congrArg _ h1

theorem class_mv (is : List Tree) : tm ps' (S.classAt Φ b ls D k is) =
    apps (mv (ls.map (lv ps') ++ rest) (D - S.np) 0 (f.at B f.name)) (is.map (tm ps')) := by
  rw [← h.name, ← at_mv F hl hD h, ← tm_apps]
  simp only [DSkel.classAt, Tree.apps, List.foldl_append]

theorem typeIn_mv : ∃ X, tm ps' (S.typeIn Φ b ls D k (S.typeAt Φ b k)) =
    pis (Tele.shift (f.indices.map (·.instL (ls.map (lv ps') ++ rest))) (D - S.np) 0) X := by
  obtain ⟨X, hX⟩ := h.type
  refine ⟨_, Eq.trans (?_ : _ = mv (ls.map (lv ps') ++ rest) (D - S.np) 0 _) ((congrArg _ hX).trans mv_pis)⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := group_mv (ps' := ps') (rest := rest) F hl hD k.1
  have h4 := raw_mv h1 h2 h.levels h.fine
  revert h4
  unfold typeRaw DSkel.typeIn
  split
  · next h0 =>
    intro h4
    rw [h0] at h4
    exact h4
  · intro h4
    rw [DSkel.restIn, DSkel.restIn, h3]
    exact h4

omit h in
theorem ctor_mv {q φs C} (hC : CtorFits S Φ b B k f q φs C) : tm ps' (DSkel.restIn (S.groupAt Φ b ls D k.1) q.params q.type) =
    pis (Tele.shift ((B.types C).map (·.instL (ls.map (lv ps') ++ rest))) (D - S.np) 0)
      (apps (mv (ls.map (lv ps') ++ rest) (D - S.np) C.fields.length ((f.at B f.name).shift C.fields.length 0))
        (C.indices.map (mv (ls.map (lv ps') ++ rest) (D - S.np) C.fields.length))) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := group_mv (ps' := ps') (rest := rest) F hl hD k.1
  rw [DSkel.restIn, h3, raw_mv h1 h2 hC.levels hC.fine]
  refine (congrArg _ hC.type).trans ?_
  rw [Block.ctorType, mv_pis, mv_apps]
  simp [Block.types]

end

end Port
