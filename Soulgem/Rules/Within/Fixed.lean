module

public import Soulgem.Rules.Within.BlockJ
public import Soulgem.Rules.Connect.Accept
public import Soulgem.Rules.OwnFile
public import Soulgem.Checker.Blocks.RecSmall

/-! The records of `Eq`, `Iff` and `Nonempty` are the blocks that the standard axioms speak about. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block
open Soulgem.Rules
open OwnTheory (Within)
open Port (tm lv)

variable {Φ : Table} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}

/-- A type of the record that ends in a sort after its indices is spelled by the block: its indices, and the level of the block. -/
theorem type_text {E : LeanRules.Env} {D : Set Name} (H : Delivered (rules Φ E) D c r S F Ms Gs) {s : Nat} {t : IndType} (ht : r.types[s]? = some t) {g : Tree} {l : RawLevel}
    (h : ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l)) :
    ∃ (Ds : List Tree) (ix : List (Tree × RawLevel)), ParsAt (rules Φ E) D r.params (selfLevels r.params) (S.params.map Prod.fst) t.type ((ix.map Prod.fst).foldr .pi (.sort S.level)) ∧ S.indices[s]? = some ix ∧
      S.own[s]? = some ((ix.map Prod.fst).foldr .pi (.sort S.level)) ∧ l = S.level := by
  obtain ⟨-, R, hP, -, h1⟩ := H.facts.record.type s t ht
  have hP' := hP
  obtain ⟨Ds, e, hl, -⟩ := hP'
  have e1 : r.nparams = Ds.length := by rw [H.facts.record.nparams, hl]; simp
  rw [e, e1, Tree.foldr_cut, Option.bind_some] at h
  dsimp only at h
  rcases h1 with h1 | ⟨_, ix, _, -, h2, -, -, -, -, h3⟩
  · obtain ⟨ix, h2, -⟩ : ∃ ix, S.indices[s]? = some ix ∧ True := by
      have h3 : s < S.indices.length := by rw [H.facts.typing.lengths.2, ← H.facts.typing.lengths.1]; exact (List.getElem?_eq_some_iff.1 h1).1
      exact ⟨_, List.getElem?_eq_getElem h3, trivial⟩
    have h4 := H.facts.typing.own s R ix h1 h2
    refine ⟨Ds, ix, h4 ▸ hP, h2, h4 ▸ h1, ?_⟩
    rw [h4, H.facts.nindices s t ix ht h2, ← List.length_map (f := Prod.fst), Tree.foldr_cut] at h
    simp only [Option.some.injEq, Prod.mk.injEq, Tree.sort.injEq] at h
    exact h.2.symm
  · rw [H.facts.nindices s t ix ht h2] at h; exact absurd h (h3.1 g l)

theorem kLike_zero {E : LeanRules.Env} {D : Set Name} (T : Built Φ E D) (H : Delivered (rules Φ E) D c r S F Ms Gs) {s : Nat} {t : IndType} (ht : r.types[s]? = some t) (h : t.KLike r) (v : Nat → Nat) :
    (blockOf Φ r S F).level.eval v = 0 := by
  show (lv r.params S.level).eval v = 0
  rcases h with h | ⟨l, ⟨g, h⟩, h1⟩
  · obtain ⟨-, -, T₀, -, -, h7, -⟩ := open_get H ht
    have h2 := H.facts.flags s t T₀ ht h7
    cases e : t.flags with
    | v310 => simp [IndType.flag, e] at h
    | v320 i k p e' l =>
      simp only [IndType.flag, e] at h
      simp only [FlagsSyn, e] at h2
      have h3 := (h2.2.2.2.1 h).1
      rw [show (S.open_ (b := r)).level = S.level from RawLevel.subst_self _ _] at h3
      exact (lv_zero (level_in T.books H)).1 h3 v
  · obtain ⟨_, _, -, -, -, rfl⟩ := type_text H ht h
    rw [lv_at]; exact h1 _

theorem fam_nindices {E : LeanRules.Env} {D : Set Name} (H : Delivered (rules Φ E) D c r S F Ms Gs) {s : Nat} {t : IndType} (ht : r.types[s]? = some t) {a e : Bool} :
    (famOf Φ r S F none a e s (0, s)).indices.length = t.nindices := by
  obtain ⟨ix, h1, h2⟩ := H.flat.indices s (0, s) (classes_own (List.getElem?_eq_some_iff.1 ht).1)
  simp [famOf, List.getD_eq_getElem?_getD, h1, h2, DSkel.typeAt, DSkel.record, ht]

theorem level_prop {E : LeanRules.Env} {D : Set Name} (T : Built Φ E D) (H : Delivered (rules Φ E) D c r S F Ms Gs) (h : (blockOf Φ r S F).level.AlwaysProp) : LevelEq S.level .zero := by
  have := (_root_.Soulgem.level_zero (us := selfLevels r.params) (by simp [selfLevels]) (fun v => ⟨v, fun p _ => congrArg (RawLevel.at v) (RawLevel.subst_self r.params (.param p))⟩) (level_in T.books H)).1
    ((lv_zero (level_in T.books H)).2 h)
  rwa [RawLevel.subst_self] at this

/-- The projections and the eta rule that the laws ask of a type are in the block. In format 3.1.0 a proposition with data has its projections in a declaration of its own. -/
theorem flags_read {E : LeanRules.Env} {D : Set Name} (H : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D)
    {s : Nat} {t : IndType} (ht : r.types[s]? = some t) (hv : t.flags.version = Φ.version) : let f := famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)
    (t.flags.projects → (r.ctorsOf t.name).length = 1 → f.indices = [] → f.hasProj ∨ Φ.version.legacy = true ∧ (blockOf Φ r S F).level.AlwaysProp ∧ ¬ t.Big r ∧ f.ctors.length = 1) ∧
      (t.HasEta r → f.hasEta) := by
  intro f
  have c1 := own_ctors H ht (projOf Φ r S F s t) (etaOf Φ r S F s t)
  have hz : f.indices.length = t.nindices := fam_nindices H ht
  cases e : t.flags with
  | v310 x =>
    constructor
    · intro _ h1 h2
      by_cases hp : projOf Φ r S F s t = true
      · exact .inl hp
      have h4 : (blockOf Φ r S F).Impredicative := Classical.byContradiction fun h => hp ((proj_310 e).2 ⟨c1.trans h1, h2, h⟩)
      refine .inr ⟨by rw [← hv, e]; rfl, h4.1, ?_, c1.trans h1⟩
      rintro (h5 | ⟨g, l, h5, h6⟩)
      · simp [IndType.flag, e] at h5
      · obtain ⟨_, _, -, -, -, rfl⟩ := type_text H ht (g := .sort .zero) (l := l) (by rw [h5, ← hz, h2]; rfl)
        exact h6 (level_prop T H h4.1)
    · rintro (h1 | ⟨_, h1, h2 | ⟨h2, h3, h4⟩⟩)
      · simp [IndType.flag, e] at h1
      · simp [IndType.flag, e] at h2
      have h5 := List.eq_nil_of_length_eq_zero (hz.trans h3)
      refine (eta_310 e).2 ⟨(proj_310 e).2 ⟨c1.trans h2, h5, ?_⟩, h1⟩
      rcases h4 with ⟨l, ⟨g, h4⟩, h6⟩ | ⟨R, hR, h4⟩
      · obtain ⟨_, _, -, -, -, rfl⟩ := type_text H ht h4
        exact fun h => h6 (level_prop T H h.1)
      · exact large_predicative H T hd hc (List.any_eq_true.2 ⟨R, hR, by simp [h4, (H.facts.record.type s t ht).1]⟩) ht e h5
  | v320 i k p e' l =>
    refine ⟨fun h1 _ _ => .inl (by simpa [f, famOf, projOf, e, Flags.projects] using h1), ?_⟩
    rintro (h1 | ⟨⟨_, h1⟩, -⟩)
    · simp only [IndType.flag, e, Bool.and_eq_true] at h1; simp [f, famOf, etaOf, e, h1.2]
    · rw [e] at h1; cases h1

/-- What the block has for the flags that the record states in format 3.2.0. -/
theorem flag_values {v : Version} {s : Nat} {t : IndType} {i k p e l : Bool} (h : t.flags = v.flags (.v320 i k p e l))
    (h1 : v = .v310 → ((blockOf Φ r S F).CanProj (famOf Φ r S F none false false s (0, s)) ↔ p = true)) (h2 : e = (p && !t.isRec) ∨ v = .v320) :
    projOf Φ r S F s t = p ∧ etaOf Φ r S F s t = e := by
  cases v with
  | v310 =>
    have h3 : projOf Φ r S F s t = p := Bool.eq_iff_iff.2 ((proj_310 h).trans (h1 rfl))
    exact ⟨h3, by simp [etaOf, show t.flags = .v310 false from h, h3, h2.resolve_right nofun]⟩
  | v320 => simp [projOf, etaOf, show t.flags = .v320 i k p e l from h]

/-! ### The three fixed blocks -/

theorem recur_var {n k i : Nat} {t : Tree} {ψ : DForm} {ps : List Name} (h : t.Goes Φ n k ψ) (e : t = .bvar i) (hi : i < k ∨ k + n ≤ i) : formOf ps n k ψ = none := by
  cases h with
  | free => rfl
  | @type k s as hs _ =>
    rcases as.eq_nil_or_concat with rfl | ⟨as, a, rfl⟩
    · simp only [Tree.apps, List.foldl_nil, Tree.bvar.injEq] at e; omega
    · simp [Tree.apps] at e
  | pi => cases e
  | const => cases e
  | step h _ => subst e; cases h

theorem recur_pi {n k j : Nat} {A : Tree} {ψ : DForm} {ps : List Name} (h : (Tree.pi A (.bvar j)).Goes Φ n k ψ) (hj : j < k + 1 ∨ k + 1 + n ≤ j) : formOf ps n k ψ = none := by
  obtain ⟨-, ⟨rfl, -⟩ | ⟨φ, rfl, h'⟩⟩ := h.pi_inv
  · rfl
  · have h1 := recur_var (ps := ps) (i := j) (k := k + 1) h' rfl hj
    show (formOf ps n (k + 1) φ).map _ = none
    rw [h1]; rfl

theorem tm_var {ps : List Name} {t : Tree} {i : Nat} (h : tm ps t = .var i) : t = .bvar i := by
  match t, h with
  | .bvar _, h => cases h; rfl

theorem tm_pi {ps : List Name} {t : Tree} {A B : Term} (h : tm ps t = .pi A B) : ∃ a b, t = .pi a b ∧ tm ps a = A ∧ tm ps b = B := by
  match t, h with
  | .pi _ _, h => cases h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem foldr_inj {R : Tree} : ∀ {l l' : List Tree}, l.length = l'.length → l.foldr .pi R = l'.foldr .pi R → l = l'
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, e => by cases (Tree.pi.inj e).1; rw [foldr_inj (Nat.succ.inj h) (Tree.pi.inj e).2]

/-- `σ` is the replacement of the one variable for a type, below `p` fields. -/
structure Cl (p : Nat) (σ : Nat → Term) : Prop where
  low : ∀ v < p, σ v = .var v
  at_ : ∀ j, σ p ≠ .var j
  no : ∀ A B, ¬ (σ p).EqUpToLevels (.pi A B)
  high : ∀ v > p, σ v = .var (v - 1)

theorem Cl.up {p : Nat} {σ : Nat → Term} (h : Cl p σ) : Cl (p + 1) (Term.up σ) where
  low v hv := by
    cases v with
    | zero => rfl
    | succ v => simp [Term.up, h.low v (by omega), Term.shift]
  at_ j e := by
    cases e' : σ p with
    | var i => exact h.at_ i e'
    | _ => simp [Term.up, e', Term.shift] at e
  no A B e := by
    cases e' : σ p with
    | pi A B => exact h.no A B (e' ▸ LeanRules.Term.eqUp_refl)
    | _ => simp [Term.up, e', Term.shift, Term.EqUpToLevels] at e
  high v hv := by
    cases v with
    | zero => omega
    | succ v => simp only [Term.up, h.high v (by omega), Term.shift, Nat.not_lt_zero, ite_false, Term.var.injEq]; omega

theorem Cl.var {p j : Nat} {σ : Nat → Term} (h : Cl p σ) {t : Term} (e : (t.subst σ).EqUpToLevels (.var j)) : t = .var (if j < p then j else j + 1) := by
  cases t with
  | var i =>
    simp only [Term.subst] at e
    rcases Nat.lt_trichotomy i p with h1 | rfl | h1
    · rw [h.low i h1] at e; cases (e : i = j); rw [if_pos h1]
    · cases e' : σ i <;> rw [e'] at e
      · exact absurd e' (h.at_ _)
      all_goals exact e.elim
    · rw [h.high i h1] at e; cases (e : i - 1 = j); rw [if_neg (by omega)]; congr 1; omega
  | _ => exact e.elim

theorem Cl.pi {p i j : Nat} {σ : Nat → Term} (h : Cl p σ) {t : Term} (e : (t.subst σ).EqUpToLevels (.pi (.var i) (.var j))) :
    t = .pi (.var (if i < p then i else i + 1)) (.var (if j < p + 1 then j else j + 1)) := by
  cases t with
  | pi A B => obtain ⟨e1, e2⟩ := e; rw [h.var e1, h.up.var e2]
  | var v =>
    simp only [Term.subst] at e
    rcases Nat.lt_trichotomy v p with h1 | rfl | h1
    · rw [h.low v h1] at e; exact e.elim
    · exact absurd e (h.no _ _)
    · rw [h.high v h1] at e; exact e.elim
  | _ => exact e.elim

theorem consts_foldr {t A : Tree} {a : Name} : ∀ {l : List Tree}, A ∈ l → a ∈ A.consts Φ → a ∈ (l.foldr .pi t).consts Φ
  | _ :: _, h, h1 => (List.mem_cons.1 h).elim (fun e => .inl (e ▸ h1)) fun h => .inr (consts_foldr h h1)

def oneFam (n : Name) (ix : Tele) (C : LeanRules.Ctor) (p e : Bool) : Family := { name := n, indices := ix, ctors := [C], hasProj := p, hasEta := e }

theorem cl_close {B : Block} {n : Name} {ix : Tele} {C : LeanRules.Ctor} {p e : Bool} (h : B.fams = [oneFam n ix C p e]) (k : Nat) : ∃ σ, Cl k σ ∧ ∀ A, B.close k A = A.subst σ := by
  have hd : ∀ (as : List Term), (∀ j, apps (.const n (Level.params B.univs)) as ≠ .var j) ∧ ∀ A' B', ¬ (apps (.const n (Level.params B.univs)) as).EqUpToLevels (.pi A' B') := fun as => by
    rcases as.eq_nil_or_concat with rfl | ⟨as, a, rfl⟩
    · exact ⟨nofun, fun _ _ h => by exact h⟩
    · simp only [apps, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact ⟨nofun, fun _ _ h => by exact h⟩
  refine ⟨_, ⟨fun v hv => if_pos hv, ?_, ?_, fun v hv => ?_⟩, fun A => rfl⟩
  · intro j
    simp only [h, List.length_singleton, Nat.lt_irrefl, ite_false, Nat.sub_self, List.getElem?_cons_zero, Nat.lt_add_one, ite_true, oneFam, Family.at, Inj.shift_apps, Term.shift]
    exact (hd _).1 j
  · intro A' B'
    simp only [h, List.length_singleton, Nat.lt_irrefl, ite_false, Nat.sub_self, List.getElem?_cons_zero, Nat.lt_add_one, ite_true, oneFam, Family.at, Inj.shift_apps, Term.shift]
    exact (hd _).2 A' B'
  · simp only [h, List.length_singleton]
    rw [if_neg (by omega)]
    split
    · rw [if_neg (by omega)]
    · rfl

section
variable {B : Block} {n : Name} {ix : Tele} {C : LeanRules.Ctor} {p e : Bool} {A : Term} (k i j : Nat)

theorem field_var (g : (B.close k A).EqUpToLevels (.var j)) (h : B.fams = [oneFam n ix C p e]) : A = .var (if j < k then j else j + 1) := by
  obtain ⟨σ, s1, s2⟩ := cl_close h k
  exact s1.var (s2 _ ▸ g)

theorem field_pi (g : (B.close k A).EqUpToLevels (.pi (.var i) (.var j))) (h : B.fams = [oneFam n ix C p e]) :
    A = .pi (.var (if i < k then i else i + 1)) (.var (if j < k + 1 then j else j + 1)) := by
  obtain ⟨σ, s1, s2⟩ := cl_close h k
  exact s1.pi (s2 _ ▸ g)
end

/-- What the block has for the field `f` that the record spells `A`. -/
def FieldOf (Φ : Table) (c : Name) (ps : List Name) (f : Nat) (a : LeanRules.Field) : Prop :=
  ∃ A ψ, a.type = tm ps A ∧ c ∉ A.consts Φ ∧ A.Goes Φ 1 f ψ ∧ a.recur = formOf ps 1 f ψ

/-- A block of one type, whose stored type ends in a sort. -/
theorem single {E : LeanRules.Env} {D : Set Name} (R : Delivered (rules Φ E) D c r S F Ms Gs) (B : Body r (blockOf Φ r S F)) {t : IndType} {p e lg : Bool} {g : Tree} {l : RawLevel} (ht : r.types = [t])
    (hn : r.nnested = 0) (hp : projOf Φ r S F 0 t = p) (he : etaOf Φ r S F 0 t = e) (hv : largeOf r = lg) (hg : ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l)) :
    ∃ (ix : List Tree) (Cs : List LeanRules.Ctor), let f : Family := { name := t.name, indices := ix.map (tm r.params), ctors := Cs, hasProj := p, hasEta := e }
      blockOf Φ r S F = { univs := r.params.length, params := S.params.map (fun x => tm r.params x.1), level := lv r.params l, own := [f], largeElim := lg } ∧
      t.type = (S.params.map Prod.fst).foldr .pi (ix.foldr .pi (.sort l)) ∧ r.nparams = S.params.length ∧ ix.length = t.nindices ∧ Cs.length = (r.ctorsOf t.name).length ∧
      ∀ (i : Nat) q C, (r.ctorsOf t.name)[i]? = some q → Cs[i]? = some C → C.name = q.name ∧ C.fields.length = q.nfields ∧
        ((blockOf Φ r S F).ctorType f C).EqUpToLevels (tm q.params (r.rest q.type)) ∧ ∀ f a, C.fields[f]? = some a → FieldOf Φ c r.params f a := by
  have t0 : r.types[0]? = some t := by simp [ht]
  obtain ⟨Ds, ix, h1, h2, h3, rfl⟩ := type_text R t0 hg
  have hk : (S.classes Φ r)[0]? = some (0, 0) := classes_own (Φ := Φ) (S := S) (by simp [ht])
  have n1 : (S.classes Φ r).length = 1 := by have := R.facts.nested; rw [ht, hn] at this; exact this.symm
  have hq0 : S.ctorsAt Φ r (0, 0) = r.ctorsOf t.name := by simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]
  have o1 : F.own[0]? = some ((ix.map Prod.fst).foldr .pi (.sort S.level)) := by rw [R.flat.own 0 (by simp [ht]), h3]
  obtain ⟨ix', i1, i2⟩ := R.flat.indices 0 _ hk
  have i3 : ix'.length = ix.length := by rw [i2, ← R.facts.nindices 0 t ix t0 h2]; simp [DSkel.typeAt, DSkel.record, ht]
  have i4 : ix'.map Prod.fst = ix.map Prod.fst := by
    have h4 := R.flatTyping.own 0 _ ix' o1 i1
    have h5 := congrArg (Tree.cut ix.length) h4
    rw [← List.length_map (f := Prod.fst) (as := ix), Tree.foldr_cut, List.length_map, ← i3, ← List.length_map (f := Prod.fst) (as := ix'), Tree.foldr_cut] at h5
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    exact foldr_inj (by simp [i3]) h5.1.symm
  have hF : F.own.length = 1 := R.flat.count.trans n1
  obtain ⟨t', T, b1, b2, b3⟩ := R.facts.record.first
  cases t0.symm.trans b1
  have b4 : T = (ix.map Prod.fst).foldr .pi (.sort S.level) := by
    obtain ⟨Ds', e1, e2, -⟩ := h1
    rw [b3] at e1
    have h5 := congrArg (Tree.cut (S.params.map Prod.fst).length) e1
    rw [Tree.foldr_cut, ← e2, Tree.foldr_cut] at h5
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    exact h5.2
  have fam : (blockOf Φ r S F).own[0]? = some (famOf Φ r S F none p e 0 (0, 0)) := by simp [blockOf, ownFams, ht, hp, he]
  have e3 : famOf Φ r S F none p e 0 (0, 0) = { name := t.name, indices := (ix.map Prod.fst).map (tm r.params), ctors := (famOf Φ r S F none p e 0 (0, 0)).ctors, hasProj := p, hasEta := e } := by
    have h7 : famOf Φ r S F none p e 0 (0, 0) = ⟨(S.typeAt Φ r (0, 0)).name, (F.indices.getD 0 ([])).map fun x => tm r.params x.1, (famOf Φ r S F none p e 0 (0, 0)).ctors, none, p, e⟩ := rfl
    refine h7.trans ?_
    rw [← i4]
    simp [DSkel.typeAt, DSkel.record, ht, List.getD, i1]
  refine ⟨ix.map Prod.fst, (famOf Φ r S F none p e 0 (0, 0)).ctors, ?_, b4 ▸ b3, R.facts.record.nparams, by rw [List.length_map, R.facts.nindices 0 t ix t0 h2], by simp [famOf, hq0], fun i q C hq hC => ?_⟩
  · have e1 : ownFams Φ r S F = [famOf Φ r S F none p e 0 (0, 0)] := by simp [ownFams, ht, hp, he]
    have e2 : nestedFams Φ r S F = [] := by rw [nestedFams, List.drop_of_length_le (by simp [n1, ht])]; rfl
    rw [blockOf, e1, e2, hv]
    exact congrArg (fun f => ({ univs := r.params.length, params := S.params.map (fun x => tm r.params x.1), level := lv r.params S.level, own := [f], largeElim := lg } : Block)) e3
  · have h5 := B.ctor 0 i t _ q C t0 fam hq hC
    refine ⟨h5.1, ?_, e3 ▸ h5.2, ?_⟩
    all_goals
      obtain ⟨i', q', G, g1, hG, rfl⟩ := ctor_get R hk (List.mem_of_getElem? hC)
      obtain ⟨Cs, c1, c2⟩ := R.flat.nctors 0 _ hk
      simp only [famOf, List.getElem?_mapIdx, hq0, hq, Option.map_some, Option.some.injEq] at hC
      have h6 : i < Cs.length := by rw [c2, hq0]; exact (List.getElem?_eq_some_iff.1 hq).1
      obtain ⟨G', hG'⟩ : ∃ G', DGroup.ctor ⟨F.own, F.ctors⟩ 0 i = some G' := ⟨_, by simp only [DGroup.ctor, c1, Option.bind_some]; exact List.getElem?_eq_getElem h6⟩
      rw [hG'] at hC
      rw [← hC]
    · simp only [ctorOf, List.length_mapIdx, Option.getD_some]
      exact (R.flat.ctors 0 _ i q G' hk (hq0 ▸ hq) hG').1
    · intro f a h
      simp only [ctorOf, Option.getD_some, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
      obtain ⟨A, h4, rfl⟩ := h
      have h7 := R.flatGroups.own
      obtain ⟨φ, h8, h9, -⟩ := h7 0 i G' hG'
      have h8 : formsAt F.forms 0 i = some φ := h8
      have h10 := List.getElem?_eq_getElem (h9 ▸ (List.getElem?_eq_some_iff.1 h4).1)
      exact ⟨A, _, rfl, fun h => R.texts.fresh 0 i _ G' hk hG' (consts_foldr (List.mem_of_getElem? h4) h), hF ▸ R.goes 0 i G' φ f A _ hG' h8 h4 h10,
        by simp only [h8, Option.getD_some, h10, Option.bind_some, hF]⟩

/-- A block of one type and one constructor, whose stored type ends in a sort. -/
theorem one {E : LeanRules.Env} {D : Set Name} (R : Delivered (rules Φ E) D c r S F Ms Gs) (B : Body r (blockOf Φ r S F)) {t : IndType} {q : Soulgem.Ctor} {p e lg : Bool} {g : Tree} {l : RawLevel} (ht : r.types = [t]) (hq : r.ctorsOf t.name = [q])
    (hn : r.nnested = 0) (hp : projOf Φ r S F 0 t = p) (he : etaOf Φ r S F 0 t = e) (hv : largeOf r = lg) (hg : ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l)) :
    ∃ (ix : List Tree) (Cs : List LeanRules.Field) (is : List Term),
      blockOf Φ r S F = {
        univs := r.params.length, params := S.params.map (fun x => tm r.params x.1), level := lv r.params l,
        own := [oneFam t.name (ix.map (tm r.params)) ⟨q.name, Cs, is⟩ p e],
        largeElim := lg
      } ∧
      t.type = (S.params.map Prod.fst).foldr .pi (ix.foldr .pi (.sort l)) ∧ r.nparams = S.params.length ∧ ix.length = t.nindices ∧ Cs.length = q.nfields ∧
      ((blockOf Φ r S F).ctorType (oneFam t.name (ix.map (tm r.params)) ⟨q.name, Cs, is⟩ p e) ⟨q.name, Cs, is⟩).EqUpToLevels (tm q.params (r.rest q.type)) ∧
      ∀ f a, Cs[f]? = some a → FieldOf Φ c r.params f a := by
  obtain ⟨ix, Cs, h1, h2, h3, h4, h5, h6⟩ := single R B ht hn hp he hv hg
  rw [hq] at h5 h6
  obtain ⟨⟨_, Fs, is⟩, rfl⟩ := List.length_eq_one_iff.1 h5
  obtain ⟨rfl, h7, h8, h9⟩ := h6 0 _ _ rfl rfl
  exact ⟨ix, Fs, is, h1, h2, h3, h4, h7, h8, h9⟩

section
variable {E : LeanRules.Env} {D : Set Name} (R : Delivered (rules Φ E) D c r S F Ms Gs) (B : Body r (blockOf Φ r S F))
include R B

theorem fixed_eq {p : Name} (h : r = eqRaw Φ.version p) : blockOf Φ r S F = eqBlock := by
  subst h
  generalize Φ.version = v at *
  have ⟨h1, h2⟩ := flag_values (Φ := Φ) (r := eqRaw v p) (S := S) (F := F) (s := 0) (t := (eqRaw v p).types.head!) (i := false) (k := true) (p := false) (e := false) (l := true) rfl
    (fun _ => iff_of_false (fun h => by have := fam_nindices R (s := 0) (t := (eqRaw v p).types.head!) rfl (a := false) (e := false); rw [h.2.1] at this; cases this) nofun) (.inl rfl)
  obtain ⟨ix, Cs, is, e, h2, h3, h4, h5, h6, -⟩ := one R B (t := (eqRaw v p).types.head!) (q := (eqRaw v p).ctors.head!) rfl (by simp [RawBlock.ctorsOf, eqRaw, List.head!]) rfl h1 h2 (lg := true) rfl (g := _) (l := .zero) rfl
  rw [e] at h6 ⊢
  clear e B
  generalize S.params = P at *
  match P, ix, Cs, h2, h3, h4, h5, h6 with
  | [a, b], [x], [], h2, _, _, _, h6 =>
    simp only [eqRaw, List.head!, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Tree.pi.injEq, and_true] at h2
    obtain ⟨h7, h8, h9⟩ := h2
    have h6 : (apps (.app (.app (.const `Eq _) (.var 1)) (.var 0)) is).EqUpToLevels (.app (.app (.app (.const `Eq _) (.var 1)) (.var 0)) (.var 0)) := h6
    have n1 := TE.nargs_eqv h6
    rw [TE.nargs_apps] at n1
    simp only [TE.nargs] at n1
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (show is.length = 1 by omega)
    have h6 := h6.2
    cases y <;> try exact h6.elim
    cases (h6 : _ = _)
    simp [eqBlock, oneFam, eqRaw, List.head!, ← h7, ← h8, ← h9, tm, lv, RawBlock.params]

theorem fixed_iff (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (h : r = iffRaw Φ.version) : ∃ l, blockOf Φ r S F = OwnTheory.iffBlock l := by
  subst h
  generalize Φ.version = v at *
  have ec : (iffRaw v).ctorsOf (iffRaw v).types.head!.name = (iffRaw v).ctors := by simp [RawBlock.ctorsOf, iffRaw, List.head!]
  have ⟨h1, h2⟩ := flag_values (Φ := Φ) (r := iffRaw v) (S := S) (F := F) (s := 0) (t := (iffRaw v).types.head!) (i := false) (k := false) (p := true) (e := true) (l := true) rfl
    (fun hv => iff_of_true (by
      have h3 := List.eq_nil_of_length_eq_zero (fam_nindices R (s := 0) (t := (iffRaw v).types.head!) rfl (a := false) (e := false))
      exact ⟨by rw [own_ctors R (s := 0) (t := (iffRaw v).types.head!) rfl, ec]; rfl, h3, large_predicative R T hd hc rfl (s := 0) (t := (iffRaw v).types.head!) (x := false) rfl (by subst hv; rfl) h3⟩) rfl) (.inl rfl)
  clear T hd hc
  obtain ⟨ix, Cs, is, e, h2, h3, h4, h5, h6, h10⟩ := one R B (t := (iffRaw v).types.head!) (q := (iffRaw v).ctors.head!) rfl (by simp [RawBlock.ctorsOf, iffRaw, List.head!]) rfl h1 h2 (lg := true) rfl (g := _) (l := .zero) rfl
  rw [e] at h6 ⊢
  clear e B
  generalize S.params = P at *
  match P, ix, Cs, h2, h3, h4, h5, h6, h10 with
  | [a, b], [], [f, f'], h2, _, _, _, h6, h10 =>
    simp only [iffRaw, List.head!, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Tree.pi.injEq, and_true] at h2
    obtain ⟨h7, h8⟩ := h2
    obtain ⟨g1, g2, h6⟩ := h6
    have h6 : (apps (.app (.app (.const `Iff _) (.var 3)) (.var 2)) is).EqUpToLevels (.app (.app (.const `Iff _) (.var 3)) (.var 2)) := h6
    have n1 := TE.nargs_eqv h6
    rw [TE.nargs_apps] at n1
    simp only [TE.nargs] at n1
    obtain ⟨A, ψ, a1, -, a2, a2'⟩ := h10 0 f rfl
    obtain ⟨A', ψ', a3, -, a4, a4'⟩ := h10 1 f' rfl
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    have t1 := field_pi (A := f.type) 0 1 1 g1 rfl
    have t2 := field_pi (A := f'.type) 1 1 3 g2 rfl
    have r1 : f.recur = none := by
      obtain ⟨x, y, rfl, y1, y2⟩ := tm_pi (a1.symm.trans t1)
      cases tm_var y2
      rw [a2', recur_pi a2 (by simp)]
    have r2 : f'.recur = none := by
      obtain ⟨x, y, rfl, y1, y2⟩ := tm_pi (a3.symm.trans t2)
      cases tm_var y2
      rw [a4', recur_pi a4 (by simp)]
    obtain ⟨F1, l1, R1⟩ := f
    obtain ⟨F2, l2, R2⟩ := f'
    cases r1; cases r2; cases t1; cases t2
    refine ⟨fun i => if i = 0 then l1 else l2, ?_⟩
    simp [OwnTheory.iffBlock, oneFam, iffRaw, List.head!, ← h7, ← h8, tm, lv, RawBlock.params]

theorem fixed_nonempty (T : Built Φ E D) {o : Bool} (hO : (blockOf Φ r S F).OK o E) {q : Name} (h : r = nonemptyRaw Φ.version q) : ∃ l, blockOf Φ r S F = OwnTheory.nonemptyBlock l := by
  subst h
  generalize Φ.version = v at *
  have key : ((nonemptyRaw v q).types.head!).flags = v.flags (.v320 true false false false false) := rfl
  generalize hp : projOf Φ (nonemptyRaw v q) S F 0 (nonemptyRaw v q).types.head! = p at *
  generalize he : etaOf Φ (nonemptyRaw v q) S F 0 (nonemptyRaw v q).types.head! = e' at *
  obtain ⟨ix, Cs, is, e, h2, h3, h4, h5, h6, h10⟩ := one R B (t := (nonemptyRaw v q).types.head!) (q := (nonemptyRaw v q).ctors.head!) rfl (by simp [RawBlock.ctorsOf, nonemptyRaw, List.head!]) rfl hp he (lg := false) rfl (g := _) (l := .zero) rfl
  rw [e] at h6 hO
  generalize S.params = P at *
  match P, ix, Cs, h2, h3, h4, h5, h6, h10 with
  | [a], [], [f], h2, _, _, _, h6, h10 =>
    simp only [nonemptyRaw, List.head!, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Tree.pi.injEq, and_true] at h2
    obtain ⟨g1, h6⟩ := h6
    have h6 : (apps (.app (.const `Nonempty _) (.var 1)) is).EqUpToLevels (.app (.const `Nonempty _) (.var 1)) := h6
    have n1 := TE.nargs_eqv h6
    rw [TE.nargs_apps] at n1
    simp only [TE.nargs] at n1
    obtain ⟨A, ψ, a1, -, a2, a2'⟩ := h10 0 f rfl
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    have t1 := field_var (A := f.type) 0 0 g1 rfl
    have r1 : f.recur = none := by rw [a2', recur_var a2 (tm_var (a1.symm.trans t1)) (by simp)]
    obtain ⟨F1, l1, R1⟩ := f
    cases r1; cases t1
    have hC := hO.ctors 0 _ rfl _ (.head _)
    have hΓ := ctorCtx_ok T.books.closed hO.level hO.params hO.indices (fun p a h => (hC.fields p a h).typed) 0
    have hf := (hC.fields 0 _ rfl).typed
    have hx (Γ : Ctx) (h : Γ[1]? = some (.sort (.param 0))) : HasType E (nonemptyRaw v q).params.length Γ (.var 1) (.sort (.param 0)) := .var h
    have hl : LevelsEquiv ([l1]) ([.param 0]) := T.inj.sort hΓ (_root_.Laws.unique T.books T.regular T.inj hΓ hf (hx _ (by
      show some (tm _ a.1) = _
      rw [← h2]; simp [tm, lv, nonemptyRaw, RawBlock.params])) (.refl hf))
    have ⟨p1, p2⟩ := flag_values (Φ := Φ) (r := nonemptyRaw v q) (S := S) (F := F) (s := 0) key (fun _ => iff_of_false (fun h => h.2.2 (by
      rw [e]
      refine ⟨fun _ => rfl, _, .head _, _, .head _, _, .head _, fun h0 => ?_⟩
      have := hl fun _ => 1
      simp [Level.eval, show Level.eval (fun _ => 1) l1 = 0 from h0 _] at this)) nofun) (.inl rfl)
    cases p1.symm.trans hp; cases p2.symm.trans he
    rw [e]
    refine ⟨fun _ => l1, ?_⟩
    simp [OwnTheory.nonemptyBlock, oneFam, nonemptyRaw, List.head!, ← h2, tm, lv, RawBlock.params]

theorem fixed_false (h : r = falseRaw Φ.version) : blockOf Φ r S F = OwnTheory.falseBlock := by
  subst h
  generalize Φ.version = v at *
  have ⟨h1, h2⟩ := flag_values (Φ := Φ) (r := falseRaw v) (S := S) (F := F) (s := 0) (t := (falseRaw v).types.head!) (i := false) (k := false) (p := false) (e := false) (l := true) rfl
    (fun _ => iff_of_false (fun h => by have := h.1; rw [own_ctors R (s := 0) (t := (falseRaw v).types.head!) rfl] at this; cases this) nofun) (.inl rfl)
  obtain ⟨ix, Cs, e, h2, h3, h4, h5, -⟩ := single R B (t := (falseRaw v).types.head!) rfl rfl h1 h2 (lg := true) rfl (g := _) (l := .zero) rfl
  rw [e]
  have h3 : 0 = S.params.length := h3
  obtain rfl : ix = [] := List.eq_nil_of_length_eq_zero h4
  obtain rfl : Cs = [] := List.eq_nil_of_length_eq_zero h5
  rw [List.eq_nil_of_length_eq_zero h3.symm]
  simp [OwnTheory.falseBlock, falseRaw, List.head!, lv, RawBlock.params]

omit R B in
/-- A field that is the one variable for a type is recursive. -/
theorem recur_self {ψ : DForm} {ps : List Name} (h : (Tree.bvar 0).Goes Φ 1 0 ψ) : formOf ps 1 0 ψ = some ([], 0, []) := by
  generalize e : Tree.bvar 0 = t at h
  cases h with
  | free h => subst e; exact absurd (show nUp 0 (· < 1) 0 from ⟨Nat.le_refl _, Nat.zero_lt_one⟩) (h 0 rfl)
  | @type k s as hs _ =>
    rcases as.eq_nil_or_concat with rfl | ⟨as, a, rfl⟩
    · obtain rfl : s = 0 := by omega
      rfl
    · simp [Tree.apps] at e
  | pi => cases e
  | const => cases e
  | step h _ => subst e; cases h

omit R B in
theorem close_self {B : Block} {n : Name} {ix : Tele} {Cs : List LeanRules.Ctor} {p e : Bool} {ls : List Level} {A : Term}
    (h : B.fams = [{ name := n, indices := ix, ctors := Cs, hasProj := p, hasEta := e }]) (g : (B.close 0 A).EqUpToLevels (.const n ls)) : A = .var 0 ∨ ∃ ls', A = .const n ls' := by
  cases A with
  | var i =>
    simp only [Block.close, Term.subst, h, List.length_singleton, Nat.not_lt_zero, ite_false, Nat.sub_zero] at g
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      split at g
      · rw [if_neg (by omega)] at g; exact g.elim
      · exact g.elim
  | const m ls' => exact .inr ⟨ls', by rw [show m = n from g.1]⟩
  | _ => exact g.elim

theorem fixed_nat (h : r = natRaw Φ.version) (hc : Φ.home `Nat = c) : ∃ l, blockOf Φ r S F = OwnTheory.natBlock l := by
  subst h
  generalize Φ.version = v at *
  have ec : (natRaw v).ctorsOf (natRaw v).types.head!.name = (natRaw v).ctors := by simp [RawBlock.ctorsOf, natRaw, List.head!]
  have ⟨h1, h2⟩ := flag_values (Φ := Φ) (r := natRaw v) (S := S) (F := F) (s := 0) (t := (natRaw v).types.head!) (i := false) (k := false) (p := false) (e := false) (l := true) rfl
    (fun _ => iff_of_false (fun h => by have := h.1; rw [own_ctors R (s := 0) (t := (natRaw v).types.head!) rfl, ec] at this; cases this) nofun) (.inl rfl)
  obtain ⟨ix, Cs, e, h2, h3, h4, h5, h6⟩ := single R B (t := (natRaw v).types.head!) rfl rfl h1 h2 (lg := true) rfl (g := _) (l := .succ .zero) rfl
  have h3 : 0 = S.params.length := h3
  obtain rfl : ix = [] := List.eq_nil_of_length_eq_zero h4
  rw [ec] at h5 h6
  rw [e] at h6 ⊢
  clear e B
  rw [List.eq_nil_of_length_eq_zero h3.symm] at h6 ⊢
  match Cs, h5 with
  | [⟨n0, F0, i0⟩, ⟨n1, F1, i1⟩], _ =>
    obtain ⟨e0, l0, t0, -⟩ := h6 0 _ _ rfl rfl
    obtain ⟨e1, l1, t1, g1⟩ := h6 1 _ _ rfl rfl
    obtain rfl : F0 = [] := List.eq_nil_of_length_eq_zero l0
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 l1
    have t0 : (apps (.const `Nat _) i0).EqUpToLevels (.const `Nat _) := t0
    obtain ⟨t1, t2⟩ := t1
    have t2 : (apps (.const `Nat _) i1).EqUpToLevels (.const `Nat _) := t2
    have n0 := TE.nargs_eqv t0
    have n1 := TE.nargs_eqv t2
    rw [TE.nargs_apps] at n0 n1
    simp only [TE.nargs] at n0 n1
    obtain rfl : i0 = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : i1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨A, ψ, a1, a2, a3, a4⟩ := g1 0 f rfl
    obtain ⟨ty, lv, rc⟩ := f
    cases (e0 : _ = `Nat.zero)
    cases (e1 : _ = `Nat.succ)
    rcases close_self rfl t1 with h | ⟨ls, h⟩
    · cases (h : ty = _)
      cases tm_var (a1.symm : tm _ A = _)
      cases (a4.trans (recur_self a3) : rc = _)
      refine ⟨fun _ => lv, ?_⟩
      simp [OwnTheory.natBlock, natRaw, List.head!, Port.lv, RawBlock.params]
    · cases (h : ty = _)
      refine absurd ?_ a2
      match A, a1 with
      | .const _ _, a1 => cases a1; exact hc.symm
end

end Soulgem.Conn
