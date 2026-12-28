module

public import Soulgem.Rules.Tr
public import Soulgem.Judge.Facts
public import Soulgem.Rules.ThreeAxioms
public import Soulgem.Theory.Gate.Fixed

/-! What an environment of the rules has of the declarations of a file, within the heights of its constants. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level eqBlock)
open LeanRules.Term Inj OwnTheory

/-- A closed tree with the level names `ps` as a term of the rules. -/
def named (ps : List Name) (t : Tree) : Term := tr ps.length (fun u => .param (ps.idxOf u)) (fun _ => .var 0) 0 t

/-- `t` is the term that `s` stands for, within the height `k` and two universes. -/
def Reads (H : Lean.Name → Nat) (V : LeanRules.Env) (k : Nat) (ps : List Name) (s : Tree) (t : Term) : Prop :=
  ∃ T, J (TE.sg H (k + 2) V) ps.length [] (named ps s) t T

/-- The rule `u` of the recursor `R` is the equation of a constructor of `B`. -/
def RuleReads (H : Lean.Name → Nat) (V : LeanRules.Env) (B : LeanRules.Block) (R : Recursor) (u : Rule) : Prop :=
  ∃ (q j : Nat) (f : LeanRules.Family) (c : LeanRules.Ctor) (e : LeanRules.Eqn), B.allCtors[q]? = some (j, f, c) ∧ B.iotaEqns[q]? = some e ∧ B.recName j = R.name ∧ c.name = u.ctor ∧
    R.params.length = B.recUnivs ∧ R.nparams + R.nmotives + R.nminors = B.recPrefix.length ∧ R.nindices = f.indices.length ∧
    u.nfields = c.fields.length ∧ Reads H V (H (blockKey B)) R.params u.rhs e.rhs

/-- `o`: the rules are the older ones. -/
structure BlockReads (o : Bool) (H : Lean.Name → Nat) (V : LeanRules.Env) (b : RawBlock) (B : LeanRules.Block) : Prop where
  nparams : B.params.length = b.nparams
  type : ∀ t ∈ b.types, ∃ f ∈ B.own, f.name = t.name ∧ (t.flags.projects → (b.ctorsOf t.name).length = 1 → f.indices = [] → f.hasProj ∨ o = true ∧ B.level.AlwaysProp ∧ ¬ t.Big b ∧ f.ctors.length = 1) ∧ (t.HasEta b → f.hasEta) ∧
    (t.KLike b → ∀ v, B.level.eval v = 0)
  ctor : ∀ k ∈ b.ctors, ∃ f ∈ B.own, f.name = k.induct ∧ ∃ c ∈ f.ctors, c.name = k.name ∧ c.fields.length = k.nfields
  rule : ∀ R ∈ b.recs, ∀ u ∈ R.rules, RuleReads H V B R u

/-- The environment `V` at the heights `H` has declarations of the file `Φ`, each with all that it uses. -/
structure FileOf (Φ : Table) (H : Lean.Name → Nat) (V : LeanRules.Env) : Prop where
  height : ∀ {a b}, Φ.home a = Φ.home b → H a = H b
  const : ∀ k ∈ V.consts, ∃ ps A, Φ.typeOf k.name = some (ps, A) ∧ k.univs = ps.length ∧ Reads H V (H k.name) ps A k.type
  whole : ∀ k ∈ V.consts, ∀ a, Φ.home a = Φ.home k.name → (Φ.typeOf a).isSome → ∃ k' ∈ V.consts, k'.name = a
  uses : ∀ k ∈ V.consts, ∀ d, Φ.decl (Φ.home k.name) = some d → ∀ c ∈ d.consts Φ, ∃ k' ∈ V.consts, Φ.home k'.name = c ∧ H k'.name ≤ H k.name
  defs : ∀ k ∈ V.consts, ∀ ps A v, Φ.decl k.name = some (.def ps A v) → ∃ T, .def k.name ps.length T (named ps v) ∈ V
  blocks : ∀ k ∈ V.consts, ∀ b, Φ.decl (Φ.home k.name) = some (.block b) → ∃ B, .induct B ∈ V ∧ BlockReads Φ.version.legacy H V b B ∧ (Φ.version.legacy = true → B.level.AlwaysProp → .proofProjs B ∈ V)
  records : ∀ k ∈ V.consts, ∀ b, Φ.decl (Φ.home k.name) = some (.block b) → b.LevelsOK ∧ RecordOK b
  quot : ∀ k ∈ V.consts, Φ.decl (Φ.home k.name) = some .quot → .quot Φ.version.legacy ∈ V
  axioms : ∀ c n A, .axiom c n A ∈ V → ∃ ps A', Φ.decl c = some (.axiom ps A') ∧ n = ps.length ∧ A = named ps A'
  eq : ∀ k ∈ V.consts, Φ.home k.name = `Eq → Φ.decl `Eq = Φ.fixed `Eq → .induct eqBlock ∈ V
  iff : ∀ k ∈ V.consts, Φ.home k.name = `Iff → Φ.decl `Iff = Φ.fixed `Iff → Declares V iffBlock
  nonempty : ∀ k ∈ V.consts, Φ.home k.name = `Nonempty → Φ.decl `Nonempty = Φ.fixed `Nonempty → Declares V nonemptyBlock

/-! ### Levels and closed trees -/

section
variable {ps : List Name} {us : List RawLevel} {lv : Lean.Name → Level}

theorem lev_subst (hl : us.length = ps.length) : ∀ {l : RawLevel}, (lev (fun u => .param (ps.idxOf u)) l).Scoped ps.length →
    lev lv (l.subst ps us) = (lev (fun u => .param (ps.idxOf u)) l).inst (us.map (lev lv))
  | .zero, _ => rfl
  | .succ _, h => congrArg Level.succ (lev_subst hl h)
  | .max _ _, h => by simp only [RawLevel.subst, lev, Level.inst, lev_subst hl h.1, lev_subst hl h.2]
  | .imax _ _, h => by simp only [RawLevel.subst, lev, Level.inst, lev_subst hl h.1, lev_subst hl h.2]
  | .param u, h => by
    have h : ps.idxOf u < us.length := hl.symm ▸ h
    simp [RawLevel.subst, lev, Level.inst, List.getD, h]

/-- A closed tree at levels, in a world. -/
theorem tr_instL (hl : us.length = ps.length) {n : Nat} {v v' : Nat × Tree → Term} : ∀ {t : Tree} {d : Nat}, t.atoms = ∅ →
    LScoped ps.length (tr ps.length (fun u => .param (ps.idxOf u)) v' d t) →
    tr n lv v d (t.instL ps us) = (tr ps.length (fun u => .param (ps.idxOf u)) v' d t).instL (us.map (lev lv)) := by
  intro t
  induction t with
  | atom k A => intro d h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar i =>
    intro d _ h
    simp only [tr] at h
    split at h
    · next hi => simp only [Tree.instL, tr, ite_eq_left hi, Term.instL]
    · exact absurd (show ps.length < ps.length from h) (Nat.lt_irrefl _)
  | sort l => exact fun _ h => congrArg Term.sort (lev_subst hl h)
  | const c ls =>
    intro d _ h
    simp only [Tree.instL, tr, Term.instL, List.map_map]
    exact congrArg _ (List.map_congr_left fun l hm => lev_subst hl (h _ (List.mem_map_of_mem hm)))
  | app a b i1 i2 | lam a b i1 i2 | pi a b i1 i2 =>
    intro d h h'
    have h := Set.union_empty_iff.1 h
    simp only [Tree.instL, tr, Term.instL, i1 h.1 h'.1, i2 h.2 h'.2]
  | letE a b c i1 i2 i3 =>
    intro d h h'
    have h := Set.union_empty_iff.1 h; have h1 := Set.union_empty_iff.1 h.1
    simp only [Tree.instL, tr, Term.instL, i1 h1.1 h'.1, i2 h1.2 h'.2.1, i3 h.2 h'.2.2]
  | proj S i e i1 => intro d h h'; simp only [Tree.instL, tr, Term.instL, i1 h h'.2]
  | lit => exact fun _ _ => rfl
end

/-! ### At levels that fit -/

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env} {M k n : Nat} {Γ : LeanRules.Ctx} {Con : TyD → Prop} (R : TE.Ready (TE.sg H M V) Con)
  (R' : TE.Ready (TE.sg H (k + 2) V) Con) {ps : List Name} {us : List RawLevel} {lv : Lean.Name → Level} {v : Nat × Tree → Term} {s : Tree} {t : Term}
include R R'

/-- What stands for a closed term stands for it at all levels that fit. -/
theorem Reads.at_ (h : Reads H V k ps s t) (hl : us.length = ps.length) (hs : ∀ u, (lv u).Scoped n) (hf : Fits (k + 2) M (us.map (lev lv))) :
    s.atoms = ∅ ∧ ∃ T, J (TE.sg H M V) n Γ (tr n lv v 0 (s.instL ps us)) (t.instL (us.map (lev lv))) T := by
  obtain ⟨T, h⟩ := h
  have h0 := h.regular R'.cl (Γ := []) trivial
  have a : s.atoms = ∅ := tr_below (h.free R'.cl).1
  refine ⟨a, T.instL (us.map (lev lv)), ?_⟩
  rw [tr_instL hl a h.levels.1]
  have hs : ∀ l ∈ us.map (lev lv), l.Scoped n := fun l hl => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact lev_scoped hs _
  have h : J ((TE.sg H M V).at (k + 2)) ps.length [] (named ps s) t T := h
  exact (J.lv (n := n) R.cl R.typed.sig.lev ((List.length_map _).trans hl) hs hs .rfl hf (Γ := []) trivial h).anywhere R.cl
end

end Soulgem.Rules
