import Soulgem.Statement.TwoReadings

/-! What `ReadsBlock` leaves open in the record of an inductive declaration: what the theorem `ReadsBlock.determined` does not give.
`same_files` (Soulgem/Statement/SameFiles.lean) says the same of two files. -/

namespace Soulgem

/-- The flags that a user of Lean may turn off. -/
def Flags.chosen : Flags → Flags
  | .v310 _ => .v310 false
  | .v320 _ k p e l => .v320 false k p e l

/-- What Lean is given of an inductive declaration. It computes the rest of the record. -/
def RawBlock.given (b : RawBlock) : List Name × Nat × List (Name × Tree × Flags × List (Name × Tree)) :=
  (b.params, b.nparams, b.types.map fun t => (t.name, t.type, t.flags.chosen, (b.ctorsOf t.name).map fun k => (k.name, k.type)))

namespace OneRecord

open Metalean Respell
open Short hiding Defeq

variable {ζ : Sigs} {E : Env ζ} {C : Scope ζ} {v : Version}

/-- Two recursors of one name agree but for their type, their rules and the numbers of motives, minor premises and indices. -/
structure SameHead (v : Version) (R₁ R₂ : Recursor) : Prop where
  fields : { R₁ with params := [], type := .sort .zero, nindices := 0, nmotives := 0, nminors := 0, rules := [], k := false } =
    { R₂ with params := [], type := .sort .zero, nindices := 0, nmotives := 0, nminors := 0, rules := [], k := false }
  rights : v = .v320 → R₁.params.length = R₂.params.length ∧ R₁.k = R₂.k

/-- They also agree in these numbers, and their types and the right sides of their rules are equal in the environment `E`. The
records name the constants by `C₁` and `C₂`. -/
structure SameRec (v : Version) (E : Env ζ) (C₁ C₂ : Scope ζ) (R₁ R₂ : Recursor) : Prop where
  numbers : R₁.nindices = R₂.nindices ∧ R₁.nmotives = R₂.nmotives ∧ R₁.nminors = R₂.nminors
  nrules : v = .v320 → R₁.rules.length = R₂.rules.length
  type : R₁.params.length = R₂.params.length → ∃ A₁ A₂ : Expr ζ R₁.params.length 0,
    read C₁ R₁.params ([]) R₁.type = some A₁ ∧ read C₂ R₂.params ([]) R₂.type = some A₂ ∧ E[.nil] ⊢ A₁ ≡ A₂ typ
  rules : R₁.params.length = R₂.params.length → ∀ (i : Nat) r₁ r₂, R₁.rules[i]? = some r₁ → R₂.rules[i]? = some r₂ →
    { r₁ with rhs := .sort .zero } = { r₂ with rhs := .sort .zero } ∧ ∃ a₁ a₂ T : Expr ζ R₁.params.length 0,
      read C₁ R₁.params ([]) r₁.rhs = some a₁ ∧ read C₂ R₂.params ([]) r₂.rhs = some a₂ ∧ E[.nil] ⊢ a₁ ≡ a₂ : T

/-- No container has two places in the block. Lean lists one twice if two occurrences are written differently and
`read` gives the same term for both, as in `mk (p : (x : Nat) × T) (q : (y : Nat) × T)`, where the names of the binders are not read. -/
def Once {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  ∀ g h, (⟨_, I.inst g⟩ : Σ κ, IndArgs ζ ι.nlevels (ι.nparams + ι.nsorts) κ) = ⟨_, I.inst h⟩ → g = h

/-- What two records with the same given part share, if `x₁` and `x₂` are their blocks. If no container has two places in them,
nothing of a recursor is open but its spelling and the rights in format 3.1.0 (`recursors`). -/
structure SameBlock (v : Version) (E : Env ζ) (C : Scope ζ) (b₁ b₂ : RawBlock) (x₁ x₂ : Σ ι, Inductive ζ ι) : Prop where
  types : b₁.types.map (fun t => { t with nnested := 0, flags := t.flags.chosen }) =
    b₂.types.map fun t => { t with nnested := 0, flags := t.flags.chosen }
  ctors : b₁.ctors = b₂.ctors
  /-- `isReflexive` of format 3.1.0 is free, and `isImpredicative` is free for a proposition whose fields are all proofs. -/
  flags : ∀ (s : Nat) t₁ t₂, b₁.types[s]? = some t₁ → b₂.types[s]? = some t₂ → t₁.flags ≠ t₂.flags → v = .v310 ∨
    x₁.2.level = .zero ∧ (ProofFields E x₁.2 ∨ ProofFields E x₂.2) ∧ ∃ i k e, t₁.flags = .v320 i k false e false
  /-- The blocks differ at most in the containers of the recursors, in how the form of a field is stated, and in the spelling of
  the indices. -/
  blocks : ∃ (ind : (s : Fin x₁.1.nsorts) → Ctx ζ x₁.1.nlevels x₁.1.nparams (x₁.1.nparams + x₁.1.nindices s))
    (m : Nat) (insts : Fin m → IndSig) (inst : _) (forms : _), x₂ =
    ⟨.mk x₁.1.nlevels x₁.1.nparams x₁.1.types x₁.1.eta x₁.1.proj x₁.1.elim insts, ⟨x₁.2.params, { x₁.2.types with indices := ind }, inst, forms⟩⟩ ∧
      ∀ s, TeleEq E x₁.2.params (x₁.2.indices s) (ind s)
  names : b₁.nnested = b₂.nnested → ∀ n, n ∈ b₁.recs.map (·.name) ↔ n ∈ b₂.recs.map (·.name)
  recs : ∀ R₁ ∈ b₁.recs, ∀ R₂ ∈ b₂.recs, R₁.name = R₂.name → SameHead v R₁ R₂
  recursors : Once x₁.2 → Once x₂.2 → b₁.nnested = b₂.nnested ∧ ∃ I₂, x₂ = ⟨x₁.1, I₂⟩ ∧
    let E₁ := E.snoc (.inductive x₁.2)
    let E₂ := E.snoc (.inductive I₂)
    (∀ {ℓ n : Nat} {Γ : Ctx _ ℓ 0 n} {a b t}, E₁[Γ] ⊢ ok → (E₁[Γ] ⊢ a ≡ b : t ↔ E₂[Γ] ⊢ a ≡ b : t)) ∧
    ∀ R₁ ∈ b₁.recs, ∀ R₂ ∈ b₂.recs, R₁.name = R₂.name →
      SameRec v E₁ (C.snoc (blockScope E₁ .here b₁)) (C.snoc (blockScope E₂ .here b₂)) R₁ R₂

theorem sort_pi (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {l : Level ℓ} {A B}
    (h : E[Γ] ⊢ .sort l ≡ .forallE A B typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  have e' : value E Γ (.sort l) = pack (.sort l) := eval_eq E Γ (.sort l) _ _
  rw [e'] at e
  simp [value, eval_pi, Metalean.pi] at e

theorem ctx_split {ℓ n m : Nat} : ∀ {m' : Nat}, n ≤ m → m ≤ m' → ∀ Δ : Ctx ζ ℓ n m',
    ∃ (Δ₁ : Ctx ζ ℓ n m) (Δ₂ : Ctx ζ ℓ m m'), Δ = Δ₁ ++ Δ₂ := by
  intro m' h1 h2 Δ
  induction Δ with
  | nil => obtain rfl : m = n := by omega
           exact ⟨.nil, .nil, rfl⟩
  | @snoc m' Δ A ih =>
    by_cases h : m = m' + 1
    · subst h; exact ⟨Δ.snoc A, .nil, rfl⟩
    · obtain ⟨Δ₁, Δ₂, rfl⟩ := ih (by omega)
      exact ⟨Δ₁, Δ₂.snoc A, rfl⟩

theorem pi_forallE {ℓ m : Nat} : ∀ {m' : Nat}, m < m' → ∀ (Δ : Ctx ζ ℓ m m') X, ∃ A B, Δ.pi X = .forallE A B := by
  intro m' h Δ
  induction Δ with
  | nil => omega
  | @snoc m' Δ A ih =>
    intro X
    by_cases h' : m = m'
    · subst h'
      cases Δ with
      | nil => exact ⟨A, X, rfl⟩
      | snoc Δ B => exact absurd (Tele.le Δ) (by omega)
    · exact ih (by have := Tele.le Δ; omega) (.forallE A X)

theorem pi_append {ℓ n m : Nat} : ∀ {m' : Nat} (Δ₁ : Ctx ζ ℓ n m) (Δ₂ : Ctx ζ ℓ m m') X, (Δ₁ ++ Δ₂).pi X = Δ₁.pi (Δ₂.pi X) := by
  intro m' Δ₁ Δ₂
  induction Δ₂ with
  | nil => intro X; rfl
  | snoc Δ₂ A ih => intro X; exact ih _

theorem pi_length_le (hE : EnvWF E) {ℓ n m m' : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {Δ' : Ctx ζ ℓ n m'} {l l' : Level ℓ}
    (hok : E[Γ ++ Δ] ⊢ ok) (h : E[Γ] ⊢ Δ.pi (.sort l) ≡ Δ'.pi (.sort l') typ) : m' ≤ m := by
  by_contra hlt
  obtain ⟨Δ₁, Δ₂, rfl⟩ := ctx_split (Tele.le Δ) (by omega : m ≤ m') Δ'
  rw [pi_append] at h
  obtain ⟨A, B, e⟩ := pi_forallE (by omega : m < m') Δ₂ (.sort l')
  rw [e] at h
  exact sort_pi hE hok (TypeEq.pi_result hE hok h)

theorem cut_unique {c c' : Name} {ls ls'} : ∀ {a a' : Nat} {t g g' : Tree} {as as'},
    t.cut a = some (g, Tree.apps (.const c ls) as) → t.cut a' = some (g', Tree.apps (.const c' ls') as') → a = a' := by
  have no {A b : Tree} {c ls as} (h : Tree.pi A b = Tree.apps (.const c ls) as) : False := by
    rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
    · cases h
    · rw [List.concat_eq_append, Tree.apps, List.foldl_append] at h; cases h
  intro a
  induction a with
  | zero =>
    intro a' t g g' as as' h h'
    cases a' with
    | zero => rfl
    | succ a' =>
      cases h
      cases ht : Tree.apps (.const c ls) as with
      | pi A b => exact (no ht.symm).elim
      | _ => rw [ht] at h'; cases h'
  | succ a ih =>
    intro a' t g g' as as' h h'
    cases t with
    | pi A b =>
      obtain ⟨⟨_, _⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      cases a' with
      | zero => exact (no (congrArg Prod.snd (Option.some.inj h'))).elim
      | succ a' =>
        obtain ⟨⟨_, _⟩, h1', h2'⟩ := Option.map_eq_some_iff.mp h'
        cases h2'
        rw [ih h1 h1']
    | _ => cases h

section
variable {b b₁ b₂ : RawBlock}

theorem type_own (h : b.filled = b) {t : IndType} (ht : t ∈ b.types) : t = { t with
    params := b.params, nparams := b.nparams, nnested := b.nnested, isUnsafe := false
    all := b.types.map (·.name), ctors := (b.ctorsOf t.name).map (·.name) } := by
  have h1 := List.map_inj_left.mp ((congrArg RawBlock.types h).trans (List.map_id _).symm) t ht
  have h2 := congrArg IndType.flags h1
  simp only [id] at h1 h2
  rw [h2] at h1
  exact h1.symm

theorem ctor_own (h : b.filled = b) {k : Ctor} (hk : k ∈ b.ctors) : k.params = b.params := by
  rw [← h] at hk
  obtain ⟨t, _, hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hk
  rfl

theorem rec_own (h : b.filled = b) {R : Recursor} (hR : R ∈ b.recs) : R = { R with
    params := b.recParams R, nparams := b.nparams, isUnsafe := false, k := b.isK.getD R.k, all := b.types.map (·.name) } := by
  have h1 := List.map_inj_left.mp ((congrArg RawBlock.recs h).trans (List.map_id _).symm) R hR
  have h2 := congrArg Recursor.rules h1
  simp only [id] at h1 h2
  rw [h2] at h1
  exact h1.symm

theorem rec_rules (h : b.filled = b) {R : Recursor} (hR : R ∈ b.recs) (hl : b.isLarge = some false) : R.rules = [] := by
  have h1 := congrArg Recursor.rules (List.map_inj_left.mp ((congrArg RawBlock.recs h).trans (List.map_id _).symm) R hR)
  simp only [hl, id] at h1
  exact h1.symm

variable (hg : b₁.given = b₂.given)
include hg

theorem given_params : b₁.params = b₂.params := congrArg (·.1) hg

theorem given_nparams : b₁.nparams = b₂.nparams := congrArg (·.2.1) hg

theorem given_at {s : Nat} {t₁} (h : b₁.types[s]? = some t₁) : ∃ t₂, b₂.types[s]? = some t₂ ∧ t₁.name = t₂.name ∧ t₁.type = t₂.type ∧
    t₁.flags.chosen = t₂.flags.chosen ∧
    (b₁.ctorsOf t₁.name).map (fun k => (k.name, k.type)) = (b₂.ctorsOf t₂.name).map fun k => (k.name, k.type) := by
  have h1 := congrArg (·[s]?) (congrArg (·.2.2) hg)
  simp only [RawBlock.given, List.getElem?_map, h, Option.map_some] at h1
  obtain ⟨t₂, h2, h3⟩ := Option.map_eq_some_iff.mp h1.symm
  simp only [Prod.mk.injEq] at h3
  exact ⟨t₂, h2, h3.1.symm, h3.2.1.symm, h3.2.2.1.symm, h3.2.2.2.symm⟩

theorem given_names : b₁.types.map (·.name) = b₂.types.map (·.name) := by
  have h1 := congrArg (List.map (·.1)) (congrArg (·.2.2) hg)
  simpa [RawBlock.given, Function.comp_def] using h1

theorem given_length : b₁.types.length = b₂.types.length := by simpa using congrArg List.length (given_names hg)

theorem given_flags : b₁.flags.map Flags.chosen = b₂.flags.map Flags.chosen := by
  have h1 := congrArg (fun l => (l.head?).map (·.2.2.1)) (congrArg (·.2.2) hg)
  simpa [RawBlock.given, RawBlock.flags, List.head?_map, Function.comp_def] using h1

end

theorem pair_at {l₁ l₂ : List Ctor} (h : l₁.map (fun k => (k.name, k.type)) = l₂.map fun k => (k.name, k.type)) {c : Nat} {k₁ k₂}
    (h1 : l₁[c]? = some k₁) (h2 : l₂[c]? = some k₂) : k₁.name = k₂.name ∧ k₁.type = k₂.type := by
  have h3 := congrArg (·[c]?) h
  simpa [h1, h2] using h3

theorem ctors_eq {b₁ b₂ : RawBlock} (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂) (hg : b₁.given = b₂.given)
    (hn : ∀ (s : Nat) t₁ t₂, b₁.types[s]? = some t₁ → b₂.types[s]? = some t₂ → ∀ (c : Nat) k₁ k₂, (b₁.ctorsOf t₁.name)[c]? = some k₁ →
      (b₂.ctorsOf t₂.name)[c]? = some k₂ → k₁.nfields = k₂.nfields) : b₁.ctors = b₂.ctors := by
  have hp := given_params hg
  have hnp := given_nparams hg
  rw [← f₁, ← f₂]
  simp only [RawBlock.filled, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem? fun s => ?_)
  rw [List.getElem?_map, List.getElem?_map]
  cases h1 : b₁.types[s]? with
  | none =>
    have h2 : b₂.types[s]? = none := by
      rw [List.getElem?_eq_none_iff] at h1 ⊢
      rw [← given_length hg]; exact h1
    rw [h2]; rfl
  | some t₁ =>
    obtain ⟨t₂, h2, h3, _, _, h4⟩ := given_at hg h1
    rw [h2]
    refine congrArg some (List.ext_getElem? fun c => ?_)
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
    cases h5 : (b₁.ctorsOf t₁.name)[c]? with
    | none =>
      have h6 : (b₂.ctorsOf t₂.name)[c]? = none := by
        rw [List.getElem?_eq_none_iff] at h5 ⊢
        have h6 := congrArg List.length h4
        rw [List.length_map, List.length_map] at h6
        rw [← h6]; exact h5
      rw [h6]; rfl
    | some k₁ =>
      have h6 := congrArg (·[c]?) h4
      simp only [List.getElem?_map, h5, Option.map_some] at h6
      obtain ⟨k₂, h7, h8⟩ := Option.map_eq_some_iff.mp h6.symm
      simp only [Prod.mk.injEq] at h8
      rw [h7]
      simp only [Option.map_some, h8.1, h8.2, hp, hnp, h3, hn s t₁ t₂ h1 h2 c k₁ k₂ h5 h7]

theorem recursive_iff {b₁ b₂ : RawBlock} (hg : b₁.given = b₂.given) (hc : b₁.ctors = b₂.ctors) : b₁.recursive ↔ b₂.recursive := by
  have key (b : RawBlock) : b.recursive ↔ ∃ k ∈ b.ctors, ∃ x, k.type.cut (b.nparams + k.nfields) = some x ∧
      ∃ n ∈ b.types.map (·.name), n ∈ x.1.names := by
    unfold RawBlock.recursive
    simp only [List.mem_map, exists_exists_and_eq_and]
  rw [key, key, hc, given_nparams hg, given_names hg]

theorem ReadsBlock.agree (hE : EnvWF E) {b₁ b₂ : RawBlock} {ι ι' : IndSig} {I : Inductive ζ ι} {I' : Inductive ζ ι'}
    (h : ReadsBlock @Metalean.Defeq v E C b₁ ⟨ι, I⟩) (h' : ReadsBlock @Metalean.Defeq v E C b₂ ⟨ι', I'⟩)
    (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂) (hne : b₁.types ≠ []) (hg : b₁.given = b₂.given) :
    b₁.ctors = b₂.ctors ∧ ∃ (ind : (s : Fin ι.nsorts) → Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)) (m : Nat)
      (insts : Fin m → IndSig) (inst : _) (forms : _), (⟨ι', I'⟩ : Σ ι, Inductive ζ ι) =
      ⟨.mk ι.nlevels ι.nparams ι.types ι.eta ι.proj ι.elim insts, ⟨I.params, { I.types with indices := ind }, inst, forms⟩⟩ ∧
      ∀ s, TeleEq E I.params (I.indices s) (ind s) := by
  have hw : InductiveWF E I := h.wf
  have hw' : InductiveWF E I' := h'.wf
  obtain ⟨nl, np, ⟨ns, ni, nc, nf⟩, eta, proj, elim, insts⟩ := ι
  obtain ⟨nl', np', ⟨ns', ni', nc', nf'⟩, eta', proj', elim', insts'⟩ := ι'
  have hp := given_params hg
  obtain rfl : nl = nl' := h.levels.symm.trans ((congrArg List.length hp).trans h'.levels)
  obtain rfl : np = np' := h.nparams.symm.trans ((given_nparams hg).trans h'.nparams)
  obtain rfl : ns = ns' := h.ntypes.symm.trans ((given_length hg).trans h'.ntypes)
  have ty (s : Fin ns) : ∃ t₁ t₂, b₁.types[s.val]? = some t₁ ∧ b₂.types[s.val]? = some t₂ ∧ t₁.name = t₂.name ∧ t₁.type = t₂.type ∧
      t₁.params = b₁.params ∧ t₂.params = b₁.params ∧ t₁.flags.chosen = t₂.flags.chosen ∧
      (b₁.ctorsOf t₁.name).map (fun k => (k.name, k.type)) = (b₂.ctorsOf t₂.name).map fun k => (k.name, k.type) := by
    have hs : s.val < b₁.types.length := by have := h.ntypes; have := s.isLt; simp_all
    have h1 := List.getElem?_eq_getElem hs
    obtain ⟨t₂, h2, h3, h4, h5, h6⟩ := given_at hg h1
    exact ⟨_, t₂, h1, h2, h3, h4, congrArg (·.toConst.params) (type_own f₁ (List.mem_of_getElem? h1)),
      (congrArg (·.toConst.params) (type_own f₂ (List.mem_of_getElem? h2))).trans hp.symm, h5, h6⟩
  obtain ⟨P, ⟨ind, lv, flv, fty, tgt⟩, inst, forms⟩ := I
  obtain ⟨P', ⟨ind', lv', flv', fty', tgt'⟩, inst', forms'⟩ := I'
  have hns : 0 < ns := by
    have h1 := List.length_pos_iff.mpr hne
    rw [h.ntypes] at h1; exact h1
  obtain rfl : P = P' := by
    obtain ⟨t₁, t₂, h1, h2, _, h3, h4, h5, _⟩ := ty ⟨0, hns⟩
    obtain ⟨f, r, h6, h7⟩ := h.params t₁ h1
    obtain ⟨f', r', h6', h7'⟩ := h'.params t₂ h2
    rw [h3] at h6; rw [h6] at h6'; cases h6'
    rw [h4] at h7; rw [h5] at h7'; rw [h7] at h7'
    exact (pi_inj (Option.some.inj h7')).1
  have key (s : Fin ns) : E[P] ⊢ (ind s).pi (.sort lv) ≡ (ind' s).pi (.sort lv') typ := by
    obtain ⟨t₁, t₂, h1, h2, _, h3, h4, h5, _⟩ := ty s
    obtain ⟨f, r, A, h6, h7, h8⟩ := (h.types s t₁ h1).1.type
    obtain ⟨f', r', A', h6', h7', h8'⟩ := (h'.types s t₂ h2).1.type
    rw [h3] at h6; rw [h6] at h6'; cases h6'
    rw [h4] at h7; rw [h5] at h7'; rw [h7] at h7'
    obtain rfl := Option.some.inj h7'
    exact TypeEq.trans (TypeEq.symm h8) h8'
  have ok₁ (s : Fin ns) : E[P ++ ind s] ⊢ ok := (hw.indicesTele s).appendCtxWF hw.paramTele.ctxWF
  have ok₂ (s : Fin ns) : E[P ++ ind' s] ⊢ ok := (hw'.indicesTele s).appendCtxWF hw'.paramTele.ctxWF
  obtain rfl : ni = ni' := funext fun s => by
    have h1 : np + ni' s ≤ np + ni s := pi_length_le hE (ok₁ s) (key s)
    have h2 : np + ni s ≤ np + ni' s := pi_length_le hE (ok₂ s) (key s).symm
    omega
  obtain rfl : nc = nc' := funext fun s => by
    obtain ⟨t₁, t₂, h1, h2, _, _, _, _, _, h3⟩ := ty s
    have h4 : (b₁.ctorsOf t₁.name).length = nc s := (h.types s t₁ h1).1.nctors
    have h5 : (b₂.ctorsOf t₂.name).length = nc' s := (h'.types s t₂ h2).1.nctors
    rw [← h4, ← h5]
    simpa using congrArg List.length h3
  have ct (s : Fin ns) (c : Fin (nc s)) : ∃ t₁ t₂ k₁ k₂, b₁.types[s.val]? = some t₁ ∧ b₂.types[s.val]? = some t₂ ∧ t₁.name = t₂.name ∧
      (b₁.ctorsOf t₁.name)[c.val]? = some k₁ ∧ (b₂.ctorsOf t₂.name)[c.val]? = some k₂ ∧ k₁.type = k₂.type ∧
      k₁.params = b₁.params ∧ k₂.params = b₁.params := by
    obtain ⟨t₁, t₂, h1, h2, h0, _, _, _, _, h3⟩ := ty s
    have h4 : (b₁.ctorsOf t₁.name).length = nc s := (h.types s t₁ h1).1.nctors
    have h5 : (b₂.ctorsOf t₂.name).length = nc s := (h'.types s t₂ h2).1.nctors
    have h6 := List.getElem?_eq_getElem (by rw [h4]; exact c.isLt : c.val < _)
    have h7 := List.getElem?_eq_getElem (by rw [h5]; exact c.isLt : c.val < _)
    exact ⟨t₁, t₂, _, _, h1, h2, h0, h6, h7, (pair_at h3 h6 h7).2,
      ctor_own f₁ (List.mem_filter.mp (List.mem_of_getElem? h6)).1,
      (ctor_own f₂ (List.mem_filter.mp (List.mem_of_getElem? h7)).1).trans hp.symm⟩
  obtain rfl : nf = nf' := funext fun s => funext fun c => by
    obtain ⟨t₁, t₂, k₁, k₂, h1, h2, _, h3, h4, h5, _⟩ := ct s c
    obtain ⟨g, as, h6⟩ := ((h.types s t₁ h1).2 c k₁ h3).result
    obtain ⟨g', as', h6'⟩ := ((h'.types s t₂ h2).2 c k₂ h4).result
    rw [h5] at h6
    have h7 : np + nf s c = np + nf' s c := cut_unique h6 h6'
    omega
  have hc : b₁.ctors = b₂.ctors := ctors_eq f₁ f₂ hg fun s t₁ t₂ h1 h2 c k₁ k₂ h3 h4 => by
    have hs : s < ns := by have := (List.getElem?_eq_some_iff.mp h1).1; have := h.ntypes; simp_all
    have h5 : (b₁.ctorsOf t₁.name).length = nc ⟨s, hs⟩ := (h.types ⟨s, hs⟩ t₁ h1).1.nctors
    have hc : c < nc ⟨s, hs⟩ := h5 ▸ (List.getElem?_eq_some_iff.mp h3).1
    exact ((h.types ⟨s, hs⟩ t₁ h1).2 ⟨c, hc⟩ k₁ h3).nfields.trans ((h'.types ⟨s, hs⟩ t₂ h2).2 ⟨c, hc⟩ k₂ h4).nfields.symm
  refine ⟨hc, ?_⟩
  have key (s : Fin ns) : lv = lv' ∧ E[P] ⊢ (ind s).pi (.sort lv) ≡ (ind' s).pi (.sort lv') typ :=
    ⟨(TypeEq.pi_result hE (ok₁ s) (key s)).sort_inj hE (ok₁ s), key s⟩
  obtain rfl : lv = lv' := (key ⟨0, hns⟩).1
  have hi := fun s => (key s).2
  have key (s : Fin ns) (c : Fin (nc s)) : fty s c = fty' s c ∧ tgt s c = tgt' s c := by
    obtain ⟨t₁, t₂, k₁, k₂, h1, h2, _, h3, h4, h5, h6, h7⟩ := ct s c
    obtain ⟨f, r, Θ, h8, _, h9⟩ := ((h.types s t₁ h1).2 c k₁ h3).type
    obtain ⟨f', r', Θ', h8', _, h9'⟩ := ((h'.types s t₂ h2).2 c k₂ h4).type
    rw [h5] at h8; rw [h8] at h8'; cases h8'
    rw [h6, given_names hg] at h9; rw [h7] at h9'; rw [h9] at h9'
    obtain ⟨e1, e2⟩ := pi_inj (Option.some.inj h9')
    exact ⟨ofEntries_inj e1, (apps_inj e2).2⟩
  obtain rfl : fty = fty' := funext fun s => funext fun c => (key s c).1
  obtain rfl : tgt = tgt' := funext fun s => funext fun c => (key s c).2
  obtain rfl : flv = flv' := funext fun s => funext fun c => funext fun f => by
    have hP := hw.paramTele.ctxWF
    have h1 := (hw.tele s c f.val f.isLt.le).appendCtxWF hw.ctxWF
    have hid := (((TeleEq.ofTypes fun s => TypeEq.defeq hE hP (hi s)).append (TeleWF.refl_eq (hw.tele s c f.val f.isLt.le))).append_id
      (SubstWF.id hP) (SubstWF.id hP)).1
    rw [← Tele.append_assoc, ← Tele.append_assoc] at hid
    have h2 := (hw'.fields s c f).substitution hid
    rw [Expr.subst_id, Expr.subst_id] at h2
    exact (Defeq.uniqTy hE h1 (hw.fields s c f) h2).sort_inj hE h1
  have rights (s : Fin ns) : eta s = eta' s ∧ proj s = proj' s ∧ elim = elim' := by
    obtain ⟨t₁, t₂, h1, h2, _, _, _, _, h3, _⟩ := ty s
    have e := (h.types s t₁ h1).1.flags
    have e' := (h'.types s t₂ h2).1.flags
    have hr : t₁.isRec = t₂.isRec := Bool.eq_iff_iff.mpr ((h.isRec t₁ (List.mem_of_getElem? h1)).trans
      ((recursive_iff hg hc).trans (h'.isRec t₂ (List.mem_of_getElem? h2)).symm))
    cases hf : t₁.flags <;> cases hf' : t₂.flags <;> rw [hf, hf'] at h3 <;>
      simp only [Flags.chosen, reduceCtorEq, Flags.v320.injEq] at h3 <;> simp only [FlagsOK, hf, hf'] at e e'
    · rw [hr] at e
      exact ⟨Bool.eq_iff_iff.mpr (e.1.trans e'.1.symm), Bool.eq_iff_iff.mpr (e.2.1.trans e'.2.1.symm), e.2.2.trans e'.2.2.symm⟩
    · exact ⟨e.1.trans (h3.2.2.2.1.trans e'.1.symm), e.2.1.trans (h3.2.2.1.trans e'.2.1.symm), e.2.2.1.trans (h3.2.2.2.2.trans e'.2.2.1.symm)⟩
  obtain rfl : eta = eta' := funext fun s => (rights s).1
  obtain rfl : proj = proj' := funext fun s => (rights s).2.1
  obtain rfl : elim = elim' := (rights ⟨0, hns⟩).2.2
  exact ⟨ind', _, insts', inst', forms', rfl, fun s => (tele_of_pi hE hw.paramTele.ctxWF (hi s)).1⟩

theorem isLarge_given {b₁ b₂ : RawBlock} (h : b₁.flags.map Flags.chosen = b₂.flags.map Flags.chosen) : b₁.isLarge = b₂.isLarge := by
  unfold RawBlock.isLarge
  rcases h1 : b₁.flags with _ | (_ | _) <;> rcases h2 : b₂.flags with _ | (_ | _) <;> simp_all [Flags.chosen]

theorem isK_given {b₁ b₂ : RawBlock} (h : b₁.flags.map Flags.chosen = b₂.flags.map Flags.chosen)
    (hl : b₁.types.length = b₂.types.length) : b₁.isK = b₂.isK := by
  unfold RawBlock.isK
  rcases h1 : b₁.flags with _ | (_ | _) <;> rcases h2 : b₂.flags with _ | (_ | _) <;> simp_all [Flags.chosen]

theorem recParams_length {b : RawBlock} {R : Recursor} {l : Bool} (h : b.isLarge = some l) :
    (b.recParams R).length = b.params.length + l.toNat := by
  unfold RawBlock.recParams
  rw [h]
  cases l <;> rfl

theorem const_ext {a b : Const} (h1 : a.name = b.name) (h2 : a.params = b.params) (h3 : a.type = b.type) : a = b := by
  cases a; cases b; simp_all

theorem rec_at {b : RawBlock} {ι : IndSig} {I : Inductive ζ ι} (h : ReadsBlock @Metalean.Defeq v E C b ⟨ι, I⟩) (hb : b.names.Nodup)
    (hr : (b.recs.map (·.name)).Nodup) {R : Recursor} (hR : R ∈ b.recs) {m : Nat} (hm : R.params.length = m) :
    let E' := E.snoc (.inductive I)
    let C' := C.snoc (blockScope E' .here b)
    ∃ (k : ι.Cls) (ls : Fin ι.nlevels → Level m) (u : Level m), recName b k = some R.name ∧ recLevels ι m = some (ls, u) ∧
      R.nmotives = ι.nmotives ∧ R.nminors = ι.nminors ∧ R.nindices = ι.ar k ∧
      (R.rules.length = (ι.sigOf k.1).nctors k.2 ∨ R.rules = [] ∧ m = ι.nlevels) ∧
      (∃ A : Expr _ m 0, read C' R.params ([]) R.type = some A ∧ E'[.nil] ⊢ Head.here.recTerm E' ls u k : A) ∧
      ∀ (i : Nat) r, R.rules[i]? = some r → ∃ (h : i < (ι.sigOf k.1).nctors k.2) (a T : Expr _ m 0), r.nfields = (ι.sigOf k.1).nfields k.2 ⟨i, h⟩ ∧
        C'.term r.ctor = some ⟨_, ((Head.here (ζ := ζ) (sig := .inductive ι)).grp E' k.1).ctorTerm E' k.2 ⟨i, h⟩⟩ ∧ read C' R.params ([]) r.rhs = some a ∧
        E'[.nil] ⊢ a ≡ Head.here.ruleTerm E' ls u k.1 k.2 ⟨i, h⟩ : T := by
  subst hm
  intro E' C'
  obtain ⟨k, ls, u, hk, H⟩ := h.typed.2 R hR
  have hm : R.toConst ∈ b.members := by
    simp only [RawBlock.members, List.mem_append, List.mem_map]
    exact .inr ⟨R, hR, rfl⟩
  obtain ⟨t, A, h1, h2, h3⟩ := h.typed.1 _ hm
  have h4 : C'.term R.name = some ⟨_, Head.here.recTerm E' ls u k⟩ := by
    have h5 : (blockScope E' .here b).term R.name = some ⟨_, Head.here.recTerm E' ls u k⟩ := by
      rw [blockScope_term hb hr, blockTerm_of hb (p := .recr k) hk, recr_term hr hR hk, H.levels]; rfl
    simp only [C', Scope.snoc, h5]; rfl
  have h1 : C'.term R.name = some ⟨R.params.length, t⟩ := h1
  rw [h4] at h1
  cases h1
  refine ⟨k, ls, u, hk, H.levels, H.nmotives, H.nminors, H.nindices, H.count, ⟨A, h2, h3⟩, fun i r hr => ?_⟩
  obtain ⟨hc, a, T, h5, h6, h7, h8⟩ := H.rules i r hr
  exact ⟨hc, a, T, h5, h6, h7, h8⟩

theorem same_head {b₁ b₂ : RawBlock} (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂)
    (hv : v = .v320 → b₁.isLarge.isSome ∧ b₁.isK.isSome) (hg : b₁.given = b₂.given) {R₁ R₂ : Recursor} (hR₁ : R₁ ∈ b₁.recs)
    (hR₂ : R₂ ∈ b₂.recs) (hn : R₁.name = R₂.name) : SameHead v R₁ R₂ := by
  have o₁ := rec_own f₁ hR₁
  have o₂ := rec_own f₂ hR₂
  have hfl := given_flags hg
  constructor
  · exact (Recursor.mk.injEq ..).mpr ⟨const_ext hn rfl rfl,
      (congrArg Recursor.all o₁).trans ((given_names hg).trans (congrArg Recursor.all o₂).symm),
      (congrArg Recursor.nparams o₁).trans ((given_nparams hg).trans (congrArg Recursor.nparams o₂).symm),
      rfl, rfl, rfl, rfl, rfl, (congrArg Recursor.isUnsafe o₁).trans (congrArg Recursor.isUnsafe o₂).symm⟩
  · intro hv'
    obtain ⟨c1, c2⟩ := hv hv'
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp c1
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp c2
    have hl' := (isLarge_given hfl).symm.trans hl
    have hj' := (isK_given hfl (given_length hg)).symm.trans hj
    have p₁ : R₁.params.length = b₁.params.length + l.toNat :=
      (congrArg (·.toConst.params.length) o₁).trans (recParams_length hl)
    have p₂ : R₂.params.length = b₁.params.length + l.toNat :=
      (congrArg (·.toConst.params.length) o₂).trans ((recParams_length hl').trans (by rw [given_params hg]))
    refine ⟨p₁.trans p₂.symm, ?_⟩
    have e₁ := congrArg Recursor.k o₁
    have e₂ := congrArg Recursor.k o₂
    simp only [hj, hj', Option.getD_some] at e₁ e₂
    exact e₁.trans e₂.symm

theorem rec_allowed (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)} {m : Nat} {ls : Fin ι.nlevels → Level m} {u : Level m}
    {k : ι.Cls} {A : Expr ζ m 0} (h : E[.nil] ⊢ η.recTerm E ls u k : A) : (E.get η).block.RecAllowed u := by
  have h0 := h
  rw [Head.recTerm] at h0
  obtain ⟨T, h1⟩ := Respell.lam_typed h0
  have hc : E[Tele.nil ++ η.recCtx E ls u k] ⊢ ok := lam_ok .nil h0
  exact (Defeq.recr_typed hE hc h1).1.allowed

theorem same_rec (hE : EnvWF E) {b₁ b₂ : RawBlock} {ι : IndSig} {I₁ I₂ : Inductive ζ ι}
    (hS : SameEnv (E.snoc (.inductive I₁)) (E.snoc (.inductive I₂))) (hC : Apart ζ.length C)
    (h₁ : ReadsBlock @Metalean.Defeq v E C b₁ ⟨ι, I₁⟩) (h₂ : ReadsBlock @Metalean.Defeq v E C b₂ ⟨ι, I₂⟩)
    (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂) (n₁ : b₁.names.Nodup) (n₂ : b₂.names.Nodup)
    (m₁ : (b₁.recs.map (·.name)).Nodup) (m₂ : (b₂.recs.map (·.name)).Nodup) (hv : v = .v320 → b₁.isLarge.isSome ∧ b₁.isK.isSome)
    (hg : b₁.given = b₂.given) {R₁ R₂ : Recursor} (hR₁ : R₁ ∈ b₁.recs) (hR₂ : R₂ ∈ b₂.recs) (hn : R₁.name = R₂.name) :
    SameRec v (E.snoc (.inductive I₁)) (C.snoc (blockScope (E.snoc (.inductive I₁)) .here b₁))
      (C.snoc (blockScope (E.snoc (.inductive I₂)) .here b₂)) R₁ R₂ := by
  have hE' : EnvWF (E.snoc (.inductive I₁)) := hE.snoc (.inductive h₁.wf)
  have old {J : Inductive ζ ι} {b : RawBlock} (hb : b.names.Nodup) (hr : (b.recs.map (·.name)).Nodup) {a : Name} {x}
      (h : (C.snoc (blockScope (E.snoc (.inductive J)) .here b)).term a = some x) {p} (ht : tag x.2 = some p) (hp : p.1 < ζ.length) :
      ∃ z, C.term a = some z ∧ tag z.2 = some p := by
    simp only [Scope.snoc] at h
    cases h1 : (blockScope (E.snoc (.inductive J)) .here b).term a with
    | some w =>
      rw [h1] at h
      cases h
      obtain ⟨i, h2⟩ := (New.block hb hr).at_ h1
      cases h2.symm.trans ht
      exact absurd hp (Nat.lt_irrefl _)
    | none =>
      rw [h1] at h
      obtain ⟨z, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨z, h2, (tag_map _ _).symm.trans ht⟩
  have hnn : b₁.nnested = b₂.nnested := by
    have a := h₁.nested; have b := h₂.nested; have c := given_length hg
    simp only at a b; omega
  have cls {k₁ k₂ : ι.Cls} (a : recName b₁ k₁ = some R₁.name) (b : recName b₂ k₂ = some R₂.name) : k₁ = k₂ := by
    have b' : recName b₁ k₂ = some R₁.name := by rw [recName, given_names hg, hnn, hn]; exact b
    have h := Part.name_inj n₁ (p := .recr k₁) (q := .recr k₂) a b'
    cases h; rfl
  have o₁ := rec_own f₁ hR₁
  have o₂ := rec_own f₂ hR₂
  have hfl := given_flags hg
  have back {m : Nat} {a b t : Expr _ m 0} (h : (E.snoc (.inductive I₂))[.nil] ⊢ a ≡ b : t) : (E.snoc (.inductive I₁))[.nil] ⊢ a ≡ b : t :=
    respell hE' hS (.of_long h) .nil
  constructor
  · obtain ⟨k₁, _, _, a1, _, a2, a3, a4, _⟩ := rec_at h₁ n₁ m₁ hR₁ rfl
    obtain ⟨k₂, _, _, b1, _, b2, b3, b4, _⟩ := rec_at h₂ n₂ m₂ hR₂ rfl
    obtain rfl := cls a1 b1
    exact ⟨a4.trans b4.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  · intro hv'
    obtain ⟨c1, _⟩ := hv hv'
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp c1
    have hl' := (isLarge_given hfl).symm.trans hl
    have p₁ : R₁.params.length = b₁.params.length + l.toNat :=
      (congrArg (·.toConst.params.length) o₁).trans (recParams_length hl)
    have p₂ : R₂.params.length = b₁.params.length + l.toNat :=
      (congrArg (·.toConst.params.length) o₂).trans ((recParams_length hl').trans (by rw [given_params hg]))
    cases l with
    | false => rw [rec_rules f₁ hR₁ hl, rec_rules f₂ hR₂ hl']
    | true =>
      have hnl := h₁.levels
      simp only [Bool.toNat_true] at p₁ p₂ hnl
      obtain ⟨k₁, _, _, a1, _, _, _, _, a2, _⟩ := rec_at h₁ n₁ m₁ hR₁ p₁
      obtain ⟨k₂, _, _, b1, _, _, _, _, b2, _⟩ := rec_at h₂ n₂ m₂ hR₂ p₂
      obtain rfl := cls a1 b1
      rcases a2 with a2 | ⟨_, a2⟩
      · rcases b2 with b2 | ⟨_, b2⟩
        · exact a2.trans b2.symm
        · omega
      · omega
  · intro hm
    obtain ⟨k₁, ls, u, a1, a2, _, _, _, _, ⟨A₁, a3, a4⟩, _⟩ := rec_at h₁ n₁ m₁ hR₁ rfl
    obtain ⟨k₂, ls', u', b1, b2, _, _, _, _, ⟨A₂, b3, b4⟩, _⟩ := rec_at h₂ n₂ m₂ hR₂ hm.symm
    obtain rfl := cls a1 b1
    cases a2.symm.trans b2
    obtain ⟨T, h⟩ := same_recTerm hE' hS .here ls u (rec_allowed hE' a4) k₁
    exact ⟨A₁, A₂, a3, b3, (Defeq.uniqTy hE' .nil a4 h.left).trans (Defeq.uniqTy hE' .nil h.right (back b4))⟩
  · intro hm i r₁ r₂ hr₁ hr₂
    obtain ⟨k₁, ls, u, a1, a2, _, _, _, _, ⟨A₁, _, a4'⟩, a3⟩ := rec_at h₁ n₁ m₁ hR₁ rfl
    obtain ⟨k₂, ls', u', b1, b2, _, _, _, _, _, b3⟩ := rec_at h₂ n₂ m₂ hR₂ hm.symm
    obtain rfl := cls a1 b1
    cases a2.symm.trans b2
    obtain ⟨c, a, T, a4, a5, a6, a7⟩ := a3 i r₁ hr₁
    obtain ⟨c', a', T', b4, b5, b6, b7⟩ := b3 i r₂ hr₂
    obtain ⟨U, h⟩ := same_ruleTerm hE' hS .here ls u (rec_allowed hE' a4') k₁.1 k₁.2 ⟨i, c⟩
    have b7 := back b7
    have hn : r₁.ctor = r₂.ctor := by
      obtain ⟨g, s⟩ := k₁
      cases g with
      | some g =>
        have here (J : Inductive ζ ι) : ((E.snoc (.inductive J)).get ⟨ζ.length, .here⟩).block = J.map (.step .refl) := congrArg Entry.block (Env.get_here E (.inductive J))
        have hh (J : Inductive ζ ι) : (Head.here (ζ := ζ) (sig := .inductive ι)).grp (E.snoc (.inductive J)) (some g) = (J.inst g).head.map (.step .refl) :=
          congrArg (fun K : Inductive _ ι => (K.inst g).head) (here J)
        have hi : (Head.here (ζ := ζ) (sig := .inductive ι)).grp (E.snoc (.inductive I₂)) (some g) = (Head.here (ζ := ζ) (sig := .inductive ι)).grp (E.snoc (.inductive I₁)) (some g) :=
          congrArg (fun K => (K g).head) (hS.block .here).inst
        have hp : ((Head.here (ζ := ζ) (sig := .inductive ι)).grp (E.snoc (.inductive I₁)) (some g)).position < ζ.length := by
          rw [hh, Head.position_map]; exact Head.position_lt _
        obtain ⟨z₁, c1, c2⟩ := old n₁ m₁ a5 (tag_lam _ _) hp
        obtain ⟨z₂, d1, d2⟩ := old n₂ m₂ b5 (tag_lam _ _) (by rw [hi]; exact hp)
        rw [hi] at d2
        exact hC.inj c1 d1 (c2.trans d2.symm)
      | none =>
        have hs : s.val < b₁.types.length := by have h : b₁.types.length = ι.nsorts := h₁.ntypes; rw [h]; exact s.isLt
        have t1 := List.getElem?_eq_getElem hs
        obtain ⟨t₂, t2, t3, _, _, t4⟩ := given_at hg t1
        have hc : i < (b₁.ctorsOf b₁.types[s.val].name).length := by rw [(h₁.types s _ t1).1.nctors]; exact c
        have k1 := List.getElem?_eq_getElem hc
        have p1 : (Part.ctor (ι := ι) s ⟨i, c⟩).name b₁ = some (b₁.ctorsOf b₁.types[s.val].name)[i].name := by
          simp only [Part.name, t1, Option.bind_some, k1, Option.map_some]
        have p2 : (Part.ctor (ι := ι) s ⟨i, c⟩).name b₂ = some (b₁.ctorsOf b₁.types[s.val].name)[i].name := by
          have h1 := congrArg (fun l => (l[i]?).map (·.1)) t4
          simp only [List.getElem?_map, k1, Option.map_map] at h1
          simp only [Part.name, t2, Option.bind_some]
          exact h1.symm
        have own {b : RawBlock} {J : Inductive ζ ι} {n r : Name} (hb : b.names.Nodup) (hr : (b.recs.map (·.name)).Nodup)
            (hp : (Part.ctor (ι := ι) s ⟨i, c⟩).name b = some n)
            (h : (C.snoc (blockScope (E.snoc (.inductive J)) .here b)).term r = some ⟨_, Head.here.ctorTerm (E.snoc (.inductive J)) s ⟨i, c⟩⟩) :
            r = n := by
          have h1 : (C.snoc (blockScope (E.snoc (.inductive J)) .here b)).term n = some ⟨_, Head.here.ctorTerm (E.snoc (.inductive J)) s ⟨i, c⟩⟩ := by
            have h2 : (blockScope (E.snoc (.inductive J)) .here b).term n = some ⟨_, Head.here.ctorTerm (E.snoc (.inductive J)) s ⟨i, c⟩⟩ := by
              rw [blockScope_term hb hr, blockTerm_of hb hp]; rfl
            simp only [Scope.snoc, h2]; rfl
          exact (hC.snoc (New.block hb hr)).inj h h1 rfl
        exact (own n₁ m₁ p1 a5).trans (own n₂ m₂ p2 b5).symm
    refine ⟨(Rule.mk.injEq ..).mpr ⟨hn, a4.trans b4.symm, rfl⟩, a, a', T, a6, b6, ?_⟩
    have h1 := Defeq.uniqTy hE' .nil a7.right h.left
    have h2 := Defeq.uniqTy hE' .nil h.right b7.right
    exact a7.trans (h1.symm.conv (h.trans (h2.symm.conv b7.symm)))

theorem same_source {b₁ b₂ : RawBlock} (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂) (hg : b₁.given = b₂.given) : RawBlock.SameSource b₁ b₂ := by
  have hp := given_params hg
  have hl := given_length hg
  refine ⟨hp, given_nparams hg, given_names hg, ?_, ?_⟩ <;> refine List.ext_getElem? fun s => ?_ <;>
    rw [List.getElem?_map, List.getElem?_map] <;> cases h1 : b₁.types[s]? with
    | none =>
      have h2 : b₂.types[s]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; rw [← hl]; exact h1
      simp only [h2, Option.map_none]
    | some t₁ =>
      obtain ⟨t₂, h2, _, h4, _, h6⟩ := given_at hg h1
      rw [h2]
      refine congrArg some ?_
      dsimp only
      first
      | have key {b : RawBlock} (f : b.filled = b) (n : Name) : (b.ctorsOf n).map (fun k => (k.params, k.type)) =
            ((b.ctorsOf n).map fun k => (k.name, k.type)).map fun x => (b.params, x.2) := by
          rw [List.map_map]
          exact List.map_congr_left fun k hk => by simp only [Function.comp, ctor_own f (List.mem_filter.mp hk).1]
        rw [key f₁, key f₂, h6, hp]
      | rw [(congrArg (·.toConst.params) (type_own f₁ (List.mem_of_getElem? h1)) : t₁.params = b₁.params),
          (congrArg (·.toConst.params) (type_own f₂ (List.mem_of_getElem? h2)) : t₂.params = b₂.params), h4, hp]

theorem mark_fresh {b : RawBlock} (hn : b.names.Nodup) (hne : b.types ≠ []) : b.mark ∉ b.typeNames := by
  have h1 : b.mark ∈ recNames (b.types.map (·.name)) b.nnested := by
    obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil hne
    rw [RawBlock.mark, RawBlock.typeNames, ht]
    exact List.mem_append_left _ (.head _)
  intro h2
  exact (List.nodup_append.mp hn).2.2 _ (List.mem_append_left _ h2) _ h1 rfl

theorem Unnested.plain (hs : ∀ {κ} (_ : Head ζ (.inductive κ)), κ.nsorts ≠ 0) {b : RawBlock} (hm : b.mark ∉ b.typeNames) {ι : IndSig} {I : Inductive ζ ι} (hI : Once I)
    {find : Name → Option RawBlock} (h : Unnested (typing E) E (read C b.params) b find I) : ∃ L cs y, b.Unnests find L cs ∧ ReadsMutual (typing E) E (read C b.params) b I L cs y := by
  obtain ⟨_, b', L, cs, y, hf, hb, u, R⟩ := h
  have en : b'.typeNames = b.typeNames := by rw [← hb]; rfl
  have em : b'.mark = b.mark := by rw [RawBlock.mark, en, RawBlock.mark]
  refine ⟨_, _, y, ?_, R⟩
  have := RawBlock.Unnests.unmark hf (by rwa [em, en]) em.symm u (List.pairwise_iff_getElem.mpr fun g h hg hh hlt e => ?_)
  · rwa [hb] at this
  rw [em] at e
  have get {g : Nat} (hg : g < L.length) : (L.map (·.unmark b.mark))[g]? = some (L[g].unmark b.mark) := by rw [List.getElem?_map, List.getElem?_eq_getElem hg]; rfl
  have low {g : Nat} (hg : g < L.length) : g < ι.ninsts := by have := R.insts.1; rw [List.length_map] at this; omega
  obtain ⟨-, r₁⟩ := R.insts.2 ⟨g, low hg⟩ _ (get hg)
  obtain ⟨-, r₂⟩ := R.insts.2 ⟨h, low hh⟩ _ (get hh)
  have r₁ := r₁ ⟨0, Nat.pos_of_ne_zero (hs (I.inst ⟨g, low hg⟩).head)⟩
  have r₂ := r₂ ⟨0, Nat.pos_of_ne_zero (hs (I.inst ⟨h, low hh⟩).head)⟩
  dsimp only at r₁ r₂
  rw [e] at r₁
  exact absurd (congrArg Fin.val (hI _ _ (inst_unique (Option.some.inj (r₁.symm.trans r₂))))) (Nat.ne_of_lt hlt)

theorem same_insts (hE : EnvWF E) (hs : ∀ {κ} (_ : Head ζ (.inductive κ)), κ.nsorts ≠ 0) {b₁ b₂ : RawBlock}
    {ι : IndSig} {I : Inductive ζ ι} {m : Nat} {insts : Fin m → IndSig} {I' : Inductive ζ (.mk ι.nlevels ι.nparams ι.types ι.eta ι.proj ι.elim insts)}
    (h₁ : ReadsBlock @Metalean.Defeq v E C b₁ ⟨ι, I⟩) (h₂ : ReadsBlock @Metalean.Defeq v E C b₂ ⟨_, I'⟩) (hS : RawBlock.SameSource b₁ b₂)
    (f₁ : b₁.mark ∉ b₁.typeNames) (f₂ : b₂.mark ∉ b₂.typeNames) (o₁ : Once I) (o₂ : Once I') (hP : I'.params = I.params) (hl : I'.level = I.level) :
    b₁.nnested = b₂.nnested ∧ ∃ I₂ : Inductive ζ ι, (⟨_, I'⟩ : Σ ι, Inductive ζ ι) = ⟨ι, I₂⟩ ∧ I₂.inst = I.inst ∧ ∀ g s c f, (I₂.forms g s c f).cls = (I.forms g s c f).cls := by
  obtain ⟨L₁, cs₁, y₁, u₁, R₁⟩ := Unnested.plain hs f₁ o₁ h₁.unnested
  obtain ⟨L₂, cs₂, y₂, u₂, R₂⟩ := Unnested.plain hs f₂ o₂ h₂.unnested
  have c₁ := count_eq R₁ h₁.nested h₁.ntypes
  have c₂ := count_eq R₂ h₂.nested h₂.ntypes
  obtain ⟨rfl, rfl⟩ := RawBlock.Unnests.unique _ _ u₁ ((RawBlock.unnests_source hS).mpr u₂)
  refine ⟨c₁.symm.trans c₂, ?_⟩
  obtain ⟨nl, np, ts, eta, proj, elim, insts₁⟩ := ι
  obtain rfl : _ = m := R₁.insts.1.symm.trans R₂.insts.1
  have key (g) : (⟨_, I.inst g⟩ : Σ κ, IndArgs ζ nl (np + ts.nsorts) κ) = ⟨_, I'.inst g⟩ := by
    have hg : g.val < L₁.length := by rw [R₁.insts.1]; exact g.isLt
    obtain ⟨n₁, r₁⟩ := R₁.insts.2 g _ (List.getElem?_eq_getElem hg)
    obtain ⟨n₂, r₂⟩ := R₂.insts.2 g _ (List.getElem?_eq_getElem hg)
    have p₁ := Nat.pos_of_ne_zero (hs (I.inst g).head)
    have p₂ := Nat.pos_of_ne_zero (hs (I'.inst g).head)
    have r₁ := r₁ ⟨0, p₁⟩
    have r₂ := r₂ ⟨0, p₂⟩
    rw [hS.params, hS.names] at r₁
    exact inst_unique (Option.some.inj (r₁.symm.trans r₂))
  obtain rfl : insts₁ = insts := funext fun g => congrArg Sigma.fst (key g)
  have R₂ : ReadsMutual (typing E) E (read C b₁.params) b₁ I' L₁ cs₁ y₂ := by
    have := R₂
    exact { this with
      insts := ⟨this.insts.1, fun g K h => ⟨(this.insts.2 g K h).1, fun s => by rw [hS.params, hS.names]; exact (this.insts.2 g K h).2 s⟩⟩
      types := fun j t h => by rw [hS.params]; exact this.types j t (RawBlock.unnestedTypes_source hS _ ▸ h)
      ctors := fun j c => by rw [hS.params, RawBlock.unnestedTypes_source hS]; exact this.ctors j c }
  exact ⟨I', rfl, funext fun g => (eq_of_heq (Sigma.mk.inj (key g)).2).symm, cls_same hE R₁ R₂ hP hl h₁.nested h₁.ntypes⟩

/-- Two records that state blocks of the theory over the same declarations and have the same given part are the same but for what
`SameBlock` leaves out. The fields of a record are compared as a whole, without a list. -/
theorem _root_.Soulgem.Short.ReadsBlock.determined (hE : EnvWF E) (hs : ∀ {κ} (_ : Head ζ (.inductive κ)), κ.nsorts ≠ 0) (hC : Apart ζ.length C) {b₁ b₂ : RawBlock} {x₁ x₂ : Σ ι, Inductive ζ ι}
    (h₁ : ReadsBlock @Metalean.Defeq v E C b₁ x₁) (h₂ : ReadsBlock @Metalean.Defeq v E C b₂ x₂) (a₁ : b₁.Agrees) (a₂ : b₂.Agrees)
    (n₁ : b₁.names.Nodup) (n₂ : b₂.names.Nodup) (m₁ : (b₁.recs.map (·.name)).Nodup) (m₂ : (b₂.recs.map (·.name)).Nodup)
    (hne : b₁.types ≠ []) (hv : ∀ t ∈ b₁.types, t.flags.version = v) (hg : b₁.given = b₂.given) : SameBlock v E C b₁ b₂ x₁ x₂ := by
  obtain ⟨ι, I⟩ := x₁
  obtain ⟨ι', I'⟩ := x₂
  obtain ⟨hc, ind, m, insts, inst, forms, e, hind⟩ := ReadsBlock.agree hE h₁ h₂ a₁.filled a₂.filled hne hg
  have idx {s : Nat} {t₁} (h : b₁.types[s]? = some t₁) : s < ι.nsorts := by
    have h1 := (List.getElem?_eq_some_iff.mp h).1
    have h2 : b₁.types.length = ι.nsorts := h₁.ntypes
    omega
  have hflags : v = .v320 → b₁.isLarge.isSome ∧ b₁.isK.isSome := by
    rintro rfl
    obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil hne
    have h1 := hv t (by simp [ht])
    cases hf : t.flags with
    | v310 => rw [hf] at h1; cases h1
    | v320 => simp [RawBlock.isLarge, RawBlock.isK, RawBlock.flags, ht, hf]
  have ho {b : RawBlock} (f : b.filled = b) {t} (ht : t ∈ b.types) := type_own f ht
  constructor
  · refine List.ext_getElem? fun s => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases h1 : b₁.types[s]? with
    | none =>
      have h2 : b₂.types[s]? = none := by
        rw [List.getElem?_eq_none_iff] at h1 ⊢
        rw [← given_length hg]; exact h1
      rw [h2]
    | some t₁ =>
      obtain ⟨t₂, h2, h3, h4, h5, h6⟩ := given_at hg h1
      have hs := idx h1
      have t1 := List.mem_of_getElem? h1
      have t2 := List.mem_of_getElem? h2
      have o₁ := ho a₁.filled t1
      have o₂ := ho a₂.filled t2
      have hi : t₁.nindices = t₂.nindices := by
        have i1 : t₁.nindices = ι.nindices ⟨s, hs⟩ := (h₁.types ⟨s, hs⟩ t₁ h1).1.nindices
        cases e
        exact i1.trans (h₂.types ⟨s, hs⟩ t₂ h2).1.nindices.symm
      have hr : t₁.isRec = t₂.isRec := Bool.eq_iff_iff.mpr ((h₁.isRec t₁ t1).trans ((recursive_iff hg hc).trans (h₂.isRec t₂ t2).symm))
      have hk : (b₁.ctorsOf t₁.name).map (·.name) = (b₂.ctorsOf t₂.name).map (·.name) := by
        simpa [Function.comp_def] using congrArg (List.map (·.1)) h6
      rw [h2]
      exact congrArg some ((IndType.mk.injEq ..).mpr ⟨const_ext h3
        ((congrArg (·.toConst.params) o₁).trans ((given_params hg).trans (congrArg (·.toConst.params) o₂).symm)) h4,
        (congrArg IndType.nparams o₁).trans ((given_nparams hg).trans (congrArg IndType.nparams o₂).symm), hi,
        (congrArg IndType.all o₁).trans ((given_names hg).trans (congrArg IndType.all o₂).symm),
        (congrArg IndType.ctors o₁).trans (hk.trans (congrArg IndType.ctors o₂).symm), rfl, hr,
        (congrArg IndType.isUnsafe o₁).trans (congrArg IndType.isUnsafe o₂).symm, h5⟩)
  · exact hc
  · intro s t₁ t₂ h1 h2 hf
    obtain ⟨t₂', h2', _, _, h5, _⟩ := given_at hg h1
    cases h2.symm.trans h2'
    have hs := idx h1
    have g₁ : FlagsOK E I b₁ t₁ ⟨s, hs⟩ := (h₁.types ⟨s, hs⟩ t₁ h1).1.flags
    have hv1 := hv t₁ (List.mem_of_getElem? h1)
    have lv : I.level = .zero ↔ I'.level = .zero := by cases e; exact Iff.rfl
    have g₂ : ∃ s', FlagsOK E I' b₂ t₂ s' := by cases e; exact ⟨_, (h₂.types ⟨s, hs⟩ t₂ h2).1.flags⟩
    obtain ⟨s', g₂⟩ := g₂
    cases hf₁ : t₁.flags with
    | v310 => rw [hf₁] at hv1; exact .inl hv1.symm
    | v320 i k p e' l =>
      cases hf₂ : t₂.flags with
      | v310 => rw [hf₁, hf₂] at h5; cases h5
      | v320 i' k' p' e'' l' =>
        rw [hf₁, hf₂] at h5 hf
        simp only [Flags.chosen, Flags.v320.injEq] at h5
        obtain ⟨-, h51, h52, h53, h54⟩ := h5
        subst h51 h52 h53 h54
        have g₁ := (by simpa only [FlagsOK, hf₁] using g₁ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.2.2.2.2
        have g₂ := (by simpa only [FlagsOK, hf₂] using g₂ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.2.2.2.2
        cases i <;> cases i'
        · exact absurd rfl hf
        · simp only [ite_true, Bool.false_eq_true, ite_false] at g₁ g₂
          obtain ⟨c1, rfl, rfl⟩ := g₂
          exact .inr ⟨lv.mpr c1, .inl (g₁ (lv.mpr c1)), _, _, _, rfl⟩
        · simp only [ite_true, Bool.false_eq_true, ite_false] at g₁ g₂
          obtain ⟨c1, rfl, rfl⟩ := g₁
          exact .inr ⟨c1, .inr (g₂ (lv.mp c1)), _, _, _, rfl⟩
        · exact absurd rfl hf
  · exact ⟨ind, m, insts, inst, forms, e, hind⟩
  · intro hnn n
    have hN : recNames (b₁.types.map (·.name)) b₁.nnested = recNames (b₂.types.map (·.name)) b₂.nnested := by rw [given_names hg, hnn]
    have sub {b : RawBlock} {x} (h : ReadsBlock @Metalean.Defeq v E C b x) (hn : n ∈ b.recs.map (·.name)) :
        n ∈ recNames (b.types.map (·.name)) b.nnested := by
      obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hn
      obtain ⟨k, _, _, hk, _⟩ := h.typed.2 R hR
      exact List.mem_of_getElem? hk
    exact ⟨fun h => a₂.recs ▸ hN ▸ sub h₁ h, fun h => a₁.recs ▸ hN ▸ sub h₂ h⟩
  · exact fun R₁ hR₁ R₂ hR₂ hn => same_head a₁.filled a₂.filled hflags hg hR₁ hR₂ hn
  · intro o₁ o₂
    cases e
    have hS := same_source a₁.filled a₂.filled hg
    have hne' : b₂.types ≠ [] := fun h => hne (List.length_eq_zero_iff.mp ((given_length hg).trans (by rw [h]; rfl)))
    obtain ⟨hnn, I₂, e, hi, hc⟩ := same_insts hE hs h₁ h₂ hS (mark_fresh n₁ hne) (mark_fresh n₂ hne') o₁ o₂ rfl rfl
    refine ⟨hnn, ?_⟩
    obtain ⟨nl, np, ts, eta, proj, elim, insts₁⟩ := ι
    cases e
    have w₁ : InductiveWF E I := h₁.wf
    have w₂ : InductiveWF E _ := h₂.wf
    have hE₁ : EnvWF (E.snoc (.inductive I)) := hE.snoc (.inductive h₁.wf)
    have hE₂ : EnvWF (E.snoc (.inductive _)) := hE.snoc (.inductive h₂.wf)
    have S₁ := env_snoc hE (I := I) (I' := ⟨I.params, { I.types with indices := ind }, inst, forms⟩) ⟨rfl, rfl, hind, hi, hc, w₂⟩
    have S₂ := env_snoc hE (I' := I) (I := ⟨I.params, { I.types with indices := ind }, inst, forms⟩) ⟨rfl, rfl, fun s => tele_symm w₁.paramTele.ctxWF (hind s), hi.symm, fun g s c f => (hc g s c f).symm, w₁⟩
    refine ⟨_, rfl, fun hΓ => ⟨fun h => respell hE₂ S₂ (.of_long h) (respell_ctx hE₂ S₂ hΓ), fun h => respell hE₁ S₁ (.of_long h) hΓ⟩, ?_⟩
    exact fun R₁ hR₁ R₂ hR₂ hn => same_rec hE S₁ hC h₁ h₂ a₁.filled a₂.filled n₁ n₂ m₁ m₂ hflags hg hR₁ hR₂ hn

end OneRecord

end Soulgem
