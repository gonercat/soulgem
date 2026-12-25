import Soulgem.Statement.TypedRead
import Soulgem.Theory.Blocks.StdOf

/-! `ReadsBlock` is the relation that the translation of blocks uses, and the constants of one more declaration. -/

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {Φ : Table} {E : Env ζ} {pl : Place} {C : Scope ζ}

theorem recr_term {b : RawBlock} (hr : (b.recs.map (·.name)).Nodup) {η : Head ζ (.inductive ι)} {k : ι.Cls} {R : Recursor}
    (hR : R ∈ b.recs) (hk : recName b k = some R.name) :
    (Part.recr k).term E η b = (recLevels ι R.params.length).map fun x => ⟨_, η.recTerm E x.1 x.2 k⟩ := by
  have hk : (Part.recr k).name b = some R.name := hk
  change Option.bind (b.recs.find? fun R => (Part.recr k).name b = some R.name) _ = _
  cases h : b.recs.find? fun R => (Part.recr k).name b = some R.name with
  | none => simpa [hk] using List.find?_eq_none.mp h R hR
  | some R' =>
    have h1 : (Part.recr k).name b = some R'.name := by simpa using List.find?_some h
    obtain rfl := List.inj_on_of_nodup_map hr (List.mem_of_find?_eq_some h) hR (Option.some.inj (h1.symm.trans hk))
    rfl

theorem stands_iff {b : RawBlock} (hb : b.names.Nodup) (hr : (b.recs.map (·.name)).Nodup)
    {η : Head ζ (.inductive ι)} {c : Name} {x} : Stands E η b c x ↔ blockTerm E η b c = some x := by
  constructor
  · intro h
    cases h with
    | @type s t h => rw [blockTerm_of hb (p := .type s) (by simp [Part.name, h])]; rfl
    | @ctor s c t k h h' => rw [blockTerm_of hb (p := .ctor s c) (by simp [Part.name, h, h'])]; rfl
    | @recr k R x hR hk hx =>
      rw [blockTerm_of hb (p := .recr k) (c := R.name) hk, recr_term hr hR hk, hx]; rfl
  · intro h
    obtain ⟨p, hp, ht⟩ := blockTerm_part h
    cases p with
    | type s =>
      obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.mp hp
      cases ht; exact .type h1
    | ctor s c =>
      obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨k, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
      cases ht; exact .ctor h1 h3
    | recr k =>
      obtain ⟨R, h1, h2⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
      have h4 : (Part.recr k).name b = some R.name := by simpa using List.find?_some h1
      obtain rfl := Option.some.inj (h4.symm.trans hp)
      exact .recr (List.mem_of_find?_eq_some h1) h4 h3

theorem blockScope_term {b : RawBlock} (hb : b.names.Nodup) (hr : (b.recs.map (·.name)).Nodup)
    (η : Head ζ (.inductive ι)) (c : Name) : (blockScope E η b).term c = blockTerm E η b c := by
  have h1 : (∃ x, Stands E η b c x) ↔ ∃ x, blockTerm E η b c = some x := exists_congr fun _ => stands_iff hb hr
  cases h : blockTerm E η b c with
  | some x =>
    have h2 : ∃ x, Stands E η b c x := h1.mpr ⟨x, h⟩
    simp only [blockScope, dite_eq_left h2]
    exact ((stands_iff hb hr).mp (Classical.choose_spec h2)).symm.trans h
  | none =>
    refine dite_eq_right fun h2 => ?_
    obtain ⟨x, h3⟩ := h1.mp h2
    rw [h] at h3; cases h3

theorem headTerm_eq {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) (c : Name) (sig : Sig) (η : Head ζ₁ sig) :
    headTerm (blockTerms Φ) E₂ c ⟨sig, η.map pre.sigs⟩ =
      (headTerm (blockTerms Φ) E₁ c ⟨sig, η⟩).map fun x => ⟨x.1, x.2.map pre.sigs⟩ := by
  cases h : headTerm (blockTerms Φ) E₁ c ⟨sig, η⟩ with
  | some x => exact headTerm_map blockTerms_lawful pre c sig η x h
  | none =>
    cases sig with
    | const kind nl =>
      simp only [headTerm] at h ⊢
      split at h
      · cases h
      · next h' => rw [ite_eq_right h']; rfl
    | «init_quot» =>
      simp only [headTerm, quotTerm] at h ⊢
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      simp_all
    | «inductive» ι =>
      simp only [headTerm] at h ⊢
      split at h
      · next h' => simp only [blockTerms] at h ⊢; rw [blockTerm_map pre, h]
      · next h' => simp

theorem link_snoc (L : Link Φ E pl C) (hB : Builds (theBlocks Φ) E pl) {c : Name} (hn : pl c = none) {sig : Sig}
    {e : Entry ζ sig} {D : Scope (ζ.snoc sig)}
    (h1 : ∀ a, Φ.home a = c → D.term a = headTerm (blockTerms Φ) (E.snoc e) a ⟨sig, .here⟩)
    (h2 : ∀ a, Φ.home a ≠ c → D.term a = none) (h3 : ∀ a, D.projects a = (decide (Φ.home a = c) && Φ.projects a))
    (h5 : ∀ a, D.block a = Φ.recordAt (Function.update (fun _ => none) c (some 0)) a) :
    Link Φ (E.snoc e) (Function.update pl c (some E.size)) (C.snoc D) := by
  constructor <;> intro a
  · by_cases h : Φ.home a = c
    · subst h
      have h4 : C.term a = none := by rw [L.term, constTerm, hn]; rfl
      have h5 : (ζ.snoc sig).lookup E.size = some ⟨sig, .here⟩ := by simp [Sigs.lookup, E.size_eq]
      simp only [Scope.snoc, h4, h1 a rfl, constTerm, Function.update_self, Option.bind_some, h5]
      simp
    · simp only [Scope.snoc, h2 a h, L.term, constTerm, Function.update_of_ne h]
      cases hi : pl (Φ.home a) with
      | none => rfl
      | some i =>
        obtain ⟨_, _, _, _, _, sig', _, η, _, _, h6, _⟩ := hB.get hi
        simp only [Option.bind_some, h6, Sigs.lookup_map (Sigs.Prefix.step (sig := sig) .refl) h6]
        exact (headTerm_eq (Env.Prefix.step (entry := e) .refl) a sig' η).symm
  · simp only [Scope.snoc, h3, L.projects, canProj]
    by_cases h : Φ.home a = c
    · simp [h, hn]
    · simp [h]
  · simp only [Scope.snoc, h5, L.block, Table.recordAt]
    by_cases h : Φ.home a = c
    · simp [h, hn]
    · simp [h]

theorem link_block (L : Link Φ E pl C) (hB : Builds (theBlocks Φ) E pl) {c : Name} (hn : pl c = none) {b : RawBlock}
    (hd : Φ.decl c = some (.block b)) (hr : (b.recs.map (·.name)).Nodup) (I : Inductive ζ ι) :
    Link Φ (E.snoc (.inductive I)) (Function.update pl c (some E.size))
      (C.snoc (blockScope (E.snoc (.inductive I)) .here b)) := by
  have hb := Φ.names_nodup hd
  refine link_snoc L hB hn (fun a h => ?_) (fun a h => ?_) (fun a => ?_) fun a => ?_
  · simp only [blockScope_term hb hr, headTerm, h, hd]; rfl
  · rw [blockScope_term hb hr]
    cases h1 : blockTerm (E.snoc (.inductive I)) .here b a with
    | none => rfl
    | some x =>
      obtain ⟨p, hp, _⟩ := blockTerm_part h1
      exact absurd (Φ.home_of_declares hd (Part.name_mem hp)) h
  · by_cases h : Φ.home a = c
    · simp [h, Table.projects, hd, blockScope]
    · simp only [blockScope, h, decide_false, Bool.false_and, List.any_eq_false, Bool.and_eq_true, not_and]
      intro t ht h1
      refine absurd (Φ.home_of_declares hd ?_) h
      simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨t, ht, by simpa using h1⟩)
  · by_cases h : Φ.home a = c
    · simp [h, Table.recordAt, hd, blockScope]
    · have : a ∉ b.typeNames := fun h1 => h (Φ.home_of_declares hd (by
        simp only [RawDecl.declares, RawBlock.names, List.mem_append]; exact .inl (.inl h1)))
      simp [h, Table.recordAt, blockScope, this]

theorem readAt_some {E : Env ζ} {ps val} {bv : List (Expr ζ ℓ n)} {t e} (h : readAt Φ E pl ps val bv t = some e) :
    t.levelsIn ps ∧ ps.Nodup ∧ ps.length = ℓ := by
  unfold readAt at h
  split at h
  · assumption
  · cases h

theorem trClosed_some {B : Blocks Φ} {E : Env ζ} {ps t e} (h : trClosed B E pl ps t = some e) :
    t.levelsIn ps ∧ ps.Nodup ∧ t.atoms = ∅ := by
  refine and_assoc.mp ⟨?_, closed_of_trClosed h⟩
  unfold trClosed at h
  split at h
  · assumption
  · cases h

theorem cut_go {k : Nat} : ∀ {t f r : Tree}, t.cut k = some (f, r) → ∀ {ℓ n : Nat} (I : Interp ζ ℓ) (bv : List (Expr ζ ℓ n)),
    (go I noVal bv t).isSome → ∃ (m : Nat) (bv' : List (Expr ζ ℓ m)), bv'.length = bv.length + k ∧ (go I noVal bv' r).isSome := by
  induction k with
  | zero => intro t f r h ℓ n I bv h1; cases h; exact ⟨n, bv, rfl, h1⟩
  | succ k ih =>
    intro t f r h ℓ n I bv h1
    cases t <;> simp only [Tree.cut, reduceCtorEq] at h
    obtain ⟨⟨f', r'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h
    cases h3
    obtain ⟨e, h1⟩ := Option.isSome_iff_exists.mp h1
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨_, _, _, h4, _⟩ := h1
    obtain ⟨m, bv', h5, h6⟩ := ih h2 I (upBv bv) (Option.isSome_iff_exists.mpr ⟨_, h4⟩)
    exact ⟨m, bv', by simp [h5, upBv]; omega, h6⟩

theorem cut_levels {k : Nat} {ps} : ∀ {t f r : Tree}, t.cut k = some (f, r) → t.levelsIn ps → r.levelsIn ps := by
  induction k with
  | zero => intro t f r h h1; cases h; exact h1
  | succ k ih =>
    intro t f r h h1
    cases t <;> simp only [Tree.cut, reduceCtorEq] at h
    obtain ⟨⟨f', r'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h
    cases h3
    exact ih h2 (by simp only [Tree.levelsIn, Bool.and_eq_true] at h1; exact h1.2)

theorem levelsIn_apps {ps : List Name} (as : List Tree) : ∀ {f : Tree}, (f.apps as).levelsIn ps →
    f.levelsIn ps ∧ ∀ a ∈ as, a.levelsIn ps := by
  induction as with
  | nil => intro f h; exact ⟨h, by simp⟩
  | cons a as ih =>
    intro f h
    obtain ⟨h1, h2⟩ := ih (f := .app f a) h
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1
    exact ⟨h1.1, List.forall_mem_cons.mpr ⟨h1.2, h2⟩⟩

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β},
    as.mapM f = some bs ↔ List.Forall₂ (fun a b => f a = some b) as bs := by
  intro as
  induction as with
  | nil => intro bs; cases bs <;> simp; intro h; cases h
  | cons a as ih =>
    intro bs
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨b, h1, cs, h2, rfl⟩; exact .cons h1 (ih.mp h2)
    · intro h
      cases h with
      | cons h1 h2 => exact ⟨_, h1, _, ih.mpr h2, rfl⟩

theorem read_own (L : Link Φ E pl C) {np ns nl : Nat} {Ss ps : List Name} (hs : Ss.length = ns) {r : Tree}
    (h : ∃ (ζ' : Sigs) (k m : Nat) (J : Interp ζ' k) (bv' : List (Expr ζ' k m)), bv'.length = np ∧ (go J noVal bv' r).isSome) :
    read C ps (paramVars np ns ++ List.ofFn fun i : Fin ns => (.var (i.natAdd np) : Expr ζ nl (np + ns)))
      (ownVars Ss ps np np r) = readAt Φ E pl ps (ownVal np ns) (paramVars np ns) (r.own Ss ps np np) := by
  obtain ⟨h1, h2⟩ := go_ownVars (interp (blockTerms Φ) E pl (levelAt ps)) Ss ps np r (ownVal np ns) (paramVars np ns)
    (List.ofFn fun i : Fin ns => (.var (i.natAdd np) : Expr ζ nl (np + ns))) (by simp [paramVars]) (fun i A hi => by
      simp only [ownVal, hs ▸ hi, dite_true, List.getElem?_ofFn]; rfl) h
  rw [read_eq L, readAt, readAt, h1, h2]

theorem readsMajor_iff (L : Link Φ E pl C) {η : Head ζ (.inductive ι)} {k : ι.Cls} {R : Recursor}
    {ls : Fin ι.nlevels → Level R.params.length} {u : Level R.params.length}
    (hx : recLevels ι R.params.length = some (ls, u)) (hp : R.params.Nodup) (ht : R.type.levelsIn R.params) :
    ReadsMajor @Metalean.Defeq E C η k R ls u ↔ MajorOK Φ E pl η k R := by
  have key {f T us as js D} (h : R.type.cut (ι.nbefore + ι.ar k) = some (f, .pi (Tree.apps (.const T us) (as ++ js)) D)) :
      us.all (·.levelsIn R.params) ∧ ∀ a ∈ as, a.levelsIn R.params := by
    have h1 := cut_levels h ht
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1
    obtain ⟨h2, h3⟩ := levelsIn_apps _ h1.1
    exact ⟨h2, fun a ha => h3 a (List.mem_append_left _ ha)⟩
  have args {as : List Tree} {ps : List (Expr ζ R.params.length ι.nbefore)} (hl : ∀ a ∈ as, a.levelsIn R.params) :
      as.mapM (read C R.params (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι)) = some ps ↔
      List.Forall₂ (fun t p => t.levelsIn R.params ∧ go (interp (blockTerms Φ) E pl (ownLevel R.params)) noVal
        (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι) t = some p) as ps := by
    have e (a : Tree) (h : a.levelsIn R.params) :
        read C R.params (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι) a =
          go (interp (blockTerms Φ) E pl (ownLevel R.params)) noVal
            (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι) a := by
      rw [read_eq L, readAt, ite_eq_left ⟨h, hp, rfl⟩]; rfl
    rw [mapM_some]
    induction as generalizing ps with
    | nil => cases ps with | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩ | cons => exact ⟨nofun, nofun⟩
    | cons a as ih =>
      cases ps with
      | nil => exact ⟨nofun, nofun⟩
      | cons p ps =>
        simp only [List.forall₂_cons, ih fun a ha => hl a (List.mem_cons_of_mem _ ha), e a (hl a (.head _)),
          hl a (.head _), true_and]
  constructor
  · rintro ⟨f, T, us, as, js, D, h1, h2, a, h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := key h1
    rw [levels_eq rfl, ite_eq_left h6] at h3
    exact ⟨(ls, u), hx, f, T, us, as, js, D, h1, h2, a, Option.some.inj h3, (args h7).mp h4, ⟨h5.head, h5.levels, h5.params⟩⟩
  · rintro ⟨x, hx', f, T, us, as, js, D, h1, h2, a, h3, h4, h5⟩
    cases hx.symm.trans hx'
    obtain ⟨h6, h7⟩ := key h1
    exact ⟨f, T, us, as, js, D, h1, h2, a, by rw [levels_eq rfl, ite_eq_left h6]; exact congrArg some h3, (args h7).mpr h4, ⟨h5.head, h5.levels, h5.params⟩⟩

theorem readsBlock_iff {v : Version} (L : Link Φ E pl C) (hB : Builds (theBlocks Φ) E pl) (hv : Φ.version = v)
    {c : Name} {b : RawBlock} (hn : pl c = none) (hd : Φ.decl c = some (.block b)) (hr : (b.recs.map (·.name)).Nodup)
    (hh : (b.types[0]?).map (·.name) = some c) (hq : `Eq ∈ b.names ↔ Φ.home `Eq = c) (x : Σ ι, Inductive ζ ι) :
    ReadsBlock @Metalean.Defeq v E C b x ↔ Reads Φ E pl c b x ∧ InductiveWF E x.2 := by
  subst hv
  obtain ⟨ι, I⟩ := x
  have L' := link_block L hB hn hd hr I
  have hb := Φ.names_nodup hd
  have new (a : Name) (ha : a ∈ b.names) :
      (C.snoc (blockScope (E.snoc (.inductive I)) .here b)).term a = blockTerm (E.snoc (.inductive I)) .here b a := by
    have h1 : C.term a = none := by rw [L.term, constTerm, Φ.home_of_declares hd ha, hn]; rfl
    simp only [Scope.snoc, h1, blockScope_term hb hr]
    simp
  have named (h : ∀ R ∈ b.recs, ∃ k : ι.Cls, recName b k = some R.name) (m : Const) (hm : m ∈ b.members) :
      m.name ∈ b.names := by
    simp only [RawBlock.members, List.mem_append, List.mem_map] at hm
    rcases hm with (⟨t, h1, rfl⟩ | ⟨t, h1, rfl⟩) | ⟨R, h1, rfl⟩
    · simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inl ⟨t, h1, rfl⟩)
    · simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨t, h1, rfl⟩)
    · obtain ⟨k, h2⟩ := h R h1; exact Part.name_mem (p := .recr k) h2
  have mt {s : Nat} {t} (h : b.types[s]? = some t) : t.toConst ∈ b.members := by
    simp only [RawBlock.members, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨t, List.mem_of_getElem? h, rfl⟩)
  have mk {c : Nat} {n k} (h : (b.ctorsOf n)[c]? = some k) : k.toConst ∈ b.members := by
    simp only [RawBlock.members, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨k, (List.mem_filter.mp (List.mem_of_getElem? h)).1, rfl⟩)
  have mr {R} (h : R ∈ b.recs) : R.toConst ∈ b.members := by
    simp only [RawBlock.members, List.mem_append, List.mem_map]
    exact .inr ⟨R, h, rfl⟩
  have rest {m : Const} {A k f r} (h : trClosed (blockTerms Φ) (E.snoc (.inductive I)) (Function.update pl c (some E.size))
      m.params m.type = some A) (hc : m.type.cut k = some (f, r)) :
      ∃ (ζ' : Sigs) (j i : Nat) (J : Interp ζ' j) (bv' : List (Expr ζ' j i)), bv'.length = k ∧ (go J noVal bv' r).isSome := by
    unfold trClosed at h
    split at h
    swap
    · cases h
    obtain ⟨i, bv', h1, h2⟩ := cut_go hc _ _ (Option.isSome_iff_exists.mpr ⟨_, h⟩)
    exact ⟨_, _, i, _, bv', by simpa using h1, h2⟩
  have clause : Unnested (typing E) E (read C b.params) b C.block I = Unnested (typing E) E (readAt Φ E pl b.params noVal) b (Φ.recordAt pl) I := by
    rw [funext L.block]
    exact congrArg (fun rd : ∀ {n : Nat}, List (Expr ζ ι.nlevels n) → Tree → Option (Expr ζ ι.nlevels n) => Unnested (typing E) E rd b (Φ.recordAt pl) I)
      (funext fun n => funext fun bv => funext fun t => read_eq L _ bv t)
  have flags {s t} : FlagsOK (E.snoc (.inductive I)) ((E.snoc (.inductive I)).get .here).block b t s ↔ FlagsOK E I b t s := FlagsOK.here
  constructor
  · intro h
    have nm := named fun R hR => by obtain ⟨k, _, _, h1, _⟩ := h.typed.2 R hR; exact ⟨k, h1⟩
    have typed : ∀ m ∈ b.members, ∃ t A', blockTerm (E.snoc (.inductive I)) .here b m.name = some ⟨m.params.length, t⟩ ∧
        trClosed (blockTerms Φ) (E.snoc (.inductive I)) (Function.update pl c (some E.size)) m.params m.type = some A' ∧
        (E.snoc (.inductive I))[.nil] ⊢ t : A' := by
      intro m hm
      obtain ⟨t, A, h1, h2, h3⟩ := h.typed.1 m hm
      exact ⟨t, A, (new _ (nm m hm)).symm.trans h1, (read_closed L' _ _).symm.trans h2, h3⟩
    have shape : Shape b ι := ⟨h.levels, h.nparams, h.ntypes, h.nested, h.isRec, fun s t ht =>
      have h1 := h.types s t ht
      ⟨h1.1.nindices, h1.1.nctors, fun c k hk => ⟨(h1.2 c k hk).nfields, (h1.2 c k hk).result⟩⟩⟩
    have exact_ : Exact Φ E pl b I := {
      params := fun t ht => by simpa only [read_eq L] using h.params t ht
      types := fun s t ht => by simpa only [read_eq L, SameType, TypeEq] using (h.types s t ht).1.type
      spelled := fun s t g l ht hs => by
        obtain ⟨h1, h2⟩ := (h.types s t ht).1.spelled g l hs
        rw [read_eq L] at h1
        rw [level_eq (readAt_some h1).2.2] at h2
        split at h2
        · exact ⟨h1, Option.some.inj h2⟩
        · cases h2
      ctors := fun s c t k ht hk => by
        obtain ⟨f, r, Θ, h1, h2, h3⟩ := ((h.types s t ht).2 c k hk).type
        obtain ⟨_, A, _, h4, _⟩ := typed _ (mk hk)
        rw [read_own L (by rw [List.length_map]; exact h.ntypes) (rest h4 h1)] at h3
        rw [read_eq L] at h2
        exact ⟨f, r, Θ, h1, h2, h3⟩ }
    have half : Half Φ E pl b ⟨ι, I⟩ := ⟨by
      cases h1 : b.types[0]? with
      | none => rw [h1] at hh; cases hh
      | some t => exact ⟨t, rfl⟩, shape, exact_, fun s t ht => (h.types s t ht).1.flags⟩
    refine ⟨⟨hh, fun h1 h2 => ?_, exact_, h.containers, clause ▸ h.unnested, ⟨shape, fun s t ht => flags.mpr (h.types s t ht).1.flags, typed, ?_⟩, ?_⟩, h.wf⟩
    · have h3 := h.eqName h1 (hq.mpr h2)
      rw [List.head?_eq_getElem?, hh] at h3
      exact Option.some.inj h3
    · intro R hR
      obtain ⟨k, ls, u, h1, h2⟩ := h.typed.2 R hR
      obtain ⟨_, A, _, h3, _⟩ := typed _ (mr hR)
      refine ⟨k, h1, h2.nparams, h2.nmotives, h2.nminors, h2.nindices,
        (readsMajor_iff L' h2.levels (trClosed_some h3).2.1 (trClosed_some h3).1).mp h2.major, h2.isK, h2.count, fun i r hr => ?_⟩
      obtain ⟨hc, rhs, T, h4, h5, h6, h7⟩ := h2.rules i r hr
      exact ⟨hc, (ls, u), rhs, T, h2.levels, h4, (L'.term _).symm.trans h5, (read_closed L' _ _).symm.trans h6, h7⟩
    · refine std_of hB half h.wf _ fun h1 s c f => .inl (h.iff (h1.trans ?_) none s c f)
      cases Φ.version <;> rfl
  · rintro ⟨h, hw⟩
    have typed := h.at_.typed
    refine { wf := hw, levels := h.at_.shape.levels, nparams := h.at_.shape.nparams, ntypes := h.at_.shape.types,
             nested := h.at_.shape.nested, isRec := h.at_.shape.isRec, params := ?_, types := fun s t ht => ⟨?_, fun c k hk => ?_⟩, containers := h.containers, unnested := clause ▸ h.unnested, typed := ⟨?_, ?_⟩,
             eqName := ?_, iff := ?_ }
    · intro t ht; simpa only [read_eq L] using h.exact.params t ht
    · obtain ⟨h1, h2, _⟩ := h.at_.shape.ctors s t ht
      refine ⟨h1, h2, flags.mp (h.at_.flags s t ht), by simpa only [read_eq L, SameType, TypeEq] using h.exact.types s t ht, fun g l hs => ?_⟩
      obtain ⟨h3, h4⟩ := h.exact.spelled s t g l ht hs
      obtain ⟨⟨_, r⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨_, A, _, h7, _⟩ := typed _ (mt ht)
      have h8 : l.levelsIn t.params := cut_levels h6 (cut_levels h5 (trClosed_some h7).1)
      rw [read_eq L, level_eq (readAt_some h3).2.2, ite_eq_left h8]
      exact ⟨h3, congrArg some h4⟩
    · obtain ⟨_, _, h1⟩ := h.at_.shape.ctors s t ht
      obtain ⟨h1, h2⟩ := h1 c k hk
      obtain ⟨f, r, Θ, h3, h4, h5⟩ := h.exact.ctors s c t k ht hk
      obtain ⟨_, A, _, h6, _⟩ := typed _ (mk hk)
      refine ⟨h1, h2, f, r, Θ, h3, by rw [read_eq L]; exact h4, ?_⟩
      rw [read_own L (by rw [List.length_map]; exact h.at_.shape.types) (rest h6 h3)]
      exact h5
    · intro m hm
      obtain ⟨t, A, h1, h2, h3⟩ := typed m hm
      refine ⟨t, A, (new _ (named (fun R hR => ?_) m hm)).trans h1, (read_closed L' _ _).trans h2, h3⟩
      obtain ⟨k, h4, _⟩ := h.at_.recs R hR
      exact ⟨k, h4⟩
    · intro R hR
      obtain ⟨k, h1, h2⟩ := h.at_.recs R hR
      obtain ⟨_, A, _, h3, _⟩ := typed _ (mr hR)
      obtain ⟨⟨ls, u⟩, h4, _⟩ := id h2.major
      refine ⟨k, ls, u, h1, h2.nparams, h2.nmotives, h2.nminors, h2.nindices, h4,
        (readsMajor_iff L' h4 (trClosed_some h3).2.1 (trClosed_some h3).1).mpr h2.major, h2.isK, h2.count, fun i r hr => ?_⟩
      obtain ⟨hc, x, rhs, T, h5, h6, h7, h8, h9⟩ := h2.ruleAt i r hr
      cases h4.symm.trans h5
      exact ⟨hc, rhs, T, h6, (L'.term _).trans h7, (read_closed L' _ _).trans h8, h9⟩
    · intro h1 h2
      rw [List.head?_eq_getElem?, hh, ← h.eqName h1 (hq.mp h2)]
    · intro h1
      have h2 := h.std (iffRaw Φ.version, ⟨_, Iff.block⟩) (by simp [stdBlocks]) (h1.trans (by cases Φ.version <;> rfl))
      cases h2
      intro g s c f
      cases g with
      | none => rfl
      | some g => exact g.elim0

end Soulgem.Short
