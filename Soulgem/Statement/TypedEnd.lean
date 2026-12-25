import Soulgem.Statement.TypedIff

/-! `TypedOver` over the rules of the theory is `File.Derived`. -/

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {Φ : Table} {E : Env ζ} {pl : Place} {C : Scope ζ} {f : File} {v : Version} {us : List Decl}

def headOf {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Option (Σ ι, Head ζ (.inductive ι))
  | _, .lam _ b => headOf b
  | _, .ind η .. => some ⟨_, η⟩
  | _, _ => none

theorem headOf_lam {ℓ a b : Nat} (Δ : Ctx ζ ℓ a b) : ∀ e : Expr ζ ℓ b, headOf (Δ.lam e) = headOf e := by
  induction Δ with
  | nil => intro e; rfl
  | snoc Δ A ih => intro e; exact ih (.lam A e)

theorem former_head {ι ι' : IndSig} {η : Head ζ (.inductive ι)} {η' : Head ζ (.inductive ι')} {s s'}
    (h : (⟨_, η.formerTerm E s⟩ : Σ k, Expr ζ k 0) = ⟨_, η'.formerTerm E s'⟩) :
    (⟨ι, η⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨ι', η'⟩ := by
  have h := congrArg (fun x : Σ k, Expr ζ k 0 => headOf x.2) h
  simp only [Head.formerTerm, headOf_lam] at h
  exact Option.some.inj h

theorem eq_former (L : Link Φ E pl C) (hB : Builds (theBlocks Φ) E pl) (η : Head ζ (.inductive Eq.sig)) :
    eqEntry Φ pl = some η ↔ C.term `Eq = some ⟨_, η.formerTerm E 0⟩ := by
  rw [L.term, constTerm, eqEntry]
  cases hi : pl (Φ.home `Eq) with
  | none => simp
  | some i =>
    obtain ⟨_, _, _, _, r, sig, _, x, hd, _, hx, _⟩ := hB.get hi
    simp only [Option.bind_some, hx]
    cases sig with
    | const kind k =>
      simp only [headTerm, reduceCtorEq, dite_false, false_iff]
      split
      · intro h
        have h := congrArg (fun x : Option (Σ k, Expr ζ k 0) => x.bind fun x => headOf x.2) h
        simp only [Option.bind_some, Head.formerTerm, headOf_lam] at h
        cases h
      · nofun
    | «init_quot» =>
      simp only [headTerm, reduceCtorEq, dite_false, false_iff]
      simp [quotTerm]
    | «inductive» ι =>
      cases r with
      | block b =>
        obtain ⟨ι', η', h1, h2, h3, h4⟩ := hB.reads hi hd
        rw [hx] at h1; cases h1
        simp only [headTerm, hd]
        change _ ↔ blockTerm E x b `Eq = _
        have hb := Φ.names_nodup hd
        constructor
        · intro h
          split at h
          · next e =>
            cases e
            cases h
            have hn : (Part.type (ι := Eq.sig) 0).name b = some `Eq := h3.trans (congrArg some (h4 rfl rfl))
            rw [blockTerm_of hb hn]; rfl
          · cases h
        · intro h
          obtain ⟨p, _, hp⟩ := blockTerm_part h
          have key : (⟨ι, x⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨_, η⟩ := by
            cases p with
            | type s => exact former_head (Option.some.inj hp)
            | ctor s c =>
              have h := congrArg (fun x : Σ k, Expr ζ k 0 => headOf x.2) (Option.some.inj hp)
              simp only [Head.formerTerm, Head.ctorTerm, headOf_lam] at h
              cases h
            | recr k =>
              obtain ⟨R, _, h2⟩ := Option.bind_eq_some_iff.mp hp
              obtain ⟨y, _, h2⟩ := Option.map_eq_some_iff.mp h2
              have h := congrArg (fun x : Σ k, Expr ζ k 0 => headOf x.2) h2
              simp only [Head.formerTerm, Head.recTerm, headOf_lam] at h
              cases h
          cases key
          simp
      | _ =>
        obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _⟩ := hB.get hi
        rw [hd] at h1; cases h1
        rw [hx] at h3; cases h3
        simp [trEntry, Option.bind_eq_some_iff] at h2

theorem choose_congr {α : Type} {P Q : α → Prop} (e : P = Q) (h : ∃ x, P x) (h' : ∃ x, Q x) :
    Classical.choose h = Classical.choose h' := by subst e; rfl

section
variable (hU : Units f v us) (hl : Φ.lines = us.map line) (hv : Φ.version = v)
include hU hl hv

variable (L : Link Φ E pl C) (hB : Builds (theBlocks Φ) E pl) {u : Decl} (hu : u ∈ us) (hn : pl (line u).1 = none)
include L hB hu hn

omit hU hl hv hB hu hn in
theorem read_same (ps : List Name) (t : Tree) :
    read C ps ([] : List (Expr ζ ps.length 0)) t = trClosed (theBlocks Φ) E pl ps t := read_closed L ps t

omit hU hl hv hu hn in
theorem link_one {c : Const} {r : RawDecl} {x} (hd : Φ.decl c.name = some r) (hs : r.statement = some x)
    (hn : pl c.name = none) {kind} (e : Entry ζ (.const kind c.params.length)) :
    Link Φ (E.snoc e) (Function.update pl c.name (some E.size)) (C.snoc (oneScope c kind)) := by
  have hc := Φ.home_eq hd hs
  refine link_snoc L hB hn (fun a h => ?_) (fun a h => ?_) (fun a => ?_) fun a => ?_
  · by_cases ha : a = c.name
    · subst ha; simp [oneScope, headTerm, h]
    · have : ¬ Φ.home a = a := fun e => ha (e.symm.trans h)
      simp [oneScope, headTerm, ha, this]
  · refine ite_eq_right fun ha => h ?_
    rw [ha, hc]
  · by_cases h : Φ.home a = c.name
    · simp only [oneScope, h, Table.projects, hd, decide_true, Bool.true_and]
      cases r <;> first | rfl | cases hs
    · simp [oneScope, h]
  · by_cases h : Φ.home a = c.name
    · simp only [oneScope, Table.recordAt, h, hd]
      cases r <;> first | (simp; done) | cases hs
    · simp [oneScope, Table.recordAt, h]

theorem block_iff {ts cs rs} (hu' : u = .inductive ts cs rs) (x : Σ ι, Inductive ζ ι) :
    ReadsBlock @Metalean.Defeq v E C ⟨ts, cs, rs⟩ x ↔ Reads Φ E pl (line u).1 ⟨ts, cs, rs⟩ x ∧ InductiveWF E x.2 := by
  subst hu'
  obtain ⟨d, h1, _, h2⟩ := hU.only _ hu
  refine readsBlock_iff L hB hv hn (unit_decl hU hl hv hu) ?_ ?_ (home_iff hU hl hv hu `Eq) x
  · cases h2 with
    | block _ _ _ _ _ hp =>
      have h3 := (List.nodup_flatMap.mp hU.once.1).1 _ h1
      simp only [Decl.names, Decl.consts, List.map_append, List.map_map] at h3
      exact (hp.map _).nodup_iff.mpr (List.nodup_append.mp h3).2.1
  · cases h2 with
    | block h =>
      cases ts with
      | nil => exact absurd rfl h
      | cons t ts => rfl

theorem adds_entry {sig} {e : Entry ζ sig} {D} (h : Adds @Metalean.Defeq v E C u e D) :
    trEntry (theBlocks Φ) E pl (line u).1 (line u).2 = some ⟨sig, e⟩ ∧
      ValueOK (theBlocks Φ) E pl (line u).2 (value u) ∧
      Link Φ (E.snoc e) (Function.update pl (line u).1 (some E.size)) (C.snoc D) := by
  have hd := unit_decl hU hl hv hu
  cases h with
  | «axiom» h1 =>
    rw [read_same L] at h1
    exact ⟨by simp [line, trEntry, h1], trivial, link_one L hB hd rfl hn _⟩
  | «def» h1 h2 =>
    rw [read_same L] at h1 h2
    exact ⟨by simp [line, trEntry, h1, h2], trivial, link_one L hB hd rfl hn _⟩
  | «opaque» h1 h2 h3 =>
    rw [read_same L] at h1 h2
    exact ⟨by simp [line, trEntry, h1], ⟨_, _, h2, h1, h3, nofun⟩, link_one L hB hd rfl hn _⟩
  | thm h1 h2 h3 h4 =>
    rw [read_same L] at h1 h2
    exact ⟨by simp [line, trEntry, h1], ⟨_, _, h2, h1, h3, fun l h => by cases h; exact h4⟩, link_one L hB hd rfl hn _⟩
  | quot h1 =>
    refine ⟨by simp [line, trEntry, (eq_former L hB _).mpr h1, hv], trivial, link_snoc L hB hn (fun a _ => rfl) (fun a h => ?_) (fun a => ?_) fun a => ?_⟩
    · have key : a ∉ quotNames := fun ha => h (Φ.home_of_declares hd ha)
      simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at key
      simp [quotTerm, key]
    · by_cases h : Φ.home a = `Quot
      · have : Φ.decl `Quot = some .quot := hd
        simp [line, h, Table.projects, this]
      · simp [line, h]
    · by_cases h : Φ.home a = `Quot
      · have : Φ.decl `Quot = some .quot := hd
        simp [line, h, Table.recordAt, this]
      · simp [line, h, Table.recordAt]
  | @block ts cs rs h =>
    have hP := funext fun x => propext (block_iff hU hl hv L hB hu hn rfl x)
    have h' : ∃ x, Reads Φ E pl (line (.inductive ts cs rs)).1 ⟨ts, cs, rs⟩ x ∧ InductiveWF E x.2 := by rwa [← hP]
    have hR := (Classical.choose_spec h').1
    have hc := choose_congr hP h h'
    obtain ⟨d, h1, _, h2⟩ := hU.only _ hu
    refine ⟨?_, trivial, link_block L hB hn hd ?_ _⟩
    · have hL : RawBlock.LevelsOK ⟨ts, cs, rs⟩ := fun m hm => by
        obtain ⟨_, _, _, h3, _⟩ := hR.at_.typed m hm
        exact ⟨(trClosed_some h3).2.1, (trClosed_some h3).1⟩
      have h6 : (theBlocks Φ).entry E pl (line (.inductive ts cs rs)).1 ⟨ts, cs, rs⟩ = some (Classical.choose h') :=
        dite_eq_left h'
      simp only [line, trEntry, ite_eq_left hL]
      exact (congrArg (Option.map _) h6).trans (by rw [hc]; rfl)
    · cases h2 with
      | block _ _ _ _ _ hp =>
        have h3 := (List.nodup_flatMap.mp hU.once.1).1 _ h1
        simp only [Decl.names, Decl.consts, List.map_append, List.map_map] at h3
        exact (hp.map _).nodup_iff.mpr (List.nodup_append.mp h3).2.1

theorem entry_adds {sig} {e : Entry ζ sig} (h : trEntry (theBlocks Φ) E pl (line u).1 (line u).2 = some ⟨sig, e⟩)
    (h' : ValueOK (theBlocks Φ) E pl (line u).2 (value u)) : ∃ D, Adds @Metalean.Defeq v E C u e D := by
  obtain ⟨d, _, _, h1⟩ := hU.only u hu
  cases h1 with
  | «axiom» =>
    simp only [line, trEntry, ← read_same L, Option.map_eq_some_iff] at h
    obtain ⟨A, h2, h3⟩ := h
    cases h3
    exact ⟨_, .axiom h2⟩
  | «def» =>
    simp only [line, trEntry, ← read_same L, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, h2, X, h3, h4⟩ := h
    cases h4
    exact ⟨_, .def h2 h3⟩
  | «opaque» =>
    simp only [line, trEntry, ← read_same L, Option.map_eq_some_iff] at h
    obtain ⟨A, h2, h3⟩ := h
    cases h3
    obtain ⟨X, A', h4, h5, h6, _⟩ := h'
    rw [← read_same L] at h4 h5
    cases h2.symm.trans h5
    exact ⟨_, .opaque h2 h4 h6⟩
  | thm =>
    simp only [line, trEntry, ← read_same L, Option.map_eq_some_iff] at h
    obtain ⟨A, h2, h3⟩ := h
    cases h3
    obtain ⟨X, A', h4, h5, h6, h7⟩ := h'
    rw [← read_same L] at h4 h5
    cases h2.symm.trans h5
    exact ⟨_, .thm h2 h4 h6 (h7 _ rfl)⟩
  | quot =>
    simp only [line, quotUnit, trEntry, Option.map_eq_some_iff] at h
    obtain ⟨η, h2, h3⟩ := h
    cases h3
    subst hv
    exact ⟨_, .quot ((eq_former L hB η).mp h2)⟩
  | @block _ _ _ ts cs rs =>
    simp only [line, trEntry] at h
    split at h
    swap
    · cases h
    obtain ⟨x, h2, h3⟩ := Option.map_eq_some_iff.mp h
    have hP := funext fun x => propext (block_iff hU hl hv L hB hu hn rfl x)
    simp only [theBlocks] at h2
    split at h2
    swap
    · cases h2
    next h4 =>
      have h5 : ∃ x, ReadsBlock @Metalean.Defeq v E C ⟨ts, cs, rs⟩ x := by rw [hP]; exact h4
      cases h2
      have h6 := (congrArg (fun x : Σ ι, Inductive ζ ι => (⟨_, .inductive x.2⟩ : Σ sig, Entry ζ sig))
        (choose_congr hP h5 h4)).trans h3
      cases h6
      exact ⟨_, .block h5⟩

omit L hB in
theorem ext_placed {sig} {e : Entry ζ sig} (h : trEntry (theBlocks Φ) E pl (line u).1 (line u).2 = some ⟨sig, e⟩)
    (h' : ValueOK (theBlocks Φ) E pl (line u).2 (value u)) :
    ∀ a ∈ ext Φ (line u).1 (f.proofs (line u).1), (pl a).isSome := by
  have hc := trEntry_consts theBlocks_lawful E pl _ _ _ h
  rw [unit_value hU hu]
  simp only [ext, unit_decl hU hl hv hu]
  obtain ⟨d, _, _, h1⟩ := hU.only u hu
  cases h1 with
  | block => exact fun a ha => hc a ha.1 ha.2
  | «axiom» =>
    simp only [line, trEntry, Option.map_eq_some_iff] at h
    obtain ⟨A, h2, _⟩ := h
    simpa [line, value, RawDecl.consts] using trClosed_declared h2
  | «def» =>
    simp only [line, trEntry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, h2, X, h3, _⟩ := h
    rintro a ((h | h) | h)
    · exact trClosed_declared h2 a h
    · exact trClosed_declared h3 a h
    · exact h.elim
  | «opaque» | thm =>
    obtain ⟨X, A, h2, h3, _⟩ := h'
    rintro a (h | h)
    · exact trClosed_declared h3 a h
    · exact trClosed_declared h2 a h
  | quot =>
    simp only [line, quotUnit, trEntry, Option.map_eq_some_iff] at h
    obtain ⟨η, h2, _⟩ := h
    obtain ⟨i, h3, _⟩ := Option.bind_eq_some_iff.mp h2
    rintro a (h | h)
    · cases h; rw [h3]; rfl
    · exact h.elim

end

theorem entryOK_iff {sig} {e : Entry ζ sig} : EntryOK @Metalean.Defeq E e ↔ EntryWF E e := by
  constructor
  · intro h
    cases h with
    | «axiom» h => exact .axiom ⟨_, h⟩
    | «opaque» h => exact .opaque h h.regular
    | «def» h => exact .def h.regular h
    | quot h => exact .quot h
    | «inductive» h => exact .inductive h
  · intro h
    cases h with
    | «axiom» h => obtain ⟨_, h⟩ := h; exact .axiom h
    | «opaque» h => exact .opaque h
    | «def» _ h => exact .def h
    | quot h => exact .quot h
    | «inductive» h => exact .inductive h

section
variable (hU : Units f v us) (hl : Φ.lines = us.map line) (hv : Φ.version = v)
include hU hl hv

omit hU hl hv in
theorem places_snoc {ds : List Decl} (h : ∀ c, (pl c).isSome ↔ ∃ u ∈ ds, (line u).1 = c) (u : Decl) (k : Nat) (c : Name) :
    (Function.update pl (line u).1 (some k) c).isSome ↔ ∃ w ∈ u :: ds, (line w).1 = c := by
  by_cases hc : c = (line u).1
  · subst hc; simp
  · rw [Function.update_of_ne hc, h]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact ⟨.inr, fun h => h.resolve_left fun e => hc e.symm⟩

theorem built_of (h : Derives (theBlocks Φ) f.proofs E pl) :
    ∃ C ds, Built @Metalean.Defeq v E C ds ∧ Link Φ E pl C ∧ ds ⊆ us ∧ ∀ c, (pl c).isSome ↔ ∃ u ∈ ds, (line u).1 = c := by
  induction h with
  | nil => exact ⟨_, _, .nil, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, by simp, by simp⟩
  | @snoc ζ E pl c d sig e h hn hd he hw hp hx ih =>
    obtain ⟨C, ds, h1, L, h2, h3⟩ := ih
    obtain ⟨u, hu, h4⟩ := unit_of_decl hl hd
    obtain rfl : (line u).1 = c := congrArg Prod.fst h4
    obtain rfl : (line u).2 = d := congrArg Prod.snd h4
    rw [unit_value hU hu] at hp
    obtain ⟨D, h5⟩ := entry_adds hU hl hv L h.builds hu hn he hp
    obtain ⟨_, _, L'⟩ := adds_entry hU hl hv L h.builds hu hn h5
    refine ⟨_, _, .snoc h1 (fun h6 => ?_) h5 (entryOK_iff.mpr hw), L', List.cons_subset.mpr ⟨hu, h2⟩, places_snoc h3 u _⟩
    have := (h3 _).mpr ⟨u, h6, rfl⟩
    rw [hn] at this; cases this

theorem derives_of {ds : List Decl} (h : Built @Metalean.Defeq v E C ds) (hs : ds ⊆ us) :
    ∃ pl, Derives (theBlocks Φ) f.proofs E pl ∧ Link Φ E pl C ∧ ∀ c, (pl c).isSome ↔ ∃ u ∈ ds, (line u).1 = c := by
  induction h with
  | nil => exact ⟨_, .nil, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, by simp⟩
  | @snoc ζ E C ds u sig e D h hn ha hw ih =>
    obtain ⟨hu, hs⟩ := List.cons_subset.mp hs
    obtain ⟨pl, h1, L, h2⟩ := ih hs
    have hn : pl (line u).1 = none := by
      cases h3 : pl (line u).1 with
      | none => rfl
      | some i =>
        obtain ⟨w, h4, h5⟩ := (h2 _).mp (Option.isSome_iff_exists.mpr ⟨i, h3⟩)
        exact absurd (unit_inj hU (hs h4) hu h5 ▸ h4) hn
    obtain ⟨h3, h4, L'⟩ := adds_entry hU hl hv L h1.builds hu hn ha
    refine ⟨_, .snoc h1 hn (unit_decl hU hl hv hu) h3 (entryOK_iff.mp hw) (by rw [unit_value hU hu]; exact h4)
      (ext_placed hU hl hv hu hn h3 h4), L', places_snoc h2 u _⟩

theorem typed_iff_derivable : (Closed us ∧ ∀ S ⊆ us, Closed S →
      ∃ (ζ : Sigs) (E : Env ζ) (C : Scope ζ) (ds : List Decl), Built @Metalean.Defeq v E C ds ∧ ∀ u, u ∈ ds ↔ u ∈ S) ↔
    Derivable (theBlocks Φ) f.proofs := by
  have hs : Φ.safe = us.map fun u => (line u).1 := by simp [Table.safe, hl, Function.comp_def]
  refine and_congr (by rw [hs]; exact closed_iff hU hl hv (List.Subset.refl _)) ⟨fun h S hS hc => ?_, fun h S hS hc => ?_⟩
  · classical
    have h1 : ∀ c, c ∈ (us.filter fun u => (line u).1 ∈ S).map (fun u => (line u).1) ↔ c ∈ S := fun c => by
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨u, ⟨_, h⟩, rfl⟩; exact h
      · intro h
        have := hS h
        rw [hs] at this
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp this
        exact ⟨u, ⟨hu, h⟩, rfl⟩
    have h2 : us.filter (fun u => (line u).1 ∈ S) ⊆ us := fun _ h => (List.mem_filter.mp h).1
    obtain ⟨ζ, E, C, ds, h3, h4⟩ := h _ h2 ((closed_iff hU hl hv h2).mpr fun c hc' a ha =>
      (h1 a).mpr (hc c ((h1 c).mp hc') a ha))
    obtain ⟨pl, h5, _, h6⟩ := derives_of hU hl hv h3 fun u hu => h2 ((h4 u).mp hu)
    refine ⟨ζ, E, pl, h5, fun c => (h6 c).trans (Iff.trans ?_ (h1 c))⟩
    simp only [List.mem_map, h4]
  · have hS' : S.map (fun u => (line u).1) ⊆ Φ.safe := by rw [hs]; exact List.map_subset _ hS
    obtain ⟨ζ, E, pl, h1, h2⟩ := h _ hS' ((closed_iff hU hl hv hS).mp hc)
    obtain ⟨C, ds, h3, _, h4, h5⟩ := built_of hU hl hv h1
    refine ⟨ζ, E, C, ds, h3, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · obtain ⟨w, h6, h7⟩ := List.mem_map.mp ((h2 _).mp ((h5 _).mpr ⟨u, hu, rfl⟩))
      exact unit_inj hU (hS h6) (h4 hu) h7 ▸ h6
    · obtain ⟨w, h6, h7⟩ := (h5 _).mp ((h2 _).mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
      exact unit_inj hU (h4 h6) (hS hu) h7 ▸ h6

end

theorem typedOver_iff (f : File) : TypedOver @Metalean.Defeq f ↔ f.Derived := by
  constructor
  · rintro ⟨v, us, hU, h⟩
    exact ⟨table hU, hU.holds, (typed_iff_derivable (Φ := table hU) hU rfl rfl).mp h⟩
  · rintro ⟨Φ, hH, h⟩
    obtain ⟨us, hU, hl⟩ := units_of_holds hH
    exact ⟨_, us, hU, (typed_iff_derivable hU hl rfl).mpr h⟩

end Soulgem.Short
