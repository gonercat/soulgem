module

public import Soulgem.Theory.Blocks.Conv

/-! Checks that a record reads as a block that is given. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {ι : IndSig} {ℓ n : Nat} {E : Env ζ} {pl : Place}

def PlacedIn (Φ : Table) (E : Env ζ) (pl : Place) (bs : Nat → Option RawBlock) : Prop :=
  ∀ i b, bs i = some b → b.names.Nodup ∧ (∀ c ∈ b.names, pl (Φ.home c) = some i ∧ Φ.decl (Φ.home c) = some (.block b)) ∧
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)), ζ.lookup i = some ⟨_, η⟩ ∧
      ∀ R ∈ b.recs, R.params.length = ι.nlevels + 1 → (E.get η).block.LargeElim

def blockView (bs : Nat → Option RawBlock) {n : Nat} : Expr ζ ℓ n →
    Option (Name × List (Level ℓ) × List (Expr ζ ℓ n))
  | .ind (ι := ι) η s us ps is => (bs η.position).bind fun b =>
      ((Part.type (ι := ι) s).name b).map fun c => (c, List.ofFn us, List.ofFn ps ++ List.ofFn is)
  | .ctor (ι := ι) η s k us ps fs => (bs η.position).bind fun b =>
      ((Part.ctor (ι := ι) s k).name b).map fun c => (c, List.ofFn us, List.ofFn ps ++ List.ofFn fs)
  | .recr (ι := ι) η k us ps u ms mins is maj => (bs η.position).bind fun b =>
      ((Part.recr (ι := ι) k).name b).bind fun c => (b.recs.find? fun R => some c = some R.name).bind fun R =>
        if R.params.length = ι.nlevels + 1 then
          some (c, u :: List.ofFn us, List.ofFn (Eliminator.before ⟨⟨η, us, ps⟩, u, ms, mins⟩) ++ List.ofFn is ++ [maj])
        else none
  | _ => none

theorem toFn_ofFn {m : Nat} (f : Fin m → Expr ζ ℓ n) : toFn (List.ofFn f) (List.length_ofFn) = f := by
  funext i; simp [toFn]

theorem appL_ofFn {m k : Nat} (e : Expr ζ ℓ n) (f : Fin m → Expr ζ ℓ n) (g : Fin k → Expr ζ ℓ n) :
    appL e (List.ofFn f ++ List.ofFn g) = e.apps (Fin.append f g) := by
  rw [appL_append_eq e _ _ (List.length_ofFn) (List.length_ofFn), toFn_ofFn, toFn_ofFn]

theorem argLevels_ofFn {m : Nat} (us : Fin m → Level ℓ) (h) : argLevels (List.ofFn us) h = us := by
  funext i; simp [argLevels]

theorem recLevels_args {nl : Nat} (hl : nl = ι.nlevels + 1) : ∃ x, recLevels ι nl = some x ∧
    ∀ (u : Level ℓ) (us : Fin ι.nlevels → Level ℓ) (h : (u :: List.ofFn us).length = nl),
      (fun i => (x.1 i){argLevels _ h}) = us ∧ x.2{argLevels _ h} = u := by
  subst hl
  exact ⟨_, dite_eq_left rfl, fun u us h => ⟨funext fun i => by simp [argLevels], by simp [argLevels]⟩⟩

section
variable {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {η : Head ζ (.inductive ι)} {b : RawBlock}
  (hb : bs η.position = some b)
include hC hb

theorem PlacedIn.const {p : Part ι} {c : Name} (hp : p.name b = some c) {x} (ht : p.term E η b = some x) :
    constTerm (blockTerms Φ) E pl c = some x := by
  obtain ⟨h1, h2, _⟩ := hC _ b hb
  obtain ⟨h3, h4⟩ := h2 c (Part.name_mem hp)
  simp only [constTerm, h3, Option.bind_some, Sigs.lookup_position, headTerm, h4]
  exact (blockTerm_of h1 hp E η).trans ht

theorem PlacedIn.const_at {p : Part ι} {c : Name} (hp : p.name b = some c) {x} (ht : p.term E η b = some x)
    {us : List (Level ℓ)} (hl : us.length = x.1) : trConst (blockTerms Φ) E pl c us = some x.2{argLevels us hl} := by
  have := hC.const hb hp ht
  unfold constTerm at this
  unfold trConst
  obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.mp this
  obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  simp only [h1, h3, h4, Option.bind_some, atLevels, hl, dite_true]

theorem PlacedIn.large {R : Recursor} (hR : R ∈ b.recs) (hl : R.params.length = ι.nlevels + 1) :
    (E.get η).block.LargeElim := by
  obtain ⟨_, _, ι', η', h1, h2⟩ := hC _ b hb
  rw [Sigs.lookup_position] at h1
  cases h1
  exact h2 R hR hl

end

theorem PlacedIn.view_ok (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {I : Interp ζ ℓ}
    (hI : I.const = trConst (blockTerms Φ) E pl) : ViewOK I (blockView bs) E := by
  intro n Γ e T c us as hΓ he hv
  rw [hI]
  unfold blockView at hv
  dsimp only at hv
  split at hv
  · next ι η s ls ps is =>
    obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨c', hc, hv⟩ := Option.map_eq_some_iff.mp hv
    cases hv
    refine ⟨_, hC.const_at hb hc rfl List.length_ofFn, ?_⟩
    rw [argLevels_ofFn, appL_ofFn]
    exact Head.ind_value hE hΓ he
  · next ι η s k ls ps fs =>
    obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨c', hc, hv⟩ := Option.map_eq_some_iff.mp hv
    cases hv
    refine ⟨_, hC.const_at hb hc rfl List.length_ofFn, ?_⟩
    rw [argLevels_ofFn, appL_ofFn]
    exact Head.ctor_value hE hΓ he
  · next ι η k ls ps u ms mins is maj =>
    obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨c', hc, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨R, hR, hv⟩ := Option.bind_eq_some_iff.mp hv
    split at hv
    · next hl =>
      cases hv
      obtain ⟨x, hx, hu⟩ := recLevels_args hl
      have hl' : (u :: List.ofFn ls).length = R.params.length := by simp [hl]
      have ht : (Part.recr k).term E η b = some ⟨_, η.recTerm E x.1 x.2 k⟩ := by
        simp only [Part.term, hc, hR, Option.bind_some, hx, Option.map_some]
      refine ⟨_, hC.const_at hb hc ht hl', ?_⟩
      have h2 := Head.recr_value (F := ⟨⟨η, ls, ps⟩, u, ms, mins⟩) hE hΓ (η := η) (us := argLevels _ hl') rfl
        (hu u ls hl').1.symm (hu u ls hl').2.symm (.inl (hC.large hb (List.mem_of_find?_eq_some hR) hl)) he
      rw [appL_append, appL_ofFn]
      exact h2
    · cases hv
  · cases hv

theorem PlacedIn.one {η : Head ζ (.inductive ι)} {c₀ : Name} {b : RawBlock} (hd : Φ.decl c₀ = some (.block b))
    (hp : pl c₀ = some η.position) (hh : b.names.map Φ.home = b.names.map fun _ => c₀)
    (hl : ∀ R ∈ b.recs, R.params.length = ι.nlevels + 1 → (E.get η).block.LargeElim) :
    PlacedIn Φ E pl fun i => if i = η.position then some b else none := by
  intro i b' hb
  dsimp only at hb
  split at hb
  · next hi =>
    cases hb
    subst hi
    refine ⟨Φ.names_nodup hd, fun c hc => ?_, _, η, Sigs.lookup_position η, hl⟩
    rw [List.map_inj_left.mp hh c hc]
    exact ⟨hp, hd⟩
  · cases hb

theorem PlacedIn.snoc {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) (I : Inductive ζ ι) {c₀ : Name} {b : RawBlock}
    (hd : Φ.decl c₀ = some (.block b)) (hh : b.names.map Φ.home = b.names.map fun _ => c₀)
    (hl : ∀ R ∈ b.recs, R.params.length = ι.nlevels + 1 → I.LargeElim)
    (hn : ∀ i b', bs i = some b' → ∀ c ∈ b'.names, Φ.home c ≠ c₀) :
    PlacedIn Φ (E.snoc (.inductive I)) (Function.update pl c₀ (some E.size))
      fun i => if i = E.size then some b else bs i := by
  intro i b' hb
  dsimp only at hb
  split at hb
  · next hi =>
    cases hb
    subst hi
    refine ⟨Φ.names_nodup hd, fun c hc => ?_, _, .here, ?_, ?_⟩
    · rw [List.map_inj_left.mp hh c hc, Function.update_self]
      exact ⟨rfl, hd⟩
    · rw [E.size_eq]; exact Sigs.lookup_position (Head.here (ζ := ζ) (sig := .inductive ι))
    · rw [Env.get_here, Entry.block_map]; exact fun R hR h => (hl R hR h).map _
  · obtain ⟨h1, h2, ι', η, h3, h4⟩ := hC i b' hb
    refine ⟨h1, fun c hc => ?_, _, η.there, ?_, ?_⟩
    · rw [Function.update_of_ne (hn i b' hb c hc)]
      exact h2 c hc
    · obtain rfl := Sigs.position_of_lookup h3
      exact Sigs.lookup_position η.there
    · rw [Env.get_there, Entry.block_map]
      exact fun R hR h => (h4 R hR h).map _

def Part.typ (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) : Part ι → Option (Σ nl, Expr ζ nl 0)
  | .type s => some ⟨_, (η.formerCtx E s).pi (.sort (E.get η).block.level)⟩
  | .ctor s c => some ⟨_, η.ctorType E s c⟩
  | .recr k => (b.recs.find? fun R => (Part.recr k).name b = some R.name).bind fun R =>
      (recLevels ι R.params.length).map fun x => ⟨_, η.recType x.1 x.2 E k⟩

theorem recLevels_allowed {nl : Nat} {x} (h : recLevels ι nl = some x) {I : Inductive ζ ι}
    (hl : nl = ι.nlevels + 1 → I.LargeElim) : I.RecAllowed x.2 := by
  unfold recLevels at h
  split at h
  · next h' => exact .inl (hl h')
  · split at h
    · cases h; exact .inr rfl
    · cases h

theorem PlacedIn.typ (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {η : Head ζ (.inductive ι)}
    {b : RawBlock} (hb : bs η.position = some b) {p : Part ι} {T} (h : p.typ E η b = some T) :
    ∃ t, p.term E η b = some ⟨T.1, t⟩ ∧ E[.nil] ⊢ t : T.2 := by
  cases p with
  | type s => cases h; exact ⟨_, rfl, η.formerTerm_typed hE s⟩
  | ctor s c => cases h; exact ⟨_, rfl, η.ctorTerm_typed hE s c⟩
  | recr k =>
    obtain ⟨R, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    refine ⟨η.recTerm E x.1 x.2 k, by simp only [Part.term, h1, Option.bind_some, h3, Option.map_some], ?_⟩
    exact η.recTerm_typed hE x.1 x.2 (recLevels_allowed h3 (hC.large hb (List.mem_of_find?_eq_some h1))) k

def chkAt (bs : Nat → Option RawBlock) (ps : List Name) (t : Tree) (x : Σ nl, Expr ζ nl 0) : Option (Eqs ps.length) :=
  if h : x.1 = ps.length then
    if t.levelsIn ps ∧ ps.Nodup then chk (ownLevel ps) (blockView bs) 200 t (h ▸ x.2) else none
  else none

theorem chkAt_sound (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {ps : List Name} {t : Tree}
    {x : Σ nl, Expr ζ nl 0} {T} (hx : E[.nil] ⊢ x.2 : T) (h : Holds (chkAt bs ps t x)) :
    ∃ (hl : x.1 = ps.length) (e : Expr ζ ps.length 0) (T' : _), trClosed (blockTerms Φ) E pl ps t = some e ∧
      E[.nil] ⊢ e ≡ hl ▸ x.2 : T' := by
  unfold chkAt at h
  split at h
  · next hl =>
    split at h
    · next hi =>
      obtain ⟨nl, x⟩ := x
      dsimp only at hl hx h ⊢
      subst hl
      obtain ⟨e, h1, h2⟩ := chk_sound hE (I := interp (blockTerms Φ) E pl (ownLevel ps)) (hC.view_ok hE rfl) 200 .nil hx h
      exact ⟨rfl, e, T, by rw [trClosed, ite_eq_left hi]; exact h1, h2⟩
    · obtain ⟨_, h, _⟩ := h; cases h
  · obtain ⟨_, h, _⟩ := h; cases h

theorem PlacedIn.member (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {η : Head ζ (.inductive ι)}
    {b : RawBlock} (hb : bs η.position = some b) {m : Const} (p : Part ι) (hn : p.name b = some m.name)
    (h : Holds ((p.typ E η b).bind (chkAt bs m.params m.type))) :
    ∃ t A', blockTerm E η b m.name = some ⟨m.params.length, t⟩ ∧
      trClosed (blockTerms Φ) E pl m.params m.type = some A' ∧ E[.nil] ⊢ t : A' := by
  cases hT : p.typ E η b with
  | none => rw [hT] at h; obtain ⟨_, h, _⟩ := h; cases h
  | some T =>
    rw [hT] at h
    obtain ⟨t, h1, h2⟩ := hC.typ hE hb hT
    obtain ⟨u, hu⟩ := h2.regular
    obtain ⟨hl, A, T', h3, h4⟩ := chkAt_sound hE hC hu h
    obtain ⟨nl, T⟩ := T
    dsimp only at hl h1 h2 hu h4
    subst hl
    refine ⟨t, A, (blockTerm_of (hC _ b hb).1 hn E η).trans h1, h3, ?_⟩
    exact Defeq.defeqDF (h4.symm.retype hE .nil hu) h2

theorem PlacedIn.members (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs)
    {η : Head ζ (.inductive ι)} {b : RawBlock} (hb : bs η.position = some b) (ks : List (Part ι))
    (h : List.Forall₂ (fun m p => p.name b = some m.name ∧ Holds ((p.typ E η b).bind (chkAt bs m.params m.type)))
      b.members ks) :
    ∀ m ∈ b.members, ∃ t A', blockTerm E η b m.name = some ⟨m.params.length, t⟩ ∧
      trClosed (blockTerms Φ) E pl m.params m.type = some A' ∧ E[.nil] ⊢ t : A' := by
  generalize b.members = ms at h
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons h1 _ ih => exact List.forall_mem_cons.mpr ⟨hC.member hE hb _ h1.1 h1.2, ih⟩

theorem PlacedIn.rule (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {η : Head ζ (.inductive ι)}
    {b b' : RawBlock} (hb : bs η.position = some b) {R : Recursor} (hR : R ∈ b.recs) (k : ι.Cls) {r : Rule}
    (c : Fin ((ι.sigOf k.1).nctors k.2)) {x} (hx : recLevels ι R.params.length = some x)
    (hf : r.nfields = (ι.sigOf k.1).nfields k.2 c) (hb' : bs (η.grp E k.1).position = some b')
    (hn : (Part.ctor (ι := ι.sigOf k.1) k.2 c).name b' = some r.ctor)
    (h : Holds (chkAt bs R.params r.rhs ⟨_, η.ruleTerm E x.1 x.2 k.1 k.2 c⟩)) : RuleOK Φ E pl η k c R.params r := by
  have ha := recLevels_allowed hx (hC.large hb hR)
  obtain ⟨_, e, T, h1, h2⟩ := chkAt_sound hE hC (η.ruleTerm_typed hE x.1 x.2 ha k.1 k.2 c) h
  exact ⟨x, e, T, hx, hf, hC.const hb' hn rfl, h1, h2⟩

theorem beforeVars_eq (ι : IndSig) : (beforeVars ι : List (Expr ζ ℓ ι.nbefore)) = bvars ζ ℓ ι.nbefore := by
  refine List.ext_getElem (by simp [beforeVars, bvars_length]) fun i h1 h2 => ?_
  have hi : i < ι.nbefore := by simpa [beforeVars] using h1
  have := bvars_get (ζ := ζ) (ℓ := ℓ) (n := ι.nbefore) (i := i) (v := ⟨ι.nbefore - 1 - i, by omega⟩) (by simp; omega)
  rw [List.getElem?_eq_getElem h2] at this
  simpa [beforeVars] using (Option.some.inj this).symm

theorem PlacedIn.major (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs) {η : Head ζ (.inductive ι)}
    {b : RawBlock} (hb : bs η.position = some b) {R : Recursor} (hR : R ∈ b.recs) {k : ι.Cls} (hk : ι.ar k = 0)
    {x} (hx : recLevels ι R.params.length = some x) {f T us as C}
    (hc : R.type.cut (ι.nbefore + ι.ar k) = some (f, .pi (Tree.apps (.const T us) as) C))
    (hu : us.map (·.eval (ownLevel R.params)) = List.ofFn ((η.elim x.1 x.2).args.grp E k.1).levels)
    (hl : as.all (·.levelsIn R.params) = true)
    (h : Holds (all₂ (chk (ownLevel R.params) (blockView bs) 200) as
      (List.ofFn ((η.elim x.1 x.2).args.grp E k.1).params))) : MajorOK Φ E pl η k R := by
  have ha := recLevels_allowed hx (hC.large hb hR)
  obtain ⟨hok, he⟩ := η.elim_ok hE x.1 x.2 ha
  have hg := he.args.grp hE k.1
  generalize hG : (η.elim x.1 x.2).args.grp E k.1 = G at hg hu h
  have h1 := all₂_holds h
  have h2 : ∀ p, ∃ t e, as[p.val]? = some t ∧ go (interp (blockTerms Φ) E pl (ownLevel R.params)) noVal
      (bvars ζ _ ι.nbefore) t = some e ∧
      E[η.elimCtx E x.1 x.2] ⊢ e ≡ G.params p : (G.block E).paramType G.levels G.params p := fun p => by
    have hl := h1.length_eq
    have hp : p.val < as.length := by rw [hl]; simp
    have := h1.get hp (by simp)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at this
    obtain ⟨e, h3, h4⟩ := chk_sound hE (I := interp (blockTerms Φ) E pl (ownLevel R.params)) (hC.view_ok hE rfl) 200 hok
      (hg.params p) this
    exact ⟨_, e, List.getElem?_eq_getElem hp, h3, h4⟩
  choose t e h3 h4 h5 using h2
  have hlen : as.length = (ι.sigOf k.1).nparams := by simpa using h1.length_eq
  refine ⟨x, hx, f, T, us, as, [], C, by rw [List.append_nil]; exact hc, hk.symm, ⟨G.head, G.levels, e⟩, hu, ?_, ?_⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i hi hi' => ?_⟩
    have hj : i < (ι.sigOf k.1).nparams := hlen ▸ hi
    have ht := h3 ⟨i, hj⟩
    rw [List.getElem?_eq_getElem hi] at ht
    refine ⟨List.all_eq_true.mp hl _ (List.get_mem _ _), ?_⟩
    rw [hk, beforeVars_eq]
    simp only [List.replicate_zero, List.nil_append, List.get_eq_getElem, List.getElem_ofFn, Option.some.inj ht]
    exact h4 ⟨i, hj⟩
  · rw [hG]
    exact (show IndArgsEq E _ G ⟨G.head, G.levels, e⟩ from ⟨rfl, rfl, fun p => (h5 p).symm⟩).symm hE

def majorOf (R : Recursor) (n : Nat) : Option (Tree × Name × List RawLevel × List Tree × Tree) :=
  (R.type.cut n).bind fun x => match x.2 with
    | .pi A C => match A.spine [] with
      | (.const T us, as) => some (x.1, T, us, as, C)
      | _ => none
    | _ => none

theorem PlacedIn.major_of (hE : EnvWF E) {bs : Nat → Option RawBlock} (hC : PlacedIn Φ E pl bs)
    {η : Head ζ (.inductive ι)} {b : RawBlock} (hb : bs η.position = some b) {R : Recursor} (hR : R ∈ b.recs)
    {k : ι.Cls} (hk : ι.ar k = 0) {x} (hx : recLevels ι R.params.length = some x) (us : List RawLevel) (as : List Tree)
    (hm : (majorOf R (ι.nbefore + ι.ar k)).map (fun y => (y.2.2.1, y.2.2.2.1)) = some (us, as))
    (hu : us.map (·.eval (ownLevel R.params)) = List.ofFn ((η.elim x.1 x.2).args.grp E k.1).levels)
    (hl : as.all (·.levelsIn R.params) = true)
    (h : Holds (all₂ (chk (ownLevel R.params) (blockView bs) 200) as
      (List.ofFn ((η.elim x.1 x.2).args.grp E k.1).params))) : MajorOK Φ E pl η k R := by
  obtain ⟨⟨f, T, us', as', C⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hm
  cases h2
  unfold majorOf at h1
  obtain ⟨⟨f', D⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
  dsimp only at h4
  split at h4
  · next A C' =>
    split at h4
    · next T' us' as' hs =>
      cases h4
      have ht := A.spine_apps []
      rw [hs] at ht
      exact hC.major hE hb hR hk hx (by rw [h3, ← show Tree.apps (.const T us') as' = A from ht]) hu hl h
    · cases h4
  · cases h4

def listInterp (lv : Name → Level ℓ) (K : List (Name × Σ nl, Expr ζ nl 0)) : Interp ζ ℓ where
  lv := lv
  const c us := (K.lookup c).bind (atLevels us)
  lit _ := none
  proj _ := false

theorem go_known {I J : Interp ζ ℓ} (hl : I.lv = J.lv) (hc : ∀ c us e, J.const c us = some e → I.const c us = some e)
    (hi : ∀ l, J.lit l = none) (hp : ∀ S, J.proj S = false) (t : Tree) {n : Nat} (val : Val ζ ℓ n) (bv e)
    (h : go J val bv t = some e) : go I val bv t = some e := by
  induction t generalizing n with
  | atom | bvar => exact h
  | sort => simpa only [go, hl] using h
  | const c us =>
    obtain ⟨f, h1, h2⟩ := Option.map_eq_some_iff.mp h
    simp only [go, hl, hc _ _ _ h1, Option.map_some, h2]
  | lit => simp [go, hi] at h
  | app f a hf ha =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, rfl⟩ := h
    simp [go, hf _ _ _ h1, ha _ _ _ h2]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, b', h2, rfl⟩ := h
    simp [go, hA _ _ _ h1, hb _ _ _ h2]
  | letE A v b hA hv hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, b', h3, rfl⟩ := h
    simp [go, hA _ _ _ h1, hv _ _ _ h2, hb _ _ _ h3]
  | proj S i e he => simp [go, hp] at h

theorem readAt_known {K : List (Name × Σ nl, Expr ζ nl 0)}
    (hK : ∀ x ∈ K, constTerm (blockTerms Φ) E pl x.1 = some x.2) {ps : List Name} {val : Val ζ ℓ n} {bv t e}
    (hi : decide (t.levelsIn ps ∧ ps.Nodup ∧ ps.length = ℓ) = true) (h : go (listInterp (levelAt ps) K) val bv t = some e) :
    readAt Φ E pl ps val bv t = some e := by
  rw [readAt, ite_eq_left (of_decide_eq_true hi)]
  refine go_known (I := interp (blockTerms Φ) E pl (levelAt ps)) (J := listInterp (levelAt ps) K) rfl (fun c us e he => ?_) (fun _ => rfl) (fun _ => rfl) t val bv e h
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp he
  have h3 := hK (c, x) (by obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp h1; simp)
  unfold constTerm at h3
  obtain ⟨i, h4, h5⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨y, h6, h7⟩ := Option.bind_eq_some_iff.mp h5
  simp only [interp, trConst, h4, h6, h7, Option.bind_some, h2]

end Soulgem
