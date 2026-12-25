module

public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.Laws
import Metalean.Typing.Inductive.Transport

/-! The laws of the translation of blocks. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {ι : IndSig} {ℓ n : Nat}

theorem blockTerms_lawful : (blockTerms Φ).Lawful where
  term_map pre _ η b c x h := by simp [blockTerms] at h ⊢; simp [blockTerm_map pre, h]
  entry_consts := by intros; simp_all [blockTerms]

private theorem subst_nil (ps : List Name) (l : RawLevel) : l.subst ps [] = l := by
  induction l <;> simp_all [RawLevel.subst]

private theorem instL_nil (ps : List Name) (t : Tree) : t.instL ps [] = t := by
  induction t <;> simp_all [Tree.instL, subst_nil]

section
variable {B : Blocks Φ} (hB : B.Lawful) {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
  {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j)
include hB pre hp

theorem constTerm_mono {c : Name} {x} (h : constTerm B E₁ pl₁ c = some x) :
    constTerm B E₂ pl₂ c = some ⟨x.1, x.2.map pre.sigs⟩ := by
  unfold constTerm at h ⊢
  obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨sig, η⟩, h2, h3⟩ := Option.bind_eq_some_iff.mp h
  rw [hp _ _ h1, Option.bind_some, Sigs.lookup_map pre.sigs h2]
  exact headTerm_map hB pre c sig η x h3

theorem go_longer {n : Nat} {ps qs : List Name} {t : Tree} {bv : List (Expr ζ₁ ps.length n)} {e} (hl : t.levelsIn qs)
    (h : go (interp B E₁ pl₁ (ownLevel ps)) noVal bv t = some e) :
    go (interp B E₂ pl₂ (ownLevel ps)) noVal (bv.map (·.map pre.sigs)) t = some (e.map pre.sigs) := by
  have T : Transport pre.sigs qs ([]) (Level.param : Param ps.length → Level ps.length)
      (interp B E₁ pl₁ (ownLevel ps)) (interp B E₂ pl₂ (ownLevel ps)) := by
    refine ⟨fun l _ => ?_, fun c us e h => trConst_transport hB pre hp _ c us e h, fun l e h => ?_,
      canProj_mono hp⟩
    · rw [subst_nil, Level.inst_id]; rfl
    · simp only [interp, Option.map_eq_some_iff] at h ⊢
      obtain ⟨e', h1, rfl⟩ := h
      refine ⟨_, trLit_mono hB pre hp l e' h1, ?_⟩
      rw [Expr.map_instL, Expr.instL_instL]
      congr 1
      funext p
      exact p.elim0
  have := go_transport T t bv e hl h
  simpa only [instL_nil, Expr.instL_param] using this

theorem trClosed_longer {ps : List Name} {t : Tree} {e} (h : trClosed B E₁ pl₁ ps t = some e) :
    trClosed B E₂ pl₂ ps t = some (e.map pre.sigs) := by
  unfold trClosed at h ⊢
  split at h
  · next hi => rw [ite_eq_left hi]; exact go_longer hB pre hp hi.1 h
  · cases h

end

theorem MajorOK.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {pl₁ pl₂ : Place}
    (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) {η : Head ζ₁ (.inductive ι)} {k : ι.Cls} {R : Recursor}
    (h : MajorOK Φ E₁ pl₁ η k R) : MajorOK Φ E₂ pl₂ (η.map pre.sigs) k R := by
  obtain ⟨x, h1, f, T, us, as, js, C, h2, h3, a, h4, h5, h6⟩ := h
  refine ⟨x, h1, f, T, us, as, js, C, h2, h3, a.map pre.sigs, h4, ?_, ?_⟩
  · have e : List.ofFn (a.map pre.sigs).params = (List.ofFn a.params).map (·.map pre.sigs) := by
      rw [List.map_ofFn]; rfl
    rw [e, List.forall₂_map_right_iff]
    refine h5.imp fun t p ht => ⟨ht.1, ?_⟩
    have := go_longer blockTerms_lawful pre hp ht.1 ht.2
    simpa [beforeVars, List.map_ofFn, Function.comp_def] using this
  · have hg : (((η.map pre.sigs).elim x.1 x.2).args.grp E₂ k.1) = ((η.elim x.1 x.2).args.grp E₁ k.1).map pre.sigs :=
      (IndArgs.grp_map (η.elim x.1 x.2).args pre k.1).symm
    rw [hg, ← Head.elimCtx_map pre]
    refine ⟨congrArg (Head.map pre.sigs) h6.head, h6.levels, fun p => ?_⟩
    have := (h6.params p).map pre
    rw [Inductive.paramType_map, ← IndArgs.block_map _ pre] at this
    exact this

theorem FlagsOK.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {I : Inductive ζ₁ ι} {b : RawBlock} {t : IndType}
    {s : Fin ι.nsorts} (h : FlagsOK E₁ I b t s) : FlagsOK E₂ (I.map pre.sigs) b t s := by
  have hg : ProofFields E₂ (I.map pre.sigs) ↔ ProofFields E₁ I :=
    forall_congr' fun g => by rw [← Inductive.group_map I pre g]; exact Iff.rfl
  unfold FlagsOK SmallFields DataElim at h ⊢
  simp only [hg]
  exact h

theorem ReadsAt.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {pl₁ pl₂ : Place}
    (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) {b : RawBlock} {η : Head ζ₁ (.inductive ι)}
    (h : ReadsAt Φ E₁ pl₁ b η) : ReadsAt Φ E₂ pl₂ b (η.map pre.sigs) where
  shape := h.shape
  flags s t ht := by
    rw [Head.block_map pre]
    exact (h.flags s t ht).map pre
  typed m hm := by
    obtain ⟨t, A', h1, h2, h3⟩ := h.typed m hm
    refine ⟨_, _, by rw [blockTerm_map pre, h1]; rfl, trClosed_longer blockTerms_lawful pre hp h2, ?_⟩
    exact h3.map pre
  recs R hR := by
    obtain ⟨k, h1, h2⟩ := h.recs R hR
    refine ⟨k, h1, h2.nparams, h2.nmotives, h2.nminors, h2.nindices, ?_, fun hz => ?_, h2.count, fun i r hr => ?_⟩
    · exact h2.major.map pre hp
    · rw [Head.block_map pre]
      exact h2.isK hz
    obtain ⟨hc, x, rhs, T, h3, h4, h5, h6, h7⟩ := h2.ruleAt i r hr
    refine ⟨hc, x, _, T.map pre.sigs, h3, h4, ?_, trClosed_longer blockTerms_lawful pre hp h6, ?_⟩
    · rw [constTerm_mono blockTerms_lawful pre hp h5, Head.ctorTerm_map pre, Head.grp_map pre]
    · have := h7.map pre
      rw [Head.ruleTerm_map pre] at this
      exact this

theorem theBlocks_lawful : (theBlocks Φ).Lawful where
  term_map pre _ η b c x h := by simp [theBlocks] at h ⊢; simp [blockTerm_map pre, h]
  entry_consts E pl c b x h a ha hac := by
    obtain ⟨h1, _⟩ := theBlocks_entry h
    suffices ((Function.update pl c (some E.size)) a).isSome by rwa [Function.update_of_ne hac] at this
    obtain ⟨A, hA, ha⟩ := ha
    simp only [RawBlock.trees, List.mem_append, List.mem_map, List.mem_flatMap] at hA
    rcases hA with ⟨m, hm, rfl⟩ | ⟨R, hR, r, hr, rfl⟩
    · obtain ⟨_, _, _, h2, _⟩ := h1.at_.typed m hm
      exact trClosed_declared h2 a ha
    · obtain ⟨k, _, h2⟩ := h1.at_.recs R hR
      obtain ⟨_, _, _, _, _, _, _, h3, _⟩ := h2.rules r hr
      exact trClosed_declared h3 a ha

theorem Builds.reads {E : Env ζ} {pl : Place} (h : Builds (theBlocks Φ) E pl) {c : Name} {i : Nat}
    {b : RawBlock} (hc : pl c = some i) (hd : Φ.decl c = some (.block b)) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)), ζ.lookup i = some ⟨_, η⟩ ∧ ReadsAt Φ E pl b η ∧
      (b.types[0]?).map (·.name) = some c ∧ (ι = Eq.sig → Φ.home `Eq = c → c = `Eq) := by
  induction h with
  | nil => cases hc
  | @snoc ζ E pl c₀ d₀ sig₀ e₀ _ hn hd₀ he _ ih =>
    by_cases hcc : c = c₀
    · subst hcc
      rw [Function.update_self] at hc
      cases hc
      rw [hd] at hd₀; cases hd₀
      simp only [trEntry] at he
      split at he
      · obtain ⟨⟨ι, I⟩, h1, h2⟩ := Option.map_eq_some_iff.mp he
        cases h2
        exact ⟨ι, .here, by simp [Sigs.lookup, E.size_eq], (theBlocks_entry h1).1.at_, (theBlocks_entry h1).1.head,
          (theBlocks_entry h1).1.eqName⟩
      · cases he
    · rw [Function.update_of_ne hcc] at hc
      obtain ⟨ι, η, h1, h2, h3⟩ := ih hc
      have mono : ∀ a j, pl a = some j → Function.update pl c₀ (some E.size) a = some j := by
        intro a j h
        rwa [Function.update_of_ne]
        rintro rfl
        rw [hn] at h; cases h
      exact ⟨ι, .there η, Sigs.lookup_map (Sigs.Prefix.step .refl) h1, h2.map (.step .refl) mono, h3⟩

theorem go_apps (I : Interp ζ ℓ) (val : Val ζ ℓ n) (bv) (as : List Tree) (t : Tree) (e)
    (h : go I val bv (t.apps as) = some e) : ∃ t' as', go I val bv t = some t' ∧
      List.Forall₂ (fun a a' => go I val bv a = some a') as as' ∧ e = appL t' as' := by
  induction as generalizing t with
  | nil => exact ⟨e, [], h, .nil, rfl⟩
  | cons a as ih =>
    obtain ⟨x, as', h1, h2, rfl⟩ := ih (.app t a) h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨t', h3, a', h4, rfl⟩ := h1
    exact ⟨t', a' :: as', h3, .cons h4 h2, rfl⟩

theorem apps_go (I : Interp ζ ℓ) (val : Val ζ ℓ n) (bv) {as : List Tree} {as'} {t : Tree} {t'}
    (h : go I val bv t = some t')
    (hs : List.Forall₂ (fun a a' => go I val bv a = some a') as as') :
    go I val bv (t.apps as) = some (appL t' as') := by
  induction hs generalizing t t' with
  | nil => exact h
  | cons h1 _ ih => exact ih (t := .app t _) (t' := .app t' _) (by simp [go, h, h1])

theorem Tree.consts_apps (Φ : Table) (as : List Tree) (t : Tree) :
    (t.apps as).consts Φ = t.consts Φ ∪ {c | ∃ a ∈ as, c ∈ a.consts Φ} := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons a as ih =>
    rw [show t.apps (a :: as) = (Tree.app t a).apps as from rfl, ih]
    ext c; simp [Tree.consts, or_assoc]

theorem Tree.atoms_apps (as : List Tree) (t : Tree) :
    (t.apps as).atoms = t.atoms ∪ {c | ∃ a ∈ as, c ∈ a.atoms} := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons a as ih =>
    rw [show t.apps (a :: as) = (Tree.app t a).apps as from rfl, ih]
    ext c; simp [Tree.atoms, or_assoc]

theorem forall₂_split {α β : Type} {R : α → β → Prop} {as bs : List α} {cs : List β}
    (h : List.Forall₂ R (as ++ bs) cs) : ∃ c₁ c₂, cs = c₁ ++ c₂ ∧ List.Forall₂ R as c₁ ∧
      List.Forall₂ R bs c₂ := by
  induction as generalizing cs with
  | nil => exact ⟨[], cs, rfl, .nil, h⟩
  | cons a as ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨c₁, c₂, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: c₁, c₂, rfl, .cons h1 h3, h4⟩

theorem forall₂_join {α β : Type} {R : α → β → Prop} {as bs : List α} {c₁ c₂ : List β}
    (h1 : List.Forall₂ R as c₁) (h2 : List.Forall₂ R bs c₂) : List.Forall₂ R (as ++ bs) (c₁ ++ c₂) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem atLevels_eq {ls : List RawLevel} (lv : Name → Level ℓ) {k : Nat} (t : Expr ζ k 0)
    (hl : ls.length = k) : atLevels (ls.map (·.eval lv)) ⟨k, t⟩ = some t{rawLevels lv ls hl} := by
  have h : (ls.map (·.eval lv)).length = k := by simpa using hl
  simp only [atLevels, dite_eq_left h, argLevels_map lv ls hl]

theorem atLevels_length {ls : List (Level ℓ)} {x : Σ nl, Expr ζ nl 0} {e} (h : atLevels ls x = some e) :
    ls.length = x.1 := by
  unfold atLevels at h
  split at h
  · assumption
  · cases h

theorem World.tr_closed {B : Blocks Φ} (hB : B.Lawful) (w : World B) {ps : List Name} {t : Tree} {e}
    (h : trClosed B w.env w.place ps t = some e) {ls : List RawLevel} (hl : ls.length = ps.length) :
    w.tr (t.instL ps ls) = some (e{rawLevels w.lv ls hl}).wkClosed := by
  have := trClosed_use hB .refl (fun _ _ h => h) hl w.lv w.val t e h
  rwa [show e.map (Env.Prefix.refl : w.env.Prefix w.env).sigs = e from Expr.map_refl e] at this

theorem World.tr_constTerm {B : Blocks Φ} (w : World B) {c : Name} {us : List RawLevel} {k : Nat} {t : Expr w.ζ k 0}
    (h : constTerm B w.env w.place c = some ⟨k, t⟩) (e) (he : w.tr (.const c us) = some e) :
    ∃ hl : us.length = k, e = t{rawLevels w.lv us hl}.wkClosed := by
  have h1 : w.tr (.const c us) = (atLevels (us.map (·.eval w.lv)) ⟨k, t⟩).map (·.wkClosed) := by
    rw [← Option.bind_some (f := atLevels _), ← h]
    simp only [World.tr, go, interp, trConst, constTerm, Option.bind_assoc]
  rw [h1] at he
  obtain ⟨e', h2, rfl⟩ := Option.map_eq_some_iff.mp he
  have hl : us.length = k := by simpa using atLevels_length h2
  rw [atLevels_eq w.lv t hl] at h2
  cases h2
  exact ⟨hl, rfl⟩

theorem World.at_block (w : World (theBlocks Φ)) {c : Name} {b : RawBlock} (hd : Φ.decl (Φ.home c) = some (.block b))
    (hc : (w.place (Φ.home c)).isSome) : ∃ (ι : IndSig) (η : Head w.ζ (.inductive ι)),
      ReadsAt Φ w.env w.place b η ∧
      ∀ m, Φ.home m = Φ.home c → constTerm (theBlocks Φ) w.env w.place m = blockTerm w.env η b m := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨ι, η, h1, h2, _⟩ := w.builds.reads hi hd
  exact ⟨ι, η, h2, fun m hm => by simp [constTerm, hm, hi, h1, headTerm, hd, theBlocks]⟩

theorem typeOf_block {c : Name} {b : RawBlock} {ps A} (hd : Φ.decl (Φ.home c) = some (.block b))
    (ht : Φ.typeOf c = some (ps, A)) : ∃ m ∈ b.members, m.name = c ∧ m.params = ps ∧ m.type = A := by
  simp only [Table.typeOf, hd, Option.map_eq_some_iff] at ht
  obtain ⟨x, h1, h2⟩ := ht
  cases h2
  exact ⟨x, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, rfl, rfl⟩

def Table.NoAtoms (Φ : Table) : Prop := ∀ c b, Φ.decl c = some (.block b) → ∀ t ∈ b.trees, t.atoms = ∅

theorem closed_of_trClosed {B : Blocks Φ} {E : Env ζ} {pl ps t e} (h : trClosed B E pl ps t = some e) :
    t.atoms = ∅ := by
  unfold trClosed at h
  split at h
  · exact atoms_of_go _ _ _ _ h
  · cases h

theorem theBlocks_types (hP : Φ.NoAtoms) : ConstTypeLaw (theBlocks Φ) fun d => ∃ b, d = .block b := by
  rintro c _ ps A ls hd ⟨b, rfl⟩ ht hl
  obtain ⟨m, hm, rfl, rfl, rfl⟩ := typeOf_block hd ht
  have hA : m.type.atoms = ∅ := hP _ _ hd _ (List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  refine ⟨⟨by simp [Tree.atoms_instL _ _ _ hA], fun w h => ?_⟩, fun w h => ?_⟩
  · obtain ⟨_, _, hr, _⟩ := w.at_block hd (h _ rfl)
    obtain ⟨_, _, _, h2, _⟩ := hr.typed m hm
    rw [Tree.consts_instL Φ _ _ _ hA]
    exact trClosed_declared h2
  · obtain ⟨ι, η, hr, hc⟩ := w.at_block hd (h.1 _ rfl)
    obtain ⟨t, A', h1, h2, h3⟩ := hr.typed m hm
    have h4 := hc m.name rfl
    rw [h1] at h4
    refine ⟨_, _, ?_, w.tr_closed theBlocks_lawful (e := A') h2 hl,
      (h3.instLevel (rawLevels w.lv ls hl)).wkClosed⟩
    have : w.tr (.const m.name ls) = (atLevels (ls.map (·.eval w.lv)) ⟨_, t⟩).map (·.wkClosed) := by
      rw [← Option.bind_some (f := atLevels _), ← h4]
      simp only [World.tr, go, interp, trConst, constTerm, Option.bind_assoc]
    rw [this, atLevels_eq w.lv t hl]
    rfl

theorem recr_find {b : RawBlock} {r : Name} {R : Recursor} (hR : b.recs.find? (fun x => decide (x.name = r)) = some R)
    {k : ι.Cls} (hk : (Part.recr k).name b = some r) :
    b.recs.find? (fun R => (Part.recr k).name b = some R.name) = some R := by
  rw [← hR, hk]
  congr 1
  funext x
  simp [eq_comm]

theorem recTerm_iota {E : Env ζ} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : CtxWF E Γ) {η : Head ζ (.inductive ι)}
    {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)} {ℓ' : Nat}
    {ls : Fin ι.nlevels → Level ℓ'} {u : Level ℓ'} {us : Param ℓ' → Level ℓ}
    {vs : Param (ι.sigOf g).nlevels → Level ℓ} {before is ps fs : List (Expr ζ ℓ n)} {X}
    {r R : Expr ζ ℓ' 0} (hr : E[.nil] ⊢ r ≡ η.ruleTerm E ls u g s c : R)
    (hb : before.length = ι.nbefore) (hi : is.length = ι.ar ⟨g, s⟩) (hf : fs.length = (ι.sigOf g).nfields s c)
    (h : E[Γ] ⊢ appL (η.recTerm E ls u ⟨g, s⟩){us}.wkClosed
      (before ++ is ++ [appL ((η.grp E g).ctorTerm E s c){vs}.wkClosed (ps ++ fs)]) : X) :
    E[Γ] ⊢ appL (η.recTerm E ls u ⟨g, s⟩){us}.wkClosed
      (before ++ is ++ [appL ((η.grp E g).ctorTerm E s c){vs}.wkClosed (ps ++ fs)]) ≡
      appL r{us}.wkClosed (before ++ fs) : X := by
  have e1 : ∀ f : Expr ζ ℓ n, appL f (before ++ is) = f.apps (Fin.append (toFn before hb) (toFn is hi)) :=
    fun f => appL_append_eq f _ _ hb hi
  rw [appL_append, e1] at h ⊢
  change E[Γ] ⊢ .app _ _ : X at h
  obtain ⟨-, -, h2⟩ := (Head.rec_use' hE hΓ us h).1.right.recr_typed hE hΓ
  have h3 := Head.ctor_length hE hΓ vs h2
  have hp : ps.length = (ι.sigOf g).nparams := by simp [hf] at h3; exact h3
  have e2 : ∀ f : Expr ζ ℓ n, appL f (ps ++ fs) = f.apps (Fin.append (toFn ps hp) (toFn fs hf)) :=
    fun f => appL_append_eq f _ _ hp hf
  have e3 : ∀ f : Expr ζ ℓ n, appL f (before ++ fs) = f.apps (Fin.append (toFn before hb) (toFn fs hf)) :=
    fun f => appL_append_eq f _ _ hb hf
  rw [e2] at h ⊢
  rw [e3]
  exact Head.iota_use hE hΓ us hr h

theorem theBlocks_iota (hP : Φ.NoAtoms) : IotaLaw (theBlocks Φ) := by
  intro r k R u ls us before is ps fs hR hl hb his hf
  unfold Table.rule at hR
  split at hR
  · next b hd =>
    obtain ⟨R', h1, h2⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨u', h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4
    have hRb := List.mem_of_find?_eq_some h1
    obtain rfl : R.name = r := by simpa using List.find?_some h1
    have hu := List.mem_of_find?_eq_some h3
    obtain rfl : u.ctor = k := by simpa using List.find?_some h3
    have hA : u.rhs.atoms = ∅ := hP _ _ hd _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨R, hRb, List.mem_map.mpr ⟨u, hu, rfl⟩⟩))
    refine ⟨⟨?_, fun w h => ?_⟩, fun w hw a' T ha hT => ?_⟩
    · intro c h
      rw [Tree.atoms_apps, Tree.atoms_instL _ _ _ hA] at h
      obtain h | ⟨a, ha, h⟩ := h
      · cases h
      rw [Tree.atoms_apps]
      rcases List.mem_append.mp ha with ha | ha
      · exact .inr ⟨a, by simp [ha], h⟩
      · refine .inr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
        rw [Tree.atoms_apps]
        exact .inr ⟨a, by simp [ha], h⟩
    · intro c hc'
      rw [Tree.consts_apps, Tree.consts_instL Φ _ _ _ hA] at hc'
      rw [Tree.consts_apps] at h
      obtain hc' | ⟨a, ha, hc'⟩ := hc'
      · obtain ⟨_, _, hr, _⟩ := w.at_block hd (h _ (.inl rfl))
        obtain ⟨_, _, h5⟩ := hr.recs R hRb
        obtain ⟨_, _, _, _, _, _, _, h6, _⟩ := h5.rules u hu
        exact trClosed_declared (B := theBlocks Φ) h6 _ hc'
      · refine h c (.inr ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact ⟨a, by simp [ha], hc'⟩
        · refine ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
          rw [Tree.consts_apps]
          exact .inr ⟨a, by simp [ha], hc'⟩
    · obtain ⟨ι, η, hr, hc⟩ := w.at_block hd (hw.1 _ (by rw [Tree.consts_apps]; exact .inl rfl))
      obtain ⟨κ, hκ, hrec⟩ := hr.recs R hRb
      obtain ⟨c, x, rhs, Y, h5, h6, h7, h8, h9⟩ := hrec.rules u hu
      have hρ : constTerm (theBlocks Φ) w.env w.place R.name = some ⟨_, η.recTerm w.env x.1 x.2 κ⟩ := by
        rw [hc _ rfl, blockTerm_of (Φ.names_nodup hd) hκ, Part.term, recr_find h1 hκ, Option.bind_some, h5]
        rfl
      obtain ⟨ρ', as', h10, h11, rfl⟩ := go_apps _ _ _ _ _ _ ha
      obtain ⟨hl', rfl⟩ := w.tr_constTerm hρ _ h10
      obtain ⟨z, ms, rfl, h12, h13⟩ := forall₂_split h11
      obtain ⟨before', is', rfl, h14, h15⟩ := forall₂_split h12
      cases h13 with
      | cons h16 h17 =>
        cases h17
        obtain ⟨κ', bs', h18, h19, rfl⟩ := go_apps _ _ _ _ _ _ h16
        obtain ⟨hk', rfl⟩ := w.tr_constTerm (B := theBlocks Φ) h7 _ h18
        obtain ⟨ps', fs', rfl, h20, h21⟩ := forall₂_split h19
        refine ⟨_, apps_go _ _ _ (w.tr_closed theBlocks_lawful (e := rhs) h8 hl) (forall₂_join h14 h21), ?_⟩
        refine recTerm_iota w.builds.envWF w.ctxWF h9 (h14.length_eq ▸ hb.trans ?_)
          (h15.length_eq ▸ his.trans hrec.nindices) (h21.length_eq ▸ hf.trans h6) hT
        rw [hrec.nparams, hrec.nmotives, hrec.nminors]
  · cases hR

theorem Part.ctor_of {b : RawBlock} (hb : b.names.Nodup) {p : Part ι} {k : Ctor} (hk : k ∈ b.ctors)
    (h : p.name b = some k.name) : ∃ s c, p = .ctor s c := by
  unfold RawBlock.names at hb
  obtain ⟨h12, h3, hd3⟩ := List.nodup_append.mp hb
  obtain ⟨h1, h2, hd2⟩ := List.nodup_append.mp h12
  have hk' : k.name ∈ b.ctors.map (·.name) := List.mem_map.mpr ⟨k, hk, rfl⟩
  cases p with
  | type s =>
    obtain ⟨t, e1, e2⟩ := Option.map_eq_some_iff.mp h
    exact absurd e2 (hd2 _ (List.mem_map.mpr ⟨t, List.mem_of_getElem? e1, rfl⟩) _ hk')
  | ctor s c => exact ⟨s, c, rfl⟩
  | recr k' => exact absurd rfl (hd3 _ (List.mem_append_right _ hk') _ (List.mem_of_getElem? h))

theorem theBlocks_proj : ProjLaw (theBlocks Φ) := by
  rintro S b k i us ps fs hi hd ⟨k, hk, rfl, hkS⟩ hp
  have hmem : fs[i] ∈ ps ++ fs := List.mem_append_right _ (List.getElem_mem hi)
  refine ⟨.of_sub ?_ ?_, fun w hw a' T ha hT => ?_⟩
  · intro c hc
    exact .inr (by rw [Tree.consts_apps]; exact .inr ⟨_, hmem, hc⟩)
  · intro c hc
    change c ∈ (Tree.apps _ _).atoms
    rw [Tree.atoms_apps]
    exact .inr ⟨_, hmem, hc⟩
  · simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at ha
    obtain ⟨hS, e', he, rfl⟩ := ha
    obtain ⟨ι, η, hr, hc⟩ := w.at_block hd (canProj_declared hS)
    have hkb : k.name ∈ b.names := by
      simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hk, rfl⟩)
    have hkm : k.toConst ∈ b.members := by
      simp only [RawBlock.members, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hk, rfl⟩)
    obtain ⟨t, _, h1, _, _⟩ := hr.typed _ hkm
    have h2 := hc k.name (Φ.home_of_declares hd hkb)
    obtain ⟨p, h3, h4⟩ := blockTerm_part h1
    obtain ⟨s, c, rfl⟩ := Part.ctor_of (Φ.names_nodup hd) hk h3
    obtain ⟨κ', as', h5, h6, rfl⟩ := go_apps _ _ _ _ _ _ he
    obtain ⟨hl, rfl⟩ := w.tr_constTerm (h2.trans (h1.trans (h4.symm.trans rfl))) _ h5
    obtain ⟨ps', fs', rfl, h7, h8⟩ := forall₂_split h6
    have hE := w.builds.envWF
    obtain ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := hT.proj_typed hE
    have h9 := Head.ctor_length hE w.ctxWF _ hm
    have hp' : ps'.length = ι.nparams := h7.length_eq ▸ hp.trans hr.shape.nparams
    have hf' : fs'.length = ι.nfields s c := by simp [hp'] at h9; exact h9
    have hi' : i < fs'.length := h8.length_eq ▸ hi
    refine ⟨fs'[i], h8.get hi hi', ?_⟩
    have e : ∀ f : Expr w.ζ w.ℓ w.n, appL f (ps' ++ fs') = f.apps (Fin.append (toFn ps' hp') (toFn fs' hf')) :=
      fun f => appL_append_eq f _ _ hp' hf'
    rw [e] at hT ⊢
    have h10 := Defeq.proj_congr_defeq hE hT fun h => Head.ctor_use hE w.ctxWF _ h
    exact h10.trans (WHRed.proj_defeq (f := ⟨i, hf' ▸ hi'⟩) hE w.ctxWF h10.right)

end Soulgem
