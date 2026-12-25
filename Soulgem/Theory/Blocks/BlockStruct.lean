module

public import Soulgem.Theory.Blocks.ClosedStruct
public import Soulgem.Theory.Blocks.BlockLaws
public import Soulgem.Theory.Typing.QuotType
public import Soulgem.Theory.Blocks.Placed

/-! What the kernel's rules for structures, constructors and K ask of the translation of blocks. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

private theorem sigma_typed {ζ : Sigs} {E : Env ζ} {x y : Σ k, Expr ζ k 0} (h : x = y)
    (hx : ∃ T, E[.nil] ⊢ x.2 : T) : ∃ T, E[.nil] ⊢ y.2 : T := h ▸ hx

theorem World.const_tr (w : World (theBlocks Φ)) {c : Name} {k : Nat} {t : Expr w.ζ k 0} {ls : List RawLevel}
    (h : constTerm (theBlocks Φ) w.env w.place c = some ⟨k, t⟩) (hl : ls.length = k) :
    w.tr (.const c ls) = some t{rawLevels w.lv ls hl}.wkClosed := by
  have : w.tr (.const c ls) = (atLevels (ls.map (·.eval w.lv)) ⟨_, t⟩).map (·.wkClosed) := by
    rw [← Option.bind_some (f := atLevels _), ← h]
    simp only [World.tr, go, interp, trConst, constTerm, Option.bind_assoc]
  rw [this, atLevels_eq w.lv _ hl]
  rfl

theorem RawLevel.eval_own {ps : List Name} {ℓ ℓ' : Nat} (hl : ps.length = ℓ) (lv : Name → Level ℓ') {l : RawLevel}
    (h : l.levelsIn ps) : l.eval lv = (l.eval (levelAt ps : Name → Level ℓ)){(fun i => lv (ps[i.val]'(hl ▸ i.isLt)) : Param ℓ → Level ℓ')} := by
  subst hl
  induction l with
  | zero => simp [RawLevel.eval]
  | succ a ih => simp [RawLevel.eval, ← ih h]
  | max a b iha ihb | imax a b iha ihb =>
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at h
    simp [RawLevel.eval, ← iha h.1, ← ihb h.2]
  | param u =>
    have h : u ∈ ps := by simpa [RawLevel.levelsIn] using h
    have h1 : ps.idxOf u < ps.length := List.idxOf_lt_length_iff.mpr h
    simp [RawLevel.eval, levelAt, h1]

def IndType.flag (f : Bool → Bool → Bool → Bool) (t : IndType) : Prop :=
  match t.flags with
  | .v310 _ => False
  | .v320 _ k p e _ => f k p e

theorem lam_body {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Θ : Ctx ζ ℓ n m} {e : Expr ζ ℓ m} {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ Θ.lam e : T) : ∃ t, E[Γ ++ Θ] ⊢ e : t := by
  induction Θ generalizing T with
  | nil => exact ⟨T, h⟩
  | snoc Θ A ih =>
    obtain ⟨_, h1⟩ := ih (e := .lam A e) h
    obtain ⟨t, _, h2, _⟩ := h1.lam_inv
    exact ⟨t, h2⟩

theorem recr_allowed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {Γ : Ctx ζ ℓ 0 n} {F : Eliminator ζ ℓ n ι} {k : ι.Cls} {is maj t}
    (h : E[Γ] ⊢ F.apply k is maj : t) : (F.args.block E).RecAllowed F.level := by
  obtain ⟨⟨⟩⟩ := F
  have .recr _ hη _ _ hu ha _ _ _ _ _ := h.generation
  dsimp only at hη hu
  subst hη hu
  exact ha

section
variable {ζ : Sigs} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι} {b : RawBlock} {t : IndType} {s : Fin ι.nsorts}

theorem recTerm_large {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level (ι.nlevels + 1)} {i} {k : ι.Cls} {T}
    (h : E[.nil] ⊢ η.recTerm E ls (.param i) k : T) : (E.get η).block.LargeElim := by
  obtain ⟨_, h⟩ := lam_body h
  exact (recr_allowed h).resolve_right fun (h : Level.param i = .zero) => by simpa using congrArg (Level.eval fun _ => 1) h

theorem LargeElim.small (h : I.LargeElim) (hc : ι.nctors s = 1) (hi : ι.nindices s = 0)
    (hl : ∀ s c f, I.LevelOK (I.types.fieldLevel s c f)) : SmallFields I s := by
  refine ⟨hc, hi, fun c f => ?_⟩
  rcases h.2 with h | ⟨-, -, -, h⟩
  · exact (hl s c f).resolve_left fun h0 => by rw [h0] at h; simpa using h fun _ => 0
  · exact (h s c f).resolve_right fun ⟨i, _⟩ => by have : i.val < ι.nindices s := i.isLt; omega

theorem FlagsOK.eta (h : FlagsOK E I b t s) (he : t.flag fun _ p e => p && e) : ι.eta s = true := by
  unfold FlagsOK at h
  unfold IndType.flag at he
  split at h
  · next hf => rw [hf] at he; exact he.elim
  · next hf => rw [hf] at he; exact h.1.trans (Bool.and_eq_true_iff.mp he).2

theorem FlagsOK.small (h : FlagsOK E I b t s) (hp : t.flag fun _ p _ => p) : SmallFields I s := by
  unfold FlagsOK at h
  unfold IndType.flag at hp
  split at h
  · next hf => rw [hf] at hp; exact hp.elim
  · next hf => rw [hf] at hp; exact h.2.2.2.2.1 hp

theorem FlagsOK.isK (h : FlagsOK E I b t s) (hp : t.flag fun k _ _ => k) :
    I.level = .zero ∧ ι.nctors s = 1 ∧ ∀ c, ι.nfields s c = 0 := by
  unfold FlagsOK at h
  unfold IndType.flag at hp
  split at h
  · next hf => rw [hf] at hp; exact hp.elim
  · next hf => rw [hf] at hp; exact h.2.2.2.2.2.1 hp

theorem SmallFields.projAllowed (h : SmallFields I s) {ℓ : Nat} (us : Fin ι.nlevels → Level ℓ) (c)
    (f : Fin (ι.nfields s c)) : I.ProjAllowed s c f us := by
  intro hz g _
  have h := h.2.2 c g
  rw [hz] at h
  rw [show I.types.fieldLevel s c g = .zero from le_antisymm h fun _ => Nat.zero_le _]
  rfl

theorem FlagsOK.proj (h : FlagsOK E I b t s) (hp : t.flags.projects) (hs : ι.nctors s = 1 ∧ ι.nindices s = 0) : ι.proj s = true := by
  unfold FlagsOK at h
  split at h
  · exact h.2.1.mpr hs
  · next hf => rw [hf] at hp; exact h.2.1.trans hp

theorem SmallFields.projectible (h : SmallFields I s) (hp : ι.proj s = true) (c : Fin (ι.nctors s)) : Projectible ι s c :=
  ⟨fun d => Fin.ext (by have := h.1; have := d.isLt; have := c.isLt; omega), fun i => by have := h.2.1; have := i.isLt; omega, hp⟩

end

def IndType.Ends (b : RawBlock) (t : IndType) (l : RawLevel) : Prop :=
  ∃ g, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l)

def IndType.Small (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun _ p _ => p) ∨ (b.ctorsOf t.name).length = 1 ∧ t.nindices = 0 ∧
    ((∃ l, t.Ends b l ∧ ¬ LevelEq l .zero) ∨ ∃ R ∈ b.recs, R.params.length = t.params.length + 1)

def IndType.HasEta (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun _ p e => p && e) ∨ (∃ r, t.flags = .v310 r) ∧ t.isRec = false ∧ t.Small b

def IndType.KLike (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun k _ _ => k) ∨ ∃ l, t.Ends b l ∧ LevelEq l .zero

theorem IndType.HasEta.small {b : RawBlock} {t : IndType} : t.HasEta b → t.Small b
  | .inr h => h.2.2
  | .inl h => .inl (by unfold IndType.flag at h ⊢; split at h <;> simp_all)

theorem IndType.HasEta.projects {b : RawBlock} {t : IndType} : t.HasEta b → t.flags.projects
  | .inr ⟨⟨r, h⟩, _⟩ => by rw [h]; rfl
  | .inl h => by unfold IndType.flag at h; split at h <;> simp_all [Flags.projects]

theorem World.at_type (w : World (theBlocks Φ)) {S : Name} {b : RawBlock} {t : IndType}
    (hd : Φ.decl (Φ.home S) = some (.block b)) (ht : t ∈ b.types) (hS : t.name = S)
    (hw : (w.place (Φ.home S)).isSome) :
    ∃ (ι : IndSig) (η : Head w.ζ (.inductive ι)) (s : Fin ι.nsorts), Shape b ι ∧
      ((t.Small b → SmallFields (w.env.get η).block s) ∧ (t.HasEta b → ι.eta s = true ∧ ι.proj s = true) ∧
        (t.KLike b → (w.env.get η).block.level = .zero)) ∧ (b.ctorsOf S).length = ι.nctors s ∧
      constTerm (theBlocks Φ) w.env w.place S = some ⟨_, η.formerTerm w.env s⟩ ∧
      (∃ T, w.env[.nil] ⊢ η.formerTerm w.env s : T) ∧
      ∀ k ∈ b.ctors, k.induct = S → ∃ c : Fin (ι.nctors s), k.nfields = ι.nfields s c ∧
        constTerm (theBlocks Φ) w.env w.place k.name = some ⟨_, η.ctorTerm w.env s c⟩ ∧
        ∃ T, w.env[.nil] ⊢ η.ctorTerm w.env s c : T := by
  subst hS
  obtain ⟨ζ₀, E₀, pl₀, pre, ι, I, η, ⟨hr, -, hc⟩, hI, hX, -, -⟩ := w.builds.placed hd hw
  obtain ⟨i, hi, hit⟩ := List.getElem_of_mem ht
  let s : Fin ι.nsorts := ⟨i, hr.shape.types ▸ hi⟩
  have hs : b.types[s.val]? = some t := by rw [← hit]; exact List.getElem?_eq_getElem hi
  have hn := Φ.names_nodup hd
  have term {p : Part ι} {m : Const} (hm : m ∈ b.members) (hp : p.name b = some m.name) {x}
      (hx : p.term w.env η b = some x) : blockTerm w.env η b m.name = some x ∧ ∃ T, w.env[.nil] ⊢ x.2 : T := by
    have h1 := (blockTerm_of hn hp w.env η).trans hx
    obtain ⟨e, A', h2, _, h3⟩ := hr.typed m hm
    exact ⟨h1, sigma_typed (Option.some.inj (h2.symm.trans h1)) ⟨A', h3⟩⟩
  obtain ⟨h1, h2, h3⟩ := hr.shape.ctors s t hs
  have hts := term (p := .type s) (m := t.toConst)
    (by simp only [RawBlock.members, List.mem_append, List.mem_map]; exact .inl (.inl ⟨t, ht, rfl⟩))
    (by simp [Part.name, hs]) rfl
  have htn : t.name ∈ b.names := by
    simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inl ⟨t, ht, rfl⟩)
  have ends : ∀ l, t.Ends b l → (LevelEq l .zero ↔ (w.env.get η).block.level = .zero) := by
    rintro l ⟨g, h4⟩
    rw [hr.shape.nparams, h1] at h4
    obtain ⟨h5, h6⟩ := hX.spelled s t g l hs h4
    have h7 : (w.env.get η).block.level = I.level := by rw [hI]; rfl
    rw [h7]
    refine ⟨fun h => by rw [← h6, h]; rfl, fun hz _ lv => ?_⟩
    obtain ⟨_, r, _, r1, r2, -⟩ := hX.types s t hs
    rw [r1, Option.bind_some] at h4
    unfold readAt at r2
    split at r2
    · next h8 =>
      rw [RawLevel.eval_own h8.2.2 lv (by have := Tree.cut_levelsIn h4 h8.1; exact this), h6, hz]
      simp [RawLevel.eval]
    · cases r2
  have small : t.Small b → SmallFields (w.env.get η).block s := by
    rintro (h | ⟨h4, h5, ⟨l, h6, h7⟩ | ⟨R, hR, h6⟩⟩)
    · exact (hr.flags s t hs).small h
    · exact ⟨h2 ▸ h4, h1 ▸ h5, fun c f =>
        ((w.builds.envWF.entryWF η).block.levelOK s c f).resolve_left fun h => h7 ((ends l h6).mpr h)⟩
    · refine LargeElim.small ?_ (h2 ▸ h4) (h1 ▸ h5) (w.builds.envWF.entryWF η).block.levelOK
      have ht' := (hr.typed t.toConst (by simp only [RawBlock.members, List.mem_append, List.mem_map]; exact .inl (.inl ⟨t, ht, rfl⟩)))
      obtain ⟨_, _, e1, -, -⟩ := ht'
      have e1 : ι.nlevels = t.params.length := congrArg Sigma.fst (Option.some.inj (hts.1.symm.trans e1))
      obtain ⟨k, hk, -⟩ := hr.recs R hR
      obtain ⟨u, U, e2, -, e3⟩ := hr.typed R.toConst (by simp only [RawBlock.members, List.mem_append, List.mem_map]; exact .inr ⟨R, hR, rfl⟩)
      have e2 := (blockTerm_of hn hk w.env η).symm.trans e2
      obtain ⟨R', -, e2⟩ := Option.bind_eq_some_iff.mp e2
      obtain ⟨x, e4, e2⟩ := Option.map_eq_some_iff.mp e2
      have e5 : R'.params.length = ι.nlevels + 1 := (congrArg Sigma.fst e2).trans (h6.trans (by rw [e1]))
      obtain ⟨T, e6⟩ := sigma_typed e2.symm ⟨U, e3⟩
      generalize R'.params.length = nl at *
      subst e5
      simp only [recLevels, dite_true, Option.some.injEq] at e4
      subst e4
      exact recTerm_large e6
  have eta : t.HasEta b → ι.eta s = true ∧ ι.proj s = true := by
    refine fun he => ⟨?_, (hr.flags s t hs).proj he.projects ⟨(small he.small).1, (small he.small).2.1⟩⟩
    revert he
    rintro (h | ⟨⟨r, h4⟩, h5, h6⟩)
    · exact (hr.flags s t hs).eta h
    · have h7 := hr.flags s t hs
      unfold FlagsOK at h7
      rw [h4] at h7
      exact h7.1.mpr ⟨h5, small h6⟩
  have isK : t.KLike b → (w.env.get η).block.level = .zero := by
    rintro (h | ⟨l, h4, h5⟩)
    · exact ((hr.flags s t hs).isK h).1
    · exact (ends l h4).mp h5
  refine ⟨ι, η, s, hr.shape, ⟨small, eta, isK⟩, h2, (hc _ htn).trans hts.1, hts.2, fun k hk hkS => ?_⟩
  have hkc : k ∈ b.ctorsOf t.name := List.mem_filter.mpr ⟨hk, by simpa using hkS⟩
  obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hkc
  let c : Fin (ι.nctors s) := ⟨j, h2 ▸ hj⟩
  have hcj : (b.ctorsOf t.name)[c.val]? = some k := by rw [← hjk]; exact List.getElem?_eq_getElem hj
  have hkn : k.name ∈ b.names := by
    simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hk, rfl⟩)
  have hks := term (p := .ctor s c) (m := k.toConst)
    (by simp only [RawBlock.members, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hk, rfl⟩))
    (by simp [Part.name, hs, hcj]) rfl
  exact ⟨c, (h3 c k hcj).1, (hc _ hkn).trans hks.1, hks.2⟩

theorem World.at_former (w : World (theBlocks Φ)) {S : Name} {ls : List RawLevel} {as : List Tree} {ι : IndSig}
    {η : Head w.ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hS : constTerm (theBlocks Φ) w.env w.place S = some ⟨_, η.formerTerm w.env s⟩) {A}
    (hA : w.tr (.apps (.const S ls) as) = some A) (ht : w.env[w.Γ] ⊢ A typ) :
    ∃ (hl : ls.length = ι.nlevels) (ps is : List (Expr w.ζ w.ℓ w.n)) (hp : ps.length = ι.nparams)
      (hi : is.length = ι.nindices s), List.Forall₂ (fun a a' => w.tr a = some a') as (ps ++ is) ∧
      w.env[w.Γ] ⊢ A ≡ .ind η s (rawLevels w.lv ls hl) (toFn ps hp) (toFn is hi) :
        .sort (w.env.get η).block.level{rawLevels w.lv ls hl} ∧
      ∀ p, w.env[w.Γ] ⊢ toFn ps hp p : (w.env.get η).block.paramType (rawLevels w.lv ls hl) (toFn ps hp) p := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨f, as', h1, h2, rfl⟩ := go_apps _ _ _ _ _ _ hA
  obtain ⟨hl, rfl⟩ := w.tr_constTerm hS _ h1
  obtain ⟨u, ht⟩ := ht
  have h := Head.former_length hE hΓ ht
  obtain ⟨ps, is, rfl, hp, hi⟩ : ∃ ps is, as' = ps ++ is ∧ ps.length = ι.nparams ∧ is.length = ι.nindices s :=
    ⟨_, _, (List.take_append_drop ι.nparams as').symm, by simp [h], by simp [h]⟩
  refine ⟨hl, ps, is, hp, hi, h2, ?_⟩
  rw [appL_append_eq _ _ _ hp hi] at ht ⊢
  have h3 := Head.former_use hE hΓ _ ht
  obtain ⟨h4, h5⟩ := Defeq.ind_typed (a := ⟨η, _, _⟩) hE h3.right
  exact ⟨(h3.symm.retype hE hΓ (Defeq.indDF (a₁ := ⟨η, _, _⟩) (a₂ := ⟨η, _, _⟩) rfl rfl h4 h5)).symm, h4⟩

theorem World.ctor_params (w : World (theBlocks Φ)) {k : Name} {ls : List RawLevel} {ps : List Tree} {ι : IndSig}
    {η : Head w.ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hk : constTerm (theBlocks Φ) w.env w.place k = some ⟨_, η.ctorTerm w.env s c⟩)
    (hT : ∃ T, w.env[.nil] ⊢ η.ctorTerm w.env s c : T)
    (hl : ls.length = ι.nlevels) {ps' : List (Expr w.ζ w.ℓ w.n)} (hp : ps'.length = ι.nparams)
    (h : List.Forall₂ (fun a a' => w.tr a = some a') ps ps')
    (ht : ∀ p, w.env[w.Γ] ⊢ toFn ps' hp p : (w.env.get η).block.paramType (rawLevels w.lv ls hl) (toFn ps' hp) p) :
    w.tr (.apps (.const k ls) ps) = some ((η.ctorTerm w.env s c){rawLevels w.lv ls hl}.wkClosed.apps (toFn ps' hp)) ∧
      ∃ X, w.env[w.Γ] ⊢ (η.ctorTerm w.env s c){rawLevels w.lv ls hl}.wkClosed.apps (toFn ps' hp) : X := by
  obtain ⟨T, hT⟩ := hT
  refine ⟨?_, Head.ctor_params w.builds.envWF w.ctxWF ht hT⟩
  rw [← appL_eq_apps]
  exact apps_go _ _ _ (w.const_tr hk hl) h

section
variable {S : Name} {b : RawBlock} {t : IndType} {k : Ctor} (hd : Φ.decl (Φ.home S) = some (.block b))
  (ht : t ∈ b.types) (hS : t.name = S) (hk : k ∈ b.ctors) (hkS : k.induct = S)

include hd hk in
theorem ctor_home' : Φ.home k.name = Φ.home S :=
  Φ.home_of_declares hd (c := k.name) (by
    change _ ∈ b.names
    simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hk, rfl⟩))

include hd ht hS hk hkS

theorem theBlocks_struct (hf : t.HasEta b) (w : World (theBlocks Φ)) {ls : List RawLevel} {ps : List Tree}
    (hw : w.Sat (.apps (.const S ls) ps)) {A} (hA : w.tr (.apps (.const S ls) ps) = some A) (hty : w.env[w.Γ] ⊢ A typ) :
    ps.length = b.nparams ∧ ∃ m, w.tr (.apps (.const k.name ls) ps) = some m ∧ (∃ T, w.env[w.Γ] ⊢ m : T) ∧
      (∀ i a D C, w.env[w.Γ] ⊢ a : A → w.env[w.Γ] ⊢ m.chain a i : .forallE D C →
        i < k.nfields ∧ w.env[w.Γ] ⊢ .proj i a : D) ∧
      (∀ a, w.env[w.Γ] ⊢ a : A → w.env[w.Γ] ⊢ a ≡ m.chain a k.nfields : A) := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  have hpl : (w.place (Φ.home S)).isSome := hw.1 _ (by rw [Tree.consts_apps]; exact .inl rfl)
  obtain ⟨ι, η, s, hsh, hfl, -, h1, -, h2⟩ := w.at_type hd ht hS hpl
  obtain ⟨c, h3, h4, h5⟩ := h2 k hk hkS
  have hsm := hfl.1 hf.small
  obtain ⟨hl, as', is, hlen', hi, h6, h7, h8⟩ := w.at_former h1 hA hty
  obtain rfl : is = [] := List.length_eq_zero_iff.mp (hi.trans hsm.2.1)
  rw [List.append_nil] at h6
  have hp := hsm.projectible (hfl.2.1 hf).2 c
  obtain ⟨h9, h10⟩ := w.ctor_params h4 h5 hl hlen' h6 h8
  obtain ⟨T, h5⟩ := h5
  have hA' : ∀ {a}, w.env[w.Γ] ⊢ a : A → w.env[w.Γ] ⊢ a : .ind η s (rawLevels w.lv ls hl) (toFn as' hlen') hp.indices :=
    fun h => .defeqDF (by rw [hp.indices_eq (toFn [] hi)]; exact h7) h
  have hw' := fun f => hsm.projAllowed (rawLevels w.lv ls hl) c f
  refine ⟨by rw [h6.length_eq, hlen', hsh.nparams], _, h9, h10, fun i a D C ha hc => ?_, fun a ha => ?_⟩
  · rw [h3]
    exact Head.chain_field hE hΓ h8 h5 hp hw' (hA' ha) hc
  · rw [h3]
    exact (Head.chain_eta hE hΓ h8 h5 hp hw' (hA' ha) (hfl.2.1 hf).1).retype hE hΓ ha

theorem theBlocks_kLike (hf : t.KLike b) (w : World (theBlocks Φ)) {ls : List RawLevel} {as : List Tree}
    (hw : w.Sat (.apps (.const S ls) as)) {A} (hA : w.tr (.apps (.const S ls) as) = some A)
    (hty : w.env[w.Γ] ⊢ A typ) :
    w.env[w.Γ] ⊢ A : .prop ∧ w.IsTyped (.apps (.const k.name ls) (as.take b.nparams)) := by
  have hpl : (w.place (Φ.home S)).isSome := hw.1 _ (by rw [Tree.consts_apps]; exact .inl rfl)
  obtain ⟨ι, η, s, hsh, hfl, -, h1, -, h2⟩ := w.at_type hd ht hS hpl
  obtain ⟨c, h3, h4, h5⟩ := h2 k hk hkS
  have hz := hfl.2.2 hf
  obtain ⟨hl, ps', is, hp, hi, h6, h7, h8⟩ := w.at_former h1 hA hty
  refine ⟨?_, ?_⟩
  · have := h7.left
    rw [hz] at this
    exact this
  · obtain ⟨h9, X, h10⟩ := w.ctor_params (ps := as.take b.nparams) h4 h5 hl hp
      (by have := List.forall₂_take b.nparams h6; rwa [hsh.nparams, ← hp, List.take_left, hp, ← hsh.nparams] at this) h8
    exact ⟨_, X, h9, h10⟩

end

end Soulgem
