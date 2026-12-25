module

public import Soulgem.Theory.Blocks.Agree
public import Soulgem.Theory.Blocks.Check
public import Soulgem.Theory.Blocks.Krfl
public import Metalean.Injectivity.Identity
public import Metalean.Typing.Inductive.Positive.Sound
import all Init.Prelude

/-! A block that reads one of the five fixed records is the block of the theory. -/

@[expose] public section

namespace Soulgem

set_option maxRecDepth 20000

open Metalean

variable {ζ : Sigs} {Φ : Table} {E : Env ζ} {pl : Place}

theorem natBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E natBlock where
  params := .nil
  indices _ := .nil
  fields
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .var (v := 0) .sortDF
  levelOK _ _ _ := .inr le_rfl
  targets _ _ i := i.elim0
  insts g := g.elim0
  levels g := g.elim0
  positive
    | some g => g.elim0
    | none => .mk (fun _ _ _ => .recur ⟨none, (0 : Fin 1)⟩ (fun i : Fin 0 => i.elim0)) (fun
        | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => Inductive.Pos.type (I := natBlock) (0 : Fin 1) ⟨none, (0 : Fin 1)⟩
            (fun i : Fin 0 => i.elim0) (.var (v := (0 : Fin 1)) .sortDF) rfl (fun i : Fin 0 => i.elim0))
        (fun _ _ i => i.elim0) (fun _ _ _ => .recur fun i : Fin 0 => i.elim0)
  eta _ h := nomatch h

theorem falseBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E falseBlock where
  params := .nil
  indices _ := .nil
  fields _ c := c.elim0
  levelOK _ c := c.elim0
  targets _ c := c.elim0
  insts g := g.elim0
  levels g := g.elim0
  positive
    | some g => g.elim0
    | none => .mk (fun _ c => c.elim0) (fun _ c => c.elim0) (fun _ c => c.elim0) (fun _ c => c.elim0)
  eta _ h := nomatch h

theorem FlagsOK.here {ι : IndSig} {I : Inductive ζ ι} {b : RawBlock} {t : IndType} {s : Fin ι.nsorts} :
    FlagsOK (E.snoc (.inductive I)) ((E.snoc (.inductive I)).get .here).block b t s ↔ FlagsOK E I b t s := by
  rw [Env.get_here, Entry.block_map]
  have hg : ProofFields (E.snoc (.inductive I)) (I.map (Env.Prefix.step (E₁ := E) (entry := .inductive I) .refl).sigs) ↔ ProofFields E I :=
    forall_congr' fun g => by rw [← Inductive.group_map I _ g]; exact Iff.rfl
  change FlagsOK _ (I.map (Env.Prefix.step (E₁ := E) (entry := .inductive I) .refl).sigs) b t s ↔ _
  unfold FlagsOK SmallFields DataElim
  simp only [hg]
  exact Iff.rfl

theorem some_eq {α : Type _} (a : α) {x : Option α} {k : α} (h : x = some a) (h' : x = some k) : a = k := Option.some.inj (h.symm.trans h')

structure Half (Φ : Table) (E : Env ζ) (pl : Place) (b : RawBlock) (x : Σ ι, Inductive ζ ι) : Prop where
  head : ∃ t, b.types[0]? = some t
  shape : Shape b x.1
  exact : Exact Φ E pl b x.2
  flags : ∀ (s : Fin x.1.nsorts) t, b.types[s.val]? = some t → FlagsOK E x.2 b t s

theorem Half.agree (hE : EnvWF E) {b} {ι ι' : IndSig} {I : Inductive ζ ι} {I' : Inductive ζ ι'}
    (h : Half Φ E pl b ⟨ι, I⟩) (hw : InductiveWF E I) (h' : Half Φ E pl b ⟨ι', I'⟩) (hw' : InductiveWF E I') :
    ∃ (ind : (s : Fin ι.nsorts) → Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)) (m : Nat)
      (insts : Fin m → IndSig) (inst : _) (forms : _), (⟨ι', I'⟩ : Σ ι, Inductive ζ ι) =
      ⟨.mk ι.nlevels ι.nparams ι.types ι.eta ι.proj ι.elim insts, ⟨I.params, { I.types with indices := ind }, inst, forms⟩⟩ ∧
      ∀ (s : Fin ι.nsorts) t g l, b.types[s.val]? = some t →
        ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l) → I.indices s = ind s := by
  obtain ⟨nl, np, ⟨ns, ni, nc, nf⟩, eta, proj, elim, insts⟩ := ι
  obtain ⟨nl', np', ⟨ns', ni', nc', nf'⟩, eta', proj', elim', insts'⟩ := ι'
  have S := h.shape
  have S' := h'.shape
  obtain rfl : nl = nl' := S.levels.symm.trans S'.levels
  obtain rfl : np = np' := S.nparams.symm.trans S'.nparams
  obtain rfl : ns = ns' := S.types.symm.trans S'.types
  have ty (s : Fin ns) : ∃ t, b.types[s.val]? = some t :=
    ⟨_, List.getElem?_eq_getElem (by have := S.types; have := s.isLt; simp_all)⟩
  obtain rfl : ni = ni' := funext fun s => by
    obtain ⟨t, ht⟩ := ty s
    exact (S.ctors s t ht).1.symm.trans (S'.ctors s t ht).1
  obtain rfl : nc = nc' := funext fun s => by
    obtain ⟨t, ht⟩ := ty s
    exact (S.ctors s t ht).2.1.symm.trans (S'.ctors s t ht).2.1
  have ct (s : Fin ns) (c : Fin (nc s)) : ∃ t k, b.types[s.val]? = some t ∧ (b.ctorsOf t.name)[c.val]? = some k := by
    obtain ⟨t, ht⟩ := ty s
    exact ⟨t, _, ht, List.getElem?_eq_getElem (by have := (S.ctors s t ht).2.1; have := c.isLt; simp_all)⟩
  obtain rfl : nf = nf' := funext fun s => funext fun c => by
    obtain ⟨t, k, ht, hk⟩ := ct s c
    exact ((S.ctors s t ht).2.2 c k hk).1.symm.trans ((S'.ctors s t ht).2.2 c k hk).1
  obtain ⟨P, ⟨ind, lv, flv, fty, tgt⟩, inst, forms⟩ := I
  obtain ⟨P', ⟨ind', lv', flv', fty', tgt'⟩, inst', forms'⟩ := I'
  have h0 := h.head
  obtain rfl : P = P' := by
    obtain ⟨t, ht⟩ := h0
    obtain ⟨f, r, h1, h2⟩ := h.exact.params t ht
    obtain ⟨f', r', h1', h2'⟩ := h'.exact.params t ht
    rw [h1] at h1'; cases h1'
    rw [h2] at h2'
    exact (pi_inj (Option.some.inj h2')).1
  have key (s : Fin ns) : lv = lv' ∧ E[P] ⊢ (ind s).pi (.sort lv) ≡ (ind' s).pi (.sort lv') typ := by
    obtain ⟨t, ht⟩ := ty s
    obtain ⟨f, r, A, h1, h2, h3⟩ := h.exact.types s t ht
    obtain ⟨f', r', A', h1', h2', h3'⟩ := h'.exact.types s t ht
    rw [h1] at h1'; cases h1'
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    have hc : E[P ++ ind s] ⊢ ok := (hw.indicesTele s).appendCtxWF hw.paramTele.ctxWF
    have h4 : E[P] ⊢ (ind s).pi (.sort lv) ≡ (ind' s).pi (.sort lv') typ := h3.symm.trans h3'
    exact ⟨(TypeEq.pi_result hE hc h4).sort_inj hE hc, h4⟩
  obtain rfl : lv = lv' := by
    obtain ⟨t, ht⟩ := h0
    have : 0 < ns := by
      have := (List.getElem?_eq_some_iff.mp ht).1
      have := S.types
      simp_all
    exact (key ⟨0, this⟩).1
  have hi := fun s => (key s).2
  have key (s : Fin ns) (c : Fin (nc s)) : fty s c = fty' s c ∧ tgt s c = tgt' s c := by
    obtain ⟨t, k, ht, hk⟩ := ct s c
    obtain ⟨f, r, Θ, h1, _, h2⟩ := h.exact.ctors s c t k ht hk
    obtain ⟨f', r', Θ', h1', _, h2'⟩ := h'.exact.ctors s c t k ht hk
    rw [h1] at h1'; cases h1'
    rw [h2] at h2'
    obtain ⟨e1, e2⟩ := pi_inj (Option.some.inj h2')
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
  have hr (s : Fin ns) : eta s = eta' s ∧ proj s = proj' s ∧ elim = elim' := by
    obtain ⟨t, ht⟩ := ty s
    have e := h.flags s t ht
    have e' := h'.flags s t ht
    cases hf : t.flags with
    | v310 =>
      simp only [FlagsOK, hf] at e e'
      exact ⟨Bool.eq_iff_iff.mpr (e.1.trans e'.1.symm), Bool.eq_iff_iff.mpr (e.2.1.trans e'.2.1.symm), e.2.2.trans e'.2.2.symm⟩
    | v320 =>
      simp only [FlagsOK, hf] at e e'
      exact ⟨e.1.trans e'.1.symm, e.2.1.trans e'.2.1.symm, e.2.2.1.trans e'.2.2.1.symm⟩
  obtain rfl : eta = eta' := funext fun s => (hr s).1
  obtain rfl : proj = proj' := funext fun s => (hr s).2.1
  obtain rfl : elim = elim' := by
    obtain ⟨t, ht⟩ := h0
    exact (hr ⟨0, by have := (List.getElem?_eq_some_iff.mp ht).1; have := S.types; simp_all⟩).2.2
  exact ⟨ind', _, insts', inst', forms', rfl, fun s t g l ht hs =>
    (pi_inj (Option.some.inj ((h.exact.spelled s t g l ht hs).1.symm.trans (h'.exact.spelled s t g l ht hs).1))).1⟩

theorem Reads.half {c b x} (h : Reads Φ E pl c b x) : Half Φ E pl b x :=
  ⟨Option.map_eq_some_iff.mp h.head |>.imp fun _ h => h.1, h.at_.shape, h.exact, fun s t ht => FlagsOK.here.mp (h.at_.flags s t ht)⟩

theorem no_insts {ι : IndSig} (h : ι.nmotives = ι.nsorts) (hs : ∀ g, 0 < (ι.insts g).nsorts) (g : Fin ι.ninsts) : False := by
  have h1 : (List.finRange ι.nsorts).map (fun s => (⟨none, s⟩ : ι.Cls)) ++ [(⟨some g, ⟨0, hs g⟩⟩ : ι.Cls)] ⊆ ι.classes :=
    fun k _ => ι.mem_classes k
  have h2 : ((List.finRange ι.nsorts).map (fun s => (⟨none, s⟩ : ι.Cls)) ++ [(⟨some g, ⟨0, hs g⟩⟩ : ι.Cls)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map (fun a b h => by cases h; rfl) (List.nodup_finRange _), by simp, ?_⟩
    simp only [List.mem_map, List.mem_singleton]
    rintro _ ⟨s, _, rfl⟩ _ rfl h
    cases h
  have h3 := h2.length_le_of_subset h1
  have h : ι.classes.length = ι.nsorts := h
  simp at h3
  omega

theorem builds_sorts (h : Builds (theBlocks Φ) E pl) {ι : IndSig} (η : Head ζ (.inductive ι)) : 0 < ι.nsorts := by
  obtain ⟨p, hp⟩ := η
  induction h generalizing p with
  | nil => cases hp
  | snoc _ _ _ ht _ ih =>
    cases hp with
    | there hp => exact ih p hp
    | here =>
      rename_i c d _ e _ _ _
      cases d with
      | block b =>
        simp only [trEntry] at ht
        split at ht
        · obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp ht
          cases h2
          have hR := (theBlocks_entry h1).1
          rw [← hR.at_.shape.types]
          have := hR.head
          cases ht : b.types with
          | nil => simp [ht] at this
          | cons => simp
        · cases ht
      | «axiom» | «opaque» | thm => simp [trEntry] at ht
      | «def» => simp [trEntry, Option.bind_eq_some_iff] at ht
      | quot => simp [trEntry] at ht

section
variable {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem value_var {x : Metalean.Var n} {l : Level ℓ} (h : Γ.get x = .sort l) :
    unpack (value E Γ (.var x)) = .ne (.var x) ∨ unpack (value E Γ (.var x)) = .propNe (.var x) := by
  have e : value E Γ (.var x) = valuation E Γ x := eval_eq E Γ (.var x) _ _
  rw [e, valuation_eq, h, project_unfold, next]
  have e : value E Γ (.sort l) = pack (.sort l) := eval_eq E Γ (.sort l) _ _
  rw [e, unpack_pack]
  simp only [reflect]
  split
  · exact .inl (unpack_pack _)
  · rw [decodeProp_ne]; exact .inr (unpack_pack _)

theorem var_pi (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {x : Metalean.Var n} {l : Level ℓ} (hx : Γ.get x = .sort l) {A B}
    (h : E[Γ] ⊢ .var x ≡ .forallE A B typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  rcases value_var (E := E) hx with h | h <;> rw [h] at e <;> simp [value, eval_pi, Metalean.pi] at e

theorem var_var (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {x y : Metalean.Var n} {l l' : Level ℓ} (hx : Γ.get x = .sort l)
    (hy : Γ.get y = .sort l') (h : E[Γ] ⊢ .var x ≡ .var y typ) : x = y := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  rcases value_var (E := E) hx with h | h <;> rcases value_var (E := E) hy with h' | h' <;> rw [h, h'] at e <;>
    cases e <;> rfl

theorem prop_pi (hE : EnvWF E) {A : Expr ζ ℓ 0} {B} (h : E[.nil] ⊢ .prop ≡ .forallE A B typ) : False := by
  have e := congrArg unpack (typeValue_eq hE .nil h)
  have e' : value E .nil (.prop : Expr ζ ℓ 0) = pack (.sort .zero) := eval_eq E .nil (.sort .zero) _ _
  rw [e'] at e
  simp [value, eval_pi, Metalean.pi] at e

end

theorem std_forms (hB : Builds (theBlocks Φ) E pl) {b} {nl np : Nat} {G : GSig} {eta proj elim} {ins : Fin 0 → IndSig}
    {I : Inductive ζ (.mk nl np G eta proj elim ins)} {x : Σ ι, Inductive ζ ι} (h : Half Φ E pl b ⟨_, I⟩) (hI : InductiveWF E I)
    (hx : Half Φ E pl b x) (hw : InductiveWF E x.2) (hn : b.nnested = 0)
    (hs : ∀ s : Fin G.nsorts, ∃ t g l, b.types[s.val]? = some t ∧
      ((t.type.cut np).bind fun x => x.2.cut (G.nindices s)) = some (g, .sort l)) :
    ∃ forms, x = ⟨_, { I with forms := forms }⟩ := by
  obtain ⟨ι', I'⟩ := x
  obtain ⟨ind, m, insts, inst, forms, e, h1⟩ := h.agree hB.envWF hI hx hw
  cases e
  have h2 : ∀ g : Fin m, False := fun g => by
    refine no_insts (ι := .mk nl np G eta proj elim insts) ?_ (fun g => builds_sorts hB (inst g).head) g
    have h3 : b.types.length + b.nnested = (IndSig.mk nl np G eta proj elim insts).nmotives := hx.shape.nested
    have h4 : b.types.length = (IndSig.mk nl np G eta proj elim insts).nsorts := hx.shape.types
    rw [← h3, ← h4, hn, Nat.add_zero]
  obtain rfl : m = 0 := by
    cases m with
    | zero => rfl
    | succ m => exact (h2 0).elim
  obtain rfl : ins = insts := funext fun g => g.elim0
  obtain rfl : ind = I.types.indices := funext fun s => by
    obtain ⟨t, g, l, h3, h4⟩ := hs s
    exact (h1 s t g l h3 h4).symm
  obtain rfl : inst = I.inst := funext fun g => g.elim0
  exact ⟨forms, rfl⟩

macro "exact₁" : term => `(readAt_known (K := []) nofun (by krfl) (by krfl))

macro "one_type" n:term:max f:term:max t:term:max c:term:max : term => `(
  { head := ⟨_, rfl⟩
    shape := { levels := rfl, nparams := rfl, types := rfl, nested := by krfl, isRec := by decide +kernel, ctors := $n }
    flags := $f
    exact := {
      params := fun _ h => by cases h; exact ⟨_, _, rfl, exact₁⟩
      types := $t
      spelled := fun | ⟨0, _⟩, _, _, _, rfl, h => by cases h; exact ⟨exact₁, by krfl⟩
      ctors := $c } })

theorem half_eq (v : Version) : Half Φ E pl (eqRaw v) ⟨_, Eq.block⟩ := by
  cases v <;> exact one_type
    (fun
      | ⟨0, _⟩, _, rfl => ⟨rfl, by krfl, fun
        | ⟨0, _⟩, k, hk => by
          obtain rfl : _ = k := some_eq ((eqRaw .v310).ctors[0]) (by krfl) hk
          exact ⟨rfl, _, [.bvar 1, .bvar 0, .bvar 0], rfl⟩⟩)
    (fun
      | ⟨0, _⟩, _, rfl => by
        first
        | exact ⟨⟨nofun, fun h => absurd h.2.2.1 (by decide : (1 : Nat) ≠ 0)⟩, ⟨nofun, fun h => absurd h.2 (by decide : (1 : Nat) ≠ 0)⟩, rfl⟩
        | exact ⟨rfl, rfl, rfl, nofun, nofun, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ => .inr ⟨rfl, rfl, fun s => .inr ⟨rfl, rfl⟩⟩, fun _ => .plain rfl fun _ _ f => nomatch f⟩)
    (fun
      | ⟨0, _⟩, _, rfl => ⟨_, _, .forallE (.var (0 : Fin 2)) .prop, rfl, exact₁,
          .ofDefEq (.forallEDF (.var (v := (0 : Fin 2)) .sortDF) .sortDF .sortDF)⟩)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := some_eq ((eqRaw .v310).ctors[0]) (by krfl) hk
        exact ⟨_, _, Eq.block.params, rfl, exact₁, exact₁⟩)

theorem half_iff (v : Version) : Half Φ E pl (iffRaw v) ⟨_, Iff.block⟩ := by
  have hs (s) : SmallFields (Iff.block (ζ := ζ)) s :=
    ⟨rfl, rfl, fun _ _ => le_rfl⟩
  cases v <;> exact one_type
    (fun
      | ⟨0, _⟩, _, rfl => ⟨rfl, by krfl, fun
        | ⟨0, _⟩, k, hk => by
          obtain rfl : _ = k := some_eq ((iffRaw .v310).ctors[0]) (by krfl) hk
          exact ⟨rfl, _, [.bvar 3, .bvar 2], rfl⟩⟩)
    (fun
      | ⟨0, _⟩, _, rfl => by
        first
        | exact ⟨⟨fun _ => ⟨rfl, hs _⟩, fun _ => rfl⟩, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, rfl⟩
        | exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => hs _, nofun, fun _ => .inr ⟨rfl, rfl, fun s => .inr ⟨rfl, rfl⟩⟩, fun _ => .plain rfl fun _ _ _ => rfl⟩)
    (fun
      | ⟨0, _⟩, _, rfl => ⟨_, _, .prop, rfl, exact₁, .ofDefEq .sortDF⟩)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := some_eq ((iffRaw .v310).ctors[0]) (by krfl) hk
        exact ⟨_, _, Iff.block.params, rfl, exact₁, exact₁⟩)

theorem half_nonempty (v : Version) : Half Φ E pl (nonemptyRaw v) ⟨_, Nonempty.block v.legacy⟩ := by
  have hs (s) : ¬ SmallFields (Nonempty.block (ζ := ζ) v.legacy) s := fun h => by
    have := h.2.2 (0 : Fin 1) (0 : Fin 1)
    exact absurd (this fun _ => 1) (by change ¬ 1 ≤ 0; decide)
  cases v <;> exact one_type
    (fun
      | ⟨0, _⟩, _, rfl => ⟨rfl, by krfl, fun
        | ⟨0, _⟩, k, hk => by
          obtain rfl : _ = k :=
            some_eq ((nonemptyRaw .v310).ctors[0]) (by krfl) hk
          exact ⟨rfl, _, [.bvar 1], rfl⟩⟩)
    (fun
      | ⟨0, _⟩, _, rfl => by
        first
        | exact ⟨⟨nofun, fun h => absurd h.2 (hs _)⟩, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, rfl⟩
        | exact ⟨rfl, rfl, rfl, nofun, nofun, nofun, nofun, rfl, rfl, rfl⟩)
    (fun
      | ⟨0, _⟩, _, rfl => ⟨_, _, .prop, rfl, exact₁, .ofDefEq .sortDF⟩)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k :=
          some_eq ((nonemptyRaw .v310).ctors[0]) (by krfl) hk
        exact ⟨_, _, (Nonempty.block _).params, rfl, exact₁, exact₁⟩)

theorem half_nat (v : Version) : Half Φ E pl (natRaw v) ⟨_, natBlock⟩ := by
  cases v <;> exact one_type
    (fun
      | ⟨0, _⟩, _, rfl => ⟨rfl, by krfl, fun
        | ⟨0, _⟩, k, hk => by
          obtain rfl : _ = k := some_eq ((natRaw .v310).ctors[0]) (by krfl) hk
          exact ⟨rfl, _, [], rfl⟩
        | ⟨1, _⟩, k, hk => by
          obtain rfl : _ = k := some_eq ((natRaw .v310).ctors[1]) (by krfl) hk
          exact ⟨rfl, _, [], rfl⟩⟩)
    (fun
      | ⟨0, _⟩, _, rfl => by
        first
        | exact ⟨⟨nofun, fun h => nomatch h.1⟩, ⟨nofun, fun h => absurd h.1 (by decide : (2 : Nat) ≠ 1)⟩, rfl⟩
        | exact ⟨rfl, rfl, rfl, nofun, nofun, nofun, fun _ => .inl le_rfl, fun h => absurd h (Level.succ_ne_zero (.zero : Level natSig.nlevels))⟩)
    (fun
      | ⟨0, _⟩, _, rfl => ⟨_, _, .sort (.succ .zero), rfl, exact₁, .ofDefEq .sortDF⟩)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := some_eq ((natRaw .v310).ctors[0]) (by krfl) hk
        exact ⟨_, _, .nil, rfl, exact₁, exact₁⟩
      | ⟨0, _⟩, ⟨1, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := some_eq ((natRaw .v310).ctors[1]) (by krfl) hk
        exact ⟨_, _, .nil, rfl, exact₁, exact₁⟩)

theorem half_false (v : Version) : Half Φ E pl (falseRaw v) ⟨_, falseBlock⟩ := by
  cases v <;> exact one_type
    (fun
      | ⟨0, _⟩, _, rfl => ⟨rfl, rfl, fun c => Fin.elim0 c⟩)
    (fun
      | ⟨0, _⟩, _, rfl => by
        first
        | exact ⟨⟨nofun, fun h => absurd h.2.1 (by decide : (0 : Nat) ≠ 1)⟩, ⟨nofun, fun h => absurd h.1 (by decide : (0 : Nat) ≠ 1)⟩, rfl⟩
        | exact ⟨rfl, rfl, rfl, nofun, nofun, nofun, fun _ => .inr ⟨rfl, rfl, fun s => .inl rfl⟩, fun _ => .plain rfl fun _ c => nomatch c⟩)
    (fun
      | ⟨0, _⟩, _, rfl => ⟨_, _, .prop, rfl, exact₁, .ofDefEq .sortDF⟩)
    (fun _ c => Fin.elim0 c)

theorem pos_var {ι : IndSig} {I : Inductive ζ ι} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} (hΓ : E[Γ] ⊢ ok)
    {R x l u φ} (hx : Γ.get x = .sort l) (h : I.Pos E (typing E) Γ R (.var x) u φ) (hi : ι.ninsts = 0) :
    (φ = .const ∧ ∃ e, E[Γ] ⊢ .var x ≡ e : .sort u ∧ e.Only fun v => (R v).Plain) ∨
      ∃ (k : ι.Cls) (y : _) (is : _), φ = .recur k is ∧ R y = .type k ∧ E[Γ] ⊢ .var x ≡ (Expr.var y).apps is : .sort u := by
  cases h with
  | const e h1 h2 => exact .inl ⟨rfl, e, h1, h2⟩
  | pi A b v w h1 => exact (var_pi hE hΓ hx (.ofDefEq h1)).elim
  | type y k is h1 h2 => exact .inr ⟨k, y, is, rfl, h2, h1⟩
  | nest _ g => exact (Fin.cast hi g).elim0

theorem form_const {ι : IndSig} {I : Inductive ζ ι} {J : TypingRel ζ ι.nlevels} {n m : Nat} {Γ : Ctx ζ ι.nlevels 0 m}
    {σ a} {f : Form ζ ι.nlevels ι.ar n} {τ : Subst ζ ι.nlevels n m} (h : I.FormEq E J Γ σ a (f.subst τ)) (ha : a = .const) :
    f = .const := by
  subst ha
  cases f with
  | const => rfl
  | pi | recur => simp only [Form.subst] at h; cases h

theorem form_recur {ι : IndSig} {I : Inductive ζ ι} {J : TypingRel ζ ι.nlevels} {n m : Nat} {Γ : Ctx ζ ι.nlevels 0 m}
    {σ a} {f : Form ζ ι.nlevels ι.ar n} {τ : Subst ζ ι.nlevels n m} (h : I.FormEq E J Γ σ a (f.subst τ)) {k is}
    (ha : a = .recur k is) : ∃ is', f = .recur k is' := by
  subst ha
  cases f with
  | recur k' is' => simp only [Form.subst] at h; cases h; exact ⟨is', rfl⟩
  | pi | const => simp only [Form.subst] at h; cases h

theorem nonempty_form (hE : EnvWF E) {r forms} (hw : InductiveWF E { (Nonempty.block r : Inductive ζ (Nonempty.sig r)) with forms := forms }) :
    forms none (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) = .const := by
  have hp := hw.positive none
  have hc := hw.ctxWF
  cases hp with
  | mk φ h1 h2 h3 =>
    have h3 := h3 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
    rcases pos_var hE hc (l := .param 0) rfl (h1 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)) rfl with
      ⟨h4, -⟩ | ⟨⟨g, s⟩, y, is, -, h5, h6⟩
    · refine form_const h3 ?_
      rw [h4]; rfl
    · exfalso
      cases g with
      | some g => exact g.elim0
      | none =>
        match y with
        | ⟨0, _⟩ => cases h5
        | ⟨1, h⟩ =>
          have h7 := var_var hE hc (y := ⟨1, h⟩) (l := .param 0) (l' := .zero) rfl rfl (.ofDefEq h6)
          exact absurd (show 0 = 1 from congrArg Fin.val h7) Nat.zero_ne_one

theorem nat_form (hE : EnvWF E) {forms} (hw : InductiveWF E { (natBlock : Inductive ζ natSig) with forms := forms }) :
    forms none (0 : Fin 1) (1 : Fin 2) (0 : Fin 1) = .recur ⟨none, (0 : Fin 1)⟩ nofun := by
  have hp := hw.positive none
  have hc := hw.ctxWF
  cases hp with
  | mk φ h1 h2 h3 =>
    have h3 := h3 (0 : Fin 1) (1 : Fin 2) (0 : Fin 1)
    rcases pos_var hE hc (l := .succ .zero) rfl (h1 (0 : Fin 1) (1 : Fin 2) (0 : Fin 1)) rfl with
      ⟨-, e, h5, h6⟩ | ⟨⟨g, s⟩, y, is, h4, -⟩
    · exfalso
      have hs (T : Expr ζ 0 0) (hT : E[.nil] ⊢ T : .sort (.succ .zero)) :
          E[.nil] ⊢ T ≡ e.subst (fun _ => T) : .sort (.succ .zero) :=
        h5.substitution (σ := fun _ => T) fun | ⟨0, _⟩ => hT
      have h7 := hs .prop .sortDF
      have h8 := hs (.forallE .prop .prop) (by
        have h : E[.nil] ⊢ (.forallE .prop .prop : Expr ζ 0 0) : .sort (.imax (.succ .zero) (.succ .zero)) := .forallEDF .sortDF .sortDF .sortDF
        rwa [show (Level.succ .zero).imax (Level.succ .zero) = (.succ .zero : Level 0) from Level.ext fun ν => by simp] at h)
      rw [Expr.Only.subst_congr h6 (τ := fun _ => .forallE .prop .prop) fun v hv => by
        match v with | ⟨0, _⟩ => cases hv] at h7
      exact prop_pi hE (.ofDefEq (h7.trans h8.symm))
    · cases g with
      | some g => exact g.elim0
      | none =>
        obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨is', h5⟩ := form_recur (k := ⟨none, (0 : Fin 1)⟩) h3 (by rw [h4]; rfl)
        exact h5.trans (congrArg _ (funext fun i => Fin.elim0 i))

def _root_.Metalean.Form.Rec {K : Type} {α : K → Nat} {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Form ζ ℓ α n → Prop
  | _, .const => False
  | _, .pi _ φ => φ.Rec
  | _, .recur .. => True

theorem _root_.Metalean.Form.rec_pi {K : Type} {α : K → Nat} {ℓ n : Nat} {A : Expr ζ ℓ n} {φ : Form ζ ℓ α (n + 1)} : Form.Rec (.pi A φ) ↔ Form.Rec φ := by
  simp only [Form.Rec]

theorem apps_none {ℓ n k : Nat} (hk : k = 0) (e : Expr ζ ℓ n) (is : Fin k → Expr ζ ℓ n) : e.apps is = e := by
  subst hk; exact Expr.apps_zero _ _

theorem _root_.Metalean.Form.rec_subst {K : Type} {α : K → Nat} {ℓ n : Nat} {f : Form ζ ℓ α n} : ∀ {m : Nat} {τ : Subst ζ ℓ n m}, Form.Rec (f.subst τ) ↔ Form.Rec f := by
  induction f with
  | const => exact Iff.rfl
  | recur => exact Iff.rfl
  | pi A φ ih => simp only [Form.subst, Form.rec_pi]; exact ih

theorem formEq_rec {ι : IndSig} {I : Inductive ζ ι} {J : TypingRel ζ ι.nlevels} {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ a b}
    (h : I.FormEq E J Γ σ a b) (hb : Form.Rec b) : Form.Rec a := by
  induction h with
  | const => exact hb
  | pi _ _ ih => exact Form.rec_pi.mpr (ih (Form.rec_pi.mp hb))
  | recur => trivial

theorem pos_param {ι : IndSig} {I : Inductive ζ ι} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} (hΓ : E[Γ] ⊢ ok)
    {R x l t u φ} (hx : Γ.get x = .sort l) (ht : E[Γ] ⊢ .var x ≡ t typ) (h : I.Pos E (typing E) Γ R t u φ) (hi : ι.ninsts = 0) (ha : ∀ k, ι.ar k = 0)
    (hR : ∀ y k, R y = .type k → y ≠ x ∧ ∃ l, Γ.get y = .sort l) : ¬ Form.Rec φ := by
  intro hr
  cases h with
  | const => exact hr
  | pi A b v w h1 => exact var_pi hE hΓ hx (ht.trans (.ofDefEq h1))
  | type y k is h1 h2 =>
    obtain ⟨h3, l', h4⟩ := hR y k h2
    rw [apps_none (ha k)] at h1
    exact h3 (var_var hE hΓ hx h4 (ht.trans (.ofDefEq h1))).symm
  | nest _ g => exact (Fin.cast hi g).elim0

theorem pos_arrow {ι : IndSig} {I : Inductive ζ ι} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} (hΓ : E[Γ] ⊢ ok)
    {R x l A u φ} (h : I.Pos E (typing E) Γ R (.forallE A (.var x)) u φ) (hi : ι.ninsts = 0) (ha : ∀ k, ι.ar k = 0)
    (hR : ∀ A y k, R.snoc y = .type k → y ≠ x ∧ ∃ l, (Γ.snoc A).get y = .sort l) (hR' : ∀ y k, R y = .type k → ∃ l, Γ.get y = .sort l)
    (hx' : ∀ A, (Γ.snoc A).get x = .sort l) : ¬ Form.Rec φ := by
  intro hr
  cases h with
  | const => exact hr
  | pi A' b v w h1 h2 h3 h4 =>
    obtain ⟨_, _, e2⟩ := TypeEq.forallE_inj hE hΓ (.ofDefEq h1)
    have hok : E[Γ.snoc A'] ⊢ ok := .snoc hΓ ⟨_, h2⟩
    exact pos_param hE hok (hx' A') e2 h4 hi ha (hR A') (Form.rec_pi.mp hr)
  | type y k is h1 h2 =>
    rw [apps_none (ha k)] at h1
    obtain ⟨l', h4⟩ := hR' y k h2
    exact var_pi hE hΓ h4 (.symm (.ofDefEq h1))
  | nest _ g => exact (Fin.cast hi g).elim0

theorem iff_forms (hE : EnvWF E) {forms} (hw : InductiveWF E { (Iff.block : Inductive ζ Iff.sig) with forms := forms })
    (hf : ∀ s c f, forms none s c f = .const ∨ Form.Rec (forms none s c f)) : forms = Iff.block.forms := by
  refine funext fun | some g => g.elim0 | none => funext fun s => funext fun c => funext fun f => (hf s c f).resolve_right fun hr => ?_
  have hp := hw.positive none
  have hc := hw.ctxWF
  cases hp with
  | mk φ h1 h2 h3 =>
    have h5 := (Form.rec_subst.mp (formEq_rec (h3 s c f) (Form.rec_subst.mpr hr)) : Form.Rec (φ s c f))
    have h6 := h1 s c f
    refine absurd h5 ?_
    match s, c, f with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 
      refine pos_arrow hE ((hw.tele (0 : Fin 1) (0 : Fin 1) 0 (Nat.zero_le _)).appendCtxWF hc) (x := (1 : Fin 4)) (l := .zero) h6 rfl (fun | ⟨none, ⟨0, _⟩⟩ => rfl) (fun A y k hy => ?_) (fun y k hy => ?_) fun _ => rfl
      · match y, hy with
        | ⟨0, _⟩, hy => cases hy
        | ⟨1, _⟩, hy => cases hy
        | ⟨2, _⟩, hy => exact ⟨Fin.ne_of_val_ne (show (2 : Nat) ≠ 1 by decide), _, rfl⟩
        | ⟨3, _⟩, hy => cases hy
      · match y, hy with
        | ⟨0, _⟩, hy => cases hy
        | ⟨1, _⟩, hy => cases hy
        | ⟨2, _⟩, hy => exact ⟨_, rfl⟩
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 
      refine pos_arrow hE ((hw.tele (0 : Fin 1) (0 : Fin 1) 1 (show 1 ≤ 2 by decide)).appendCtxWF hc) (x := (0 : Fin 5)) (l := .zero) h6 rfl (fun | ⟨none, ⟨0, _⟩⟩ => rfl) (fun A y k hy => ?_) (fun y k hy => ?_) fun _ => rfl
      · match y, hy with
        | ⟨0, _⟩, hy => cases hy
        | ⟨1, _⟩, hy => cases hy
        | ⟨2, _⟩, hy => exact ⟨Fin.ne_of_val_ne (show (2 : Nat) ≠ 0 by decide), _, rfl⟩
        | ⟨3, _⟩, hy => cases hy
        | ⟨4, _⟩, hy => cases hy
      · match y, hy with
        | ⟨0, _⟩, hy => cases hy
        | ⟨1, _⟩, hy => cases hy
        | ⟨2, _⟩, hy => exact ⟨_, rfl⟩
        | ⟨3, _⟩, hy => cases hy

theorem std_of (hB : Builds (theBlocks Φ) E pl) {b} {x : Σ ι, Inductive ζ ι} (h : Half Φ E pl b x) (hw : InductiveWF E x.2)
    (v : Version) (hi : b = iffRaw v → ∀ s c f, x.2.forms none s c f = .const ∨ (x.2.forms none s c f).Rec) :
    ∀ y ∈ stdBlocks v ζ, b = y.1 → x = y.2 := by
  simp only [stdBlocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  have hE := hB.envWF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · obtain ⟨forms, rfl⟩ := std_forms hB (half_eq v) (Eq.wf _) h hw (by cases v <;> rfl)
      fun | ⟨0, _⟩ => by cases v <;> exact ⟨_, _, _, rfl, rfl⟩
    obtain rfl : forms = Eq.block.forms := funext fun
      | none => funext fun _ => funext fun _ => funext fun f => f.elim0
      | some g => g.elim0
    rfl
  · obtain ⟨forms, rfl⟩ := std_forms hB (half_iff v) (Iff.wf _) h hw (by cases v <;> rfl)
      fun | ⟨0, _⟩ => by cases v <;> exact ⟨_, _, _, rfl, rfl⟩
    obtain rfl := iff_forms hE hw (hi rfl)
    rfl
  · obtain ⟨forms, rfl⟩ := std_forms hB (half_nonempty v) (Nonempty.wf _ _) h hw (by cases v <;> rfl)
      fun | ⟨0, _⟩ => by cases v <;> exact ⟨_, _, _, rfl, rfl⟩
    obtain rfl : forms = (Nonempty.block _).forms := funext fun
      | none => funext fun | ⟨0, _⟩ => funext fun | ⟨0, _⟩ => funext fun | ⟨0, _⟩ => nonempty_form hE hw
      | some g => g.elim0
    rfl
  · obtain ⟨forms, rfl⟩ := std_forms hB (half_nat v) (natBlock_wf _) h hw (by cases v <;> rfl)
      fun | ⟨0, _⟩ => by cases v <;> exact ⟨_, _, _, rfl, rfl⟩
    obtain rfl : forms = natBlock.forms := funext fun
      | none => funext fun | ⟨0, _⟩ => funext fun | ⟨0, _⟩ => funext fun f => f.elim0 | ⟨1, _⟩ => funext fun | ⟨0, _⟩ => nat_form hE hw
      | some g => g.elim0
    rfl
  · obtain ⟨forms, rfl⟩ := std_forms hB (half_false v) (falseBlock_wf _) h hw (by cases v <;> rfl)
      fun | ⟨0, _⟩ => by cases v <;> exact ⟨_, _, _, rfl, rfl⟩
    obtain rfl : forms = falseBlock.forms := funext fun
      | none => funext fun _ => funext fun c => c.elim0
      | some g => g.elim0
    rfl

end Soulgem
