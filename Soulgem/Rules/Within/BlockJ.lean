module

public import Soulgem.Rules.Connect.Opened
public import Soulgem.Rules.Connect.BlockNames

/-! The block of the rules, typed within the budget at which the program ran. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn.Bud

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block
open Inj hiding lev
open OwnTheory (Within)
open Port (tm lv tm_lift tm_apps)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {V : LeanRules.Env} {X : Sig} {Con : TyD → Prop}

theorem tele_of {n : Nat} {ps : List Name} : ∀ {As Γ : List Tree},
    (∀ (i : Nat) A, As[i]? = some A → ∃ l, J X n (ctxOf ps (Γ ++ As.take i)) (tm ps A) (tm ps A) (.sort l)) → IsTel X n (ctxOf ps Γ) (As.map (tm ps))
  | [], _, _ => trivial
  | A :: As, Γ, h => ⟨by simpa using h 0 A rfl, by
      rw [← Conn.ctxOf_snoc]
      exact tele_of fun i B hB => by simpa using h (i + 1) B hB⟩

/-- **A field equals its form**, the types of the block as variables. -/
theorem form_occ (R : TE.Ready X Con) {ps : List Name} {m : Nat} {G : Nat → Nat → Option Tree} {o} (hG : ∀ g s, G g s = none) : ∀ {φ : DForm} {d e : Nat} {Δ : Cxt} {t : Tree} {γ j is},
    Roles m d Δ → CtxOK X ps.length (ctxOf ps (Δ.map Prod.fst)) → φ.Holds (within Φ X) D ps (selfLevels ps) G o e Δ t → formOf ps m d φ = some (γ, j, is) →
    j < m ∧ Eqv X ps.length (ctxOf ps (Δ.map Prod.fst)) (tm ps t)
      (pis (Tele.shift γ m d) (apps (.var (γ.length + d + (m - 1 - j))) (is.map (·.shift m (d + γ.length)))))
  | .const, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | .pi A φ, d, e, Δ, t, γ, j, is, hR, hΓ, ⟨b, h1, h2, h3⟩, h => by
    simp only [formOf, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨γ', x⟩, h4, rfl, rfl⟩ := h
    have e1 := lower_shift (ps := ps) (hR.free (fun _ h => h) h2)
    obtain ⟨l, -, h5, -⟩ := h1.sort
    have h5 : J X ps.length (ctxOf ps (Δ.map Prod.fst)) (.pi (tm ps A) (tm ps b)) (.pi (tm ps A) (tm ps b)) (.sort (lv ps l)) := h5
    obtain ⟨l1, l2, hA, hb⟩ := h5.pi_inv R.cl hΓ
    have hΓ' : CtxOK X ps.length (tm ps A :: ctxOf ps (Δ.map Prod.fst)) := ⟨⟨_, hA⟩, hΓ⟩
    obtain ⟨h6, h7⟩ := form_occ R hG (hR.snoc (A := A) (ρ := .plain) (fun _ => nofun)) (by rw [List.map_append]; exact (Conn.ctxOf_snoc (ps := ps)).symm ▸ hΓ') h3 h4
    rw [List.map_append, List.map_cons, List.map_nil, Conn.ctxOf_snoc] at h7
    have h8 := J.pi hA hA (h7.at_ R hΓ' hb)
    have h9 : Eqv X ps.length (ctxOf ps (Δ.map Prod.fst)) _ _ := ⟨_, h8⟩
    refine ⟨h6, Eqv.trans R hΓ h1.eq ?_⟩
    simp only [Tele.shift, List.mapIdx_cons, List.length_cons, Nat.add_zero, pis, List.foldr_cons, e1, tm]
    simpa only [Tele.shift, pis, Nat.add_assoc, Nat.add_comm 1] using h9
  | .recur k is', d, e, Δ, t, γ, j, is, hR, hΓ, ⟨h1, h2⟩, h => by
    cases h
    rcases h2 with ⟨i, h3, h4⟩ | ⟨g, s, C, Ds, -, h3, -⟩
    · obtain ⟨-, h5, rfl⟩ := hR.only i k h3
      refine ⟨h5, ?_⟩
      have h6 : Eqv X ps.length (ctxOf ps (Δ.map Prod.fst)) (tm ps t) (tm ps ((Tree.bvar (d + (m - 1 - k.2))).apps is')) := h4.eq
      rw [tm_apps] at h6
      have e : (is'.map fun t => Conn.lower m d (tm ps t)).map (·.shift m d) = is'.map (tm ps) := by
        rw [List.map_map]
        exact List.map_congr_left fun a ha => lower_shift (ps := ps) (hR.free (fun _ h => h) (h1 a ha))
      simp only [List.length_nil, Nat.add_zero, Nat.zero_add]
      rw [e]; exact h6
    · rw [hG] at h3; cases h3

section
variable (R : TE.Ready X Con) (H : Soulgem.Delivered (within Φ X) D c r S F Ms Gs)
include H

theorem params_tel : IsTel X r.params.length ([]) (blockOf Φ r S F).params := by
  have := tele_of (X := X) (n := r.params.length) (ps := r.params) (As := S.params.map Prod.fst) (Γ := []) fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h1, rfl⟩ := hA
    exact ⟨_, (H.facts.typing.params i B l h1).1⟩
  simpa [blockOf, ctxOf, Function.comp_def] using this

theorem indices_tel {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) : IsTel X r.params.length (blockOf Φ r S F).params.reverse f.indices := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hf
  obtain ⟨k, o, a, e, h1, rfl⟩ := Conn.fams_get H hp
  obtain ⟨ix, h2, -⟩ := Conn.ix_get H (p := p) (by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1)
  have := tele_of (X := X) (n := r.params.length) (ps := r.params) (As := ix.map Prod.fst) (Γ := F.params.map Prod.fst) fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h3, rfl⟩ := hA
    exact ⟨_, (H.flatTyping.indices p ix i B l h2 h3).1.1⟩
  simpa [blockOf, famOf, ctxOf, h2, Function.comp_def, H.flat.params, List.getD_eq_getElem?_getD] using this

theorem params_ctx : CtxOK X r.params.length (blockOf Φ r S F).params.reverse := by
  have := (params_tel H).ctx (Γ := []) trivial; rwa [List.append_nil] at this

variable (hl : Within (lv r.params S.level) X.M) (hs : S.level.levelsIn r.params = true)
include hl hs

theorem famType_ty {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) :
    ∃ l, J X r.params.length (blockOf Φ r S F).params.reverse ((blockOf Φ r S F).famType f) ((blockOf Φ r S F).famType f) (.sort l) :=
  IsTel.pis (indices_tel H hf) (.sort (Port.lv_scoped hs) (Port.lv_scoped hs) (fun _ => rfl) hl)

include R

/-- Parameters, then one variable for each type of a list of types below the parameters. -/
theorem types_ctx {fs : List Family} (h : ∀ f ∈ fs, f ∈ (blockOf Φ r S F).fams) :
    CtxOK X r.params.length ((fs.mapIdx fun j f => ((blockOf Φ r S F).famType f).shift j 0).reverse ++ (blockOf Φ r S F).params.reverse) := by
  have h1 := (TE.nd_ty (Ξ := []) R.cl (params_ctx H) (As := fs.map (blockOf Φ r S F).famType) fun A hA => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    exact famType_ty H hl hs (h f hf)).ctx (params_ctx H)
  have e : TE.nd 0 (fs.map (blockOf Φ r S F).famType) = fs.mapIdx fun j f => ((blockOf Φ r S F).famType f).shift j 0 :=
    List.ext_getElem (by simp [TE.nd]) fun i _ _ => by simp [TE.nd, TE.shift_wk]
  rw [← e]; exact h1

theorem ctor_ctx {p i : Nat} {q : Soulgem.Ctor} {G : DCtor} (h3 : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    ∀ j ≤ G.fields.length, CtxOK X r.params.length (ctxOf r.params (F.base.trees ++ G.fields.take j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [← Conn.ctorCtx_eq H (p := p) (i := i) (q := q)]
    simpa [Block.ctorCtx] using types_ctx R H hl hs (fs := (blockOf Φ r S F).fams) fun _ h => h
  | succ j ih =>
    intro hj
    have ht := List.getElem?_eq_getElem hj
    obtain ⟨l, -, -, l3⟩ := H.flatTyping.fields p i G j _ h3 ht
    rw [List.take_add_one, ht, Option.toList_some, ← List.append_assoc, Conn.ctxOf_snoc]
    exact ⟨⟨_, l3.1⟩, ih (Nat.le_of_succ_le hj)⟩

/-- **The constructors, typed within the budget.** The universe condition is that of the rules. -/
theorem ctorJ {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors)
    (hu : ∀ a ∈ C.fields, (blockOf Φ r S F).level.AlwaysProp ∨ a.level.LE (blockOf Φ r S F).level) : TE.CtorJ X (blockOf Φ r S F) p C := by
  obtain ⟨k, o, a, e, h1, rfl⟩ := Conn.fams_get H hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := Conn.ctor_get H h1 hC
  have h4 := H.flatGroups.own
  obtain ⟨φ, h5, h6, h7, h7'⟩ := h4 p i G h3
  have h5 : formsAt F.forms p i = some φ := h5
  have hctx := ctor_ctx R H hl hs (q := q) h3
  have key : ∀ (j : Nat) (a : Field), (Conn.ctorOf r F p i q G).fields[j]? = some a → ∃ t ψ l, G.fields[j]? = some t ∧ φ[j]? = some ψ ∧ a.type = tm r.params t ∧ a.level = lv r.params l ∧
      a.recur = formOf r.params F.own.length j ψ ∧ (within Φ X).sort r.params (selfLevels r.params) (F.base.trees ++ G.fields.take j) t l := by
    intro j a hj
    simp only [Conn.ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hφ := List.getElem?_eq_getElem (h6 ▸ (List.getElem?_eq_some_iff.1 ht).1)
    obtain ⟨l, l1, -, l3⟩ := H.flatTyping.fields p i G j t h3 ht
    exact ⟨t, _, l, ht, hφ, rfl, by simp only [l1, Option.getD_some], by simp only [h5, Option.getD_some, hφ, Option.bind_some], l3⟩
  refine ⟨fun j a hj => ?_, fun a ha => ⟨hu a ha, ?_⟩, fun j a γ j' is hj hs => ?_, ?_⟩
  · obtain ⟨t, ψ, l, ht, -, e1, e2, -, l3⟩ := key j a hj
    rw [Conn.ctorCtx_eq H, e1, e2]; exact l3.1
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨t, ψ, l, ht, -, -, e2, -, l3⟩ := key j a hj
    rw [e2]; exact l3.2
  · obtain ⟨t, ψ, l, ht, hψ, e1, -, e3, -⟩ := key j a hj
    have hj' := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ht).1
    have hR := Conn.base_roles (F := F) h6 hj'
    have e : (F.base ++ Cxt.fields G φ j).map Prod.fst = F.base.trees ++ G.fields.take j := by rw [List.map_append]; exact congrArg _ (DCtor.fields_trees h6 _)
    obtain ⟨h10, h11⟩ := form_occ R (fun g s => by simp [DSkel.former, H.flat.insts]) hR (e ▸ hctx j hj') (h7 j t _ ht hψ).2 (e3.symm.trans hs)
    rw [e1, Conn.fams_length H, Conn.ctorCtx_eq H, ← e]
    refine ⟨h10, ?_⟩
    rw [Block.occurrence, Conn.fams_length H]; exact h11
  · have hp : p < F.own.length := by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1
    have ⟨ix, h8, _⟩ := Conn.ix_get H hp
    have h9 := (H.flatTyping.targets p i G ix h3 h8).2.1
    rw [Conn.ctorCtx_eq H, show (Conn.ctorOf r F p i q G).fields.length = G.fields.length by simp [Conn.ctorOf], List.take_length]
    have hR := Conn.base_roles (F := F) (C := G) h6 (Nat.le_refl _)
    have h10 : ∀ t ∈ G.targets, (Conn.lower F.own.length G.fields.length (tm r.params t)).shift F.own.length G.fields.length = tm r.params t := fun t ht =>
      lower_shift (hR.free (fun _ h => h) (h7' t ht).2)
    have e : (blockOf Φ r S F).occurrence G.fields.length ([]) p (Conn.ctorOf r F p i q G).indices =
        tm r.params ((Tree.bvar (G.fields.length + (F.own.length - 1 - p))).apps G.targets) := by
      rw [Block.occurrence, Conn.fams_length H, tm_apps]
      simp only [Tele.shift, List.mapIdx_nil, pis, List.foldr_nil, List.length_nil, Nat.zero_add, Nat.add_zero, Conn.ctorOf, List.map_map, tm]
      exact congrArg _ (List.map_congr_left h10)
    rw [e]
    rw [H.flat.level] at h9
    exact h9

end

/-! ### The container at its arguments -/

/-- A block of the environment and its constructors are named in one declaration. -/
theorem names_home {b : RawBlock} {a : Name} (hb : Φ.decl a = some (.block b)) {B₀ : Block} (B : Body b B₀) {g : Family} (hg : g ∈ B₀.own) :
    Φ.home g.name = a ∧ ∀ C ∈ g.ctors, Φ.home C.name = a := by
  obtain ⟨s, hs⟩ := List.getElem?_of_mem hg
  have ht := List.getElem?_eq_getElem (B.ntypes ▸ (List.getElem?_eq_some_iff.1 hs).1)
  refine ⟨Φ.home_of_declares hb ?_, fun C hC => Φ.home_of_declares hb ?_⟩
  · rw [(B.type s _ g ht hs).1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hC
    have hq := List.getElem?_eq_getElem (l := b.ctorsOf _) (i := i) (B.nctors s _ g ht hs ▸ (List.getElem?_eq_some_iff.1 hi).1)
    rw [(B.ctor s i _ g _ C ht hs hq hi).1]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 (List.mem_of_getElem? hq)).1))

section
variable {Ht : Name → Nat} {M : Nat}
  (T : Built Φ V D) (H : Soulgem.Delivered (within Φ (TE.sg Ht M V)) D c r S F Ms Gs) (H' : Soulgem.Delivered (rules Φ V) D c r S F Ms Gs)
  (R : TE.Ready (TE.sg Ht M V) Con) (height : ∀ {a b}, Φ.home a = Φ.home b → Ht a = Ht b)
  (hl : Within (lv r.params S.level) M) (hs : S.level.levelsIn r.params = true)
include T H H' R height hl hs

/-- A container at its arguments, the types of the block as variables. -/
theorem nest_typed {p g s : Nat} {J₀ : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J₀) (P : Place V Φ D r S g s J₀ b' B₀ gF t A) :
    J (TE.sg Ht M V) r.params.length (Own.ownCtx (blockOf Φ r S F)) (apps (.const gF.name (J₀.levels.map (lv r.params))) (J₀.params.map (tm r.params)))
      (apps (.const gF.name (J₀.levels.map (lv r.params))) (J₀.params.map (tm r.params))) (((blockOf Φ r S F).famType f).shift (blockOf Φ r S F).own.length 0) := by
  obtain ⟨s₀, C₀, h1, Y, h2⟩ := (H.facts.groups.insts g J₀ hJ).2.1.typed
  rw [DSkel.former, hJ, Option.bind_some, P.decl] at h1
  dsimp only at h1
  have hΓ : CtxOK (TE.sg Ht M V) r.params.length (Own.ownCtx (blockOf Φ r S F)) := by
    simpa [Own.ownCtx] using types_ctx R H hl hs (fs := (blockOf Φ r S F).own) fun _ h => List.mem_append_left _ h
  obtain ⟨g₀, hg₀, e₀⟩ : ∃ g₀ ∈ B₀.own, C₀ = .const g₀.name J₀.levels := by
    cases h3 : b'.types[s₀]? with
    | none => simp [h3] at h1
    | some t₀ =>
      have h4 := List.getElem?_eq_getElem (l := B₀.own) (i := s₀) (by rw [P.body.ntypes]; exact (List.getElem?_eq_some_iff.1 h3).1)
      refine ⟨_, List.mem_of_getElem? h4, ?_⟩
      rw [(P.body.type s₀ t₀ _ h3 h4).1]
      simpa [h3] using h1.symm
  subst e₀
  rw [tm_apps, tm, ← ownCtx_eq H'] at h2
  have cg {g' : Family} (hg : g' ∈ B₀.own) : (⟨g'.name, B₀.univs, pis B₀.params (B₀.famType g')⟩ : LeanRules.Const) ∈ (TE.sg Ht M V).consts := _root_.Laws.own_const P.block hg
  obtain ⟨⟨a1, a2, a3⟩, h3⟩ := Soulgem.Rules.head_const R hΓ (cg hg₀) h2
  have hgF := List.mem_of_getElem? P.fam
  have h4 := J.cst (Γ := Own.ownCtx (blockOf Φ r S F)) R.typed.sig (cg hgF) (R.typed.const _ (cg hgF)) a1 a2 (by
    have e : Ht gF.name = Ht g₀.name := height ((names_home P.decl P.body hgF).1.trans (names_home P.decl P.body hg₀).1.symm)
    show OwnTheory.Fits (Ht gF.name + 2) M _
    rw [e]; exact a3)
  have h5 := apps_retype R hΓ (P := B₀.params.map (·.instL (J₀.levels.map (lv r.params)))) (ρ := .var) (Q := (B₀.famType g₀).instL (J₀.levels.map (lv r.params))) (Q' := (B₀.famType gF).instL (J₀.levels.map (lv r.params)))
    (by simp [P.nparams]) (by rw [Term.subst_var, ← instL_pis]; exact h3) (by rw [Term.subst_var, ← instL_pis]; exact h4) h2
  rw [← TE.instMany_eq] at h5
  have hl' : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have h6 := (nest_type H' T hf hk hJ P).2
  have e := P.spelt
  rw [← h6] at e
  rw [hl']
  obtain ⟨u, h7⟩ := famType_ty H hl hs (List.mem_of_getElem? hf)
  have h8 : J (TE.sg Ht M V) r.params.length (Own.ownCtx (blockOf Φ r S F)) (((blockOf Φ r S F).famType f).shift r.types.length 0) (((blockOf Φ r S F).famType f).shift r.types.length 0) (.sort u) := by
    have e1 : Own.ownCtx (blockOf Φ r S F) = ((blockOf Φ r S F).own.mapIdx fun j f => ((blockOf Φ r S F).famType f).shift j 0).reverse ++ (blockOf Φ r S F).params.reverse := by simp [Own.ownCtx]
    rw [e1] at hΓ ⊢
    have := h7.subst R.cl (SubEq.wk R.cl hΓ)
    rwa [← TE.shift_wk, List.length_reverse, List.length_mapIdx, hl'] at this
  exact .conv h5 (.symmS ((h8.gen R hΓ).levels R hΓ e h5.levels.2.2))

/-- The types of the block and the rest of the environment, typed. -/
theorem types_ready (steps : TE.Steps Ht V) (typed : TE.TypedEnv Ht V) (hM : ∀ f ∈ (blockOf Φ r S F).own, Ht f.name + 2 = M)
    (hN : ((LeanRules.Env.consts (.induct (blockOf Φ r S F) :: V)).map (·.name)).Nodup) :
    ∃ Con, TE.Ready (TE.E₁ (TE.sg Ht M V) (blockOf Φ r S F)) Con := by
  have hJ : ∀ k ∈ (blockOf Φ r S F).typeConsts, TE.ConstTyped (TE.sg Ht 0 V) k := fun k hk => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
    obtain ⟨l, h1⟩ := famType_ty H hl hs (List.mem_append_left _ hf)
    obtain ⟨l', h2⟩ := IsTel.pis (Γ := []) (params_tel H) (by rw [List.append_nil]; exact h1)
    have e : (TE.sg Ht 0 V).at (Ht f.name + 2) = TE.sg Ht M V := by rw [hM f hf]; rfl
    refine ⟨l', ?_⟩
    show J ((TE.sg Ht 0 V).at (Ht f.name + 2)) r.params.length ([]) _ _ _
    rw [e]; exact h2
  obtain ⟨h1, h2⟩ := TE.typed_types steps typed hJ (TE.types_nodup (S := TE.sg Ht M V) rfl hN)
  obtain ⟨Con₁, h3⟩ := Inj.model (H := Ht) _ h1 h2 M
  exact ⟨Con₁, TE.sig_types ▸ h3⟩

/-- **The premises of a block within the budget**, from what a run shows of it. -/
theorem blockJ (steps : TE.Steps Ht V) (typed : TE.TypedEnv Ht V) (hO : (blockOf Φ r S F).OK true V) (two : 0 < M)
    (hd : Φ.decl c = some (.block r)) (hM : Ht c + 2 = M) (home : Φ.home c = c)
    (hN : ((LeanRules.Env.consts (.induct (blockOf Φ r S F) :: V)).map (·.name)).Nodup) :
    TE.LevelD Ht (.induct (blockOf Φ r S F)) ∧ TE.BlockJ V (TE.sg Ht M V) M (blockOf Φ r S F) ∧ ∃ Con, TE.Ready (TE.E₁ (TE.sg Ht M V) (blockOf Φ r S F)) Con := by
  have hh : ∀ k ∈ LeanRules.Decl.consts (.induct (blockOf Φ r S F)), Ht k.name = Ht c := fun k hk =>
    height ((Φ.home_of_declares hd (block_names H' ▸ List.mem_map_of_mem hk : k.name ∈ r.names)).trans home.symm)
  have hT : ∀ f ∈ (blockOf Φ r S F).own, Ht f.name = Ht c := fun f hf => hh _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  have hR : ∀ k ∈ (blockOf Φ r S F).ctorConsts ++ (blockOf Φ r S F).recConsts, Ht k.name = Ht c := fun k hk => by
    rcases List.mem_append.1 hk with h | h
    · exact hh _ (List.mem_append_left _ (List.mem_append_right _ h))
    · exact hh _ (List.mem_append_right _ h)
  have hK : Ht (OwnTheory.blockKey (blockOf Φ r S F)) = Ht c := by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (nonempty_ok H')
    have h1 : 0 < (blockOf Φ r S F).fams.length := List.length_pos_of_mem (List.mem_append_left _ hf)
    exact hR ((blockOf Φ r S F).recConsts[0]'(by simpa [Block.recConsts] using h1)) (List.mem_append_right _ (List.getElem_mem _)) |> (by simpa [Block.recConsts, OwnTheory.blockKey] using ·)
  have hL : TE.LevelD Ht (.induct (blockOf Φ r S F)) := ⟨fun f hf => Nat.le_of_eq ((hT f hf).trans hK.symm), fun k hk => (hR k hk).trans hK.symm⟩
  obtain ⟨Con₁, R₁⟩ := types_ready T H H' R height hl hs steps typed (fun f hf => by rw [hT f hf, hM]) hN
  have hP := params_ctx H
  have own_ty : ∀ f ∈ (blockOf Φ r S F).own, J (TE.E₁ (TE.sg Ht M V) (blockOf Φ r S F)) r.params.length (blockOf Φ r S F).params.reverse
      (f.at (blockOf Φ r S F) f.name) (f.at (blockOf Φ r S F) f.name) ((blockOf Φ r S F).famType f) := fun f hf => by
    rw [TE.own_at (hO.own f hf)]
    have hc : (⟨f.name, (blockOf Φ r S F).univs, pis (blockOf Φ r S F).params ((blockOf Φ r S F).famType f)⟩ : LeanRules.Const) ∈ (blockOf Φ r S F).typeConsts := List.mem_map.2 ⟨f, hf, rfl⟩
    exact J.cst_vars R₁.typed.sig (List.mem_append_left _ hc) (R₁.typed.const _ (List.mem_append_left _ hc)) (Nat.le_of_eq (by show Ht f.name + 2 = M; rw [hT f hf, hM])) ((params_tel H).mono TE.le_axs)
  refine ⟨hL, ⟨fun _ h => h, two, Nat.le_refl _, fun f hf => ?_, fun k hk => ?_, fun q hq => ?_, fun f hf _ p hp => ?_, Port.lv_scoped hs, hl, params_tel H, fun f hf => indices_tel H hf,
    fun j f hf C hC => ctorJ R H hl hs hf hC fun a ha => ?_, hO.own, fun f hf => ?_, hO.proj, fun f hf h => (hO.eta f hf h).elim (fun h => ⟨h.1, h.2.2⟩) (·.2)⟩, Con₁, R₁⟩
  · have e : Ht f.name + 2 = M := by rw [hT f hf, hM]
    exact ⟨Nat.le_of_eq e.symm, Nat.le_of_eq e⟩
  · show Ht k.name + 2 = M; rw [hR k hk, hM]
  · show M = Ht (TE.eqnName q) + 2; rw [hL.eqn hq, hK, hM]
  · show M = Ht (.str p.typeName "rec") + 2; rw [hp, hL.rec hf, hK, hM]
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem ha
    exact ((hO.ctors j f hf C hC).fields p a hp).univ
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨ls, Ds, B₀, g, h1, h2⟩ := hO.nested i f hi
    have hi' : (blockOf Φ r S F).fams[(blockOf Φ r S F).own.length + i]? = some f := by
      rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
    have hg : g.outer = none := steps.outer h2.outer.1 h2.outer.2
    have en : f.name = g.name := h2.inst.name
    have ty : J (TE.E₁ (TE.sg Ht M V) (blockOf Φ r S F)) r.params.length (blockOf Φ r S F).params.reverse
        (f.at (blockOf Φ r S F) f.name) (f.at (blockOf Φ r S F) f.name) ((blockOf Φ r S F).famType f) := by
      rcases fams_from H' hi' with ⟨_, _, -, -, -, h3⟩ | ⟨g', s, J₀, h3, -, hJ, -, h6, hs', h8, -⟩
      · rw [hO.own f h3] at h1; cases h1
      obtain ⟨b', B₁, gF, t, A, P⟩ := place T H' hJ hs'
      have hn : f.name = gF.name := by
        rw [h8, (P.body.type s _ _ P.type P.fam).1]
        simp [famOf, DSkel.typeAt, h6, P.record, P.type]
      have h9 := (nest_typed T H H' R height hl hs hi' h3 hJ P).mono (TE.le_axs (cs := (blockOf Φ r S F).typeConsts))
      have hP₁ := hP.mono (TE.le_axs (cs := (blockOf Φ r S F).typeConsts))
      have hlen : (blockOf Φ r S F).ownTypes.length = (blockOf Φ r S F).own.length := by simp [ownTypes]
      have hsub := sub_types hP₁ (As := (blockOf Φ r S F).own.map (blockOf Φ r S F).famType) (τ := fun i => (blockOf Φ r S F).ownTypes.reverse[i]?.getD (.var (i - (blockOf Φ r S F).ownTypes.length)))
        (SubEq.id R₁.cl hP₁) (fun i => by rw [List.length_map, List.getElem?_eq_none (by simp [hlen]), Option.getD_none, hlen, Nat.add_sub_cancel]) fun j A hA => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
          obtain ⟨f', hf', rfl⟩ := hA
          have hj := (List.getElem?_eq_some_iff.1 hf').1
          have e : (blockOf Φ r S F).ownTypes.reverse[(blockOf Φ r S F).own.length - 1 - j]? = some (f'.at (blockOf Φ r S F) f'.name) := by
            rw [List.getElem?_reverse (by rw [hlen]; omega), hlen, show (blockOf Φ r S F).own.length - 1 - ((blockOf Φ r S F).own.length - 1 - j) = j by omega]
            simp [ownTypes, hf']
          simp only [List.length_map]
          rw [e, Option.getD_some, Term.subst_var]
          exact own_ty f' (List.mem_of_getElem? hf')
      rw [show Own.ownCtx (blockOf Φ r S F) = (((blockOf Φ r S F).own.map (blockOf Φ r S F).famType).mapIdx fun j A => A.shift j 0).reverse ++ (blockOf Φ r S F).params.reverse by
        rw [Own.ownCtx, List.reverse_append]; congr 2; exact List.ext_getElem? fun j => by simp [List.getElem?_mapIdx, Function.comp_def]] at h9
      have h10 := h9.subst R₁.cl hsub
      rw [subst_apps, Term.shift0_subst] at h10
      have e1 : f.at (blockOf Φ r S F) f.name = apps (.const gF.name (J₀.levels.map (lv r.params))) (J₀.params.map fun t => (tm r.params t).instMany (selves r S)) := by
        rw [← hn, h8]; rfl
      have e2 : ((blockOf Φ r S F).famType f).subst (fun k => (blockOf Φ r S F).ownTypes.reverse[k + (blockOf Φ r S F).own.length]?.getD (.var (k + (blockOf Φ r S F).own.length - (blockOf Φ r S F).ownTypes.length))) = (blockOf Φ r S F).famType f := by
        refine (Term.subst_congr fun k => ?_).trans Term.subst_var
        rw [List.getElem?_eq_none (by simp [hlen]), Option.getD_none, hlen, Nat.add_sub_cancel]
      rw [e2, List.map_map] at h10
      rw [e1, ← ownTypes_eq H']
      exact h10
    refine ⟨ls, Ds, B₀, g, h1, ⟨h2.outer.1, h2.outer.2, en.symm, TE.Instance.nargs h1 hg h2.inst⟩, h2.inst, fun C hC => ?_, ty⟩
    have e : f.at (blockOf Φ r S F) f.name = apps (.const g.name ls) Ds := by rw [Family.at, h1, en]
    rw [e] at ty
    obtain ⟨⟨-, -, h3⟩, -⟩ := Soulgem.Rules.head_const R₁ (hP.mono TE.le_axs) (List.mem_append_right _ (_root_.Laws.own_const h2.outer.1 h2.outer.2)) ty
    obtain ⟨a, -, b, h4, B⟩ := T.back B₀ h2.outer.1
    obtain ⟨n1, n2⟩ := names_home h4 B h2.outer.2
    show OwnTheory.Fits (Ht C.name + 2) M ls
    rw [height ((n2 C hC).trans n1.symm)]
    exact h3

end

end Soulgem.Conn.Bud
