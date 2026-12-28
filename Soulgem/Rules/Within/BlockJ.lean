module

public import Soulgem.Rules.Connect.Opened
public import Soulgem.Rules.Connect.Accept
public import Soulgem.Rules.Named
public import Soulgem.Rules.OwnKernel

/-! **The block of the rules**, typed within the budget at which the program ran, and so accepted by the rules. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block
open Soulgem.Rules
open Inj (J SubEq IsTel)
open OwnTheory (Within)
open Port (tm lv)

variable {Φ : Table} {H : Name → Nat} {V : LeanRules.Env}

/-! ### The environment that the block meets -/

theorem _root_.Soulgem.Rules.Kept.leads (K : Kept Φ H V) {B : Block} (h : .induct B ∈ V) : BlockLeads Φ B :=
  have ⟨_, _, _, _, _, _, h⟩ := K.blocks B h; h

/-- The facts on blocks that `connect` uses, of an environment that stands for declarations of the file. -/
theorem _root_.Soulgem.Rules.Kept.built (K : Kept Φ H V) (hP : Φ.Proper) : Built Φ V {a | Rules.Holds Φ V a} := by
  refine ⟨⟨_, K.wf⟩, fun k hk => ⟨k, hk, rfl⟩, ?_, fun B' h => ?_, fun a ha ps A v hd => ?_⟩
  · rintro a ⟨k, hk, rfl⟩ b hb
    obtain ⟨_, h1, h2, N⟩ := K.file.of hk hb
    obtain ⟨B, rfl, -⟩ := N.block b rfl
    obtain ⟨_, _, -, e, h3, h4, -⟩ := K.blocks B h1
    rw [e k h2, h3] at hb; cases hb; exact ⟨B, h1, h4⟩
  · obtain ⟨a, b, h1, -, h2, h3, -⟩ := K.blocks B' h; exact ⟨a, h1, b, h2, h3⟩
  · obtain ⟨k, hk, e⟩ := ha
    have e1 : Φ.home k.name = k.name := hP.home_plain (by rw [e]; exact hd) rfl
    have e2 : k.name = a := e1.symm.trans e
    obtain ⟨_, h1, _, N⟩ := K.file.of hk (e.symm ▸ hd)
    obtain ⟨T, rfl⟩ := N.defs ps A v rfl
    rw [e1] at h1
    refine ⟨T, ?_⟩
    have hq : (⟨ps.length, .const k.name (Level.params ps.length), named ps v⟩ : LeanRules.Eqn) ∈ V.eqns := List.mem_flatMap.2 ⟨_, h1, .head _⟩
    obtain ⟨_, _, -, -, h2⟩ := (K.typed.eqn _ hq).typed (K.typed.at _).closed
    have ha : v.atoms = ∅ := hP.atoms _ (Φ.mem_of_decl hd) v (by simp [RawDecl.trees])
    rw [← e2, ← named_tm (n := ps.length) (v := fun _ => .var 0) ha (below_tm ha h2.levels.1)]
    exact h1

variable {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}

/-- What a run shows of the block `c` over `V`, and what `connect` asks beside it. -/
structure Met (Φ : Table) (H : Name → Nat) (V : LeanRules.Env) (c : Name) (r : RawBlock) (S F : DSkel) (Ms : List Nest) (Gs : Nat → List Tree) : Prop where
  kept : Kept Φ H V
  proper : Φ.Proper
  decl : Φ.decl c = some (.block r)
  new : ¬ Rules.Holds Φ V c
  low : ∀ k ∈ V.consts, H k.name ≤ H c
  run : Delivered (within Φ (TE.sg H (H c + 2) V)) {a | Rules.Holds Φ V a} c r S F Ms Gs
  rules : Delivered (Conn.rules Φ V) {a | Rules.Holds Φ V a} c r S F Ms Gs
  beside : Beside Φ r S F

namespace Met
variable (Q : Met Φ H V c r S F Ms Gs)
include Q

theorem ready : TE.Ready (TE.sg H (H c + 2) V) (Inj.TyIn H V) := Inj.ready Q.kept.steps Q.kept.typed

theorem built : Built Φ V {a | Rules.Holds Φ V a} := Q.kept.built Q.proper

theorem seen : Seen Φ H (H c + 2) V {a | Rules.Holds Φ V a} c r S F Ms Gs := ⟨Q.built, Q.decl, Q.new, Q.run, Q.rules, Q.ready, Q.kept.file.height⟩

theorem names : ((LeanRules.Env.consts (.induct (blockOf Φ r S F) :: V)).map (·.name)).Nodup := names_ok Q.seen

theorem home : Φ.home c = c := Table.Proper.home_self Q.proper Q.decl

theorem const_home {k : LeanRules.Const} (h : k ∈ (Decl.induct (blockOf Φ r S F)).consts) : Φ.home k.name = c :=
  Φ.home_of_declares Q.decl (block_names Q.rules ▸ List.mem_map_of_mem h : k.name ∈ r.names)

theorem height {k : LeanRules.Const} (h : k ∈ (Decl.induct (blockOf Φ r S F)).consts) : H k.name = H c := Q.kept.file.height ((Q.const_home h).trans Q.home.symm)

theorem key : H (OwnTheory.blockKey (blockOf Φ r S F)) = H c := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (nonempty_ok Q.rules)
  have h1 : 0 < (blockOf Φ r S F).fams.length := List.length_pos_of_mem (List.mem_append_left _ hf)
  have := Q.height (List.mem_append_right _ (List.getElem_mem (l := (blockOf Φ r S F).recConsts) (n := 0) (by simpa [Block.recConsts] using h1)))
  simpa [Block.recConsts, OwnTheory.blockKey] using this

theorem height_type {f : Family} (hf : f ∈ (blockOf Φ r S F).own) : H f.name = H c :=
  Q.height (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun f => (⟨f.name, (blockOf Φ r S F).univs, pis (blockOf Φ r S F).params ((blockOf Φ r S F).famType f)⟩ : LeanRules.Const)) hf)))

theorem height_rest {k : LeanRules.Const} (h : k ∈ (blockOf Φ r S F).ctorConsts ++ (blockOf Φ r S F).recConsts) : H k.name = H c :=
  Q.height (List.append_assoc .. ▸ List.mem_append_right _ h : k ∈ (blockOf Φ r S F).typeConsts ++ (blockOf Φ r S F).ctorConsts ++ (blockOf Φ r S F).recConsts)

theorem level : TE.LevelD H (.induct (blockOf Φ r S F)) := ⟨fun _ hf => Nat.le_of_eq ((Q.height_type hf).trans Q.key.symm), fun _ hk => (Q.height_rest hk).trans Q.key.symm⟩

/-- The types of the block and the rest of the environment, typed. -/
theorem types_ready : ∃ Con, TE.Ready (TE.E₁ (TE.sg H (H c + 2) V) (blockOf Φ r S F)) Con := by
  have hJ : ∀ k ∈ (blockOf Φ r S F).typeConsts, TE.ConstTyped (TE.sg H 0 V) k := fun k hk => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
    obtain ⟨l, h1⟩ := famType_ty Q.ready Q.run (List.mem_append_left _ hf)
    obtain ⟨l', h2⟩ := IsTel.pis (Γ := []) (params_tel Q.run) (by rw [List.append_nil]; exact h1)
    refine ⟨l', ?_⟩
    show J (TE.sg H (H f.name + 2) V) r.params.length ([]) _ _ _
    rw [Q.height_type hf]; exact h2
  obtain ⟨h1, h2⟩ := TE.typed_types Q.kept.steps Q.kept.typed hJ (TE.types_nodup (S := TE.sg H (H c + 2) V) rfl Q.names)
  obtain ⟨Con₁, h3⟩ := Inj.model (H := H) _ h1 h2 (H c + 2)
  exact ⟨Con₁, TE.sig_types ▸ h3⟩

theorem flags : ∃ i, Port.FlagsOK Φ.version.legacy (blockOf Φ r S F) i ∧ ((∃ t ∈ r.types, t.predicative = true) → i = false) := flags_ok Q.seen Q.beside.file Q.beside.version

/-- **The premises of a block within the budget**, from what a run shows of it. -/
theorem blockJ : TE.BlockJ V (TE.sg H (H c + 2) V) (H c + 2) (blockOf Φ r S F) := by
  obtain ⟨Con₁, R₁⟩ := Q.types_ready
  obtain ⟨_, G, -⟩ := Q.flags
  have hP := params_ctx Q.run
  have own_ty : ∀ f ∈ (blockOf Φ r S F).own, J (TE.E₁ (TE.sg H (H c + 2) V) (blockOf Φ r S F)) r.params.length (blockOf Φ r S F).params.reverse
      (f.at (blockOf Φ r S F) f.name) (f.at (blockOf Φ r S F) f.name) ((blockOf Φ r S F).famType f) := fun f hf => by
    rw [TE.own_at (own_none f hf)]
    have hc : (⟨f.name, (blockOf Φ r S F).univs, pis (blockOf Φ r S F).params ((blockOf Φ r S F).famType f)⟩ : LeanRules.Const) ∈ (blockOf Φ r S F).typeConsts := List.mem_map.2 ⟨f, hf, rfl⟩
    exact J.cst_vars R₁.typed.sig (List.mem_append_left _ hc) (R₁.typed.const _ (List.mem_append_left _ hc)) (Nat.le_of_eq (by show H f.name + 2 = H c + 2; rw [Q.height_type hf])) ((params_tel Q.run).mono TE.le_axs)
  refine ⟨fun _ h => h, Nat.succ_pos _, Nat.le_refl _, fun f hf => ?_, fun k hk => ?_, fun q hq => ?_, fun f hf _ p hp => ?_, Port.lv_scoped (level_in Q.run), level_within Q.ready Q.run, params_tel Q.run,
    fun f hf => indices_tel Q.run hf, fun j f hf C hC => ctorJ Q.ready Q.run hf hC, own_none, fun f hf => ?_, G.canProj, G.canEta Q.seen.firstReached⟩
  · show H c + 2 ≤ H f.name + 2 ∧ H f.name + 2 ≤ H c + 2
    rw [Q.height_type hf]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · show H k.name + 2 = H c + 2; rw [Q.height_rest hk]
  · show H c + 2 = H (TE.eqnName q) + 2; rw [Q.level.eqn hq, Q.key]
  · show H c + 2 = H (.str p.typeName "rec") + 2; rw [hp, Q.level.rec hf, Q.key]
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨ls, Ds, B₀, g, h1, W⟩ := Q.seen.nested hi
    have hi' : (blockOf Φ r S F).fams[(blockOf Φ r S F).own.length + i]? = some f := by
      rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
    have en : f.name = g.name := W.block.2.2.1.symm
    have ty : J (TE.E₁ (TE.sg H (H c + 2) V) (blockOf Φ r S F)) r.params.length (blockOf Φ r S F).params.reverse
        (f.at (blockOf Φ r S F) f.name) (f.at (blockOf Φ r S F) f.name) ((blockOf Φ r S F).famType f) := by
      rcases fams_from Q.run hi' with ⟨_, _, -, -, -, h3⟩ | ⟨g', s, J₀, h3, -, hJ, -, h6, hs', h8, -⟩
      · rw [own_none f h3] at h1; cases h1
      obtain ⟨b', B₁, gF, t, A, P⟩ := place Q.built Q.run hJ hs'
      have hn : f.name = gF.name := by
        rw [h8, (P.body.type s _ _ P.type P.fam).1]
        simp [famOf, DSkel.typeAt, h6, P.record, P.type]
      have h9 := (Q.seen.nestJ hi' h3 hJ P).mono (TE.le_axs (cs := (blockOf Φ r S F).typeConsts))
      have hP₁ := hP.mono (TE.le_axs (cs := (blockOf Φ r S F).typeConsts))
      have hlen : (blockOf Φ r S F).ownTypes.length = (blockOf Φ r S F).own.length := by simp [ownTypes]
      have hsub := sub_types hP₁ (As := (blockOf Φ r S F).own.map (blockOf Φ r S F).famType) (τ := fun i => (blockOf Φ r S F).ownTypes.reverse[i]?.getD (.var (i - (blockOf Φ r S F).ownTypes.length)))
        (SubEq.id R₁.cl hP₁) (fun i => by rw [List.length_map, List.getElem?_eq_none (by simp [hlen]), Option.getD_none, hlen, Nat.add_sub_cancel]) fun j A hA => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
          obtain ⟨f', hf', rfl⟩ := hA
          have hj := (List.getElem?_eq_some_iff.1 hf').1
          have e : (blockOf Φ r S F).ownTypes.reverse[(blockOf Φ r S F).own.length - 1 - j]? = some (f'.at (blockOf Φ r S F) f'.name) := by
            grind [ownTypes]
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
      rw [e1, ← ownTypes_eq Q.rules]
      exact h10
    refine ⟨ls, _, B₀, g, h1, ⟨W.block.1, W.block.2.1, en.symm, by simpa using W.block.2.2.2⟩, W.inst h1, fun x hx => ?_, ty⟩
    have e : f.at (blockOf Φ r S F) f.name = apps (.const g.name ls) (Ds.map (·.instMany (blockOf Φ r S F).ownTypes)) := by rw [Family.at, h1, en]
    rw [e] at ty
    obtain ⟨⟨-, -, h3⟩, -⟩ := Soulgem.Rules.head_const R₁ (hP.mono TE.le_axs) (List.mem_append_right _ (_root_.Laws.own_const W.block.1 W.block.2.1)) ty
    have ⟨k, hk, e⟩ : ∃ k ∈ (Decl.induct B₀).consts, k.name = x := by
      rcases hx with rfl | hx
      · have h4 : 0 < B₀.fams.length := List.length_pos_of_mem (List.mem_append_left _ W.block.2.1)
        exact ⟨_, List.mem_append_right _ (List.getElem_mem (l := B₀.recConsts) (n := 0) (by simpa [Block.recConsts] using h4)), by simp [Block.recConsts, OwnTheory.blockKey]⟩
      · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, W.block.2.1, List.mem_map_of_mem hC⟩)), rfl⟩
    subst e
    show OwnTheory.Fits (H k.name + 2) (H c + 2) ls
    rw [Q.kept.file.height (have ⟨_, _, _, e, _⟩ := Q.kept.blocks B₀ W.block.1; (e k hk).trans (e _ (TE.typeConst_mem W.block.2.1)).symm)]
    exact h3

theorem ctor_ctx {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) {j : Nat} (hj : j ≤ C.fields.length) :
    Inj.CtxOK (TE.sg H (H c + 2) V) r.params.length ((blockOf Φ r S F).ctorCtx C j) := Q.seen.ctorCtxJ hf hC hj

theorem conv_forms : ConvForms (fun Γ t t' => ∃ T, J (TE.E₁ (TE.sg H (H c + 2) V) (blockOf Φ r S F)) (blockOf Φ r S F).univs Γ t t' T) (blockOf Φ r S F) := by
  intro j f hf C hC p a ha γ j' is hr u e hu
  obtain ⟨-, T, h⟩ := (Q.blockJ.ctors j f hf C hC).recur p a γ j' is ha hr
  have hΓ := Q.ctor_ctx hf hC (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1)
  exact ⟨T, (J.trans h (((h.regular Q.ready.cl hΓ).2.2.gen Q.ready hΓ).levels Q.ready hΓ e hu)).mono TE.le_axs⟩

/-- Typed equality over the block's types is typing and conversion in the rules. -/
theorem back₁ {n : Nat} {Γ : Ctx} {e e' A : Term} (h : J (TE.E₁ (TE.sg H (H c + 2) V) (blockOf Φ r S F)) n Γ e e' A) : HasType (typesEnv V (blockOf Φ r S F)) n Γ e A ∧ DefEq (typesEnv V (blockOf Φ r S F)) n Γ e e' := by
  obtain ⟨_, R₁⟩ := Q.types_ready
  rw [← TE.sig_types] at h R₁
  exact ⟨(h.back R₁.cl).1, (h.back R₁.cl).2.2⟩

/-- **The block is accepted by the rules.** -/
theorem ok : Block.OK Φ.version.legacy V (blockOf Φ r S F) := by
  obtain ⟨_, G, -⟩ := Q.flags
  refine ⟨Port.lv_scoped (level_in Q.run), Q.seen.params, nonempty_ok Q.run, fun _ => Q.seen.indices, fun _ _ hf _ hC => Q.seen.ctor hf hC, own_none, fun i f hf => ?_, G.canProj, G.canEta Q.seen.firstReached, G.canLargeElim⟩
  obtain ⟨ls, Ds, B₀, g, ho, W⟩ := Q.seen.nested hf
  obtain ⟨_, _, _, _, N⟩ := Q.blockJ.nested f (List.mem_of_getElem? hf)
  exact ⟨ls, _, B₀, g, ho, {
    outer := ⟨W.block.1, W.block.2.1⟩
    inst := W.inst ho
    mentions := W.mentions own_none
    uniform := ⟨Ds, W.clean, rfl⟩
    reached := W.reached
    together := W.together
    follows := OwnTheory.followsBy_iff.2 (Q.seen.follows (fun _ => Q.kept.leads) Q.beside.notSelf (fun j f hf C hC p a ha γ j' is hr u e hu => have ⟨_, h⟩ := Q.conv_forms j f hf C hC p a ha γ j' is hr u e hu; (Q.back₁ h).2) hf ho W)
    typed := (Q.back₁ N.typed).1 }⟩

theorem body : Body r (blockOf Φ r S F) := by
  obtain ⟨_, G, h⟩ := Q.flags
  exact body_ok Q.decl Q.new Q.rules fun h3 => G.predicative (h h3)

theorem declJ : TE.DeclJ H V (.induct (blockOf Φ r S F)) := by
  refine ⟨Q.ok.older_true, Q.level, H c + 2, ?_⟩
  rw [TE.bsg, Q.key]
  refine ⟨Q.blockJ, fun f hf ls Ds ho => ?_, Q.types_ready⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
  obtain ⟨_, _, B₁, g₁, h1, W⟩ := Q.seen.nested hi
  cases ho.symm.trans h1
  exact ⟨B₁, W.block.1, W.block.2.2.1 ▸ List.mem_map_of_mem W.block.2.1, Q.seen.follows (fun _ => Q.kept.leads) Q.beside.notSelf Q.conv_forms hi h1 W⟩

end Met

end Soulgem.Conn
