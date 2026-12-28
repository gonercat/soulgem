module

public import Soulgem.Rules.Connect.NestTy
public import Soulgem.Rules.Connect.Lev
public import Soulgem.Rules.Connect.Near
public import Soulgem.Rules.Connect.OwnReads

/-! The types, constructors and containers of the block that a run shows, typed within the budget at which it ran, and so in the rules. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block
open Inj hiding lev
open OwnTheory (Within)
open Port (tm lv tm_lift tm_apps)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {X : Sig} {Con : TyD → Prop} {n : Nat}

theorem apps_args (hE : Inj.ClosedEnv X) {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) : ∀ {as : List Term} {f T : Term}, J X n Γ (apps f as) (apps f as) T →
    (∃ T, J X n Γ f f T) ∧ ∀ a ∈ as, ∃ T, J X n Γ a a T
  | [], _, _, h => ⟨⟨_, h⟩, nofun⟩
  | a :: as, f, _, h => by
    obtain ⟨⟨_, h1⟩, h2⟩ := apps_args hE hΓ (as := as) (f := .app f a) h
    obtain ⟨_, _, h3, h4⟩ := h1.app_inv hE hΓ
    exact ⟨⟨_, h3⟩, fun b hb => (List.mem_cons.1 hb).elim (fun e => ⟨_, e ▸ h4⟩) (h2 b)⟩

/-- Arguments of one function are arguments of every function with the same parameters. -/
theorem apps_retype (R : TE.Ready X Con) {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) {Q Q' : Term} : ∀ {P : Tele} {as : List Term} {ρ : Nat → Term} {f f' T : Term}, as.length = P.length →
    J X n Γ f f ((pis P Q).subst ρ) → J X n Γ f' f' ((pis P Q').subst ρ) → J X n Γ (apps f as) (apps f as) T →
    J X n Γ (apps f' as) (apps f' as) (Q'.subst (pushes ρ as))
  | [], [], _, _, _, _, _, _, h, _ => h
  | A :: P, a :: as, ρ, f, f', T, hl, hf, hf', h => by
    obtain ⟨⟨_, h1⟩, -⟩ := apps_args R.cl hΓ (as := as) (f := .app f a) h
    obtain ⟨A', B', h2, h3⟩ := h1.app_inv R.cl hΓ
    have h4 : J X n Γ a a (A.subst ρ) := by
      rcases h2.uniq R hΓ hf with ⟨_, e⟩ | ⟨_, _, e, -⟩
      · obtain ⟨_, e⟩ := (R.inj.pi hΓ e).1; exact .conv h3 e
      · cases e
    have h5 := J.ap R.cl hΓ (B := (pis P Q).subst (up ρ)) hf h4
    have h6 := J.ap R.cl hΓ (B := (pis P Q').subst (up ρ)) hf' h4
    rw [Inj.up_inst] at h5 h6
    exact apps_retype R hΓ (P := P) (as := as) (f := .app f a) (f' := .app f' a) (by simpa using hl) h5 h6 h

theorem tele_of {n : Nat} {ps : List Name} : ∀ {As Γ : List Tree},
    (∀ (i : Nat) A, As[i]? = some A → ∃ l, J X n (ctxOf ps (Γ ++ As.take i)) (tm ps A) (tm ps A) (.sort l)) → IsTel X n (ctxOf ps Γ) (As.map (tm ps))
  | [], _, _ => trivial
  | A :: As, Γ, h => ⟨by simpa using h 0 A rfl, by
      rw [← ctxOf_snoc]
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
    obtain ⟨h6, h7⟩ := form_occ R hG (hR.snoc (A := A) (ρ := .plain) (fun _ => nofun)) (by rw [List.map_append]; exact (ctxOf_snoc (ps := ps)).symm ▸ hΓ') h3 h4
    rw [List.map_append, List.map_cons, List.map_nil, ctxOf_snoc] at h7
    have h8 := J.pi hA hA (h7.at_ R hΓ' hb)
    have h9 : Eqv X ps.length (ctxOf ps (Δ.map Prod.fst)) _ _ := ⟨_, h8⟩
    refine ⟨h6, Eqv.trans R hΓ h1.eq ?_⟩
    grind [Tele.shift, pis, tm]
  | .recur k is', d, e, Δ, t, γ, j, is, hR, hΓ, ⟨h1, h2⟩, h => by
    cases h
    rcases h2 with ⟨i, h3, h4⟩ | ⟨g, s, C, Ds, -, h3, -⟩
    · obtain ⟨-, h5, rfl⟩ := hR.only i k h3
      refine ⟨h5, ?_⟩
      have h6 : Eqv X ps.length (ctxOf ps (Δ.map Prod.fst)) (tm ps t) (tm ps ((Tree.bvar (d + (m - 1 - k.2))).apps is')) := h4.eq
      rw [tm_apps] at h6
      have e : (is'.map fun t => lower m d (tm ps t)).map (·.shift m d) = is'.map (tm ps) := by
        rw [List.map_map]
        exact List.map_congr_left fun a ha => lower_shift (ps := ps) (hR.free (fun _ h => h) (h1 a ha))
      simp only [List.length_nil, Nat.add_zero, Nat.zero_add]
      rw [e]; exact h6
    · rw [hG] at h3; cases h3

/-- A form without recursion: the field's type equals one that reads no variable of a type. -/
theorem form_free (R : TE.Ready X Con) {ps : List Name} {m : Nat} {G : Nat → Nat → Option Tree} {o} : ∀ {φ : DForm} {d e : Nat} {Δ : Cxt} {t : Tree}, Roles m d Δ →
    CtxOK X ps.length (ctxOf ps (Δ.map Prod.fst)) → φ.Holds (within Φ X) D ps (selfLevels ps) G o e Δ t → formOf ps m d φ = none → ∃ A : Term, Eqv X ps.length (ctxOf ps (Δ.map Prod.fst)) (tm ps t) (A.shift m d)
  | .const, d, _, _, _, hR, _, ⟨u, h1, h2⟩, _ => ⟨lower m d (tm ps u), by rw [lower_shift (hR.free (fun _ h => h) h2)]; exact h1.eq⟩
  | .recur .., _, _, _, _, _, _, _, h => by cases h
  | .pi A φ, d, e, Δ, t, hR, hΓ, ⟨b, h1, h2, h3⟩, h => by
    simp only [formOf, Option.map_eq_none_iff] at h
    obtain ⟨l, -, h5, -⟩ := h1.sort
    have h5 : J X ps.length (ctxOf ps (Δ.map Prod.fst)) (.pi (tm ps A) (tm ps b)) (.pi (tm ps A) (tm ps b)) (.sort (lv ps l)) := h5
    obtain ⟨l1, l2, hA, hb⟩ := h5.pi_inv R.cl hΓ
    have hΓ' : CtxOK X ps.length (tm ps A :: ctxOf ps (Δ.map Prod.fst)) := ⟨⟨_, hA⟩, hΓ⟩
    obtain ⟨B, h4⟩ := form_free R (hR.snoc (A := A) (ρ := .plain) (fun _ => nofun)) (by rw [List.map_append]; exact (ctxOf_snoc (ps := ps)).symm ▸ hΓ') h3 h
    rw [List.map_append, List.map_cons, List.map_nil, ctxOf_snoc] at h4
    have e1 := lower_shift (ps := ps) (hR.free (fun _ h => h) h2)
    refine ⟨.pi (lower m d (tm ps A)) B, Eqv.trans R hΓ h1.eq ?_⟩
    simp only [Term.shift, e1]
    exact ⟨_, J.pi hA hA (h4.at_ R hΓ' hb)⟩

theorem ctx_back {H : Name → Nat} {m : Nat} (hE : Inj.ClosedEnv (TE.sg H m E)) : ∀ {Γ : Ctx}, Inj.CtxOK (TE.sg H m E) n Γ → Needs.CtxOK E n Γ
  | [], _ => .nil
  | _ :: _, ⟨⟨l, h⟩, h'⟩ => (ctx_back hE h').cons ⟨l, (h.back hE).1⟩

section
variable (R : TE.Ready X Con) (H : Delivered (within Φ X) D c r S F Ms Gs)
include H

theorem params_tel : IsTel X r.params.length ([]) (blockOf Φ r S F).params := by
  have := tele_of (X := X) (n := r.params.length) (ps := r.params) (As := S.params.map Prod.fst) (Γ := []) fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h1, rfl⟩ := hA
    exact ⟨_, (H.facts.typing.params i B l h1).1⟩
  simpa [blockOf, ctxOf, Function.comp_def] using this

theorem indices_tel {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) : IsTel X r.params.length (blockOf Φ r S F).params.reverse f.indices := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hf
  obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get H hp
  obtain ⟨ix, h2, -⟩ := ix_get H (p := p) (by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1)
  have := tele_of (X := X) (n := r.params.length) (ps := r.params) (As := ix.map Prod.fst) (Γ := F.params.map Prod.fst) fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h3, rfl⟩ := hA
    exact ⟨_, (H.flatTyping.indices p ix i B l h2 h3).1.1⟩
  simpa [blockOf, famOf, ctxOf, h2, Function.comp_def, H.flat.params, List.getD_eq_getElem?_getD] using this

theorem params_ctx : CtxOK X r.params.length (blockOf Φ r S F).params.reverse := by
  have := (params_tel H).ctx (Γ := []) trivial; rwa [List.append_nil] at this

include R

/-- The level of the block is within the budget at which its first type was shown. -/
theorem level_within : Within (lv r.params S.level) X.M := by
  obtain ⟨t, _, h1, -⟩ := H.facts.record.first
  have h0 : 0 < S.own.length := H.facts.record.ntypes ▸ (List.getElem?_eq_some_iff.1 h1).1
  have h2 := List.getElem?_eq_getElem h0
  have h3 : 0 < S.indices.length := by rw [H.facts.typing.lengths.2, ← H.facts.typing.lengths.1]; exact h0
  have h4 := H.facts.typing.own 0 _ _ h2 (List.getElem?_eq_getElem h3)
  obtain ⟨l, h5, -⟩ := H.facts.groups.sorts 0 _ h2
  rw [List.take_zero, List.append_nil, Tree.lift_zero] at h5
  rw [h4, Port.tm_foldr .pi] at h5
  have hΓ := params_ctx H
  have e : (S.paramCxt.trees.map (tm r.params)).reverse = (blockOf Φ r S F).params.reverse := by
    rw [show S.paramCxt.trees = S.params.map Prod.fst from S.paramCxt_trees]; simp [blockOf]
  rw [e] at h5
  exact (Inj.IsTel.of_pis R.cl hΓ h5).2.2

theorem famType_ty {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) :
    ∃ l, J X r.params.length (blockOf Φ r S F).params.reverse ((blockOf Φ r S F).famType f) ((blockOf Φ r S F).famType f) (.sort l) :=
  IsTel.pis (indices_tel H hf) (.sort (Port.lv_scoped (level_in H)) (Port.lv_scoped (level_in H)) (fun _ => rfl) (level_within R H))

/-- Parameters, then one variable for each type of a list of types below the parameters. -/
theorem types_ctx {fs : List Family} (h : ∀ f ∈ fs, f ∈ (blockOf Φ r S F).fams) :
    CtxOK X r.params.length ((fs.mapIdx fun j f => ((blockOf Φ r S F).famType f).shift j 0).reverse ++ (blockOf Φ r S F).params.reverse) := by
  have h1 := (TE.nd_ty (Ξ := []) R.cl (params_ctx H) (As := fs.map (blockOf Φ r S F).famType) fun A hA => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    exact famType_ty R H (h f hf)).ctx (params_ctx H)
  have e : TE.nd 0 (fs.map (blockOf Φ r S F).famType) = fs.mapIdx fun j f => ((blockOf Φ r S F).famType f).shift j 0 :=
    List.ext_getElem (by simp [TE.nd]) fun i _ _ => by simp [TE.nd, LeanRules.Term.shift_wk]
  rw [← e]; exact h1

theorem ctor_ctx {p i : Nat} {q : Soulgem.Ctor} {G : DCtor} (h3 : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    ∀ j ≤ G.fields.length, CtxOK X r.params.length (ctxOf r.params (F.base.trees ++ G.fields.take j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [← ctorCtx_eq H (p := p) (i := i) (q := q)]
    simpa [Block.ctorCtx] using types_ctx R H (fs := (blockOf Φ r S F).fams) fun _ h => h
  | succ j ih =>
    intro hj
    have ht := List.getElem?_eq_getElem hj
    obtain ⟨l, -, -, l3⟩ := H.flatTyping.fields p i G j _ h3 ht
    rw [List.take_add_one, ht, Option.toList_some, ← List.append_assoc, ctxOf_snoc]
    exact ⟨⟨_, l3.1⟩, ih (Nat.le_of_succ_le hj)⟩

/-- **The constructors, typed within the budget.** -/
theorem ctorJ {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) : TE.CtorJ X (blockOf Φ r S F) p C := by
  obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get H hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get H h1 hC
  obtain ⟨φ, h5, h6, h7, -⟩ := H.flatGroups.own p i G h3
  have h5 : formsAt F.forms p i = some φ := h5
  have key : ∀ (j : Nat) (a : Field), (ctorOf r F p i q G).fields[j]? = some a → ∃ t ψ l, a.type = tm r.params t ∧ a.level = lv r.params l ∧ a.recur = formOf r.params F.own.length j ψ ∧
      LevelOk r.params (selfLevels r.params) l F.level ∧ (within Φ X).sort r.params (selfLevels r.params) (F.base.trees ++ G.fields.take j) t l ∧
      (∃ o, ψ.Holds (within Φ X) D r.params (selfLevels r.params) (F.former Φ) o j (F.base ++ Cxt.fields G φ j) t) ∧ Roles F.own.length j (F.base ++ Cxt.fields G φ j) ∧
      ctxOf r.params ((F.base ++ Cxt.fields G φ j).map Prod.fst) = (blockOf Φ r S F).ctorCtx (ctorOf r F p i q G) j ∧ CtxOK X r.params.length (ctxOf r.params ((F.base ++ Cxt.fields G φ j).map Prod.fst)) := by
    intro j a hj
    simp only [ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hj := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ht).1
    obtain ⟨ψ, hφ⟩ : ∃ ψ, φ[j]? = some ψ := ⟨_, List.getElem?_eq_getElem (h6 ▸ (List.getElem?_eq_some_iff.1 ht).1)⟩
    obtain ⟨l, l1, l2, l3⟩ := H.flatTyping.fields p i G j t h3 ht
    have e : (F.base ++ Cxt.fields G φ j).map Prod.fst = F.base.trees ++ G.fields.take j := by rw [List.map_append]; exact congrArg _ (DCtor.fields_trees h6 _)
    exact ⟨t, ψ, l, rfl, by simp only [l1, Option.getD_some], by simp only [h5, Option.getD_some, hφ, Option.bind_some], l2, l3, ⟨_, (h7 j t _ ht hφ).2⟩, base_roles (F := F) h6 hj,
      by rw [ctorCtx_eq H, e], e ▸ ctor_ctx R H (q := q) h3 j hj⟩
  refine ⟨fun j a hj => ?_, fun a ha => ?_, fun j a γ j' is hj hs => ?_, fun j a hj hs => ?_, ?_⟩
  · obtain ⟨t, ψ, l, e1, e2, -, -, l3, -⟩ := key j a hj
    rw [ctorCtx_eq H, e1, e2]; exact l3.1
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨t, ψ, l, -, e2, -, l2, l3, -⟩ := key j a hj
    rw [e2]; exact ⟨levelOK (levelsIn_of_scoped l3.1.levels.2.2) (level_in H) (H.flat.level ▸ l2), l3.2⟩
  · obtain ⟨t, ψ, l, e1, -, e3, -, -, ⟨_, h8⟩, hR, e, hΓ⟩ := key j a hj
    rw [e1, Block.occurrence, fams_length H, ← e]
    exact form_occ R (fun g s => by simp [DSkel.former, H.flat.insts]) hR hΓ h8 (e3.symm.trans hs)
  · obtain ⟨t, ψ, l, e1, -, e3, -, -, ⟨_, h8⟩, hR, e, hΓ⟩ := key j a hj
    rw [e1, fams_length H, ← e]
    exact form_free R hR hΓ h8 (e3.symm.trans hs)
  · have ⟨ix, h8, _⟩ := ix_get H (p := p) (by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1)
    have h9 := (H.flatTyping.targets p i G ix h3 h8).2.1
    rw [ctorCtx_eq H, show (ctorOf r F p i q G).fields.length = G.fields.length by simp [ctorOf], List.take_length, target_eq H h3]
    rw [H.flat.level] at h9; exact h9

end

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

/-- **What a run shows of the block `c`** over the environment `E`, within the budget `M` of the heights `Ht`. -/
structure Seen (Φ : Table) (Ht : Name → Nat) (M : Nat) (E : LeanRules.Env) (D : Set Name) (c : Name) (r : RawBlock) (S F : DSkel) (Ms : List Nest) (Gs : Nat → List Tree) : Prop where
  built : Built Φ E D
  decl : Φ.decl c = some (.block r)
  new : c ∉ D
  run : Delivered (within Φ (TE.sg Ht M E)) D c r S F Ms Gs
  rules : Delivered (rules Φ E) D c r S F Ms Gs
  ready : TE.Ready (TE.sg Ht M E) (Inj.TyIn Ht E)
  height : ∀ {a b}, Φ.home a = Φ.home b → Ht a = Ht b

section
variable {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs)
include Q

/-- A container at its arguments, the types of the block as variables. -/
theorem Seen.nestJ {p g s : Nat} {J₀ : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J₀) (P : Place E Φ D r S g s J₀ b' B₀ gF t A) :
    J (TE.sg Ht M E) r.params.length (Own.ownCtx (blockOf Φ r S F)) (apps (.const gF.name (J₀.levels.map (lv r.params))) (J₀.params.map (tm r.params)))
      (apps (.const gF.name (J₀.levels.map (lv r.params))) (J₀.params.map (tm r.params))) (((blockOf Φ r S F).famType f).shift (blockOf Φ r S F).own.length 0) := by
  obtain ⟨T, -, -, H, -, R, height⟩ := Q
  obtain ⟨s₀, C₀, h1, Y, h2⟩ := (H.facts.groups.insts g J₀ hJ).2.1.typed
  rw [DSkel.former, hJ, Option.bind_some, P.decl] at h1
  dsimp only at h1
  have hΓ : CtxOK (TE.sg Ht M E) r.params.length (Own.ownCtx (blockOf Φ r S F)) := by
    simpa [Own.ownCtx] using types_ctx R H (fs := (blockOf Φ r S F).own) fun _ h => List.mem_append_left _ h
  obtain ⟨g₀, hg₀, e₀⟩ : ∃ g₀ ∈ B₀.own, C₀ = .const g₀.name J₀.levels := by
    cases h3 : b'.types[s₀]? with
    | none => simp [h3] at h1
    | some t₀ =>
      have h4 := List.getElem?_eq_getElem (l := B₀.own) (i := s₀) (by rw [P.body.ntypes]; exact (List.getElem?_eq_some_iff.1 h3).1)
      refine ⟨_, List.mem_of_getElem? h4, ?_⟩
      rw [(P.body.type s₀ t₀ _ h3 h4).1]
      simpa [h3] using h1.symm
  subst e₀
  rw [tm_apps, tm, ← ownCtx_eq H] at h2
  have cg {g' : Family} (hg : g' ∈ B₀.own) : (⟨g'.name, B₀.univs, pis B₀.params (B₀.famType g')⟩ : LeanRules.Const) ∈ (TE.sg Ht M E).consts := _root_.Laws.own_const P.block hg
  obtain ⟨⟨a1, a2, a3⟩, h3⟩ := Soulgem.Rules.head_const R hΓ (cg hg₀) h2
  have hgF := List.mem_of_getElem? P.fam
  have h4 := J.cst (Γ := Own.ownCtx (blockOf Φ r S F)) R.typed.sig (cg hgF) (R.typed.const _ (cg hgF)) a1 a2 (by
    have e : Ht gF.name = Ht g₀.name := height ((names_home P.decl P.body hgF).1.trans (names_home P.decl P.body hg₀).1.symm)
    show OwnTheory.Fits (Ht gF.name + 2) M _
    rw [e]; exact a3)
  have h5 := apps_retype R hΓ (P := B₀.params.map (·.instL (J₀.levels.map (lv r.params)))) (ρ := .var) (Q := (B₀.famType g₀).instL (J₀.levels.map (lv r.params))) (Q' := (B₀.famType gF).instL (J₀.levels.map (lv r.params)))
    (by simp [P.nparams]) (by rw [Term.subst_var, ← instL_pis]; exact h3) (by rw [Term.subst_var, ← instL_pis]; exact h4) h2
  rw [← LeanRules.Term.instMany_eq] at h5
  have hl' : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have h6 := (nest_type H T hf hk hJ P).2
  have e := P.spelt
  rw [← h6] at e
  rw [hl']
  obtain ⟨u, h7⟩ := famType_ty R H (List.mem_of_getElem? hf)
  have h8 : J (TE.sg Ht M E) r.params.length (Own.ownCtx (blockOf Φ r S F)) (((blockOf Φ r S F).famType f).shift r.types.length 0) (((blockOf Φ r S F).famType f).shift r.types.length 0) (.sort u) := by
    have e1 : Own.ownCtx (blockOf Φ r S F) = ((blockOf Φ r S F).own.mapIdx fun j f => ((blockOf Φ r S F).famType f).shift j 0).reverse ++ (blockOf Φ r S F).params.reverse := by simp [Own.ownCtx]
    rw [e1] at hΓ ⊢
    have := h7.subst R.cl (SubEq.wk R.cl hΓ)
    rwa [← LeanRules.Term.shift_wk, List.length_reverse, List.length_mapIdx, hl'] at this
  exact .conv h5 (.symmS ((h8.gen R hΓ).levels R hΓ e h5.levels.2.2))

/-! ### In the rules -/

theorem Seen.nest_typed {p g s : Nat} {J₀ : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J₀) (P : Place E Φ D r S g s J₀ b' B₀ gF t A) :
    HasType E r.params.length (Own.ownCtx (blockOf Φ r S F)) (apps (.const gF.name (J₀.levels.map (lv r.params))) (J₀.params.map (tm r.params)))
      (((blockOf Φ r S F).famType f).shift (blockOf Φ r S F).own.length 0) := ((Q.nestJ hf hk hJ P).back Q.ready.cl).1

theorem Seen.params : IsTele E r.params.length ([]) (blockOf Φ r S F).params := _root_.Main.tele_back Q.ready.cl (params_tel Q.run)

theorem Seen.indices {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) : IsTele E r.params.length (blockOf Φ r S F).params.reverse f.indices := _root_.Main.tele_back Q.ready.cl (indices_tel Q.run hf)

theorem Seen.ctorCtxJ {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) {j : Nat} (hj : j ≤ C.fields.length) :
    CtxOK (TE.sg Ht M E) r.params.length ((blockOf Φ r S F).ctorCtx C j) := by
  obtain ⟨k, o, a', e, h1, rfl⟩ := fams_get Q.run hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get Q.run h1 hC
  rw [ctorCtx_eq Q.run]
  exact ctor_ctx Q.ready Q.run (q := q) h3 j (by simpa [ctorOf] using hj)

theorem Seen.ctorCtx {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) {j : Nat} (hj : j ≤ C.fields.length) :
    Needs.CtxOK E r.params.length ((blockOf Φ r S F).ctorCtx C j) := ctx_back Q.ready.cl (Q.ctorCtxJ hf hC hj)

theorem Seen.famType {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) : IsType E r.params.length (blockOf Φ r S F).params.reverse ((blockOf Φ r S F).famType f) :=
  (famType_ty Q.ready Q.run hf).imp fun _ h => (h.back Q.ready.cl).1

theorem Seen.ownCtx : Needs.CtxOK E r.params.length (Own.ownCtx (blockOf Φ r S F)) := by
  have := ctx_back Q.ready.cl (types_ctx Q.ready Q.run (fs := (blockOf Φ r S F).own) fun _ h => List.mem_append_left _ h)
  simpa [Own.ownCtx] using this

theorem Seen.ctor {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) : CtorOK E (blockOf Φ r S F) p C := by
  have w := ctorJ Q.ready Q.run hf hC
  refine ⟨fun j a hj => ⟨((w.fields j a hj).back Q.ready.cl).1, ?_, (w.univ a (List.mem_of_getElem? hj)).1, ?_⟩, (w.target.back Q.ready.cl).1⟩
  · obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get Q.run hf
    obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get Q.run h1 hC
    simp only [ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    exact field_replaced Q.built Q.run h1 h3 ht
  · split
    · next e => exact (w.free j a hj e).imp fun _ ⟨_, h⟩ => (h.back Q.ready.cl).2.2
    · next e => exact have ⟨h1, _, h2⟩ := w.recur j a _ _ _ hj e; ⟨h1, (h2.back Q.ready.cl).2.2⟩

end

end Soulgem.Conn
