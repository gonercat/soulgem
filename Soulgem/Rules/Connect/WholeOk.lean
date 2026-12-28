module

public import Soulgem.Rules.Connect.Follows
public import Soulgem.Rules.TAdds
public import Soulgem.Rules.TMain

/-! `Whole` for every environment that the rules accept. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

abbrev IsTyCon := _root_.Main.IsTyCon

/-! ### Closed and scoped declarations -/

theorem closed_env {E : LeanRules.Env} (hE : LeanRules.Env.WF o E) : ClosedEnv E := by
  obtain ⟨h1, h2, h3⟩ := _root_.Main.adds_closed hE
  refine ⟨fun c hc => (h1 c hc).1, fun q hq => ⟨(h2 q hq).1.1, (h2 q hq).2.1⟩, fun p hp => (h3 p hp).1, fun p hp => ?_⟩
  obtain ⟨_, hS, hT, -⟩ := _root_.Main.data hE
  obtain ⟨B, -, hB, hp⟩ := Inj.prf_block hS hT hp
  obtain ⟨_, _, _, hb, _⟩ := hS.mem hB
  exact (TE.prf_closed hT hB hb.bj.own hp)

theorem cnt_lams {E : LeanRules.Env} {n : Nat} {X : Term} : ∀ {Δ : Tele}, (∀ A ∈ Δ, Cnt E n A) → Cnt E n X → Cnt E n (lams Δ X)
  | [], _, h => h
  | _ :: _, h, h' => ⟨h _ (.head _), cnt_lams (fun A hA => h A (.tail _ hA)) h'⟩

/-- The levels of the fields use the parameters of the block, by the typing of the fields in the environment before the block. -/
theorem scoped_env {E : LeanRules.Env} (hE : LeanRules.Env.WF o E) :
    ScopedEnv E ∧ ∀ B, .induct B ∈ E → ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, a.level.Scoped B.univs := by
  induction hE with
  | nil => exact ⟨⟨nofun, nofun, nofun, nofun⟩, nofun⟩
  | @cons E d hE h hn ih =>
    have W := Env.WF.cons hE h hn
    have hF : ∀ B, .induct B ∈ d :: E → ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, a.level.Scoped B.univs := fun B hB f hf c hc a ha => by
      rcases List.mem_cons.1 hB with rfl | hB
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
        obtain ⟨p, hp⟩ := List.getElem?_of_mem ha
        have h : Block.OK o E B := h
        have ht := fun (p : Nat) a hp => ((h.ctors j f hj c hc).fields p a hp).typed
        exact (hasType_cnt ih.1 (ctxOK_cnt ih.1 (ctorCtx_ok (closed_env hE) h.level h.params h.indices ht p)) (ht p a hp)).2
      · exact ih.2 B hB f hf c hc a ha
    obtain ⟨h1, h2, h3⟩ := _root_.Main.adds_closed W
    obtain ⟨_, hS, hT, -⟩ := _root_.Main.data W
    have hu {B : Block} (hB : .induct B ∈ d :: E) {c : Name} (hc : c ∈ B.names) : ∀ k ∈ Env.consts (d :: E), k.name = c → k.univs = B.univs := fun k hk e => by
      obtain ⟨f, hf, e'⟩ := List.mem_map.1 hc
      rw [TE.name_inj' hS.names hk (Laws.own_const hB hf) (e.trans e'.symm)]
    refine ⟨⟨fun c hc => (h1 c hc).2, fun q hq => ⟨(h2 q hq).1.2, (h2 q hq).2.2⟩, fun p hp => ⟨(h3 p hp).2, ?_⟩, fun p hp => ?_⟩, hF⟩
    · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
      cases x with
      | induct B => obtain ⟨h4, h5⟩ := Laws.mem_projections hp; rw [h4]; exact hu hx h5
      | _ => cases hp
    · obtain ⟨B, -, hB, hp⟩ := Inj.prf_block hS hT hp
      obtain ⟨_, _, _, hb, _⟩ := hS.mem hB
      obtain ⟨f, hf, _, _, c, hc, i, A, hA, rfl⟩ := TE.prf_mem hp
      have hc : c ∈ f.ctors := hc ▸ .head _
      have hm : ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ ∈ Env.consts (d :: E) :=
        List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc, rfl⟩⟩))⟩
      obtain ⟨h4, h5⟩ := all_pis.1 ((h1 _ hm).2)
      have h6 : ∀ X ∈ B.params ++ [f.at B f.name], Cnt (d :: E) B.univs X := fun X hX => by
        rcases List.mem_append.1 hX with hX | hX
        · exact h4 X hX
        · cases List.mem_singleton.1 hX
          rw [TE.own_at (hb.bj.own f hf)]
          refine all_apps.2 ⟨⟨⟨_, Laws.own_const hB hf, rfl, by simp [Level.params]⟩, TE.scoped_params⟩, fun a ha => ?_⟩
          simp only [Inj.lst, List.mem_map] at ha
          obtain ⟨_, _, rfl⟩ := ha; trivial
      refine ⟨⟨cnt_lams h6 ((all_pis.1 h5).1 A (List.mem_of_getElem? hA) |>.subst fun v => ?_), Cnt.scoped (E := d :: E) (all_pis.2 ⟨h6, trivial⟩), fun l hl => ?_⟩, hu hB (List.mem_map_of_mem hf)⟩
      · rw [TE.prs_lst]; dsimp only; split <;> trivial
      · simp only [Block.proofLevels, List.mem_filterMap] at hl
        obtain ⟨⟨a, p⟩, h7, h8⟩ := hl
        split at h8
        · cases h8; exact hF B hB f (List.mem_append_left _ hf) c hc a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h7))
        · cases h8

/-- **What the theory of the rules proves** of every well-formed environment. -/
theorem whole (E : LeanRules.Env) (hE : LeanRules.Env.WF o E) : Books E ∧ Regular E ∧ Injective E := by
  refine ⟨⟨⟨o, hE⟩, closed_env hE, (scoped_env hE).1, _root_.Main.addsTyped o E hE, fun hΓ h h' => (_root_.Main.type_unique hE hΓ h h').1⟩, fun hΓ h => ?_,
    ⟨fun hΓ => _root_.Main.defEq_sort hE hΓ, fun hΓ _ _ => _root_.Main.defEq_pi hE hΓ⟩⟩
  · obtain ⟨_, l, h1, -⟩ := _root_.Main.type_unique hE hΓ h h
    exact ⟨l, h1⟩

end Soulgem.Conn
