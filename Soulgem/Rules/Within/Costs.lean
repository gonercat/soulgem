module

public import Soulgem.Rules.Within.Join

/-! The derivations behind the block that a run shows stay within the height of its declaration. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory
open Soulgem.Rules
open Inj (J IsTel CtxOK)
open Port (tm lv)

variable {Φ : Table} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}

/-- A form without recursion: the field's type equals one that reads no variable of a type. -/
theorem form_free {X : Inj.Sig} {Con : Inj.TyD → Prop} {D : Set Name} (R : TE.Ready X Con) {ps : List Name} {m : Nat} {G : Nat → Nat → Option Tree} {o} : ∀ {φ : DForm} {d e : Nat} {Δ : Cxt} {t : Tree}, Roles m d Δ →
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

section
variable {H : Name → Nat} {V : LeanRules.Env} {m n : Nat}

theorem teleB_of (hc : Inj.ClosedEnv (TE.sg H m V)) (hK : TE.Keys H V) : ∀ {Δ : Tele} {Γ : Ctx}, IsTel (TE.sg H m V) n Γ Δ → TeleB (up2 H) m V n Γ Δ
  | [], _, _ => trivial
  | _ :: _, _, ⟨⟨l, h⟩, h'⟩ => ⟨⟨l, (h.backTo (H := up2 H) ⟨hc.1, hc.2, hc.3, hc.4⟩ (fun _ => Nat.le_refl _) hK).1, h.bounds.2.2.2⟩, teleB_of hc hK h'⟩
end

namespace Met
variable {H : Name → Nat} {V : LeanRules.Env} (Q : Met Φ H V c r S F Ms Gs)
include Q

theorem field_free {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) {j : Nat} {a : Field} (hj : C.fields[j]? = some a)
    (hn : a.recur = none) : ∃ A : Term, Eqv (TE.sg H (H c + 2) V) r.params.length ((blockOf Φ r S F).ctorCtx C j) a.type (A.shift (blockOf Φ r S F).fams.length j) := by
  have hl := level_within (E := V) Q.ready Q.run
  have hs := level_in Q.built.books Q.rules
  have W := Q.run
  obtain ⟨k, o, a', e, h1, rfl⟩ := fams_get W hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get W h1 hC
  have h4 := W.flatGroups.own
  obtain ⟨φ, h5, h6, h7, h7'⟩ := h4 p i G h3
  have h5 : formsAt F.forms p i = some φ := h5
  have hctx := Bud.ctor_ctx Q.ready W hl hs (q := q) h3
  simp only [ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  have hφ := List.getElem?_eq_getElem (h6 ▸ (List.getElem?_eq_some_iff.1 ht).1)
  have hj' := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ht).1
  have hR := base_roles (F := F) h6 hj'
  have e : (F.base ++ Cxt.fields G φ j).map Prod.fst = F.base.trees ++ G.fields.take j := by rw [List.map_append]; exact congrArg _ (DCtor.fields_trees h6 _)
  simp only [h5, Option.getD_some, hφ, Option.bind_some] at hn
  obtain ⟨A, h8⟩ := form_free Q.ready hR (e ▸ hctx j hj') (h7 j t _ ht hφ).2 hn
  exact ⟨A, by rw [fams_length W, ctorCtx_eq W, ← e]; exact h8⟩

theorem ctor_ctx {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) {j : Nat} (hj : j ≤ C.fields.length) :
    CtxOK (TE.sg H (H c + 2) V) r.params.length ((blockOf Φ r S F).ctorCtx C j) := by
  obtain ⟨k, o, a', e, h1, rfl⟩ := fams_get Q.run hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get Q.run h1 hC
  rw [ctorCtx_eq Q.run]
  exact Bud.ctor_ctx Q.ready Q.run (level_within (E := V) Q.ready Q.run) (level_in Q.built.books Q.rules) (q := q) h3 j (by simpa [ctorOf] using hj)

theorem keys₁ : TE.Keys H (Block.typesEnv V (blockOf Φ r S F)) := by
  have hK := Q.kept.steps.keys
  have ax {d : LeanRules.Decl} (h : d ∈ Block.typesEnv V (blockOf Φ r S F)) : (∃ a n A, d = .axiom a n A) ∨ d ∈ V := by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact .inl ⟨_, _, _, rfl⟩
    · exact .inr h
  constructor
  · intro d hd p hp
    rcases ax hd with ⟨a, n, A, rfl⟩ | h
    · cases hp
    · exact hK.proj d h p hp
  · intro d hd q hq
    rcases ax hd with ⟨a, n, A, rfl⟩ | h
    · cases hq
    · exact hK.eqn d h q hq
  · intro d hd p hp
    rcases ax hd with ⟨a, n, A, rfl⟩ | h
    · cases hp
    · exact hK.prf d h p hp

theorem closed₁ : Inj.ClosedEnv (TE.sg H (H c + 2) (Block.typesEnv V (blockOf Φ r S F))) := by
  obtain ⟨-, -, Con, R₁⟩ := Q.typed₁
  rw [TE.sig_types]; exact R₁.cl

theorem conv_forms : ConvForms (DEb (up2 H) (H c + 2) (Block.typesEnv V (blockOf Φ r S F)) (blockOf Φ r S F).univs) (blockOf Φ r S F) := by
  obtain ⟨-, hJ, Con, R₁⟩ := Q.typed₁
  intro j f hf C hC p a ha γ j' is hr u e hu
  obtain ⟨-, T, h⟩ := (hJ.ctors j f hf C hC).recur p a γ j' is ha hr
  have hΓ := Q.ctor_ctx hf hC (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1)
  have h1 := (h.regular Q.ready.cl hΓ).2.2
  have h2 := J.trans h ((h1.gen Q.ready hΓ).levels Q.ready hΓ e (hu))
  have h3 := h2.mono (TE.le_axs (cs := (blockOf Φ r S F).typeConsts))
  rw [show TE.axs (blockOf Φ r S F).typeConsts (TE.sg H (H c + 2) V) = TE.sg H (H c + 2) (Block.typesEnv V (blockOf Φ r S F)) from TE.sig_types.symm] at h3
  have cl := Q.closed₁
  exact (h3.backTo (H := up2 H) ⟨cl.1, cl.2, cl.3, cl.4⟩ (fun _ => Nat.le_refl _) Q.keys₁).2.2

/-- **The costs of the block.** -/
theorem costs : BlockCosts (up2 H) (H c + 2) V (blockOf Φ r S F) := by
  have R := Q.ready
  obtain ⟨hL, hJ, Con, R₁⟩ := Q.typed₁
  have hK := Q.kept.steps.keys
  have cl := R.cl
  have back {n : Nat} {Γ : Ctx} {e e' A : Term} (h : J (TE.sg H (H c + 2) V) n Γ e e' A) := h.backTo (H := up2 H) ⟨cl.1, cl.2, cl.3, cl.4⟩ (fun _ => Nat.le_refl _) hK
  have key : up2 H (blockKey (blockOf Φ r S F)) = H c + 2 := congrArg (· + 2) Q.key
  have ht {k : LeanRules.Const} (h : k ∈ (Decl.induct (blockOf Φ r S F)).consts) : up2 H k.name = H c + 2 := congrArg (· + 2) (Q.height h)
  refine { level := hJ.bound.mono (Nat.le_succ _), params := teleB_of cl hK hJ.params, indices := fun j f hf => teleB_of cl hK (hJ.indices f (List.mem_of_getElem? hf)), field := ?_, target := ?_,
           types := ?_, le := Nat.le_of_eq key.symm, rest := ?_, nested := ?_ }
  · intro j f hf k C hC p a ha
    have h1 := hJ.ctors j f hf C (List.mem_of_getElem? hC)
    refine ⟨⟨(back (h1.fields p a ha)).1, (h1.univ a (List.mem_of_getElem? ha)).2.mono (Nat.le_succ _)⟩, fun hn => ?_, fun γ j' is hr => ?_⟩
    · obtain ⟨A, _, h2⟩ := Q.field_free hf (List.mem_of_getElem? hC) ha hn
      exact ⟨A, (back h2).2.2⟩
    · obtain ⟨-, _, h2⟩ := h1.recur p a γ j' is ha hr
      exact (back h2).2.2
  · exact fun j f hf k C hC => (back (hJ.ctors j f hf C (List.mem_of_getElem? hC)).target).1
  · exact fun f hf => Nat.le_of_eq (ht (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)))).symm
  · intro k hk
    refine Nat.le_of_eq (key.trans (ht ?_).symm)
    rcases List.mem_append.1 hk with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
  · intro j f hf hj ls Ds ho
    rw [key]
    have hm : f ∈ (blockOf Φ r S F).nested := by
      rw [Block.fams, List.getElem?_append_right hj] at hf; exact List.mem_of_getElem? hf
    obtain ⟨ls', Ds', B₀, g, N⟩ := hJ.nested f hm
    cases ho.symm.trans N.outer
    have hΓ := TE.params_ctx hJ R₁.good
    have t := N.typed
    refine ⟨fun B₁ hB₁ hn => ?_, ?_, ?_⟩
    · obtain ⟨g₁, hg₁, e⟩ := List.mem_map.1 hn
      have hc : (⟨g₁.name, B₁.univs, pis B₁.params (B₁.famType g₁)⟩ : LeanRules.Const) ∈ V.consts := _root_.Laws.own_const hB₁ hg₁
      have at₁ : f.at (blockOf Φ r S F) f.name = apps (.const g₁.name ls) Ds := by rw [Family.at, ho, e]
      rw [at₁] at t
      have h1 := (Soulgem.Rules.head_const R₁ hΓ (List.mem_append_right _ hc) t).1.fit
      have e1 : H (blockKey B₁) = H g₁.name := by
        have h2 : 0 < B₁.fams.length := List.length_pos_of_mem (List.mem_append_left _ hg₁)
        have h3 := Q.kept.file.height (Q.kept.blocks.one B₁ hB₁ _ (List.mem_append_right _ (List.getElem_mem (l := B₁.recConsts) (n := 0) (by simpa [Block.recConsts] using h2))) _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hg₁))))
        simpa [Block.recConsts, blockKey] using h3
      exact ⟨by rw [← e]; exact h1, by rw [up2, e1]; exact h1⟩
    · rw [show TE.axs (blockOf Φ r S F).typeConsts (TE.sg H (H c + 2) V) = TE.sg H (H c + 2) (Block.typesEnv V (blockOf Φ r S F)) from TE.sig_types.symm] at t
      have cl := Q.closed₁
      exact (t.backTo (H := up2 H) ⟨cl.1, cl.2, cl.3, cl.4⟩ (fun _ => Nat.le_refl _) Q.keys₁).1
    · have W := walk_of Q.rules Q.built.toBuilt Q.decl Q.new
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
      obtain ⟨ls₁, Ds₁, B₁, g₁, h1, h2⟩ := W.nested i f hi
      cases ho.symm.trans h1
      refine ⟨B₁, h2.block.1, h2.block.2.2.1 ▸ List.mem_map_of_mem h2.block.2.1, ?_⟩
      exact follow_by Q.built Q.decl Q.new Q.rules Q.beside.notSelf Q.conv_forms W f hm _ _ B₁ g₁ h1 ⟨_, h2⟩
end Met

end Soulgem.Conn
