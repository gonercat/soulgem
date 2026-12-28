module

public import Soulgem.Rules.TPrem

/-! Derivations within a budget: `HTb` within `m` gives typed equality `J` within `m + 2`, at all heights not above those of `HTb`.
Every derivation of the rules has a budget, and every accepted environment has heights. -/

@[expose] public section

set_option autoImplicit false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj OwnTheory

theorem fits_two {k k' m : Nat} {ls : List Level} (hk : k' ≤ k) (h : Fits k m ls) : Fits (k' + 2) (m + 2) ls :=
  ⟨Nat.add_le_add_right (Nat.le_trans hk h.1) 2, fun l hl => (h.2 l hl).mono (by omega)⟩

/-- Equal as soon as one side is typed: conversion within a budget relates sorts and bodies of functions that have no type within it. -/
def Joined (S : Sig) (n : Nat) (Γ : Ctx) (e e' : Term) : Prop := ∀ T, J S n Γ e e T ∨ J S n Γ e' e' T → J S n Γ e e' T

section
variable {H H' : Name → Nat} {m n : Nat} {E : Env} {Con : TyD → Prop} (S : Steps H' E) (hT : TypedEnv H' E) (le : ∀ c ∈ E.consts, H' c.name ≤ H c.name) (hR : Ready (sg H' (m + 2) E) Con)

omit hT hR in
include S le in
theorem Steps.key_le {d : Decl} (hd : d ∈ E) : H' (key d) ≤ H (key d) := have ⟨c, hc, e⟩ := S.key_mem d hd; e ▸ le c hc

include hR in
theorem Joined.of {Γ : Ctx} (hΓ : CtxOK (sg H' (m + 2) E) n Γ) {e e' T : Term} (h : J (sg H' (m + 2) E) n Γ e e' T) : Joined (sg H' (m + 2) E) n Γ e e' := fun _ h' =>
  h'.elim (fun h' => h.convT (h.uniq hR hΓ h')) fun h' => h.convT ((h.symm' (h.regular hR.cl hΓ).1).uniq hR hΓ h')

include S hT le hR

mutual
theorem bud_ty {Γ : Ctx} {e A : Term} : HTb H m E n Γ e A → CtxOK (sg H' (m + 2) E) n Γ → TT H' (m + 2) E n Γ e e A
  | .var h, hΓ => let ⟨_, h1⟩ := hΓ.get hR.cl h; ⟨.var h h1, _, h1⟩
  | .sort h h1, _ => ⟨.sort h h .rfl (h1.mono (Nat.le_succ _)), _, .sort (l := .succ _) (l' := .succ _) h h .rfl h1.succ⟩
  | .const h h1 h2 h3, hΓ => cst_ty hR (Γ := Γ) h h1 h2 h2 .rfl (fits_two (le _ h) h3)
  | .app h h1, hΓ => by
    obtain ⟨a, _, a'⟩ := bud_ty h hΓ
    have b := (bud_ty h1 hΓ).1
    obtain ⟨_, _, c, d⟩ := a'.pi_inv hR.cl hΓ
    exact ⟨.app c d a b, _, d.inst hR.cl hΓ b⟩
  | .lam h _ h1, hΓ => by
    have a := (bud_ty h hΓ).1
    obtain ⟨b, _, c⟩ := bud_ty h1 ⟨⟨_, a⟩, hΓ⟩
    exact ⟨.lam a a c b, _, .pi a a c⟩
  | .pi h hl h1 hl', hΓ => by
    have a := (bud_ty h hΓ).1
    have b := (bud_ty h1 ⟨⟨_, a⟩, hΓ⟩).1
    have s : Level.Scoped n (.imax _ _) := ⟨a.levels.2.2, b.levels.2.2⟩
    exact ⟨.pi a a b, _, .sort s s .rfl ((hl.imax hl').mono (Nat.le_succ _))⟩
  | .letE h0 h h1, hΓ => let ⟨a, b⟩ := bud_ty h1 hΓ; ⟨((J.zeta (bud_ty h0 hΓ).1 (bud_ty h hΓ).1 a).regular hR.cl hΓ).2.1, b⟩
  | .proj (d := d) (p := p) hd h hf h1, hΓ => by
    obtain ⟨a, _, b⟩ := bud_ty h1 hΓ
    have hp : p ∈ E.projections := List.mem_flatMap.2 ⟨_, hd, h⟩
    have hf : FitsIn ((sg H' (m + 2) E).H.p p) (m + 2) _ := ⟨_, rfl, fits_two (S.keys.proj d hd p h ▸ S.key_le le hd) hf⟩
    have hl := hR.head_len hp hΓ b
    obtain ⟨_, c⟩ := hR.proj_over hp hΓ hl hf b
    obtain ⟨_, c'⟩ := hR.proj_cong hp hΓ hl hf b a
    exact ⟨.proj hp hl hf b a c, _, c'⟩
  | .proofProj (d := d) (p := p) hd h h0 hf h1 h2, hΓ => by
    obtain ⟨a, _, b⟩ := bud_ty h2 hΓ
    have f := (bud_ty h1 trivial).1
    obtain ⟨u, b0⟩ := hR.prf_use (List.mem_flatMap.2 ⟨_, hd, h⟩) hΓ ⟨_, rfl, fits_two (S.keys.prf d hd p h ▸ S.key_le le hd) hf⟩ h0 b
    exact ⟨.projP u f b0 a (hR.projP_over u hΓ f b0), _, hR.projP_cong u hΓ f b0 a⟩
  | .lit h, hΓ => let ⟨a, b⟩ := bud_ty h hΓ; ⟨((J.lit a).regular hR.cl hΓ).2.1, b⟩
  | .conv h h1, hΓ => by
    obtain ⟨a, _, b⟩ := bud_ty h hΓ
    have c := bud_eq h1 hΓ _ (.inl b)
    exact ⟨.conv a c, _, (c.regular hR.cl hΓ).2.2⟩

theorem bud_eq {Γ : Ctx} {e e' : Term} : DEb H m E n Γ e e' → CtxOK (sg H' (m + 2) E) n Γ → Joined (sg H' (m + 2) E) n Γ e e'
  | .refl _, _ => fun _ h => h.elim id id
  | .symm h, hΓ => fun T h' => have d := bud_eq h hΓ T h'.symm; d.symm' (d.regular hR.cl hΓ).1
  | .trans h h1, hΓ => fun T h' => by
    have a := bud_eq h hΓ T; have c := bud_eq h1 hΓ T
    rcases h' with h' | h'
    · have e := a (.inl h'); exact .trans e (c (.inl (e.regular hR.cl hΓ).2.2))
    · have e := c (.inr h'); exact .trans (a (.inr (e.regular hR.cl hΓ).2.1)) e
  | .sort h h' hq, hΓ => fun T h1 =>
    have s := h1.elim (fun h => (h.sort_inv hR.cl hΓ).2) fun h => (h.sort_inv hR.cl hΓ).2.equiv hq.symm
    Joined.of hR hΓ (.sort h h' hq s) T h1
  | .const h h1 hq, hΓ => by
    have g := (bud_ty h hΓ).1.gen hR hΓ
    have s := (bud_ty h1 hΓ).1.levels.1
    cases g with | const hc e hl hs hf _ => subst e; exact .of hR hΓ (cst_ty hR hc hl hs s hq hf).1
  | .app h _ h2 h3 _ h5, hΓ => by
    obtain ⟨a, _, a'⟩ := bud_ty h hΓ
    obtain ⟨_, _, p, q⟩ := a'.pi_inv hR.cl hΓ
    exact .of hR hΓ (.app p q (bud_eq h2 hΓ _ (.inl a)) (bud_eq h5 hΓ _ (.inl (bud_ty h3 hΓ).1)))
  | .lam h _ h1 h2, hΓ => fun T h' => by
    have a := (bud_ty h hΓ).1
    have b := bud_eq h1 hΓ _ (.inl a)
    have c := bud_eq h2 ⟨⟨_, a⟩, hΓ⟩
    rcases h' with h' | h' <;> have g := h'.gen hR hΓ <;> cases g with | lam _ _ p q _ r => ?_
    · exact (J.lam a b p (c _ (.inl q))).convT r
    · have q' := J.ctx hR.cl hΓ (.symmS b) q
      have p' := J.ctx hR.cl hΓ (.symmS b) p
      exact ((J.lam a b p' (c _ (.inr q'))).conv (.pi a b p')).convT r
  | .pi h _ h1 h2 h3, hΓ => by
    have a := (bud_ty h hΓ).1
    have hΓ' : CtxOK (sg H' (m + 2) E) n (_ :: Γ) := ⟨⟨_, a⟩, hΓ⟩
    exact .of hR hΓ (.pi a (bud_eq h1 hΓ _ (.inl a)) (bud_eq h3 hΓ' _ (.inl (bud_ty h2 hΓ').1)))
  | .proj h _ h2, hΓ => by
    have g := (bud_ty h hΓ).1.gen hR hΓ
    cases g with
    | proj hp e1 e2 hl hf _ h5 h6 h7 =>
      subst e1 e2
      obtain ⟨_, o⟩ := hR.proj_over hp hΓ hl hf h5
      exact .of hR hΓ (.proj hp hl hf h5 (bud_eq h2 hΓ _ (.inl h6)) o)
    | projP u f e1 e2 _ h5 h6 o h7 =>
      subst e1 e2
      exact .of hR hΓ (.projP u f h5 (bud_eq h2 hΓ _ (.inl h6)) o)
  | .beta h h1, hΓ => by
    obtain ⟨a, _, a'⟩ := bud_ty h1 hΓ
    obtain ⟨b, _, b'⟩ := bud_ty h ⟨⟨_, a'⟩, hΓ⟩
    exact .of hR hΓ (.beta a' b' b a)
  | .eta h, hΓ => by
    obtain ⟨a, _, a'⟩ := bud_ty h hΓ
    obtain ⟨_, _, p, q⟩ := a'.pi_inv hR.cl hΓ
    exact .of hR hΓ (.eta p q a)
  | .proofIrrel h h1 h2, hΓ => .of hR hΓ (.proofIrrel (bud_ty h hΓ).1 (bud_ty h1 hΓ).1 (bud_ty h2 hΓ).1)
  | .zeta h0 h h1, hΓ => .of hR hΓ (.zeta (bud_ty h0 hΓ).1 (bud_ty h hΓ).1 (bud_ty h1 hΓ).1)
  | .lit h, hΓ => .of hR hΓ (.lit (bud_ty h hΓ).1)
  | .eqn (d := d) (q := q) hd h h1 h2 h3, hΓ => by
    have hq : q ∈ E.eqns := List.mem_flatMap.2 ⟨_, hd, h⟩
    have hf := fits_two (S.keys.eqn d hd q h ▸ S.key_le le hd) h3
    obtain ⟨_, _, -, a, b⟩ := (hT.eqn q hq).typed (hT.at _).closed
    have lv {e A : Term} (h : J (sg H' (H' (eqnName q) + 2) E) q.univs [] e e A) :=
      (J.lv (E := sg H' (m + 2) E) (k := H' (eqnName q) + 2) (n := n) hR.cl hR.typed.sig.lev h1 h2 h2 .rfl hf (Γ := []) trivial h).anywhere hR.cl (Γ := Γ)
    exact .of hR hΓ (.eqn hq h1 h2 ⟨_, rfl, hf⟩ (lv a) (lv b))
end

theorem tele_bud {Δ : Tele} : ∀ {Γ : Ctx}, CtxOK (sg H' (m + 2) E) n Γ → TeleB H m E n Γ Δ → IsTel (sg H' (m + 2) E) n Γ Δ := by
  induction Δ with
  | nil => exact fun _ _ => trivial
  | cons A Δ ih => exact fun hΓ ⟨⟨_, h, _⟩, h'⟩ => have h1 := (bud_ty S hT le hR h hΓ).1; ⟨⟨_, h1⟩, ih ⟨⟨_, h1⟩, hΓ⟩ h'⟩

theorem formed_bud {B : Block} (hB : B.OK true E) (hc : BlockCost H m E B) : Formed (sg H' (m + 2) E) B := by
  have hP := tele_bud S hT le hR (Γ := []) trivial hc.params
  have hI : ∀ f ∈ B.fams, IsTel (sg H' (m + 2) E) B.univs B.params.reverse f.indices := fun f hf => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf; exact tele_bud S hT le hR (by simpa using hP.ctx (Γ := []) trivial) (hc.indices j f hj)
  have hl : Within B.level (m + 2) := hc.level.mono (Nat.le_succ _)
  refine ⟨hP, hI, hl, fun j f hf c hc' => ?_⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hc'
  refine ctorJ_of hR.cl hB hP hI hl hf hc' (fun p a ha hΓ => ?_) fun hΓ => (bud_ty S hT le hR (hc.target j f hf k c hk) hΓ).1
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc.field j f hf k c hk p a ha
  have h1 := (bud_ty S hT le hR h1 hΓ).1
  exact ⟨h1, h2.mono (Nat.le_succ _), fun γ j' is hr => bud_eq S hT le hR (h4 γ j' is hr) hΓ _ (.inl h1), fun hr => (h3 hr).imp fun _ h => ⟨_, bud_eq S hT le hR h hΓ _ (.inl h1)⟩⟩
end

/-- Heights that bound the derivations behind an environment are bounds of heights that type it. -/
theorem costs_heights (hM : ∀ H, Model H) {H : Name → Nat} {o : Bool} {E : Env} (hE : Env.WF o E) :
    Costs H E → ∃ H₀, (∀ H', Agree H₀ E.consts H' → Steps H' E ∧ TypedEnv H' E ∧ Lows H' E) ∧ ∀ c ∈ E.consts, H₀ c.name ≤ H c.name := by
  induction hE with
  | nil => exact fun _ => ⟨H, fun _ _ => ⟨.nil, .nil, trivial⟩, nofun⟩
  | @cons E d hE hd hN ih =>
    intro ⟨hc, hC⟩
    obtain ⟨H₀, hA, le⟩ := ih hC
    have h : Heighted H₀ E := fun H' h => ⟨(hA H' h).1, (hA H' h).2.1⟩
    have le' {H' : Name → Nat} (h' : Agree H₀ E.consts H') : ∀ c ∈ E.consts, H' c.name ≤ H c.name := fun c hc => h' c hc ▸ le c hc
    have R {H' : Name → Nat} (h' : Agree H₀ E.consts H') (M : Nat) := hM H' E (h H' h').1 (h H' h').2 M
    have ty {H' : Name → Nat} (h' : Agree H₀ E.consts H') {m n : Nat} {e A : Term} (h1 : HTb H m E n [] e A) : TT H' (m + 2) E n [] e e A :=
      have ⟨_, hR⟩ := R h' (m + 2); bud_ty (h H' h').1 (h H' h').2 (le' h') hR h1 trivial
    have key {H' : Name → Nat} (h' : Agree H₀ E.consts H') {B : Block} (hB : .induct B ∈ E) : H' (blockKey B) ≤ H (blockKey B) := (h H' h').1.key_le (d := .induct B) (le' h') hB
    have up {H' : Name → Nat} (h' : Agree H₀ E.consts H') {m : Nat} (hb : Below H E m) : Below H' E m :=
      ⟨fun h => Nat.le_trans (key h' h) (hb.eq h), fun ⟨l, h⟩ => Nat.le_trans (key h' h) (hb.iff ⟨l, h⟩), fun ⟨l, h⟩ => Nat.le_trans (key h' h) (hb.nonempty ⟨l, h⟩)⟩
    suffices ∃ H₁, (∀ H', Agree H₁ (Env.consts (d :: E)) H' → Agree H₀ E.consts H' ∧ DeclJ H' E d ∧ (Lows H' E → Lows H' (d :: E))) ∧ ∀ c ∈ d.consts, H₁ c.name ≤ H c.name from
      this.imp fun H₁ ⟨h₁, h₂⟩ => ⟨fun H' h' => have ⟨h0, h3, h4⟩ := h₁ H' h'; have ⟨h1, h2, low⟩ := hA H' h0; ⟨.cons h1 h2 h3 hN, h2.cons h3 hN, h4 low⟩,
        fun c hc => (List.mem_append.1 hc).elim (h₂ c) (le' (h₁ H₁ fun _ _ => rfl).1 c)⟩
    have one (m : Nat) (hm : ∀ c ∈ d.consts, m ≤ H c.name)
        (k : ∀ H', Agree H₀ E.consts H' → (∀ c ∈ d.consts, H' c.name = m) → DeclJ H' E d ∧ (Lows H' E → Lows H' (d :: E))) :
        ∃ H₁, (∀ H', Agree H₁ (Env.consts (d :: E)) H' → Agree H₀ E.consts H' ∧ DeclJ H' E d ∧ (Lows H' E → Lows H' (d :: E))) ∧ ∀ c ∈ d.consts, H₁ c.name ≤ H c.name :=
      ⟨raise H₀ d.consts m, fun H' h' => have ⟨h1, h2⟩ := h'.raise hN; ⟨h2, k H' h2 h1⟩, fun c hc => Nat.le_trans (Nat.le_of_eq ((Agree.raise (H := raise H₀ d.consts m) hN fun _ _ => rfl).1 c hc)) (hm c hc)⟩
    cases d with
    | «axiom» c n A =>
      obtain ⟨⟨l, h1, _⟩, h2⟩ := hc
      refine one (H c) (by simp [Decl.consts]) fun H' h' e => ?_
      have e : H' c = H c := e _ (.head _)
      exact ⟨⟨l, by have := (ty h' h1).1; rw [← e] at this; exact this⟩, fun low => ⟨e ▸ up h' h2, low⟩⟩
    | «def» c n A e | «opaque» c n A e | «theorem» c n A e =>
      refine one (H c) (by simp [Decl.consts]) fun H' h' e => ?_
      have e : H' c = H c := e _ (.head _)
      have h1 := ty h' hc
      rw [← e] at h1
      exact ⟨⟨h1.2, h1.1⟩, id⟩
    | quot o =>
      refine one (H `Quot) hc.2 fun H' h' e => ?_
      have eq : H' `Quot = H `Quot := e ((Quot.consts o)[0]'(by cases o <;> decide)) (List.getElem_mem _)
      have h1 := up h' hc.1
      exact ⟨⟨hd.2, fun c hc => (e c hc).trans eq.symm, eq ▸ Nat.le_trans (((h H' h').1.level _ hd.2).1 _ (.head _)) (h1.eq hd.2)⟩, fun low => ⟨eq ▸ h1, low⟩⟩
    | proofProjs B => exact ⟨H₀, fun H' h' => ⟨h', ⟨hd.2.1, hd.2.2, fun _ => (h H' h').1.outer hd.2.2⟩, id⟩, nofun⟩
    | induct B =>
      have hB : B.OK true E := hd.older_true
      obtain ⟨t, hc⟩ := hc
      have hN₁ : ((B.typeConsts ++ E.consts).map (·.name)).Nodup := types_nodup (S := bsg H₀ E B) rfl hN
      have hF (H') (h' : Agree H₀ E.consts H') : Formed (sg H' (t + 2) E) B := have ⟨_, hR⟩ := R h' (t + 2); formed_bud (h H' h').1 (h H' h').2 (le' h') hR hB hc.toBlockCost
      have h₁ := types_heighted h hB hN₁ (Nat.le_refl _) hF
      refine ⟨_, fun H' h' => have ⟨h1, h2⟩ := block_at hM h hB hN (Nat.succ_pos _) (Nat.le_refl _) hc.le hF (fun H' h' f hf => ?_) H' h'; ⟨h1, h2, id⟩, fun c hc' => ?_⟩
      · obtain ⟨S₁, T₁⟩ := h₁ H' h'
        obtain ⟨_, R₁⟩ := hM H' _ S₁ T₁ (H (blockKey B) + 2)
        rw [typesEnv_consts] at h'
        obtain ⟨h1, h2⟩ := h'.raise hN₁
        have le₁ : ∀ c ∈ (Block.typesEnv E B).consts, H' c.name ≤ H c.name := fun c hc' => by
          rw [typesEnv_consts] at hc'
          refine (List.mem_append.1 hc').elim (fun hc' => ?_) (le' h2 c)
          rw [h1 c hc']; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc'; exact hc.types f hf
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
        obtain ⟨ls, Ds, B₀, g, e, N⟩ := hB.nested i f hi
        have hi' : B.fams[B.own.length + i]? = some f := by rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
        obtain ⟨h3, h4, B₁, h5, h6, h7⟩ := hc.nested _ f hi' (Nat.le_add_right _ _) ls Ds e
        exact ⟨ls, Ds, B₀, g, e, N.outer.1, N.outer.2, N.inst, fits_two (key h2 N.outer.1) (h3 B₀ N.outer.1 (N.inst.name ▸ List.mem_map_of_mem N.outer.2)).2,
          fun hΓ => (bud_ty S₁ T₁ le₁ R₁ h4 hΓ).1, B₁, h5, h6, h7.mono fun _ _ _ h hΓ _ ht => bud_eq S₁ T₁ le₁ R₁ h hΓ _ (.inl ht)⟩
      · obtain ⟨h1, _, h2⟩ := Agree.block (H := raise (raise H₀ B.typeConsts t) (B.ctorConsts ++ B.recConsts) (H (blockKey B))) hB.nonempty hN fun _ _ => rfl
        rcases List.mem_append.1 (List.append_assoc .. ▸ hc' : c ∈ B.typeConsts ++ (B.ctorConsts ++ B.recConsts)) with h3 | h3
        · rw [(h2.raise hN₁).1 c h3]; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h3; exact hc.types f hf
        · rw [h1 c h3]; exact hc.rest c h3

end TE

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open TE

section
variable {H : Name → Nat} {m : Nat} {E : Env} {n : Nat}

mutual
theorem HTb.toHasType {Γ : Ctx} {e A : Term} : HTb H m E n Γ e A → HasType E n Γ e A
  | .var h => .var h
  | .sort h _ => .sort h
  | .const h h1 h2 _ => .const h h1 h2
  | .app h h' => .app h.toHasType h'.toHasType
  | .lam h _ h2 => .lam h.toHasType h2.toHasType
  | .pi h _ h2 _ => .pi h.toHasType h2.toHasType
  | .letE h h1 h2 => .letE h.toHasType h1.toHasType h2.toHasType
  | .proj hd h _ h2 => .proj (List.mem_flatMap.2 ⟨_, hd, h⟩) h2.toHasType
  | .proofProj hd h h0 _ h1 h2 => .proofProj (List.mem_flatMap.2 ⟨_, hd, h⟩) h0 h1.toHasType h2.toHasType
  | .lit h => .lit h.toHasType
  | .conv h h' => .conv h.toHasType h'.toDefEq

theorem DEb.toDefEq {Γ : Ctx} {e e' : Term} : DEb H m E n Γ e e' → DefEq E n Γ e e'
  | .refl h => .refl h.toHasType
  | .symm h => .symm h.toDefEq
  | .trans h h' => .trans h.toDefEq h'.toDefEq
  | .sort h h1 h2 => .sort h h1 h2
  | .const h h1 h2 => .const h.toHasType h1.toHasType h2
  | .app h h1 h2 h3 h4 h5 => .app h.toHasType h1.toHasType h2.toDefEq h3.toHasType h4.toHasType h5.toDefEq
  | .lam h _ h2 h3 => .lam h.toHasType h2.toDefEq h3.toDefEq
  | .pi h _ h2 h3 h4 => .pi h.toHasType h2.toDefEq h3.toHasType h4.toDefEq
  | .proj h h1 h2 => .proj h.toHasType h1.toHasType h2.toDefEq
  | .beta h h1 => .beta h.toHasType h1.toHasType
  | .eta h => .eta h.toHasType
  | .proofIrrel h h1 h2 => .proofIrrel h.toHasType h1.toHasType h2.toHasType
  | .zeta h h1 h2 => .zeta h.toHasType h1.toHasType h2.toHasType
  | .lit h => .lit h.toHasType
  | .eqn hd h h1 h2 _ => .eqn (List.mem_flatMap.2 ⟨_, hd, h⟩) h1 h2
end

/-- On `E` the heights in `K` are `H₀`. -/
def Fixed (K : (Name → Nat) → Prop) (H₀ : Name → Nat) (E : Env) : Prop := ∀ H, K H → (∀ c ∈ E.consts, H c.name = H₀ c.name) ∧ ∀ d ∈ E, H (key d) = H₀ (key d)

theorem Fixed.of {H₀ : Name → Nat} (h : Keyed E) : Fixed (Agree H₀ E.consts) H₀ E := fun _ hH => ⟨hH, fun d hd => have ⟨c, hc, e⟩ := h d hd; e ▸ hH c hc⟩

theorem large_one (l : Level) : Large fun m => Within l (m + 1) := (Large.level l).mono fun _ h => h.mono (Nat.le_succ _)

section
variable {K : (Name → Nat) → Prop} {H₀ : Name → Nat} (hK : Fixed K H₀ E)
include hK

mutual
/-- Every derivation meets finitely many levels, so one budget serves for all heights in `K`. -/
theorem ty_large {Γ : Ctx} {e A : Term} : HasType E n Γ e A → Large fun m => ∀ H, K H → HTb H m E n Γ e A
  | .var h => .of_all fun _ _ _ => .var h
  | .sort (l := l) h => (large_one l).mono fun _ h' _ _ => .sort h h'
  | .const (c := c) (ls := ls) h h1 h2 => (Large.fits (H₀ c.name) ls).mono fun _ h' H k => .const h h1 h2 ((hK H k).1 _ h ▸ h')
  | .app h h' => ((ty_large h).and (ty_large h')).mono fun _ h H k => .app (h.1 H k) (h.2 H k)
  | .lam (l := l) h h' => (((ty_large h).and (ty_large h')).and (large_one l)).mono fun _ h H k => .lam (h.1.1 H k) h.2 (h.1.2 H k)
  | .pi (l := l) (l' := l') h h' => (((ty_large h).and (ty_large h')).and ((large_one l).and (large_one l'))).mono
      fun _ h H k => .pi (h.1.1 H k) h.2.1 (h.1.2 H k) h.2.2
  | .letE h h1 h2 => ((ty_large h).and ((ty_large h1).and (ty_large h2))).mono fun _ h H k => .letE (h.1 H k) (h.2.1 H k) (h.2.2 H k)
  | .proj (ls := ls) h h' =>
    have ⟨d, hd, h⟩ := List.mem_flatMap.1 h
    ((ty_large h').and (.fits (H₀ (key d)) ls)).mono fun _ h1 H k => .proj hd h ((hK H k).2 d hd ▸ h1.2) (h1.1 H k)
  | .proofProj (ls := ls) h h0 h1 h2 =>
    have ⟨d, hd, h⟩ := List.mem_flatMap.1 h
    (((ty_large h1).and (ty_large h2)).and (.fits (H₀ (key d)) ls)).mono fun _ h3 H k => .proofProj hd h h0 ((hK H k).2 d hd ▸ h3.2) (h3.1.1 H k) (h3.1.2 H k)
  | .lit h => (ty_large h).mono fun _ h H k => .lit (h H k)
  | .conv h h' => ((ty_large h).and (eq_large h')).mono fun _ h H k => .conv (h.1 H k) (h.2 H k)

theorem eq_large {Γ : Ctx} {e e' : Term} : DefEq E n Γ e e' → Large fun m => ∀ H, K H → DEb H m E n Γ e e'
  | .refl h => (ty_large h).mono fun _ h H k => .refl (h H k)
  | .symm h => (eq_large h).mono fun _ h H k => .symm (h H k)
  | .trans h h' => ((eq_large h).and (eq_large h')).mono fun _ h H k => .trans (h.1 H k) (h.2 H k)
  | .sort h h1 h2 => .of_all fun _ _ _ => .sort h h1 h2
  | .const h h1 h2 => ((ty_large h).and (ty_large h1)).mono fun _ h H k => .const (h.1 H k) (h.2 H k) h2
  | .app h h1 h2 h3 h4 h5 => ((((ty_large h).and (ty_large h1)).and (eq_large h2)).and (((ty_large h3).and (ty_large h4)).and (eq_large h5))).mono
      fun _ h H k => .app (h.1.1.1 H k) (h.1.1.2 H k) (h.1.2 H k) (h.2.1.1 H k) (h.2.1.2 H k) (h.2.2 H k)
  | .lam (l := l) h h2 h3 => (((ty_large h).and (large_one l)).and ((eq_large h2).and (eq_large h3))).mono
      fun _ h H k => .lam (h.1.1 H k) h.1.2 (h.2.1 H k) (h.2.2 H k)
  | .pi (l := l) h h2 h3 h4 => ((((ty_large h).and (large_one l)).and ((eq_large h2).and (eq_large h4))).and (ty_large h3)).mono
      fun _ h H k => .pi (h.1.1.1 H k) h.1.1.2 (h.1.2.1 H k) (h.2 H k) (h.1.2.2 H k)
  | .proj h h1 h2 => (((ty_large h).and (ty_large h1)).and (eq_large h2)).mono fun _ h H k => .proj (h.1.1 H k) (h.1.2 H k) (h.2 H k)
  | .beta h h1 => ((ty_large h).and (ty_large h1)).mono fun _ h H k => .beta (h.1 H k) (h.2 H k)
  | .eta h => (ty_large h).mono fun _ h H k => .eta (h H k)
  | .proofIrrel h h1 h2 => (((ty_large h).and (ty_large h1)).and (ty_large h2)).mono fun _ h H k => .proofIrrel (h.1.1 H k) (h.1.2 H k) (h.2 H k)
  | .zeta h h1 h2 => ((ty_large h).and ((ty_large h1).and (ty_large h2))).mono fun _ h H k => .zeta (h.1 H k) (h.2.1 H k) (h.2.2 H k)
  | .lit h => (ty_large h).mono fun _ h H k => .lit (h H k)
  | .eqn (ls := ls) h h1 h2 =>
    have ⟨d, hd, h⟩ := List.mem_flatMap.1 h
    (Large.fits (H₀ (key d)) ls).mono fun _ h3 H k => .eqn hd h h1 h2 ((hK H k).2 d hd ▸ h3)
end

theorem tele_large {Δ : Tele} : ∀ {Γ : Ctx}, IsTele E n Γ Δ → Large fun m => ∀ H, K H → TeleB H m E n Γ Δ := by
  induction Δ with
  | nil => exact fun _ => .of_all fun _ _ _ => trivial
  | cons A Δ ih => exact fun ⟨⟨l, hA⟩, h⟩ => (((ty_large hK hA).and (large_one l)).and (ih h)).mono fun _ h H k => ⟨⟨l, h.1.1 H k, h.1.2⟩, h.2 H k⟩

theorem blockCost_large {o : Bool} {B : Block} (hB : B.OK o E) : Large fun m => ∀ H, K H → BlockCost H m E B := by
  have h1 := (large_one B.level).and (tele_large hK hB.params)
  have h2 := h1.and (.all_getElem? fun j f hf => tele_large hK (hB.indices f (List.mem_of_getElem? hf)))
  have h3 := h2.and (.all_getElem? fun j f hf => .all_getElem? fun k c hc => ty_large hK (hB.ctors j f hf c (List.mem_of_getElem? hc)).target)
  suffices Large fun m => ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ (k : Nat) (c : Ctor), f.ctors[k]? = some c → ∀ (p : Nat) (a : Field), c.fields[p]? = some a → ∀ H, K H →
      (HTb H m E B.univs (B.ctorCtx c p) a.type (.sort a.level) ∧ Within a.level (m + 1)) ∧ (a.recur = none → ∃ A : Term, DEb H m E B.univs (B.ctorCtx c p) a.type (A.shift B.fams.length p)) ∧
      ∀ γ j is, a.recur = some (γ, j, is) → DEb H m E B.univs (B.ctorCtx c p) a.type (B.occurrence p γ j is) from (h3.and this).mono
    fun _ h H k => ⟨h.1.1.1.1, h.1.1.1.2 H k, fun j f hf => h.1.1.2 j f hf H k, fun j f hf i c hc p a ha => h.2 j f hf i c hc p a ha H k, fun j f hf i c hc => h.1.2 j f hf i c hc H k⟩
  refine .all_getElem? fun j f hf => .all_getElem? fun k c hc => .all_getElem? fun p a ha => ?_
  have hOK := (hB.ctors j f hf c (List.mem_of_getElem? hc)).fields p a ha
  have hpos := hOK.positive
  have h4 := (ty_large hK hOK.typed).and (large_one a.level)
  cases hr : a.recur with
  | none =>
    rw [hr] at hpos
    obtain ⟨A, hA⟩ := hpos
    exact (h4.and (eq_large hK hA)).mono fun _ h H k => ⟨⟨h.1.1 H k, h.1.2⟩, fun _ => ⟨A, h.2 H k⟩, nofun⟩
  | some r =>
    obtain ⟨γ, j', is⟩ := r
    rw [hr] at hpos
    exact (h4.and (eq_large hK hpos.2)).mono fun _ h H k => ⟨⟨h.1.1 H k, h.1.2⟩, nofun, fun _ _ _ e => by cases e; exact h.2 H k⟩
end

/-- Every derivation of the rules stays within some budget, and within every larger one. -/
theorem HTb.large {Γ : Ctx} {e A : Term} (h : HasType E n Γ e A) : Large fun m => HTb H m E n Γ e A :=
  (ty_large (K := (· = H)) (H₀ := H) (fun _ e => e ▸ ⟨fun _ _ => rfl, fun _ _ => rfl⟩) h).mono fun _ h => h H rfl
end

theorem _root_.LeanRules.Env.WF.keyed {o : Bool} {E : Env} (hE : E.WF o) : Keyed E := by
  induction hE with
  | nil => nofun
  | cons _ hd _ ih => exact ih.cons (fun B e => by subst e; exact Block.OK.nonempty hd) fun B e => by subst e; exact hd.2.2

/-- An accepted environment has heights that bound its derivations, one for the constructors and recursors of a block. -/
theorem Costs.exists {o : Bool} {E : Env} (hE : E.WF o) : ∃ H, Costs H E ∧ Heights H E := by
  suffices ∃ H₀, ∀ H, Agree H₀ E.consts H → Costs H E ∧ Heights H E from this.imp fun H₀ h => h H₀ fun _ _ => rfl
  induction hE with
  | nil => exact ⟨fun _ => 0, fun _ _ => ⟨trivial, nofun⟩⟩
  | @cons E d hE hd hN ih =>
    obtain ⟨H₀, h⟩ := ih
    have hK : Fixed (Agree H₀ E.consts) H₀ E := .of hE.keyed
    have low : Large fun m => ∀ H, Agree H₀ E.consts H → ∀ c ∈ E.consts, H c.name ≤ m := (Large.all_mem fun c _ => Large.ge (H₀ c.name)).mono fun _ h _ k c hc => k c hc ▸ h c hc
    suffices ∃ H₁, ∀ H, Agree H₁ (Env.consts (d :: E)) H → Agree H₀ E.consts H ∧ DeclCosts H E d ∧ LevelD H d from
      this.imp fun H₁ h₁ H k => have ⟨k, h1, h2⟩ := h₁ H k; ⟨⟨h1, (h H k).1⟩, fun d' hd' => (List.mem_cons.1 hd').elim (fun e => e ▸ h2) ((h H k).2 d')⟩
    have one {P : Nat → Prop} (hP : Large P) (k : ∀ m, P m → ∀ H, Agree H₀ E.consts H → (∀ c ∈ d.consts, H c.name = m) → DeclCosts H E d ∧ LevelD H d) :
        ∃ H₁, ∀ H, Agree H₁ (Env.consts (d :: E)) H → Agree H₀ E.consts H ∧ DeclCosts H E d ∧ LevelD H d :=
      have ⟨m, hm⟩ := hP; ⟨raise H₀ d.consts m, fun H hH => have ⟨h1, h2⟩ := hH.raise hN; ⟨h2, k m (hm m (Nat.le_refl _)) H h2 h1⟩⟩
    cases d with
    | «axiom» c n A =>
      obtain ⟨l, h1⟩ := hd
      exact one (((ty_large hK h1).and (large_one l)).and low) fun m h H k e => by
        have e : H c = m := e _ (.head _)
        subst e; exact ⟨⟨⟨l, h.1.1 H k, h.1.2⟩, hE.keyed.three (h.2 H k)⟩, trivial⟩
    | «def» c n A e | «opaque» c n A e | «theorem» c n A e =>
      exact one (ty_large hK hd.2) fun m h H k e => by
        have e : H c = m := e _ (.head _)
        subst e; exact ⟨h H k, trivial⟩
    | proofProjs B => exact ⟨H₀, fun H k => ⟨k, trivial, trivial⟩⟩
    | quot o =>
      exact one low fun m h H k e => by
        have e' : H `Quot = m := e ((Quot.consts o)[0]'(by cases o <;> decide)) (List.getElem_mem _)
        subst e'; exact ⟨⟨hE.keyed.three (h H k), fun c hc => Nat.le_of_eq (e c hc).symm⟩, e⟩
    | induct B =>
      have hB : B.OK _ E := hd
      obtain ⟨t, ht⟩ := blockCost_large hK hB
      have hN₁ : ((B.typeConsts ++ E.consts).map (·.name)).Nodup := types_nodup (S := bsg H₀ E B) rfl hN
      have hK₁ : Fixed (Agree (raise H₀ B.typeConsts t) (Block.typesEnv E B).consts) (raise H₀ B.typeConsts t) (Block.typesEnv E B) := .of fun d hd => by
        rw [typesEnv_consts]
        refine (List.mem_append.1 hd).elim (fun hd => ?_) fun hd => (hE.keyed d hd).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd; exact ⟨c, List.mem_append_left _ hc, rfl⟩
      have hf : Large fun m => ∀ f ∈ B.nested, ∃ ls Ds B₀, f.outer = some (ls, Ds) ∧ .induct B₀ ∈ E ∧ f.name ∈ B₀.names ∧ (∀ c ∈ E.consts, Fits (H₀ c.name) m ls) ∧
          ∀ H, Agree (raise H₀ B.typeConsts t) (Block.typesEnv E B).consts H → HTb H m (Block.typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f) ∧ FollowsBy (DEb H m (Block.typesEnv E B) B.univs) B B₀ ls Ds :=
        .all_mem fun f hf => by
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
          obtain ⟨ls, Ds, B₀, g, e, N⟩ := hB.nested i f hi
          obtain ⟨L, hL, hL'⟩ := (followsBy_iff.1 N.follows).finite
          exact ((Large.all_mem fun c _ => Large.fits (H₀ c.name) ls).and ((ty_large hK₁ N.typed).and (Large.all_mem fun x hx => eq_large hK₁ (hL x hx)))).mono fun _ ⟨h1, h2, h3⟩ =>
            ⟨ls, Ds, B₀, e, N.outer.1, N.inst.name ▸ List.mem_map_of_mem N.outer.2, h1, fun H k => ⟨h2 H k, hL' _ fun x hx => h3 x hx H k⟩⟩
      obtain ⟨m, hm⟩ := hf.and (.ge t)
      obtain ⟨hf, htm⟩ := hm m (Nat.le_refl _)
      refine ⟨raise (raise H₀ B.typeConsts t) (B.ctorConsts ++ B.recConsts) m, fun H k => ?_⟩
      obtain ⟨h1, hk, k₁⟩ := k.block hB.nonempty hN
      obtain ⟨h2, k₀⟩ := k₁.raise hN₁
      have h2 : ∀ f ∈ B.own, H f.name = t := fun f hf => h2 _ (List.mem_map_of_mem hf)
      refine ⟨k₀, ⟨t, ht t (Nat.le_refl _) H k₀, fun f hf => Nat.le_of_eq (h2 f hf).symm, hk ▸ htm, fun c hc => Nat.le_of_eq (hk.trans (h1 c hc).symm), fun j f hj hj' ls Ds e => ?_⟩,
        fun f hf => by rw [hk, h2 f hf]; exact htm, fun c hc => (h1 c hc).trans hk.symm⟩
      have hf' : f ∈ B.nested := by rw [Block.fams, List.getElem?_append_right hj'] at hj; exact List.mem_of_getElem? hj
      obtain ⟨_, _, B₀, e', h3, h4, h5, h6⟩ := hf f hf'
      cases e.symm.trans e'
      have h6 := h6 H (by rw [typesEnv_consts]; exact k₁)
      rw [hk]
      refine ⟨fun B₁ hB₁ hn => ?_, h6.1, B₀, h3, h4, h6.2⟩
      obtain ⟨g, hg, e1⟩ := List.mem_map.1 hn
      obtain ⟨c, hc, e2⟩ := hE.keyed _ hB₁
      have hc' : (⟨g.name, B₁.univs, .pis B₁.params (B₁.famType g)⟩ : Const) ∈ E.consts := name_mem hB₁ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hg)))
      exact ⟨by rw [← e1, show H g.name = _ from k₀ _ hc']; exact h5 _ hc', by rw [show blockKey B₁ = c.name from e2.symm, k₀ c hc]; exact h5 c hc⟩

end OwnTheory
