import Sgcheck.U.EtaFwd
import Sgcheck.U.GluedEtaBwd
import Sgcheck.U.GluedIntro

/-! # Structure η: token-level lemmas (layer 6, part 3)

`lamN_leaf` and `lamN_sel` read the output of a curried function token entailed by function tokens: when the
function tokens all end in a set `Q` (or in the tokens of one binder), the output lies below `Q` (or below the
tokens of the matching argument). They evaluate the projection's minor `λ fields, field_a` without the model's
β. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr

section Lam
variable {K : Base}

/-- The outputs of a `LamJ` come from function tokens of the list, whose inputs the argument's inputs entail. -/
theorem LamJ.out {x : List Tok} {D t : VExpr} {xin ys : List Tok} :
    LamJ K x D t xin ys → ∀ z ∈ ys, ∃ D' t' x', .lam D' t' x' z ∈ x ∧ ∀ b ∈ x', Ent K xin b
  | .nil, z, hz => absurd hz List.not_mem_nil
  | .cons hm _ _ hx h', z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨_, _, _, hm, hx⟩
    · exact LamJ.out h' z hz

/-- A curried token entailed by curried tokens of the same arity whose outputs all lie in `Q` has its output
below `Q`. -/
theorem lamN_leaf (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) {Q : Tok → Prop} :
    ∀ (esf : List (VExpr × VExpr × List Tok)) (ys : List Tok) (z : Tok),
    (∀ u ∈ ys, ∃ es y, u = lamN es y ∧ es.length = esf.length ∧ Q y) → Ent K ys (lamN esf z) → Down K Q z
  | [], ys, z, H, h => by
    refine ⟨ys, fun u hu => ?_, h⟩
    obtain ⟨es, y, rfl, hl, hq⟩ := H u hu
    cases es with
    | nil => exact hq
    | cons => simp at hl
  | (D, t, x) :: esf, ys, z, H, h => by
    cases h with
    | lam hj e =>
      refine lamN_leaf henv hΓ₀ esf _ z (fun u hu => ?_) e
      obtain ⟨D', t', x', hm, -⟩ := hj.out u hu
      obtain ⟨es, y, he, hl, hq⟩ := H _ hm
      cases es with
      | nil => simp at hl
      | cons e0 es =>
        obtain ⟨D0, t0, x0⟩ := e0
        simp only [lamN, Tok.lam.injEq] at he
        obtain ⟨-, -, -, rfl⟩ := he
        exact ⟨es, y, rfl, by simpa using hl, hq⟩

/-- The output of a curried token entailed by curried tokens whose `i`-th argument's tokens hold their output
lies below the `i`-th argument's tokens of the entailed token. -/
theorem lamN_sel (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) :
    ∀ (esf : List (VExpr × VExpr × List Tok)) (i : Nat) (hi : i < esf.length) (L : List Tok) (z : Tok),
    (∀ u ∈ L, ∃ es y, u = lamN es y ∧ es.length = esf.length ∧ ∃ h : i < es.length, y ∈ (es[i]).2.2) →
    Ent K L (lamN esf z) → Down K (· ∈ (esf[i]).2.2) z
  | [], i, hi, _, _, _, _ => by simp at hi
  | (D, t, x) :: esf, i, hi, L, z, H, h => by
    cases h with
    | lam hj e =>
      cases i with
      | zero =>
        refine Down.down henv hΓ₀ (lamN_leaf henv hΓ₀ (Q := Down K (· ∈ x)) esf _ z (fun u hu => ?_) e)
        obtain ⟨D', t', x', hm, hb⟩ := hj.out u hu
        obtain ⟨es, y, he, hl, hq⟩ := H _ hm
        cases es with
        | nil => simp at hl
        | cons e0 es =>
          obtain ⟨D0, t0, x0⟩ := e0
          simp only [lamN, Tok.lam.injEq] at he
          obtain ⟨-, -, rfl, rfl⟩ := he
          exact ⟨es, y, rfl, by simpa using hl, ⟨x, fun b hb' => hb', hb y hq.2⟩⟩
      | succ i =>
        refine lamN_sel henv hΓ₀ esf i (by simpa using hi) _ z (fun u hu => ?_) e
        obtain ⟨D', t', x', hm, -⟩ := hj.out u hu
        obtain ⟨es, y, he, hl, hq⟩ := H _ hm
        cases es with
        | nil => simp at hl
        | cons e0 es =>
          obtain ⟨D0, t0, x0⟩ := e0
          simp only [lamN, Tok.lam.injEq] at he
          obtain ⟨-, -, -, rfl⟩ := he
          exact ⟨es, y, rfl, by simpa using hl, by simpa using hq⟩

end Lam

section Kinds
variable {K : Base}

/-- The tokens a type former observes at its parameters: its head, or the type of a constructor's next field. -/
def TypeTok (τ : Tok) : Prop := (∃ I l as, τ = .ind I l as) ∨ ∃ pre C y, τ = .fty pre C y

/-- Entailment from type-former tokens gives type-former tokens. -/
theorem ent_typeTok {x : List Tok} (H : ∀ b ∈ x, TypeTok b) {τ : Tok} (h : Ent K x τ) : TypeTok τ := by
  have no : ∀ {b : Tok}, b ∈ x → ∀ {P : Prop}, (∀ I l as, b ≠ .ind I l as) → (∀ pre C y, b ≠ .fty pre C y) → P := by
    intro b hb P h1 h2
    rcases H b hb with ⟨I, l, as, e⟩ | ⟨pre, C, y, e⟩
    · exact absurd e (h1 _ _ _)
    · exact absurd e (h2 _ _ _)
  cases h with
  | sort hm => exact no hm (by intros; simp) (by intros; simp)
  | pi hm => exact no hm (by intros; simp) (by intros; simp)
  | dom hm => exact no hm (by intros; simp) (by intros; simp)
  | cod hm => exact no hm (by intros; simp) (by intros; simp)
  | lam hj e =>
    cases hj with
    | nil => exact absurd e (Ent.nil_false _)
    | cons hm => exact no hm (by intros; simp) (by intros; simp)
  | ind => exact .inl ⟨_, _, _, rfl⟩
  | cnil hm => exact no hm (by intros; simp) (by intros; simp)
  | carg hj _ hr =>
    cases hj with
    | nil => exact absurd hr (Ent.nil_false _)
    | cons hm => exact no hm (by intros; simp) (by intros; simp)
  | fty => exact .inr ⟨_, _, _, rfl⟩

theorem mkChain_chain : ∀ τ : Tok, τ = mkChain τ.chain.1 τ.chain.2
  | .carg D t x r => by
    show _ = Tok.carg D t x (mkChain r.chain.1 r.chain.2)
    rw [← mkChain_chain r]
  | .sort _ | .pi _ _ | .dom _ _ | .cod _ _ _ _ _ | .lam _ _ _ _ | .ind _ _ _ | .cnil _ _ _ | .fty _ _ _ => rfl

/-- A token realizable at a set of type-former tokens is a constructor chain with its end checked. -/
theorem real_chain {Pt : Tok → Prop} (hPt : ∀ τ, Pt τ → TypeTok τ) {m T : VExpr} {y : Tok}
    (h : RealAt K Pt m T y) :
    ∃ fE I c L, y = mkChain fE (.cnil I c L) ∧ ChainOK K Pt m T fE (.cnil I c L) := by
  have no : ∀ {b : Tok} {P : Prop}, Pt b → (∀ I l as, b ≠ .ind I l as) → (∀ pre C y, b ≠ .fty pre C y) → P := by
    intro b P hb h1 h2
    rcases hPt b hb with ⟨I, l, as, e⟩ | ⟨pre, C, y, e⟩
    · exact absurd e (h1 _ _ _)
    · exact absurd e (h2 _ _ _)
  cases y with
  | sort l => unfold RealAt at h; exact no h (by intros; simp) (by intros; simp)
  | pi A B => unfold RealAt at h; obtain ⟨_, h⟩ := h; exact no h (by intros; simp) (by intros; simp)
  | dom D b => unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact no h (by intros; simp) (by intros; simp)
  | cod D t C x y => unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact no h (by intros; simp) (by intros; simp)
  | lam D t x y =>
    unfold RealAt at h; obtain ⟨_, _, h⟩ := h
    obtain ⟨_, h⟩ := RealAt.nonempty _ h
    exact no h (by intros; simp) (by intros; simp)
  | ind I l as => unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact no h (by intros; simp) (by intros; simp)
  | cnil I c L => exact ⟨[], I, c, L, rfl, h⟩
  | carg D t x r =>
    unfold RealAt at h
    have h1 := h.1
    obtain ⟨e, he⟩ : ∃ e, r.chain.2 = e := ⟨_, rfl⟩
    rw [he] at h1
    cases e with
    | cnil I c L =>
      refine ⟨(D, t, x) :: r.chain.1, I, c, L, ?_, h1⟩
      show Tok.carg D t x r = Tok.carg D t x (mkChain r.chain.1 (.cnil I c L))
      rw [← he, ← mkChain_chain r]
    | _ => unfold ChainOK at h1; exact h1.elim
  | fty pre C y => unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact no h (by intros; simp) (by intros; simp)

/-- The tokens a type former's raw observations at levels `lsS` hold: its head, and the type of the next field
after a chain of its constructor `cname`. -/
def TT (K : Base) (O : Oracle) (b : Soulgem.Spec.SBlock) (Iname cname : Name) (lsS : List VLevel) (as : List VExpr)
    (σ0 : Subst) (ρ0 : SEnv) (τ : Tok) : Prop :=
  (∃ ls0 es σ ρ, (∀ l ∈ ls0, l.WF K.U) ∧ List.Forall₂ (· ≈ ·) ls0 lsS ∧
      TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es σ ρ ∧
      List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst σ0) ∧ ∀ b ∈ e.2.2, Down K (Raw K O a σ0 ρ0) b) es as ∧
      τ = .ind Iname (b.level.inst ls0) (es.map fun e => (e.1, e.2.1))) ∨
    ∃ (fE' : List (VExpr × VExpr × List Tok)) (C : VExpr) (y : Tok) (ls0 : List VLevel)
      (es : List (VExpr × VExpr × List Tok)) (σ : Subst) (ρ : SEnv) (k : Nat) (c' : Soulgem.Spec.SCtor),
      (∀ l ∈ ls0, l.WF K.U) ∧ List.Forall₂ (· ≈ ·) ls0 lsS ∧
      TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es σ ρ ∧
      List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst σ0) ∧ ∀ b ∈ e.2.2, Down K (Raw K O a σ0 ρ0) b) es as ∧
      c' ∈ (b.types[0]!).ctors ∧ c'.name = cname ∧ ∃ hk : k < c'.fields.length, fE'.length = k ∧
      C = (((c'.fields[k]!).ty).instL ls0).subst (entσ .id (es ++ fE')) ∧
      Down K (Raw K O (((c'.fields[k]!).ty).instL ls0) (entσ .id (es ++ fE')) (entρ ρnil (es ++ fE'))) y ∧
      τ = .fty (mkChain fE' (.cnil Iname cname ls0)) C y

theorem TT.typeTok {K : Base} {O : Oracle} {b : Soulgem.Spec.SBlock} {I c : Name} {ls : List VLevel} {as : List VExpr} {σ0 : Subst} {ρ0 : SEnv} {τ : Tok}
    (h : TT K O b I c ls as σ0 ρ0 τ) : TypeTok τ := by
  rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩

/-- The field tokens of the later fields of a realizable chain are realizable at the type former's next-field
tokens after the earlier fields. -/
theorem realCh_field {P : Tok → Prop} {I c : Name} {L : List VLevel} :
    ∀ (fE acc : List (VExpr × VExpr × List Tok)), RealCh K P acc (mkChain fE (.cnil I c L)) →
    ∀ k (hk : k < fE.length), RealAtL K (fun y => P (.fty (mkChain (acc.reverse ++ fE.take k) (.cnil I c L))
      (fE[k]).1 y)) (fE[k]).2.1 (fE[k]).1 (fE[k]).2.2
  | [], _, _, k, hk => by simp at hk
  | f :: fE, acc, h, k, hk => by
    change RealCh K P acc (.carg f.1 f.2.1 f.2.2 (mkChain fE (.cnil I c L))) at h
    unfold RealCh at h
    rw [chain_mkChain_cnil] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := realCh_field fE (f :: acc) (by simpa [chain_mkChain_cnil] using h.2) k (by simpa using hk)
      simpa [List.reverse_cons, List.append_assoc] using this

theorem real_field {P : Tok → Prop} {I c : Name} {L : List VLevel} {m T : VExpr} {fE : List (VExpr × VExpr × List Tok)}
    (h : RealAt K P m T (mkChain fE (.cnil I c L))) (k : Nat) (hk : k < fE.length) :
    RealAtL K (fun y => P (.fty (mkChain (fE.take k) (.cnil I c L)) (fE[k]).1 y)) (fE[k]).2.1 (fE[k]).1 (fE[k]).2.2 := by
  cases fE with
  | nil => simp at hk
  | cons f fE =>
    change RealAt K P m T (.carg f.1 f.2.1 f.2.2 (mkChain fE (.cnil I c L))) at h
    unfold RealAt at h
    rw [chain_mkChain_cnil] at h
    cases k with
    | zero => simpa [mkChain] using h.2.1
    | succ k =>
      have := realCh_field (K := K) fE [f] (by simpa [chain_mkChain_cnil] using h.2.2) k (by simpa using hk)
      simpa using this

/-- A token realizable at a type former's observations that is an `ind` token has arguments that are the type former
row's typed parameter entries, up to `ArgsEq`. -/
theorem ind_rel {O : Oracle} {b : Soulgem.Spec.SBlock} {Iname cname : Name} {lsS : List VLevel} {as0 : List VExpr}
    {σ0 : Subst} {ρ0 : SEnv} {Pt : Tok → Prop} (hPt : ∀ τ, Pt τ → Down K (TT K O b Iname cname lsS as0 σ0 ρ0) τ)
    {I : Name} {l : VLevel} {as : List (VExpr × VExpr)} (h : Pt (.ind I l as)) :
    ∃ ls0 es σ ρ, (∀ l ∈ ls0, l.WF K.U) ∧ List.Forall₂ (· ≈ ·) ls0 lsS ∧
      TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es σ ρ ∧
      List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst σ0) ∧ ∀ b ∈ e.2.2, Down K (Raw K O a σ0 ρ0) b) es as0 ∧
      ArgsEq K as (es.map fun e => (e.1, e.2.1)) ∧ l ≈ b.level.inst ls0 := by
  obtain ⟨x, hx, e⟩ := hPt _ h
  cases e with
  | ind hm hlq hargs =>
    rcases hx _ hm with ⟨ls0, es, σ, ρ, hwf0, hls0, hTel, hF, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩
    · obtain ⟨-, hll, rfl⟩ := Tok.ind.inj e
      exact ⟨ls0, es, σ, ρ, hwf0, hls0, hTel, hF, hargs, by rw [← hll]; exact hlq⟩
    · cases e

/-- What a token realizable at a type former's observations says (an η type): it is a chain of the type's
constructor, at a level list equivalent to the type's, with its end checked. -/
theorem chain_data (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) {Iname cname : Name}
    {O : Oracle} {b : Soulgem.Spec.SBlock} {lsS : List VLevel} {as0 : List VExpr} {σ0 : Subst} {ρ0 : SEnv}
    {Pt : Tok → Prop} (hPt : ∀ τ, Pt τ → Down K (TT K O b Iname cname lsS as0 σ0 ρ0) τ)
    (hη : K.etaT Iname) {m T : VExpr} {y : Tok} (h : RealAt K Pt m T y) :
    ∃ fE L, y = mkChain fE (.cnil Iname cname L) ∧ List.Forall₂ (· ≈ ·) L lsS ∧
      ChainOK K Pt m T fE (.cnil Iname cname L) := by
  have hTy : ∀ τ, Pt τ → TypeTok τ := fun τ hτ => by
    obtain ⟨x, hx, e⟩ := hPt τ hτ
    exact ent_typeTok (fun b hb => (hx b hb).typeTok) e
  obtain ⟨fE, I, c, L, rfl, hok⟩ := real_chain hTy h
  have hok' := hok
  unfold ChainOK at hok'
  obtain ⟨l, as, ci, R, args, -, hind, -, -, -, -, -, hηc, -⟩ := hok'
  -- the type is the block's
  obtain ⟨x0, hx0, e0⟩ := hPt _ hind
  have hI : I = Iname := by
    cases e0 with
    | ind hm =>
      rcases hx0 _ hm with ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩
      · exact (Tok.ind.inj e).1
      · cases e
  subst hI
  obtain ⟨f, hf, hne⟩ := (hηc hη).1
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
  have hr := real_field h k hk
  have hmem : ∀ (x : List Tok) {P : Tok → Prop} {m T : VExpr}, RealAtL K P m T x → ∀ u ∈ x, RealAt K P m T u := by
    intro x
    induction x with
    | nil => intro _ _ _ _ u hu; exact absurd hu List.not_mem_nil
    | cons b x ih =>
      intro P m T h u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h.1
      · exact ih h.2 u hu
  obtain ⟨y', hy'⟩ := RealAt.nonempty u (hmem _ hr u hu)
  obtain ⟨x1, hx1, e1⟩ := hPt _ hy'
  cases e1 with
  | fty hm e2 _ _ =>
    rcases hx1 _ hm with ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨fE', C', y'', ls0, _, _, _, _, _, hwf0, hls0, _, _, _, _, _, _, _, _, e⟩
    · cases e
    · cases e
      have key := ent_chain_inv henv hΓ₀ (K := K) (α := List Tok) (R := fun e a => e.2.2 = a)
        (S := fun a => (· ∈ a)) (Z := fun z => z = .cnil _ c L)
        (fun e a h b hb => Down.self (h ▸ hb)) (fun z hz D t x r h => by rw [hz] at h; exact nomatch h)
        fE' ((fE.take k).map (·.2.2)) [mkChain (fE.take k) (.cnil _ c L)]
        (fun b hb => by
          rw [List.mem_singleton.1 hb]
          refine ⟨fE.take k, _, rfl, rfl, ?_⟩
          induction fE.take k with
          | nil => exact .nil
          | cons f l ih => exact .cons rfl ih) e2
      obtain ⟨⟨L', hL', hz⟩, -⟩ := key
      cases hz
      exact ⟨fE, L, rfl, lvs_trans (lvs_symm hL') hls0, hok⟩

end Kinds
end Glued
end VEnv
end Lean4Lean
