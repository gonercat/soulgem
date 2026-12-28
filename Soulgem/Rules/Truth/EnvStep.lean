module

public import Soulgem.Rules.Truth.BlockStep
public import Soulgem.Rules.Truth.NewBlock

/-! Adding a declaration: blocks, definitions, theorems, opaque constants and axioms. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

theorem names_up {d : Decl} {E : Env} : ∀ c m, Names E c m → Names (d :: E) c m := fun _ _ ⟨k, hk, e⟩ =>
  ⟨k, List.mem_append_right _ hk, e⟩

/-! ### Scoping -/

theorem locEnv_cons {d : Decl} {E : Env} (hE : LocEnv.{u} E) (hn : ((Env.consts (d :: E)).map (·.name)).Nodup)
    (hc : ∀ c ∈ d.consts, Loc.{u} (Names (d :: E)) c.univs 0 c.type)
    (he : ∀ q ∈ d.eqns, Loc.{u} (Names (d :: E)) q.univs 0 q.lhs ∧ Loc.{u} (Names (d :: E)) q.univs 0 q.rhs)
    (hp : ∀ p ∈ d.projections, Loc.{u} (Names (d :: E)) p.univs 0 p.type ∧ Names (d :: E) p.typeName p.univs)
    (hf : ∀ B, d = .induct B → ∀ p ∈ B.proofProjections, Loc.{u} (Names (d :: E)) p.univs 0 p.type ∧ Names (d :: E) p.typeName p.univs)
    (hf' : ∀ B, d = .proofProjs B → .induct B ∈ E) : LocEnv.{u} (d :: E) := by
  have huniq {c : Name} {m m' : Nat} (h : Names (d :: E) c m) (h' : Names (d :: E) c m') : m = m' := by
    obtain ⟨k, hk, rfl, rfl⟩ := h
    obtain ⟨k', hk', e, rfl⟩ := h'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
    have h2 := List.pairwise_iff_getElem.1 hn
    simp only [List.length_map, List.getElem_map] at h2
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (h2 i j hi hj h e.symm).elim
    · subst h; rfl
    · exact (h2 j i hj hi h e).elim
  refine ⟨fun c h => ?_, fun q h => ?_, fun p h => ?_, fun p h => ?_, fun B hB p hp => ?_, fun B hB => ?_, fun _ _ _ => huniq⟩
  · exact (List.mem_append.1 h).elim (hc c) fun h => (hE.const c h).mono names_up (Nat.le_refl _)
  · exact (List.mem_append.1 h).elim (he q) fun h =>
      ⟨(hE.eqn q h).1.mono names_up (Nat.le_refl _), (hE.eqn q h).2.mono names_up (Nat.le_refl _)⟩
  · exact (List.mem_append.1 h).elim (fun h => (hp p h).1) fun h => (hE.proj p h).mono names_up (Nat.le_refl _)
  · exact (List.mem_append.1 h).elim (fun h => (hp p h).2) fun h => names_up _ _ (hE.arity p h)
  · exact (List.mem_cons.1 hB).elim (fun e => hf B e.symm p hp) fun hB =>
      (hE.proof B hB p hp).imp (·.mono names_up (Nat.le_refl _)) (names_up _ _)
  · exact .tail _ ((List.mem_cons.1 hB).elim (fun e => hf' B e.symm) (hE.declared B))

theorem locEnv_block {B : Block} {E : Env} (hE : LocEnv.{u} E) {o : Bool} (hB : B.OK o E)
    (hn : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) : LocEnv.{u} (.induct B :: E) := by
  have hL := block_loc hE hB hn
  obtain ⟨hcn, h2⟩ := ctorNamed_ok (E := E) (B := B)
  have h3 : ∀ c m, CtorNamed E B c m → Names (.induct B :: E) c m := fun c m ⟨k, hk, e⟩ => ⟨k, by
    rcases List.mem_append.1 hk with hk | hk
    · exact List.mem_append_left _ (List.mem_append_left _ hk)
    · exact List.mem_append_right _ hk, e⟩
  have h23 := fun c m h => h3 c m (h2 c m h)
  have hrn : ∀ j, j < B.fams.length → Names (.induct B :: E) (B.recName j) B.recUnivs := fun j hj =>
    ⟨(B.recConsts)[j]'(by simpa only [Block.recConsts, List.length_mapIdx] using hj),
      List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _)), by simp [Block.recConsts], by simp [Block.recConsts]⟩
  refine locEnv_cons hE hn (fun c hc => ?_) (fun q hq => ?_) (fun p hp => ?_) (fun B' e p hp => ?_) nofun
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
        exact (typeConst_loc hL hf).mono names_up (Nat.le_refl _)
      · obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
        exact (ctorConst_loc hL (List.mem_append_left _ hf) hc').mono h23 (Nat.le_refl _)
    · obtain ⟨e, h⟩ := recConst_loc hL h2 hcn hc
      rw [e]; exact h.mono h3 (Nat.le_refl _)
  · have hq : q ∈ B.iotaEqns ++ B.projEqns ++ B.etaEqns := hq
    rw [List.append_assoc] at hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨e, h⟩ := iota_loc hL h2 hcn h3 hrn hq
      rw [e]; exact h
    · obtain ⟨e, h⟩ := projEqn_loc hL h2 hcn hq
      rw [e]; exact ⟨h.1.mono h3 (Nat.le_refl _), h.2.mono h3 (Nat.le_refl _)⟩
  · obtain ⟨e, h, f, hf, e'⟩ := projection_loc hL hp
    rw [e, e']
    exact ⟨h.mono h23 (Nat.le_refl _), h23 _ _ (hL.own f hf).2⟩
  · cases e
    obtain ⟨e, h, f, hf, e'⟩ := proof_loc hL hp
    rw [e, e']
    exact ⟨h.mono h23 (Nat.le_refl _), h23 _ _ (hL.own f hf).2⟩

/-! ### The invariant -/

/-- What the interpretation says about the declarations of `E` beyond their types and equations. `Q` is the
condition on the quotient constants. -/
structure Means [Bd] (Q : (M : Model.{u}) → Itp M → Prop) (E : Env) (𝓘 : Itps.{u}) : Prop where
  models : Models E 𝓘
  blocks : ∀ B, .induct B ∈ E → BlockAt 𝓘 B
  nests : ∀ B, .induct B ∈ E → Declared E B
  proofs : ∀ B, .induct B ∈ E → ProofsAt 𝓘 B
  quot : ∀ {o}, .quot o ∈ E → ∀ M, Q M (𝓘 M)

def Holds [Bd] (Q : (M : Model.{u}) → Itp M → Prop) (E : Env) (𝓘 : Itps.{u}) : Prop :=
  LocEnv.{u} E ∧ ∀ 𝓘' : Itps.{u}, (∀ M, AgreeOn (Names E) (𝓘 M) (𝓘' M)) → Means Q E 𝓘'

variable [Bd] {Q : (M : Model.{u}) → Itp M → Prop} {E : Env} {𝓘 : Itps.{u}}

theorem Models.cons {d : Decl} (hm : Models E 𝓘)
    (hc : ∀ c ∈ d.consts, ∀ v : Nat → Nat, Room (Bd.H c.name) v → Ev fun M => ∀ ρ : Nat → M.V, Ty (val (𝓘 M) v c.type ρ) ∧
      𝓘 M c.name ((Level.params c.univs).map (·.eval v)) ∈ val (𝓘 M) v c.type ρ)
    (he : ∀ q ∈ d.eqns, ∀ v : Nat → Nat, Room (Bd.H (key d)) v → Ev fun M => ∀ ρ : Nat → M.V, val (𝓘 M) v q.lhs ρ = val (𝓘 M) v q.rhs ρ)
    (hp : d.projections = []) (ht : ∀ c ∈ d.consts, ∀ (M : Model.{u}) (us : List Nat), us.length = c.univs → Top (𝓘 M c.name us))
    (hf : ∀ B, d = .proofProjs B → ProofsAt 𝓘 B) :
    Models (d :: E) 𝓘 := by
  refine ⟨fun c h => (List.mem_append.1 h).elim (hc c) (hm.const c), fun d' hd q h => ?_,
    fun d' hd p h => ?_,
    fun B hB => (List.mem_cons.1 hB).elim (fun e => hf B e.symm) (hm.proofs B), fun c h => (List.mem_append.1 h).elim (ht c) (hm.top c)⟩
  · cases hd with
    | head => exact he q h
    | tail _ hd => exact hm.eqn d' hd q h
  · cases hd with
    | head => rw [hp] at h; cases h
    | tail _ hd => exact hm.proj d' hd p h

theorem holds_block {B : Block} (h : Holds Q E 𝓘) {o : Bool} (hB : B.OK o E) {t : Nat} (hx : BlockCosts Bd.H t E B)
    (hn : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) :
    Holds Q (.induct B :: E) fun M => withBlock (𝓘 M) B := by
  refine ⟨locEnv_block h.1 hB hn, fun 𝓘' ha => ?_⟩
  have h1 := fun M => withBlock_ok h.1 hB hn (𝓘 M) (ha M)
  have hE := h.2 𝓘' fun M => (h1 M).2
  have hI := fun M => (h1 M).1
  obtain ⟨h2, h3⟩ := blockAt hE.models hB hn hE.blocks hE.nests h.1 hI hx
  obtain ⟨O, hF⟩ := exists_frame h.1 hB hn
  refine ⟨blockModels hB hI h2 hx.rest hE.models h3, fun B' hB' => ?_, fun B' hB' => ?_, fun B' hB' => ?_, fun {_} hq => ?_⟩
  · cases hB' with
    | head => exact h2
    | tail _ hB' => exact hE.blocks B' hB'
  · cases hB' with
    | head => exact ⟨⟨[], E, O, rfl, hF⟩, hx.level.mono (Nat.succ_le_succ hx.le)⟩
    | tail _ hB' => exact (hE.nests B' hB').cons _
  · cases hB' with
    | head => exact block_proofs hI h2
    | tail _ hB' => exact hE.proofs B' hB'
  · cases hq with
    | tail _ hq => exact hE.quot hq

/-- The projections of a block to proofs hold since the block was added. -/
theorem holds_proofs {B : Block} (h : Holds Q E 𝓘) (hB : .induct B ∈ E) (hn : ((Env.consts (.proofProjs B :: E)).map (·.name)).Nodup) :
    Holds Q (.proofProjs B :: E) 𝓘 :=
  ⟨locEnv_cons h.1 hn nofun nofun nofun nofun fun _ e => by cases e; exact hB, fun 𝓘' ha =>
    have hE := h.2 𝓘' ha
    ⟨hE.models.cons nofun nofun rfl nofun fun _ e => by cases e; exact hE.proofs B hB, fun B' hB' => hE.blocks B' ((List.mem_cons.1 hB').resolve_left nofun),
      fun B' hB' => (hE.nests B' ((List.mem_cons.1 hB').resolve_left nofun)).cons _, fun B' hB' => hE.proofs B' ((List.mem_cons.1 hB').resolve_left nofun),
      fun h => hE.quot ((List.mem_cons.1 h).resolve_left nofun)⟩⟩

omit [Bd] in
/-- A declaration of one constant. -/
theorem single_ok {M : Model.{u}} {d : Decl} {c : Name} {n : Nat} {A : Term} (hd : d.consts = [⟨c, n, A⟩])
    (hn : ((Env.consts (d :: E)).map (·.name)).Nodup) {I I' : Itp M} {g : (Nat → Nat) → M.V}
    (ha : AgreeOn (Names (d :: E)) (extend I [⟨c, n, g⟩]) I') : AgreeOn (Names E) I I' ∧ ∀ v : Nat → Nat,
      ∃ v', (∀ i, i < n → v' i = v i) ∧ I' c ((Level.params n).map (·.eval v)) = g v' := by
  rw [consts_cons, hd, List.singleton_append, List.map_cons, List.nodup_cons] at hn
  refine ⟨fun c' m ⟨k, hk, e⟩ => (extend_other fun e' he' h => ?_).symm.trans (ha c' m ⟨k, List.mem_append_right _ hk, e⟩), fun v => ?_⟩
  · cases List.mem_singleton.1 he'
    exact hn.1 (List.mem_map.2 ⟨k, hk, e.1.trans h.symm⟩)
  · refine ⟨_, (params_val v).2, ?_⟩
    rw [← ha c n ⟨⟨c, n, A⟩, by rw [consts_cons, hd]; exact .head _, rfl, rfl⟩]
    rw [extend_get (es := [⟨c, n, g⟩]) (e := ⟨c, n, g⟩) (by simp) (.head _), ite_eq_left (params_val v).1]

theorem means_cons {d : Decl} (hE : Means Q E 𝓘) (hm : Models (d :: E) 𝓘) (hb : ∀ B, d ≠ .induct B) (hq : ∀ o, d ≠ .quot o) :
    Means Q (d :: E) 𝓘 :=
  ⟨hm, fun B hB => (List.mem_cons.1 hB).elim (fun h => (hb B h.symm).elim) (hE.blocks B),
    fun B hB => (List.mem_cons.1 hB).elim (fun h => (hb B h.symm).elim) fun h => (hE.nests B h).cons d,
    fun B hB => (List.mem_cons.1 hB).elim (fun h => (hb B h.symm).elim) (hE.proofs B),
    fun h => (List.mem_cons.1 h).elim (fun h => (hq _ h.symm).elim) hE.quot⟩

/-- Definitions, theorems and opaque constants. -/
theorem holds_value (h : Holds Q E 𝓘) {d : Decl} {c : Name} {n : Nat} {A e : Term} (hd : d.consts = [⟨c, n, A⟩])
    (hl : Loc.{u} (Names E) n 0 e ∧ Loc.{u} (Names E) n 0 A)
    (he : ∀ 𝓘', Means Q E 𝓘' → ∀ v : Nat → Nat, Room (Bd.H c) v → Ev fun M => ∀ ρ : Nat → M.V, Ty (val (𝓘' M) v A ρ) ∧ val (𝓘' M) v e ρ ∈ val (𝓘' M) v A ρ)
    (hq : ∀ q ∈ d.eqns, q = ⟨n, .const c (Level.params n), e⟩) (hp : d.projections = [])
    (hb : ∀ B, d ≠ .induct B) (hd' : ∀ o, d ≠ .quot o)
    (hn : ((Env.consts (d :: E)).map (·.name)).Nodup) :
    Holds Q (d :: E) fun M => extend (𝓘 M) [⟨c, n, fun v => val (𝓘 M) v e base⟩] := by
  have hr : ∀ B, d ≠ .proofProjs B := fun B e => by subst e; cases hd
  have hc : Names (d :: E) c n := ⟨⟨c, n, A⟩, by rw [consts_cons, hd]; exact .head _, rfl, rfl⟩
  refine ⟨locEnv_cons h.1 hn (fun k hk => ?_) (fun q h => ?_) (by rw [hp]; nofun) (fun B e => (hb B e).elim) fun B e => (hr B e).elim, fun 𝓘' ha => ?_⟩
  · rw [hd] at hk; cases List.mem_singleton.1 hk
    exact hl.2.mono names_up (Nat.le_refl _)
  · rw [hq q h]
    refine ⟨⟨?_, Level.params_scoped⟩, hl.1.mono names_up (Nat.le_refl _)⟩
    simpa [Level.params] using hc
  · have h1 := fun M => single_ok hd hn (ha M)
    have hE := h.2 𝓘' fun M => (h1 M).1
    have hv (M : Model.{u}) (v : Nat → Nat) (ρ : Nat → M.V) :
        𝓘' M c ((Level.params n).map (·.eval v)) = val (𝓘' M) v e ρ := by
      obtain ⟨v', hv, e⟩ := (h1 M).2 v
      rw [e]
      exact val_loc (h1 M).1 hv hl.1 fun _ h => absurd h (Nat.not_lt_zero _)
    refine means_cons hE (hE.models.cons (fun k hk v hf => ?_) (fun q h v _ => ?_) hp (fun k hk M us hu => ?_) fun B e => (hr B e).elim) hb hd'
    · rw [hd] at hk; cases List.mem_singleton.1 hk
      refine (he 𝓘' hE v hf).mono fun M hM ρ => ?_
      dsimp only
      rw [hv M v ρ]; exact hM ρ
    · rw [hq q h]
      exact .of_all fun M ρ => hv M v ρ
    · rw [hd] at hk; cases List.mem_singleton.1 hk
      rw [eq_params hu]
      exact hv M _ (fun _ => empty) ▸ val_top (Names.top hE.models M) hl.1 fun _ h => absurd h (Nat.not_lt_zero _)

theorem typed_value (h : Holds Q E 𝓘) {m n : Nat} {A e : Term} (he : HTb Bd.H m E n [] e A) :
    (Loc.{u} (Names E) n 0 e ∧ Loc.{u} (Names E) n 0 A) ∧ ∀ 𝓘', Means Q E 𝓘' → ∀ v : Nat → Nat, Room m v →
      Ev fun M => ∀ ρ : Nat → M.V, Ty (val (𝓘' M) v A ρ) ∧ val (𝓘' M) v e ρ ∈ val (𝓘' M) v A ρ :=
  ⟨hasType_loc h.1 he.toHasType trivial, fun _ hE v hv => (hasType_sound hE.models v hv he).mono fun _ hM ρ => hM ρ sat_nil⟩

/-- An axiom whose type has the element `g` in every interpretation that agrees with this one. -/
theorem holds_axiom (h : Holds Q E 𝓘) {c : Name} {n : Nat} {A : Term} (hb : ∃ l, HTb Bd.H (Bd.H c) E n [] A (.sort l) ∧ Within l (Bd.H c + 1))
    (g : (M : Model.{u}) → (Nat → Nat) → M.V)
    (hg : ∀ 𝓘', Means Q E 𝓘' → ∀ v : Nat → Nat, Room (Bd.H c) v → Ev fun M => ∀ ρ : Nat → M.V, ∀ v', (∀ i, i < n → v' i = v i) →
      g M v' ∈ val (𝓘' M) v A ρ) (ht : ∀ M v, Top (g M v)) (hn : ((Env.consts (.axiom c n A :: E)).map (·.name)).Nodup) :
    Holds Q (.axiom c n A :: E) fun M => extend (𝓘 M) [⟨c, n, g M⟩] := by
  obtain ⟨l, hb, hd⟩ := hb
  have hl := hasType_loc h.1 hb.toHasType trivial
  refine ⟨locEnv_cons h.1 hn (fun k hk => ?_) nofun nofun nofun nofun, fun 𝓘' ha => ?_⟩
  · cases List.mem_singleton.1 hk
    exact hl.1.mono names_up (Nat.le_refl _)
  · have h1 := fun M => single_ok (d := .axiom c n A) rfl hn (ha M)
    have hE := h.2 𝓘' fun M => (h1 M).1
    refine means_cons hE (hE.models.cons (fun k hk v hf => ?_) nofun rfl (fun k hk M us hu => ?_) nofun) nofun nofun <;> cases List.mem_singleton.1 hk
    · refine (((hasType_sound hE.models v hf hb).and (hg 𝓘' hE v hf)).and
        (Ev.height (n := l.eval v) (by have := hf.lvl0 hd; omega))).mono fun M hM ρ => ?_
      obtain ⟨v', hv, e⟩ := (h1 M).2 v
      dsimp only
      rw [e]
      exact ⟨U_Ty hM.2 (hM.1.1 ρ sat_nil).2, hM.1.2 ρ v' hv⟩
    · obtain ⟨v', _, e⟩ := (h1 M).2 fun i => us[i]?.getD 0
      rw [eq_params hu]; exact e ▸ ht M v'

end OwnTheory
