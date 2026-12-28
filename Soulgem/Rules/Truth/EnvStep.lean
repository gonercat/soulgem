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
open Inj TE

universe u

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
  ∀ 𝓘' : Itps.{u}, (∀ M, AgreeOn (Names E) (𝓘 M) (𝓘' M)) → Means Q E 𝓘'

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

theorem holds_block {B : Block} (h : Holds Q E 𝓘) {t : Nat} {Con : TyD → Prop} (hb : Blk Bd.base E B t Con) :
    Holds Q (.induct B :: E) fun M => withBlock (𝓘 M) B := fun 𝓘' ha => by
  have h1 := fun M => withBlock_ok hb (𝓘 M) (ha M)
  have hE := h 𝓘' fun M => (h1 M).2
  have hI := fun M => (h1 M).1
  obtain ⟨h2, h3⟩ := blockAt hb hE.blocks hE.nests hE.models hI
  obtain ⟨O, hF⟩ := exists_frame.{u} hb
  refine ⟨blockModels hb.ok hI h2 (fun c hc => Nat.le_of_eq (congrArg (· + 2) (hb.lvl.2 c hc).symm)) hE.models h3, fun B' hB' => ?_, fun B' hB' => ?_, fun B' hB' => ?_, fun {_} hq => ?_⟩
  · grind [Means.blocks]
  · cases hB' with
    | head => exact ⟨[], E, O, rfl, hF⟩
    | tail _ hB' => exact (hE.nests B' hB').cons _
  · cases hB' with
    | head => exact block_proofs hI h2
    | tail _ hB' => exact hE.proofs B' hB'
  · cases hq with
    | tail _ hq => exact hE.quot hq

/-- The projections of a block to proofs hold since the block was added. -/
theorem holds_proofs {B : Block} (h : Holds Q E 𝓘) (hB : .induct B ∈ E) : Holds Q (.proofProjs B :: E) 𝓘 := fun 𝓘' ha =>
    have hE := h 𝓘' ha
    ⟨hE.models.cons nofun nofun rfl nofun fun _ e => by cases e; exact hE.proofs B hB, fun B' hB' => hE.blocks B' ((List.mem_cons.1 hB').resolve_left nofun),
      fun B' hB' => (hE.nests B' ((List.mem_cons.1 hB').resolve_left nofun)).cons _, fun B' hB' => hE.proofs B' ((List.mem_cons.1 hB').resolve_left nofun),
      fun h => hE.quot ((List.mem_cons.1 h).resolve_left nofun)⟩

omit [Bd] in
/-- A declaration of one constant. -/
theorem single_ok {M : Model.{u}} {d : Decl} {c : Name} {n : Nat} {A : Term} (hd : d.consts = [⟨c, n, A⟩])
    (hn : ((Env.consts (d :: E)).map (·.name)).Nodup) {I I' : Itp M} {g : (Nat → Nat) → M.V}
    (ha : AgreeOn (Names (d :: E)) (extend I [⟨c, n, g⟩]) I') : AgreeOn (Names E) I I' ∧ ∀ v : Nat → Nat,
      ∃ v', (∀ i, i < n → v' i = v i) ∧ I' c ((Level.params n).map (·.eval v)) = g v' := by
  rw [consts_cons, hd, List.singleton_append, List.map_cons, List.nodup_cons] at hn
  refine ⟨fun c' m ⟨k, hk, e⟩ => (extend_other fun e' he' h => ?_).symm.trans (ha c' m ⟨k, List.mem_append_right _ hk, e⟩), fun v => ?_⟩
  · grind
  · refine ⟨_, (params_val v).2, ?_⟩
    rw [← ha c n ⟨⟨c, n, A⟩, by rw [consts_cons, hd]; exact .head _, rfl, rfl⟩]
    rw [extend_get (es := [⟨c, n, g⟩]) (e := ⟨c, n, g⟩) (by simp) (.head _), ite_eq_left (params_val v).1]

theorem means_cons {d : Decl} (hE : Means Q E 𝓘) (hm : Models (d :: E) 𝓘) (hb : ∀ B, d ≠ .induct B) (hq : ∀ o, d ≠ .quot o) :
    Means Q (d :: E) 𝓘 :=
  ⟨hm, fun B hB => (List.mem_cons.1 hB).elim (fun h => (hb B h.symm).elim) (hE.blocks B),
    fun B hB => (List.mem_cons.1 hB).elim (fun h => (hb B h.symm).elim) fun h => (hE.nests B h).cons d,
    fun B hB => (List.mem_cons.1 hB).elim (fun h => (hb B h.symm).elim) (hE.proofs B),
    fun h => (List.mem_cons.1 h).elim (fun h => (hq _ h.symm).elim) hE.quot⟩

variable (h : Holds Q E 𝓘) (hT : TypedEnv Bd.base E) (hK : Keys Bd.base E)
include h hT hK

/-- Definitions, theorems and opaque constants. -/
theorem holds_value {d : Decl} {c : Name} {n : Nat} {A e : Term} (hd : d.consts = [⟨c, n, A⟩]) (he : J (bdS (Bd.H c) E) n [] e e A)
    (hq : ∀ q ∈ d.eqns, q = ⟨n, .const c (Level.params n), e⟩) (hp : d.projections = [])
    (hb : ∀ B, d ≠ .induct B) (hd' : ∀ o, d ≠ .quot o)
    (hn : ((Env.consts (d :: E)).map (·.name)).Nodup) :
    Holds Q (d :: E) fun M => extend (𝓘 M) [⟨c, n, fun v => val (𝓘 M) v e base⟩] := fun 𝓘' ha => by
  have hr : ∀ B, d ≠ .proofProjs B := fun B e => by subst e; cases hd
  have hl := (loc_typed.{u} (C := Names E) (fun c h => ⟨c, h, rfl, rfl⟩) (hT.at _).closed he).1
  have h1 := fun M => single_ok hd hn (ha M)
  have hE := h 𝓘' fun M => (h1 M).1
  have hv (M : Model.{u}) (v : Nat → Nat) (ρ : Nat → M.V) :
      𝓘' M c ((Level.params n).map (·.eval v)) = val (𝓘' M) v e ρ := by
    obtain ⟨v', hv, e⟩ := (h1 M).2 v
    rw [e]
    exact val_loc (h1 M).1 hv hl fun _ h => absurd h (Nat.not_lt_zero _)
  refine means_cons hE (hE.models.cons (fun k hk v hf => ?_) (fun q h v _ => ?_) hp (fun k hk M us hu => ?_) fun B e => (hr B e).elim) hb hd'
  · rw [hd] at hk; cases List.mem_singleton.1 hk
    refine (sound hE.models v hf hK he).mono fun M hM ρ => ?_
    dsimp only
    rw [hv M v ρ]; exact ⟨(hM ρ sat_nil).1, (hM ρ sat_nil).2.1⟩
  · rw [hq q h]
    exact .of_all fun M ρ => hv M v ρ
  · rw [hd] at hk; cases List.mem_singleton.1 hk
    rw [eq_params hu]
    exact hv M _ (fun _ => empty) ▸ val_top (Names.top hE.models M) hl fun _ h => absurd h (Nat.not_lt_zero _)

/-- An axiom whose type has the element `g` in every interpretation that agrees with this one. -/
theorem holds_axiom {c : Name} {n : Nat} {A : Term} (hA : ConstTyped (bdS 0 E) ⟨c, n, A⟩) (g : (M : Model.{u}) → (Nat → Nat) → M.V)
    (hg : ∀ 𝓘', Means Q E 𝓘' → ∀ v : Nat → Nat, Room (Bd.H c) v → Ev fun M => ∀ ρ : Nat → M.V, ∀ v', (∀ i, i < n → v' i = v i) →
      g M v' ∈ val (𝓘' M) v A ρ) (ht : ∀ M v, Top (g M v)) (hn : ((Env.consts (.axiom c n A :: E)).map (·.name)).Nodup) :
    Holds Q (.axiom c n A :: E) fun M => extend (𝓘 M) [⟨c, n, g M⟩] := fun 𝓘' ha => by
  obtain ⟨l, hA⟩ := hA
  have h1 := fun M => single_ok (d := .axiom c n A) rfl hn (ha M)
  have hE := h 𝓘' fun M => (h1 M).1
  refine means_cons hE (hE.models.cons (fun k hk v hf => ?_) nofun rfl (fun k hk M us hu => ?_) nofun) nofun nofun <;> cases List.mem_singleton.1 hk
  · refine ((sound_type hE.models v hf hK hA).and (hg 𝓘' hE v hf)).mono fun M hM ρ => ?_
    obtain ⟨v', hv, e⟩ := (h1 M).2 v
    dsimp only
    rw [e]
    exact ⟨hM.1 ρ sat_nil, hM.2 ρ v' hv⟩
  · obtain ⟨v', _, e⟩ := (h1 M).2 fun i => us[i]?.getD 0
    rw [eq_params hu]; exact e ▸ ht M v'

end OwnTheory
