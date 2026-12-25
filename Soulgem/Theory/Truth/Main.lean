module

public import Soulgem.Theory.Truth.Clean
public import Soulgem.Theory.Truth.Words
public import Soulgem.Theory.Typing.Blocks
public import Metalean.SetSemantics.Consistency

@[expose] public section

universe u

namespace Soulgem

open Metalean ZFSet Filter

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place}

theorem Ty.enc_instL (ps ls) (a : Ty) : a.enc.instL ps ls = a.enc := by
  induction a <;> simp_all [enc, Tree.instL, RawLevel.subst]

theorem Tm.enc_instL (ps ls) {Γ : List Ty} {a : Ty} (t : Tm NoWord Γ a) (σ : Nat → Nat) :
    (t.enc σ).instL ps ls = t.enc σ := by
  induction t generalizing σ with
  | un o | bin o => exact nomatch o
  | _ => simp_all [enc, Tree.instL, RawLevel.subst, Ty.enc_instL]

instance {sig : Sig} : Finite (Head ζ sig) := by
  classical
  refine ⟨(List.finRange ζ.length).filterMap fun i => if h : ∃ η : Head ζ sig, η.position = i.val then some h.choose else none,
    fun η => ?_⟩
  have h : ∃ θ : Head ζ sig, θ.position = η.position := ⟨η, rfl⟩
  refine List.mem_filterMap.mpr ⟨⟨η.position, η.position_lt⟩, List.mem_finRange _, ?_⟩
  rw [dite_eq_left h]
  have e := h.choose_spec
  generalize h.choose = θ at e
  cases η; cases θ; simpa using e

theorem eventually_good (hE : EnvWF E) {A : Nat → Prop} (hA : StandardEnv A E) {sig : Sig}
    (η : Head ζ sig) (ls : Fin sig.levels → Level 0) : ∀ᶠ k in atTop, Good E A k η ls := by
  simpa [show (Env.Prefix.refl : E.Prefix E).sigs = .refl from rfl, -eventually_atTop] using
    hE.eventually_good hA .refl η ls

/-- What the proof of `φ` needs of `k` universes. No universe of Lean occurs in it. -/
def Enough (φ : Plain) (k : Nat) : Prop :=
  ∃ (Φ : Table) (B : Blocks Φ) (ζ : Sigs) (E : Env ζ) (pl : Place) (lv : Name → Level 0) (t A : Expr ζ 0 0),
    B.Std ∧ Builds B E pl ∧ (∀ c ∈ φ.tree.names, Φ.Own c) ∧ go (interp B E pl lv) noVal ([]) φ.tree = some A ∧
    Within E (fun _ => False) k .nil t t A ∧
    (∀ η us, Good E (fun _ => False) k (sig := .inductive natSig) η us) ∧
    (∀ η us, Good E (fun _ => False) k (sig := .inductive falseSig) η us) ∧
    ∀ η, Good E (fun _ => False) k (sig := .inductive Eq.sig) η fun _ => .succ .zero

theorem enough_env (hS : B.Std) (hE : Builds B E pl)
    (hcl : Clean Φ pl) (φ : Plain) (ho : ∀ c ∈ φ.tree.names, Φ.Own c) {lv : Name → Level 0}
    {t A : Expr ζ 0 0} (hA : go (interp B E pl lv) noVal ([]) φ.tree = some A)
    (ht : E[.nil] ⊢ t : A) : ∃ k, Enough φ k := by
  classical
  have hst := hE.standard hS hcl
  have : Finite (Fin (Sig.inductive natSig).levels → Level 0) := ⟨[nofun], fun _ => List.mem_singleton.mpr (funext nofun)⟩
  have : Finite (Fin (Sig.inductive falseSig).levels → Level 0) := ⟨[nofun], fun _ => List.mem_singleton.mpr (funext nofun)⟩
  have good {sig : Sig} := eventually_good hE.envWF hst (sig := sig)
  obtain ⟨k, h1, h2, h3, h4⟩ := ((hE.envWF.eventually_within hst ht).and
    ((eventually_all.mpr fun η => eventually_all.mpr fun us => good (sig := .inductive natSig) η us).and
    ((eventually_all.mpr fun η => eventually_all.mpr fun us =>
      good (sig := .inductive falseSig) η us).and
    (eventually_all.mpr fun η => good (sig := .inductive Eq.sig) η fun _ => .succ .zero)))).exists
  exact ⟨k, Φ, B, ζ, E, pl, lv, t, A, hS, hE, ho, hA, h1, h2, h3, h4⟩

theorem Enough.holds {φ : Plain} {k : Nat} (h : Enough φ k) (hc : UniverseChain.{u} k) : φ.Holds := by
  classical
  obtain ⟨Φ, B, ζ, E, pl, lv, t, A, hS, hE, ho, hA, h1, h2, h3, h4⟩ := h
  obtain ⟨_, hk⟩ := hc.exists_universes
  obtain ⟨ε, hε⟩ := hE.envWF.exists_values.{u} fun _ _ _ => ∅
  have typed {sig : Sig} {η : Head ζ sig} {ls} (h : Good E (fun _ => False) k η ls) :=
    Good.typed hE.envWF hε (fun _ _ => False.elim) hk h
  have hm := (h1.sound hE.envWF hε (fun _ _ => False.elim) hk ![] .nil).mem
  have hr := reads hS hE (ε := ε) ⟨fun η us => typed (h2 η us), fun η us => typed (h3 η us),
    fun η => typed (h4 η)⟩ lv (S := φ.tree.names) ho
  exact φ.holds_of_mem hr natRep_injective
    ((Tree.go_only _ _ φ.tree noVal _ fun _ h => h).trans hA) hm

/-- A sentence whose proof needs `n` universes of sets is true. No universe level of Lean occurs in this. -/
def Upto (n : Nat) : Prop := ∀ φ, Enough φ n → φ.Holds

/-- Lean proves `Upto n` from a chain of `n + 1` universes, at any level `u` that has one (`UniverseChain.zero`, `UniverseChain.succ`). -/
theorem Upto.of_chain {n : Nat} (h : UniverseChain.{u} n) : Upto n := fun _ hn => hn.holds h

def EachChain : Prop := ∀ n, Upto n

theorem truth_env (hκ : EachChain) (hS : B.Std) (hE : Builds B E pl)
    (hcl : Clean Φ pl) (φ : Plain) (ho : ∀ c ∈ φ.tree.names, Φ.Own c) {lv : Name → Level 0}
    {t A : Expr ζ 0 0} (hA : go (interp B E pl lv) noVal ([]) φ.tree = some A)
    (ht : E[.nil] ⊢ t : A) : φ.Holds :=
  have ⟨k, hk⟩ := enough_env hS hE hcl φ ho hA ht
  hκ k φ hk

theorem enough_five {φ : Plain} (h : Enough φ 5) : φ.Holds := h.holds (.succ (.succ (.succ (.succ (.succ .zero.{0})))))

theorem Derivable.clean {pf : Name → Option Tree} (h : Derivable B pf) :
    ∃ (ζ : Sigs) (E : Env ζ) (pl : Place), Builds B E pl ∧ Clean Φ pl ∧
      ∀ c, (pl c).isSome ↔ c ∈ Φ.safe ∧ ∀ a, Reaches Φ pf c a → ¬ ExtraAxiom Φ a := by
  classical
  obtain ⟨ζ, E, pl, hD, hpl⟩ :=
    h.2 (Φ.safe.filter fun c => decide (∀ a, Reaches Φ pf c a → ¬ ExtraAxiom Φ a))
      (fun _ h => (List.mem_filter.mp h).1) (by
        intro c hc a ha
        rw [List.mem_filter, decide_eq_true_eq] at hc ⊢
        exact ⟨h.1 c hc.1 a ha, fun b hb => hc.2 b (.head ha hb)⟩)
  simp only [List.mem_filter, decide_eq_true_eq] at hpl
  exact ⟨ζ, E, pl, hD.builds, fun c hc => ((hpl c).mp hc).2 c .refl, hpl⟩

theorem truth_plain (hκ : EachChain) (hB : B.Lawful) (hS : B.Std) {pf : Name → Option Tree}
    (h : Derivable B pf) {c : Name} (hc : c ∈ Φ.safe) {d : RawDecl} {ps : List Name} (φ : Plain)
    (hd : Φ.decl c = some d) (hs : d.statement = some (ps, φ.tree))
    (ho : ∀ a ∈ φ.tree.names, Φ.Own a) (hx : ∀ a, Reaches Φ pf c a → ¬ ExtraAxiom Φ a) :
    φ.Holds := by
  classical
  obtain ⟨ζ, E, pl, hE, hcl, hpl⟩ := h.clean
  have hp : (pl c).isSome := (hpl c).mpr ⟨hc, hx⟩
  let w : World B := ⟨E, pl, hE, .nil, .nil, fun _ => (.zero : Level 0), noVal⟩
  obtain ⟨kind, η, -, h1, -⟩ := w.tr_const hB hd hs (ls := ps.map fun _ => .zero) (by simp) hp
  rw [Plain.tree, Tm.enc_instL] at h1
  have ⟨_, ht⟩ := (hE.envWF.entryWF η).constType (Γ := .nil)
    (rawLevels w.lv (ps.map fun _ => .zero) (by simp))
  exact truth_env hκ hS hE hcl φ ho h1 (.constDF ht)

theorem truth (hκ : EachChain) (hB : B.Lawful) (hS : B.Std) {pf : Name → Option Tree}
    (h : Derivable B pf) {c : Name} (hc : c ∈ Φ.safe) {d : RawDecl} {ps : List Name} (φ : Sentence)
    (hd : Φ.decl c = some d) (hs : d.statement = some (ps, φ.tree))
    (ho : ∀ a ∈ φ.tree.names, Φ.Own a) (hx : ∀ a, Reaches Φ pf c a → ¬ ExtraAxiom Φ a) : φ.Holds :=
  φ.expand_holds ▸ truth_plain hκ hB hS h hc φ.expand hd hs ho hx

/-- A record whose statement is a false sentence reaches an axiom that is not one of Lean's three. -/
theorem false_reaches (hκ : EachChain) (hB : B.Lawful) (hS : B.Std)
    {pf : Name → Option Tree} (h : Derivable B pf) {c : Name} (hc : c ∈ Φ.safe) {d : RawDecl}
    {ps : List Name} {φ : Sentence} (hφ : ¬ φ.Holds) (hd : Φ.decl c = some d)
    (hs : d.statement = some (ps, φ.tree)) (ho : ∀ a ∈ φ.tree.names, Φ.Own a) :
    ∃ a, Reaches Φ pf c a ∧ ExtraAxiom Φ a := by
  by_contra hx
  exact hφ (truth hκ hB hS h hc φ hd hs ho fun a h1 h2 => hx ⟨a, h1, h2⟩)

theorem no_absurd (hκ : EachChain) (hB : B.Lawful) (hS : B.Std)
    {pf : Name → Option Tree} (h : Derivable B pf) {c : Name} (hc : c ∈ Φ.safe) {d : RawDecl}
    {ps : List Name} (hd : Φ.decl c = some d) (hs : d.statement = some (ps, falseTree)) :
    ∃ a, Reaches Φ pf c a ∧ ExtraAxiom Φ a :=
  false_reaches hκ hB hS h hc Sentence.not_absurd hd hs
    (by simp [Sentence.absurd_tree, Tree.names])

theorem consistent_names (hκ : EachChain) (hB : B.Lawful) (hS : B.Std)
    (hg : StandardCopies Φ) {pf : Name → Option Tree} (h : Derivable B pf) {c : Name}
    (hc : c ∈ Φ.safe) {d : RawDecl} {ps : List Name} (hd : Φ.decl c = some d)
    (hs : d.statement = some (ps, falseTree)) :
    ∃ a, Reaches Φ pf c a ∧ IsAxiom Φ a ∧ a ∉ StandardAxioms := by
  obtain ⟨a, h1, h2⟩ := no_absurd hκ hB hS h hc hd hs
  obtain ⟨h3, h4⟩ := (extraAxiom_iff hg a).mp h2
  exact ⟨a, h1, h3, h4⟩

end Soulgem
