module

public import Soulgem.Theory.Gate.Sound
public import Soulgem.Whole.Accepts
public import Soulgem.Theory.Gate.Derived

/-! Each accepted file has a number of universes that suffices; `Upto n` is a theorem. -/

@[expose] public section

universe u

namespace Soulgem

open Metalean Filter

theorem UniverseChain.mono {m n : Nat} (hm : m ≤ n) : UniverseChain.{u} n → UniverseChain.{u} m :=
  fun ⟨U, h1, h2, h3⟩ => ⟨U, h1, h2, fun i hi => h3 i (Nat.lt_of_lt_of_le hi hm)⟩

set_option maxUniverseOffset 10000

theorem chain_10 {n : Nat} (h : UniverseChain.{u} n) : UniverseChain.{u + 10} (n + 10) :=
  .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ h)))))))))
theorem chain_100 {n : Nat} (h : UniverseChain.{u} n) : UniverseChain.{u + 100} (n + 100) :=
  chain_10 (chain_10 (chain_10 (chain_10 (chain_10 (chain_10 (chain_10 (chain_10 (chain_10 (chain_10 h)))))))))
theorem chain_1000 {n : Nat} (h : UniverseChain.{u} n) : UniverseChain.{u + 1000} (n + 1000) :=
  chain_100 (chain_100 (chain_100 (chain_100 (chain_100 (chain_100 (chain_100 (chain_100 (chain_100 (chain_100 h)))))))))
theorem chain_10000 {n : Nat} (h : UniverseChain.{u} n) : UniverseChain.{u + 10000} (n + 10000) :=
  chain_1000 (chain_1000 (chain_1000 (chain_1000 (chain_1000 (chain_1000 (chain_1000 (chain_1000 (chain_1000 (chain_1000 h)))))))))

theorem upto {n : Nat} (h : n ≤ 10000) : Upto n :=
  .of_chain (UniverseChain.mono (Nat.le_trans h (Nat.le_add_left 10000 0)) (chain_10000 .zero.{0}))

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place} {f : File}

def File.Takes (f : File) (n : Nat) : Prop :=
  ∀ d ∈ f.decls, ∀ t φ, d.Proves t (Plain.tree φ) → (∀ c ∈ φ.tree.uses, f.Usual c) → ¬ f.Unproved t → Enough φ n

theorem File.Takes.sound {n : Nat} (h : f.Takes n) (hn : Upto n) : f.Sound :=
  fun d hd t φ hp hu hx => hn φ (h d hd t φ hp hu hx)

theorem Enough.congr {φ ψ : Plain} {n : Nat} (e : φ.tree = ψ.tree) (h : Enough φ n) : Enough ψ n := by
  unfold Enough at h ⊢; rwa [← e]

theorem enough_eventually (hS : B.Std) (hE : Builds B E pl)
    (hcl : Clean Φ pl) (φ : Plain) (ho : ∀ c ∈ φ.tree.names, Φ.Own c) {lv : Name → Level 0}
    {t A : Expr ζ 0 0} (hA : go (interp B E pl lv) noVal ([]) φ.tree = some A)
    (ht : E[.nil] ⊢ t : A) : ∀ᶠ k in atTop, Enough φ k := by
  classical
  have hst := hE.standard hS hcl
  have : Finite (Fin (Sig.inductive natSig).levels → Level 0) := ⟨[nofun], fun _ => List.mem_singleton.mpr (funext nofun)⟩
  have : Finite (Fin (Sig.inductive falseSig).levels → Level 0) := ⟨[nofun], fun _ => List.mem_singleton.mpr (funext nofun)⟩
  have good {sig : Sig} := eventually_good hE.envWF hst (sig := sig)
  exact ((hE.envWF.eventually_within hst ht).and
    ((eventually_all.mpr fun η => eventually_all.mpr fun us => good (sig := .inductive natSig) η us).and
    ((eventually_all.mpr fun η => eventually_all.mpr fun us =>
      good (sig := .inductive falseSig) η us).and
    (eventually_all.mpr fun η => good (sig := .inductive Eq.sig) η fun _ => .succ .zero)))).mono
    fun k ⟨h1, h2, h3, h4⟩ => ⟨Φ, B, ζ, E, pl, lv, t, A, hS, hE, ho, hA, h1, h2, h3, h4⟩

theorem enough_plain (hB : B.Lawful) (hS : B.Std) {pf : Name → Option Tree}
    (h : Derivable B pf) {c : Name} (hc : c ∈ Φ.safe) {d : RawDecl} {ps : List Name} (φ : Plain)
    (hd : Φ.decl c = some d) (hs : d.statement = some (ps, φ.tree))
    (ho : ∀ a ∈ φ.tree.names, Φ.Own a) (hx : ∀ a, Reaches Φ pf c a → ¬ ExtraAxiom Φ a) :
    ∀ᶠ k in atTop, Enough φ k := by
  classical
  obtain ⟨ζ, E, pl, hE, hcl, hpl⟩ := h.clean
  have hp : (pl c).isSome := (hpl c).mpr ⟨hc, hx⟩
  let w : World B := ⟨E, pl, hE, .nil, .nil, fun _ => (.zero : Level 0), noVal⟩
  obtain ⟨kind, η, -, h1, -⟩ := w.tr_const hB hd hs (ls := ps.map fun _ => .zero) (by simp) hp
  rw [Plain.tree, Tm.enc_instL] at h1
  have ⟨_, ht⟩ := (hE.envWF.entryWF η).constType (Γ := .nil)
    (rawLevels w.lv (ps.map fun _ => .zero) (by simp))
  exact enough_eventually hS hE hcl φ ho h1 (.constDF ht)

theorem Admissible.enough (h : Admissible f) {d : Decl} (hd : d ∈ f.decls) {t : Name} {φ : Plain} (hp : d.Proves t φ.tree)
    (hu : ∀ c ∈ φ.tree.uses, f.Usual c) (hn : ¬ f.Unproved t) : ∀ᶠ k in atTop, Enough φ k := by
  have hx : ∀ a, f.Needs t a → f.IsAxiom a → a ∈ File.standardAxioms := fun a h1 h2 =>
    Classical.byContradiction fun h3 => hn (.inr ⟨a, h1, h2, fun h4 => h3 h4.1⟩)
  obtain ⟨Φ, hP, hD⟩ := id h
  obtain ⟨c, r, p, hc, rfl, hφ⟩ := Decl.Proves.safe hd hp
  obtain ⟨h1, h2, h3⟩ := hP.statement hc
  have own : ∀ a ∈ φ.tree.names, Φ.Own a := fun a ha => by
    have h4 : Φ.home a ∈ c.type.consts Φ := hφ ▸ Tree.names_consts ha
    have h5 : Φ.home a ∈ r.consts Φ := by
      cases r <;> simp_all [RawDecl.statement, RawDecl.consts]
    obtain ⟨x, hx1, hx2⟩ := hP.declared hD.derivable h2 (.inl h5)
    exact hP.own_of_usual (hu a (Tree.names_uses ha)) hx1 hx2
  refine enough_plain hD.laws.lawful hD.laws.std hD.derivable h1 φ h2 (hφ ▸ h3) own fun a hr hex => ?_
  obtain ⟨⟨ps, A, hd'⟩, h5⟩ := (extraAxiom_iff (hP.standardCopies hD.derivable) a).mp hex
  have ha := hP.of_axiom hd'
  have hs : a ∈ File.standardAxioms := by
    refine hx _ ?_ ⟨⟨a, ps, A⟩, false, ha, rfl⟩
    rcases hP.needs_of_reaches (Φ.home_eq h2 h3) hr with ⟨n, hn, hh⟩ | ⟨he, h4⟩
    · have := hP.mem_declares hd' hh
      simp only [RawDecl.declares, List.mem_singleton] at this
      exact this ▸ hn
    · rw [← he, hd'] at h4
      simp [Table.fixed, fixedRecord, he] at h4
  exact h5 (by simpa [StandardAxioms, File.standardAxioms] using hs)

theorem Decl.Proves.tree_eq {d : Decl} {t t' : Name} {A A' : Tree} (h : d.Proves t A) (h' : d.Proves t' A') : t = t' ∧ A = A' := by
  unfold Decl.Proves at h h'
  split at h <;> simp_all

theorem Admissible.needs (h : Admissible f) : ∃ n, f.Takes n := by
  classical
  have one : ∀ d ∈ f.decls, ∃ n, ∀ k, n ≤ k → ∀ t φ, d.Proves t (Plain.tree φ) → (∀ c ∈ φ.tree.uses, f.Usual c) →
      ¬ f.Unproved t → Enough φ k := fun d hd => by
    by_cases hx : ∃ t φ, d.Proves t (Plain.tree φ) ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ ¬ f.Unproved t
    · obtain ⟨t, φ, h1, h2, h3⟩ := hx
      obtain ⟨n, hn⟩ := eventually_atTop.mp (h.enough hd h1 h2 h3)
      exact ⟨n, fun k hk t' φ' h1' _ _ => (hn k hk).congr (h1.tree_eq h1').2⟩
    · exact ⟨0, fun k _ t φ h1 h2 h3 => (hx ⟨t, φ, h1, h2, h3⟩).elim⟩
  suffices H : ∀ l : List Decl, (∀ d ∈ l, d ∈ f.decls) → ∃ n, ∀ d ∈ l, ∀ k, n ≤ k → ∀ t φ, d.Proves t (Plain.tree φ) →
      (∀ c ∈ φ.tree.uses, f.Usual c) → ¬ f.Unproved t → Enough φ k from
    have ⟨n, hn⟩ := H f.decls fun _ h => h
    ⟨n, fun d hd => hn d hd n (Nat.le_refl n)⟩
  intro l
  induction l with
  | nil => exact fun _ => ⟨0, nofun⟩
  | cons d l ih =>
    intro hl
    obtain ⟨n, hn⟩ := one d (hl d (.head _))
    obtain ⟨m, hm⟩ := ih fun d hd => hl d (.tail _ hd)
    refine ⟨max n m, fun e he k hk => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hn k (Nat.le_trans (Nat.le_max_left ..) hk)
    · exact hm e he k (Nat.le_trans (Nat.le_max_right ..) hk)

theorem Output.Runs.each {R : Run → Prop} (h : Output.Runs Admissible R) {x : Run} (hx : R x) :
    ∃ n, (∀ b f, x.input = some b → Denotes b f → Admissible f → f.Takes n) ∧ (Upto n → Claim (· = x) File.Derived) := by
  classical
  have ⟨n, hn⟩ : ∃ n, ∀ b f, x.input = some b → Denotes b f → Admissible f → f.Takes n := by
    by_cases hf : ∃ b f, x.input = some b ∧ Denotes b f ∧ Admissible f
    · obtain ⟨b, f, h1, h2, h3⟩ := hf
      obtain ⟨n, hn⟩ := h3.needs
      refine ⟨n, fun b' f' h1' h2' _ => ?_⟩
      cases Option.some.inj (h1.symm.trans h1')
      cases denotes_unique h2 h2'
      exact hn
    · exact ⟨0, fun b f h1 h2 h3 => (hf ⟨b, f, h1, h2, h3⟩).elim⟩
  refine ⟨n, hn, fun hu => Output.claim (Typed := fun f => Admissible f ∧ f.Takes n)
    (fun f hf => ⟨hf.1.derived, hf.2.sound hu⟩) ?_⟩
  rintro y rfl
  obtain ⟨r, h1, h2⟩ := h y hx
  refine ⟨r, ?_, h2⟩
  cases r with
  | other => exact h1
  | accept k ls =>
    obtain ⟨b, f, h3, h4, h5, h6, h7⟩ := h1
    exact ⟨b, f, h3, h4, h5, ⟨h6, hn b f h3 h5 h6⟩, h7⟩

end Soulgem
