module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Truth.StdBlocks

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

structure Params (ps : List Name) (us : List RawLevel) : Prop where
  length : us.length = ps.length
  nodup : ps.Nodup
  each : ∃ pn : Nat → Name, Function.Injective pn ∧ ∀ j (h : j < us.length), LevelEq us[j] (.param (pn j))

theorem Params.lv {ps us} (h : Params ps us) : ∃ lv : Name → Level ps.length,
    ∀ l : RawLevel, l.levelsIn ps → (l.subst ps us).eval lv = l.eval (ownLevel ps) := by
  classical
  obtain ⟨pn, inj, e⟩ := h.each
  refine ⟨fun v => if h : ∃ j : Fin ps.length, pn j = v then .param h.choose else .zero, fun l hl => ?_⟩
  induction l with
  | zero => rfl
  | succ a ih => simp only [RawLevel.subst, RawLevel.eval, ih hl]
  | max a b h1 h2 | imax a b h1 h2 =>
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at hl
    simp only [RawLevel.subst, RawLevel.eval, h1 hl.1, h2 hl.2]
  | param u =>
    simp only [RawLevel.levelsIn, decide_eq_true_eq] at hl
    have h1 := List.idxOf_lt_length_iff.mpr hl
    have h2 : ps.idxOf u < us.length := h.length ▸ h1
    have h3 : ∃ j : Fin ps.length, pn j = pn (ps.idxOf u) := ⟨⟨_, h1⟩, rfl⟩
    have h4 : h3.choose = ⟨ps.idxOf u, h1⟩ := Fin.ext (inj h3.choose_spec)
    rw [RawLevel.subst, List.getD, List.getElem?_eq_getElem h2, Option.getD_some, e _ h2]
    simp only [RawLevel.eval, ownLevel, dite_eq_left h1, dite_eq_left h3, h4]

def World.own {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds B E pl) {ℓ : Nat} (lv : Name → Level ℓ) : World B :=
  ⟨E, pl, hE, .nil, .nil, lv, noVal⟩

variable {ζ : Sigs} {E : Env ζ} {pl : Place} {ps : List Name} {us : List RawLevel}

theorem go_own {ℓ : Nat} {lv lv' : Name → Level ℓ}
    (h : ∀ l : RawLevel, l.levelsIn ps → (l.subst ps us).eval lv = l.eval lv') (t : Tree) :
    ∀ {n} (v : Val ζ ℓ n) (bv), t.levelsIn ps →
      go (interp B E pl lv) v bv (t.instL ps us) = go (interp B E pl lv') v bv t := by
  induction t with
  | atom | bvar | lit => intros; rfl
  | sort l => intro n v bv hl; exact congrArg (fun l => some (Expr.sort l)) (h l hl)
  | const c ls =>
    intro n v bv hl
    have e : (ls.map (·.subst ps us)).map (·.eval lv) = ls.map (·.eval lv') := by
      rw [List.map_map]
      exact List.map_congr_left fun l hl' => h l (List.all_eq_true.mp hl l hl')
    simp only [Tree.instL, go, interp, e]
  | app f a hf ha =>
    intro n v bv hl
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    simp only [Tree.instL, go, hf _ _ hl.1, ha _ _ hl.2]
  | lam A b hf ha | pi A b hf ha =>
    intro n v bv hl
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    simp only [Tree.instL, go, hf _ _ hl.1, ha _ _ hl.2]
  | letE A x b hA hx hb =>
    intro n v bv hl
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    simp only [Tree.instL, go, hA _ _ hl.1.1, hx _ _ hl.1.2, hb _ _ hl.2]
  | proj S i e he =>
    intro n v bv hl
    simp only [Tree.instL, go, he _ _ hl]
    rfl

theorem own_tr (hE : Builds B E pl) {lv : Name → Level ps.length}
    (h : ∀ l : RawLevel, l.levelsIn ps → (l.subst ps us).eval lv = l.eval (ownLevel ps)) (hn : ps.Nodup) {t : Tree}
    (ht : t.levelsIn ps) : (World.own hE lv).tr (t.instL ps us) = trClosed B E pl ps t := by
  rw [trClosed, ite_eq_left ⟨ht, hn⟩]; exact go_own h t _ _ ht

structure RecPlain (ps : List Name) (t : Tree) : Prop where
  atoms : t.atoms = ∅
  levels : t.levelsIn ps = true

theorem RecPlain.sat {t : Tree} (h : RecPlain ps t) (hE : Builds B E pl) {ℓ} {lv : Name → Level ℓ}
    (hn : ∀ a ∈ t.consts Φ, (pl a).isSome) : (World.own hE lv).Sat (t.instL ps us) :=
  ⟨by rw [Tree.consts_instL Φ _ _ _ h.atoms]; exact hn, by simp [Tree.atoms_instL _ _ _ h.atoms]⟩

def TypeFact (B : Blocks Φ) (ps : List Name) (us : List RawLevel) (Z : RawLevel → Prop) (A : Tree) : Prop :=
  ∀ w : World B, w.Sat (A.instL ps us) → ∃ l, Z l ∧ w.HasType (A.instL ps us) (.sort l)

def ValueFact (B : Blocks Φ) (ps : List Name) (us : List RawLevel) (A p : Tree) : Prop :=
  ∀ w : World B, w.Sat (p.instL ps us) → w.Sat (A.instL ps us) → w.IsType (A.instL ps us) →
    w.HasType (p.instL ps us) (A.instL ps us)

theorem own_type (hE : Builds B E pl) {A : Tree} (h : Params ps us) (hA : RecPlain ps A) {Z}
    (h1 : TypeFact B ps us Z A) (hn : ∀ a ∈ A.consts Φ, (pl a).isSome) :
    ∃ A' l, ∃ lv : Name → Level ps.length, Z l ∧ trClosed B E pl ps A = some A' ∧ E[.nil] ⊢ A' : .sort (l.eval lv) := by
  obtain ⟨lv, e⟩ := h.lv
  obtain ⟨l, hz, A', S, e1, e2, h3⟩ := h1 (.own hE lv) (hA.sat hE hn)
  simp only [World.tr, go, Option.some.injEq] at e2
  subst e2
  exact ⟨A', l, lv, hz, (own_tr hE e h.nodup hA.levels).symm.trans e1, h3⟩

theorem own_value (hE : Builds B E pl) {A p : Tree} {A'} (h : Params ps us) (hA : RecPlain ps A) (hp : RecPlain ps p)
    (h2 : ValueFact B ps us A p) (hn : ∀ a ∈ A.consts Φ, (pl a).isSome) (hm : ∀ a ∈ p.consts Φ, (pl a).isSome)
    (e1 : trClosed B E pl ps A = some A') (hT : E[.nil] ⊢ A' typ) :
    ∃ p', trClosed B E pl ps p = some p' ∧ E[.nil] ⊢ p' : A' := by
  obtain ⟨lv, e⟩ := h.lv
  have e2 := (own_tr hE e h.nodup hA.levels).trans e1
  obtain ⟨p', A'', e3, e4, h3⟩ := h2 (.own hE lv) (hp.sat hE hm) (hA.sat hE hn) ⟨A', e2, hT⟩
  cases e2.symm.trans e4
  exact ⟨p', (own_tr hE e h.nodup hp.levels).symm.trans e3, h3⟩

section
variable {c : Name} {A p : Tree} {Z : RawLevel → Prop} (h : Params ps us) (hA : RecPlain ps A)
  (h1 : TypeFact B ps us Z A)
include h hA h1

theorem axiom_checked (hd : Φ.decl c = some (.axiom ps A)) : Checked B c none := by
  intro ζ E pl hE _ hn
  obtain ⟨A', l, lv, -, e1, hT⟩ := own_type hE h hA h1 fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, Option.map_some], .axiom ⟨_, hT⟩, trivial⟩

variable (hp : RecPlain ps p) (h2 : ValueFact B ps us A p)
include hp h2

theorem def_checked (hd : Φ.decl c = some (.def ps A p)) : Checked B c none := by
  intro ζ E pl hE _ hn
  have nA : ∀ a ∈ A.consts Φ, (pl a).isSome := fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  obtain ⟨A', l, lv, -, e1, hT⟩ := own_type hE h hA h1 nA
  obtain ⟨p', e2, hv⟩ := own_value hE h hA hp h2 nA
    (fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])) e1 ⟨_, hT⟩
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, e2, Option.bind_some, Option.map_some], .def ⟨_, hT⟩ hv, trivial⟩

theorem opaque_checked (hd : Φ.decl c = some (.opaque ps A)) : Checked B c (some p) := by
  intro ζ E pl hE _ hn
  have nA : ∀ a ∈ A.consts Φ, (pl a).isSome := fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  obtain ⟨A', l, lv, -, e1, hT⟩ := own_type hE h hA h1 nA
  obtain ⟨p', e2, hv⟩ := own_value hE h hA hp h2 nA (fun a ha => hn a (by simp [ext, hd, ha])) e1 ⟨_, hT⟩
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, Option.map_some], .opaque hv ⟨_, hT⟩, p', A', e2, e1, hv, by simp⟩

theorem thm_checked (hd : Φ.decl c = some (.thm ps A))
    (h3 : ∀ l, Z l → ∀ {ℓ : Nat} (lv : Name → Level ℓ), l.eval lv = .zero) : Checked B c (some p) := by
  intro ζ E pl hE _ hn
  have nA : ∀ a ∈ A.consts Φ, (pl a).isSome := fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  obtain ⟨A', l, lv, hz, e1, hT⟩ := own_type hE h hA h1 nA
  obtain ⟨p', e2, hv⟩ := own_value hE h hA hp h2 nA (fun a ha => hn a (by simp [ext, hd, ha])) e1 ⟨_, hT⟩
  rw [h3 l hz] at hT
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, Option.map_some], .opaque hv ⟨_, hT⟩, p', A', e2, e1, hv, by simpa using hT⟩

end

theorem quot_checked {q : Name} (std : B.Std) (hd : Φ.decl q = some .quot)
    (he : Φ.decl `Eq = some (.block (eqRaw Φ.version))) : Checked B q none := by
  intro ζ E pl hE _ hn
  have hh : Φ.home `Eq = `Eq := Φ.home_of_declares he (by simp [RawDecl.declares, RawBlock.names, eqRaw])
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hn (Φ.home `Eq) (by simp [ext, hd, RawDecl.consts]))
  obtain ⟨ζ₀, E₀, pl₀, pre, d, sig, e, η, h1, h2, h3, h4, -⟩ := hE.get hi
  rw [hh, he] at h1; cases h1
  simp only [trEntry] at h2
  split at h2
  · obtain ⟨r, hr, e1⟩ := Option.map_eq_some_iff.mp h2
    obtain rfl := std.eqBlock _ _ _ _ hr
    cases e1
    refine ⟨_, _, _, hd, ?_, .quot (η := η) (legacy := Φ.version.legacy) ?_, trivial⟩
    · simp [trEntry, eqEntry, hi, h3]
    · rw [h4]; exact Eq.block_map _
  · cases h2

end Soulgem
