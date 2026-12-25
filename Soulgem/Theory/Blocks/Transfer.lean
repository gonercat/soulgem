module

public import Soulgem.Theory.Blocks.Fill
public import Soulgem.Theory.Blocks.Reads

/-! A term of a record read before its block is there, and the same term afterwards at parameters and levels. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₁ ζ₂ : Sigs} {ℓ₁ ℓ₂ n m : Nat}

theorem interp_transport {B : Blocks Φ} (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) {ps : List Name} {ls : List RawLevel}
    {lv₁ : Name → Level ℓ₁} {lv₂ : Name → Level ℓ₂} {s : Param ℓ₁ → Level ℓ₂}
    (hs : ∀ l : RawLevel, l.levelsIn ps → (l.subst ps ls).eval lv₂ = (l.eval lv₁){s}) :
    Transport pre.sigs ps ls s (interp B E₁ pl₁ lv₁) (interp B E₂ pl₂ lv₂) := by
  refine ⟨hs, fun c us e h => trConst_transport hB pre hp _ c us e h, fun l e h => ?_, canProj_mono hp⟩
  simp only [interp, Option.map_eq_some_iff] at h ⊢
  obtain ⟨e', h1, rfl⟩ := h
  refine ⟨_, trLit_mono hB pre hp l e' h1, ?_⟩
  rw [Expr.map_instL, Expr.instL_instL]
  congr 1
  funext p
  exact p.elim0

def levelsOf (lv : Name → Level ℓ₂) (ls : List RawLevel) (ℓ : Nat) : Param ℓ → Level ℓ₂ :=
  fun i => ((ls[i.val]?).getD .zero).eval lv

theorem eval_levelAt {ps : List Name} {ls : List RawLevel} (hl : ls.length = ps.length) (h : ps.length = ℓ₁)
    (lv : Name → Level ℓ₂) (l : RawLevel) (hi : l.levelsIn ps) :
    (l.subst ps ls).eval lv = (l.eval (levelAt ps : Name → Level ℓ₁)){levelsOf lv ls ℓ₁} := by
  subst h
  have e : (levelsOf lv ls ps.length) = rawLevels lv ls hl := by
    funext i
    have : i.val < ls.length := by have := i.isLt; omega
    simp [levelsOf, rawLevels, this]
  rw [e]
  exact eval_subst hl lv l hi

theorem map_param_subst {ps : List Name} (hn : ps.Nodup) {ls : List RawLevel} (hl : ls.length = ps.length) :
    (ps.map RawLevel.param).map (·.subst ps ls) = ls := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have hi : i < ps.length := by simpa using h1
  simp [RawLevel.subst, List.Nodup.idxOf_getElem hn, h2]

theorem fill_apps (ps : List Name) (ls : List RawLevel) (f : Nat × Tree → Option Tree) (σ : List Tree) (k : Nat)
    (g : Tree) (as : List Tree) : (g.apps as).fill ps ls f σ k = (g.fill ps ls f σ k).apps (as.map (·.fill ps ls f σ k)) := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih => exact ih (.app g a)

theorem fill_ownApp {S : Name} {ps : List Name} (hn : ps.Nodup) {ls : List RawLevel} (hl : ls.length = ps.length)
    {f : Nat × Tree → Option Tree} {Ds : List Tree} (k : Nat) :
    (Tree.ownApp S ps Ds.length (k + Ds.length)).fill ps ls f Ds.reverse k = (Tree.const S ls).apps Ds := by
  unfold Tree.ownApp
  rw [fill_apps, Tree.fill, map_param_subst hn hl]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < Ds.length := h2
  have h3 : ¬ k + Ds.length - 1 - i < k := by omega
  have h4 : k + Ds.length - 1 - i - k = Ds.length - 1 - i := by omega
  have h5 : Ds.length - 1 - (Ds.length - 1 - i) = i := by omega
  simp [Tree.fill, h3, h4, h5, show Ds.length - 1 - i < Ds.length by omega]

theorem fill_own {Ss ps : List Name} (hn : ps.Nodup) {ls : List RawLevel} (hl : ls.length = ps.length) {Ds : List Tree}
    {f g : Nat × Tree → Option Tree}
    (hf : ∀ i, f (i, .sort .zero) = some ((Tree.const (Ss.getD i .anonymous) ls).apps Ds)) (t : Tree) (ht : t.atoms = ∅)
    (k : Nat) : (t.own Ss ps Ds.length (k + Ds.length)).fill ps ls f Ds.reverse k = t.fill ps ls g Ds.reverse k := by
  have hit {i : Nat} {t : Tree} {k : Nat} (h : (List.range Ss.length).find? (fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous)
      ps Ds.length (k + Ds.length))) = some i) :
      (Tree.atom i (.sort .zero)).fill ps ls f Ds.reverse k = t.fill ps ls g Ds.reverse k := by
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [this, fill_ownApp hn hl, Tree.fill, hf]; rfl
  induction t generalizing k with
  | atom j A => simp [Tree.atoms] at ht
  | bvar i | sort l | const c us | lit l =>
    unfold Tree.own
    split
    · exact hit (by assumption)
    · rfl
  | app a b iha ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · simp only [Tree.fill, iha ht.1, ihb ht.2]
  | lam A b iha ihb | pi A b iha ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · have := ihb ht.2 (k + 1)
      rw [Nat.add_right_comm] at this
      simp only [Tree.fill, iha ht.1, this]
  | letE A v b iha ihv ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · have := ihb ht.2 (k + 1)
      rw [Nat.add_right_comm] at this
      simp only [Tree.fill, iha ht.1.1, ihv ht.1.2, this]
  | proj S i e ih =>
    simp only [Tree.atoms] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · simp only [Tree.fill, ih ht]

theorem own_atoms {Ss ps : List Name} {np : Nat} (t : Tree) (ht : t.atoms = ∅) (d : Nat) :
    ∀ x ∈ (t.own Ss ps np d).atoms, x.1 < Ss.length ∧ x.2 = .sort .zero := by
  have hit {i : Nat} {p : Nat → Bool} (h : (List.range Ss.length).find? p = some i) :
      ∀ x ∈ (Tree.atom i (.sort .zero)).atoms, x.1 < Ss.length ∧ x.2 = .sort .zero := by
    intro x hx
    simp only [Tree.atoms, Set.union_empty, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), rfl⟩
  induction t generalizing d with
  | atom j A => simp [Tree.atoms] at ht
  | bvar i | sort l | const c us | lit l =>
    unfold Tree.own
    split
    · exact hit (by assumption)
    · simp [Tree.atoms]
  | app a b iha ihb | lam a b iha ihb | pi a b iha ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · rintro x (hx | hx)
      · exact iha ht.1 _ x hx
      · exact ihb ht.2 _ x hx
  | letE A v b iha ihv ihb =>
    simp only [Tree.atoms, Set.union_empty_iff] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · rintro x ((hx | hx) | hx)
      · exact iha ht.1.1 _ x hx
      · exact ihv ht.1.2 _ x hx
      · exact ihb ht.2 _ x hx
  | proj S i e ih =>
    simp only [Tree.atoms] at ht
    unfold Tree.own
    split
    · exact hit (by assumption)
    · exact ih ht _

theorem go_opened {B : Blocks Φ} (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {pl₁ pl₂ : Place}
    (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) {Ss ps : List Name} {ls : List RawLevel} (hl : ls.length = ps.length)
    (hn : ps.Nodup) (h : ps.length = ℓ₁) {np : Nat} {lv : Name → Level ℓ₂} {v : Val ζ₂ ℓ₂ m} {r : Tree} (hr : r.atoms = ∅)
    {e : Expr ζ₁ ℓ₁ (np + Ss.length)} (hi : (r.own Ss ps np np).levelsIn ps)
    (hg : go (interp B E₁ pl₁ (levelAt ps)) (ownVal np Ss.length) (paramVars np Ss.length) (r.own Ss ps np np) = some e)
    {Ds : List Tree} {p : Subst ζ₂ ℓ₂ np m}
    (hD : List.Forall₂ (fun t e => go (interp B E₂ pl₂ lv) v ([]) t = some e) Ds (List.ofFn p)) {S : Subst ζ₂ ℓ₂ Ss.length m}
    (hS : ∀ i : Fin Ss.length, go (interp B E₂ pl₂ lv) v ([]) ((Tree.const Ss[i] ls).apps Ds) = some (S i)) :
    go (interp B E₂ pl₂ lv) v ([]) (r.fill ps ls (fun _ => none) Ds.reverse 0) =
      some (carry pre.sigs (levelsOf lv ls ℓ₁) (Fin.append p S) e) := by
  have hlen : Ds.length = np := by simpa using hD.length_eq
  subst hlen
  have := fill_own hn hl (f := fun x => some ((Tree.const (Ss.getD x.1 .anonymous) ls).apps Ds)) (g := fun _ => none)
    (fun _ => rfl) r hr 0
  rw [Nat.zero_add] at this
  rw [← this]
  refine go_fill (interp_transport hB pre hp fun l hi => eval_levelAt hl h lv l hi) _ hi ?_ nofun ?_ hg
  · intro x hx a ha
    obtain ⟨h1, _⟩ := own_atoms r hr _ x hx
    simp only [ownVal, h1, dite_true, Option.some.injEq] at ha
    subst ha
    have := hS ⟨x.1, h1⟩
    simp only [Fin.getElem_fin] at this
    simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, this, carry]
    congr 1
    exact (Fin.append_right p S ⟨x.1, h1⟩).symm
  · intro i a _ ha
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    simp only [paramVars, List.length_ofFn] at h1
    have h2 : Ds.length - 1 - i < Ds.length := by omega
    refine ⟨Ds[Ds.length - 1 - i], by simp [h1], ?_⟩
    have := List.Forall₂.get hD (i := Ds.length - 1 - i) h2 (by simpa using h2)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at this
    simp only [this, paramVars, List.getElem_ofFn, carry]
    congr 1
    exact (Fin.append_left p S ⟨Ds.length - 1 - i, h2⟩).symm

end Soulgem
