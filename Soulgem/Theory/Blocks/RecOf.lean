module

public import Soulgem.Theory.Blocks.HeadsOf
public import Soulgem.Theory.Blocks.SimPeel
public import Soulgem.Theory.Blocks.Major

/-! The stored type of a recursor from the skeleton and raw conditions. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n : Nat}

def recRaw (nl : Nat) (ps : List Name) : Option (List RawLevel × RawLevel) :=
  if ps.length = nl + 1 then some (ps.tail.map .param, .param (ps.headD .anonymous))
  else if ps.length = nl then some (ps.map .param, .zero) else none

theorem ownLevel_get {ps : List Name} (hn : ps.Nodup) (i : Fin ps.length) : ownLevel ps ps[i] = .param i := by
  have h : ps.idxOf ps[i] = i.val := hn.idxOf_getElem i.val i.isLt
  unfold ownLevel
  simp only [h, i.isLt, dite_true]

theorem recRaw_eval {ps : List Name} (hn : ps.Nodup) {x} (h : recRaw ι.nlevels ps = some x) :
    ∃ y, recLevels ι ps.length = some y ∧ x.1.map (·.eval (ownLevel ps)) = List.ofFn y.1 ∧ x.2.eval (ownLevel ps) = y.2 := by
  unfold recRaw at h
  unfold recLevels
  split at h
  · next h1 =>
    cases h
    refine ⟨_, dite_eq_left h1, ?_, ?_⟩
    · refine List.ext_getElem (by simp [h1]) fun i h2 h3 => ?_
      simp only [List.length_ofFn] at h3
      simpa [RawLevel.eval] using ownLevel_get hn ⟨i + 1, by omega⟩
    · cases ps with
      | nil => cases h1
      | cons p ps => exact ownLevel_get hn ⟨0, by simp⟩
  · next h1 =>
    split at h
    · next h2 =>
      cases h
      refine ⟨_, (dite_eq_right h1).trans (dite_eq_left h2), ?_, rfl⟩
      refine List.ext_getElem (by simp [h2]) fun i h3 h4 => ?_
      simp only [List.length_ofFn] at h4
      simpa [RawLevel.eval] using ownLevel_get hn ⟨i, by omega⟩
    · cases h

def ParamsSyn (b : RawBlock) (np : Nat) (ls : List RawLevel) (xP : List (Nat × Tree)) (dP : List Tree) : Prop :=
  ∃ t f r s, b.types[0]? = some t ∧ t.type.cut np = some (f, r) ∧ Peel .pi (f.fill t.params ls (fun _ => none) ([]) 0) xP dP s

variable {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {E : Env ζ} {pl : Place} {b : RawBlock} {η : Head ζ (.inductive ι)}

theorem ParamsSyn.peel (h : S.Stands Φ E₀ pl₀ I E pl b η) {lv : Name → Level ℓ} {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ}
    (hl : ls.map (·.eval lv) = List.ofFn us) {xP dP} (hP : ParamsSyn b ι.nparams ls xP dP) :
    ∃ t t' T, Peel .pi t xP dP t' ∧ Matches E (interp (blockTerms Φ) E pl lv) .nil noVal t ((E.get η).block.params{us}.pi T) := by
  obtain ⟨t, f, r, s, h1, h2, h3⟩ := hP
  obtain ⟨c, hc⟩ := h.entry
  obtain ⟨ζ₁, E₁, pl₁, pre, J, -, -, h4, h5, h6⟩ := hc.read
  obtain ⟨f', r', h7, h8⟩ := h5.params t h1
  rw [h2] at h7; cases h7
  have h9 := readAt_fill (f := fun _ => none) (v₂ := (noVal : Val ζ ℓ 0)) (τ := Subst.id) (σ := []) pre h6 hl (fun x a h => by cases h) (fun i a h => by simp at h) h8
  have hΓ := (η.blockWF h.env).paramClosedWF us
  obtain ⟨u, hu⟩ := Ctx.pi_isType (Γ := .nil) (Δ := (E.get η).block.params{us}) (e := .prop) (by rw [Tele.nil_append]; exact hΓ) (.sortDF (l := .zero))
  refine ⟨_, s, .prop, h3, _, .sort u, h9, ?_⟩
  have e : carry pre.sigs us Subst.id (J.params.pi .prop) = (E.get η).block.params{us}.pi .prop := by
    rw [h4]
    simp [carry, Ctx.map_pi, Ctx.pi_instL]
    rfl
  rw [e]
  exact hu

structure TopSyn (S : Skel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) (ι : IndSig) (ls : List RawLevel) (u : RawLevel)
    (C : Nat × Nat → Tree) (xP xC xM : List (Nat × Tree)) (dP dC dM : List Tree) : Prop
    extends HeadsSyn S Φ b A ι ls u C xP xC xM dC dM where
  params : ParamsSyn b ι.nparams ls xP dP

structure EndSyn (ι : IndSig) (k : ι.Cls) (xb : List (Nat × Tree)) (J : Name) (lj : List RawLevel) (ps : List Tree) (Q R' : Tree) : Prop where
  same : SameCut (ι.ar k) R' Q
  shape : ∃ xs ds b y, Peel .pi R' xs ds (.pi ((Tree.const J lj).apps (ps ++ atomsOf xs)) b) ∧ xs.length = ι.ar k ∧
    (y :: xs).Nodup ∧ (∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms) ∧ y ∉ b.atoms ∧ (∀ x ∈ xs, y ∉ x.2.atoms) ∧
    (∀ x ∈ y :: xs, x ∉ (motiveAt ι (atomsOf xb) k).atoms) ∧
    b.inst (.atom y.1 y.2) = onMotive (motiveAt ι (atomsOf xb)) k (atomsOf xs) (.atom y.1 y.2) ∧ ∀ x ∈ xs, x ∉ xb

def TopPeel (c : Tree → Tree → Tree) (t : Tree) (xP xC xM : List (Nat × Tree)) (dP dC dM : List Tree) (t' : Tree) : Prop :=
  ∃ t₁ t₂, Peel c t xP dP t₁ ∧ Peel c t₁ xC dC t₂ ∧ Peel c t₂ xM dM t'

structure RecSyn (S : Skel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) (k : ι.Cls) (ls : List RawLevel)
    (xP xC xM : List (Nat × Tree)) (dP dC dM : List Tree) (R : Tree) : Prop where
  shape : ∃ R' t, TopPeel .pi R xP xC xM dP dC dM R' ∧ S.typeOf Φ b ls (atomsOf xP) k t ∧ (∀ m, ¬ A t.name m) ∧
    let G := S.group Φ b ls (atomsOf xP) (grpNo k.1)
    EndSyn ι k (xM ++ (xC ++ xP)) t.name G.levels G.params (S.typeTree Φ b ls (atomsOf xP) (clsNo k) t) R'

theorem TopSyn.before (h : S.Stands Φ E₀ pl₀ I E pl b η) {A : Name → Nat → Prop} {lv : Name → Level ℓ}
    (hA : Annots E (interp (blockTerms Φ) E pl lv) A) {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us)
    {u : RawLevel} {C xP xC xM dP dC dM} (hs : TopSyn S Φ b A ι ls u C xP xC xM dP dC dM) {c : Tree → Tree → Tree} {t t' : Tree}
    (ht : TopPeel c t xP xC xM dP dC dM t') :
    ∃ vM, Before E (interp (blockTerms Φ) E pl lv) η us (u.eval lv) c noVal t xP xC xM vM t' := by
  obtain ⟨t₁, t₂, h1, h2, h3⟩ := ht
  exact (hs.toHeadsSyn.heads h hA hl (hs.params.peel h hl)).before h.env h1 h2 h3

theorem Before.pushed {I : Interp ζ ℓ} {us : Fin ι.nlevels → Level ℓ} {u : Level ℓ} {c v₀ t xP xC xM vM t'}
    (h : Before E I η us u c v₀ t xP xC xM vM t') : Pushed v₀ (xM ++ (xC ++ xP)) vM := by
  obtain ⟨vP, vC, _, _, _, _, h1, h2, h3, _⟩ := h.opens
  exact (h1.append h2).append h3

theorem Skel.Stands.top (h : S.Stands Φ E₀ pl₀ I E pl b η) {lv : Name → Level ℓ} {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ}
    (hl : ls.map (·.eval lv) = List.ofFn us) {u : Level ℓ} (hu : (E.get η).block.RecAllowed u) {xP xC xM : List (Nat × Tree)}
    (hn : (xM ++ (xC ++ xP)).Nodup) (hP : xP.length = ι.nparams) {vM : Val ζ ℓ ι.nbefore} (hv : Pushed (noVal : Val ζ ℓ 0) (xM ++ (xC ++ xP)) vM)
    (g : ι.Grp) : GroupRead E (interp (blockTerms Φ) E pl lv) (η.elimCtx E us u) vM ((η.elim us u).args.grp E g)
      (S.group Φ b ls (atomsOf xP) (grpNo g)) := by
  obtain ⟨hok, he⟩ := η.elim_ok h.env us u hu
  have hD := Pushed.first (ys := xM ++ xC) (by simpa using hn) (by simpa using hv) hP (by unfold IndSig.nbefore; omega) (interp (blockTerms Φ) E pl lv)
  exact h.group hok (a := (η.elim us u).args) rfl he.args hl hD g

theorem Skel.Stands.topType (h : S.Stands Φ E₀ pl₀ I E pl b η) {lv : Name → Level ℓ} {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ}
    (hl : ls.map (·.eval lv) = List.ofFn us) {u : Level ℓ} (hu : (E.get η).block.RecAllowed u) {xP xC xM : List (Nat × Tree)}
    (hn : (xM ++ (xC ++ xP)).Nodup) (hP : xP.length = ι.nparams) {vM : Val ζ ℓ ι.nbefore} (hv : Pushed (noVal : Val ζ ℓ 0) (xM ++ (xC ++ xP)) vM)
    (k : ι.Cls) {t : IndType} (ht : S.typeOf Φ b ls (atomsOf xP) k t) :
    InstRead E (interp (blockTerms Φ) E pl lv) (η.elimCtx E us u) vM ((η.elim us u).args.grp E k.1) k.2 t.name
      (S.group Φ b ls (atomsOf xP) (grpNo k.1)).levels (S.group Φ b ls (atomsOf xP) (grpNo k.1)).params
      (S.typeTree Φ b ls (atomsOf xP) (clsNo k) t) := by
  obtain ⟨hok, he⟩ := η.elim_ok h.env us u hu
  have hD := Pushed.first (ys := xM ++ xC) (by simpa using hn) (by simpa using hv) hP (by unfold IndSig.nbefore; omega) (interp (blockTerms Φ) E pl lv)
  exact h.type hok (a := (η.elim us u).args) rfl he.args hl hD k (h.top hl hu hn hP hv k.1) ht

theorem RecSyn.matches (h : S.Stands Φ E₀ pl₀ I E pl b η) {A : Name → Nat → Prop} {lv : Name → Level ℓ}
    (hA : Annots E (interp (blockTerms Φ) E pl lv) A) {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us)
    {u : RawLevel} (hu : (E.get η).block.RecAllowed (u.eval lv)) {C xP xC xM dP dC dM} (hs : TopSyn S Φ b A ι ls u C xP xC xM dP dC dM)
    {k : ι.Cls} {R : Tree} (hR : RecSyn S Φ b A k ls xP xC xM dP dC dM R) :
    Matches E (interp (blockTerms Φ) E pl lv) .nil noVal R (η.recType us (u.eval lv) E k) := by
  obtain ⟨R', t, h1, h2, -, h3⟩ := hR.shape
  obtain ⟨vM, hB⟩ := hs.before h hA hl h1
  have hG := h.topType hl hu hs.nodup hs.nP hB.pushed k h2
  obtain ⟨xs, ds, b', y, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := h3.shape
  exact hB.recType h.env hu k hG ⟨h3.same.same, xs, ds, b', y, a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem RecSyn.major (h : S.Stands Φ E₀ pl₀ I E pl b η) {A : Name → Nat → Prop} {R : Recursor}
    (hA : Annots E (interp (blockTerms Φ) E pl (ownLevel R.params)) A) {ls : List RawLevel} {u : RawLevel} {x}
    (hx : recLevels ι R.params.length = some x) (hl : ls.map (·.eval (ownLevel R.params)) = List.ofFn x.1) (hu' : u.eval (ownLevel R.params) = x.2)
    (hu : (E.get η).block.RecAllowed x.2) {C xP xC xM dP dC dM} (hs : TopSyn S Φ b A ι ls u C xP xC xM dP dC dM) {k : ι.Cls} {R₀ : Tree}
    (hR : RecSyn S Φ b A k ls xP xC xM dP dC dM R₀) (hsim : Sim A R₀ R.type) (hlv : R.type.levelsIn R.params) (ha : R.type.atoms = ∅) :
    MajorOK Φ E pl η k R := by
  obtain ⟨R', t, h1, h2, hJ, h3⟩ := hR.shape
  obtain ⟨vM, hB⟩ := hs.before h hA hl h1
  have hv := hB.pushed
  obtain ⟨hok, -⟩ := η.elim_ok h.env x.1 x.2 hu
  have hG := h.top hl hu hs.nodup hs.nP hv k.1
  obtain ⟨xs, ds, b', y, a1, a2, -, a4, -, -, -, -, a9⟩ := h3.shape
  obtain ⟨t₁, t₂, p1, p2, p3⟩ := h1
  obtain ⟨es, R₁, q1, q2⟩ := Sim.peel ((p1.append p2).append p3) hsim
  obtain ⟨es', R₂, q3, q4⟩ := Sim.peel a1 q2
  obtain ⟨D, B, rfl, q5, -⟩ := q4.pi_inv
  obtain ⟨lj, as, rfl, q6, q7⟩ := Sim.apps_inv hJ q5
  obtain ⟨ps, zs, rfl, q8, q9⟩ := forall₂_split q7
  obtain rfl := Sim.atomsOf_inv q9
  refine majorOK_of h.env hx hu hlv ha q1 hs.nodup hv q3 a2 (fun x hx p hp hxp => ?_) a9 ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' := q8.length_eq
    exact a4 x hx _ (List.getElem_mem (by omega)) ((q8.get (by omega) hi).atoms hxp)
  · rw [← q6]; exact hG.levels
  · have h4 := (hG.inst _ t h2).args
    unfold Matches.Args at h4 ⊢
    refine List.forall₂_iff_get.mpr ⟨q8.length_eq.symm.trans h4.length_eq, fun i i1 i2 => ?_⟩
    have i3 : i < (S.group Φ b ls (atomsOf xP) (grpNo k.1)).params.length := by have := q8.length_eq; omega
    exact (h4.get i3 i2).sim h.env hA hok (q8.get i3 i1)

end Soulgem
