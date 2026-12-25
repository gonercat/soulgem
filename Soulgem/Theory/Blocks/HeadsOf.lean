module

public import Soulgem.Theory.Blocks.CtorHyp
public import Soulgem.Theory.Blocks.Sim
public import Soulgem.Theory.Blocks.RuleTerm

/-! The binders that the types and the rules of all recursors have in common, from the skeleton and raw conditions. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n : Nat}

structure Skel.Stands (S : Skel) (Φ : Table) (E₀ : Env ζ₀) (pl₀ : Place) (I : Inductive ζ₀ ι) (E : Env ζ) (pl : Place)
    (b : RawBlock) (η : Head ζ (.inductive ι)) : Prop where
  parts : ∃ vP vT, S.Parts Φ E₀ pl₀ I vP vT ∧ S.ReadsForms Φ E₀ pl₀ I vP
  vars : (S.params.map Prod.fst ++ S.own).Nodup
  lps : S.lps.Nodup
  insts : S.InstLevels
  ownLevels : ∀ x ∈ S.own, x.2.levelsIn S.lps
  mono : ∀ a j, pl₀ a = some j → pl a = some j
  pre : ∃ pre : E₀.Prefix E, (E.get η).block = I.map pre.sigs
  entry : ∃ c, Entered Φ E pl c b η
  containers : ∀ J ∈ S.insts, ∃ (b' : RawBlock) (ι' : IndSig) (η' : Head ζ (.inductive ι')), Φ.decl J.head = some (.block b') ∧
    Entered Φ E pl J.head b' η'
  env : EnvWF E

def firstVars (ζ : Sigs) (ℓ : Nat) {k n : Nat} (h : k ≤ n) : Subst ζ ℓ k n := fun i => .var (i.castLE h)

theorem Pushed.first {xP ys : List (Nat × Tree)} (hn : (ys ++ xP).Nodup) {v : Val ζ ℓ n} (hv : Pushed (noVal : Val ζ ℓ 0) (ys ++ xP) v)
    {k : Nat} (hk : xP.length = k) (h : k ≤ n) (I : Interp ζ ℓ) :
    List.Forall₂ (fun t e => go I v ([]) t = some e) (atomsOf xP) (List.ofFn (firstVars ζ ℓ h)) := by
  have hl : ys.length + xP.length = n := by have := hv.length; simpa using this.symm
  refine List.forall₂_iff_get.mpr ⟨by simp [atomsOf, hk], fun i h1 h2 => ?_⟩
  have hi : i < k := by simpa using h2
  obtain ⟨x, h3, h4⟩ := hv.get_at hn ⟨i, by omega⟩ (Nat.zero_le _)
  dsimp only at h3 h4
  rw [List.getElem?_append_right (by omega)] at h3
  have e : n - 1 - i - ys.length = xP.length - 1 - i := by omega
  rw [e] at h3
  obtain ⟨h5, rfl⟩ := List.getElem?_eq_some_iff.mp h3
  simp only [List.get_eq_getElem, List.getElem_ofFn, atomsOf, List.getElem_reverse, List.getElem_map, List.length_map, go]
  exact h4

theorem go_newN {I : Interp ζ ℓ} {t : Tree} {xs : List (Nat × Tree)} (hx : ∀ x ∈ xs, x ∉ t.atoms) {v : Val ζ ℓ n} {e} :
    ∀ {k : Nat} {v' : Val ζ ℓ (n + k)}, Pushed v xs v' → go I v ([]) t = some e → go I v' ([]) t = some (e.wkN k) := by
  induction xs with
  | nil =>
    intro k v' h h1
    have := h.length
    obtain rfl : k = 0 := by simpa using this
    cases h
    exact h1
  | cons x xs ih =>
    intro k v' h h1
    have := h.length
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at this; omega⟩
    cases h with
    | cons _ h =>
      exact go_new (hx x (.head _)) (ih (fun y hy => hx y (.tail _ hy)) h h1)

variable {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {E : Env ζ} {pl : Place} {b : RawBlock} {η : Head ζ (.inductive ι)}

theorem Skel.Stands.group (h : S.Stands Φ E₀ pl₀ I E pl b η) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι}
    (hη : a.head = η) (ha : IndArgsEq E Γ a a) {lv : Name → Level ℓ} {ls : List RawLevel} (hl : ls.map (·.eval lv) = List.ofFn a.levels)
    {Ds : List Tree} (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params)) (g : ι.Grp) :
    GroupRead E (interp (blockTerms Φ) E pl lv) Γ v (a.grp E g) (S.group Φ b ls Ds (grpNo g)) := by
  obtain ⟨vP, vT, h1, -⟩ := h.parts
  obtain ⟨pre, h2⟩ := h.pre
  obtain ⟨c, h3⟩ := h.entry
  exact h1.groupRead h.vars h.lps h.insts pre h.mono h3 h2 h.containers h.env hΓ hη ha hl hD g

theorem Skel.Stands.type (h : S.Stands Φ E₀ pl₀ I E pl b η) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι}
    (hη : a.head = η) (ha : IndArgsEq E Γ a a) {lv : Name → Level ℓ} {ls : List RawLevel} (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params)) (k : ι.Cls) {t : IndType}
    (hG : GroupRead E (interp (blockTerms Φ) E pl lv) Γ v (a.grp E k.1) (S.group Φ b ls Ds (grpNo k.1)))
    (ht : (S.group Φ b ls Ds (grpNo k.1)).block.types[k.2.val]? = some t) :
    InstRead E (interp (blockTerms Φ) E pl lv) Γ v (a.grp E k.1) k.2 t.name (S.group Φ b ls Ds (grpNo k.1)).levels
      (S.group Φ b ls Ds (grpNo k.1)).params (S.typeTree Φ b ls Ds (clsNo k) t) := by
  obtain ⟨vP, vT, h1, -⟩ := h.parts
  obtain ⟨pre, h2⟩ := h.pre
  obtain ⟨c, h3⟩ := h.entry
  exact h1.typeRead h.vars h.lps h.ownLevels pre h.mono h3 h2 h.env hΓ hη ha hl hD k hG ht

theorem Skel.Stands.hyps (h : S.Stands Φ E₀ pl₀ I E pl b η) {lv : Name → Level ℓ} {ls : List RawLevel} {F : Eliminator ζ ℓ n ι} (hη : F.args.head = η)
    (hl : ls.map (·.eval lv) = List.ofFn F.args.levels) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ F.args F.args) {v : Val ζ ℓ n}
    {Ds : List Tree} (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn F.args.params))
    {k : ι.Cls} {c : Fin ((ι.sigOf k.1).nctors k.2)} {xs : List (Nat × Tree)} (hx : (atomsOf xs).length = (ι.sigOf k.1).nfields k.2 c)
    (hn : xs.Nodup) (hf : ∀ x ∈ xs, ∀ D ∈ Ds, x ∉ D.atoms) {v' : Val ζ ℓ (n + (ι.sigOf k.1).nfields k.2 c)} (hv : Pushed v xs v')
    {o : Tree → Tree → Tree} {G : Nat × Nat → List Tree → Tree → Tree} {G' : ι.Cls → List Tree → Tree → Tree} (hG : ∀ k, G (clsNo k) = G' k)
    {S' : Set (Nat × Tree)} {K : RICtor} (hK : S.canon (clsNo k).1 k.2.val c.val = some K) (hKn : (S.params.map Prod.fst ++ K.fields).Nodup)
    (hKl : ∀ φ ∈ K.forms, φ.LevelsIn S.lps) {H : Fin ((ι.sigOf k.1).nfields k.2 c) → Option Tree}
    (hr : ∀ (f : Fin ((ι.sigOf k.1).nfields k.2 c)) φ x, K.forms[f.val]? = some φ → (atomsOf xs)[f.val]? = some x →
      RHypOf S.lps ls o G S' (S.fieldVars K Ds (atomsOf xs) f.val) φ x (H f)) (f : Fin ((ι.sigOf k.1).nfields k.2 c)) :
    HypOf E (interp (blockTerms Φ) E pl lv) o G' S' (Γ ++ (F.args.grp E k.1).fieldTele E k.2 c) v' ((atomsOf xs)[f.val]'(by omega)) (H f)
      ((F.subst (Subst.wkN _)).form E k.1 k.2 c (Expr.boundVars _ _ 0) f) := by
  obtain ⟨vP, vT, g1, g2⟩ := h.parts
  obtain ⟨pre, g3⟩ := h.pre
  have hE := h.env
  have hg := ha.grp hE k.1
  have hΓ' := (hg.fieldTele hE k.2 c).left.appendCtxWF hΓ
  have ha' := ha.wkN ((F.args.grp E k.1).fieldTele E k.2 c)
  have hfv := IndArgsEq.fieldVars hE hg k.2 c hΓ
  rw [IndArgs.grp_subst] at hfv
  have hll : ls.length = S.lps.length := by rw [g1.lps]; simpa using congrArg List.length hl
  have T : Transport pre.sigs S.lps ls F.args.levels (S.int Φ E₀ pl₀ ι.nlevels) (interp (blockTerms Φ) E pl lv) :=
    interp_transport (blockTerms_lawful (Φ := Φ)) pre h.mono fun l hl' => by
      rw [eval_levelAt hll g1.lps lv l hl', levelsOf_eq hl]
  refine g2.hypOf g1 hE pre (F := F.subst (Subst.wkN _)) (Ds := Ds) ?_ T hG hΓ' ha' ?_ k hfv ?_ hK hKn hKl hr f
  · subst hη; exact g3
  · refine List.forall₂_iff_get.mpr ⟨by simpa using hD.length_eq, fun i i1 i2 => ?_⟩
    have := hD.get i1 (by simpa using i2)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at this ⊢
    exact (go_newN (fun x hx => hf x hx _ (List.getElem_mem i1)) hv this).trans (congrArg some (Expr.wkN_eq_subst _ _))
  · refine List.forall₂_iff_get.mpr ⟨by simp [hx], fun i i1 i2 => ?_⟩
    have i3 : i < (ι.sigOf k.1).nfields k.2 c := by simpa using i2
    obtain ⟨x, j1, j2⟩ := hv.get hn ⟨i, i3⟩
    dsimp only at j1 j2
    have j3 : (ι.sigOf k.1).nfields k.2 c - 1 - i = xs.length - 1 - i := by simp [atomsOf] at hx; omega
    rw [j3] at j1
    obtain ⟨j4, rfl⟩ := List.getElem?_eq_some_iff.mp j1
    simp only [List.get_eq_getElem, List.getElem_ofFn, atomsOf, List.getElem_reverse, List.getElem_map, List.length_map, go]
    exact j2.trans (by simp [Expr.boundVars])

structure MinorSyn (S : Skel) (ls : List RawLevel) (Ds : List Tree) (C : Nat × Nat → Tree) (S' : Set (Nat × Tree)) (k : ι.Cls)
    (c : Fin ((ι.sigOf k.1).nctors k.2)) (J kn : Name) (lj : List RawLevel) (ps : List Tree) (U D : Tree) : Prop where
  shape : ∃ xs dU dD ts D' hs K, Peel .pi U xs dU ((Tree.const J lj).apps (ps ++ ts)) ∧ Peel .pi D xs dD D' ∧
    xs.length = (ι.sigOf k.1).nfields k.2 c ∧ xs.Nodup ∧ (∀ x ∈ xs, x ∉ S') ∧ (∀ x ∈ xs, ∀ D ∈ Ds, x ∉ D.atoms) ∧
    ps.length = (ι.sigOf k.1).nparams ∧ ts.length = (ι.sigOf k.1).nindices k.2 ∧
    Arrows ((List.finRange ((ι.sigOf k.1).nfields k.2 c)).filterMap hs)
      (.app ((C (clsNo k)).apps ts) ((Tree.const kn lj).apps (ps ++ atomsOf xs))) D' ∧
    S.canon (clsNo k).1 k.2.val c.val = some K ∧ (S.params.map Prod.fst ++ K.fields).Nodup ∧ (∀ φ ∈ K.forms, φ.LevelsIn S.lps) ∧
    ∀ (f : Fin ((ι.sigOf k.1).nfields k.2 c)) φ x, K.forms[f.val]? = some φ → (atomsOf xs)[f.val]? = some x →
      RHypOf S.lps ls .pi (fun k is x => .app ((C k).apps is) x) S' (S.fieldVars K Ds (atomsOf xs) f.val) φ x (hs f)

theorem MinorSyn.raw (h : S.Stands Φ E₀ pl₀ I E pl b η) {lv : Name → Level ℓ} {ls : List RawLevel} {F : Eliminator ζ ℓ n ι} (hη : F.args.head = η)
    (hl : ls.map (·.eval lv) = List.ofFn F.args.levels) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ F.args F.args) {v : Val ζ ℓ n}
    {Ds : List Tree} (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn F.args.params))
    {C : Nat × Nat → Tree} {S' : Set (Nat × Tree)} {k : ι.Cls} {c : Fin ((ι.sigOf k.1).nctors k.2)} {J kn lj ps U D}
    (hs : SameBinders E (interp (blockTerms Φ) E pl lv) Γ v ((ι.sigOf k.1).nfields k.2 c) D U)
    (hm : MinorSyn S ls Ds C S' k c J kn lj ps U D) :
    MinorRaw E (interp (blockTerms Φ) E pl lv) Γ v F (fun k => C (clsNo k)) S' k.1 k.2 c J kn lj ps U D := by
  obtain ⟨xs, dU, dD, ts, D', H, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hm.shape
  have hx : (atomsOf xs).length = (ι.sigOf k.1).nfields k.2 c := by simpa [atomsOf] using h3
  refine ⟨hs, xs, dU, dD, ts, D', fun f => (atomsOf xs)[f.val]'(by omega), H, h1, h2, h3, h4, h5, h7, h8, ?_, h9, fun v' hv f => ?_⟩
  · refine List.ext_getElem (by simp [hx]) fun i i1 i2 => by simp
  exact h.hyps hη hl hΓ ha hD hx h4 h6 hv (fun _ => rfl) h10 h11 h12 h13 f

def SameCut (k : Nat) (t r : Tree) : Prop := ∃ f t' r', t.cut k = some (f, t') ∧ r.cut k = some (f, r')

theorem SameCut.same {k : Nat} {t r : Tree} (h : SameCut k t r) {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} :
    SameBinders E I Γ v k t r := by
  obtain ⟨f, t', r', h1, h2⟩ := h
  exact ⟨f, f, t', r', h1, h2, fun _ h => h⟩

structure MotiveSyn (j : Nat) (u : RawLevel) (J : Name) (lj : List RawLevel) (ps : List Tree) (Q M : Tree) : Prop where
  same : SameCut j M Q
  shape : ∃ xs ds, Peel .pi M xs ds (.pi ((Tree.const J lj).apps (ps ++ atomsOf xs)) (.sort u)) ∧ xs.length = j ∧
    xs.Nodup ∧ ∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms

def Skel.typeOf (S : Skel) (Φ : Table) (b : RawBlock) (ls : List RawLevel) (Ds : List Tree) (k : ι.Cls) (t : IndType) : Prop :=
  (S.group Φ b ls Ds (grpNo k.1)).block.types[k.2.val]? = some t

structure HeadsSyn (S : Skel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) (ι : IndSig) (ls : List RawLevel) (u : RawLevel)
    (C : Nat × Nat → Tree) (xP xC xM : List (Nat × Tree)) (dC dM : List Tree) : Prop where
  motive : ∀ k : ι.Cls, (atomsOf xC)[(ι.classPos k).val]? = some (C (clsNo k))
  nodup : (xM ++ (xC ++ xP)).Nodup
  nP : xP.length = ι.nparams
  nC : xC.length = ι.nmotives
  nM : xM.length = ι.nminors
  freshC : ∀ d ∈ dC, ∀ x ∈ xC, x ∉ d.atoms
  freshM : ∀ d ∈ dM, ∀ x ∈ xM, x ∉ d.atoms
  motives : ∀ i : Fin ι.nmotives, ∃ d t M, dC[ι.nmotives - 1 - i.val]? = some d ∧ S.typeOf Φ b ls (atomsOf xP) ι.classes[i.val] t ∧
    let G := S.group Φ b ls (atomsOf xP) (grpNo ι.classes[i.val].1)
    MotiveSyn (ι.ar ι.classes[i.val]) u t.name G.levels G.params (S.typeTree Φ b ls (atomsOf xP) (clsNo ι.classes[i.val]) t) M ∧ Sim A M d
  minors : ∀ i : Fin ι.nminors, ∃ d t kn M, dM[ι.nminors - 1 - i.val]? = some d ∧ S.typeOf Φ b ls (atomsOf xP) ι.minors[i.val].1 t ∧
    let G := S.group Φ b ls (atomsOf xP) (grpNo ι.minors[i.val].1.1)
    (G.block.ctorsOf t.name)[ι.minors[i.val].2.val]? = some kn ∧ SameCut ((ι.sigOf ι.minors[i.val].1.1).nfields ι.minors[i.val].1.2 ι.minors[i.val].2) M (G.ctorAt kn) ∧
    MinorSyn S ls (atomsOf xP) C {y | ∃ x ∈ xC, y ∈ (Tree.atom x.1 x.2).atoms} ι.minors[i.val].1 ι.minors[i.val].2 t.name kn.name G.levels G.params (G.ctorAt kn) M ∧
    Sim A M d

theorem HeadsSyn.heads (h : S.Stands Φ E₀ pl₀ I E pl b η) {A : Name → Nat → Prop} {lv : Name → Level ℓ}
    (hA : Annots E (interp (blockTerms Φ) E pl lv) A) {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us)
    {u : RawLevel} {C : Nat × Nat → Tree} {xP xC xM : List (Nat × Tree)} {dP dC dM : List Tree} (hs : HeadsSyn S Φ b A ι ls u C xP xC xM dC dM)
    (hP : ∃ t t' T, Peel .pi t xP dP t' ∧ Matches E (interp (blockTerms Φ) E pl lv) .nil noVal t ((E.get η).block.params{us}.pi T)) :
    Heads E (interp (blockTerms Φ) E pl lv) η us (u.eval lv) noVal xP xC xM dP dC dM := by
  have hE := h.env
  have hn1 : (xC ++ xP).Nodup := (List.nodup_append.mp hs.nodup).2.1
  have hn2 : xP.Nodup := (List.nodup_append.mp hn1).2.1
  have hΓ : E[(E.get η).block.params{us}] ⊢ ok := (η.blockWF hE).paramClosedWF us
  refine ⟨hs.nodup, hs.nP, hs.nC, hs.nM, hs.freshC, hs.freshM, hP, fun vP hvP i => ?_, fun vP vC hvP hvC i => ?_⟩
  · obtain ⟨d, t, M, h1, h2, h3, h4⟩ := hs.motives i
    refine ⟨d, h1, ?_⟩
    have ha := η.own_args hE us
    have hG := h.group hΓ (a := η.own us) rfl ha hl (hvP.first (ys := []) hn2 hs.nP le_rfl _) ι.classes[i.val].1
    exact (((h.type hΓ (a := η.own us) rfl ha hl (hvP.first (ys := []) hn2 hs.nP le_rfl _) _ hG h2).motive hE hΓ (ha.grp hE _) ⟨h3.same.same, by
      obtain ⟨xs, ds, a1, a2, a3, a4⟩ := h3.shape
      exact ⟨xs, ds, u, a1, a2, a3, a4, rfl⟩⟩)).sim hE hA hΓ h4
  · obtain ⟨d, t, kn, M, h1, h2, h3, h4, h5, h6⟩ := hs.minors i
    refine ⟨d, h1, ?_⟩
    obtain ⟨hΓ', hF⟩ := η.motives_ok hE us (u.eval lv)
    have hD := (hvP.append hvC).first hn1 hs.nP (Nat.le_add_right _ _) (interp (blockTerms Φ) E pl lv)
    have hG := h.group hΓ' (a := (η.motives us (u.eval lv)).args) rfl hF.args hl hD ι.minors[i.val].1.1
    refine Matches.sim hE hA hΓ' ?_ h6
    have hm := MinorSyn.raw h (F := η.motives us (u.eval lv)) rfl hl hΓ' hF.args hD h4.same h5
    have hC (k : ι.Cls) : ∃ x ∈ xC, C (clsNo k) = .atom x.1 x.2 ∧ vC x = some (.var ((ι.classPos k).natAdd _)) := by
      obtain ⟨x, c1, c2⟩ := hvC.get (List.nodup_append.mp hn1).1 (ι.classPos k)
      have c3 := hs.motive k
      have c4 : (ι.classPos k).val < xC.length := by rw [hs.nC]; exact (ι.classPos k).isLt
      rw [atomsOf, List.getElem?_reverse (by simpa using c4), List.length_map, hs.nC, List.getElem?_map, c1] at c3
      exact ⟨x, List.mem_of_getElem? c1, (Option.some.inj c3).symm, c2⟩
    refine hm.matches hE hΓ' hF (fun k => ?_) (fun k => ?_) (hG.inst _ t h2) (hG.ctor _ _ t kn h2 h3)
    · obtain ⟨x, -, c1, c2⟩ := hC k
      rw [c1]
      exact Matches.var hΓ' c2
    · obtain ⟨x, c0, c1, -⟩ := hC k
      rw [c1]
      exact fun y hy => ⟨x, c0, hy⟩

end Soulgem
