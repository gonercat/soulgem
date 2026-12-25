module

public import Soulgem.Theory.Blocks.RecOf

/-! The stored rules of a recursor from the skeleton and raw conditions. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n : Nat} {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {E : Env ζ}
  {pl : Place} {b : RawBlock} {η : Head ζ (.inductive ι)}

theorem Placed.constTerm (h : Placed Φ E pl b η) {p : Part ι} {c : Name} (hp : p.name b = some c) {x} (ht : p.term E η b = some x) :
    constTerm (blockTerms Φ) E pl c = some x := by
  obtain ⟨h1, h2⟩ := h.at_ c (Part.name_mem hp)
  have h3 : (blockTerms Φ).term E η b c = some x := (blockTerm_of h.names hp E η).trans ht
  simp only [Soulgem.constTerm, h1, Option.bind_some, Sigs.lookup_position, headTerm, h2, h3]

theorem Skel.Stands.ctorTerm (h : S.Stands Φ E₀ pl₀ I E pl b η) {ls : List RawLevel} {Ds : List Tree} {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts}
    {c : Fin ((ι.sigOf g).nctors s)} {t : IndType} {kn : Ctor} (ht : (S.group Φ b ls Ds (grpNo g)).block.types[s.val]? = some t)
    (hk : ((S.group Φ b ls Ds (grpNo g)).block.ctorsOf t.name)[c.val]? = some kn) :
    constTerm (blockTerms Φ) E pl kn.name = some ⟨_, (η.grp E g).ctorTerm E s c⟩ := by
  cases g with
  | none =>
    obtain ⟨_, h1⟩ := h.entry
    exact h1.placed.constTerm (p := .ctor s c) (by simp only [Part.name]; erw [ht]; exact congrArg (Option.map fun x : Ctor => x.name) hk) rfl
  | some g =>
    obtain ⟨vP, vT, h1, -⟩ := h.parts
    obtain ⟨pre, h2⟩ := h.pre
    have h3 : g.val < S.insts.length := by rw [h1.ninsts]; exact g.isLt
    have h4 := List.getElem?_eq_getElem h3
    obtain ⟨b', ι', η', h5, h6⟩ := h.containers _ (List.getElem_mem h3)
    have h7 : pl S.insts[g.val].head = some (η.grp E (some g)).position := by
      rw [h.mono _ _ (h1.insts g _ h4).1]
      change _ = some ((E.get η).block.inst g).head.position
      rw [h2]
      rfl
    have e : (S.group Φ b ls Ds (grpNo (some g))).block = b' := by
      simp only [Skel.group, grpNo, h4, recordOf, h5]
    rw [e] at ht hk
    have h8 := h6.head_eq h7
    generalize η.grp E (some g) = w at h8 ⊢
    cases h8
    exact h6.placed.constTerm (p := .ctor s c) (by simp only [Part.name]; erw [ht]; exact congrArg (Option.map fun x : Ctor => x.name) hk) rfl

structure RecNames (b : RawBlock) (ι : IndSig) (nl : Nat) (rn : Nat × Nat → Name) : Prop where
  params : ∀ R ∈ b.recs, R.params.length = nl
  has : ∀ k : ι.Cls, (Part.recr k).name b = some (rn (clsNo k)) ∧ ∃ R ∈ b.recs, R.name = rn (clsNo k)

theorem RecNames.term {rn : Nat × Nat → Name} (hr : RecNames b ι n rn) {x} (hx : recLevels ι n = some x) (k : ι.Cls) :
    (Part.recr k).term E η b = some ⟨n, η.recTerm E x.1 x.2 k⟩ := by
  obtain ⟨h1, R, h2, h3⟩ := hr.has k
  have h5 : ((b.recs.find? fun R => (Part.recr k).name b = some R.name)).isSome := by
    rw [List.find?_isSome]
    exact ⟨R, h2, by simp [h1, h3]⟩
  obtain ⟨R', h6⟩ := Option.isSome_iff_exists.mp h5
  have h7 := hr.params R' (List.mem_of_find?_eq_some h6)
  simp only [Part.term, h6, Option.bind_some]
  subst h7
  rw [hx]; rfl

theorem RecNames.const {rn : Nat × Nat → Name} (hr : RecNames b ι n rn) (h : Placed Φ E pl b η) {x} (hx : recLevels ι n = some x)
    (k : ι.Cls) {lv : Name → Level ℓ} {lr : List RawLevel} {us : Param n → Level ℓ} (hl : lr.map (·.eval lv) = List.ofFn us) :
    (interp (blockTerms Φ) E pl lv).const (rn (clsNo k)) (lr.map (·.eval lv)) = some (η.recTerm E x.1 x.2 k){us} := by
  rw [hl, h.const (hr.has k).1 (hr.term hx k) List.length_ofFn, argLevels_ofFn]

theorem ownLevel_params {ps : List Name} (hn : ps.Nodup) : (ps.map RawLevel.param).map (·.eval (ownLevel ps)) = List.ofFn Level.param := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_ofFn] at h2
  simpa [RawLevel.eval] using ownLevel_get hn ⟨i, h2⟩

structure RuleSyn (S : Skel) (Φ : Table) (b : RawBlock) (k : ι.Cls) (c : Fin ((ι.sigOf k.1).nctors k.2)) (ls : List RawLevel)
    (xP xC xM : List (Nat × Tree)) (dP dC dM : List Tree) (rn : Nat × Nat → Name) (lr : List RawLevel) (kn : Name) (T : Tree) : Prop where
  shape : ∃ T' t q xs ds U r K H, TopPeel .lam T xP xC xM dP dC dM T' ∧ S.typeOf Φ b ls (atomsOf xP) k t ∧
    let G := S.group Φ b ls (atomsOf xP) (grpNo k.1)
    let bf := atomsOf (xM ++ (xC ++ xP))
    (G.block.ctorsOf t.name)[c.val]? = some q ∧ q.name = kn ∧ Peel .pi (G.ctorAt q) xs ds U ∧ Peel .lam T' xs ds r ∧
    xs.length = (ι.sigOf k.1).nfields k.2 c ∧ xs.Nodup ∧ (∀ x ∈ xs, ∀ t ∈ bf, x ∉ t.atoms) ∧
    r = (minorAt ι bf ⟨k, c⟩).apps (atomsOf xs ++ (List.finRange _).filterMap H) ∧
    S.canon (clsNo k).1 k.2.val c.val = some K ∧ (S.params.map Prod.fst ++ K.fields).Nodup ∧ (∀ φ ∈ K.forms, φ.LevelsIn S.lps) ∧
    ∀ (f : Fin ((ι.sigOf k.1).nfields k.2 c)) φ x, K.forms[f.val]? = some φ → (atomsOf xs)[f.val]? = some x →
      RHypOf S.lps ls .lam (fun k is x => .app ((Tree.const (rn k) lr).apps (bf ++ is)) x) {y | ∃ t ∈ bf, y ∈ t.atoms}
        (S.fieldVars K (atomsOf xP) (atomsOf xs) f.val) φ x (H f)

theorem RuleSyn.ok (h : S.Stands Φ E₀ pl₀ I E pl b η) {A : Name → Nat → Prop} {ps : List Name} (hn : ps.Nodup)
    (hA : Annots E (interp (blockTerms Φ) E pl (ownLevel ps)) A) {ls : List RawLevel} {u : RawLevel} {x}
    (hx : recLevels ι ps.length = some x) (hl : ls.map (·.eval (ownLevel ps)) = List.ofFn x.1) (hu' : u.eval (ownLevel ps) = x.2)
    (hu : (E.get η).block.RecAllowed x.2) {C xP xC xM dP dC dM} (hs : TopSyn S Φ b A ι ls u C xP xC xM dP dC dM) {rn : Nat × Nat → Name}
    (hr : RecNames b ι ps.length rn) {k : ι.Cls} {c : Fin ((ι.sigOf k.1).nctors k.2)} {r : Rule} {T : Tree}
    (hT : RuleSyn S Φ b k c ls xP xC xM dP dC dM rn (ps.map .param) r.ctor T) (hsim : Sim A T r.rhs) (hlv : r.rhs.levelsIn ps)
    (hf : r.nfields = (ι.sigOf k.1).nfields k.2 c) : RuleOK Φ E pl η k c ps r := by
  obtain ⟨T', t, q, xs, ds, U, r', K, H, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hT.shape
  obtain ⟨vM, hB⟩ := hs.before h hA hl h1
  have hv := hB.pushed
  rw [hu'] at hB
  obtain ⟨hok, he⟩ := η.elim_ok h.env x.1 x.2 hu
  have hG := h.top hl hu hs.nodup hs.nP hv k.1
  obtain ⟨v', hv'⟩ := Pushed.exists vM _ h7
  have hD := Pushed.first (ys := xM ++ xC) (by simpa using hs.nodup) (by simpa using hv) hs.nP (by unfold IndSig.nbefore; omega)
    (interp (blockTerms Φ) E pl (ownLevel ps))
  have hxl : (atomsOf xs).length = (ι.sigOf k.1).nfields k.2 c := by simpa [atomsOf] using h7
  have hDb : ∀ D ∈ atomsOf xP, D ∈ atomsOf (xM ++ (xC ++ xP)) := fun D hD => by
    simp only [atomsOf, List.mem_reverse, List.mem_map, List.mem_append] at hD ⊢
    obtain ⟨y, h1, rfl⟩ := hD
    exact ⟨y, .inr (.inr h1), rfl⟩
  obtain ⟨_, he0⟩ := h.entry
  have hm := Matches.ruleTerm h.env hu hB k.1 k.2 c h8 hv' (h6.opens h.env hok h5 hv' (hG.ctor _ _ t q h2 h3).type).2.1
    (rn := fun k => rn (clsNo k)) (lr := ps.map .param)
    ⟨ps.length, x.1, x.2, .param, by simp, by simp, hu, fun k => hr.const he0.placed hx k (ownLevel_params hn)⟩
    (S := {y | ∃ t ∈ atomsOf (xM ++ (xC ++ xP)), y ∈ t.atoms}) (fun t ht y hy => ⟨t, ht, hy⟩) (fun x hx ⟨t, ht, hy⟩ => h9 x hx t ht hy)
    (hs := H) (xf := fun f => (atomsOf xs)[f.val]'(by omega)) (List.ext_getElem (by simp [hxl]) fun i i1 i2 => by simp)
    (h.hyps (F := η.elim x.1 x.2) rfl hl hok he.args hD hxl h8 (fun x hx D hD' => h9 x hx D (hDb D hD')) hv' (fun _ => rfl) h11 h12 h13 h14) h10
  obtain ⟨e, X, h15, h16⟩ := hm.sim h.env hA .nil hsim
  refine ⟨x, e, X, hx, hf, ?_, ?_, h16⟩
  · rw [← h4]; exact h.ctorTerm h2 h3
  · rw [trClosed, ite_eq_left ⟨hlv, hn⟩]; exact h15

end Soulgem
