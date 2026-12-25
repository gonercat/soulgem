module

public import Soulgem.Theory.Blocks.SameBinders
public import Soulgem.Theory.Blocks.Groups

/-! The check that a record spells a skeleton, and `Exact` from it. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig}

theorem go_isSome_of_cut {ℓ : Nat} (I : Interp ζ ℓ) {l : RawLevel} : ∀ {k : Nat} {r g : Tree} {n : Nat} {v : Val ζ ℓ n}
    {bv : List (Expr ζ ℓ n)} {e}, r.cut k = some (g, .sort l) → go I v bv g = some e → ∃ e', go I v bv r = some e'
  | 0, _, _, _, _, _, _, h, _ => by cases h; exact ⟨_, rfl⟩
  | k + 1, r, g, n, v, bv, e, h, hr => by
    cases r with
    | pi A b =>
      obtain ⟨⟨g', u⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨A', h3, b', h4, _⟩ := hr
      obtain ⟨b'', h5⟩ := go_isSome_of_cut I h1 h4
      exact ⟨.forallE A' b'', by simp [go, h3, h5]⟩
    | _ => cases h

theorem go_of_cut {ℓ : Nat} (I : Interp ζ ℓ) {l : RawLevel} {k : Nat} {r g : Tree} {n : Nat} {v : Val ζ ℓ n}
    {bv : List (Expr ζ ℓ n)} {Δ : Ctx ζ ℓ n (n + k)} (h : r.cut k = some (g, .sort l)) (hg : go I v bv g = some (Δ.pi .prop)) :
    go I v bv r = some (Δ.pi (.sort (l.eval I.lv))) := by
  obtain ⟨e, h1⟩ := go_isSome_of_cut I h hg
  obtain ⟨Δ', h2, rfl⟩ := go_cut I h h1
  obtain ⟨rfl, _⟩ := pi_inj (Option.some.inj (h2.symm.trans hg))
  exact h1

namespace Skel

variable (S : Skel) (b : RawBlock)

def pars : List (Nat × Tree) := S.params.map Prod.fst

def lvls : List RawLevel := S.lps.map .param

def spellsType (t : IndType) (ix : List (Nat × Tree)) : Bool :=
  match (t.type.cut S.params.length).bind fun x => x.2.cut ix.length with
  | some (g, .sort l) => g.levelsIn t.params && decide (g.unbind t.params S.lvls ([]) S.pars.reverse ix = some (.sort .zero)) &&
      decide (l.subst t.params S.lvls = S.level)
  | _ => true

def spellsCtor (k : Ctor) (x : Nat × Tree) (C : RCtor) : Bool :=
  match k.type.cut S.params.length with
  | some (_, r) =>
    let r' := r.own (b.types.map (·.name)) k.params S.params.length S.params.length
    r'.levelsIn k.params && decide (r'.unbind k.params S.lvls S.own S.pars.reverse (C.fields.map Prod.fst) =
      some ((toAtom x).apps C.targets)) && decide (∀ y ∈ S.own, y ∉ C.fields.map Prod.fst)
  | none => false

def spellsParams (t : IndType) : Bool :=
  match t.type.cut S.params.length with
  | some (f, _) => f.levelsIn t.params && decide (f.unbind t.params S.lvls ([]) ([]) S.pars = some (.sort .zero))
  | none => false

def spells : Bool :=
  decide (S.lps.Nodup ∧ b.types.length = S.types.length ∧ S.own.length = S.types.length ∧ (S.pars ++ S.own).Nodup) &&
  b.types.all (fun t => decide (t.params.Nodup ∧ t.params.length = S.lps.length)) &&
  b.ctors.all (fun k => decide (k.params.Nodup ∧ k.params.length = S.lps.length)) &&
  (b.types.head?.all S.spellsParams) &&
  (List.range b.types.length).all fun s => match b.types[s]?, S.types[s]?, S.own[s]? with
    | some t, some T, some x => S.spellsType t (T.indices.map Prod.fst) &&
      (List.range T.ctors.length).all fun c => match (b.ctorsOf t.name)[c]?, T.ctors[c]? with
        | some k, some C => S.spellsCtor b k x C
        | none, _ => true
        | _, none => false
    | _, _, _ => false

variable {S b} {J : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem ReadsAt.nparams (h : S.ReadsAt Φ E pl J vP vT) : S.params.length = ι.nparams := by
  have := h.params.length
  simpa using this.symm

def ixOf (S : Skel) (s : Nat) : List (Nat × Tree) := ((S.types[s]?).map fun T => T.indices.map Prod.fst).getD []

def ctorOf (S : Skel) (s c : Nat) : RCtor := (((S.types[s]?).bind fun T => T.ctors[c]?)).getD ⟨[], [], []⟩

theorem ReadsAt.ix (h : S.ReadsAt Φ E pl J vP vT) (s : Fin ι.nsorts) :
    ∃ v', ReadsTele (S.int Φ E pl ι.nlevels) vP (S.ixOf s.val).reverse v' (J.indices s) := by
  obtain ⟨T, hT⟩ : ∃ T, S.types[s.val]? = some T := ⟨_, List.getElem?_eq_getElem (h.types.symm ▸ s.isLt)⟩
  have e : S.ixOf s.val = T.indices.map Prod.fst := by simp [ixOf, hT]
  rw [e]
  exact h.indices s T hT

theorem ReadsAt.nindices (h : S.ReadsAt Φ E pl J vP vT) (s : Fin ι.nsorts) : (S.ixOf s.val).length = ι.nindices s := by
  obtain ⟨v', h1⟩ := h.ix s
  have := h1.length
  rw [List.length_reverse] at this
  omega

theorem spells_type (hb : S.spells b = true) {s : Nat} {t} (ht : b.types[s]? = some t) :
    ∃ T x, S.types[s]? = some T ∧ S.own[s]? = some x ∧ S.spellsType t (S.ixOf s) = true ∧
      ∀ (c : Nat) k C, (b.ctorsOf t.name)[c]? = some k → T.ctors[c]? = some C → S.spellsCtor b k x C = true := by
  simp only [spells, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hb
  have hs := hb.2 s (List.getElem?_eq_some_iff.mp ht).1
  rw [ht] at hs
  cases hT : S.types[s]? with
  | none => rw [hT] at hs; cases hs
  | some T =>
    cases hx : S.own[s]? with
    | none => rw [hT, hx] at hs; cases hs
    | some x =>
      rw [hT, hx] at hs
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs
      refine ⟨T, x, rfl, rfl, by simpa [ixOf, hT] using hs.1, fun c k C hk hC => ?_⟩
      have := hs.2 c (List.getElem?_eq_some_iff.mp hC).1
      rw [hk, hC] at this
      exact this

theorem ReadsAt.spells (h : S.ReadsAt Φ E pl J vP vT) (hb : S.spells b = true)
    (ha : (∀ t ∈ b.types, t.type.atoms = ∅) ∧ ∀ k ∈ b.ctors, k.type.atoms = ∅ ∧ k.type.levelsIn k.params)
    (hn : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → (b.ctorsOf t.name).length = ι.nctors s) :
    Spells b ι S.lps S.pars S.own S.level (fun s => S.ixOf s.val) (fun s c => (S.ctorOf s.val c.val).fields.map Prod.fst)
      (fun s c => (S.ctorOf s.val c.val).targets) ∧
    ∀ s : Fin ι.nsorts, ∀ c : Fin (ι.nctors s), ∀ x ∈ S.own, x ∉ (S.ctorOf s.val c.val).fields.map Prod.fst := by
  have hb' := hb
  simp only [Skel.spells, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨⟨⟨p1, p2, p3, p4⟩, p5⟩, p6⟩, p7⟩, _⟩ := hb'
  have hct (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : ∃ T, S.types[s.val]? = some T ∧ T.ctors[c.val]? = some (S.ctorOf s.val c.val) := by
    obtain ⟨T, hT⟩ : ∃ T, S.types[s.val]? = some T := ⟨_, List.getElem?_eq_getElem (h.types.symm ▸ s.isLt)⟩
    obtain ⟨C, hC⟩ : ∃ C, T.ctors[c.val]? = some C := ⟨_, List.getElem?_eq_getElem ((h.nctors s T hT).symm ▸ c.isLt)⟩
    exact ⟨T, hT, by simp [ctorOf, hT, hC]⟩
  refine ⟨⟨⟨p1, h.lps⟩, p2.trans h.types, ⟨p4, by simpa [pars] using h.nparams, p3.trans h.types⟩, ⟨fun t ht => ?_, fun k hk => ?_⟩,
    fun t ht => ?_, fun s t f r g l ht hc hg => ?_, fun s c t k ht hk => ?_⟩, fun s c x hx => ?_⟩
  · exact ⟨(p5 t ht).1, (p5 t ht).2.trans h.lps, ha.1 t ht⟩
  · exact ⟨(p6 k hk).1, (p6 k hk).2.trans h.lps, (ha.2 k hk).2, (ha.2 k hk).1⟩
  · rw [List.head?_eq_getElem?, ht] at p7
    simp only [Option.all_some, spellsParams, h.nparams] at p7
    cases hc : t.type.cut ι.nparams with
    | none => rw [hc] at p7; cases p7
    | some x =>
      rw [hc] at p7
      simp only [Bool.and_eq_true, decide_eq_true_eq] at p7
      exact ⟨_, _, rfl, p7⟩
  · obtain ⟨T, x, _, _, q1, _⟩ := spells_type hb ht
    simp only [spellsType, h.nparams, hc, Option.bind_some, h.nindices, hg, Bool.and_eq_true, decide_eq_true_eq] at q1
    exact ⟨q1.1.1, q1.1.2, q1.2⟩
  · obtain ⟨T, x, q1, q2, _, q3⟩ := spells_type hb ht
    obtain ⟨T', q4, q5⟩ := hct s c
    cases q1.symm.trans q4
    have q6 := q3 c.val k _ hk q5
    simp only [spellsCtor, h.nparams] at q6
    cases hc : k.type.cut ι.nparams with
    | none => rw [hc] at q6; cases q6
    | some y =>
      rw [hc] at q6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q6
      exact ⟨_, _, x, rfl, q2, q6.1.1, q6.1.2⟩
  · obtain ⟨t, ht⟩ : ∃ t, b.types[s.val]? = some t := ⟨_, List.getElem?_eq_getElem (by rw [p2, h.types]; exact s.isLt)⟩
    obtain ⟨T, y, q1, q2, _, q3⟩ := spells_type hb ht
    obtain ⟨T', q4, q5⟩ := hct s c
    cases q1.symm.trans q4
    obtain ⟨k, hk⟩ : ∃ k, (b.ctorsOf t.name)[c.val]? = some k := ⟨_, List.getElem?_eq_getElem ((hn s t ht).symm ▸ c.isLt)⟩
    have q6 := q3 c.val k _ hk q5
    simp only [spellsCtor] at q6
    split at q6
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at q6
      exact q6.2 x hx
    · cases q6

theorem ReadsAt.exact (h : S.ReadsAt Φ E pl J vP vT) (hb : S.spells b = true)
    (ha : (∀ t ∈ b.types, t.type.atoms = ∅) ∧ ∀ k ∈ b.ctors, k.type.atoms = ∅ ∧ k.type.levelsIn k.params)
    (hn : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → (b.ctorsOf t.name).length = ι.nctors s)
    (htypes : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → ∃ f r A, t.type.cut ι.nparams = some (f, r) ∧
      readAt Φ E pl t.params noVal (paramVars ι.nparams 0) r = some A ∧ E[J.params] ⊢ A ≡ (J.indices s).pi (.sort J.level) typ)
    (hsame : ∀ k ∈ b.ctors, SameParams Φ E pl J k.params k.type) : Exact Φ E pl b J := by
  obtain ⟨h1, h2⟩ := h.spells hb ha hn
  refine h1.exact h.params (fun s => ?_) h.level h.own (fun s c => ?_) h2 htypes hsame
  · exact h.ix s
  · obtain ⟨T, hT⟩ : ∃ T, S.types[s.val]? = some T := ⟨_, List.getElem?_eq_getElem (h.types.symm ▸ s.isLt)⟩
    obtain ⟨C, hC⟩ : ∃ C, T.ctors[c.val]? = some C := ⟨_, List.getElem?_eq_getElem ((h.nctors s T hT).symm ▸ c.isLt)⟩
    obtain ⟨v, e1, e2, _⟩ := h.ctors s c T C hT hC
    have e : S.ctorOf s.val c.val = C := by simp [ctorOf, hT, hC]
    rw [e]
    exact ⟨v, e1, e2⟩

theorem ReadsAt.type_spelled (h : S.ReadsAt Φ E pl J vP vT) (hb : S.spells b = true)
    (ha : (∀ t ∈ b.types, t.type.atoms = ∅) ∧ ∀ k ∈ b.ctors, k.type.atoms = ∅ ∧ k.type.levelsIn k.params)
    (hn : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → (b.ctorsOf t.name).length = ι.nctors s)
    (hJ : InductiveWF E J) {s : Fin ι.nsorts} {t} (ht : b.types[s.val]? = some t) {f r g l}
    (hc : t.type.cut ι.nparams = some (f, r)) (hg : r.cut (ι.nindices s) = some (g, .sort l)) (hl : r.levelsIn t.params) :
    readAt Φ E pl t.params noVal (paramVars ι.nparams 0) r = some ((J.indices s).pi (.sort J.level)) := by
  obtain ⟨h1, _⟩ := h.spells hb ha hn
  obtain ⟨p1, p2, p3⟩ := h1.levels.1 t (List.mem_of_getElem? ht)
  obtain ⟨q1, q2, q3⟩ := h1.spelled s t f r g l ht hc hg
  have hR := renames_levelAt (Φ := Φ) (E := E) (pl := pl) p1 p2 h1.lpsOK.1 h1.lpsOK.2
  obtain ⟨v, h2⟩ := h.ix s
  have ha2 := Tree.cut_rest_atoms hc p3
  have h3 := (Tree.unbind_sound q2).reads hR q1 (h1.agrees_params h.params g (Tree.cut_atoms hg ha2)) h2 rfl
  rw [readAt, ite_eq_left ⟨hl, p1, p2⟩, go_of_cut _ hg h3]
  have h4 : (l.subst t.params (S.lps.map .param)).eval (levelAt S.lps : Name → Level ι.nlevels) = _ := hR.lv l (Tree.cut_levelsIn hg hl)
  rw [q3, h.level] at h4
  rw [h4]

end Skel

end Soulgem
