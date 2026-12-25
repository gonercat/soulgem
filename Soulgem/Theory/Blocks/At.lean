module

public import Soulgem.Theory.Blocks.RuleOf
public import Soulgem.Theory.Blocks.Members

/-! A record reads at the entry of its block, from the skeleton and raw conditions. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {ι : IndSig} {E : Env ζ} {pl : Place}

def IndType.predicative (t : IndType) : Bool :=
  match t.flags with
  | .v320 i _ _ _ _ => !i
  | _ => false

theorem FlagsOK.proofFields {I : Inductive ζ ι} {b : RawBlock} {t : IndType} {s : Fin ι.nsorts} (h : FlagsOK E I b t s)
    (ht : t.predicative = true) (hz : I.level = .zero) : ProofFields E I := by
  unfold FlagsOK at h
  unfold IndType.predicative at ht
  split at h
  · next e => simp [e] at ht
  · next i _ _ _ _ e =>
    rw [e] at ht
    obtain rfl : i = false := by simpa using ht
    exact h.2.2.2.2.2.2.2 hz

namespace Skel

variable (S : Skel)

def Below (l : RawLevel) : Prop := l.eval (levelAt S.lps : Name → Level S.lps.length) ≤ S.level.eval (levelAt S.lps)

def Small (s : Nat) : Prop :=
  ∃ T C, S.types[s]? = some T ∧ T.ctors = [C] ∧ T.indices = [] ∧ ∀ y ∈ C.fields, S.Below y.2

def Large : Prop :=
  .one ≤ S.level.eval (levelAt S.lps : Name → Level S.lps.length) ∨ S.insts = [] ∧ S.types.length = 1 ∧
    ∀ T ∈ S.types, T.ctors.length ≤ 1 ∧ ∀ C ∈ T.ctors, (C.fields.map Prod.fst).Nodup ∧
      ∀ y ∈ C.fields, S.Below y.2 ∨ Tree.atom y.1.1 y.1.2 ∈ C.targets

/-- Lean 4.38 lets the recursors into every sort; `e`: the eta flag or `isK`. -/
def DataElim (e : Bool) : Prop :=
  .one ≤ S.level.eval (levelAt S.lps : Name → Level S.lps.length) ∨ S.insts = [] ∧ S.types.length = 1 ∧
    ∀ T ∈ S.types, T.ctors = [] ∨ ∃ C, T.ctors = [C] ∧ e = true

def Proofs : Prop :=
  S.level.eval (levelAt S.lps : Name → Level S.lps.length) = .zero → ∀ T ∈ S.types, ∀ C ∈ T.ctors, ∀ y ∈ C.fields,
    y.2.eval (levelAt S.lps : Name → Level S.lps.length) = .zero

def ProofsIn (Φ : Table) : Prop :=
  S.Proofs ∧ (S.level.eval (levelAt S.lps : Name → Level S.lps.length) = .zero → ∀ J ∈ S.insts, ∀ b', Φ.decl J.head = some (.block b') →
    ∃ t ∈ b'.types, t.predicative = true)

variable {S} {I : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem Parts.below (h : S.Parts Φ E pl I vP vT) (l : RawLevel) : S.Below l ↔ l.eval (levelAt S.lps) ≤ I.level := by
  rw [← h.level]
  unfold Below
  rw [h.lps]

theorem Parts.nindices (h : S.Parts Φ E pl I vP vT) {s : Fin ι.nsorts} {T} (hT : S.types[s.val]? = some T) :
    T.indices.length = ι.nindices s := by
  obtain ⟨_, h1⟩ := h.indices s T hT
  have := h1.length
  simpa using this.symm

theorem Parts.nfields (h : S.Parts Φ E pl I vP vT) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {T C} (hT : S.types[s.val]? = some T)
    (hC : T.ctors[c.val]? = some C) : C.fields.length = ι.nfields s c := by
  obtain ⟨_, h1, _⟩ := h.ctors s c T C hT hC
  have := h1.length
  simpa using this.symm

theorem Parts.type (h : S.Parts Φ E pl I vP vT) (s : Fin ι.nsorts) : ∃ T, S.types[s.val]? = some T :=
  ⟨_, List.getElem?_eq_getElem (h.types.symm ▸ s.isLt)⟩

theorem Parts.ctor (h : S.Parts Φ E pl I vP vT) {s : Fin ι.nsorts} {T} (hT : S.types[s.val]? = some T) (c : Fin (ι.nctors s)) :
    ∃ C, T.ctors[c.val]? = some C :=
  ⟨_, List.getElem?_eq_getElem ((h.nctors s T hT).symm ▸ c.isLt)⟩

theorem Parts.small_iff (h : S.Parts Φ E pl I vP vT) (s : Fin ι.nsorts) : S.Small s.val ↔ SmallFields I s := by
  constructor
  · rintro ⟨T, C, h1, h2, h3, h4⟩
    refine ⟨by rw [← h.nctors s T h1, h2]; rfl, by rw [← h.nindices h1, h3]; rfl, fun c f => ?_⟩
    obtain ⟨C', h5⟩ := h.ctor h1 c
    have h6 := List.mem_of_getElem? h5
    rw [h2, List.mem_singleton] at h6
    subst h6
    have h7 : f.val < C'.fields.length := by rw [h.nfields h1 h5]; exact f.isLt
    obtain ⟨_, _, _, h8⟩ := h.ctors s c T C' h1 h5
    rw [← h8 f _ (List.getElem?_eq_getElem h7)]
    exact (h.below _).mp (h4 _ (List.getElem_mem h7))
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨T, h4⟩ := h.type s
    obtain ⟨C, h5⟩ := List.length_eq_one_iff.mp ((h.nctors s T h4).trans h1)
    refine ⟨T, C, h4, h5, List.eq_nil_of_length_eq_zero ((h.nindices h4).trans h2), fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have h6 : T.ctors[(⟨0, by omega⟩ : Fin (ι.nctors s)).val]? = some C := by simp [h5]
    obtain ⟨_, _, _, h8⟩ := h.ctors s _ T C h4 h6
    rw [h.below, h8 ⟨i, by rw [← h.nfields h4 h6]; exact hi⟩ _ (List.getElem?_eq_getElem hi)]
    exact h3 _ _

theorem Parts.large (h : S.Parts Φ E pl I vP vT) (hr : ι.elim = true) (hl : S.Large) : I.LargeElim := by
  refine ⟨hr, ?_⟩
  rcases hl with h1 | ⟨h1, h2, h3⟩
  · refine .inl ?_
    rw [← h.level]
    rwa [h.lps] at h1
  · refine .inr ⟨by rw [← h.ninsts, h1]; rfl, by rw [← h.types, h2], fun s c₁ c₂ => ?_, fun s c f => ?_⟩
    · obtain ⟨T, h4⟩ := h.type s
      have h5 := (h3 T (List.mem_of_getElem? h4)).1
      rw [h.nctors s T h4] at h5
      ext; omega
    · obtain ⟨T, h4⟩ := h.type s
      obtain ⟨C, h5⟩ := h.ctor h4 c
      obtain ⟨h6, h7⟩ := (h3 T (List.mem_of_getElem? h4)).2 C (List.mem_of_getElem? h5)
      have h8 : f.val < C.fields.length := by rw [h.nfields h4 h5]; exact f.isLt
      obtain ⟨v', g1, g2, g3⟩ := h.ctors s c T C h4 h5
      refine (h7 _ (List.getElem_mem h8)).imp (fun h9 => ?_) fun h9 => ?_
      · rw [← g3 f _ (List.getElem?_eq_getElem h8)]
        exact (h.below _).mp h9
      · obtain ⟨i, hi, h10⟩ := List.getElem_of_mem h9
        unfold ReadsArgs at g2
        have hi' : i < ι.nindices s := lt_of_lt_of_eq hi (g2.length_eq.trans List.length_ofFn)
        have g4 := g2.get hi (by simpa using hi')
        simp only [List.get_eq_getElem, List.getElem_ofFn, h10, go] at g4
        obtain ⟨x, g5, g6⟩ := g1.pushed.get (List.nodup_reverse.mpr h6) f
        have h11 : C.fields.length = ι.nfields s c := h.nfields h4 h5
        have h12 : f.val < ι.types.nfields s c := f.isLt
        have h13 : ι.nfields s c = ι.types.nfields s c := rfl
        rw [List.getElem?_reverse (by rw [List.length_map]; omega), List.getElem?_map] at g5
        have e : (C.fields.map Prod.fst).length - 1 - (ι.nfields s c - 1 - f.val) = f.val := by
          rw [List.length_map]
          omega
        rw [e, List.getElem?_eq_getElem h8] at g5
        cases g5
        exact ⟨⟨i, hi'⟩, Option.some.inj (g4.symm.trans g6)⟩

theorem Parts.proofs (h : S.Parts Φ E pl I vP vT) (hp : S.Proofs) (hz : I.level = .zero) (s c f) : I.types.fieldLevel s c f = .zero := by
  obtain ⟨T, h1⟩ := h.type s
  obtain ⟨C, h2⟩ := h.ctor h1 c
  obtain ⟨_, _, _, h3⟩ := h.ctors s c T C h1 h2
  have h4 : f.val < C.fields.length := by rw [h.nfields h1 h2]; exact f.isLt
  rw [← h3 f _ (List.getElem?_eq_getElem h4)]
  have := hp (by rw [← h.level] at hz; rwa [h.lps]) T (List.mem_of_getElem? h1) C (List.mem_of_getElem? h2) _ (List.getElem_mem h4)
  rwa [h.lps] at this

theorem Parts.proofFields (h : S.Parts Φ E pl I vP vT) (hE : Builds (theBlocks Φ) E pl) (hI : InductiveWF E I) (hp : S.ProofsIn Φ)
    (hb : ∀ J ∈ S.insts, ∃ b', Φ.decl J.head = some (.block b')) (hz : I.level = .zero) : ProofFields E I
  | none => h.proofs hp.1 hz
  | some g => fun s c f => by
    have hg : g.val < S.insts.length := by rw [h.ninsts]; exact g.isLt
    obtain ⟨b', h1⟩ := hb _ (List.getElem_mem hg)
    obtain ⟨ι', η', h2, h3, _⟩ := hE.reads (h.insts g _ (List.getElem?_eq_getElem hg)).1 h1
    rw [Sigs.lookup_position] at h2
    cases h2
    obtain ⟨t, ht, h4⟩ := hp.2 (by rw [← h.level] at hz; rwa [h.lps]) _ (List.getElem_mem hg) b' h1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have h5 := h3.flags ⟨j, by rw [← h3.shape.types]; exact hj⟩ _ (List.getElem?_eq_getElem hj)
    exact (((hE.envWF.entryWF (I.inst g).head).block : InductiveWF E ((I.inst g).block E)).levelOK s c f).inst_zero (fun h6 => by
      have h7 : ((I.inst g).block E).types.fieldLevel s c f = .zero := h5.proofFields h4 h6 none s c f
      rw [h7]; rfl) ((hI.levels g).trans hz)

theorem Parts.data (h : S.Parts Φ E pl I vP vT) {e : Bool} (hd : S.DataElim e) : Soulgem.DataElim I e := by
  rcases hd with h1 | ⟨h1, h2, h3⟩
  · refine .inl ?_
    rw [← h.level]
    rwa [h.lps] at h1
  · refine .inr ⟨by rw [← h.types, h2], by rw [← h.ninsts, h1]; rfl, fun s => ?_⟩
    obtain ⟨T, h4⟩ := h.type s
    have hn := h.nctors s T h4
    rcases h3 T (List.mem_of_getElem? h4) with h5 | ⟨C, h5, h6⟩
    · exact .inl (by rw [← hn, h5]; rfl)
    · exact .inr ⟨by rw [← hn, h5]; rfl, h6⟩

end Skel

def RecAll (S : Skel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) (ι : IndSig) (R : Recursor) : Prop :=
  ∃ (k : ι.Cls) (ls : List RawLevel) (u : RawLevel) (C : Nat × Nat → Tree) (xP xC xM : List (Nat × Tree)) (dP dC dM : List Tree) (R₀ : Tree)
    (rn : Nat × Nat → Name), rn (clsNo k) = R.name ∧ RecNames b ι R.params.length rn ∧ recRaw S.lps.length R.params = some (ls, u) ∧
    (R.params.length = S.lps.length + 1 → S.Large) ∧
    (R.nparams = ι.nparams ∧ R.nmotives = ι.nmotives ∧ R.nminors = ι.nminors ∧ R.nindices = ι.ar k) ∧
    TopSyn S Φ b A ι ls u C xP xC xM dP dC dM ∧ RecSyn S Φ b A k ls xP xC xM dP dC dM R₀ ∧ Sim A R₀ R.type ∧
    (R.k = true → S.level.eval (levelAt S.lps : Name → Level S.lps.length) = .zero ∧ ι.nmotives = 1 ∧ (ι.sigOf k.1).nctors k.2 = 1 ∧
      ∀ c, (ι.sigOf k.1).nfields k.2 c = 0) ∧
    (R.rules.length = (ι.sigOf k.1).nctors k.2 ∨ R.rules = [] ∧ R.params.length = S.lps.length) ∧
    ∀ (i : Nat) r, R.rules[i]? = some r → ∃ (h : i < (ι.sigOf k.1).nctors k.2) (T : Tree), let c : Fin _ := ⟨i, h⟩
      RuleSyn S Φ b k c ls xP xC xM dP dC dM rn (R.params.map .param) r.ctor T ∧ Sim A T r.rhs ∧ r.rhs.levelsIn R.params ∧
      r.nfields = (ι.sigOf k.1).nfields k.2 c

def FlagsSyn (S : Skel) (Φ : Table) (b : RawBlock) (s : Nat) (t : IndType) (nf : Prop) : Prop :=
  match t.flags with
  | .v310 _ => S.eta.getD s false = true ↔ t.isRec = false ∧ S.Small s
  | .v320 i k p e l => S.eta.getD s false = e ∧ (e = true → p = true ∧ b.types.length = 1 ∧ t.isRec = false) ∧ (p = true → S.Small s) ∧
      (k = true → nf) ∧ (l = true → S.DataElim (e || k)) ∧
      (if i then S.level.eval (levelAt S.lps : Name → Level S.lps.length) = .zero ∧ p = false ∧ l = false else S.ProofsIn Φ)

structure _root_.Soulgem.RawBlock.LargeOK (b : RawBlock) : Prop where
  types : ∀ t ∈ b.types, b.isLarge = match t.flags with | .v310 _ => none | .v320 _ _ _ _ l => some l
  recs : ∀ R ∈ b.recs, R.params.length = b.params.length + 1 → b.isLarge ≠ some false

structure AtSyn (S : Skel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) (ι : IndSig) : Prop where
  vars : (S.params.map Prod.fst ++ S.own).Nodup
  lps : S.lps.Nodup
  insts : S.InstLevels
  ownLevels : ∀ x ∈ S.own, x.2.levelsIn S.lps
  blocks : ∀ J ∈ S.insts, ∃ b', Φ.decl J.head = some (.block b')
  levels : b.LevelsOK
  closed : ∀ m ∈ b.members, m.type.atoms = ∅
  nlevels : b.params.length = S.lps.length
  nparams : b.nparams = S.params.length
  ntypes : b.types.length = S.types.length
  nested : b.types.length + b.nnested = ι.nmotives
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  types : ∀ (s : Nat) t T, b.types[s]? = some t → S.types[s]? = some T → t.nindices = T.indices.length ∧
    (b.ctorsOf t.name).length = T.ctors.length ∧ ∀ (c : Nat) k C, (b.ctorsOf t.name)[c]? = some k → T.ctors[c]? = some C →
      k.nfields = C.fields.length ∧ ∃ g as, k.type.cut (S.params.length + C.fields.length) = some (g, Tree.apps (.const t.name (k.params.map .param)) as)
  ctors : ∀ k ∈ b.ctors, ∃ t ∈ b.types, k.induct = t.name
  flags : ∀ (s : Nat) t T, b.types[s]? = some t → S.types[s]? = some T → FlagsSyn S Φ b s t
    (S.level.eval (levelAt S.lps : Name → Level S.lps.length) = .zero ∧ ∃ C, T.ctors = [C] ∧ C.fields = [])
  recs : ∀ R ∈ b.recs, RecAll S Φ b A ι R
  large : b.LargeOK

variable {S : Skel} {b : RawBlock} {A : Name → Nat → Prop} {I : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams}
  {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem Skel.Parts.nparams (h : S.Parts Φ E pl I vP vT) : S.params.length = ι.nparams := by
  have := h.params.length
  simpa using this.symm

theorem AtSyn.shape (hs : AtSyn S Φ b A ι) (h : S.Parts Φ E pl I vP vT) : Shape b ι := by
  refine ⟨hs.nlevels.trans h.lps, hs.nparams.trans h.nparams, hs.ntypes.trans h.types, hs.nested, hs.isRec, fun s t ht => ?_⟩
  obtain ⟨T, hT⟩ := h.type s
  obtain ⟨h1, h2, h3⟩ := hs.types s t T ht hT
  refine ⟨h1.trans (h.nindices hT), h2.trans (h.nctors s T hT), fun c k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.ctor hT c
  obtain ⟨h4, h5⟩ := h3 c k C hk hC
  rw [h.nfields hT hC, h.nparams] at h5
  exact ⟨h4.trans (h.nfields hT hC), h5⟩

theorem AtSyn.flagsOK (hs : AtSyn S Φ b A ι) (h : S.Parts Φ E pl I vP vT) (hE : Builds (theBlocks Φ) E pl) (hI : InductiveWF E I)
    (hr : ι.RightsOK b) (s : Fin ι.nsorts) (t) (ht : b.types[s.val]? = some t) :
    FlagsOK E I b t s := by
  obtain ⟨T, hT⟩ := h.type s
  have h1 := hs.flags s t T ht hT
  unfold FlagsSyn at h1
  have he := hs.large.types t (List.mem_of_getElem? ht)
  have hp := hr.2 s t ht
  unfold FlagsOK
  rw [h.eta s, hr.1]
  split at h1
  · next e => simp only [e] at he hp ⊢; exact ⟨by rw [h1, h.small_iff], hp, by rw [he]; rfl⟩
  · next e =>
    simp only [e] at he hp ⊢
    obtain ⟨h2, h3, h4, h5, h6, h8⟩ := h1
    refine ⟨h2, hp, by rw [he]; rfl, h3, fun hp => (h.small_iff s).mp (h4 hp), fun hk => ?_, fun hl => h.data (h6 hl), ?_⟩
    swap
    · split at h8
      · next hi => rw [ite_eq_left hi, ← h.level]; rwa [h.lps] at h8
      · next hi => rw [ite_eq_right hi]; exact h.proofFields hE hI h8 hs.blocks
    obtain ⟨h6, C, h7, h8⟩ := h5 hk
    refine ⟨by rw [← h.level]; rwa [h.lps] at h6, by rw [← h.nctors s T hT, h7]; rfl, fun c => ?_⟩
    obtain ⟨C', h9⟩ := h.ctor hT c
    have h10 := List.mem_of_getElem? h9
    rw [h7, List.mem_singleton] at h10
    subst h10
    rw [← h.nfields hT h9, h8]; rfl

theorem AtSyn.readsAt (hs : AtSyn S Φ b A ι) {c : Name} (hd : Φ.decl c = some (.block b)) (hE : Builds (theBlocks Φ) E pl) (hn : pl c = none)
    (h : S.ReadsAt Φ E pl I vP vT) (hI : InductiveWF E I) (hr : ι.RightsOK b) (hx : Exact Φ E pl b I)
    (hPt : ∀ t ∈ b.types, SameParams Φ E pl I t.params t.type) (hPk : ∀ k ∈ b.ctors, SameParams Φ E pl I k.params k.type)
    (hA : ∀ {ℓ : Nat} (lv : Name → Level ℓ), Annots (E.snoc (.inductive I))
      (interp (blockTerms Φ) (E.snoc (.inductive I)) (Function.update pl c (some E.size)) lv) A) :
    ReadsAt Φ (E.snoc (.inductive I)) (Function.update pl c (some E.size)) b .here := by
  have hp := h.toParts
  have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE.envWF (.inductive hI)
  have hclosed : ∀ t ∈ b.types, ∀ k ∈ b.ctorsOf t.name, k.type.atoms = ∅ := fun t _ k hk =>
    hs.closed k.toConst (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_mem_filter (show k ∈ b.ctors.filter _ from hk)))))
  have hent := Entered.here hE.envWF hI hd hx hn (hs.ntypes.trans h.types) hclosed
  have hη : ((E.snoc (.inductive I)).get (Head.here (sig := .inductive ι))).block = I.map (Sigs.Prefix.step .refl) := by
    rw [Env.get_here, Entry.block_map]; rfl
  have hst : S.Stands Φ E pl I (E.snoc (.inductive I)) (Function.update pl c (some E.size)) b .here := by
    refine ⟨⟨vP, vT, hp, h.forms⟩, hs.vars, hs.lps, hs.insts, hs.ownLevels, update_mono hn, ⟨.step .refl, hη⟩, ⟨c, hent⟩, fun J hJ => ?_, hE'⟩
    obtain ⟨b', h1⟩ := hs.blocks J hJ
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hJ
    have h2 := (h.insts ⟨g, by rw [← h.ninsts]; exact hg⟩ _ (List.getElem?_eq_getElem hg)).1
    obtain ⟨ι', η', h3⟩ := hE.entered h1 (by rw [h2]; rfl)
    exact ⟨b', ι', _, h1, h3.snoc _ hn⟩
  have hnm := Φ.names_nodup hd
  have len {ps : List Name} {t : Tree} (h1 : SameParams Φ E pl I ps t) : ps.length = ι.nlevels := by
    obtain ⟨_, _, _, _, h2, _⟩ := h1
    unfold readAt at h2
    split at h2
    · next h3 => exact h3.2.2
    · cases h2
  have elim (R) (hR : R ∈ b.recs) (h2 : R.params.length = ι.nlevels + 1) : ι.elim = true := by
    have h3 := hs.large.recs R hR (by rw [h2, hs.nlevels, h.lps])
    rw [hr.1]
    match h4 : b.isLarge, h3 with
    | none, _ | some true, _ => rfl
    | some false, h3 => exact absurd rfl h3
  have allowed {R : Recursor} (hR : R ∈ b.recs) (h1 : R.params.length = S.lps.length + 1 → S.Large) {x} (hx : recLevels ι R.params.length = some x) :
      ((E.snoc (.inductive I)).get (Head.here (sig := .inductive ι))).block.RecAllowed x.2 :=
    recLevels_allowed hx fun h2 => by rw [hη]; exact (h.large (elim R hR h2) (h1 (by rw [h.lps]; exact h2))).map _
  refine ⟨hs.shape hp, fun s t ht => ?_, fun m hm => ?_, fun R hR => ?_⟩
  · rw [hη]
    exact (hs.flagsOK hp hE hI hr s t ht).map (.step .refl)
  · have hl := hs.levels m hm
    rcases List.mem_append.mp hm with hm' | hm'
    · rcases List.mem_append.mp hm' with hm' | hm'
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm'
        obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem ht
        have h1 := List.getElem?_eq_getElem hs'
        let s' : Fin ι.nsorts := ⟨s, by rw [← h.types, ← hs.ntypes]; exact hs'⟩
        obtain ⟨T, h2, h3⟩ := hx.type_member (.step .refl) (update_mono hn) hE.envWF hE' hI hη (s := s') h1 (hPt _ ht)
        obtain ⟨t', A', h4, h5, h6⟩ := closed_member (len (hPt _ ht)) ⟨hl.2, hl.1⟩ h2 h3
        exact ⟨t', A', ((blockTerm_of hnm (p := .type s') (by simp only [Part.name]; erw [h1]; rfl) _ _).trans rfl).trans (congrArg some h4), h5, h6⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm'
        obtain ⟨t, ht, h0⟩ := hs.ctors k hk
        obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem ht
        have h1 := List.getElem?_eq_getElem hs'
        have hk' : k ∈ b.ctorsOf b.types[s].name := List.mem_filter.mpr ⟨hk, by simpa using h0⟩
        obtain ⟨j, hj, h7⟩ := List.getElem_of_mem hk'
        let s' : Fin ι.nsorts := ⟨s, by rw [← h.types, ← hs.ntypes]; exact hs'⟩
        let j' : Fin (ι.nctors s') := ⟨j, by rw [← ((hs.shape hp).ctors s' _ h1).2.1]; exact hj⟩
        have h8 : (b.ctorsOf b.types[s].name)[j'.val]? = some k := by rw [← h7]; exact List.getElem?_eq_getElem hj
        have hlk := len (hPk _ hk)
        obtain ⟨T, h2, h3⟩ := hx.ctor_member (.step .refl) (update_mono hn) hE' hη (s := s') (c := j') h1 h8 (hPk _ hk)
          (hs.ntypes.trans h.types) (hclosed _ ht k hk') fun s₂ t₂ ht₂ => by
            have h9 : (k.params.map RawLevel.param).map (·.eval (levelAt k.params)) = List.ofFn (Level.param : Fin ι.nlevels → Level ι.nlevels) := by
              refine List.ext_getElem (by simpa using hlk) fun i h1 h2 => ?_
              simp only [List.length_map] at h1
              have h10 : k.params.idxOf k.params[i] = i := hl.1.idxOf_getElem i h1
              simp only [List.length_ofFn] at h2
              simp [RawLevel.eval, levelAt, h10, h2]
            have h11 := hent.placed.type_const ht₂ h9
            rw [Expr.instL_param] at h11
            simpa [RawLevel.eval, Function.comp_def] using h11
        obtain ⟨t', A', h4, h5, h6⟩ := closed_member hlk ⟨hl.2, hl.1⟩ h2 h3
        refine ⟨t', A', ((blockTerm_of hnm (p := .ctor s' j') ?_ _ _).trans rfl).trans (congrArg some h4), h5, h6⟩
        simp only [Part.name]
        erw [h1]
        exact congrArg (Option.map fun x : Ctor => x.name) h8
    · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hm'
      obtain ⟨k, ls, u, C, xP, xC, xM, dP, dC, dM, R₀, rn, h1, h2, h3, h4, -, h5, h6, h7, -⟩ := hs.recs R hR
      rw [h.lps] at h3
      obtain ⟨x, g1, g2, g3⟩ := recRaw_eval hl.1 h3
      have hu := allowed hR h4 g1
      have hm := h6.matches hst (hA _) g2 (by rw [g3]; exact hu) h5
      rw [g3] at hm
      obtain ⟨e, X, g4, g5⟩ := hm.sim hE' (hA _) .nil h7
      have g6 := Head.recTerm_typed hE' x.1 x.2 (η := .here) hu k
      obtain ⟨w, g7⟩ := g6.regular
      refine ⟨_, e, (blockTerm_of hnm (p := .recr k) ((h2.has k).1.trans (congrArg some h1)) _ _).trans (h2.term g1 k), ?_, .defeqDF (g5.symm.retype hE' .nil g7) g6⟩
      rw [trClosed, ite_eq_left ⟨hl.2, hl.1⟩]
      exact g4
  · obtain ⟨k, ls, u, C, xP, xC, xM, dP, dC, dM, R₀, rn, h1, h2, h3, h4, ⟨n1, n2, n3, n4⟩, h5, h6, h7, hk, hc, h8⟩ := hs.recs R hR
    have hm : R.toConst ∈ b.members := List.mem_append_right _ (List.mem_map_of_mem hR)
    have hl := hs.levels _ hm
    rw [h.lps] at h3
    obtain ⟨x, g1, g2, g3⟩ := recRaw_eval hl.1 h3
    have hu := allowed hR h4 g1
    refine ⟨k, (h2.has k).1.trans (congrArg some h1), n1, n2, n3, n4, h6.major hst (hA _) g1 g2 g3 hu h5 h7 hl.2 (hs.closed _ hm), fun hz => ?_, h.lps ▸ hc, fun i r hr => ?_⟩
    · refine ⟨?_, (hk hz).2⟩
      have h9 := (hk hz).1
      rw [Env.get_here]
      show I.level = .zero
      rw [← h.level]
      rwa [h.lps] at h9
    obtain ⟨c', T, i1, i2, i3, i4⟩ := h8 i r hr
    exact ⟨c', i1.ok hst hl.1 (hA _) g1 g2 g3 hu h5 h2 i2 i3 i4⟩

end Soulgem
