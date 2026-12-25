module

public import Soulgem.Theory.Blocks.Hidden
public import Soulgem.Theory.Blocks.StdOf

/-! A record is checked when it spells a skeleton that is good. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig}

theorem Tree.cut_consts : ∀ {k : Nat} {t f r : Tree}, t.cut k = some (f, r) →
    f.consts Φ ⊆ t.consts Φ ∧ r.consts Φ ⊆ t.consts Φ
  | 0, _, _, _, h => by cases h; exact ⟨fun _ h => h.elim, fun _ h => h⟩
  | k + 1, t, f, r, h => by
    cases t with
    | pi A b =>
      obtain ⟨⟨g, u⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨h3, h4⟩ := Tree.cut_consts h1
      exact ⟨Set.union_subset_union_right _ h3, fun _ h => .inr (h4 h)⟩
    | _ => cases h

theorem Tree.cut_levelsIn' {ps : List Name} : ∀ {k : Nat} {t f r : Tree}, t.cut k = some (f, r) → t.levelsIn ps → f.levelsIn ps
  | 0, _, _, _, h, _ => by cases h; rfl
  | k + 1, t, f, r, h, hl => by
    cases t with
    | pi A b =>
      obtain ⟨⟨g, u⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      simp only [Tree.levelsIn, Bool.and_eq_true] at hl ⊢
      exact ⟨hl.1, Tree.cut_levelsIn' h1 hl.2⟩
    | _ => cases h

namespace Skel

variable (S : Skel) {b : RawBlock}

def SamePars (Φ : Table) (c : Name) (ps : List Name) (t : Tree) : Prop :=
  ∃ f r, t.cut S.params.length = some (f, r) ∧ c ∉ f.consts Φ ∧ Binds (theBlocks Φ) ps S.lvls ([]) f S.pars

def TypeOK (Φ : Table) (c : Name) (s : Nat) (t : IndType) : Prop :=
  ∃ f r, t.type.cut S.params.length = some (f, r) ∧ c ∉ r.consts Φ ∧
    ((∃ g l, r.cut (S.ixOf s).length = some (g, .sort l)) ∨
      ∃ l x, S.own[s]? = some x ∧ OpensTo x.2 (S.ixOf s).reverse (.sort S.level) ∧
        Typed (theBlocks Φ) (r.opens t.params S.lvls ([]) S.pars.reverse 0) (.sort l) ∧
        EqF (theBlocks Φ) (r.opens t.params S.lvls ([]) S.pars.reverse 0) x.2)

structure Matches (Φ : Table) (c : Name) (b : RawBlock) : Prop where
  spells : S.spells b = true
  levels : b.LevelsOK
  closed : ∀ m ∈ b.members, m.type.atoms = ∅
  nctors : ∀ (s : Nat) t T, b.types[s]? = some t → S.types[s]? = some T → (b.ctorsOf t.name).length = T.ctors.length
  pars : (∀ t ∈ b.types, S.SamePars Φ c t.params t.type) ∧ ∀ k ∈ b.ctors, S.SamePars Φ c k.params k.type
  types : ∀ (s : Nat) t, b.types[s]? = some t → S.TypeOK Φ c s t
  head : (b.types[0]?).map (·.name) = some c
  eqName : Φ.home `Eq = c → c = `Eq ∨ b.types.length ≠ 1
  plain : ∀ T ∈ S.types, ∀ C ∈ T.ctors, ∀ φ ∈ C.forms, φ = .const ∨ φ.Rec

variable {S} {c : Name} {J : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem Matches.exact (hb : S.Matches Φ c b) (h : S.ReadsAt Φ E pl J vP vT) (hE : Builds (theBlocks Φ) E pl)
    (hJ : InductiveWF E J) (hp : ∀ a ∈ (RawDecl.block b).consts Φ, a ≠ c → (pl a).isSome) :
    Exact Φ E pl b J ∧ (∀ t ∈ b.types, SameParams Φ E pl J t.params t.type) ∧
      ∀ k ∈ b.ctors, SameParams Φ E pl J k.params k.type := by
  have hs := hb.spells
  simp only [Skel.spells, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨p1, p2, p3, p4⟩, p5⟩, p6⟩, _⟩, _⟩ := hs
  have mt {t : IndType} (ht : t ∈ b.types) : ∃ m ∈ b.members, m.type = t.type ∧ m.params = t.params :=
    ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht)), rfl, rfl⟩
  have mk {k : Ctor} (hk : k ∈ b.ctors) : ∃ m ∈ b.members, m.type = k.type ∧ m.params = k.params :=
    ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk)), rfl, rfl⟩
  have placed {m} (hm : m ∈ b.members) {a} (ha : a ∈ m.type.consts Φ) (hc : a ≠ c) : (pl a).isSome :=
    hp a ⟨m.type, List.mem_append_left _ (List.mem_map_of_mem hm), ha⟩ hc
  have same {ps t} {m} (hm : m ∈ b.members) (e1 : m.type = t) (e2 : m.params = ps) (hl : ps.length = S.lps.length)
      (h1 : S.SamePars Φ c ps t) : SameParams Φ E pl J ps t := by
    subst e1 e2
    obtain ⟨f, r, h2, h3, h4⟩ := h1
    rw [h.nparams] at h2
    refine h4.sameParams hE ⟨(hb.levels m hm).1, hl.trans h.lps⟩ ⟨p1, h.lps⟩ h2 ?_ (hb.closed m hm)
      (fun a ha => placed hm ((Tree.cut_consts h2).1 ha) fun e => h3 (e ▸ ha)) h.params hJ.paramTele
    exact Tree.cut_levelsIn' h2 (hb.levels m hm).2
  have hk (k) (hk : k ∈ b.ctors) : SameParams Φ E pl J k.params k.type := by
    obtain ⟨m, hm, e1, e2⟩ := mk hk
    exact same hm e1 e2 (p6 k hk).2 (hb.pars.2 k hk)
  have ha : (∀ t ∈ b.types, t.type.atoms = ∅) ∧ ∀ k ∈ b.ctors, k.type.atoms = ∅ ∧ k.type.levelsIn k.params := by
    refine ⟨fun t ht => ?_, fun k hk => ?_⟩
    · obtain ⟨m, hm, e1, _⟩ := mt ht
      exact e1 ▸ hb.closed m hm
    · obtain ⟨m, hm, e1, e2⟩ := mk hk
      exact ⟨e1 ▸ hb.closed m hm, e1 ▸ e2 ▸ (hb.levels m hm).2⟩
  have hn (s : Fin ι.nsorts) (t) (ht : b.types[s.val]? = some t) : (b.ctorsOf t.name).length = ι.nctors s := by
    obtain ⟨T, hT⟩ : ∃ T, S.types[s.val]? = some T := ⟨_, List.getElem?_eq_getElem (h.types.symm ▸ s.isLt)⟩
    exact (hb.nctors s t T ht hT).trans (h.nctors s T hT)
  refine ⟨h.exact hb.spells ha hn (fun s t ht => ?_) hk, fun t ht => ?_, hk⟩
  · have ht' := List.mem_of_getElem? ht
    obtain ⟨m, hm, e1, e2⟩ := mt ht'
    obtain ⟨f, r, h1, h2, h3⟩ := hb.types s t ht
    rw [h.nparams] at h1
    have hl : r.levelsIn t.params := Tree.cut_levelsIn h1 (e1 ▸ e2 ▸ (hb.levels m hm).2)
    rcases h3 with ⟨g, l, h3⟩ | ⟨l, x, _, h4, h5, h6⟩
    · rw [h.nindices] at h3
      refine ⟨f, r, _, h1, h.type_spelled hb.spells ha hn hJ ht h1 h3 hl, ?_⟩
      obtain ⟨u, hu⟩ := Ctx.pi_isType (e := .sort J.level) ((hJ.indicesTele s).appendCtxWF hJ.paramTele.ctxWF) .sortDF
      exact .single ⟨u, hu⟩
    · obtain ⟨A, h7, h8⟩ := h.type_hidden hE hJ ⟨p1, p4.of_append_left⟩ (s := s) ⟨(p5 t ht').1, (p5 t ht').2.trans h.lps⟩ h1
        (ha.1 t ht') hl (fun a ha => placed hm (e1 ▸ (Tree.cut_consts h1).2 ha) fun e => h2 (e ▸ ha)) h4 h5 h6
      exact ⟨f, r, A, h1, h7, h8⟩
  · obtain ⟨m, hm, e1, e2⟩ := mt ht
    exact same hm e1 e2 (p5 t ht).2 (hb.pars.1 t ht)

theorem _root_.Soulgem.ReadsForm.plain {I : Interp ζ ι.nlevels} {n : Nat} {v : Val ζ ι.nlevels n} {φ : RForm} {φ' : Form ζ ι.nlevels ι.ar n}
    (h : ReadsForm I v φ φ') : (φ = .const ∨ φ.Rec) → φ' = .const ∨ φ'.Rec := by
  have key : φ.Rec → φ'.Rec := by
    induction h with
    | const => exact id
    | pi _ _ ih => exact fun h => Form.rec_pi.mpr (ih (by simpa only [RForm.Rec] using h))
    | recur => exact fun _ => by simp only [Form.Rec]
  rintro (rfl | h1)
  · cases h; exact .inl rfl
  · exact .inr (key h1)

theorem Matches.formPlain (hb : S.Matches Φ c b) (h : S.ReadsForms Φ E pl J vP) (s c f) :
    J.forms none s c f = .const ∨ (J.forms none s c f).Rec := by
  obtain ⟨K, h1, h2, h2', h3⟩ := h ⟨none, s⟩ c
  obtain ⟨T, h4, h5⟩ := Option.bind_eq_some_iff.mp (show ((S.types[s.val]?).bind fun T => (T.ctors[c.val]?).map Skel.raw) = some K from h1)
  obtain ⟨C, h6, rfl⟩ := Option.map_eq_some_iff.mp h5
  have hf : f.val < C.forms.length := Nat.lt_of_lt_of_eq f.isLt h2.symm
  exact (h3 f _ _ (List.getElem?_eq_getElem hf) (Pushed.exists vP _ (by have := f.isLt; simp only [List.length_reverse, List.length_take, h2']; omega)).choose_spec).plain (hb.plain T (List.mem_of_getElem? h4) C (List.mem_of_getElem? h6) _ (List.getElem_mem hf))

theorem Matches.checked (hb : S.Matches Φ c b) (hd : Φ.decl c = some (.block b))
    (good : ∀ {ζ : Sigs} (E : Env ζ) (pl : Place), Builds (theBlocks Φ) E pl → (∀ a ∈ ext Φ c none, (pl a).isSome) →
      ∃ x, S.Reads Φ E pl x ∧ InductiveWF E x.2 ∧ x.1.RightsOK b)
    (at_ : ∀ {ζ : Sigs} (E : Env ζ) (pl : Place) (x : Σ ι, Inductive ζ ι), Builds (theBlocks Φ) E pl → pl c = none →
      (∀ a ∈ ext Φ c none, (pl a).isSome) → S.Reads Φ E pl x → InductiveWF E x.2 → x.1.RightsOK b → Exact Φ E pl b x.2 →
      (∀ t ∈ b.types, SameParams Φ E pl x.2 t.params t.type) → (∀ k ∈ b.ctors, SameParams Φ E pl x.2 k.params k.type) →
      _root_.Soulgem.ReadsAt Φ (E.snoc (.inductive x.2)) (Function.update pl c (some E.size)) b .here)
    (unnested : ∀ {ζ : Sigs} (E : Env ζ) (pl : Place) (x : Σ ι, Inductive ζ ι), Builds (theBlocks Φ) E pl → pl c = none →
      (∀ a ∈ ext Φ c none, (pl a).isSome) → S.Reads Φ E pl x → InductiveWF E x.2 → Exact Φ E pl b x.2 →
      Unnested (typing E) E (readAt Φ E pl b.params noVal) b (Φ.recordAt pl) x.2) :
    Checked (theBlocks Φ) c none := by
  intro ζ E pl hE hc hp
  obtain ⟨x, hx, hJ, hr'⟩ := good E pl hE hp
  obtain ⟨vP, vT, hr⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hb.exact hr hE hJ fun a ha hc => hp a (by simp only [ext, hd]; exact ⟨ha, hc⟩)
  have hR : _root_.Soulgem.Reads Φ E pl c b x := by
    have ha := at_ E pl x hE hc hp ⟨vP, vT, hr⟩ hJ hr' h1 h2 h3
    have half : Half Φ E pl b x := ⟨Option.map_eq_some_iff.mp hb.head |>.imp fun _ h => h.1, ha.shape, h1, fun s t ht => FlagsOK.here.mp (ha.flags s t ht)⟩
    refine ⟨hb.head, fun e1 e2 => ?_, h1, hr.containers, unnested E pl x hE hc hp ⟨vP, vT, hr⟩ hJ h1, ha, std_of hE half hJ Φ.version fun _ => hb.formPlain hr.forms⟩
    refine (hb.eqName e2).resolve_right fun h => h ?_
    have h4 := hb.spells
    simp only [Skel.spells, Bool.and_eq_true, decide_eq_true_eq] at h4
    rw [h4.1.1.1.1.2.1, hr.types, e1]
  obtain ⟨y, h4, _, h5⟩ := theBlocks_some hR hJ
  exact ⟨.block b, _, _, hd, by simp only [trEntry, ite_eq_left hb.levels, h4, Option.map_some], .inductive h5, trivial⟩

end Skel

end Soulgem
