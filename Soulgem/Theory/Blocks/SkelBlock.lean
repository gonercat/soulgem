module

public import Soulgem.Theory.Blocks.Stated

/-! A good skeleton is a block of the theory. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {S : Skel}
  {Ix : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem Pushed.det {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {v₁ v₂ : Val ζ ℓ m} (h : Pushed v xs v₁) (h' : Pushed v xs v₂) :
    v₁ = v₂ := by
  induction h with
  | nil => cases h'; rfl
  | cons x _ ih =>
    cases h' with
    | cons _ h' => rw [ih h']

theorem Pushed.both {v : Val ζ ℓ n} {w : Val ζ ℓ m} : ∀ {k : Nat} {xs : List (Nat × Tree)} {v' : Val ζ ℓ (n + k)} {w' : Val ζ ℓ (m + k)},
    Pushed v xs v' → Pushed w xs w' → ∀ x, (∃ j : Fin k, v' x = some (.var (j.natAdd n)) ∧ w' x = some (.var (j.natAdd m))) ∨
      (x ∉ xs ∧ v' x = (v x).map (·.wkN k) ∧ w' x = (w x).map (·.wkN k))
  | k, [], v', w', h, h', x => by
    obtain rfl : k = 0 := by have := h.length; simpa using this
    cases h; cases h'
    exact .inr ⟨List.not_mem_nil, by cases v x <;> rfl, by cases w x <;> rfl⟩
  | 0, _ :: _, _, _, h, _, _ => by have := h.length; simp at this
  | k + 1, y :: xs, v', w', h, h', x => by
    cases h with
    | @cons _ _ v₀ _ h =>
    cases h' with
    | @cons _ _ w₀ _ h' =>
    by_cases e : x = y
    · subst e
      exact .inl ⟨Fin.last k, pushVal_self' x v₀, pushVal_self' x w₀⟩
    · rcases Pushed.both h h' x with ⟨j, h1, h2⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨j.castSucc, ?_, ?_⟩
        · rw [pushVal, ite_eq_right e, Val.up, h1, Option.map_some, Expr.var_wk]; rfl
        · rw [pushVal, ite_eq_right e, Val.up, h2, Option.map_some, Expr.var_wk]; rfl
      · refine .inr ⟨fun h => (List.mem_cons.mp h).elim e h1, ?_, ?_⟩
        · rw [pushVal, ite_eq_right e, Val.up, h2, Option.map_map]; rfl
        · rw [pushVal, ite_eq_right e, Val.up, h3, Option.map_map]; rfl

namespace Skel

theorem ogroup_ctor (s c : Nat) : S.ogroup.ctor s c = S.canon 0 s c := by
  simp only [OGroup.ctor, ogroup, canon, List.getElem?_map]
  cases S.types[s]? with
  | none => rfl
  | some T => simp

structure Opened (S : Skel) (Φ : Table) (D : Set Name) (E : Env ζ) (pl : Place) (Ix : Inductive ζ ι) (g : ι.Grp) (o : OGroup)
    (L : Locals) (v : Val ζ ι.nlevels (Inductive.amb ι g)) (v₁ : Val ζ ι.nlevels (Inductive.amb ι g + (ι.sigOf g).nsorts))
    (depth : Nat) : Prop where
  holds : S.GHolds Φ D depth L (grpNo g) o
  scope : Scope (S.int Φ E pl ι.nlevels) E (Ix.ambCtx g) v L (Inductive.ambRoles g)
  reads : o.Reads (S.int Φ E pl ι.nlevels) v (Ix.group E g) v₁
  ext : L.Extends (typesOf (grpNo g) o.own)
  fixed : g ≠ none → ∀ x ∈ o.own, L.Over RRole.Fixed x.2
  over : Over S (Nat.le_add_right_of_le (by cases g <;> simp [Inductive.amb])) v₁ (typesOf (grpNo g) o.own ++ L)
  ctor : ∀ s c, o.ctor s c = S.canon (grpNo g) s c
  renames : ∀ s c K, S.canon (grpNo g) s c = some K → S.Renames K K

namespace Stated

variable (h : S.Stated Φ D E pl Ix vP vT) (hG : S.Good Φ D)
include h hG

theorem group : ∀ g : ι.Grp, ∃ o L v v₁ depth, S.Opened Φ D E pl Ix g o L v v₁ depth := by
  have hov : Over S (Nat.le_add_right _ _) vT S.locals := by
    refine ⟨fun x r hx => .inr hx, fun x hx => List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)),
      fun w x hx => ?_⟩
    obtain ⟨w', h1, h2, h3⟩ := h.base.params x (List.mem_of_getElem? hx)
    cases (h.vars w x hx).symm.trans h2
    exact h3
  intro g
  cases g with
  | none =>
    obtain ⟨depth, h1⟩ := hG.group
    refine ⟨S.ogroup, S.paramLocals, vP, vT, depth, h1, h.scope, ⟨h.base.reads.own, fun s c => ?_⟩, hG.own.2.1, fun h => absurd rfl h, hov, ogroup_ctor, hG.renames⟩
    have hs : s.val < S.types.length := h.base.reads.types.symm ▸ s.isLt
    have hT := List.getElem?_eq_getElem hs
    have hc : c.val < S.types[s.val].ctors.length := h.base.reads.nctors s _ hT ▸ c.isLt
    obtain ⟨v', h2, h3, _⟩ := h.base.reads.ctors s c _ _ hT (List.getElem?_eq_getElem hc)
    exact ⟨raw S.types[s.val].ctors[c.val], v', by simp [ogroup_ctor, canon, hs, hc], h2, h3⟩
  | some g =>
    have hJ : S.insts[g.val]? = some _ := List.getElem?_eq_getElem (h.base.reads.ninsts.symm ▸ g.isLt)
    obtain ⟨own, depth, h1, h2⟩ := (hG.insts g.val _ hJ).group
    have hclose : Ix.close E (Roles.bind (.param : Roles ζ ι ι.nparams) none) = Subst.id := by
      rw [close_bind]
      funext v
      cases v using Fin.addCases with
      | left v => exact Fin.append_left _ _ v
      | right s => exact Fin.append_right _ _ s
    obtain ⟨a, e1, e2, h3, _, _, v₁, h4⟩ := h1.reads h.base h.base.scope hov (fun w => Roles.bind_cast _ _ w)
      (hclose ▸ .id h.base.ctxOk) hJ
    have e3 : a.params = (Ix.inst g).params := by
      have h5 := (h.base.reads.insts g _ hJ).2.2
      funext p
      obtain ⟨t, h6, _, h7⟩ := h3.get p
      obtain ⟨t', h8, _, h9⟩ := h5.get p
      cases h6.symm.trans h8
      exact Option.some.inj (h7.symm.trans h9)
    have e : a = Ix.inst g := by
      cases a; cases hi : Ix.inst g; simp_all
    subst e
    refine ⟨⟨own, _⟩, S.locals, vT, v₁, depth, h2, h.base.scope, h4, h1.ext, fun _ => h1.fixed, hov.open h4.own h1.ext, fun s c => ?_, fun s c K hK => ?_⟩
    · simp only [OGroup.ctor, canon, grpNo, hJ, Option.bind_some]
    · refine h1.forms s c K K hK ?_
      rw [← hK]
      simp only [OGroup.ctor, canon, grpNo, hJ, Option.bind_some]

theorem containers : ContainersFixed E Ix := by
  intro g s i
  obtain ⟨o, L, v, v₁, _, hO⟩ := h.group hG (some g)
  have hf := hO.fixed nofun
  obtain ⟨x, h1, h2⟩ := hO.reads.own.type hO.ext (fun x hx => (hf x hx).has) s
  obtain ⟨k, ρ, e, h3, h4⟩ := only_proj _ (hO.scope.fixed h2 (hf x (List.mem_of_getElem? h1))) i
  refine ⟨k, ρ, e, h3, fun j => ?_⟩
  by_cases h5 : (ρ j).val < ι.nparams + ι.nsorts
  · refine .inl (Decidable.byContradiction fun h6 => ?_)
    have h7 : (Roles.bind (.param : Roles ζ ι ι.nparams) none ⟨(ρ j).val, h5⟩).Fixed := h4 j h5
    have hs : (ρ j).val - ι.nparams < ι.nsorts := by omega
    have h8 : (⟨(ρ j).val, h5⟩ : Fin (ι.nparams + ι.nsorts)) = Fin.natAdd ι.nparams ⟨(ρ j).val - ι.nparams, hs⟩ := Fin.ext (by simp; omega)
    rw [h8, Roles.bind_new] at h7
    exact h7.elim
  · exact .inr (Nat.le_of_not_lt h5)

theorem fits (g : ι.Grp) : Fits E Ix (by cases g <;> simp [Inductive.amb]) (Ix.ambCtx g) (Inductive.ambRoles g) g (Ix.group E g) Subst.id :=
  Fits.top h.base.builds.envWF h.params h.base.ctxOk h.fields (fun s c i => ⟨_, h.targets s c i⟩) h.base.insts h.base.levels g

theorem classes (k : Nat × Nat) (j : Nat) (hk : S.arity Φ k = some j) : ∃ k' : ι.Cls, clsNo k' = k ∧ ι.ar k' = j := by
  obtain ⟨_ | g, s⟩ := k
  · obtain ⟨T, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hs : s < ι.nsorts := h.base.reads.types ▸ (List.getElem?_eq_some_iff.mp h1).1
    refine ⟨⟨none, ⟨s, hs⟩⟩, rfl, ?_⟩
    obtain ⟨v', h2⟩ := h.base.reads.indices ⟨s, hs⟩ T h1
    have := h2.length
    simp only [List.length_reverse, List.length_map] at this
    exact Nat.add_left_cancel this
  · obtain ⟨J, h1, h2⟩ := Option.bind_eq_some_iff.mp hk
    split at h2
    · next b hd =>
      obtain ⟨t, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
      have hg : g < ι.ninsts := h.base.reads.ninsts ▸ (List.getElem?_eq_some_iff.mp h1).1
      obtain ⟨κ, η, h4, h5, _⟩ := h.base.builds.reads (h.base.reads.insts ⟨g, hg⟩ J h1).1 hd
      rw [Sigs.lookup_position] at h4
      cases h4
      have hs : s < (ι.insts ⟨g, hg⟩).nsorts := h5.shape.types ▸ (List.getElem?_eq_some_iff.mp h3).1
      exact ⟨⟨some ⟨g, hg⟩, ⟨s, hs⟩⟩, rfl, (h5.shape.ctors ⟨s, hs⟩ t h3).1.symm⟩
    · cases h2

theorem form {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)} (f : Fin ((ι.sigOf g).nfields s c)) :
    ∃ φ', ∀ K φ w, S.canon (grpNo g) s.val c.val = some K → K.forms[f.val]? = some φ → Pushed vP (K.fields.take f.val).reverse w →
      ReadsForm (S.int Φ E pl ι.nlevels) w φ (φ' : Form ζ ι.nlevels ι.ar (ι.nparams + f.val)) := by
  obtain ⟨o, L, v, v₁, depth, hO⟩ := h.group hG g
  have F := h.fits hG g
  obtain ⟨C, v₂, h1, h2, h3⟩ := hO.reads.ctors s c
  match depth, hO.holds with
  | depth + 1, hH =>
  obtain ⟨hl, hCx, hf, _⟩ := hH s.val c.val C h1
  have hK := (hO.ctor s.val c.val).symm.trans h1
  have hown := hO.reads.own
  rw [← typesOf_fst (grpNo g)] at hown
  have hol : o.own.length = (ι.sigOf g).nsorts := by have := hO.reads.own.length; simp at this; exact this.symm
  have hs₁ : Scope (S.int Φ E pl ι.nlevels) E (Ix.ambCtx g ++ (Ix.group E g).fams) v₁ (typesOf (grpNo g) o.own ++ L)
      (Roles.bind (Inductive.ambRoles g) g) := by
    refine hO.scope.tele hown (F.teleOk s c 0 (Nat.zero_le _)) hO.ext (fun i r hi => ?_) fun j z hz => ?_
    · rw [Roles.bind_cast]; exact (RRole.is_subst _).mpr hi
    · rw [(typesOf_get hol j hz).2, Roles.bind_new]; exact clsNo_eq g j
  obtain ⟨x, w', e1, e2, e3⟩ := h2.first (ts := fun f => (Ix.group E g).type s c f) f
  have hfl : f.val < C.fields.length := (List.getElem?_eq_some_iff.mp e1).1
  obtain ⟨x', φ, e4, e5, _⟩ := locals_get hl le_rfl ⟨f.val, hfl⟩
  cases e1.symm.trans e4
  obtain ⟨hCx', _⟩ := Locals.Extends.at _ hCx (f := f.val) (y := (x, φ.role)) hfl
    (by simp only [List.getElem?_map, Option.map_eq_some_iff]
        exact ⟨(x, φ), List.getElem?_zip_eq_some.mpr ⟨e4, e5⟩, rfl⟩)
  have hs₂ := hs₁.tele (zs := C.locals f.val) (R' := Fin.append (fun v => (Roles.bind (Inductive.ambRoles g) g v).subst (Subst.wkN _))
      fun _ => .field .const) (locals_fst hl f.val ▸ e2) (F.teleOk s c f.val f.isLt.le) hCx'
    (fun i r hi => by rw [Fin.append_left]; exact (RRole.is_subst _).mpr hi)
    (fun j z hz => by
      obtain ⟨x, φ, _, _, e⟩ := locals_get hl hfl.le j
      cases hz.symm.trans e
      rw [Fin.append_right]; cases φ <;> trivial)
  obtain ⟨vK, hvK⟩ := Pushed.exists vP (k := f.val) (C.fields.take f.val).reverse (by simp; omega)
  have hm : ι.nparams ≤ Inductive.amb ι g + (ι.sigOf g).nsorts := Nat.le_add_right_of_le (by cases g <;> simp [Inductive.amb])
  have hp : ∀ x r, (x, r) ∈ C.locals f.val ++ (typesOf (grpNo g) o.own ++ L) → r.Fixed →
      ∃ a, vK x = some a ∧ w' x = some (a.subst (Fin.append (fun w => .var ((w.castLE hm).castAdd f.val)) fun j => .var (j.natAdd _))) := by
    intro x r hx hr
    rcases hvK.both e2.pushed x with ⟨j, h4, h5⟩ | ⟨h4, h5, h6⟩
    · exact ⟨_, h4, by rw [h5]; simp [Expr.subst]⟩
    · rcases List.mem_append.mp hx with hx | hx
      · refine absurd ?_ h4
        rw [← locals_fst hl]
        exact List.mem_map_of_mem hx
      · rcases hO.over.known x r hx with ⟨_, _, rfl⟩ | hx
        · exact hr.elim
        rcases S.mem_locals hx with ⟨_, _, rfl⟩ | ⟨y, hy, rfl, rfl⟩
        · exact hr.elim
        obtain ⟨i, h7, h8, _⟩ := h.base.params y hy
        rw [h8] at h5
        rw [hO.over.params i y h7] at h6
        refine ⟨_, h5, h6.trans ?_⟩
        simp [Expr.subst]
  obtain ⟨φ', h4⟩ := hs₂.form_exists h.base.builds h.base.names (h.classes hG) hp (hf f.val x φ e1 e5)
    (hG.arity _ _ _ _ hK φ (List.mem_of_getElem? e5))
  refine ⟨φ', fun K φ₂ w h5 h6 h7 => ?_⟩
  cases h5.symm.trans hK
  cases h6.symm.trans e5
  exact h7.det hvK ▸ h4

end Stated

theorem Good.block (proj : Fin S.types.length → Bool) (elim : Bool) (hG : S.Good Φ D) (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome) :
    ∃ (κ : _) (I : Inductive ζ (S.sig proj elim κ)) (vP : _) (vT : _), S.Stated Φ D E pl I vP vT ∧ S.ReadsForms Φ E pl I vP ∧ InductiveWF E I := by
  obtain ⟨κ, Ix, vP, vT, h⟩ := hG.stated proj elim hE hD
  have hf := fun (g : (S.sig proj elim κ).Grp) (s : Fin ((S.sig proj elim κ).sigOf g).nsorts) (c : Fin (((S.sig proj elim κ).sigOf g).nctors s))
    (f : Fin (((S.sig proj elim κ).sigOf g).nfields s c)) => h.form hG (g := g) (s := s) (c := c) f
  let φ := fun g s c f => (hf g s c f).choose
  have hφ := fun g s c f => (hf g s c f).choose_spec
  let I : Inductive ζ (S.sig proj elim κ) := { Ix with forms := φ }
  have hb := h.base
  have hB : Base S Φ D E pl I vP vT :=
    ⟨hb.builds, ⟨hb.reads.lps, hb.reads.params, hb.reads.own, hb.reads.level, hb.reads.types, hb.reads.nctors, hb.reads.indices,
      hb.reads.ctors, hb.reads.eta, hb.reads.ninsts, hb.reads.insts⟩, hb.names, hb.ctxOk, hb.insts, hb.levels, hb.scope, hb.params,
      hb.own, hb.dom, hb.has⟩
  have h' : S.Stated Φ D E pl I vP vT := ⟨hB, h.scope, h.vars, h.params, h.indices, h.fields, h.levelOK, h.targets⟩
  have hF : S.ReadsForms Φ E pl I vP := by
    rintro ⟨g, s⟩ c
    obtain ⟨o, L, v, v₁, depth, hO⟩ := h'.group hG g
    obtain ⟨C, v₂, h1, h2, _⟩ := hO.reads.ctors s c
    have hK := (hO.ctor s.val c.val).symm.trans h1
    have hl : C.fields.length = ((S.sig proj elim κ).sigOf g).nfields s c := by have := h2.length; simp at this; exact this.symm
    have hl' : C.forms.length = C.fields.length := by
      match depth, hO.holds with
      | depth + 1, hH => exact (hH s.val c.val C h1).1
    rw [clsNo_eq]
    exact ⟨C, hK, hl'.trans hl, hl, fun f ψ w h3 h4 => hφ g s c f C ψ w hK h3 h4⟩
  have hw := hE.envWF
  refine ⟨κ, I, vP, vT, h', hF, Inductive.Evidence.wf hw ⟨h.params, h.indices, h.fields, h.levelOK,
    fun s c i _ => h.targets s c i, fun g p _ => (hb.insts g).params p, hb.levels, fun g => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨o, L, v, v₁, depth, hO⟩ := h'.group hG g
    exact ⟨depth, hO.holds.sound hB hF depth hO.scope (h'.fits hG g) hO.reads hO.ext hO.over fun s c K C h1 h2 => by
      cases h1.symm.trans ((hO.ctor s c).symm.trans h2); exact hO.renames s c K h1⟩
  · obtain ⟨h1, h2, h3⟩ := hG.eta s.val _ (List.getElem?_eq_getElem s.isLt) hs
    refine ⟨h1, (congrArg List.length h2 : S.types[s.val].indices.length = 0), fun c f => ?_⟩
    have hC := List.getElem_mem (l := S.types[s.val].ctors) c.isLt
    obtain ⟨h4, h5⟩ := h3 _ hC
    constructor
    · obtain ⟨K, h6, h7, h8, h9⟩ := hF ⟨none, s⟩ c
      have h10 : K = raw S.types[s.val].ctors[c.val] := by
        have : S.canon 0 s.val c.val = some (raw S.types[s.val].ctors[c.val]) := by
          simp only [canon, List.getElem?_eq_getElem s.isLt, Option.bind_some]
          exact congrArg (Option.map raw) (List.getElem?_eq_getElem c.isLt)
        exact Option.some.inj (h6.symm.trans this)
      rw [h10] at h7 h8 h9
      have hf : f.val < (raw S.types[s.val].ctors[c.val]).forms.length := h7.symm ▸ f.isLt
      obtain ⟨w, hw'⟩ := Pushed.exists vP (k := f.val) ((raw S.types[s.val].ctors[c.val]).fields.take f.val).reverse (by
        rw [List.length_reverse, List.length_take, h8]; exact Nat.min_eq_left f.isLt.le)
      have h11 := h9 f _ w (List.getElem?_eq_getElem hf) hw'
      rw [h4 _ (List.getElem_mem hf)] at h11
      change I.forms none s c f = .const
      generalize I.forms none s c f = ψ at h11 ⊢
      cases h11
      rfl
    · obtain ⟨_, _, _, h12⟩ := hb.reads.ctors s c _ _ (List.getElem?_eq_getElem s.isLt) (List.getElem?_eq_getElem c.isLt)
      have h13 := h12 f _ (List.getElem?_eq_getElem f.isLt)
      have h15 := h5 _ (List.getElem_mem f.isLt) (ℓ := (S.sig proj elim κ).nlevels) (levelAt S.lps)
      rw [hb.reads.level] at h15
      exact h13 ▸ h15

theorem Good.good (proj : Fin S.types.length → Bool) (elim : Bool) (hG : S.Good Φ D) (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome) :
    ∃ (κ : _) (I : Inductive ζ (S.sig proj elim κ)), S.Reads Φ E pl ⟨_, I⟩ ∧ InductiveWF E I :=
  have ⟨κ, I, vP, vT, h, hF, hw⟩ := hG.block proj elim hE hD
  ⟨κ, I, ⟨vP, vT, ⟨h.base.reads, hF, h.containers hG⟩⟩, hw⟩

end Skel

end Soulgem
