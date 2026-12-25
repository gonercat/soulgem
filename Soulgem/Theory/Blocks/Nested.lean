module

public import Soulgem.Theory.Blocks.GroupsSound

/-! The facts about the groups of a block are sound: fields and nested containers. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {S : Skel}
  {Ix : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

def grpNo : ι.Grp → Nat
  | none => 0
  | some g => g.val + 1

theorem clsNo_eq (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) : clsNo ⟨g, s⟩ = (grpNo g, s.val) := by cases g <;> rfl

theorem role_is {I : Interp ζ ι.nlevels} {v : Val ζ ι.nlevels n} {φ : RForm} {φ' : Form ζ ι.nlevels ι.ar n} (h : ReadsForm I v φ φ') :
    φ.role.Is (.field φ') := by cases h <;> trivial

theorem lead_go {I : Interp ζ ℓ} {v : Val ζ ℓ n} {f : Tree} {i} (hf : go I v ([]) f = some (.var i)) {ts : List Tree} {e}
    (h : go I v ([]) (f.apps ts) = some e) : e.lead = 0 := by
  obtain ⟨f', xs, h1, _, rfl⟩ := args_exist rfl h
  cases hf.symm.trans h1
  exact lead_apps _ rfl _

theorem take_reverse_get {α : Type} {xs : List α} {f : Nat} (hf : f ≤ xs.length) (j : Fin f) :
    (xs.take f).reverse[f - 1 - j.val]? = xs[j.val]? := by
  have := j.isLt
  rw [List.getElem?_reverse (by simp; omega), List.length_take, Nat.min_eq_left hf, show f - 1 - (f - 1 - j.val) = j.val by omega,
    List.getElem?_take_of_lt j.isLt]

theorem typesOf_at {g : Nat} {own : List (Nat × Tree)} (hl : own.length = k) (j : Fin k) {x} (h : own[j.val]? = some x) :
    (typesOf g own)[k - 1 - j.val]? = some (x, .type (g, j.val)) := by
  have h1 := take_reverse_get (xs := own.zipIdx.map fun y => (y.1, RRole.type (g, y.2))) (f := k) (by simp [hl]) j
  rw [List.take_of_length_le (by simp [hl])] at h1
  exact h1.trans (by simp [h])

structure OGroup.Reads (I : Interp ζ ι.nlevels) (v : Val ζ ι.nlevels m) {G : GSig} (o : OGroup) (T : Group ζ ι.nlevels m G)
    (v₁ : Val ζ ι.nlevels (m + G.nsorts)) : Prop where
  own : ReadsTele I v o.own.reverse v₁ T.fams
  ctors : ∀ s c, ∃ C v₂, o.ctor s.val c.val = some C ∧
    ReadsTele I v₁ C.fields.reverse v₂ (T.tele s c _ le_rfl) ∧ ReadsArgs I v₂ C.targets (T.target s c)

theorem ReadsTele.type {I : Interp ζ ι.nlevels} {v : Val ζ ι.nlevels m} {G : GSig} {own : List (Nat × Tree)} {T : Group ζ ι.nlevels m G}
    {v₁} (h1 : ReadsTele I v own.reverse v₁ T.fams) {g : Nat} {L : Locals} (hx : L.Extends (typesOf g own))
    (hL : ∀ x ∈ own, L.Has x.2) (s : Fin G.nsorts) : ∃ x, own[s.val]? = some x ∧ go I v ([]) x.2 = some ((T.indices s).pi (.sort T.level)) := by
  unfold Group.fams Ctx.ofTypes at h1
  obtain ⟨x, w, h2, h3, h4⟩ := h1.first s
  have hs : s.val < own.length := (List.getElem?_eq_some_iff.mp h2).1
  let ys : Locals := own.zipIdx.map fun y => (y.1, RRole.type (g, y.2))
  have hy : ys.length = own.length := by simp [ys]
  obtain ⟨h5, _⟩ := Locals.Extends.at ys (k := own.length) (y := (x, .type (g, s.val)))
    (by rw [List.take_of_length_le hy.le]; exact hx) hs (by simp [ys, h2])
  have h7 : ((ys.take s.val).reverse).map Prod.fst = (own.take s.val).reverse := by
    have h8 : ys.map Prod.fst = own := by
      refine List.ext_getElem? fun i => ?_
      simp [ys, List.map_map, Function.comp_def]
    rw [List.map_reverse, List.map_take, h8]
  rw [← h7] at h3
  have h9 : go I w ([]) x.2 = (go I v ([]) x.2).map (·.wkN s.val) := by
    rw [go_congr _ x.2 _ _ ([]) fun y hy => (h3.values h5).1 y _ (hL x (List.mem_of_getElem? h2) y hy).choose_spec.1]
    exact go_wkN I x.2 v s.val
  rw [h4] at h9
  obtain ⟨e, he, h10⟩ := Option.map_eq_some_iff.mp h9.symm
  have h11 := congrArg (fun e : Expr ζ ι.nlevels (m + s.val) => e.subst (Fin.append Subst.id fun _ => .prop)) h10
  simp only [Expr.wkN_subst_append, Expr.subst_id] at h11
  exact ⟨x, h2, he.trans (congrArg some h11)⟩

theorem locals_fst {C : RICtor} (hl : C.forms.length = C.fields.length) (f : Nat) :
    (C.locals f).map Prod.fst = (C.fields.take f).reverse := by
  rw [RICtor.locals, List.map_reverse, List.map_take, List.map_map]
  congr 2
  exact List.map_fst_zip (by omega)

theorem locals_get {C : RICtor} (hl : C.forms.length = C.fields.length) {f : Nat} (hf : f ≤ C.fields.length) (j : Fin f) :
    ∃ x φ, C.fields[j.val]? = some x ∧ C.forms[j.val]? = some φ ∧ (C.locals f)[f - 1 - j.val]? = some (x, φ.role) := by
  have := j.isLt
  have h1 : j.val < C.fields.length := by omega
  refine ⟨C.fields[j.val], C.forms[j.val], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_⟩
  rw [RICtor.locals, take_reverse_get (by simp; omega)]
  simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (hl.symm ▸ h1 : j.val < C.forms.length)] <;> exact ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩

section

variable (h0 : Base S Φ D E pl Ix vP vT)
include h0

theorem Skel.InstAt.reads {hm : ι.nparams ≤ m} {Γ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m} {v : Val ζ ι.nlevels m} {L : Locals}
    (hs : Scope (S.int Φ E pl ι.nlevels) E Γ v L R) (ho : Over S hm v L) (hp : ∀ w, R (w.castLE hm) = .param w)
    (hc : E[Ix.ctx] ⊢ Ix.close E R ⊣ Γ) {g : Fin ι.ninsts} {J : RInst} (hJ : S.insts[g.val]? = some J) {Ds : List Tree} {o : OGroup}
    (h : S.InstAt Φ D L g.val J Ds o) :
    ∃ a : IndArgs ζ ι.nlevels m (ι.insts g), a.head = (Ix.inst g).head ∧ a.levels = (Ix.inst g).levels ∧
      ReadsArgs (S.int Φ E pl ι.nlevels) v Ds a.params ∧ IndArgsEq E Γ a a ∧
      IndArgsEq E Ix.ctx (a.subst (Ix.close E R)) (Ix.inst g) ∧
      ∃ v₁, o.Reads (S.int Φ E pl ι.nlevels) v (a.opened E) v₁ := by
  have hE := h0.builds.envWF
  obtain ⟨h1, h2, h3⟩ := h0.reads.insts g J hJ
  obtain ⟨s, C, hC, hX⟩ := h.typed
  have hlen : Ds.length = (ι.insts g).nparams := by
    obtain ⟨z, _, hF⟩ := h.params
    rw [hF.length_eq, List.Forall₂.length_eq h3]; simp
  obtain ⟨xs, h7, ha⟩ := S.args_typed h0.builds h0.names hs hJ h1 h2 hC hX hlen h.has h.consts
  let a : IndArgs ζ ι.nlevels m (ι.insts g) := ⟨(Ix.inst g).head, (Ix.inst g).levels, xs⟩
  have he : IndArgsEq E Ix.ctx (a.subst (Ix.close E R)) (Ix.inst g) := by
    refine ⟨rfl, rfl, fun p => ?_⟩
    obtain ⟨z, hz, hF⟩ := h.params
    obtain ⟨t, h8, _, h9⟩ := h7.get p
    obtain ⟨P, h10, hP, h11⟩ := h3.get p
    have hF' : EqF (theBlocks Φ) (t.swap z) P ∧ S.locals.Has (t.swap z) := by
      obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.mp h8
      obtain ⟨i2, rfl⟩ := List.getElem?_eq_some_iff.mp h10
      exact List.Forall₂.get hF i1 i2
    have h12 := Defeq.substitution_congr hs.wf (h0.rawClose hc) (ha.params p)
    have h13 := h0.swap hs ho hp hz (h.has t (List.mem_of_getElem? h8)) h9
    have h14 := hF'.1 (h0.scope.world h0.builds) (h0.scope.sat h0.builds (h0.scope.here hF'.2 h13))
      (h0.scope.sat h0.builds (h0.scope.here (h0.has J (List.mem_of_getElem? hJ) P hP) h11)) _ _ _ _ h13 h11 h12.right
      ((h0.insts g).params p)
    have h15 := h12.trans h14
    rw [Inductive.paramType_subst] at h15
    exact h15
  refine ⟨a, rfl, rfl, h7, ha, he, ?_⟩
  obtain ⟨b, T, hd, hT, hsp, hown, hct⟩ := h.block
  obtain ⟨ι', η, h8, hr, _⟩ := h0.builds.reads h1 hd
  rw [Sigs.lookup_position] at h8
  cases h8
  obtain ⟨_, ⟨v₁, hv⟩, _⟩ := opened_reads h0.builds hd h1 (a := a) rfl h2 h7 (fun s t ht => by
    obtain ⟨g', l, h9⟩ := hsp t (List.mem_of_getElem? ht)
    rw [hr.shape.nparams, (hr.shape.ctors s t ht).1] at h9
    exact ⟨g', l, h9⟩) hT
  refine ⟨v₁, hown ▸ hv.own, fun s c => ?_⟩
  obtain ⟨ts, t, h9, h10, h11⟩ := hv.ctors s c
  obtain ⟨C', x, h12, h13, h14⟩ := hct s.val c.val t (by simp [RGroup.ctor, h9, h10])
  have hx : v₁ x = some (.var (s.natAdd m)) := by
    have h15 : ReadsTele (S.int Φ E pl ι.nlevels) v ((typesOf (g.val + 1) o.own).map Prod.fst) v₁ (a.opened E).fams := by
      rw [typesOf_fst]; exact hown ▸ hv.own
    have hl : o.own.length = (ι.insts g).nsorts := by
      have := h15.length
      rw [typesOf_fst] at this
      simp at this; exact this.symm
    refine (h15.values h.ext).2 s (x, .type (g.val + 1, s.val)) ?_
    exact typesOf_at hl s h13
  have var {j : Nat} {w : Val ζ ι.nlevels (m + (ι.insts g).nsorts + j)} (hw : Pushed v₁ C'.fields.reverse w) {a'}
      (h : w x = some a') : ∃ i, a' = .var i := by
    rcases hw.value x a' h with ⟨j, _, rfl⟩ | ⟨b, h16, rfl⟩
    · exact ⟨_, rfl⟩
    · cases hx.symm.trans h16
      exact ⟨_, Expr.wkN_eq_rename _ _⟩
  have hhead {j : Nat} {w : Val ζ ι.nlevels (m + (ι.insts g).nsorts + j)} {e} (hw : Pushed v₁ C'.fields.reverse w)
      (h : go (S.int Φ E pl ι.nlevels) w ([]) ((Tree.atom x.1 x.2).apps C'.targets) = some e) :
      ∃ i, go (S.int Φ E pl ι.nlevels) w ([]) (.atom x.1 x.2) = some (.var i) := by
    obtain ⟨f', _, h16, _⟩ := args_exist rfl h
    obtain ⟨i, rfl⟩ := var hw h16
    exact ⟨i, h16⟩
  have hl := h14.length h11 (lead_apps _ rfl _) fun w e hw h => lead_go (hhead hw h).choose_spec h
  obtain ⟨v₂, h15, h16⟩ := h14.reads hl h11
  obtain ⟨i, h17⟩ := hhead h15.pushed h16
  exact ⟨C', v₂, h12, h15, args_of_go h17 h16⟩

omit h0 in
theorem Over.open {hm : ι.nparams ≤ m} {hm' : ι.nparams ≤ m + k} {v : Val ζ ι.nlevels m} {L : Locals} (ho : Over S hm v L)
    {I : Interp ζ ι.nlevels} {own g} {v₁ : Val ζ ι.nlevels (m + k)} {Δ} (h : ReadsTele I v own.reverse v₁ Δ)
    (hx : L.Extends (typesOf (g + 1) own)) : Over S hm' v₁ (typesOf (g + 1) own ++ L) := by
  refine ⟨fun x r hx => ?_, fun x hx => List.mem_append_right _ (ho.mem x hx), fun w x hw => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, _, rfl⟩ := mem_typesOf hx; exact .inl ⟨g, s, rfl⟩
    · exact ho.known x r hx
  · rw [← typesOf_fst (g + 1)] at h
    rw [(h.values hx).1 x.1 _ (ho.mem x (List.mem_of_getElem? hw)), ho.params w x hw, Option.map_some, Expr.wkN_eq_rename]
    rfl

section Fields

variable (hF : S.ReadsForms Φ E pl Ix vP) {hm : ι.nparams ≤ m} {L : Locals} {v₁ : Val ζ ι.nlevels m} (ho : Over S hm v₁ L)
  {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)} {C K : RICtor}
  (hK : S.canon (grpNo g) s.val c.val = some K) (hR : S.Renames K C) (hx : L.Extends (C.locals C.fields.length))
include hF ho hK hR hx

theorem Base.form (f : Fin ((ι.sigOf g).nfields s c)) {φ : RForm} {w : Val ζ ι.nlevels (m + f.val)} {Δ}
    (hφ : C.forms[f.val]? = some φ) (hw : ReadsTele (S.int Φ E pl ι.nlevels) v₁ (C.fields.take f.val).reverse w Δ) :
    ReadsForm (S.int Φ E pl ι.nlevels) w φ ((Ix.forms g s c f).place hm) := by
  obtain ⟨K', h1, h2, h3, h4⟩ := hF ⟨g, s⟩ c
  rw [clsNo_eq] at h1
  cases h1.symm.trans hK
  obtain ⟨z, z1, z2, z3, z4, z5, z6⟩ := hR
  dsimp only at h2 h3 h4
  rw [z3, List.getElem?_map] at hφ
  obtain ⟨φ₀, h5, rfl⟩ := Option.map_eq_some_iff.mp hφ
  have hf := f.isLt
  obtain ⟨vK, h6⟩ := Pushed.exists vP (k := f.val) (K.fields.take f.val).reverse (by simp; omega)
  have hl : C.forms.length = C.fields.length := by rw [z3, List.length_map]; omega
  obtain ⟨y1, y2⟩ := z6 φ₀ (List.mem_of_getElem? h5)
  have hx' : L.Extends (C.locals f.val) := by
    obtain ⟨x, φ', e1, e2, _⟩ := locals_get hl le_rfl ⟨f.val, by omega⟩
    refine (Locals.Extends.at _ hx (f := f.val) (y := (x, φ'.role)) (by omega) ?_).1
    simp [List.getElem?_zip_eq_some, e1, e2] <;> exact ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  rw [← locals_fst hl] at hw
  obtain ⟨u1, u2⟩ := hw.values hx'
  have key : ∀ x a, vK x = some a → (∃ y ∈ S.params.map Prod.fst ++ C.fields, swapAt z x = .atom y.1 y.2) ∧
      go (S.int Φ E pl ι.nlevels) w ([]) (swapAt z x) = some (a.subst
        (Fin.append (fun w => .var ((w.castLE hm).castAdd f.val)) fun j => .var (j.natAdd m))) := by
    intro x a hxa
    rcases h6.value x a hxa with ⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [take_reverse_get (by omega)] at hj
      obtain ⟨y, φ', e1, e2, e3⟩ := locals_get hl (f := f.val) (by omega) j
      rw [z1 _ x y hj e1]
      refine ⟨⟨y, List.mem_append_right _ (List.mem_of_getElem? e1), rfl⟩, ?_⟩
      exact (u2 j _ e3).trans (by simp [Expr.subst])
    · obtain ⟨y, hy, rfl⟩ := h0.dom x b hb
      obtain ⟨i, e1, e2, _⟩ := h0.params y hy
      cases e2.symm.trans hb
      rw [z2 y hy]
      refine ⟨⟨y.1, List.mem_append_left _ (List.mem_map_of_mem hy), rfl⟩, ?_⟩
      refine (u1 y.1 _ (ho.mem y hy)).trans ?_
      rw [ho.params i y e1, Option.map_some, Expr.wkN_subst_append, Expr.wkN_eq_rename]
      rfl
  refine ReadsForm.swap (h4 f φ₀ vK h5 h6) (fun x a hxa => (key x a hxa).2) y1 fun x a hxa u hu => ?_
  obtain ⟨⟨y, hy, e⟩, _⟩ := key x a hxa
  rw [e] at hu
  exact y2 y hy u hu

theorem Base.fields {Γ₁ : Ctx ζ ι.nlevels 0 m} {R₁ : Roles ζ ι m} (hs : Scope (S.int Φ E pl ι.nlevels) E Γ₁ v₁ L R₁)
    {ts : (f : Fin ((ι.sigOf g).nfields s c)) → Expr ζ ι.nlevels (m + f.val)} {f : Nat} (hf : f ≤ (ι.sigOf g).nfields s c)
    {w : Val ζ ι.nlevels (m + f)} (hr : ∀ (j : Fin f), ∃ w', ReadsTele (S.int Φ E pl ι.nlevels) v₁ (C.fields.take j.val).reverse w'
      (Ctx.ofEntries fun i : Fin j.val => ts (i.castLE (by omega))))
    (hw : ReadsTele (S.int Φ E pl ι.nlevels) v₁ (C.fields.take f).reverse w (Ctx.ofEntries fun i : Fin f => ts (i.castLE hf)))
    (hok : E[Γ₁ ++ (Ctx.ofEntries fun i : Fin f => ts (i.castLE hf))] ⊢ ok) :
    Scope (S.int Φ E pl ι.nlevels) E (Γ₁ ++ (Ctx.ofEntries fun i : Fin f => ts (i.castLE hf))) w (C.locals f ++ L)
      (R₁.fields f fun j => (Ix.forms g s c (j.castLE hf)).place hm) := by
  obtain ⟨K', h1, h2, h3, _⟩ := hF ⟨g, s⟩ c
  rw [clsNo_eq] at h1
  cases h1.symm.trans hK
  dsimp only at h2 h3
  have hR' := hR
  obtain ⟨z, _, _, z3, z4, z5, _⟩ := hR'
  have hl : C.forms.length = C.fields.length := by rw [z3, List.length_map]; omega
  have hx' : L.Extends (C.locals f) := by
    rcases Nat.lt_or_ge f C.fields.length with hlt | hge
    · obtain ⟨x, φ', e1, e2, _⟩ := locals_get hl le_rfl ⟨f, hlt⟩
      refine (Locals.Extends.at _ hx (f := f) (y := (x, φ'.role)) hlt ?_).1
      simp [List.getElem?_zip_eq_some, e1, e2] <;> exact ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    · have : f = C.fields.length := by omega
      exact this ▸ hx
  rw [← locals_fst hl] at hw
  refine hs.tele hw hok hx' (fun i r hi => ?_) fun j y hy => ?_
  · rw [show R₁.fields f _ (i.castAdd f) = _ from Fin.append_left _ _ i]
    exact (RRole.is_subst _).mpr hi
  · obtain ⟨x, φ, e1, e2, e3⟩ := locals_get hl (f := f) (by omega) j
    cases e3.symm.trans hy
    rw [show R₁.fields f _ (j.natAdd m) = _ from Fin.append_right _ _ j]
    obtain ⟨w', hw'⟩ := hr j
    exact (RRole.is_subst (R := .field _) _).mpr (role_is (h0.form hF ho hK hR hx (j.castLE hf) e2 hw'))

end Fields

theorem Skel.GHolds.sound (hF : S.ReadsForms Φ E pl Ix vP) (depth : Nat) : ∀ {m : Nat} {hm : ι.nparams ≤ m} {Γ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m}
    {v : Val ζ ι.nlevels m} {L : Locals} {g : ι.Grp} {T : Group ζ ι.nlevels m (ι.sigOf g).types} {σ} {o : OGroup} {v₁},
    S.GHolds Φ D depth L (grpNo g) o → Scope (S.int Φ E pl ι.nlevels) E Γ v L R → Fits E Ix hm Γ R g T σ →
    o.Reads (S.int Φ E pl ι.nlevels) v T v₁ → L.Extends (typesOf (grpNo g) o.own) →
    Over S (Nat.le_add_right_of_le hm) v₁ (typesOf (grpNo g) o.own ++ L) →
    (∀ s c K C, S.canon (grpNo g) s c = some K → o.ctor s c = some C → S.Renames K C) →
    HasForms E Ix depth hm Γ R g T := by
  have hE := h0.builds.envWF
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ depth ih =>
    intro m hm Γ R v L g T σ o v₁ h hs F ho hx hov hren
    have hm' : ι.nparams ≤ m + (ι.sigOf g).nsorts := Nat.le_add_right_of_le hm
    have hnf : ∀ v φ, R.bind g v ≠ .field φ := by
      intro v φ
      cases v using Fin.addCases with
      | left v =>
        rw [Roles.bind_cast]
        cases hr : R v with
        | field φ => exact (F.noField v φ hr).elim
        | _ => nofun
      | right s => rw [Roles.bind_new]; nofun
    have hpar (w) : R.bind g (w.castLE hm') = .param w := by
      refine (Roles.bind_cast R g (w.castLE hm)).trans ?_
      rw [F.param w]
      rfl
    have hown := ho.own
    rw [← typesOf_fst (grpNo g)] at hown
    have hol : o.own.length = (ι.sigOf g).nsorts := by have := ho.own.length; simp at this; exact this.symm
    have hs₁ (hΓ : E[Γ ++ T.fams] ⊢ ok) :
        Scope (S.int Φ E pl ι.nlevels) E (Γ ++ T.fams) v₁ (typesOf (grpNo g) o.own ++ L) (R.bind g) := by
      refine hs.tele hown hΓ hx (fun i r hi => ?_) fun j z hz => ?_
      · rw [Roles.bind_cast]; exact (RRole.is_subst _).mpr hi
      · rw [(typesOf_get hol j hz).2, Roles.bind_new]; exact clsNo_eq g j
    have hopen (hΓ : E[Γ ++ T.fams] ⊢ ok) (g' : Fin ι.ninsts) (Ds : List Tree)
        (hg : ∃ J o', S.insts[g'.val]? = some J ∧ S.InstAt Φ D (typesOf (grpNo g) o.own ++ L) g'.val J Ds o' ∧
          S.GHolds Φ D depth (typesOf (grpNo g) o.own ++ L) (g'.val + 1) o') :
        ∃ a, Used E (S.int Φ E pl ι.nlevels) Ix (S.former Φ) (fun g' a =>
          (∀ p, Fills E (Γ ++ T.fams) (a.params p) ((a.block E).paramType a.levels a.params p)) ∧
          (∀ p, Conv E Ix.ctx ((a.params p).subst (Ix.close E (R.bind g))) ((Ix.inst g').params p)) ∧
          (∀ s i, (((a.opened E).indices s).proj i).Only fun v => ∀ h : v.val < _, (R.bind g ⟨v.val, h⟩).Fixed) ∧
          HasForms E Ix depth hm' (Γ ++ T.fams) (R.bind g) (some g') (a.opened E)) v₁ (typesOf (grpNo g) o.own ++ L) g' Ds a := by
      obtain ⟨J, o', h1, h2, h3⟩ := hg
      obtain ⟨a, e1, e2, h4, h5, h6, v₂, h7⟩ := h2.reads h0 (hs₁ hΓ) hov hpar F.closed h1
      refine ⟨a, e1, e2, h4, h2.has, ⟨fun p _ => h5.params p, fun p A hA => (h6.params p).retype hE h0.ctxOk hA, fun s i => ?_,
        ih (g := some g') h3 (hs₁ hΓ) (Fits.open hE h0.ctxOk h0.insts h0.levels hΓ hnf hpar F.closed h5 h6) h7 h2.ext
          (hov.open h7.own h2.ext) h2.forms⟩, fun s C hC _ v => ?_⟩
      · obtain ⟨x, h8, h9⟩ := h7.own.type h2.ext (fun x hx => (h2.fixed x hx).has) s
        exact only_proj _ ((hs₁ hΓ).fixed h9 (h2.fixed x (List.mem_of_getElem? h8))) i
      · obtain ⟨_, h8⟩ := h0.former hC
        rw [e1, e2]; exact h8 v
    unfold HasForms
    refine ⟨fun s c f => ?_, fun s c i => ?_⟩
    · have hΓ := F.teleOk s c 0 (Nat.zero_le _)
      obtain ⟨C, v₂, h1, h2, h3⟩ := ho.ctors s c
      obtain ⟨K, hK, hKl, hKf, _⟩ := hF ⟨g, s⟩ c
      rw [clsNo_eq] at hK
      have hR := hren _ _ _ _ hK h1
      obtain ⟨hl, hCx, hf, _⟩ := h s.val c.val C h1
      have hpre (j : Fin ((ι.sigOf g).nfields s c)) := h2.first (ts := fun f => T.type s c f) j
      obtain ⟨x, w, e1, e2, e3⟩ := hpre f
      have hw := h0.fields hF hov hK hR hCx (hs₁ hΓ) (ts := fun f => T.type s c f) (f := f.val) f.isLt.le
        (fun j => have ⟨_, w', _, h, _⟩ := hpre (j.castLE f.isLt.le); ⟨w', h⟩) e2 (F.teleOk s c f.val f.isLt.le)
      have hfl : f.val < C.fields.length := (List.getElem?_eq_some_iff.mp e1).1
      obtain ⟨x', φ, e4, e5, _⟩ := locals_get hl le_rfl ⟨f.val, hfl⟩
      cases e1.symm.trans e4
      obtain ⟨hCx', _, hxh⟩ := Locals.Extends.at _ hCx (f := f.val) (y := (x, φ.role)) hfl
        (by simp [List.getElem?_zip_eq_some, e4, e5] <;> exact ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩)
      have hv := (locals_fst hl f.val ▸ e2 : ReadsTele _ _ ((C.locals f.val).map Prod.fst) _ _)
      refine (hf f.val x φ e1 e5).sound h0.builds h0.names (hopen hΓ) hw (fun t e ht he => ?_)
        (fun y hy => List.mem_append_right _ hy) (hw.here hxh e3) e3 (F.field s c f) (h0.form hF hov hK hR hCx f e5 e2)
      have h4 := go_wkN (S.int Φ E pl ι.nlevels) t v₁ f.val
      rw [he] at h4
      rw [go_congr _ t _ _ ([]) fun y hy => (hv.values hCx').1 y _ (ht y hy).choose_spec.1]
      exact h4.trans (congrArg some (Expr.wkN_eq_subst e f.val))
    · have hΓ := F.teleOk s c 0 (Nat.zero_le _)
      obtain ⟨C, v₂, h1, h2, h3⟩ := ho.ctors s c
      obtain ⟨K, hK, hKl, hKf, _⟩ := hF ⟨g, s⟩ c
      rw [clsNo_eq] at hK
      have hR := hren _ _ _ _ hK h1
      obtain ⟨hl, hCx, _, ht⟩ := h s.val c.val C h1
      have hpre (j : Fin ((ι.sigOf g).nfields s c)) := h2.first (ts := fun f => T.type s c f) j
      have hCl : C.fields.length = (ι.sigOf g).nfields s c := by have := h2.length; simp at this; exact this.symm
      have e2 : ReadsTele (S.int Φ E pl ι.nlevels) v₁ (C.fields.take ((ι.sigOf g).nfields s c)).reverse v₂
          (T.tele s c _ le_rfl) := by rw [List.take_of_length_le hCl.le]; exact h2
      have hw := h0.fields hF hov hK hR hCx (hs₁ hΓ) (ts := fun f => T.type s c f) le_rfl
        (fun j => have ⟨_, w', _, h, _⟩ := hpre j; ⟨w', h⟩) e2 (F.teleOk s c _ le_rfl)
      obtain ⟨t, _, h4, h5⟩ := h3.get i
      exact hw.fixed h5 (hCl ▸ ht t h4)

end

end Soulgem
