module

public import Soulgem.Rules.OwnDecl
public import Soulgem.Rules.Proofs

/-! Inductive types of a file over the rules within a budget: recursors, projections, eta, structures. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx Tele)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

/-! ### Blocks of an environment -/

section
variable {Φ : Table} {H : Heights} {w : World (own Φ H)} {S : Name} {b : RawBlock} {k : Ctor} {t : IndType}

theorem block_of {c : Name} (hd : Φ.decl (Φ.home c) = some (.block b)) {us : List Level} {as : List Term} {T : Term} (h : J w.at_.E w.at_.n w.at_.Γ (apps (.const c us) as) (apps (.const c us) as) T) :
    ∃ B, .induct B ∈ w.at_.V ∧ BlockReads Φ.version.legacy H w.at_.V b B ∧ (Φ.version.legacy = true → B.level.AlwaysProp → .proofProjs B ∈ w.at_.V) := by
  obtain ⟨_, h⟩ := apps_head w.at_.ready.cl w.at_.ctx h
  obtain ⟨k, h1, rfl, -⟩ := const_of h
  obtain ⟨_, h2, _, N⟩ := w.at_.file.of h1 hd
  obtain ⟨B, rfl, h3⟩ := N.block b rfl
  exact ⟨B, h2, h3, w.at_.file.proofs B h2⟩

/-- The block, the family and the constructor that a constructor of the file stands for. -/
structure CtorIs (w : World (own Φ H)) (b : RawBlock) (S : Name) (k : Ctor) (B : LeanRules.Block) (f : LeanRules.Family) (c : LeanRules.Ctor) : Prop where
  block : .induct B ∈ w.at_.V
  reads : BlockReads Φ.version.legacy H w.at_.V b B
  proofs : Φ.version.legacy = true → B.level.AlwaysProp → .proofProjs B ∈ w.at_.V
  fam : f ∈ B.own
  type : f.name = S
  ctor : c ∈ f.ctors
  name : c.name = k.name
  fields : c.fields.length = k.nfields
  height : H f.name = H (blockKey B)
  hc : H c.name = H f.name

theorem ctor_is (hd : Φ.decl (Φ.home S) = some (.block b)) (hk : k ∈ b.ctors) (hi : k.induct = S) {us : List Level} {as : List Term} {T : Term}
    (h : J w.at_.E w.at_.n w.at_.Γ (apps (.const S us) as) (apps (.const S us) as) T) : ∃ B f c, CtorIs w b S k B f c := by
  obtain ⟨B, hB, hr, hq⟩ := block_of hd h
  obtain ⟨f, hf, e, c, hc, e', hl⟩ := hr.ctor k hk
  have eh : Φ.home k.name = Φ.home S := Φ.home_of_declares hd (c := k.name) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk)))
  have hL := (w.at_.steps.level _ hB : TE.LevelD H (.induct B)).con hf hc
  have h0 : H c.name = H f.name := by rw [e', e, hi]; exact w.at_.file.height eh
  exact ⟨B, f, c, hB, hr, hq, hf, e.trans hi, hc, e', hl, h0.symm.trans hL, h0⟩

section
variable {w : World (own Φ H)} {B : LeanRules.Block} {f : LeanRules.Family} {c : LeanRules.Ctor} (I : CtorIs w b S k B f c)
include I

theorem CtorIs.con : TyIn H w.at_.V (tyD H B f) := .inl ⟨B, I.block, f, I.fam, rfl⟩

theorem CtorIs.flags (ht : t ∈ b.types) (e : t.name = S) : (t.flags.projects → (b.ctorsOf t.name).length = 1 → f.indices = [] → f.hasProj ∨ Φ.version.legacy = true ∧ B.level.AlwaysProp ∧ ¬ t.Big b ∧ f.ctors.length = 1) ∧ (t.HasEta b → f.hasEta) ∧ (t.KLike b → ∀ v, B.level.eval v = 0) := by
  obtain ⟨f', hf', e', h⟩ := I.reads.type t ht
  obtain ⟨-, rfl⟩ := own_uniq w.at_.steps I.block I.block hf' I.fam (e'.trans (e.trans I.type.symm))
  exact h

theorem CtorIs.mem : (ctD H B f c).const ∈ w.at_.E.consts := (ctor_in (M := w.at_.M) w.at_.steps w.at_.typed I.block I.fam I.ctor).mem

theorem CtorIs.tmem : (tyD H B f).const ∈ w.at_.E.consts := by
  obtain ⟨_, -, e1, -, ht, -⟩ := (ctor_in (M := w.at_.M) w.at_.steps w.at_.typed I.block I.fam I.ctor).ex
  exact e1.consts _ ht.mem

theorem CtorIs.nparams : (tyD H B f).params.length = b.nparams := I.reads.nparams

/-- The constructor at the parameters of a type. -/
theorem CtorIs.elem {ls : List Level} {as : List Term} {l : Level} (h : J w.at_.E w.at_.n w.at_.Γ (apps (.const S ls) as) (apps (.const S ls) as) (.sort l)) :
    ∃ A, In w.at_.E w.at_.n w.at_.Γ (apps (.const k.name ls) (as.take b.nparams)) A := by
  have R := w.at_.ready
  obtain ⟨⟩ := I.type
  have hl := former_arity R w.at_.ctx I.tmem (T := tyD H B f) h
  have l := (head_const R w.at_.ctx (c := (tyD H B f).const) I.tmem h).1
  have := ctor_elem R w.at_.ctx (C := ctD H B f c) I.mem I.tmem (hl.trans List.length_append.symm) ⟨l.len, l.sc, by
    show Fits (H c.name + 2) _ _; rw [I.hc]; exact l.fit⟩ h
  rw [← I.name, ← I.nparams]; exact this
end

/-! ### The facts -/

theorem own_proj (S : Name) (b : RawBlock) (k : Name) (i : Nat) (us : List RawLevel) (ps fs : List Tree) (h : i < fs.length) (hd : Φ.decl (Φ.home S) = some (.block b))
    (hk : ∃ c ∈ b.ctors, c.name = k ∧ c.induct = S) (hl : ps.length = b.nparams) : Red (own Φ H) (.proj S i (.apps (.const k us) (ps ++ fs))) fs[i] := by
  have hm : fs[i] ∈ ps ++ fs := List.mem_append_right _ (List.getElem_mem h)
  refine ⟨.of_sub (fun c hc => ?_) fun x hx => ?_, fun w _ t => ?_⟩
  · refine .inr ?_; rw [Tree.consts_apps]; exact .inr ⟨_, hm, hc⟩
  · show x ∈ (Tree.apps _ _).atoms
    rw [Tree.atoms_apps]; exact .inr ⟨_, hm, hx⟩
  obtain ⟨k, hk, rfl, hi⟩ := hk
  have R := w.at_.ready
  obtain ⟨T, t⟩ := of_typed R w.at_.ctx t
  have t : J w.at_.E w.at_.n w.at_.Γ (.proj S i (w.at_.tm (.apps (.const k.name us) (ps ++ fs)))) (.proj S i (w.at_.tm (.apps (.const k.name us) (ps ++ fs)))) T := t
  rw [tm_apps w, List.map_append] at t
  cases t.gen R w.at_.ctx with
  | projP u _ e1 _ _ h1 h2 _ _ =>
    subst e1
    obtain ⟨B, f, c, I⟩ := ctor_is hd hk hi h1
    obtain ⟨B', f', c', g1, g2, g3, g4, g5, g6, g7, g8⟩ := prf_src w.at_.steps u.mem
    obtain ⟨rfl, rfl⟩ := own_uniq w.at_.steps g2 I.block g4 I.fam (g8.symm.trans I.type.symm)
    obtain rfl : c = c' := by have := I.ctor; rw [g7] at this; exact List.mem_singleton.1 this
    refine ⟨T, ?_⟩
    rw [← I.type, ← I.name] at t h2
    have ha := ctor_arity R w.at_.ctx (C := ctD H B' f' c) I.con I.mem (T := tyD H B' f') I.con h2
    have hp' : (ps.map w.at_.tm).length = B'.params.length := by rw [List.length_map, hl, ← I.nparams]; rfl
    rw [List.length_append, hp'] at ha
    have := prf_step w.at_.steps w.at_.typed g2 g4 g7 g6 I.height g5 g3 g1 w.at_.ctx (i := i) (b := w.at_.tm fs[i]) hp' ((Nat.add_left_cancel ha).trans TE.types_length) (by simp [h]) t
    show J _ _ _ (.proj _ i (w.at_.tm (.apps (.const k.name us) (ps ++ fs)))) _ T
    rw [tm_apps w, List.map_append, ← I.type, ← I.name]; exact this
  | proj hp e1 e2 _ _ _ h1 h2 _ =>
    subst e1
    obtain ⟨B, f, c, I⟩ := ctor_is hd hk hi h1
    have hF : f.hasProj := proj_flag w.at_.steps hp I.block I.fam I.type.symm
    obtain ⟨Fs, hFs⟩ : ∃ Fs, (tyD H B f).fields = some Fs := by
      have hc := I.ctor
      simp only [tyD, hF, if_true]
      cases hs : f.ctors with
      | nil => rw [hs] at hc; cases hc
      | cons c' _ => exact ⟨_, rfl⟩
    rw [← I.type, ← I.name] at h2
    have ha := ctor_arity R w.at_.ctx (C := ctD H B f c) I.con I.mem (T := tyD H B f) I.con h2
    have hp' : (ps.map w.at_.tm).length = (tyD H B f).params.length := by rw [List.length_map, hl, I.nparams]
    rw [← I.type, ← I.name] at t
    rw [List.length_append] at ha
    refine ⟨T, ?_⟩
    have := proj_step R w.at_.ctx (C := ctD H B f c) (ctor_in (M := w.at_.M) w.at_.steps w.at_.typed I.block I.fam I.ctor) .refl hFs (j := i) (b := w.at_.tm fs[i])
      hp' (bs := fs.map w.at_.tm) (Nat.add_left_cancel (hp' ▸ ha)) (by simp [h]) t
    show J _ _ _ (.proj _ i (w.at_.tm (.apps (.const k.name us) (ps ++ fs)))) _ T
    rw [tm_apps w, List.map_append, ← I.type, ← I.name]; exact this

theorem own_kLike (I : IsCtor Φ S b t k) (hK : t.KLike b) (w : World (own Φ H)) {ls : List RawLevel} {as : List Tree} (_ : w.Sat (.apps (.const S ls) as))
    (h : w.IsType (.apps (.const S ls) as)) : w.HasType (.apps (.const S ls) as) (.sort .zero) ∧ w.IsElem (.apps (.const k.name ls) (as.take b.nparams)) := by
  have R := w.at_.ready
  obtain ⟨l, h⟩ := h
  have h : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const S ls) as)) (w.at_.tm (.apps (.const S ls) as)) (.sort l) := h
  rw [tm_apps w] at h
  obtain ⟨B, f, c, C⟩ := ctor_is I.decl I.ctor I.induct h
  obtain ⟨A, h2⟩ := C.elem h
  have h0 := (C.flags I.type I.name).2.2 hK
  refine ⟨?_, A, ?_⟩
  · show In _ _ _ (w.at_.tm _) (.sort .zero)
    rw [tm_apps w]
    obtain ⟨⟩ := C.type
    have hl := former_arity R w.at_.ctx C.tmem (T := tyD H B f) h
    exact ⟨.sortc (former_sort w.at_.steps w.at_.typed w.at_.ctx C.block C.fam hl h) trivial (level_zero fun v => by rw [Level.eval_inst]; exact h0 _), prop_ty⟩
  · show In _ _ _ (w.at_.tm _) A
    rw [tm_apps w, List.map_take]; exact h2

theorem tm_projs (w : World (own Φ H)) {T : Name} {e : Tree} {n : Nat} : (R.projs T e n).map w.at_.tm = prjs T (w.at_.tm e) n := by
  simp only [R.projs, prjs, List.map_map]; rfl

/-- Eta for elements of a structure of the file, and when two of them are equal. -/
theorem eta_of (I : IsCtor Φ S b t k) (hE : t.HasEta b) (w : World (own Φ H)) {ls : List RawLevel} {ps : List Tree} {l : Level}
    (h : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const S ls) ps)) (w.at_.tm (.apps (.const S ls) ps)) (.sort l)) {x : Term}
    (hx : J w.at_.E w.at_.n w.at_.Γ x x (w.at_.tm (.apps (.const S ls) ps))) :
    J w.at_.E w.at_.n w.at_.Γ x (apps (.const k.name (ls.map (lev w.at_.lv))) (ps.map w.at_.tm ++ prjs S x k.nfields)) (w.at_.tm (.apps (.const S ls) ps)) ∧
    ∀ {y : Term}, J w.at_.E w.at_.n w.at_.Γ y y (w.at_.tm (.apps (.const S ls) ps)) → (∀ i, i < k.nfields → ∀ U, J w.at_.E w.at_.n w.at_.Γ (.proj S i x) (.proj S i x) U →
      J w.at_.E w.at_.n w.at_.Γ (.proj S i y) (.proj S i y) U → J w.at_.E w.at_.n w.at_.Γ (.proj S i x) (.proj S i y) U) → J w.at_.E w.at_.n w.at_.Γ x y (w.at_.tm (.apps (.const S ls) ps)) := by
  have R := w.at_.ready
  rw [tm_apps w] at h hx ⊢
  obtain ⟨B, f, c, C⟩ := ctor_is I.decl I.ctor I.induct h
  have he := (C.flags I.type I.name).2.1 hE
  obtain ⟨h1, -, -⟩ := block_etaEqn w.at_.steps w.at_.typed w.at_.ctx C.block C.fam C.height C.ctor he
  obtain ⟨⟩ := C.type
  have hl := former_arity R w.at_.ctx C.tmem (T := tyD H B f) h
  obtain ⟨_, hE', -, -⟩ := decl_at w.at_.steps C.block
  obtain ⟨_, _, hb⟩ := hE'.blk
  rw [show (tyD H B f).indices = [] from (hb.bj.proj f C.fam h1.1).2.1] at hl
  have := block_eta w.at_.steps w.at_.typed w.at_.ctx C.block C.fam C.height C.ctor he hl hx
  rw [C.name, C.fields] at this
  exact this

theorem own_eta (I : IsCtor Φ S b t k) (hE : t.HasEta b) (w : World (own Φ H)) {ls : List RawLevel} {ps : List Tree} {e : Tree} (_ : w.Sat (.apps (.const S ls) ps))
    (h : w.HasType e (.apps (.const S ls) ps)) : w.DefEq e (.apps (.const k.name ls) (ps ++ (List.range k.nfields).map fun i => .proj S i e)) := by
  obtain ⟨h1, _, h2⟩ := h
  show ∃ A, J w.at_.E w.at_.n w.at_.Γ (w.at_.tm e) (w.at_.tm _) A
  rw [tm_apps w, List.map_append, show ((List.range k.nfields).map fun i => Tree.proj S i e).map w.at_.tm = _ from tm_projs w]
  exact ⟨_, (eta_of I hE w h2 h1).1⟩

theorem own_struct (I : IsCtor Φ S b t k) (hE : t.HasEta b) (w : World (own Φ H)) {ls : List RawLevel} {as : List Tree} (hs : w.Sat (.apps (.const S ls) as))
    (h : w.IsType (.apps (.const S ls) as)) : w.Struct S k.nfields (w.tm (.apps (.const S ls) as)) := by
  have R := w.at_.ready
  obtain ⟨l, h⟩ := h
  refine ⟨hs.1 _ (Tree.consts_head _ _ rfl), fun x hx ⟨l', hx'⟩ => ?_, fun x y hx hy he => ?_⟩
  · have h' : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const S ls) as)) (w.at_.tm (.apps (.const S ls) as)) (.sort l) := h
    have hx := hx.1
    have hx : J w.at_.E w.at_.n w.at_.Γ x x (w.at_.tm (.apps (.const S ls) as)) := hx
    rw [tm_apps w] at h' hx
    obtain ⟨B, f, c, C⟩ := ctor_is I.decl I.ctor I.induct h'
    obtain ⟨⟩ := C.type
    exact former_not_type R w.at_.ctx (T := tyD H B f) C.con hx hx'
  · refine ⟨_, (eta_of I hE w h hx.1).2 hy.1 fun i hi U h1 h2 => ?_⟩
    have ty {z : Term} (h : J w.at_.E w.at_.n w.at_.Γ z z U) : w.Typed z := typed_of R w.at_.ctx h
    rcases he i hi (ty h1) (ty h2) with ⟨⟨P, p1, p2⟩, -⟩ | e
    · have ⟨_, e⟩ := (p2.1.uniq R w.at_.ctx h1).eq R.cl w.at_.ctx ⟨_, p1.1⟩
      exact .proofIrrel (self_right R w.at_.ctx (at_type R w.at_.ctx e p1.1)) h1 h2
    · have ⟨_, e⟩ := e (ty h1) (ty h2); exact at_type R w.at_.ctx e h1

theorem own_projTy (I : OneCtor Φ S b t k) (hp : t.flags.projects) : R.ProjLaw (own Φ H) S k.name b.nparams (t.Big b) where
  supp us := .of_sub (fun c hc => by rw [show c = _ from hc, ctor_home I.toIsCtor]; exact rfl) fun _ h => h.elim
  ctor w us ps e hl _ h := by
    obtain ⟨-, _, h⟩ := h
    have h : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const S us) ps)) (w.at_.tm (.apps (.const S us) ps)) _ := h
    rw [tm_apps w] at h
    obtain ⟨B, f, c, C⟩ := ctor_is I.decl I.ctor I.induct h
    obtain ⟨A, h2⟩ := C.elem h
    refine ⟨A, ?_⟩
    show In _ _ _ (w.at_.tm _) A
    rw [List.take_of_length_le (by simp [hl])] at h2
    rw [tm_apps w]; exact h2
  field w us ps e i D G hl _ h h' hb := by
    obtain ⟨h1, _, h⟩ := h
    have h : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const S us) ps)) (w.at_.tm (.apps (.const S us) ps)) _ := h
    have h1 : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm e) (w.at_.tm e) (w.at_.tm (.apps (.const S us) ps)) := h1
    have h2 : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const k.name us) (ps ++ R.projs S e i))) (w.at_.tm (.apps (.const k.name us) (ps ++ R.projs S e i))) (.pi (w.at_.tm D) _) := h'.1
    rw [tm_apps w] at h h1 h2
    rw [List.map_append, tm_projs w] at h2
    obtain ⟨B, f, c, C⟩ := ctor_is I.decl I.ctor I.induct h
    have hi : f.indices = [] := by
      obtain ⟨⟩ := C.type
      have l := former_arity w.at_.ready w.at_.ctx C.tmem (T := tyD H B f) h
      rw [C.nparams, List.length_map, hl] at l
      exact List.eq_nil_of_length_eq_zero (show (tyD H B f).indices.length = 0 by omega)
    have hF := (C.flags I.type I.name).1 hp (I.name ▸ I.one) hi
    refine ⟨?_, (in_pi w.at_.ready w.at_.ctx h2).2.1⟩
    show J _ _ _ (.proj S i (w.at_.tm e)) (.proj S i (w.at_.tm e)) (w.at_.tm D)
    have hnp : (ps.map w.at_.tm).length = B.params.length := by simpa [hl] using C.reads.nparams.symm
    have hD : ¬ t.Big b → (∃ T, J w.at_.E w.at_.n w.at_.Γ (.proj S i (w.at_.tm e)) (.proj S i (w.at_.tm e)) T) ∨ J w.at_.E w.at_.n w.at_.Γ (w.at_.tm D) (w.at_.tm D) (.sort .zero) := fun hn =>
      (hb.resolve_left hn).imp (fun ⟨_, h⟩ => ⟨_, h.1⟩) fun h => h.1
    obtain ⟨⟩ := C.type
    rw [← C.name] at h2
    by_cases hF' : f.hasProj
    case neg =>
      obtain ⟨g1, g2, g3, g4⟩ := hF.resolve_left hF'
      have h1c : f.ctors = [c] := by
        obtain ⟨c', e⟩ := List.length_eq_one_iff.1 g4
        have := C.ctor; rw [e] at this ⊢; rw [List.mem_singleton.1 this]
      exact prf_field w.at_.steps w.at_.typed C.block C.fam h1c hi C.height hF' g2 (C.proofs g1 g2) w.at_.ctx hnp h1 h2 (hD g3).symm
    have hF := hF'
    exact proj_field w.at_.steps w.at_.typed w.at_.ctx C.block C.fam C.height hF C.ctor hnp h1 h2

theorem own_iota (hA : Φ.Proper) (r k : Name) (R : Recursor) (u : Rule) (ls us : List RawLevel) (before is ps fs : List Tree) (hr : Φ.rule r k = some (R, u))
    (hl : ls.length = R.params.length) (hb : before.length = R.nparams + R.nmotives + R.nminors) (hi : is.length = R.nindices) (hf : fs.length = u.nfields) :
    Red (own Φ H) (.apps (.const r ls) (before ++ is ++ [.apps (.const k us) (ps ++ fs)])) ((u.rhs.instL R.params ls).apps (before ++ fs)) := by
  obtain ⟨b, hd, hR, rfl, hu, rfl⟩ : ∃ b, Φ.decl (Φ.home r) = some (.block b) ∧ R ∈ b.recs ∧ R.name = r ∧ u ∈ R.rules ∧ u.ctor = k := by
    unfold Table.rule at hr
    split at hr
    · next b hd =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact ⟨b, hd, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, List.mem_of_find?_eq_some hv, by simpa using List.find?_some hv⟩
    · cases hr
  have hm : u.rhs ∈ b.trees := List.mem_append_right _ (List.mem_flatMap.2 ⟨R, hR, List.mem_map_of_mem hu⟩)
  have sub {a : Tree} (ha : a ∈ before ++ fs) : a ∈ before ++ is ++ [.apps (.const u.ctor us) (ps ++ fs)] ∨ a ∈ fs := by
    rcases List.mem_append.1 ha with h | h
    · exact .inl (by simp [h])
    · exact .inr h
  refine ⟨⟨fun x hx => ?_, fun w h a ha => ?_⟩, fun w _ t => ?_⟩
  · rw [Tree.atoms_apps, Tree.atoms_instL_eq, bare hA hd _ hm] at hx
    rcases hx with hx | ⟨a, ha, hx⟩
    · exact hx.elim
    · rw [Tree.atoms_apps]
      refine .inr ?_
      rcases sub ha with h | h
      · exact ⟨a, h, hx⟩
      · exact ⟨_, List.mem_append_right _ (.head _), by rw [Tree.atoms_apps]; exact .inr ⟨a, List.mem_append_right _ h, hx⟩⟩
  · rw [Tree.consts_apps, Tree.consts_instL_eq] at ha
    rw [Tree.consts_apps] at h
    rcases ha with ha | ⟨a', ha', hx⟩
    · exact own_uses w _ _ (h _ (.inl rfl)) hd a ⟨_, hm, ha⟩
    · refine h a (.inr ?_)
      rcases sub ha' with h | h
      · exact ⟨a', h, hx⟩
      · exact ⟨_, List.mem_append_right _ (.head _), by rw [Tree.consts_apps]; exact .inr ⟨a', List.mem_append_right _ h, hx⟩⟩
  have Rd := w.at_.ready
  obtain ⟨T, t⟩ := of_typed Rd w.at_.ctx t
  have t : J w.at_.E w.at_.n w.at_.Γ (w.at_.tm (.apps (.const R.name ls) (before ++ is ++ [.apps (.const u.ctor us) (ps ++ fs)])))
    (w.at_.tm (.apps (.const R.name ls) (before ++ is ++ [.apps (.const u.ctor us) (ps ++ fs)]))) T := t
  rw [tm_apps w, List.append_assoc, List.map_append, List.map_append, List.map_singleton, tm_apps w, List.map_append] at t
  obtain ⟨B, hB, hr, -⟩ := block_of hd t
  obtain ⟨q, j, f, c, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr.rule R hR u hu
  have he : e = _ := Option.some.inj (h2.symm.trans (TE.iota_get h1))
  have hq : e ∈ B.iotaEqns := List.mem_of_getElem? h2
  have hE : e ∈ w.at_.V.eqns := List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_left _ hq)⟩
  have t' := t
  rw [← List.append_assoc, apps_append] at t'
  obtain ⟨_, _, -, hm'⟩ := J.app_inv Rd.cl w.at_.ctx t'
  rw [← h3, ← h4] at t
  rw [← h4] at hm'
  obtain ⟨a, s⟩ := block_iota w.at_.steps w.at_.typed w.at_.ctx hB h1 (by simp [hb, h6]) (by simp [hi, h7]) (by simp [hf, h8]) t hm'
  have hL : TE.LevelD H (.induct B) := w.at_.steps.level _ hB
  have hn : H (TE.eqnName e) = H (blockKey B) := hL.eqn (List.mem_append_left _ (List.mem_append_left _ hq))
  obtain ⟨_, t0⟩ := apps_head Rd.cl w.at_.ctx t
  obtain ⟨kr, k1, k2, l⟩ := const_of t0
  have hc : H (B.recName j) = H (blockKey B) := hL.2 _ (List.mem_append_right _ (TE.recConst_eq (TE.allCtors_mem (List.mem_of_getElem? h1)).1))
  have hfit : Fits (H (blockKey B) + 2) w.at_.M (ls.map (lev w.at_.lv)) := by
    have : Fits (H kr.name + 2) w.at_.M (ls.map (lev w.at_.lv)) := l.fit
    rwa [k2, hc] at this
  have hlen : (ls.map (lev w.at_.lv)).length = B.recUnivs := by rw [List.length_map, hl, h5]
  obtain ⟨U, -, g⟩ := eqn_step Rd w.at_.ctx hE (k := H (TE.eqnName e) + 2) rfl (w.at_.typed.eqn e hE) (Θ := Tele.instL (B.recPrefix ++ TE.fldT B c) (TE.mL B))
    (l := (apps (.const (B.recName j) B.recLevels) (TE.rargsT B f c)).instL (TE.mL B)) (r := (TE.rhsT B q c).instL (TE.mL B))
    (by rw [he]; exact TE.mL_first.trans instL_lams) (by rw [he]; exact TE.mL_first.trans instL_lams) (by rw [instL_apps]; exact fun _ _ => apps_ne (by simp [instL]) (by simp)) (by rw [he]; exact hlen) l.sc (hn ▸ hfit) a
  obtain ⟨-, X, h10⟩ := h9.at_ (Γ := w.at_.Γ) (v := w.at_.val) Rd (Inj.ready w.at_.steps w.at_.typed) hl w.at_.lvs hfit
  have g := g h10
  refine ⟨T, ?_⟩
  show J _ _ _ (w.at_.tm _) (w.at_.tm _) T
  rw [tm_apps w, tm_apps w, List.append_assoc, List.map_append, List.map_append, List.map_append, List.map_singleton, tm_apps w, List.map_append, ← h3, ← h4]
  exact .trans s (at_type Rd w.at_.ctx (swap Rd w.at_.ctx g) (self_right Rd w.at_.ctx s))
end

/-- **What the declarations of a file give the program holds over our rules, within every budget.** -/
theorem own_facts {Φ : Table} {H : Heights} (hA : Φ.Proper) : (own Φ H).Facts where
  const := own_const hA
  lit := own_lit
  decl := own_decl
  uses := own_uses
  declared := own_declared
  levels := own_levels
  delta := own_delta hA
  proj := own_proj
  iota := own_iota hA
  kLike := own_kLike
  eta := own_eta
  struct := own_struct
  projTy := own_projTy
  quotLift := own_quotLift
  quotInd := own_quotInd

end Soulgem.Rules

#print axioms Soulgem.Rules.own_facts
