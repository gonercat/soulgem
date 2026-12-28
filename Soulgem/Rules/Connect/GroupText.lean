module

public import Soulgem.Rules.Connect.RecsNear

/-! The groups from which the program generates the recursors: their levels, arguments and texts. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

theorem tm_below {ps : List Name} {t : Tree} : ∀ {n : Nat}, (∀ i, t.reads i → i < n) → (tm ps t).Below n := by
  have up {t : Tree} {n : Nat} (h : ∀ i, t.reads (i + 1) → i < n) : ∀ i, t.reads i → i < n + 1 := fun i hi => by
    cases i with
    | zero => omega
    | succ i => have := h i hi; omega
  induction t with
  | atom | sort | const => intros; trivial
  | lit => intros; trivial
  | bvar i => intro n h; exact h i rfl
  | app f a h1 h2 => intro n h; exact ⟨h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr hi)⟩
  | lam A b h1 h2 | pi A b h1 h2 => intro n h; exact ⟨h1 fun i hi => h i (.inl hi), h2 (up fun i hi => h i (.inr hi))⟩
  | letE A v b h1 h2 h3 =>
    intro n h
    exact ⟨h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (.inl hi)), h3 (up fun i hi => h i (.inr (.inr hi)))⟩
  | proj _ _ e h1 => intro n h; exact h1 h

/-- The first `n` binders of a term, and the rest. -/
def cutPis : Nat → Term → Tele × Term
  | n + 1, .pi A b => (A :: (cutPis n b).1, (cutPis n b).2)
  | _, t => ([], t)

theorem cutPis_pis {X : Term} : ∀ {Δ : Tele}, cutPis Δ.length (pis Δ X) = (Δ, X)
  | [] => by cases X <;> rfl
  | A :: Δ => by
    have := cutPis_pis (X := X) (Δ := Δ)
    show cutPis (Δ.length + 1) (.pi A (pis Δ X)) = _
    rw [cutPis, this]

/-- A text that a scan cuts after `n` binders is a function type with `n` binders. -/
theorem cut_text {ps : List Name} {n : Nat} {t g x : Tree} (h : t.cut n = some (g, x)) : ∃ Δ : Tele, Δ.length = n ∧ tm ps t = pis Δ (tm ps x) := by
  obtain ⟨ds, h1, h2, -⟩ := Tree.cut_foldr h
  exact ⟨ds.map (tm ps), by simpa using h1, by rw [h2, Port.tm_foldr .pi]; rfl⟩

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E E' : LeanRules.Env}

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D)
include H

theorem self_levels : ∀ l ∈ selfLevels r.params, l.levelsIn r.params := fun l hl => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
  simpa [RawLevel.levelsIn] using hu

/-- The levels and the arguments of a group, as terms. -/
structure GroupOK (E' : LeanRules.Env) (k : Nat × Nat) : Prop where
  block : (Port.grp S Φ r k.1).block = S.record Φ r k.1
  nparams : (Port.grp S Φ r k.1).params.length = (S.record Φ r k.1).nparams
  nlevels : (Port.grp S Φ r k.1).levels.length = (S.record Φ r k.1).params.length
  levels : ∀ l ∈ (Port.grp S Φ r k.1).levels, l.levelsIn r.params
  params : ∀ t ∈ (Port.grp S Φ r k.1).params, t.levelsIn r.params
  at_ : ∀ (p : Nat) f, (S.classes Φ r)[p]? = some k → (blockOf Φ r S F).fams[p]? = some f → ∀ n, f.at (blockOf Φ r S F) n =
    apps (.const n ((Port.grp S Φ r k.1).levels.map (lv r.params))) ((Port.grp S Φ r k.1).params.map (tm r.params))
  record : (S.record Φ r k.1).LevelsOK

include T in
theorem group_ok {p : Nat} {k : Nat × Nat} (hk : (S.classes Φ r)[p]? = some k) : GroupOK (Φ := Φ) (r := r) (S := S) (F := F) E' k := by
  obtain ⟨g, s⟩ := k
  obtain ⟨b1, b2, -⟩ := DSkel.class_pos hk
  have hv : (varsAt S.np 0 S.np).map (tm r.params) = vars S.np 0 := by rw [Port.varsAt_vars (by omega)]; congr 1; omega
  cases g with
  | zero =>
    refine ⟨rfl, by simp only [Port.grp, DSkel.groupAt, Port.varsAt_length]; exact (np_eq H).symm, by simp [Port.grp, DSkel.groupAt, Port.self, DSkel.record], self_levels H, ?_, fun p f hp hf n => ?_, H.levels⟩
    · intro t ht; obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht; rfl
    · rcases fams_from H hf with ⟨_, _, -, -, h1, h2⟩ | ⟨g, s, J, h1, -⟩
      · simp only [Port.grp, DSkel.groupAt, Port.self, hv, Port.params_of_nodup H.facts.names]
        rw [h1]; simp [famOf, Family.at, blockOf]
      · cases hp.symm.trans h1
  | succ g =>
    have hJ := List.getElem?_eq_getElem (l := S.insts) (i := g) b1
    have hrec : S.record Φ r (g + 1) = recordOf Φ r S.insts[g].head := by simp [DSkel.record, hJ]
    have e : Port.grp S Φ r (g + 1) = ⟨recordOf Φ r S.insts[g].head, S.insts[g].levels, S.insts[g].params.map fun t => t.put (S.baseAt r (Port.self r) S.np) 0⟩ := by
      simp [Port.grp, DSkel.groupAt, hJ, self_eq, Tree.instL_self, RawLevel.subst_self]
    have hl := H.facts.instLevels _ (List.getElem_mem (l := S.insts) (n := g) (by simpa using (List.getElem?_eq_some_iff.1 hJ).1))
    obtain ⟨b', B₀, gF, t, A, P⟩ := place T H hJ (hrec ▸ b2)
    refine ⟨by rw [e, hrec], by rw [e, hrec, List.length_map]; exact (H.records.inst g _ hJ).1, by rw [e, hrec]; exact (H.records.inst g _ hJ).2, by rw [e]; exact hl.2, ?_, fun p f hp hf n => ?_, ?_⟩
    · rw [e]
      intro t ht
      replace ht : t ∈ S.insts[g].params.map fun t => t.put (S.baseAt r (Port.self r) S.np) 0 := ht
      obtain ⟨t₀, h₀, rfl⟩ := List.mem_map.1 ht
      refine Tree.levelsIn_put (fun i => ?_) (hl.1 t₀ h₀) 0
      have hv' : ∀ t ∈ varsAt S.np 0 S.np, t.levelsIn r.params := fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht; rfl
      unfold DSkel.baseAt
      split
      · exact Tree.levelsIn_apps (by rw [Tree.levelsIn, List.all_eq_true]; exact self_levels H) hv'
      · exact argsAt_levels hv' _
    · rcases fams_from H hf with ⟨_, _, h0, -⟩ | ⟨g', s', J, h1, -, hJ', -, -, -, h3, -⟩
      · cases hp.symm.trans h0
      · cases hp.symm.trans h1
        cases hJ.symm.trans hJ'
        rw [e, h3]
        simp only [famOf, Family.at, List.map_map]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        rw [Function.comp_apply, tm_put0, instMany]
        refine tm_agree fun i hi => ?_
        have hi := ((H.facts.groups.insts g _ hJ).2.1.has t ht).reads i hi
        rw [base_len H] at hi
        have hl : (selves r S).length = r.types.length := by simp [selves]
        unfold DSkel.baseAt
        split
        · next h =>
          have hj : r.types.length - 1 - i < r.types.length := by omega
          rw [List.getElem?_reverse (hl ▸ h), hl]
          simp only [selves, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, tm_apps, tm, List.getD_eq_getElem?_getD]
          rw [Port.varsAt_vars (by omega), Port.self, Port.params_of_nodup H.facts.names]; simp
        · next h =>
          rw [List.getElem?_eq_none (by simp [hl]; omega), Port.tm_argsAt, Port.varsAt_vars (by omega), hl]
          simp only [Option.getD_none]
          simp [vars, show i - r.types.length < S.params.length by omega]
    · rw [hrec, P.record]; exact P.body.levels

end

/-- A text at the levels and arguments of a group. -/
theorem put_scoped {ps qs : List Name} {ls : List RawLevel} {as : List Tree} {t : Tree} (h1 : ∀ l ∈ ls, l.levelsIn ps) (h2 : ls.length = qs.length) (h3 : ∀ a ∈ as, a.levelsIn ps)
    (h : t.levelsIn qs) : (tm ps ((t.instL qs ls).put (argsAt as) 0)).LScoped ps.length :=
  Port.tm_lscoped (Tree.levelsIn_put (argsAt_levels h3) (Tree.levelsIn_instL h1 h2 h) 0)

theorem pis_lscoped {n : Nat} {X : Term} : ∀ {Δ : Tele}, (pis Δ X).LScoped n → (∀ A ∈ Δ, A.LScoped n) ∧ X.LScoped n
  | [], h => ⟨nofun, h⟩
  | A :: Δ, h => have ⟨h1, h2⟩ := pis_lscoped (Δ := Δ) h.2; ⟨fun B hB => (List.mem_cons.1 hB).elim (· ▸ h.1) (h1 B), h2⟩

theorem apps_lscoped {n : Nat} : ∀ {as : List Term} {f : Term}, (apps f as).LScoped n → f.LScoped n ∧ ∀ a ∈ as, a.LScoped n
  | [], _, h => ⟨h, nofun⟩
  | a :: as, f, h => have ⟨h1, h2⟩ := apps_lscoped (as := as) (f := .app f a) h; ⟨h1.1, fun b hb => (List.mem_cons.1 hb).elim (· ▸ h1.2) (h2 b)⟩

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D)
include H T

/-- **The type of a constructor of class `k`, read**: its fields, then the family at its indices. -/
theorem ctor_read {p i : Nat} {k : Nat × Nat} {f : Family} {q : Soulgem.Ctor} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hq : (S.ctorsAt Φ r k)[i]? = some q) :
    ∃ Δ is, ctorText Φ r S k q = pis Δ (apps ((f.at (blockOf Φ r S F) f.name).shift Δ.length 0) is) ∧ Δ.length = q.nfields ∧ is.length = (S.typeAt Φ r k).nindices ∧
      (ctorText Φ r S k q).LScoped r.params.length ∧ q.params.length = (Port.grp S Φ r k.1).levels.length ∧
      Port.Fine q.params (Port.grp S Φ r k.1).params.length ((Port.grp S Φ r k.1).block.rest q.type) ∧
      ∃ x, ((Port.grp S Φ r k.1).block.rest q.type).cut q.nfields = some x ∧ x.2.headed := by
  have G : GroupOK (F := F) E k := group_ok H T hk
  obtain ⟨t, ht, ht'⟩ := class_type H (List.mem_of_getElem? hk)
  have hq' := List.mem_of_getElem? hq
  rw [DSkel.ctorsAt, ht'] at hq'
  obtain ⟨h1, h2, h3, h4, x, as, h5, h6⟩ := (H.records.record k.1).ctor t (List.mem_of_getElem? ht) q hq'
  have h7 := (ctor_levels G.record (List.mem_filter.1 hq').1).2
  have hn : f.name = t.name := by
    obtain ⟨k', o, a, e, h8, h9⟩ := fams_get H hf
    cases hk.symm.trans h8
    rw [h9]; simp [famOf, ht']
  have hl : (Port.grp S Φ r k.1).levels.length = q.params.length := G.nlevels.trans h3.symm
  have e : ctorText Φ r S k q = tm r.params (((((S.record Φ r k.1).rest q.type).instL q.params (Port.grp S Φ r k.1).levels).put (argsAt (Port.grp S Φ r k.1).params) 0)) := by
    rw [ctorText, DSkel.restIn, G.block]
  obtain ⟨Δ, h8, h9⟩ := cut_text (ps := r.params) (Tree.cut_put (argsAt (Port.grp S Φ r k.1).params) (d := 0) (Tree.cut_instL (ps := q.params) (ls := (Port.grp S Φ r k.1).levels) h6))
  rw [Tree.instL_applied, Tree.put_apps, tm_apps, Tree.instL, map_param_subst h4 hl] at h9
  simp only [List.map_append, Tree.put, tm] at h9
  refine ⟨Δ, ((as.map (·.instL q.params (Port.grp S Φ r k.1).levels)).map (·.put (argsAt (Port.grp S Φ r k.1).params) (0 + q.nfields))).map (tm r.params), e.trans (h9.trans (congrArg (pis Δ) ?_)), h8, ?_, ?_, hl.symm, ?_, _, by rw [G.block]; exact h6, ?_⟩
  · rw [G.at_ p f hk hf, shift_apps, hn, ← apps_append]
    refine congrArg (fun l => apps _ (l ++ _)) ?_
    refine List.ext_getElem (by simp [Port.varsAt_length, G.nparams]) fun j j1 j2 => ?_
    have j3 : j < (S.record Φ r k.1).nparams := by simpa [Port.varsAt_length] using j1
    simp only [List.getElem_map, varsAt, List.getElem_range, Tree.instL]
    rw [Port.tm_put]
    simp only [tm, Term.subst, upn_eq, h8]
    rw [ite_eq_right (by omega), Port.tm_argsAt, List.getElem?_reverse (by simp [G.nparams]; omega)]
    simp only [List.length_map, G.nparams, Nat.zero_add]
    rw [show (S.record Φ r k.1).nparams - 1 - ((S.record Φ r k.1).nparams + q.nfields - 1 - j - q.nfields) = j by omega, List.getElem?_eq_getElem (by simpa [G.nparams] using j3)]
    simp
  · simp [h5, ht']
  · rw [e]; exact put_scoped G.levels hl G.params h7
  · rw [G.block, G.nparams]; exact ⟨h7, tm_below h2⟩
  · have : ∀ {l : List Tree} {f : Tree}, f.headed → (f.apps l).headed := by
      intro l
      induction l with
      | nil => exact fun h => h
      | cons a l ih => exact fun h => ih (f := .app _ a) h
    exact this rfl

omit H T in
theorem pis_eqL_len {X Y : Term} : ∀ {Δ Δ' : Tele}, Δ.length = Δ'.length → (pis Δ X).EqUpToLevels (pis Δ' Y) → Pts EqUpToLevels Δ Δ' ∧ X.EqUpToLevels Y
  | [], [], _, h => ⟨.nil, h⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | A :: Δ, B :: Δ', hl, h => have ⟨h1, h2⟩ := pis_eqL_len (Δ := Δ) (Δ' := Δ') (Nat.succ.inj hl) h.2; ⟨.cons h.1 h1, h2⟩

/-- **The type of class `k`, read**: its indices are those of the block, up to the spelling of levels. -/
theorem type_read {p : Nat} {k : Nat × Nat} {f : Family} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f) :
    ∃ Δ X, tm r.params (S.typeIn Φ r (Port.self r) S.np k (S.typeAt Φ r k)) = pis Δ X ∧ Δ.length = (S.typeAt Φ r k).nindices ∧ (∀ A ∈ Δ, A.LScoped r.params.length) ∧
      Pts EqUpToLevels f.indices Δ ∧ (Port.typeRaw S Φ r k).1.length = (Port.grp S Φ r k.1).levels.length ∧
      Port.Fine (Port.typeRaw S Φ r k).1 (Port.grp S Φ r k.1).params.length (Port.typeRaw S Φ r k).2 := by
  have G : GroupOK (F := F) E k := group_ok H T hk
  obtain ⟨t, ht, ht'⟩ := class_type H (List.mem_of_getElem? hk)
  obtain ⟨x, hx⟩ := H.records.indices k (List.mem_of_getElem? hk) t ht
  obtain ⟨k', o, a, e, h1, h2⟩ := fams_get H hf
  cases hk.symm.trans h1
  obtain ⟨ix, h3, h4⟩ := H.flat.indices p k hk
  have hfi : f.indices = ix.map fun x => tm r.params x.1 := by rw [h2]; simp [famOf, List.getD_eq_getElem?_getD, h3]
  have h5 : p < F.own.length := by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 hk).1
  have h6 := H.flatTyping.own p _ ix (List.getElem?_eq_getElem h5) h3
  have hft : (blockOf Φ r S F).famType f = tm r.params F.own[p] := by
    rw [h6, Port.tm_foldr .pi, Block.famType, hfi, H.flat.level, List.map_map]; rfl
  have key : ∀ {qs : List Name} {u : Tree}, u.levelsIn qs → qs.length = (Port.grp S Φ r k.1).levels.length → (∀ i, u.reads i → i < (Port.grp S Φ r k.1).params.length) →
      S.typeRest Φ r k t = u → Port.typeRaw S Φ r k = (qs, u) →
      S.typeIn Φ r (Port.self r) S.np k (S.typeAt Φ r k) = (u.instL qs (Port.grp S Φ r k.1).levels).put (argsAt (Port.grp S Φ r k.1).params) 0 →
      (tm r.params F.own[p]).EqUpToLevels (tm r.params ((u.instL qs (Port.grp S Φ r k.1).levels).put (argsAt (Port.grp S Φ r k.1).params) 0)) →
      ∃ Δ X, tm r.params (S.typeIn Φ r (Port.self r) S.np k (S.typeAt Φ r k)) = pis Δ X ∧ Δ.length = (S.typeAt Φ r k).nindices ∧ (∀ A ∈ Δ, A.LScoped r.params.length) ∧
      Pts EqUpToLevels f.indices Δ ∧ (Port.typeRaw S Φ r k).1.length = (Port.grp S Φ r k.1).levels.length ∧
      Port.Fine (Port.typeRaw S Φ r k).1 (Port.grp S Φ r k.1).params.length (Port.typeRaw S Φ r k).2 := by
    intro qs u j1 j2 j3 j4 j5 j6 j7
    rw [j4] at hx
    have j8 := put_scoped (ps := r.params) G.levels j2.symm G.params j1
    obtain ⟨Δ, j9, j10⟩ := cut_text (ps := r.params) (Tree.cut_put (argsAt (Port.grp S Φ r k.1).params) (d := 0) (Tree.cut_instL (ps := qs) (ls := (Port.grp S Φ r k.1).levels) hx))
    rw [j10] at j7 j8
    rw [← hft, Block.famType] at j7
    refine ⟨Δ, _, by rw [j6]; exact j10, by rw [j9, ht'], (pis_lscoped j8).1, (pis_eqL_len ?_ j7).1, ?_⟩
    · rw [j9, hfi, List.length_map, h4, ht']
    · rw [j5]; exact ⟨j2, j1, tm_below j3⟩
  obtain ⟨g, s⟩ := k
  obtain ⟨b1, b2, b3⟩ := DSkel.class_pos hk
  cases g with
  | zero =>
    have b2 : s < r.types.length := b2
    have hps : p = s := b3.trans (Nat.zero_add s)
    subst hps
    have h7 : S.own[p]? = some F.own[p] := (H.flat.own p b2).symm.trans (List.getElem?_eq_getElem h5)
    obtain ⟨-, h8⟩ := H.records.ownReads _ (List.mem_of_getElem? h7)
    have h9 := H.flatOwn _ (List.getElem_mem h5)
    refine key (qs := r.params) h9 (by simp [Port.grp, DSkel.groupAt, Port.self]) (fun i hi => ?_) (by simp [DSkel.typeRest, h7]) (by simp [Port.typeRaw, h7]) (by simp [DSkel.typeIn, h7, Port.grp, DSkel.groupAt]) ?_
    · have := h8 i hi
      rw [G.nparams]; show i < r.nparams; rw [np_eq H]; exact this
    · simp only [Port.grp, DSkel.groupAt, self_eq, Tree.instL_self]
      rw [tm_put0]
      refine (congrArg (EqUpToLevels _) ((tm_agree (τ := .var) fun i hi => ?_).trans subst_var)).mpr LeanRules.Term.eqUp_refl
      have h10 := h8 i hi
      rw [Port.tm_argsAt, Port.varsAt_vars (by omega)]
      simp [vars, h10]
  | succ g =>
    have hJ := List.getElem?_eq_getElem (l := S.insts) (i := g) b1
    have hrec : S.record Φ r (g + 1) = recordOf Φ r S.insts[g].head := by simp [DSkel.record, hJ]
    obtain ⟨b', k1, k2, k3, -, k4, -⟩ := (H.facts.groups.insts g _ hJ).2.1.block
    have hr : recordOf Φ r S.insts[g].head = b' := by simp [recordOf, k1]
    have hs : s < b'.types.length := by rw [← hr, ← hrec]; exact b2
    have hA := List.getElem?_eq_getElem (l := S.insts[g].group.own) (i := s) (by omega)
    have ht2 : b'.types[s]? = some t := by rw [← hr, ← hrec]; exact ht
    obtain ⟨-, k5, k6⟩ := k4 s t _ ht2 hA
    have h7 := H.flat.types p g s _ _ hk hJ hA
    rw [List.getElem?_eq_getElem h5, Option.some.injEq] at h7
    have hb : (Port.grp S Φ r (g + 1)).block = b' := by rw [G.block, hrec, hr]
    have hlv : (Port.grp S Φ r (g + 1)).levels = S.insts[g].levels := by simp [Port.grp, DSkel.groupAt, hJ, self_eq, RawLevel.subst_self]
    have k7 := type_levels (hr ▸ hrec ▸ G.record) (List.mem_of_getElem? ht2)
    have k8 := (H.records.record (g + 1)).type t (List.mem_of_getElem? ht)
    obtain ⟨b'', B₀, gF, t', A, P⟩ := place T H hJ (hrec ▸ b2)
    have hb'' : b'' = b' := P.record.symm.trans hr
    subst hb''
    cases ht2.symm.trans P.type
    have k9 := (P.body.type s t gF ht2 P.fam).2.1
    refine key (qs := t.params) k7.2 ?_ (fun i hi => ?_) (by simp [DSkel.typeRest, hrec, hr]) (by simp [Port.typeRaw, ht', hb]) (by simp [DSkel.typeIn, ht', DSkel.restIn, ← hb, Port.grp]) ?_
    · rw [hlv, k9, P.nlevels]
    · rw [G.nparams, hrec, hr, k2]; exact k5 i hi
    · have h12 := spelt_eqL (ps := r.params) k6
      simp only [show S.insts[g].levels.map (·.subst r.params (selfLevels r.params)) = S.insts[g].levels by simp [RawLevel.subst_self], Tree.instL_self] at h12
      rw [h7, tm_ownPut H, hlv]
      refine eqL_trans (eqL_symm (eqL_instMany (Ds := selves r S) h12)) ?_
      rw [tm_put0, tm_put0, tm_args, tm_args]
      have hp : (Port.grp S Φ r (g + 1)).params.map (tm r.params) = (S.insts[g].params.map (tm r.params)).map (·.instMany (selves r S)) := by
        rcases fams_from H hf with ⟨_, _, h0, -⟩ | ⟨g', s', J, h1, -, hJ', -, -, -, h3, -⟩
        · cases hk.symm.trans h0
        · cases hk.symm.trans h1
          cases hJ.symm.trans hJ'
          have h13 := G.at_ p f hk hf f.name
          rw [h3] at h13
          rw [List.map_map]
          exact (term_apps h13).2.2.symm
      rw [hp, instMany_instMany (tm_below fun i hi => by simpa using k5 i ((Tree.reads_instL ..).1 hi))]
      exact LeanRules.Term.eqUp_refl

end

end Soulgem.Conn
