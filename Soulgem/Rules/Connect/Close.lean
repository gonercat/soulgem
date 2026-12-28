module

public import Soulgem.Rules.Connect.Tele

/-! The fields of a constructor with the containers written out: typed over the variables of the declared types, and the text of the record. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem

theorem Tree.consts_put (Φ : Table) {W : Nat → Tree} {x : Lean.Name} {t : Tree} : ∀ {d}, x ∈ (t.put W d).consts Φ → x ∈ t.consts Φ ∨ ∃ i, x ∈ (W i).consts Φ := by
  induction t with
  | bvar => intro d h; simp only [put] at h; split at h
            · exact h.elim
            · rw [Tree.lift_consts] at h; exact .inr ⟨_, h⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro d h; exact h.elim (fun h => (h1 h).imp_left .inl) (fun h => (h2 h).imp_left .inr)
  | letE _ _ _ h1 h2 h3 =>
    intro d h
    exact h.elim (·.elim (fun h => (h1 h).imp_left (.inl ∘ .inl)) fun h => (h2 h).imp_left (.inl ∘ .inr)) (fun h => (h3 h).imp_left .inr)
  | proj _ _ _ h1 => intro d h; exact h.elim (.inl ∘ .inl) fun h => (h1 h).imp_left .inr
  | _ => exact fun h => .inl h

theorem Tree.consts_putL (Φ : Table) {ps : List Lean.Name} {ls : List RawLevel} (t : Tree) : (t.putL ps ls).consts Φ = t.consts Φ := by
  induction t <;> simp_all [putL, consts]

theorem RawBlock.rest_consts {Φ : Table} {b : RawBlock} {t : Tree} : (b.rest t).consts Φ ⊆ t.consts Φ := by
  unfold RawBlock.rest
  cases h : t.cut b.nparams with
  | none => intro x hx; first | exact hx | exact hx.elim
  | some x => exact (Tree.cut_consts h).2

namespace Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

/-- The variable `i` of the second block, in the first: a container is written out over the variables of the declared types. -/
def openSub (Φ : Table) (r : RawBlock) (S F : DSkel) (i : Nat) : Tree :=
  if i < F.own.length then match (S.classes Φ r)[F.own.length - 1 - i]? with
    | some (0, s) => .bvar (r.types.length - 1 - s)
    | some (g + 1, s) => ((S.insts[g]?).map fun J => (Tree.const ((recordOf Φ r J.head).typeNames.getD s .anonymous) J.levels).apps J.params).getD (.sort .zero)
    | none => .sort .zero
  else .bvar (i - F.own.length + r.types.length)

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs)
include H

theorem openSub_put (i : Nat) : (openSub Φ r S F i).put (ownPut r.typeNames r.params S.np) 0 = S.flatPut F Φ r (S.nests Φ r) i := by
  have hl : r.typeNames.length = r.types.length := by simp [RawBlock.typeNames]
  unfold openSub DSkel.flatPut
  split
  · next hi =>
    unfold DSkel.standsFor
    split
    · next s h =>
      have hs : s < r.types.length := (DSkel.class_pos h).2.1
      rw [h]
      simp only [Tree.put, Nat.not_lt_zero, ite_false, Tree.lift_zero, Nat.sub_zero, ownPut, hl, show r.types.length - 1 - s < r.types.length by omega, ite_true]
      rw [show r.types.length - 1 - (r.types.length - 1 - s) = s by omega, show S.np = r.nparams from (np_eq H).symm]
    · next g s h =>
      rw [h]
      cases hJ : S.insts[g]? with
      | none => simp [DSkel.nests, hJ, Tree.put]
      | some J => simp only [DSkel.nests, List.getElem?_map, hJ, Option.map_some, Option.getD_some, Nest.type, Tree.put_apps, Tree.put]
    · next h => rw [h]; rfl
  · simp only [Tree.put, Nat.not_lt_zero, ite_false, Tree.lift_zero, Nat.sub_zero, ownPut, hl, show ¬ i - F.own.length + r.types.length < r.types.length by omega, Nat.add_sub_cancel]

theorem closed_put {t : Tree} : (t.put (openSub Φ r S F) 0).put (ownPut r.typeNames r.params S.np) 0 = t.put (S.flatPut F Φ r (S.nests Φ r)) 0 := by
  rw [Tree.put_put]; exact congrArg (fun W => Tree.put W 0 t) (funext (openSub_put H))

variable (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D)

include hd hc in
theorem openSub_clean (i : Nat) : c ∉ (openSub Φ r S F i).consts Φ := by
  unfold openSub
  split
  · split
    · exact id
    · next g s h =>
      cases hJ : S.insts[g]? with
      | none => exact id
      | some J =>
        obtain ⟨h1, h2⟩ := inst_consts H hd hc (List.mem_of_getElem? hJ)
        simp only [Option.map_some, Option.getD_some, Tree.consts_apps]
        rintro (h3 | ⟨a, ha, h3⟩)
        · have h3 : c = Φ.home _ := h3
          obtain ⟨b', h7, -⟩ := (H.facts.groups.insts g J hJ).2.1.block
          have e : recordOf Φ r J.head = b' := by simp [recordOf, h7]
          have h4 := (DSkel.class_pos h).2.1
          have h4 : s < b'.types.length := by simpa [DSkel.record, hJ, e] using h4
          rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [RawBlock.typeNames] using h4), Option.getD_some, home_type h7 (List.getElem_mem _)] at h3
          exact hc (h3 ▸ h1)
        · exact h2 a ha h3
    · exact id
  · exact id

include hd in
theorem own_cancel {a b : Tree} (ha : c ∉ a.consts Φ) (hb : c ∉ b.consts Φ) (h : a.put (ownPut r.typeNames r.params S.np) 0 = b.put (ownPut r.typeNames r.params S.np) 0) :
    tm r.params a = tm r.params b := by
  have := congrArg (tm r.params) h
  rw [tm_ownPut H, tm_ownPut H] at this
  exact (selves_fresh H hd).cancel (tm_clean hd ha).1 (tm_clean hd hb).1 this

include hd hc in
theorem flat_clean {p i : Nat} {k : Nat × Nat} {G : DCtor} (hk : (S.classes Φ r)[p]? = some k) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    c ∉ ((F.ctorTree p G).put (openSub Φ r S F) 0).consts Φ := fun h =>
  (Tree.consts_put Φ h).elim (H.texts.fresh p i k G hk hG) fun ⟨i, h⟩ => openSub_clean H hd hc i h

include hd hc in
/-- A constructor of a declared type, containers written out, is that of the first block. -/
theorem open_own {s i : Nat} {t : IndType} {q : Soulgem.Ctor} {G : DCtor} (ht : r.types[s]? = some t) (hq : (r.ctorsOf t.name)[i]? = some q) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G) :
    ∃ C, DGroup.ctor ⟨S.own, S.ctors⟩ s i = some C ∧ tm r.params ((F.ctorTree s G).put (openSub Φ r S F) 0) = tm r.params (S.ctorTree s C) := by
  obtain ⟨G', h1, h2, -⟩ := own_ctor H hd hc ht hq
  cases h1.symm.trans hG
  obtain ⟨-, -, C, hC, h3, h4, h5⟩ := H.facts.record.ctor s t i q ht hq
  have hl : (r.types.map (·.name)).length = r.types.length := by simp
  have h6 : r.rest q.type = (S.ctorTree s C).put (ownPut r.typeNames r.params S.np) 0 := by
    rw [show S.np = r.nparams from (np_eq H).symm, DSkel.ctorTree]
    refine Tree.put_of_own (Ss := r.types.map (·.name)) (d := 0) h3 h4 ?_
    rw [(H.facts.record.ctor s t i q ht hq).1] at h5
    rw [Nat.add_zero, h5, hl]; rfl
  refine ⟨C, hC, own_cancel H hd (flat_clean H hd hc (classes_own (List.getElem?_eq_some_iff.1 ht).1) hG) ?_ (by rw [closed_put H, ← h2, h6])⟩
  have h7 := H.facts.groups.own
  obtain ⟨φ, -, h8, h9, h10⟩ := h7 s i C hC
  have key : ∀ {As : List Tree} {t : Tree}, (∀ A ∈ As, c ∉ A.consts Φ) → c ∉ t.consts Φ → c ∉ (As.foldr .pi t).consts Φ := by
    intro As t; induction As with
    | nil => exact fun _ h => h
    | cons A As ih => exact fun h h' h1 => h1.elim (h A (.head _)) (ih (fun B hB => h B (.tail _ hB)) h')
  refine key (fun A hA h => ?_) fun h => ?_
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hA
    exact hc ((h9 j A _ hj (List.getElem?_eq_getElem (h8 ▸ (List.getElem?_eq_some_iff.1 hj).1))).1.consts h)
  · rw [Tree.consts_apps] at h
    rcases h with h | ⟨a, ha, h⟩
    · exact h
    · exact hc ((h10 a ha).1.consts h)

include hd hc in
/-- A constructor of a container, containers written out, is the stored one at the arguments of the occurrence. -/
theorem open_nest {p g s i : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {q : Soulgem.Ctor} {G : DCtor}
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) (hq : (b'.ctorsOf t.name)[i]? = some q)
    (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    tm r.params ((F.ctorTree p G).put (openSub Φ r S F) 0) = (tm r.params ((b'.rest q.type).putL q.params J.levels)).instMany (J.params.map (tm r.params)) := by
  have hrec : S.record Φ r (g + 1) = b' := by simp [DSkel.record, hJ, P.record]
  have hc' : S.ctorsAt Φ r (g + 1, s) = b'.ctorsOf t.name := by simp [DSkel.ctorsAt, DSkel.typeAt, hrec, P.type]
  have hK : (S.nests Φ r)[g]? = some ⟨recordOf Φ r J.head, J.levels, J.params.map (·.put (ownPut r.typeNames r.params S.np) 0)⟩ := by simp [DSkel.nests, hJ]
  have h1 := H.texts.nest p g s i _ q _ hk hK (hc' ▸ hq) hG
  have hqm := (List.mem_filter.1 (List.mem_of_getElem? hq)).1
  have h7 := H.records.record (g + 1)
  rw [hrec] at h7
  have h2 : (((b'.rest q.type).putL q.params J.levels).put (argsAt J.params) 0).put (ownPut r.typeNames r.params S.np) 0 =
      ((F.ctorTree p G).put (openSub Φ r S F) 0).put (ownPut r.typeNames r.params S.np) 0 := by
    rw [closed_put H, ← h1, Nest.rest, Tree.put_put]
    simp only [P.record]
    refine Tree.put_congr fun i hi => ?_
    have h8 : i < J.params.length := by
      rw [P.nparams, P.body.nparams]
      exact (h7.ctor t (List.mem_of_getElem? P.type) q (List.mem_of_getElem? hq)).2.1 i (Tree.reads_putL.1 hi)
    rw [argsAt, ← List.map_reverse, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h8)]; rfl
  have hk' := inst_consts H hd hc (List.mem_of_getElem? hJ)
  rw [← tm_args, ← tm_put0]
  refine own_cancel H hd (flat_clean H hd hc hk hG) (fun h => ?_) h2.symm
  rcases Tree.consts_put Φ h with h | ⟨i, h⟩
  · rw [Tree.consts_putL] at h
    exact H.texts.old J (List.mem_of_getElem? hJ) q (by rw [P.record]; exact hqm) (RawBlock.rest_consts h)
  · unfold argsAt at h
    cases h3 : J.params.reverse[i]? with
    | none => rw [h3] at h; exact h
    | some a => rw [h3] at h; exact hk'.2 a (List.mem_reverse.1 (List.mem_of_getElem? h3)) h

include T in
/-- The variables of the second block have their types once the containers are written out. -/
theorem open_maps (C : LeanRules.Ctor) : Maps E r.params.length ((blockOf Φ r S F).ctorCtx C 0) (Own.ownCtx (blockOf Φ r S F)) fun i => tm r.params (openSub Φ r S F i) := by
  have hm := fams_length H
  have ho : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have hol : r.types.length ≤ F.own.length := H.flat.count ▸ own_le H
  intro i A hA
  simp only [Block.ctorCtx, List.take_zero, List.map_nil, List.append_nil, List.reverse_append] at hA
  have out {k j : Nat} (hk : k + j + 1 = F.own.length) {X : Term} : ((X.shift k 0).shift (j + 1) 0).subst (fun i => tm r.params (openSub Φ r S F i)) = X.shift r.types.length 0 := by
    rw [shift_eq_subst, shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]
    refine subst_congr fun j' => ?_
    simp only [Nat.not_lt_zero, ite_false, Term.subst, openSub, show ¬ j' + k + (j + 1) < F.own.length by omega, tm]
    congr 1; omega
  by_cases hi : i < F.own.length
  · rw [List.getElem?_append_left (by simpa [hm] using hi), List.getElem?_reverse (by simpa [hm] using hi)] at hA
    simp only [List.length_mapIdx, List.getElem?_mapIdx, hm, Option.map_eq_some_iff] at hA
    obtain ⟨f, hf, rfl⟩ := hA
    rw [out (by omega)]
    rcases fams_from H hf with ⟨a, e, h1, h2, h3, h4⟩ | ⟨g, s, J, h1, h2, h3, -, h5, h6, h7, -⟩
    · simp only [openSub, hi, ite_true, h1, tm]
      have h5 : (Own.ownCtx (blockOf Φ r S F))[r.types.length - 1 - (F.own.length - 1 - i)]? = some (((blockOf Φ r S F).famType f).shift (F.own.length - 1 - i) 0) := by
        rw [Own.ownCtx, List.reverse_append, List.getElem?_append_left (by simp [ho]; omega), List.getElem?_reverse (by simp [ho]; omega)]
        simp only [List.length_mapIdx, ho, show r.types.length - 1 - (r.types.length - 1 - (F.own.length - 1 - i)) = F.own.length - 1 - i by omega, List.getElem?_mapIdx]
        have : (blockOf Φ r S F).own[F.own.length - 1 - i]? = some f := by
          rw [Block.fams, List.getElem?_append_left (by omega)] at hf; exact hf
        rw [this]; rfl
      have h6 := HasType.var (E := E) (n := r.params.length) h5
      refine (congrArg (HasType _ _ _ _) ?_).mp h6
      rw [shift_eq_subst, shift_eq_subst, shift_eq_subst, subst_subst]
      refine subst_congr fun j => ?_
      simp only [Nat.not_lt_zero, ite_false, Term.subst]; congr 1; omega
    · obtain ⟨b', B₀, gF, t, A, P⟩ := place T H h3 h6
      have h8 := nest_typed H T hf h1 h3 P
      rw [ho] at h8
      simp only [openSub, hi, ite_true, h1, h3, Option.map_some, Option.getD_some, tm_apps, tm]
      have : (recordOf Φ r J.head).typeNames.getD s .anonymous = gF.name := by
        rw [P.record, (P.body.type s _ _ P.type P.fam).1]; simp [RawBlock.typeNames, List.getD_eq_getElem?_getD, P.type]
      rw [this]; exact h8
  · rw [List.getElem?_append_right (by simpa [hm] using hi)] at hA
    simp only [List.length_reverse, List.length_mapIdx, hm] at hA
    have h5 : (Own.ownCtx (blockOf Φ r S F))[i - F.own.length + r.types.length]? = some A := by
      rw [Own.ownCtx, List.reverse_append, List.getElem?_append_right (by simp [ho])]
      simp only [List.length_reverse, List.length_mapIdx, ho, Nat.add_sub_cancel]; exact hA
    have h6 := HasType.var (E := E) (n := r.params.length) h5
    simp only [openSub, hi, ite_false, tm]
    refine (congrArg (HasType _ _ _ _) ?_).mp h6
    rw [shift_eq_subst, shift_eq_subst, subst_subst]
    refine subst_congr fun j => ?_
    simp only [Nat.not_lt_zero, ite_false, Term.subst, openSub, show ¬ j + (i + 1) < F.own.length by omega, tm]; congr 1; omega

include T in
/-- **The fields of a constructor of the second block, containers written out**, at the levels that the block states. -/
theorem open_tele {p i : Nat} {f : Family} {q : Soulgem.Ctor} {G : DCtor} (hf : (blockOf Φ r S F).fams[p]? = some f) (hC : ctorOf r F p i q G ∈ f.ctors) :
    TeleAt E r.params.length (Own.ownCtx (blockOf Φ r S F)) (Tele.sub (G.fields.map (tm r.params)) fun i => tm r.params (openSub Φ r S F i)) ((ctorOf r F p i q G).fields.map (·.level)) ∧
      ∃ X, (∀ A b, X ≠ .pi A b) ∧ tm r.params ((F.ctorTree p G).put (openSub Φ r S F) 0) = pis (Tele.sub (G.fields.map (tm r.params)) fun i => tm r.params (openSub Φ r S F i)) X := by
  have w := ctor_walk T H hf hC
  constructor
  · refine TeleAt.sub T.books.closed (open_maps H T (ctorOf r F p i q G)) (teleAt_of (by simp [ctorOf]) fun j A l hA hl => ?_)
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA hl
    obtain ⟨x, h1, rfl⟩ := hA
    obtain ⟨a, h2, rfl⟩ := hl
    have h3 := w.typed j a h2
    have e : a.type = tm r.params x := by
      simp only [ctorOf, List.getElem?_mapIdx, h1, Option.map_some, Option.some.injEq] at h2; rw [← h2]
    rw [e] at h3
    have e1 : (ctorOf r F p i q G).fields.map (·.type) = G.fields.map (tm r.params) := by
      refine List.ext_getElem? fun k => ?_
      simp only [ctorOf, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl
    refine (congrArg (HasType E r.params.length · (tm r.params x) (.sort a.level)) ?_).mp h3
    simp only [Block.ctorCtx, List.map_take, e1, List.take_zero, List.append_nil, List.reverse_append]; rfl
  · rw [tm_put0, DSkel.ctorTree, foldr_pis H, subst_pis]
    refine ⟨_, fun A b e => ?_, rfl⟩
    rw [tm_apps, subst_apps] at e
    have hp : p < F.own.length := by rw [← fams_length H]; exact (List.getElem?_eq_some_iff.1 hf).1
    simp only [tm, Term.subst, List.length_map] at e
    rw [upn_eq, ite_eq_right (by omega), show G.fields.length + (F.own.length - 1 - p) - G.fields.length = F.own.length - 1 - p by omega] at e
    have hd : ∀ (l : List Term) (h : Term), (∃ n ls, h.spine.1 = .const n ls) ∨ (∃ v, h.spine.1 = .var v) ∨ (∃ l, h.spine.1 = .sort l) → ∀ A b, apps h l ≠ .pi A b := by
      intro l h h1 A b e
      have := congrArg (fun t => t.spine.1) e
      simp only [spine_apps] at this
      rcases h1 with ⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] at this <;> cases this
    refine hd _ _ ?_ A b e
    unfold openSub
    split
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · next g s h =>
        cases S.insts[g]? with
        | none => exact .inr (.inr ⟨_, rfl⟩)
        | some J => refine .inl ⟨(recordOf Φ r J.head).typeNames.getD s .anonymous, J.levels.map (lv r.params), ?_⟩
                    simp only [Option.map_some, Option.getD_some, tm_apps, tm, shift_apps, spine_apps]; rfl
      · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inl ⟨_, rfl⟩)

end

end Conn
end Soulgem
