module

public import Soulgem.Rules.Connect.Forms

/-! Every constructor of the spelled block, containers' included, meets `CtorOK`. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_put tm_apps)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

theorem classes_own {s : Nat} (hs : s < r.types.length) : (S.classes Φ r)[s]? = some (0, s) := by
  simpa [DSkel.first] using DSkel.class_get' (S := S) (Φ := Φ) (b := r) (g := 0) (s := s) (Nat.zero_le _) hs

section
variable {Y : Judgements Φ} (H : Delivered Y D c r S F Ms Gs)
include H

theorem own_le : r.types.length ≤ (S.classes Φ r).length := H.facts.nested ▸ Nat.le_add_right _ _

theorem fams_length : (blockOf Φ r S F).fams.length = F.own.length := by
  have := own_le H
  simp only [Block.fams, blockOf, ownFams, nestedFams, List.length_append, List.length_mapIdx, List.length_map, List.length_drop, List.length_zipIdx, H.flat.count]
  omega

/-- Family `p` of the block is made from class `p`. -/
theorem fams_get {p : Nat} {f : Family} (h : (blockOf Φ r S F).fams[p]? = some f) :
    ∃ k o a e, (S.classes Φ r)[p]? = some k ∧ f = famOf Φ r S F o a e p k := by
  have hl : (ownFams Φ r S F).length = r.types.length := by simp [ownFams]
  simp only [Block.fams, blockOf] at h
  by_cases hp : p < r.types.length
  · grind [ownFams, classes_own]
  · rw [List.getElem?_append_right (by omega), hl] at h
    simp only [nestedFams, List.getElem?_map, List.getElem?_drop, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
    obtain ⟨k, h1, rfl⟩ := h
    rw [show r.types.length + (p - r.types.length) = p by omega] at h1
    exact ⟨k, _, _, _, h1, by simp only [Function.comp_apply]; congr 1; omega⟩

theorem ix_get {p : Nat} (hp : p < F.own.length) : ∃ ix, F.indices[p]? = some ix ∧ F.own[p]? = some ((ix.map Prod.fst).foldr .pi (.sort S.level)) := by
  have ⟨h1, h2⟩ := H.flatTyping.lengths
  refine ⟨_, List.getElem?_eq_getElem (show p < F.indices.length by omega), ?_⟩
  rw [← H.flat.level, ← H.flatTyping.own p _ _ (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem (show p < F.indices.length by omega))]
  exact List.getElem?_eq_getElem hp

theorem foldr_pis {l : List Tree} {t : Tree} {ps : List Name} : tm ps (l.foldr .pi t) = pis (l.map (tm ps)) (tm ps t) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, tm, ih, List.map_cons, pis]

theorem famType_eq {p : Nat} {f : Family} (h : (blockOf Φ r S F).fams[p]? = some f) :
    ∃ A, F.own[p]? = some A ∧ (blockOf Φ r S F).famType f = tm r.params A := by
  obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get H h
  have hp : p < F.own.length := by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1
  obtain ⟨ix, h2, h3⟩ := ix_get H hp
  refine ⟨_, h3, ?_⟩
  rw [foldr_pis H]
  simp [Block.famType, famOf, h2, List.getD_eq_getElem?_getD, blockOf, tm, List.map_map, Function.comp_def]

/-- **The contexts agree:** parameters, one variable for each type, the first `f` fields. -/
theorem ctorCtx_eq {C : DCtor} {p i : Nat} {q : Soulgem.Ctor} {f : Nat} :
    (blockOf Φ r S F).ctorCtx (ctorOf r F p i q C) f = ctxOf r.params (F.base.trees ++ C.fields.take f) := by
  rw [Block.ctorCtx, ctxOf]
  congr 1
  rw [DSkel.base_trees, List.map_append, List.map_append]
  congr 1
  · congr 1
    · simp [blockOf, H.flat.params]
    · refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_mapIdx, Cxt.trees, Cxt.types, List.map_map, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
      cases h : (blockOf Φ r S F).fams[j]? with
      | none =>
        grind [fams_length]
      | some f =>
        obtain ⟨A, h1, h2⟩ := famType_eq H h
        simp [h1, h2, tm_lift]
  · refine List.ext_getElem? fun j => ?_
    grind [ctorOf]

theorem ctor_get {p : Nat} {k : Nat × Nat} (hk : (S.classes Φ r)[p]? = some k) {o a e} {C : LeanRules.Ctor} (hC : C ∈ (famOf Φ r S F o a e p k).ctors) :
    ∃ i q G, (S.ctorsAt Φ r k)[i]? = some q ∧ DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G ∧ C = ctorOf r F p i q G := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hC
  obtain ⟨Cs, h1, h2⟩ := H.flat.nctors p k hk
  grind [DGroup.ctor]

end

theorem role_append {Δ Ε : Cxt} {i : Nat} : Cxt.role (Δ ++ Ε) i = if i < Ε.length then Ε.role i else Δ.role (i - Ε.length) := by
  grind [Cxt.role]

theorem fields_length {C : DCtor} {φ : List DForm} (h : φ.length = C.fields.length) {f : Nat} (hf : f ≤ C.fields.length) : (Cxt.fields C φ f).length = f := by
  simp [Cxt.fields, h, Nat.min_eq_left hf]

theorem base_roles {C : DCtor} {φ : List DForm} (h : φ.length = C.fields.length) {f : Nat} (hf : f ≤ C.fields.length) :
    Roles F.own.length f (F.base ++ Cxt.fields C φ f) := by
  have hl := fields_length h hf
  have ho : (Cxt.types 0 F.own).length = F.own.length := by simp [Cxt.types]
  have ht : ∀ i, i < F.own.length → Cxt.role (Cxt.types 0 F.own) i = some (.type (0, F.own.length - 1 - i)) := by grind [Cxt.role, Cxt.types]
  constructor
  · grind [role_append, DSkel.base]
  · intro i k hi
    rw [role_append, hl] at hi
    split at hi
    · simp only [Cxt.role, Option.map_eq_some_iff] at hi
      obtain ⟨x, h1, h2⟩ := hi
      have h3 := List.mem_of_mem_take (List.mem_reverse.1 (List.mem_of_getElem? h1))
      grind
    · rw [DSkel.base, role_append, ho] at hi
      split at hi
      · grind
      · simp only [Cxt.role, Option.map_eq_some_iff] at hi
        obtain ⟨x, h1, h2⟩ := hi
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_getElem? h1))
        cases h2

/-- A level of the program at level names `ps` has the value of its translation. -/
theorem lv_at {ps : List Name} (v : Nat → Nat) : ∀ l : RawLevel, (lv ps l).eval v = l.at fun u => v (ps.idxOf u)
  | .zero | .param _ => rfl
  | .succ a => congrArg (· + 1) (lv_at v a)
  | .max a b | .imax a b => by simp only [lv, Level.eval, RawLevel.at, lv_at v a, lv_at v b]

theorem levelOK {ps : List Name} {l b : RawLevel} (hl : l.levelsIn ps) (hb : b.levelsIn ps) (h : LevelOk ps (selfLevels ps) l b) :
    (lv ps b).AlwaysProp ∨ (lv ps l).LE (lv ps b) := by
  simp only [LevelOk, RawLevel.subst_self] at h
  refine h.imp (fun h v => ?_) fun h v => ?_
  · rw [lv_at, h]; rfl
  · rw [lv_at, lv_at]; exact h _

/-- The target of a constructor in the second block, over a variable for each family. -/
theorem target_eq {Y : Judgements Φ} (H : Delivered Y D c r S F Ms Gs) {p i : Nat} {q : Soulgem.Ctor} {G : DCtor} (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    (blockOf Φ r S F).occurrence G.fields.length ([]) p (ctorOf r F p i q G).indices = tm r.params ((Tree.bvar (G.fields.length + (F.own.length - 1 - p))).apps G.targets) := by
  obtain ⟨φ, -, h6, -, h7⟩ := H.flatGroups.own p i G hG
  have hR := base_roles (F := F) (C := G) h6 (Nat.le_refl _)
  rw [Block.occurrence, fams_length H, tm_apps]
  simp only [Tele.shift, List.mapIdx_nil, pis, List.foldr_nil, List.length_nil, Nat.zero_add, Nat.add_zero, ctorOf, List.map_map, tm]
  exact congrArg _ (List.map_congr_left fun t ht => lower_shift (hR.free (fun _ h => h) (h7 t ht).2))

end Soulgem.Conn
