module

public import Soulgem.Checker.Blocks.RecHead
public import Soulgem.Checker.Blocks.BlkJoin
public import Soulgem.Checker.Blocks.BlkConds
public import Soulgem.Checker.Blocks.BlkCont
public import Soulgem.Theory.Blocks.Conds
public import Soulgem.Theory.Blocks.Annot

@[expose] public section

namespace Soulgem

variable {f : File} {Φ : Table}

theorem Passed.not_annot (hP : Passed f Φ) {q : Name} {b : RawBlock} (h : Φ.decl q = some (.block b)) {t : IndType} (ht : t ∈ b.types) (m : Nat) :
    ¬ Annot Φ t.name m := by
  have key {ps : List Name} {A v : Tree} (hd : Φ.decl t.name = some (.def ps A v)) : False := by
    have h1 := (hP.block (hP.decl_iff.mp h)).2.1 t ht
    rcases hP.mem_lines.mp (hP.decl_iff.mp hd) with ⟨i, hi, ls, h2, h3⟩ | ⟨_, h3⟩
    · cases i with
      | plain c d p =>
        cases h2
        simp only [List.mem_singleton, Prod.mk.injEq] at h3
        have := hP.unique hi h1 h3.1.symm
        cases this
      | type u =>
        simp only [Info.lines] at h2
        split at h2
        · obtain ⟨b', _, rfl⟩ := Option.map_eq_some_iff.mp h2
          simp at h3
        · cases h2; cases h3
      | _ => cases h2; cases h3
    · simp at h3
  rintro (hd | hd) <;> exact key hd

namespace R.Blk

variable {M : Mem} {b : Nat → Nat} {T : Nat → Option Tree} {q : Nat} {r : RawBlock} {ps : List Name} {us : List RawLevel}

theorem groupTypes_eq (g : Nat) : groupTypes b q g = b (groupCell b q g + 4) := by cases g <;> rfl

theorem groupCount_eq (g : Nat) : groupCount b q g = b (groupCell b q g + 3) := by cases g <;> rfl

theorem formsAt_get {g s c : Nat} (hg : g ≤ b (q + 6)) (hs : s < groupCount b q g) (hc : c < ctorCount b (groupTypes b q g) s) :
    (skelAt T b q).formsAt (g, s) c = ctorForms T b (b (groupTypes b q g + 16 * s + 4) + 16 * c) := by
  cases g with
  | zero => exact congrArg (·.getD ([])) (eachCtor_at (fun _ => ctorForms T b) hs hc)
  | succ g =>
    simp only [DSkel.formsAt, inst_get hg, Option.map_some, Option.getD_some]
    exact congrArg (·.getD ([])) (eachCtor_at (fun _ => ctorForms T b) hs hc)

theorem ContOk.record {g : Nat} {v : RawLevel} {c : Name} {ls : List RawLevel} {r' : RawBlock} (h : ContOk Φ ps us T b (b (q + 7) + 16 * g) v c ls r') (hg : g < b (q + 6)) :
    (skelAt T b q).record Φ r (g + 1) = r' := by
  simp only [DSkel.record, inst_get hg, (inst_const h.head).1, recordOf, h.decl]

theorem Linked.decl (h : Linked Φ M T b q r) {g : Nat} (hg : g ≤ b (q + 6)) : ∃ c, Φ.decl c = some (.block ((skelAt T b q).record Φ r g)) := by
  cases g with
  | zero => obtain ⟨n, h1, -⟩ := h.own; exact ⟨_, h1⟩
  | succ g =>
    obtain ⟨n, ls, h1, -, r', h2, -⟩ := h.inst g hg
    have e : (skelAt T b q).insts[g]? = some (instAt T b (b (q + 7) + 16 * g)) := by
      rw [skelAt, List.getElem?_map, List.getElem?_range hg]; rfl
    refine ⟨nameOf M n, ?_⟩
    rw [DSkel.record, e]
    show _ = some (RawDecl.block (recordOf Φ r (instAt T b (b (q + 7) + 16 * g)).head))
    rw [show (instAt T b (b (q + 7) + 16 * g)).head = nameOf M n by rw [instAt, h1], recordOf, h2]

section
variable (hL : Linked Φ M T b q r) (hH : HeadSays M b q)
include hL hH

theorem counts : (skelAt T b q).Counts Φ r (groupCount b q) (fun g s => ctorCount b (groupTypes b q g) s) (offAt b q) (moAt b q) := by
  have e : (skelAt T b q).insts.length = b (q + 6) := by simp [skelAt]
  refine ⟨fun g hg => (hL.record (e ▸ hg)).length, fun g hg s hs => ?_, hH.sums.zero, fun g hg => hH.sums.offs g (e ▸ hg), fun g hg => hH.sums.mos g (e ▸ hg)⟩
  have hk : (g, s) ∈ (skelAt T b q).classes Φ r := DSkel.mem_classes.mpr ⟨hg, by rw [(hL.record (e ▸ hg)).length]; exact hs⟩
  rw [hL.ctorsAt hk, List.length_map, List.length_range]

theorem classes_length : ((skelAt T b q).classes Φ r).length = b (q + 9) := by
  rw [(counts hL hH).classes_length, show (skelAt T b q).insts.length = b (q + 6) by simp [skelAt], hH.total]

theorem minors_length : ((skelAt T b q).minors Φ r).length = moAt b q (b (q + 9)) := by
  rw [(counts hL hH).minors_length, show (skelAt T b q).insts.length = b (q + 6) by simp [skelAt], hH.total]

def elimNames (M : Mem) (b : Nat → Nat) (q : Nat) : List Name :=
  ((items M (gcAt M (recRow b (b (q + 10)) 0) 5)).take (moreLevels M b q)).map (nameOf M)

omit hL in
theorem elimNames_length : (elimNames M b q).length = moreLevels M b q := by
  have := hH.first.length
  simp only [elimNames, items, List.length_map, List.length_take, List.length_range]; omega

theorem first_levels : (items M (gcAt M (recRow b (b (q + 10)) 0) 5)).map (nameOf M) = elimNames M b q ++ r.params := by
  have h1 : r.params = (items M (gcAt M (typeRow b (b (q + 4)) 0) 5)).map (nameOf M) := by
    have h2 := hL.record (Nat.zero_le _)
    have h3 := h2.type_get h2.pos
    rw [RawBlock.params, List.head?_eq_getElem?, show r.types[0]? = _ from h3]; rfl
  have h2 := hH.first
  rw [h1, elimNames, ← List.map_append]
  congr 1
  refine (List.take_append_drop (moreLevels M b q) _).symm.trans (congrArg _ ?_)
  have e : ∀ n k, List.range (n + k) = List.range k ++ (List.range n).map (k + ·) := fun n k => by rw [Nat.add_comm, List.range_add]
  rw [items, h2.length, e, List.map_append, List.drop_left' (by simp), items, List.map_map]
  exact List.map_congr_left fun j hj => by
    simp only [Function.comp_apply, ← Nat.add_assoc]; exact h2.same j (List.mem_range.mp hj)

def recAt (M : Mem) (b : Nat → Nat) (q : Nat) (k : Nat × Nat) : Recursor := recOf M (recRow b (b (q + 10)) (offAt b q k.1 + k.2))

theorem recAt_params {k : Nat × Nat} (hk : k ∈ (skelAt T b q).classes Φ r) : (recAt M b q k).params = elimNames M b q ++ r.params := by
  obtain ⟨h1, h2⟩ := hL.mem_classes hk
  rw [← first_levels hL hH, ← (hH.recs k.1 h1 k.2 h2).levels]; rfl

structure RecFacts (S : DSkel) (Φ : Table) (r : RawBlock) (us : List Name) (k : Nat × Nat) (R : Recursor) : Prop where
  name : R.name = S.recNameAt Φ r k
  params : R.params = us ++ r.params
  nums : R.nparams = S.np ∧ R.nmotives = (S.classes Φ r).length ∧ R.nminors = (S.minors Φ r).length ∧ R.nindices = (S.typeAt Φ r k).nindices
  count : R.rules.length = (S.ctorsAt Φ r k).length ∨ R.rules = [] ∧ us = []
  rules : ∀ (c : Nat) ρ, R.rules[c]? = some ρ → ∃ q, (S.ctorsAt Φ r k)[c]? = some q ∧ ρ.ctor = q.name ∧ ρ.nfields = q.nfields

theorem recFacts (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) {k : Nat × Nat} (hk : k ∈ (skelAt T b q).classes Φ r) :
    r.recs[((skelAt T b q).classes Φ r).idxOf k]? = some (recAt M b q k) ∧ RecFacts (skelAt T b q) Φ r (elimNames M b q) k (recAt M b q k) := by
  obtain ⟨h1, h2⟩ := hL.mem_classes hk
  have e : (skelAt T b q).insts.length = b (q + 6) := by simp [skelAt]
  have hi : ((skelAt T b q).classes Φ r).idxOf k = offAt b q k.1 + k.2 := (counts hL hH).class_idx (e ▸ h1) h2
  have hlt : offAt b q k.1 + k.2 < b (q + 9) := by rw [← hi, ← classes_length hL hH]; exact List.idxOf_lt_length_of_mem hk
  have get : r.recs[offAt b q k.1 + k.2]? = some (recAt M b q k) := by
    rw [hr.recs, List.getElem?_map, List.getElem?_range hlt]; rfl
  have H := hH.recs k.1 h1 k.2 h2
  obtain ⟨n1, n2, n3, n4, n5⟩ := H.nums
  have hrl : (recAt M b q k).rules.length = gcAt M (recRow b (b (q + 10)) (offAt b q k.1 + k.2)) 7 := by simp [recAt, recOf]
  have hcl : ((skelAt T b q).ctorsAt Φ r k).length = ctorCount b (groupTypes b q k.1) k.2 := by rw [hL.ctorsAt hk]; simp
  have hle : gcAt M (recRow b (b (q + 10)) (offAt b q k.1 + k.2)) 7 ≤ ctorCount b (groupTypes b q k.1) k.2 := by omega
  refine ⟨hi ▸ get, ?_, recAt_params hL hH hk, ⟨?_, ?_, ?_, ?_⟩, ?_, fun c ρ hc => ?_⟩
  · have h3 := congrArg (·[offAt b q k.1 + k.2]?) hr.names
    simp only [List.getElem?_map, get, Option.map_some] at h3
    rw [DSkel.recNameAt, hi, List.getD_eq_getElem?_getD, ← h3]; rfl
  · rw [show (recAt M b q k).nparams = _ from n1, DSkel.np]; simp [skelAt, teleAt]
  · rw [classes_length hL hH]; exact n3
  · rw [minors_length hL hH]; exact n4
  · rw [hL.typeAt hk]; exact n2
  · rw [hrl, hcl]
    refine n5.imp id fun ⟨h3, h4⟩ => ⟨List.eq_nil_of_length_eq_zero (by rw [hrl, h3]), List.eq_nil_of_length_eq_zero (by rw [elimNames_length hH, h4])⟩
  · have hc' : c < gcAt M (recRow b (b (q + 10)) (offAt b q k.1 + k.2)) 7 := hrl ▸ (List.getElem?_eq_some_iff.mp hc).1
    simp only [recAt, recOf, List.getElem?_map, List.getElem?_range hc', Option.map_some, Option.some.injEq] at hc
    subst hc
    obtain ⟨h3, h4⟩ := H.rules c hc'
    refine ⟨ctorOf M (ctorRow b (groupTypes b q k.1) k.2 c), ?_, congrArg (nameOf M) h3, h4⟩
    rw [hL.ctorsAt hk, List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem exists_class (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) {R : Recursor} (hR : R ∈ r.recs) :
    ∃ k ∈ (skelAt T b q).classes Φ r, R = recAt M b q k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  have hi' : i < ((skelAt T b q).classes Φ r).length := by rw [classes_length hL hH]; simpa [hr.recs] using hi
  have h1 := (recFacts hL hH hr (List.getElem_mem hi')).1
  rw [DSkel.classes_nodup.idxOf_getElem i hi', List.getElem?_eq_getElem hi] at h1
  exact ⟨_, List.getElem_mem hi', Option.some.inj h1⟩

def elimSort (us : List Name) : RawLevel := match us with
  | [] => .zero
  | u :: _ => .param u

def TypesSame (Φ : Table) (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) (r : RawBlock) : Prop :=
  ∀ k ∈ (skelAt T b q).classes Φ r, (recAt M b q k).type.levelsIn (elimNames M b q ++ r.params) = true ∧
    Sim (Annot Φ) ((skelAt T b q).recType Φ r (r.params.map .param) (elimSort (elimNames M b q)) k) (recAt M b q k).type

def RulesSame (Φ : Table) (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) (r : RawBlock) : Prop :=
  ∀ k ∈ (skelAt T b q).classes Φ r, ∀ (c : Nat) ρ, (recAt M b q k).rules[c]? = some ρ → ρ.rhs.levelsIn (elimNames M b q ++ r.params) = true ∧
    Sim (Annot Φ) ((skelAt T b q).ruleTerm Φ r (r.params.map .param) (elimSort (elimNames M b q)) ((skelAt T b q).recNameAt Φ r)
      ((elimNames M b q ++ r.params).map .param) k c) ρ.rhs

omit hL hH in
theorem _root_.Soulgem.RawBlock.largeOK (h : r.filled = r) : r.LargeOK where
  types t ht := by
    have h1 := congrArg (·.types) h
    simp only [RawBlock.filled] at h1
    have h2 : t.flags = r.flagsOf t := congrArg (·.flags) (((List.map_inj_left.mp (h1.trans (List.map_id _).symm)) t ht).symm)
    obtain ⟨x, hx⟩ : ∃ x, r.flags = some x := by
      cases h3 : r.types with
      | nil => rw [h3] at ht; cases ht
      | cons a l => exact ⟨a.flags, by rw [RawBlock.flags, h3]; rfl⟩
    rw [RawBlock.flagsOf, hx] at h2
    rw [RawBlock.isLarge, hx]
    cases x <;> cases h4 : t.flags <;> simp_all
  recs R hR hl h2 := by
    have h1 := congrArg (·.recs) h
    simp only [RawBlock.filled] at h1
    have h3 : R.params = r.recParams R := congrArg (·.params) (((List.map_inj_left.mp (h1.trans (List.map_id _).symm)) R hR).symm)
    rw [RawBlock.recParams, h2] at h3
    rw [h3] at hl
    exact absurd hl (Nat.ne_of_lt (Nat.lt_succ_self _))

theorem recsOK (hP : Passed f Φ) (hz : ∀ k ∈ (skelAt T b q).classes Φ r, (recAt M b q k).k = true → (skelAt T b q).KFits Φ r k) (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) (large : elimNames M b q ≠ [] → ((skelAt T b q).open_ (b := r)).Large)
    (types : TypesSame Φ M T b q r) (rules : RulesSame Φ M T b q r) : RecsOK (skelAt T b q) Φ r (Annot Φ) := by
  have hu := elimNames_length hH
  have few := hH.first.few
  have get {R : Recursor} (hR : R ∈ r.recs) := exists_class hL hH hr hR
  refine ⟨fun R hR => ?_, fun k hk => ?_, fun R hR R' hR' => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := get hR
    have F := (recFacts hL hH hr hk).2
    refine ⟨k, r.params.map .param, elimSort (elimNames M b q), hk, F.name, ?_, fun h => large fun h' => ?_, F.nums, fun m => ?_, (types k hk).2, hz k hk, F.count.imp id fun h => ⟨h.1, by rw [F.params, h.2]; rfl⟩, fun c ρ hc => ?_⟩
    · rw [F.params, recRaw]
      match elimNames M b q, hu with
      | [], _ => simp [elimSort]
      | [u], _ => simp [elimSort]
      | _ :: _ :: _, h => simp only [List.length_cons] at h; omega
    · rw [F.params, h'] at h; simp at h
    · obtain ⟨h1, h2⟩ := hL.mem_classes hk
      obtain ⟨c, hc⟩ := hL.decl h1
      have h3 := (hL.record h1).type_get h2
      rw [hL.typeAt hk]
      exact hP.not_annot hc (List.mem_of_getElem? h3) m
    · obtain ⟨κ, h1, h2, h3⟩ := F.rules c ρ hc
      obtain ⟨h4, h5⟩ := rules k hk c ρ hc
      exact ⟨κ, h1, h2, h3, F.params ▸ h4, F.params ▸ h5⟩
  · obtain ⟨h1, F⟩ := recFacts hL hH hr hk
    exact ⟨_, List.mem_of_getElem? h1, F.name⟩
  · obtain ⟨k, hk, rfl⟩ := get hR
    obtain ⟨k', hk', rfl⟩ := get hR'
    rw [(recFacts hL hH hr hk).2.params, (recFacts hL hH hr hk').2.params]
  · obtain ⟨c, hc⟩ := hL.decl (Nat.zero_le _)
    exact RawBlock.largeOK (hP.filled c r (Φ.mem_of_decl hc))

end

end R.Blk

end Soulgem
