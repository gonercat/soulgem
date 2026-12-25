module

public import Soulgem.Theory.Blocks.Nums

/-! The numbers each part of a generated type may read; the whole is closed. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {P : Nat → Prop} {ls : List RawLevel}

theorem Tree.Num.apps_inv {D : Nat} {as : List Tree} : ∀ {f : Tree}, (f.apps as).Num P D → f.Num P D ∧ ∀ a ∈ as, a.Num P D := by
  induction as with
  | nil => exact fun h => ⟨h, fun _ h => by cases h⟩
  | cons a as ih =>
    intro f h
    have h1 := ih (f := .app f a) h
    refine ⟨fun i hi => h1.1 i (.inl hi), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fun i hi => h1.1 i (.inr hi)
    · exact h1.2 x hx

namespace DSkel

variable (S : DSkel) {b : RawBlock} {D : Nat} (hD : S.np ≤ D) (hp : ∀ p < S.np, P p)

include hD hp in
theorem groupAt_num (h : S.InstsOK Φ b) (g : Nat) : ∀ t ∈ (S.groupAt Φ b ls D g).params, t.Num P D := by
  have h0 : ∀ t ∈ varsAt D 0 S.np, t.Num P D := Tree.Num.varsAt (by omega) (by simpa using hp)
  cases g with
  | zero => exact h0
  | succ g =>
    rw [groupAt]
    cases hJ : S.insts[g]? with
    | none => exact h0
    | some J =>
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      have h1 := (h.params J (List.mem_of_getElem? hJ) t ht).2
      intro j hj
      rcases Tree.put_reads hj with ⟨h2, -⟩ | ⟨-, i, h2, h3⟩
      · omega
      have h4 := h1 i (by simpa using (Tree.instL_reads t _).mp h2)
      rw [h.own] at h4
      refine (?_ : (S.baseAt b ls D i).Num P D) j h3
      unfold baseAt
      split
      · exact .apps (fun _ h => h.elim) h0
      · exact .argsAt h0 (by simp [varsAt]; omega)

variable (hP : ∀ n, D ≤ n → P n)

include hD hp hP in
theorem restIn_num (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) (g : Nat) {qs : List Name} {t : Tree}
    (ht : ∀ i, ((S.record Φ b g).rest t).reads i → i < (S.record Φ b g).nparams) : (restIn (S.groupAt Φ b ls D g) qs t).Num P D := by
  rw [restIn, groupAt_block]
  exact .put (e := 0) (R := (· < (S.record Φ b g).nparams)) hP (fun i hi => .inr (ht i ((Tree.instL_reads _ i).mp hi)))
    fun i hi => .argsAt (S.groupAt_num hD hp h.toInstsOK g) (by rw [(S.groupAt_size h hl g).1]; exact hi)

include hD hp in
theorem classAt_num (h : S.InstsOK Φ b) {k : Nat × Nat} {is : List Tree} (his : ∀ t ∈ is, t.Num P D) : (S.classAt Φ b ls D k is).Num P D :=
  .apps (fun _ h => h.elim) fun t ht => (List.mem_append.mp ht).elim (S.groupAt_num hD hp h _ t) (his t)

include hD hp hP in
theorem typeIn_num (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {k : Nat × Nat} {t : IndType}
    (ht : (S.record Φ b k.1).types[k.2]? = some t) : (S.typeIn Φ b ls D k t).Num P D := by
  unfold typeIn
  split
  · refine .put (e := 0) (R := (· < S.np)) hP (fun i hi => .inr ?_) fun i hi => .argsAt (.varsAt (by omega) (by simpa using hp)) (by simpa [varsAt] using hi)
    have h1 := (Tree.instL_reads _ i).mp hi
    rw [List.getD_eq_getElem?_getD] at h1
    cases h2 : S.own[k.2]? with
    | none => rw [h2] at h1; exact h1.elim
    | some A => rw [h2] at h1; exact (h.ownReads A (List.mem_of_getElem? h2)).2 i h1
  · exact S.restIn_num hD hp hP h hl k.1 ((h.record k.1).type t (List.mem_of_getElem? ht)).2

include hD hp hP in
theorem indices_num (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) {k : Nat × Nat} {t : IndType} (hk : k ∈ S.classes Φ b)
    (ht : (S.record Φ b k.1).types[k.2]? = some t) {c} (hc : IsBinder c) {B : Tree} (hB : B.Num P (D + t.nindices)) :
    ((S.typeIn Φ b ls D k t).atEnd c t.nindices fun _ => B).Num P D := by
  obtain ⟨x, hx⟩ := h.indices k hk t ht
  obtain ⟨qs, us, W, e, -⟩ := S.typeIn_eq (Φ := Φ) (b := b) (ls := ls) (D := D) k t
  have h2 := Tree.cut_put W (d := 0) (Tree.cut_instL (ps := qs) (ls := us) (f := x.1) (r := x.2) hx)
  rw [← e] at h2
  exact .atEnd hc h2 hP (S.typeIn_num hD hp hP h hl ht) fun _ => hB

theorem motiveAt_num (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) (u : RawLevel) {j : Nat} (hp : ∀ p < S.np, P p)
    (hP : ∀ n, S.np + j ≤ n → P n) {k : Nat × Nat} {t : IndType} (hk : k ∈ S.classes Φ b) (ht : (S.record Φ b k.1).types[k.2]? = some t) :
    (S.motiveAt Φ b ls u j k).Num P (S.np + j) := by
  simp only [motiveAt, S.typeAt_eq ht]
  refine S.indices_num (by omega) hp hP h hl hk ht (.inl rfl) (.binder (.inl rfl) ?_ fun _ h => h.elim)
  exact S.classAt_num (by omega) hp h.toInstsOK (Tree.Num.varsAt (Nat.le_refl _) fun i _ => hP _ (by omega))

include hD hp hP in
theorem hypAt_num {c} (hc : IsBinder c) {H : Nat → Nat × Nat → List Tree → Tree → Tree} {a g f : Nat} (ha : a + f < D) (hf : ∀ i ≤ f, P (a + i))
    (hH : ∀ e k is x, k ∈ S.classes Φ b → (∀ t ∈ is, Tree.Num P (D + e) t) → x.Num P (D + e) → (H (D + e) k is x).Num P (D + e)) (φ : DForm) :
    ∀ {e : Nat}, φ.ReadsIn (FormReads S (S.ntypes Φ b g) f) e → φ.ClassIn (· ∈ S.classes Φ b) → (S.hypAt Φ b ls c H D a g f e φ).Num P (D + e) := by
  have hv : ∀ i, FormReads S (S.ntypes Φ b g) f i → (S.formVar Φ b D a g f i).Num P D := by
    intro i hi
    unfold formVar
    split
    · next h =>
      rintro j rfl
      exact ⟨by omega, by rw [show D - 1 - (D - 1 - (a + (f - 1 - i))) = a + (f - 1 - i) by omega]; exact hf _ (by omega)⟩
    · refine .argsAt (.varsAt (by omega) (by simpa using hp)) ?_
      simp only [varsAt, List.length_map, List.length_range]
      unfold FormReads ntypes at hi
      omega
  induction φ with
  | const => intro e _ _ i hi; exact hi.elim
  | pi A φ ih =>
    intro e h hk
    exact .binder hc (.put hP (fun i hi => h.2.1 i ((Tree.instL_reads _ i).mp hi)) hv) (ih h.2.2 hk)
  | recur k is =>
    intro e h hk
    refine hH _ _ _ _ hk (fun t ht => ?_) (.apps ?_ (.varsAt (Nat.le_refl _) fun i _ => hP _ (by omega)))
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ht
      exact .put hP (fun i hi => (h t ht').2 i ((Tree.instL_reads _ i).mp hi)) hv
    · rintro j rfl
      exact ⟨by omega, by rw [show D + e - 1 - (D + e - 1 - (a + f)) = a + f by omega]; exact hf f (Nat.le_refl _)⟩

include hD hp hP in
theorem fields_num (h : RecordsOK S Φ b) (hl : ls.length = b.params.length) (g : Nat) {t : IndType} (ht : t ∈ (S.record Φ b g).types) {q : Ctor}
    (hq : q ∈ (S.record Φ b g).ctorsOf t.name) {c} (hc : IsBinder c) {G : Tree → Tree}
    (hG : ∀ r : Tree, (∀ a ∈ r.lastArgs t.nindices, a.Num P (D + q.nfields)) → (G r).Num P (D + q.nfields)) :
    ((restIn (S.groupAt Φ b ls D g) q.params q.type).atEnd c q.nfields G).Num P D := by
  obtain ⟨h1, h2, -, -, f, as, h5, h6⟩ := (h.record g).ctor t ht q hq
  have h7 := Tree.cut_put (argsAt (S.groupAt Φ b ls D g).params) (d := 0) (Tree.cut_instL (ps := q.params) (ls := (S.groupAt Φ b ls D g).levels) h6)
  rw [← S.groupAt_block (ls := ls) (D := D) g] at h7
  refine .atEnd hc h7 hP (S.restIn_num hD hp hP h hl g h2) fun hr => hG _ ?_
  rw [Tree.instL_applied, Tree.put_apps] at hr ⊢
  rw [List.map_append, List.map_append] at hr ⊢
  have h8 := Tree.lastArgs_apps (((Tree.const t.name (q.params.map .param)).instL q.params (S.groupAt Φ b ls D g).levels).put
    (argsAt (S.groupAt Φ b ls D g).params) (0 + q.nfields)) (((varsAt ((S.record Φ b g).nparams + q.nfields) 0 (S.record Φ b g).nparams).map
      (·.instL q.params (S.groupAt Φ b ls D g).levels)).map (·.put (argsAt (S.groupAt Φ b ls D g).params) (0 + q.nfields)))
    ((as.map (·.instL q.params (S.groupAt Φ b ls D g).levels)).map (·.put (argsAt (S.groupAt Φ b ls D g).params) (0 + q.nfields)))
  rw [List.length_map, List.length_map, h5, ← S.groupAt_block (ls := ls) (D := D) g] at h8
  intro a ha
  exact hr.apps_inv.2 a (List.mem_append_right _ ((congrArg (a ∈ ·) h8).mp ha))

theorem minorAt_num (h : RecordsOK S Φ b) (hf : FormsOK S Φ b) (hl : ls.length = b.params.length) {m : Nat}
    (hp : ∀ p < S.np + (S.classes Φ b).length, P p) (hP : ∀ n, S.np + (S.classes Φ b).length + m ≤ n → P n) {k : Nat × Nat}
    (hk : k ∈ S.classes Φ b) {c : Nat} {t : IndType} {q : Ctor} (ht : (S.record Φ b k.1).types[k.2]? = some t)
    (hq : ((S.record Φ b k.1).ctorsOf t.name)[c]? = some q) : (S.minorAt Φ b ls m k c).Num P (S.np + (S.classes Φ b).length + m) := by
  have hty := S.typeAt_eq ht
  have hq0 : (S.ctorsAt Φ b k)[c]? = some q := by rw [ctorsAt, hty]; exact hq
  have hqd : (S.ctorsAt Φ b k).getD c default = q := by rw [List.getD_eq_getElem?_getD, hq0]; rfl
  obtain ⟨K, Tys, -, k2, k3, -, k5⟩ := S.canon_open h hf hk hq0
  have hpi : IsBinder .pi := .inl rfl
  have hM {D : Nat} (hD : S.np + (S.classes Φ b).length ≤ D) {k} (hk : k ∈ S.classes Φ b) : (S.motiveVar Φ b D k).Num P D := by
    have := List.idxOf_lt_length_of_mem hk
    rintro j rfl
    exact ⟨by omega, by rw [show D - 1 - (D - 1 - (S.np + (S.classes Φ b).idxOf k)) = S.np + (S.classes Φ b).idxOf k by omega]; exact hp _ (by omega)⟩
  simp only [minorAt, hqd, hty]
  refine S.fields_num (by omega) (fun p h => hp p (by omega)) hP h hl k.1 (List.mem_of_getElem? ht) (List.mem_of_getElem? hq) hpi fun r hr => ?_
  refine .foldr hpi (fun i hi => ?_) ?_
  · simp only [List.length_map, List.length_zipIdx] at hi
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have h1 := S.recFields_mem (List.getElem_mem hi)
    have h2 := k5 _ _ h1
    have h3 := (List.getElem?_eq_some_iff.mp h1).1
    exact S.hypAt_num (D := _) (by omega) (fun p h => hp p (by omega)) (fun n h => hP n (by omega)) hpi (by omega) (fun i _ => hP _ (by omega))
      (fun e k is x hk his hx => .app (.apps (hM (by omega) hk) his) hx) _ h2.2.1 h2.2.2.2
  · simp only [List.length_map, List.length_zipIdx]
    refine .app (.apps (hM (by omega) hk) fun a ha => ?_) (.apps (fun _ h => h.elim) fun a ha => ?_)
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
      exact (hr a ha').lift
    · rcases List.mem_append.mp ha with ha | ha
      · exact S.groupAt_num (by omega) (fun p h => hp p (by omega)) h.toInstsOK _ a ha
      · exact Tree.Num.varsAt (by omega) (fun i _ => hP _ (by omega)) a ha

end DSkel

end Soulgem
