module

public import Soulgem.Checker.Blocks.SelfNames
public import Soulgem.Checker.Blocks.BlkOwn
public import Soulgem.Checker.Blocks.BlkCont
public import Soulgem.Checker.Blocks.BlkJoin
public import Soulgem.Checker.Blocks.BlkMatch

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps qs : List Name} {us : List RawLevel}

namespace Tree

theorem levelsIn_foldr : ∀ {As : List Tree} {t : Tree}, (∀ A ∈ As, A.levelsIn ps) → t.levelsIn ps → (As.foldr .pi t).levelsIn ps
  | [], _, _, h => h
  | A :: As, t, hA, h => by
    simp only [List.foldr_cons, levelsIn, Bool.and_eq_true]
    exact ⟨hA A (.head _), levelsIn_foldr (fun A h => hA A (.tail _ h)) h⟩

theorem levelsIn_args : ∀ {as : List Tree} {f : Tree}, (f.apps as).levelsIn ps → f.levelsIn ps ∧ ∀ a ∈ as, a.levelsIn ps
  | [], _, h => ⟨h, fun _ h => nomatch h⟩
  | a :: as, f, h => by
    obtain ⟨h1, h2⟩ := levelsIn_args (as := as) (f := .app f a) h
    simp only [levelsIn, Bool.and_eq_true] at h1
    exact ⟨h1.1, List.forall_mem_cons.mpr ⟨h1.2, h2⟩⟩

theorem levelsIn_apps : ∀ {as : List Tree} {f : Tree}, f.levelsIn ps → (∀ a ∈ as, a.levelsIn ps) → (f.apps as).levelsIn ps
  | [], _, h, _ => h
  | a :: as, f, h, ha => levelsIn_apps (as := as) (f := .app f a) (by simp only [levelsIn, Bool.and_eq_true]; exact ⟨h, ha a (.head _)⟩)
      fun x hx => ha x (.tail _ hx)

theorem levelsIn_cut : ∀ {k : Nat} {t : Tree} {x}, t.cut k = some x → t.levelsIn ps → x.2.levelsIn ps
  | 0, _, _, h, hl => by cases h; exact hl
  | k + 1, t, x, h, hl => by
    cases t with
    | pi A b =>
      obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [levelsIn, Bool.and_eq_true] at hl
      exact levelsIn_cut (x := y) h1 hl.2
    | _ => cases h

end Tree

theorem RawBlock.levelsIn_rest {b : RawBlock} {t : Tree} (h : t.levelsIn ps) : (b.rest t).levelsIn ps := by
  unfold rest
  cases h1 : t.cut b.nparams with
  | none => rfl
  | some x => exact Tree.levelsIn_cut h1 h

theorem RawBlock.Splits.levelsIn {b : RawBlock} {t G : Tree} (h : b.Splits qs t G) (ht : t.levelsIn ps) : G.levelsIn ps :=
  ((Tree.levelsIn_put_iff (d := 0)).mp (by rw [← h.2.2]; exact Tree.own_levels _ _ (RawBlock.levelsIn_rest ht))).1

theorem argsAt_levels {ts : List Tree} (h : ∀ t ∈ ts, t.levelsIn ps) (i : Nat) : (argsAt ts i).levelsIn ps := by
  unfold argsAt
  cases h1 : ts.reverse[i]? with
  | none => rfl
  | some t => exact h t (List.mem_reverse.mp (List.mem_of_getElem? h1))

section
variable (W : Whole ps us)
include W

theorem PutAt.plain {Js : List RawLevel} {R u : Tree} {X : Nat → Tree} (hl : Js.length = qs.length) (hR : R.levelsIn qs) (hJ : ∀ l ∈ Js, l.levelsIn ps)
    (hX : ∀ i, (X i).levelsIn ps) (hu : u.levelsIn ps) (h : PutAt ps us qs Js R X u) : Spelt ((R.instL qs Js).put X 0) u :=
  W.spelt h (Tree.levelsIn_put hX (Tree.levelsIn_instL hJ hl hR) 0) hu (by rw [Tree.put_instL, Tree.instL_instL hl hR]) rfl

theorem PutAt.self {Js : List RawLevel} {R u : Tree} {X : Nat → Tree} (hl : Js.length = qs.length) (hR : R.levelsIn qs) (hJ : ∀ l ∈ Js, l.levelsIn ps)
    (hX : ∀ i, (X i).levelsIn ps) (hu : u.levelsIn ps) (h : PutAt ps us qs Js R X u) : PutAt ps (selfLevels ps) qs Js R X u := by
  unfold PutAt
  simp only [RawLevel.subst_self, Tree.instL_self, List.map_id']
  exact h.plain W hl hR hJ hX hu

theorem LevelLe.self {a b : RawLevel} (ha : a.levelsIn ps) (hb : b.levelsIn ps) (h : LevelLe (a.subst ps us) (b.subst ps us)) :
    LevelLe (a.subst ps (selfLevels ps)) (b.subst ps (selfLevels ps)) := by
  intro v
  obtain ⟨v', h1⟩ := W v
  have := h v'
  rwa [RawLevel.at_whole h1 ha, RawLevel.at_whole h1 hb, ← RawLevel.subst_self ps a, ← RawLevel.subst_self ps b] at this

end

namespace R.Blk

variable {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] [Relevels (Need.worlds B)] {I q : Nat} {m : Mem} {G : Ghost} {T : Nat → Option Tree} {b : Nat → Nat} {Γ : List Tree} {A t u : Tree} {v : RawLevel}

omit [Stat B] [Need B] [Tabs B] in
omit [Relevels (Need.worlds B)] in
theorem fine_append {As : List Tree} (h : ∀ A ∈ Γ, A.Fine ps) (h' : ∀ A ∈ As, A.Fine ps) : ∀ A ∈ Γ ++ As, A.Fine ps :=
  fun A hA => (List.mem_append.mp hA).elim (h A) (h' A)

section
variable (W : Params ps us) (hL : ∀ t, Sees B m G I t → t.levelsIn ps = true)
include hL

omit [Relevels (Need.worlds B)] in
theorem SortedAt.fine (h : SortedAt B ps us I Γ A v m G) : A.Fine ps := ⟨h.1.1, hL _ h.2.2⟩

include W

theorem SortedAt.self (hΓ : ∀ A ∈ Γ, A.Fine ps) (h : SortedAt B ps us I Γ A v m G) : SortedAt B ps (selfLevels ps) I Γ A v m G :=
  ⟨h.1, fun o => ⟨(h.2.1 o).1, Relevels.sort W hΓ (h.fine hL) (h.2.1 o).1 (h.2.1 o).2⟩, h.2.2⟩

theorem Meets.self (hΓ : ∀ A ∈ Γ, A.Fine ps) (ht : t.Fine ps) (h : Meets B ps us I Γ t u v m G) : Meets B ps (selfLevels ps) I Γ t u v m G :=
  ⟨h.1.self W hL hΓ, fun o => Relevels.eq W hΓ ht (h.1.fine hL) (h.2.1 o), h.2.2.self W hL hΓ⟩

omit W in
omit [Relevels (Need.worlds B)] in
theorem TeleOk.fine {w : Nat} {xs} (h : TeleOk B ps us I T Γ w xs m G) : ∀ A ∈ xs.map Prod.fst, A.Fine ps := fun A hA => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  exact (h j x hj).1.fine hL

theorem TeleOk.self (hΓ : ∀ A ∈ Γ, A.Fine ps) {w : Nat} (hw : w ≠ noBound → (lvAt T w).levelsIn ps) {xs} (h : TeleOk B ps us I T Γ w xs m G) :
    TeleOk B ps (selfLevels ps) I T Γ w xs m G := fun j x hx => by
  obtain ⟨h1, h2⟩ := h j x hx
  refine ⟨h1.self W hL (fine_append hΓ fun A hA => h.fine hL A ?_), fun o h0 => (h2 o h0).imp (fun e => ?_) fun e => LevelLe.self W.whole (h1.2.1 o).1 (hw h0) e⟩
  · rw [List.map_take] at hA; exact List.mem_of_mem_take hA
  · intro v
    obtain ⟨v', h3⟩ := (W.whole) v
    rw [RawLevel.subst_self, ← RawLevel.at_whole h3 (hw h0)]; exact e v'

omit W hL [Stat B] [Need B] [Tabs B] in
omit [Relevels (Need.worlds B)] in
theorem EndSays.imp {p p' : Nat → Nat → Prop} (hp : ∀ K g, p K g → p' K g) {w k r f : Nat} (h : EndSays T b q p w k r f) : EndSays T b q p' w k r f := by
  unfold EndSays at *
  generalize b (f + 4) = x at *
  match x with
  | 0 => exact h
  | 1 => exact h
  | x + 2 => exact ⟨h.1, hp _ _ h.2⟩

theorem FormSays.self {p p' : Nat → Nat → Prop} (hp : ∀ K g, p K g → p' K g) (hΓ : ∀ A ∈ Γ, A.Fine ps) (ht : t.Fine ps) {w r f : Nat}
    (h : FormSays B ps us I T b q p w r f Γ t m G) : FormSays B ps (selfLevels ps) I T b q p' w r f Γ t m G := by
  have hd (j) (hj : j ≤ b f) : ∀ A ∈ Γ ++ domsAt T b f j, A.Fine ps := fine_append hΓ fun A hA => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact (h.pis i (by have := List.mem_range.mp hi; omega)).2.2.fine hL
  have hr (j) (hj : j ≤ b f) : (restAt T b f t j).Fine ps := by
    cases j with
    | zero => exact ht
    | succ j =>
      have h1 := h.pis j hj
      have h2 := h1.2.1.1.fine hL
      rw [h1.1.1] at h2
      exact ⟨(Set.union_empty_iff.mp h2.1).2, by have := h2.2; simp only [Tree.levelsIn, Bool.and_eq_true] at this; exact this.2⟩
  exact ⟨fun j hj => ⟨(h.pis j hj).1, (h.pis j hj).2.1.self W hL (hd j (by omega)) (hr j (by omega)), (h.pis j hj).2.2.self W hL (hd j (by omega))⟩,
    h.last.self W hL (hd _ (Nat.le_refl _)) (hr _ (Nat.le_refl _)), h.kind.imp hp⟩

theorem CtorSays.self {p p' : Nat → Nat → Prop} (hp : ∀ K g, p K g → p' K g) (hΓ : ∀ A ∈ Γ, A.Fine ps) {n s nx r w c : Nat}
    (hw : w ≠ noBound → (lvAt T w).levelsIn ps) (h : CtorSays B ps us I T b q p n s nx r w c Γ m G) :
    CtorSays B ps (selfLevels ps) I T b q p' n s nx r w c Γ m G where
  outer := h.outer
  inner := h.inner
  tele := h.tele.self W hL hΓ hw
  result := h.result.self W hL (fine_append hΓ (h.tele.fine hL))
  level := h.level
  target := h.target
  forms i hi := by
    have hf := h.tele.fine hL
    refine (h.forms i hi).self W hL hp (fine_append hΓ fun A hA => hf A (List.mem_of_mem_take hA)) (hf _ ?_)
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, rfl⟩

omit W in
omit [Relevels (Need.worlds B)] in
theorem CtorSays.levels {p : Nat → Nat → Prop} {n s nx r w c : Nat} (h : CtorSays B ps us I T b q p n s nx r w c Γ m G) :
    ((ctorAt T b nx c).fields.foldr .pi ((Tree.bvar ((ctorAt T b nx c).fields.length + (n - 1 - s))).apps (ctorAt T b nx c).targets)).levelsIn ps := by
  refine Tree.levelsIn_foldr (fun A hA => (h.tele.fine hL A hA).2) ?_
  have := (h.result.fine hL).2
  rw [h.target.1] at this
  simpa [ctorAt, teleAt] using this

end

abbrev instCell (b : Nat → Nat) (q g : Nat) : Nat := b (q + 7) + 16 * g

structure Known (Φ : Table) (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) : Prop where
  level : (lvAt T (b (q + 5))).levelsIn ps
  conts : ∀ g < b (q + 6), ∃ c ls r, ContOk Φ ps us T b (instCell b q g) (lvAt T (b (q + 5))) c ls r ∧ r.LevelsOK
  types : ∀ g < b (q + 6), ∀ s < b (instCell b q g + 3), (tmAt T (b (b (instCell b q g + 6) + s))).levelsIn ps
  params : ∀ g < b (q + 6), ∀ i < b (instCell b q g + 1), (tmAt T (b (b (instCell b q g + 2) + i))).levelsIn ps

def Coded (b : Nat → Nat) (q k r : Nat) : Prop := ∀ i < k, 2 ≤ b (r + i) → ClassOk b q (classOf (b (r + i)))

section
variable (W : Params ps us) (hL : ∀ t, Sees B m G I t → t.levelsIn ps = true) (Y : Known Φ ps us T b q) (h0 : 0 < b (q + 3))

omit [Stat B] [Need B] [Tabs B] in
include Y in
omit [Relevels (Need.worlds B)] in
theorem closer_levels {r k : Nat} (hk : 0 < k) (hc : Coded b q k r) (i : Nat) : (closerAt T b q r k i).levelsIn ps := by
  have h1 := hc (k - 1 - i) (by omega)
  unfold closerAt
  generalize b (r + (k - 1 - i)) = x at *
  match x with
  | 0 | 1 => rfl
  | x + 2 =>
    have h1 := h1 (by omega)
    simp only
    generalize classOf (x + 2) = y at *
    match y with
    | (0, _) => rfl
    | (g + 1, s) => exact Y.types g h1.1 s h1.2

omit [Relevels (Need.worlds B)] in
theorem Coded.congr {k r r' : Nat} (h : Coded b q k r) (e : ∀ i < k, b (r' + i) = b (r + i)) : Coded b q k r' := fun i hi h2 => by
  rw [e i hi] at h2 ⊢; exact h i hi h2

omit [Relevels (Need.worlds B)] in
theorem Coded.append {k n r : Nat} (h : Coded b q k r) (h' : ∀ i < n, 2 ≤ b (r + k + i) → ClassOk b q (classOf (b (r + k + i)))) : Coded b q (k + n) r :=
  fun i hi h2 => by
    by_cases h1 : i < k
    · exact h i h1 h2
    · have := h' (i - k) (by omega)
      rw [show r + k + (i - k) = r + i by omega] at this
      exact this h2

variable {r K g : Nat}

omit [Relevels (Need.worlds B)] in
theorem inst_const {c : Name} {ls : List RawLevel} (e : T (b K) = some (.const c ls)) : (instAt T b K).head = c ∧ (instAt T b K).levels = ls := by
  simp [instAt, e]

include hL in
omit [Relevels (Need.worlds B)] in
theorem OccSays.fine (h : OccSays B ps us I T b q r Γ m G K g) :
    (∀ l ∈ (instAt T b K).levels, l.levelsIn ps) ∧ ∀ t ∈ (instAt T b K).params, t.levelsIn ps := by
  obtain ⟨r', h3, _, _, h4, s, t, _, _, h5, _⟩ := h.heads
  have h5 : 0 < r'.types.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp h5).1
  have h6 := hL _ h.typed.2.2.2
  have h7 := (h4 0 _ (List.getElem?_eq_getElem h5)).1
  simp only [Nat.add_zero] at h7
  rw [h7] at h6
  obtain ⟨h8, h9⟩ := Tree.levelsIn_args h6
  exact ⟨by simpa [Tree.levelsIn] using h8, h9⟩

include W hL Y h0

theorem OccSays.self (hΓ : ∀ A ∈ Γ, A.Fine ps) (hc : Coded b q Γ.length r) (h : OccSays B ps us I T b q r Γ m G K g) :
    OccSays B ps (selfLevels ps) I T b q r Γ m G K g := by
  obtain ⟨c, ls, rc, C, hR⟩ := Y.conts g h.inst.1
  obtain ⟨e1, e2⟩ := inst_const (b := b) (K := K) ((congrArg T h.inst.2.1).trans C.head)
  obtain ⟨f1, f2⟩ := h.fine hL
  have tl {s : Nat} {t : IndType} (ht : rc.types[s]? = some t) : (instAt T b K).levels.length = t.params.length ∧ t.type.levelsIn t.params :=
    ⟨by rw [e2, (C.type s t ht).1, C.levels], (hR t.toConst (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? ht))))).2⟩
  refine { h with heads := ?_, typed := ?_, params := ?_ }
  · obtain ⟨r', a1, a2, a2', a3, s, t, f, l, b1, b2, b3⟩ := h.heads
    cases ((congrArg Φ.decl e1).trans C.decl).symm.trans a1
    refine ⟨rc, a1, a2, a2', a3, s, t, f, l, b1, b2, fun v => ?_⟩
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp b2
    have hl : l.levelsIn t.params := Tree.levelsIn_cut h2 (Tree.levelsIn_cut h1 (tl b1).2)
    obtain ⟨v', h3⟩ := (W.whole) v
    have h4 := b3 v'
    rw [← RawLevel.subst_subst (tl b1).1 hl, RawLevel.at_whole h3 (RawLevel.levelsIn_subst f1 (tl b1).1 hl), RawLevel.at_whole h3 Y.level] at h4
    simpa only [RawLevel.subst_self, List.map_id'] using h4
  · obtain ⟨h1, h2, h3, h4⟩ := h.typed
    exact ⟨h1, h2, fun o => Relevels.typed W hΓ ⟨h2.1, hL _ h4⟩ (h3 o), h4⟩
  · intro i hi
    have hk : 0 < Γ.length := by have := h.above; omega
    have h1 := f2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have h2 := Y.params g h.inst.1 i (h.inst.2.2.1 ▸ hi)
    have h3 := (Whole.spelt W.whole) (h.params i hi) (Tree.levelsIn_put (closer_levels Y hk hc) h1 0) h2 rfl rfl
    rw [Tree.instL_self, Tree.instL_self]; exact h3

theorem GroupSays.self {n p w : Nat} (hw : w ≠ noBound → (lvAt T w).levelsIn ps) (hΓ : ∀ A ∈ Γ, A.Fine ps) (hc : Coded b q Γ.length r)
    (h : GroupSays B ps us I T b q n p r w Γ m G) : GroupSays B ps (selfLevels ps) I T b q n p r w Γ m G := fun s hs c hcc =>
  have h1 := h s hs c hcc
  h1.self W hL (fun _ _ hp => OccSays.self W hL Y h0 hΓ (hc.congr h1.outer) hp) hΓ hw

theorem PlaceSays.self (hΓ : ∀ A ∈ Γ, A.Fine ps) (hc : Coded b q Γ.length r) (h : PlaceSays B ps us I T b q r Γ m G K g) :
    PlaceSays B ps (selfLevels ps) I T b q r Γ m G K g := by
  obtain ⟨c, ls, rc, C, hR⟩ := Y.conts g h.inst.1
  obtain ⟨e1, e2⟩ := inst_const (b := b) (K := K) ((congrArg T h.inst.2.1).trans C.head)
  obtain ⟨f1, f2⟩ := h.fine hL
  have tl {s : Nat} {t : IndType} (ht : rc.types[s]? = some t) : (instAt T b K).levels.length = t.params.length ∧ t.type.levelsIn t.params :=
    ⟨by rw [e2, (C.type s t ht).1, C.levels], (hR t.toConst (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? ht))))).2⟩
  have own (s) (hs : s < b (K + 3)) : (tmAt T (b (b (K + 4) + 16 * s))).Fine ps := by
    obtain ⟨h1, _, h2⟩ := h.own s hs
    have h3 := h2.fine hL
    rw [h1] at h3
    exact ⟨(Tree.lift_atoms ..).symm.trans h3.1, (Tree.levelsIn_lift ..).symm.trans h3.2⟩
  have hb : ∀ A ∈ boundAt T b (b (K + 3)) (b (K + 4)), A.Fine ps := fun A hA => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
    exact (h.own s (List.mem_range.mp hs)).2.2.fine hL
  have hΓ' := fine_append hΓ hb
  have hc' : Coded b q (Γ ++ boundAt T b (b (K + 3)) (b (K + 4))).length (b (K + 5)) := by
    rw [List.length_append, show (boundAt T b (b (K + 3)) (b (K + 4))).length = b (K + 3) by simp [boundAt]]
    refine (hc.congr h.outer).append fun s hs _ => ?_
    rw [h.inner s hs, classOf_code (by have := h.small; omega)]
    exact ⟨h.inst.1, h.inst.2.2.2 ▸ hs⟩
  refine { OccSays.self W hL Y h0 hΓ hc h.toOccSays, h with record := ?_, own := ?_, group := GroupSays.self W hL Y h0 (fun h => absurd rfl h) hΓ' hc' h.group }
  · obtain ⟨r', a1, a2, a3, a4, a5, a6⟩ := h.record
    cases ((congrArg Φ.decl e1).trans C.decl).symm.trans a1
    refine ⟨rc, a1, a2, a3, a4, fun s t A ht hA => ?_, fun s t c k ht hk => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := a5 s t A ht hA
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hA)
      exact ⟨h1, h2, h3.self W.whole (tl ht).1 (RawBlock.levelsIn_rest (tl ht).2) f1 (argsAt_levels f2) (own s' (List.mem_range.mp hs')).2⟩
    · obtain ⟨D, E, h1, h2, h3, h4⟩ := a6 s t c k ht hk
      obtain ⟨hs, hc, e⟩ := eachCtor_get h2
      have hkm : k ∈ rc.ctors := (List.mem_filter.mp (List.mem_of_getElem? hk)).1
      have hkl := (hR k.toConst (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hkm)))).2
      obtain ⟨hp, _⟩ := C.ctor s t c k ht hk
      refine ⟨D, E, h1, h2, h3, h4.self W.whole (by rw [e2, hp, C.levels]) (h1.levelsIn hkl) f1 (argsAt_levels fun x hx => ?_) ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (Tree.levelsIn_lift ..).trans (f2 y hy)
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl
      · subst e
        have := (h.group s hs c hc).levels hL
        simpa [instAt, ownAt] using this
  · intro s hs
    obtain ⟨h1, h2, h3⟩ := h.own s hs
    exact ⟨h1, h2, h3.self W hL (fine_append hΓ fun A hA => hb A (List.mem_of_mem_take hA))⟩

end

section
variable (W : Params ps us) (hL : ∀ t, Sees B m G I t → t.levelsIn ps = true)
  (S : BlockSays B ps us I T b q m G)

include hL S in
omit [Relevels (Need.worlds B)] in
theorem params_fine : ∀ A ∈ paramsAt T b q, A.Fine ps := S.params.fine hL

include hL S in
omit [Relevels (Need.worlds B)] in
theorem base_fine : ∀ A ∈ baseAt T b q, A.Fine ps := fine_append (S.params.fine hL) fun A hA => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
  exact (S.types s (List.mem_range.mp hs)).2.2.2.fine hL

include S in
omit [Relevels (Need.worlds B)] in
theorem level_in : (lvAt T (b (q + 5))).levelsIn ps := by
  obtain ⟨l, h1, h2⟩ := S.level
  simpa [lvAt, h1] using h2

include hL S in
omit [Relevels (Need.worlds B)] in
theorem own_fine {s : Nat} (hs : s < b (q + 3)) : (tmAt T (b (b (q + 4) + 16 * s))).Fine ps := by
  obtain ⟨_, _, h1, h2⟩ := S.types s hs
  have h3 := h2.fine hL
  rw [h1] at h3
  exact ⟨(Tree.lift_atoms ..).symm.trans h3.1, (Tree.levelsIn_lift ..).symm.trans h3.2⟩

include S in
omit [Relevels (Need.worlds B)] in
theorem base_coded : Coded b q (baseAt T b q).length (b (q + 8)) := by
  have hl : (baseAt T b q).length = b (q + 1) + b (q + 3) := by simp [baseAt, paramsAt, boundAt, teleAt]
  rw [hl]
  refine Coded.append (fun i hi h2 => absurd h2 (by rw [S.outer i hi]; omega)) fun s hs _ => ?_
  rw [S.inner s hs, classOf_code (by have := S.small; omega)]
  exact hs

include hL S in
omit [Relevels (Need.worlds B)] in
theorem known (C : ∀ g < b (q + 6), ∃ c ls r, ContOk Φ ps us T b (instCell b q g) (lvAt T (b (q + 5))) c ls r ∧ r.LevelsOK) : Known Φ ps us T b q where
  level := level_in S
  conts g hg := by
    exact C g hg
  types g hg s hs := by
    have h := S.insts g hg
    obtain ⟨f1, f2⟩ := h.fine hL
    obtain ⟨r, h1, _, h2, _⟩ := h.record
    obtain ⟨r', h3, _, _, h4, _⟩ := h.heads
    cases h1.symm.trans h3
    have h5 : s < r.types.length := by rw [h2]; simpa [instAt, ownAt] using hs
    have h6 : tmAt T (b (b (instCell b q g + 6) + s)) = _ := (h4 s _ (List.getElem?_eq_getElem h5)).1
    rw [h6]
    exact Tree.levelsIn_apps (by simpa [Tree.levelsIn] using f1) f2
  params g hg i hi := by
    have h := S.insts g hg
    exact (h.fine hL).2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

include W hL S

theorem BlockSays.self (hO : Due B m G I) (h0 : 0 < b (q + 3))
    (C : ∀ g < b (q + 6), ∃ c ls r, ContOk Φ ps us T b (instCell b q g) (lvAt T (b (q + 5))) c ls r ∧ r.LevelsOK) : BlockSays B ps (selfLevels ps) I T b q m G := by
  have Y := known hL S C
  have hb := base_fine hL S
  have hc := base_coded S
  refine { S with params := ?_, types := ?_, own := ?_, insts := ?_, eta := ?_ }
  · exact S.params.self W hL (fun _ h => absurd h List.not_mem_nil) fun h => absurd rfl h
  · intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := S.types s hs
    refine ⟨h1.self W hL (params_fine hL S) fun h => absurd rfl h, h2, h3, h4.self W hL fun A hA => hb A ?_⟩
    exact (List.mem_append.mp hA).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_of_mem_take h)
  · exact S.own.self W hL Y h0 (fun _ => Y.level) hb hc
  · intro g hg
    exact (S.insts g hg).self W hL Y h0 hb hc
  · intro s hs p he
    obtain ⟨h1, h2, h3, h4, h5⟩ := S.eta s hs he
    refine ⟨h1, h2, h3, h4, fun l hl => LevelLe.self W.whole ?_ Y.level (h5 l hl)⟩
    have h6 := (S.own s hs 0 (by omega)).tele
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    exact ((h6 j x (by simpa using hj)).1.2.1 hO).1

theorem ParsOk.self {f : Nat} {t : Tree} (h : ParsOk B ps us I T b q f t m G) : ParsOk B ps (selfLevels ps) I T b q f t m G := by
  refine ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.imp_right fun e => ?_⟩⟩
  have hp := params_fine hL S
  have hu : (tmAt T (b (b (q + 2) + 2 * j))).Fine ps := hp _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩)
  have hΓ : ∀ A ∈ (teleAt T b (b (q + 2)) j).map Prod.fst, A.Fine ps := fun A hA => by
    obtain ⟨_, hx, rfl⟩ := List.mem_map.mp hA
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hp _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by have := List.mem_range.mp hi; omega), rfl⟩, rfl⟩)
  exact ⟨e.1.self W hL hΓ, fun o => Relevels.eq W hΓ (e.1.fine hL) hu (e.2.1 o), e.2.2.self W hL hΓ⟩

theorem OwnOk.self {M : Mem} (h : OwnOk B ps us I T b M q m G) : OwnOk B ps (selfLevels ps) I T b M q m G where
  first := h.first
  type s hs := by
    obtain ⟨h1, h2, h3⟩ := h.type s hs
    exact ⟨h1, h2.self W hL S, h3.imp_right fun ⟨a, e⟩ => ⟨a, e.1.self W hL (params_fine hL S),
      fun o => Relevels.eq W (params_fine hL S) (e.1.fine hL) (own_fine hL S hs) (e.2.1 o), e.2.2.self W hL (params_fine hL S)⟩⟩
  ctor s hs c hc := by
    obtain ⟨h1, h2, h3⟩ := h.ctor s hs c hc
    exact ⟨h1, h2, h3.self W hL S⟩

end

end R.Blk

end Soulgem
