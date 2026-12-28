module

public import Soulgem.Theory.Gate.GateFacts

/-! Every field of a stored block that repeats another part of it has the value of that part. -/

@[expose] public section

namespace Soulgem

structure Repeats (S : List Info) : Prop where
  type : ∀ h t, .type h ∈ S → .type t ∈ S → h.all.head? = some h.name → t.name ∈ h.all →
    t.params = h.params ∧ t.nparams = h.nparams ∧ t.nnested = h.nnested ∧
    ∀ i k p e l, h.flags = .v320 i k p e l → (k = true → h.all.length = 1) ∧
      ∀ i' k' p' e' l', t.flags = .v320 i' k' p' e' l' → i' = i ∧ k' = k ∧ l' = l
  ctor : ∀ t c i, .type t ∈ S → .ctor c ∈ S → t.ctors[i]? = some c.name →
    c.induct = t.name ∧ c.cidx = i ∧ c.params = t.params ∧ c.nparams = t.nparams
  recr : ∀ h r, .type h ∈ S → .recursor r ∈ S → h.all.head? = some h.name → r.name ∈ recNames h.all h.nnested →
    r.all = h.all ∧ r.nparams = h.nparams ∧ ∀ i k p e l, h.flags = .v320 i k p e l →
      r.k = k ∧ if l then ∃ u, r.params = u :: h.params else r.params = h.params ∧ r.rules = []

theorem Repeats.sub {S S' : List Info} (h : Repeats S) (hs : ∀ i ∈ S', i ∈ S) : Repeats S' where
  type a t h1 h2 := h.type a t (hs _ h1) (hs _ h2)
  ctor t c i h1 h2 := h.ctor t c i (hs _ h1) (hs _ h2)
  recr a r h1 h2 := h.recr a r (hs _ h1) (hs _ h2)

theorem mapM_filterMap {α β : Type} {g : α → Option β} {l : List α} {r : List β} (h : l.mapM g = some r) :
    r = l.filterMap g := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, h1, r', h2, rfl⟩ := h
    rw [List.filterMap_cons, h1, ih h2]

theorem filterMap_names {α : Type} {g : Name → Option α} {nm : α → Name} {l : List Name}
    (h : ∀ c ∈ l, ∃ a, g c = some a ∧ nm a = c) : (l.filterMap g).map nm = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨a, h1, h2⟩ := h c (.head _)
    rw [List.filterMap_cons, h1, List.map_cons, h2, ih fun c hc => h c (.tail _ hc)]

theorem filter_flatMap {τ α : Type} {id : τ → Name} {own : α → Name} {g : τ → List α} {ts : List τ}
    (hn : (ts.map id).Nodup) (ho : ∀ t ∈ ts, ∀ a ∈ g t, own a = id t) {t : τ} (ht : t ∈ ts) :
    (ts.flatMap g).filter (fun a => decide (own a = id t)) = g t := by
  induction ts with
  | nil => cases ht
  | cons u ts ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.mp ht with rfl | h
    · rw [List.filter_eq_self.mpr fun a ha => by simp [ho t (.head _) a ha], List.filter_eq_nil_iff.mpr,
        List.append_nil]
      intro a ha
      obtain ⟨u, hu, ha⟩ := List.mem_flatMap.mp ha
      have : id u ≠ id t := fun e => hn.1 (e ▸ List.mem_map_of_mem hu)
      simp [ho u (.tail _ hu) a ha, this]
    · have : id u ≠ id t := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      rw [List.filter_eq_nil_iff.mpr fun a ha => by simp [ho u (.head _) a ha, this], List.nil_append]
      exact ih hn.2 (fun t h => ho t (.tail _ h)) h

theorem mapIdx_self {α : Type} {g : Nat → α → α} {l : List α} (h : ∀ i a, l[i]? = some a → g i a = a) :
    l.mapIdx g = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_mapIdx]
  exact h i _ (List.getElem?_eq_getElem h2)

def Info.unsafe? : Info → Option Bool
  | .type t => some t.isUnsafe
  | .ctor t => some t.isUnsafe
  | .recursor t => some t.isUnsafe
  | _ => none

theorem File.safe_checked {f : File} {i : Info} (h : i ∈ f.safe) : i.unsafe? ≠ some true := by
  obtain ⟨d, _, h'⟩ := List.mem_flatMap.mp (File.mem_safe.mp h)
  clear h
  cases d with
  | «inductive» ts cs rs =>
    simp only [Decl.infos, List.mem_append, List.mem_map, Prod.mk.injEq, Bool.not_eq_true', eq_comm (a := true)] at h'
    rcases h' with (⟨t, _, h, rfl⟩ | ⟨t, _, h, rfl⟩) | ⟨t, _, h, rfl⟩ <;> simp [Info.unsafe?, h]
  | _ => simp only [Decl.infos, List.mem_singleton, Prod.mk.injEq] at h'; rw [h'.2]; simp [Info.unsafe?]

theorem File.IsTable.filled {f : File} {Φ : Table} (hP : f.IsTable Φ)
    (hF : ∀ t ∈ f.infos.filterMap (·.2.type?), t.flags.version = Φ.version) (hR : Repeats f.safe) {q : Name}
    {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) : b.filled = b := by
  obtain ⟨t, ht, hh, rfl, hb⟩ := hP.block_line h
  simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
  obtain ⟨types, h1, ctors, h2, rfl⟩ := hb
  split at h2
  rotate_left; · cases h2
  next hall =>
  obtain ⟨hnd, hall⟩ := hall
  have type {c : Name} {u : IndType} (h : (f.look c).bind Info.type? = some u) : .type u ∈ f.safe ∧ u.name = c := by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact hP.of_look hj
  have ctor {c : Name} {u : Ctor} (h : (f.look c).bind Info.ctor? = some u) : .ctor u ∈ f.safe ∧ u.name = c := by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact hP.of_look hj
  have names : types.map (·.name) = t.all := mapM_map (fun c u h => (type h).2) h1
  have safe : ∀ u ∈ types, .type u ∈ f.safe ∧ u.name ∈ t.all := fun u hu =>
    ⟨by obtain ⟨c, _, h⟩ := (mapM_some h1).2 u hu; exact (type h).1, names ▸ List.mem_map_of_mem hu⟩
  have head : types.head? = some t := by
    cases types with
    | nil => rw [← names] at hh; cases hh
    | cons u ts =>
      rw [← names] at hh
      rw [List.head?_cons, Info.type.inj (hP.unique (safe u (.head _)).1 ht (Option.some.inj hh))]
  let g : IndType → List Ctor := fun u => u.ctors.filterMap fun c => (f.look c).bind Info.ctor?
  have hc : ctors = types.flatMap g := by rw [mapM_filterMap h2, List.filterMap_flatMap]
  have part : ∀ u ∈ types, (g u).map (·.name) = u.ctors := fun u hu => filterMap_names fun c hc => by
    obtain ⟨k, _, h⟩ := (mapM_some h2).1 c (List.mem_flatMap.mpr ⟨u, hu, hc⟩)
    exact ⟨k, h, (ctor h).2⟩
  have at' : ∀ u ∈ types, ∀ i (k : Ctor), (g u)[i]? = some k →
      k.induct = u.name ∧ k.cidx = i ∧ k.params = t.params ∧ k.nparams = t.nparams := fun u hu i k hk => by
    obtain ⟨c, _, h⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hk)
    have ⟨h1, h2, h3, h4⟩ := hR.ctor u k i (safe u hu).1 (ctor h).1 (by rw [← part u hu, List.getElem?_map, hk]; rfl)
    have ⟨h5, h6, _⟩ := hR.type t u ht (safe u hu).1 hh (safe u hu).2
    exact ⟨h1, h2, h3.trans h5, h4.trans h6⟩
  have own : ∀ u ∈ types, (ctors.filter fun k => decide (k.induct = u.name)) = g u := fun u hu => by
    rw [hc]
    refine filter_flatMap (id := fun u : IndType => u.name) (own := fun k : Ctor => k.induct) (names ▸ hnd)
      (fun v hv k hk => ?_) hu
    obtain ⟨i, hk⟩ := List.mem_iff_getElem?.mp hk
    exact (at' v hv i k hk).1
  have self {α : Type} {f : α → α} {l : List α} (h : ∀ a ∈ l, f a = a) : l.map f = l := by
    rw [List.map_congr_left h, List.map_id']
  have ver {u : IndType} (hu : .type u ∈ f.safe) : u.flags.version = Φ.version :=
    hF u (List.mem_filterMap.mpr ⟨_, File.mem_safe.mp hu, rfl⟩)
  have len : types.length = t.all.length := by rw [← names, List.length_map]
  simp only [RawBlock.filled, RawBlock.params, RawBlock.nparams, RawBlock.nnested, RawBlock.ctorsOf,
    head, names, Option.map_some, Option.getD_some, Option.bind_some, RawBlock.mk.injEq]
  refine ⟨self fun u hu => ?_, ?_, self fun r hr => ?_⟩
  · have ⟨e1, e2, e3, e4⟩ := hR.type t u ht (safe u hu).1 hh (safe u hu).2
    have s : u.isUnsafe = false := by simpa [Info.unsafe?] using File.safe_checked (safe u hu).1
    have fl : RawBlock.flagsOf ⟨types, ctors, (recNames t.all t.nnested).filterMap fun c => (f.look c).bind Info.recursor?⟩ u = u.flags := by
      have v1 := ver ht
      have v2 := ver (safe u hu).1
      rw [← v1] at v2
      simp only [RawBlock.flagsOf, RawBlock.flags, RawBlock.isK, head, Option.map_some, Option.bind_some, len]
      cases h1 : t.flags with
      | v310 a => cases h2 : u.flags with
        | v310 => rfl
        | v320 => rw [h1, h2] at v2; cases v2
      | v320 i k p e l => cases h2 : u.flags with
        | v310 => rw [h1, h2] at v2; cases v2
        | v320 =>
          obtain ⟨g1, g2⟩ := e4 _ _ _ _ _ h1
          obtain ⟨q1, q2, q3⟩ := g2 _ _ _ _ _ h2
          have : (k && t.all.length == 1) = k := by cases hk : k <;> simp [hk, g1]
          simp [this, q1, q2, q3]
    rw [fl, own u hu, part u hu, ← hall u hu, ← e1, ← e2, ← e3, ← s]
  · rw [hc]
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun u hu => ?_)
    rw [← List.flatMap_def, ← hc, own u hu]
    refine mapIdx_self fun i k hk => ?_
    have ⟨e1, e2, e3, e4⟩ := at' u hu i k hk
    obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hk)
    have s : k.isUnsafe = false := by simpa [Info.unsafe?] using File.safe_checked (ctor hc).1
    rw [← e1, ← e2, ← e3, ← e4, ← s]
  · obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp hr
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    obtain ⟨h1, h2⟩ := hP.of_look hj
    have ⟨e1, e2, e3⟩ := hR.recr t r ht h1 hh (by rw [show r.name = c from h2]; exact hc)
    have s : r.isUnsafe = false := by simpa [Info.unsafe?] using File.safe_checked h1
    have rl : (r.rules.map fun x => ({ ctor := x.ctor, nfields := x.nfields, rhs := x.rhs } : Rule)) = r.rules := List.map_id' _
    simp only [RawBlock.recParams, RawBlock.isLarge, RawBlock.flags, RawBlock.isK, RawBlock.params, head, Option.map_some, Option.bind_some, len,
      Option.getD_some, rl]
    rw [← e1, ← e2]
    cases hf : t.flags with
    | v310 => dsimp only; rw [if_neg (by simp), ← s]; rfl
    | v320 i k p e l =>
      obtain ⟨g1, g2⟩ := e3 _ _ _ _ _ hf
      have g3 : (k && t.all.length == 1) = r.k := by
        cases k with
        | false => simp [g1]
        | true => simp [g1, ((hR.type t t ht ht hh (List.mem_of_head? hh)).2.2.2 _ _ _ _ _ hf).1 rfl]
      rw [← e1] at g3
      cases l with
      | false =>
        obtain ⟨g4, g5⟩ : r.params = t.params ∧ r.rules = [] := by simpa using g2
        dsimp only
        rw [if_pos rfl, ← g5]
        simp only [g3, Option.getD_some, ← g4]
        rw [← s]
      | true =>
        obtain ⟨a, g4⟩ : ∃ a, r.params = a :: t.params := by simpa using g2
        have g5 : r.params.headD .anonymous :: t.params = r.params := by rw [g4]; rfl
        dsimp only
        rw [if_neg (by decide)]
        simp only [g3, g5, Option.getD_some]
        rw [← s]

end Soulgem
