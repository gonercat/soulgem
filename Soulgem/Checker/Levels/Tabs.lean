module

public import Soulgem.Checker.Levels.Bridge
public import Soulgem.Checker.Levels.Op
public import Soulgem.Checker.Evaluate.Mods

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {m m' : Mem} {G G' : Ghost}

theorem exec_congr {P P' : Fn → Stmt} {S : List Fn} (h : ∀ f ∈ S, P f = P' f ∧ ∀ g ∈ (P f).calls, g ∈ S)
    (n : Nat) (s : Stmt) (hs : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) :
    s.exec P n m l = s.exec P' n m l := by
  induction n generalizing s m l with
  | zero => rfl
  | succ n ih =>
    simp only [Stmt.exec]
    induction s generalizing m l with
    | skip | refuse | set | store => rfl
    | seq s t h1 h2 =>
      simp only [Stmt.calls, List.mem_append] at hs
      simp only [Stmt.step, h1 fun g hg => hs g (.inl hg)]
      split
      · exact h2 (fun g hg => hs g (.inr hg)) _ _
      · rfl
    | ite c s t h1 h2 =>
      simp only [Stmt.calls, List.mem_append] at hs
      simp only [Stmt.step, h1 fun g hg => hs g (.inl hg), h2 fun g hg => hs g (.inr hg)]
    | loop c s h1 => simp only [Stmt.step, h1 hs, ih (.loop c s) hs]
    | call x f as =>
      obtain ⟨e, h2⟩ := h f (hs f (by simp [Stmt.calls]))
      simp only [Stmt.step, ← e, ih (P f) h2]

namespace Levels

def ops : List Fn := [.lval, .lbelow, .lunless, .leqv, .lle, .lmake, .lnode, .linst, .levels, .levmiss, .self, .inst, .lrow]

theorem ops_closed : ∀ f ∈ ops, ∀ g ∈ (prog f).calls, g ∈ ops := by decide

theorem runs_in {P : Fn → Stmt} (h : ∀ f ∈ ops, P f = prog f) {f : Fn} (hf : f ∈ ops) {n : Nat}
    {as : List Nat} {m : Mem} {Q : Mem → Nat → Prop} (r : Runs n f as m Q) : R.Runs P n f as m Q := by
  have e := exec_congr (P := prog) (P' := P) (fun g hg => ⟨(h g hg).symm, ops_closed g hg⟩) n (prog f)
    (ops_closed f hf) m (args as)
  unfold Runs wp at r
  unfold R.Runs wp
  rw [h f hf, ← e]
  exact r

end Levels

structure Ghost.More (G G' : Ghost) : Prop where
  le : G.Le G'
  hist : G'.hist = G.hist
  leaf : ∀ i, i ≠ 1 → G'.leaf i = G.leaf i
  name : G'.name = G.name
  list : G'.list = G.list

theorem Ghost.More.refl (G : Ghost) : G.More G := ⟨.refl G, rfl, fun _ _ => rfl, rfl, rfl⟩

def Col.isInst (c : Col) : Bool := c.isList || c = .ik

structure Calm (m m' : Mem) : Prop where
  col : ∀ c, c.isInst = false → c ≠ .gl → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i < 32 ∨ 35 ≤ i → rd m' .gl i = rd m .gl i

theorem Core.still [Tabs B] (h : Core m G B)
    (q : ∀ c ∈ mine ++ [.nd, .mk, .lt, .wt, .ci, .ck, .cl, .ct, .cp, .rr, .ru, .jt, .jw, .ld], c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (g : ∀ i < 8, rd m' .gl i = rd m .gl i) : Core m' G B ∧ Grow m G m' G :=
  have q' : ∀ c ∈ seen, ∀ i, rd m' c i = rd m c i := fun c hc => q c (by revert c; decide) (by revert c; decide)
  ⟨h.of_seen q' (fun i hi _ => g i hi) (Nat.le_trans (Nat.le_of_eq (g 3 (by decide))) h.vsp), .of_seen q' fun i hi => g i (by omega)⟩

theorem Core.learn [Tabs B] (h : Core m G B) (M : G.More G') (h0 : ∀ a c us, G'.con a 0 = some (c, us) → us = [])
    (hc : ∀ a l c us, G'.con a l = some (c, us) → G.name a = some c)
    (hd : ∀ a l c us b d, G'.con a l = some (c, us) → G.name b = some d → G'.con b l = some (d, us)) :
    Core m G' B ∧ Grow m G m G' := by
  have K : Grow m G m G' := ⟨M.le, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  exact ⟨{ h with
    lits := by rw [M.name]; exact ⟨h.lits.1, h.lits.2.1, h0⟩
    nums := fun a n t ht => (h.nums a n t (by rwa [M.leaf 2 (by decide)] at ht)).grow K
    digs := fun v hv => (h.digs v hv).keep hv K (fun k hk => by rwa [M.leaf 2 (by decide)] at hk) rfl fun _ _ _ => rfl
    vals := fun v hv => (h.vals v hv).grow K hv
    terms := fun t tt ht => (h.terms t tt (by rwa [M.le.term] at ht)).grow K
    hist := fun k x hx => by
      rw [M.hist] at hx
      obtain ⟨a, b, c⟩ := h.hist k x hx
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp c
      exact ⟨a, b, by rw [M.le.inst hy]; rfl⟩
    epoch := by rw [M.hist]; exact h.epoch
    scopes := fun i => by unfold ScopeOk; rw [M.hist]; exact h.scopes i
    cores := fun v hv hk hl i hi => by
      obtain ⟨E, h1, h2⟩ := h.cores v hv hk hl i hi
      exact ⟨E, M.le.hist h1, fun t ht => h2 t (by rwa [M.le.term] at ht)⟩
    kept := fun i => by
      obtain ⟨h1, h2⟩ := h.kept i
      unfold KeptOk; rw [M.le.term, M.hist]
      exact ⟨h1, fun tt E I ht hk => (h2 tt E I ht hk).grow K h.vals (h.hist _ _ hk).2.2⟩
    sets := h.sets.keep (fun _ _ _ => rfl) M.le.term (Nat.le_refl _) rfl
    con := fun a l c us h => by rw [M.name]; exact hc a l c us h
    cons := fun a l c us b d h => by rw [M.name]; exact hd a l c us b d h
    proofs := fun a c => by rw [M.name]; exact h.proofs a c }, K⟩

theorem Core.more [Tabs B] (h : Core m G B) (M : G.More G') (q : Calm m m')
    (h0 : ∀ a c us, G'.con a 0 = some (c, us) → us = [])
    (hc : ∀ a l c us, G'.con a l = some (c, us) → G.name a = some c)
    (hd : ∀ a l c us b d, G'.con a l = some (c, us) → G.name b = some d → G'.con b l = some (d, us)) : Core m' G' B ∧ Grow m G m' G' := by
  obtain ⟨c, K⟩ := h.still (fun c hc => q.col c (by revert c; decide)) fun i hi => q.gl i (by omega) (by omega)
  obtain ⟨c', K'⟩ := c.learn M h0 hc hd
  exact ⟨c', K.trans K'⟩

def Tabs.Free (T : Tabs B) : Prop := ∀ {m m' G G'}, Core m G B → Core m' G' B → Grow m G m' G' → G.More G' →
  Calm m m' → T.holds m G → T.holds m' G'

theorem marks_free (C : Fixed Φ) : (marks C).Free := fun _ _ _ _ q h r c hr hm =>
  h r c hr (by rwa [q.col .cm rfl (by decide)] at hm)

namespace Levels

theorem Lists.of_eq (h : Lists m) (hc : ∀ c i, c.isInst = true ∧ c ≠ .ik ∨ c = .dw ∨ c = .rl → rd m' c i = rd m c i)
    (g : ∀ i < 36, 32 ≤ i → rd m' .gl i = rd m .gl i) :
    Lists m' ∧ (∀ i, Levels.lev m' i = Levels.lev m i) ∧ ∀ i, flev m' i = flev m i := by
  obtain ⟨hl, l⟩ := h.lev.of_eq (m' := m') (fun c i hc' => hc c i (.inl ⟨by simp [Col.isInst, Col.isList, hc'],
    by rintro rfl; cases hc'⟩)) (g 32 (by decide) (by decide))
  have f : ∀ i, flev m' i = flev m i := fun i => tr_congr fun j _ => hc .rl j (by simp)
  refine ⟨⟨hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, l, f⟩ <;>
    simp (disch := decide) only [FileOk, Made, Entry, Row, Reads, Env, Has, iname, icount, ilev, l, f, hc, g]
  exacts [h.file, h.room, h.few, h.one, h.slot, h.nil, h.made, h.inst, h.memo]

def entry (pn : Nat → Name) (m : Mem) (r : Nat) : List RawLevel :=
  (List.range (rd m .li r)).map fun j => (lev m (rd m .li (r + (j + 1)))).raw pn

open Classical in
noncomputable def cons (pn : Nat → Name) (m : Mem) (name : Nat → Option Name) (a r : Nat) :
    Option (Name × List RawLevel) :=
  if Made m r then (name a).map (·, entry pn m r) else none

variable {nm pn : Nat → Name}

theorem cons_some {name : Nat → Option Name} {a r : Nat} {c : Name} {us : List RawLevel} :
    cons pn m name a r = some (c, us) ↔ Made m r ∧ name a = some c ∧ entry pn m r = us := by
  unfold cons; split <;> simp [*, ← and_assoc]

def names (nm : Nat → Name) (m : Mem) (o : Nat) : List Name :=
  (List.range (rd m .dw o)).map fun j => nm (rd m .dw (o + (j + 1)))

def insts (nm pn : Nat → Name) (m : Mem) (I : Nat) : Option (List Name × List RawLevel) :=
  if I < ninst m then some (names nm m (rd m .ip I), entry pn m (rd m .il I)) else none

def sorts (pn : Nat → Name) (m : Mem) (a _ : Nat) : Option Tree :=
  if a < count m then some (.sort ((lev m a).raw pn)) else none

structure Holds (nm pn : Nat → Name) (m : Mem) (G : Ghost) : Prop where
  lists : Lists m
  list : ∀ l us, G.list l = some us → l < 2 ^ 32 ∧
    us = (List.range (rd m .dw l)).map fun j => (flev m (rd m .dw (l + (j + 1)))).raw nm
  con : G.con = cons pn m G.name
  inst : G.inst = insts nm pn m
  sort : G.leaf 1 = sorts pn m
  key : ∀ I < 2 ^ 32, epoch m < rd m .ik I → ∃ E, G.hist (rd m .ik I) = some (E, I)

theorem Holds.of_eq (h : Holds nm pn m G) (hc : ∀ c i, c.isInst = true ∧ c ≠ .ik ∨ c = .dw ∨ c = .rl →
      rd m' c i = rd m c i) (g : ∀ i < 48, 32 ≤ i → rd m' .gl i = rd m .gl i) (hG : G.Same G')
    (hk : ∀ I < 2 ^ 32, epoch m' < rd m' .ik I → ∃ E, G'.hist (rd m' .ik I) = some (E, I)) : Holds nm pn m' G' := by
  obtain ⟨hl, l, f⟩ := h.lists.of_eq hc fun i hi => g i (Nat.lt_trans hi (by decide))
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG
  refine ⟨hl, ?_, ?_, ?_, ?_, hk⟩
  · simp (disch := decide) only [hc, f, n4]; exact h.list
  · rw [n1, n2, h.con]; funext a r; simp (disch := decide) only [cons, entry, hc, l]
    rw [show Made m' r = Made m r by simp (disch := decide) only [Made, hc]]
  · rw [n3, h.inst]; funext I; simp (disch := decide) only [insts, names, entry, hc, g, l]
  · rw [n5, h.sort]; funext a b; simp (disch := decide) only [sorts, g, l]

theorem Holds.isSome (h : Holds nm pn m G) {I : Nat} (hI : I < ninst m) : (G.inst I).isSome := by
  rw [h.inst, insts, ite_eq_left hI]; rfl

theorem Holds.instOf (h : Holds nm pn m G) {I : Nat} {ps : List Name} {ls : List RawLevel}
    (hI : G.inst I = some (ps, ls)) : I < ninst m ∧ Inst m nm pn I ps ls := by
  rw [h.inst, insts] at hI
  split at hI
  · next h1 =>
    cases hI
    have h2 := (h.lists.inst I h1).2
    refine ⟨h1, h.lists.instOk h1, by simp [names], by simp [entry, h2], fun j hj => by simp [names], fun j hj => ?_⟩
    simp only [entry, List.getElem_map, List.getElem_range]; exact fun _ => rfl
  · cases hI

theorem Holds.sort_zero (h : Holds nm pn m G) {b : Nat} {t : Tree} (ht : G.leaf 1 0 b = some t) : t = .sort .zero := by
  rw [h.sort, sorts, ite_eq_left h.lists.lev.pos.1] at ht
  cases ht; rw [lev, tr_zero]; rfl

theorem names_has {I i : Nat} {ps : List Name} {ls : List RawLevel} (h : Inst m nm pn I ps ls) (hi : Has m I i) :
    nm i ∈ ps := by
  obtain ⟨j, h1, h2, h3⟩ := hi
  have hj : j - 1 < ps.length := by rw [h.names]; omega
  have := h.name _ hj
  rw [show j - 1 + 1 = j by omega, h3] at this
  exact this ▸ List.getElem_mem hj

structure Fits (nm pn : Nat → Name) (B : Blocks Φ) [Tabs B] : Prop where
  has : ∀ {m G}, Tabs.holds B m G → Holds nm pn m G
  add : ∀ {m m' G G'}, Core m G B → Core m' G' B → Grow m G m' G' → G.More G' → Calm m m' → Holds nm pn m' G' →
    Tabs.holds B m G → Tabs.holds B m' G'

theorem Fits.step {nm pn : Nat → Name} {B : Blocks Φ} [Tabs B] (hT : Fits nm pn B) (h : Inv m G B) (M : G.More G')
    (q : Calm m m') (h0 : ∀ a c us, G'.con a 0 = some (c, us) → us = [])
    (hc : ∀ a l c us, G'.con a l = some (c, us) → G.name a = some c) (hS : Holds nm pn m' G') (F : Nat) :
    Step m G B m' G' F := by
  obtain ⟨c, K⟩ := h.toCore.more M q h0 hc fun a l c us b d h1 h2 => by
    rw [hS.con] at h1 ⊢
    obtain ⟨h3, -, h4⟩ := cons_some.mp h1
    exact cons_some.mpr ⟨h3, by rw [M.name]; exact h2, h4⟩
  exact ⟨⟨c, hT.add h.toCore c K M q hS h.tabs⟩, K, fun _ _ => q.col _ rfl (by decide) _,
    fun _ _ => q.col _ rfl (by decide) _, q.gl 3 (by decide) (by decide), q.gl 4 (by decide) (by decide)⟩

@[reducible] def tabs (nm pn : Nat → Name) (B : Blocks Φ) : Tabs B where
  holds := Holds nm pn
  keep h h' K e s q _ t := by
    refine t.of_eq (fun c i hc => q.1 c (by revert hc; cases c <;> decide) i) (fun i h1 h2 => q.2.1 i (by omega) (by omega)) s
      fun I hI hk => ?_
    rw [q.1 .ik (by decide), e] at hk
    obtain ⟨E, h1⟩ := t.key I hI hk
    exact ⟨E, by rw [q.1 .ik (by decide)]; exact K.ghost.hist h1⟩
  drop h h' D t := by
    refine t.of_eq (fun c i hc => D.same c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) i)
      (fun i h1 h2 => D.gl i (by omega) (by omega) (by omega)) (by obtain ⟨rfl⟩ := D; exact ⟨rfl, rfl, rfl, rfl, by funext a b; simp [Ghost.fresh]⟩)
      fun I hI hk => ?_
    rw [D.same .ik (by decide) (by decide), D.start] at hk
    obtain ⟨E, h1⟩ := t.key I hI (by
      obtain ⟨E, h2⟩ := h.epoch; have := (h.hist _ _ h2).2.1; have := D.next; omega)
    have := (h.hist _ _ h1).2.1; have := D.next; omega

theorem Ext.calm (e : Ext m m') : Calm m m' where
  col c h1 h2 i := e.other c i (by revert h1; cases c <;> decide) fun h => absurd h h2
  gl i h1 h2 := e.other .gl i rfl fun _ => by rw [Nat.mod_eq_of_lt h1]; omega

end Levels

open Levels

variable {nm pn : Nat → Name} {P : Fn → Stmt} {n : Nat} {F : Nat}

noncomputable def Ghost.now (nm pn : Nat → Name) (G : Ghost) (m : Mem) : Ghost := { G with
  con := cons pn m G.name
  inst := insts nm pn m
  leaf := fun i => if i = 1 then sorts pn m else G.leaf i }

namespace Levels

theorem Holds.ext (h : Holds nm pn m G) (e : Ext m m') (hl : Lists m') :
    G.More (G.now nm pn m') ∧ Holds nm pn m' (G.now nm pn m') := by
  have en : ∀ r, Made m r → entry pn m' r = entry pn m r := fun r hr => by
    obtain ⟨e1, e2, -⟩ := e.entry (h.lists.made _ hr)
    rw [entry, entry, e1]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨e3, e4⟩ := e2 j (List.mem_range.mp hj)
    rw [e3, e4]
  constructor
  · refine ⟨⟨id, rfl, fun {a r x} hx => ?_, fun {i a b x} hx => ?_, fun {I x} hx => ?_, id, id⟩, rfl,
      fun i hi => ite_eq_right hi, rfl, rfl⟩
    · obtain ⟨c, us⟩ := x
      rw [h.con, cons_some] at hx
      obtain ⟨h1, h2, h3⟩ := hx
      exact cons_some.mpr ⟨e.made _ h1, h2, (en r h1).trans h3⟩
    · by_cases hi : i = 1
      · subst hi
        rw [h.sort, sorts] at hx
        split at hx
        · next h1 =>
          simp only [Ghost.now, ite_true, sorts]
          rw [ite_eq_left (Nat.lt_of_lt_of_le h1 e.count), e.lev a h1]; exact hx
        · cases hx
      · simp only [Ghost.now, hi, ite_false]; exact hx
    · rw [h.inst, insts] at hx
      split at hx
      · next h1 =>
        simp only [Ghost.now, insts]
        rw [ite_eq_left (Nat.lt_of_lt_of_le h1 e.few), (e.row I h1).1, (e.row I h1).2, en _ (h.lists.inst I h1).1]
        simp only [names, e.dw]; exact hx
      · cases hx
  · refine ⟨hl, ?_, rfl, rfl, by simp [Ghost.now], ?_⟩
    · simp only [e.dw, e.flev]; exact h.list
    · rw [show epoch m' = epoch m from e.calm.gl 4 (by decide) (by decide)]
      simp only [e.other .ik _ rfl (by simp)]; exact h.key

theorem Ext.step (e : Ext m m') (hl : Lists m') [Tabs B] (hT : Fits nm pn B) (h : Inv m G B) (F : Nat) :
    Step m G B m' (G.now nm pn m') F := by
  obtain ⟨M, H⟩ := (hT.has h.tabs).ext e hl
  refine hT.step h M e.calm (fun a c us hx => ?_) (fun a r c us hx => (cons_some.mp hx).2.1) H F
  rw [← (cons_some.mp hx).2.2, Levels.entry, hl.nil]; rfl

theorem levels_all (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) (inj : Function.Injective nm) :
    ∀ m G l I us ps ls, Inv m G B → G.list l = some us → G.inst I = some (ps, ls) →
      R.Runs P n .levels [l, I] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
        us.all (·.levelsIn ps) ∧ ∃ vs, List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs ∧
          ∀ a c, G.name a = some c → G'.con a r = some (c, vs) := by
  intro m G l I us ps ls h hl hI
  obtain ⟨h1, h2⟩ := (hT.has h.tabs).list l us hl
  obtain ⟨h3, h4⟩ := (hT.has h.tabs).instOf hI
  have hL := (hT.has h.tabs).lists
  refine wp_mono (runs_in hP (by decide) (levels_ok (l := l) (I := I) hL [l, I] rfl rfl)) ?_
  rintro m' v ⟨e, hl, hr, hv⟩
  obtain ⟨h5, h6, h7⟩ := hv h1 (Nat.lt_of_lt_of_le h3 hL.few.2)
  refine ⟨_, e.step hl hT h, ?_, ?_, entry pn m' (v 0), ?_, fun a c hn => cons_some.mpr ⟨hr, hn, rfl⟩⟩
  · have := (hl.made _ hr).1; have := hl.room.2; simp only [maxRoom] at this; omega
  · rw [h2, List.all_eq_true]
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    refine Lv.raw_levelsIn fun i hi => names_has h4 ((e.has h3).mp (h6 j ?_ i ?_))
    · rw [e.dw]; exact List.mem_range.mp hj
    · rw [e.dw, e.flev]; exact hi
  · rw [e.dw] at h5
    rw [h2, entry, h5, List.map_map]
    refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    simp only [List.length_map, List.length_range] at hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, Function.comp]
    refine h4.same inj fun ν μ hE => ?_
    have := h7 ν μ ((e.env hL h3).mpr hE) j (by rw [e.dw]; exact hj)
    rwa [e.flev, e.dw] at this

theorem levels_spec (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) (inj : Function.Injective nm) :
    LevelsSpec B P n := fun m G l I us ps ls h hl hI =>
  wp_mono (levels_all hP hT inj m G l I us ps ls h hl hI) fun _ _ ⟨G', S, h1, _, h2⟩ => ⟨G', S, h1, h2⟩

theorem _root_.Soulgem.R.Levels.Of.names {o r I : Nat} (O : Of m' o r I) (e : Ext m m') : names nm m' (rd m' .ip I) = names nm m o := by
  have h := O.count
  rw [e.dw] at h
  simp only [Levels.names]
  rw [show rd m' .dw (rd m' .ip I) = rd m .dw o from h]
  refine List.map_congr_left fun j hj => ?_
  have := (O.row (j + 1) (by omega) (by rw [e.dw]; exact List.mem_range.mp hj)).1
  rw [e.dw] at this; exact congrArg nm this

theorem self_spec (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) (inj : Function.Injective nm) :
    ∀ m G o, Inv m G B → R.Runs P n .self [o] m fun m' I => ∃ G',
      (∀ F, Step m G B m' G' F) ∧ (names nm m o).Nodup ∧ (names nm m o).length < maxParam ∧ ∃ us,
        G'.inst I = some (names nm m o, us) ∧
        List.Forall₂ LevelEq ((List.range (rd m .dw o)).map fun j => .param (pn j)) us := by
  intro m G o h
  refine wp_mono (runs_in hP (by decide) (self_ok (o := o) (hT.has h.tabs).lists [o] rfl)) ?_
  rintro m' v ⟨e, hl, h1, h2, r, O, h3⟩
  refine ⟨_, e.step hl hT h, ?_, by simpa [names] using h1, entry pn m' (rd m' .il (v 0)), ?_, ?_⟩
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [names, List.length_map, List.length_range] at hi hj
    simp only [names, List.getElem_map, List.getElem_range]
    exact fun h' => h2 (i + 1) (j + 1) (by omega) (by omega) (by omega) (inj h')
  · simp only [Ghost.now, insts]
    rw [ite_eq_left O.lt, O.names e]
  · have hc := (hl.inst _ O.lt).2.trans O.count
    rw [e.dw] at hc
    rw [entry, hc]
    refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    simp only [List.length_map, List.length_range] at hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have := (O.row (j + 1) (by omega) (by rw [e.dw]; omega)).2
    rw [show rd m' .li (rd m' .il (v 0) + (j + 1)) = rd m' .li (r + (j + 1)) from this]
    intro ℓ lv
    exact Level.ext fun ν => by rw [Lv.eval_raw, (h3 j hj).2]; rfl

theorem inst_spec (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) :
    ∀ m G o r a c us, Inv m G B → G.con a r = some (c, us) →
      R.Runs P n .inst [o, r] m fun m' I => ∃ G', (∀ F, Step m G B m' G' F) ∧
        us.length = (names nm m o).length ∧ G'.inst I = some (names nm m o, us) := by
  intro m G o r a c us h hc
  have hc' := hc
  rw [(hT.has h.tabs).con, cons_some] at hc
  obtain ⟨hr, -, rfl⟩ := hc
  refine wp_mono (runs_in hP (by decide) (inst_ok (o := o) (r := r) (hT.has h.tabs).lists [o, r] rfl rfl hr)) ?_
  rintro m' v ⟨e, hl, h1, O⟩
  refine ⟨_, e.step hl hT h, by simp [entry, names, h1], ?_⟩
  obtain ⟨e1, e2, -⟩ := e.entry ((hT.has h.tabs).lists.made _ hr)
  simp only [Ghost.now, insts]
  rw [ite_eq_left O.lt, O.names e]
  have h2 := O.count
  rw [e.dw] at h2
  congr 2
  simp only [entry]
  rw [(hl.inst _ O.lt).2.trans h2, h1]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have := (O.row (j + 1) (by omega) (by rw [e.dw]; exact hj)).2
  obtain ⟨e3, e4⟩ := e2 j (by rw [h1]; exact hj)
  rw [show rd m' .li (rd m' .il (v 0) + (j + 1)) = rd m' .li (r + (j + 1)) from this, e3, e4]

theorem sort_some (h : Holds nm pn m G) {a x : Nat} {t : Tree} (ha : G.leaf 1 a x = some t) :
    a < count m ∧ t = .sort ((lev m a).raw pn) := by
  rw [h.sort, sorts] at ha
  split at ha
  · next h1 => cases ha; exact ⟨h1, rfl⟩
  · cases ha

theorem linst_spec (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) (inj : Function.Injective nm) :
    ∀ m G c I ps ls, Inv m G B → G.inst I = some (ps, ls) → c < nfile m →
      R.Runs P n .linst [c, I] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
        ((flev m c).raw nm).levelsIn ps ∧ ∃ v, (∀ b, G'.leaf 1 r b = some (.sort v)) ∧
          LevelEq (((flev m c).raw nm).subst ps ls) v := by
  intro m G c I ps ls h hI hc
  obtain ⟨h1, h2⟩ := (hT.has h.tabs).instOf hI
  have hL := (hT.has h.tabs).lists
  refine wp_mono (runs_in hP (by decide) (linst_ok hL.lev hL.file (hL.instOk h1) hc)) ?_
  rintro m' v ⟨S, hr, ho, hv⟩
  refine ⟨_, S.ext.step (S.lists hL) hT h, by have := S.inv.pos; omega,
    Lv.raw_levelsIn fun i hi => names_has h2 (ho i hi), _, fun b => ?_, h2.same inj hv⟩
  simp only [Ghost.now, ite_true, sorts]; exact ite_eq_left hr

theorem node_sort (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) (h : Inv m G B) {k a b : Nat} (hk : k ≤ 3)
    (h1 : k ≠ 1) (ha : a < count m) (hb : 2 ≤ k → b < count m) (hb' : k < 2 → b = 0) :
    R.Runs P n .lnode [k, a, b] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
      ∃ w, (∀ z, G'.leaf 1 r z = some (.sort w)) ∧ LevelEq ((mkNode k a (lev m a) (lev m b)).raw pn) w := by
  have hL := (hT.has h.tabs).lists
  refine wp_mono (runs_in hP (by decide) (lnode_ok hL.lev hk (absurd · h1) (fun _ => ha) hb hb')) ?_
  rintro m' r ⟨S, hr, hv⟩
  refine ⟨_, S.ext.step (S.lists hL) hT h, by have := S.inv.pos; omega, (lev m' (r 0)).raw pn, fun z => ?_, fun lv => Level.ext fun ν => ?_⟩
  · simp only [Ghost.now, ite_true, sorts]; exact ite_eq_left hr
  · rw [Lv.eval_raw, Lv.eval_raw, hv]

theorem imax_spec (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) :
    ∀ m G a b x y u v, Inv m G B → G.leaf 1 a x = some (.sort u) →
      G.leaf 1 b y = some (.sort v) → R.Runs P n .lnode [3, a, b] m fun m' r => ∃ G',
        (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧ ∃ w, (∀ z, G'.leaf 1 r z = some (.sort w)) ∧
          LevelEq (.imax u v) w := by
  intro m G a b x y u v h ha hb
  obtain ⟨h1, ⟨⟩⟩ := sort_some (hT.has h.tabs) ha
  obtain ⟨h2, ⟨⟩⟩ := sort_some (hT.has h.tabs) hb
  exact node_sort hP hT h (by decide) (by decide) h1 (fun _ => h2) (by simp)

theorem succ_spec (hP : ∀ f ∈ ops, P f = prog f) [Tabs B] (hT : Fits nm pn B) :
    ∀ m G a x u, Inv m G B → G.leaf 1 a x = some (.sort u) →
      R.Runs P n .lnode [0, a, 0] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
        ∃ w, (∀ z, G'.leaf 1 r z = some (.sort w)) ∧ LevelEq (.succ u) w := by
  intro m G a x u h ha
  obtain ⟨h1, ⟨⟩⟩ := sort_some (hT.has h.tabs) ha
  exact node_sort hP hT h (by decide) (by decide) h1 (by simp) fun _ => rfl

theorem instkey_step (hP : P .instkey = instkeyP) [Tabs B] (hT : Fits nm pn B) (as : List Nat)
    (h : Inv m G B) : R.Runs P n .instkey as m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
      (args as 0 < 2 ^ 32 → ∃ E, G'.hist r = some (E, args as 0)) := by
  unfold R.Runs
  rw [hP]
  generalize args as = a
  refine wp_seq (wp_set (wp_ite (fun h1 => wp_set ?_) fun h1 => ?_))
  · evloc at h1 ⊢
    exact ⟨G, .refl h, fun hI => (hT.has h.tabs).key _ hI h1⟩
  · refine wp_seq (R.wp_need fun h2 => wp_seq (wp_set (wp_seq (R.wp_need fun h3 =>
      wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))))
    evloc at h2 h3 ⊢
    have hs := h.ser
    have hI : a 0 < 2 ^ 32 := Nat.lt_of_lt_of_le h2 (hT.has h.tabs).lists.few.2
    have e : (rd m .gl 2 + 1) % 2 ^ 64 = ser m + 1 := Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hs) (by decide))
    rw [e] at h3 ⊢
    generalize hm : wr m .gl 2 _ = m₁
    have q : ∀ c, c ≠ .gl → ∀ i, rd m₁ c i = rd m c i := by subst hm; exact fun c hc i => rd_wr_col hc _ _ _ _
    have g : ∀ i < 2 ^ 32, i ≠ 2 → rd m₁ .gl i = rd m .gl i := by
      subst hm; exact fun i h1 h2 => rd_wr_ne _ _ _ (by omega)
    have g2 : ser m₁ = ser m + 1 := by
      subst hm; exact (rd_wr_same _ _ _ _).trans (Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega))
    have old : ∀ {j x}, G.hist j = some x → G.add (ser m + 1) 1 (fun _ _ => 0) (a 0) j = some x :=
      fun h' => Ghost.add_old h' (by have := (h.hist _ _ h').2.1; omega)
    have new : G.add (ser m + 1) 1 (fun _ _ => 0) (a 0) (ser m + 1) = some (fun _ => 0, a 0) :=
      Ghost.add_new (i := 0) (by decide)
    have S := table_step h (m' := m₁) old (fun c hc => q c (by rintro rfl; simp at hc)) g
      (fun j x h' => ?_) (by omega) (fun j => .inl fun c hc => q c (by rintro rfl; simp at hc) j)
      (fun j _ => .inl (q _ (by decide) j))
      (fun j => .inl fun c hc => q c (by rintro rfl; simp at hc) j) (fun j _ _ => q _ (by decide) j)
    rotate_left
    · unfold Ghost.add at h'
      split at h'
      · cases h'; exact .inr ⟨by omega, by omega, (hT.has h.tabs).isSome h2⟩
      · exact .inl h'
    have S₁ : ∀ F, Step m G B m₁ _ F := fun F => ⟨S.1, S.2, fun _ _ => q _ (by decide) _, fun _ _ => q _ (by decide) _,
      g 3 (by decide) (by decide), g 4 (by decide) (by decide)⟩
    generalize hm' : wr m₁ .ik _ _ = m₂
    have k : ∀ i, rd m₂ .ik i = if i % 2 ^ 32 = a 0 % 2 ^ 32 then ser m + 1 else rd m₁ .ik i := by
      subst hm'; intro i; simp only [rd_wr, true_and, Col.size]; rw [Nat.mod_eq_of_lt h3]
    have q' : ∀ c, c ≠ .ik → ∀ i, rd m₂ c i = rd m₁ c i := by
      subst hm'; exact fun c hc i => rd_wr_col hc _ _ _ _
    refine ⟨_, fun F => (S₁ F).trans (hT.step S.1 (.refl _) ⟨fun c h1 _ => q' c (by rintro rfl; cases h1),
      fun i _ _ => q' _ (by decide) i⟩ S.1.lits.2.2 S.1.con ((hT.has S.1.tabs).of_eq
        (fun c i hc => q' c (by rintro rfl; revert hc; decide) i) (fun i _ _ => q' _ (by decide) i) ⟨rfl, rfl, rfl, rfl, rfl⟩
        fun I hI' hk => ?_) F) (Nat.le_refl F), fun _ => ⟨_, new⟩⟩
    rw [show epoch m₂ = epoch m₁ from q' _ (by decide) _] at hk
    rw [k] at hk ⊢
    split at hk
    · next h' => rw [ite_eq_left h', show I = a 0 by omega]; exact ⟨_, new⟩
    · next h' => rw [ite_eq_right h']; exact (hT.has S.1.tabs).key I hI' hk

theorem instkey_spec (hP : P .instkey = instkeyP) [Tabs B] (hT : Fits nm pn B) :
    InstSpec B P n := by
  intro m G I h hI
  obtain ⟨⟨ps, ls⟩, hI⟩ := Option.isSome_iff_exists.mp hI
  refine wp_mono (instkey_step hP hT [I] h) fun m' v ⟨G', S, h1⟩ => ?_
  obtain ⟨E, h2⟩ := h1 (Nat.lt_of_lt_of_le ((hT.has h.tabs).instOf hI).1 (hT.has h.tabs).lists.few.2)
  exact ⟨G', E, S, h2⟩

end Levels

end Soulgem.R
