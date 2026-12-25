module

public import Soulgem.Checker.Read.Fields

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m0 M : Mem} {l l' : Loc} {F n0 i : Nat} {τ : State} {w : Nat → Tree}

def G (r k : Nat) : Val := .cell .gc 4 r k
def D (k : Nat) : Val := .cell .gd 3 50 k
def U (r k : Nat) : Val := .cell .gr 2 r k

def isKind (r n : Nat) : Test := ⟨G r 1, 0, 32, n⟩

def below (r s : Nat) : Test := ⟨G r 10, s, 32, 0⟩

def axiomF : Fds := .more "isUnsafe" (.bit (G 51 10) 0) (.more "levelParams" (.names (G 51 5))
  (.more "name" (.name (G 51 0)) (.last "type" (.term (G 51 6)))))
def quotF : Fds := .more "kind" (.kind (D 5)) (.more "levelParams" (.names (G 51 5))
  (.more "name" (.name (G 51 0)) (.last "type" (.term (G 51 6)))))
def thmF : Fds := .more "all" (.names (G 51 3)) (.more "levelParams" (.names (G 51 5))
  (.more "name" (.name (G 51 0)) (.more "type" (.plain (G 51 6)) (.last "value" (.proof (D 5))))))
def opaqueF : Fds := .more "all" (.names (G 51 3)) (.more "isUnsafe" (.bit (G 51 10) 0)
  (.more "levelParams" (.names (G 51 5)) (.more "name" (.name (G 51 0)) (.more "type" (.plain (G 51 6))
  (.last "value" (.proof (D 5)))))))
def defF : Fds := .more "all" (.names (G 51 3)) (.more "hints" (.hints (G 51 2)) (.more "levelParams" (.names (G 51 5))
  (.more "name" (.name (G 51 0)) (.more "safety" (.safety (G 51 10)) (.more "type" (.plain (G 51 6))
  (.last "value" (.plain (D 5))))))))

def ctorF : Fds := .more "cidx" (.num (G 54 9)) (.more "induct" (.name (G 54 3)) (.more "isUnsafe" (.bit (G 54 10) 0)
  (.more "levelParams" (.names (G 54 5)) (.more "name" (.name (G 54 0)) (.more "numFields" (.num (G 54 12))
  (.more "numParams" (.num (G 54 8)) (.last "type" (.term (G 54 6)))))))))
def ruleF : Fds := .more "ctor" (.name (U 56 0)) (.more "nfields" (.num (U 56 1)) (.last "rhs" (.term (U 56 2))))
def recF : Fds := .more "all" (.names (G 54 3)) (.more "isUnsafe" (.bit (G 54 10) 0) (.more "k" (.bit (G 54 10) 1)
  (.more "levelParams" (.names (G 54 5)) (.more "name" (.name (G 54 0)) (.more "numIndices" (.num (G 54 9))
  (.more "numMinors" (.num (G 54 12)) (.more "numMotives" (.num (G 54 11)) (.more "numParams" (.num (G 54 8))
  (.more "rules" (.rows (G 54 4) (G 54 7) [] ruleF) (.last "type" (.term (G 54 6))))))))))))

def typeEnd : Fds := .more "isUnsafe" (.bit (G 54 10) 0) (.more "levelParams" (.names (G 54 5)) (.more "name" (.name (G 54 0))
  (.more "numIndices" (.num (G 54 9)) (.more "numNested" (.num (G 54 7)) (.more "numParams" (.num (G 54 8))
  (.last "type" (.term (G 54 6))))))))
def type320 : Fds := .more "all" (.names (G 54 3)) (.more "ctors" (.names (G 54 4)) (.more "hasEta" (.bit (G 54 10) 6)
  (.more "hasLargeElim" (.bit (G 54 10) 7) (.more "hasProjections" (.bit (G 54 10) 5)
  (.more "isImpredicative" (.bit (G 54 10) 3) (.more "isK" (.bit (G 54 10) 4) (.more "isRec" (.bit (G 54 10) 1) typeEnd)))))))
def type310 : Fds := .more "all" (.names (G 54 3)) (.more "ctors" (.names (G 54 4)) (.more "isRec" (.bit (G 54 10) 1)
  (.more "isReflexive" (.bit (G 54 10) 3) typeEnd)))

def blockF (v : Bool) : Fds := .more "ctors" (.rows (.reg 52) (D 3) [isKind 54 3, below 54 1] ctorF)
  (.more "recs" (.rows (.reg 53) (D 4) [isKind 54 4, below 54 2] recF)
  (.last "types" (.rows (.reg 51) (D 2) (isKind 54 2 :: if v then [below 54 8, ⟨G 54 10, 2, 1, 1⟩] else [below 54 4, ⟨G 54 10, 2, 1, 0⟩])
    (if v then type320 else type310))))

/-- Local 50 is the declaration, 51 to 53 its first constant, constructor and recursor; `next` is the first constant of
the next one. -/
def declB (kind : Nat) (next : Exp) (ts : List Test) (ms : Fds) : Stmt :=
  need (.lt (x 25) (c (2 ^ 29 - 2))) ;; .set 43 (c 0) ;; .set 50 (x 25) ;; .set 51 (D 1).exp ;; .set 52 (.add (x 51) (D 2).exp) ;;
  .set 53 (.add (x 52) (D 3).exp) ;; need (.eq (.load .gd (.add (.shl 3 (x 50)) (c 9))) next) ;;
  tests (⟨D 0, 0, 32, kind⟩ :: ts) ;; ms.chk 54 ;; .set 25 (.add (x 25) (c 1))

def one : Exp := .add (x 51) (c 1)
def many : Exp := .add (x 53) (D 4).exp

structure At50 (M : Mem) (i : Nat) (l : Loc) : Prop where
  row : l 50 = i
  j : l 51 = gdAt M i 1
  c : l 52 = gdAt M i 1 + gdAt M i 2
  r : l 53 = gdAt M i 1 + gdAt M i 2 + gdAt M i 3

def Spells (key : String) (M : Mem) (τ : State) (i : Nat) (kvs : List (String × Json)) : Prop :=
  DeclWf M i ∧ (∀ v, Cites M i v → (τ.terms[v]?).isSome) ∧
    ∀ w : Nat → Tree, (∀ v, Cites M i v → τ.terms[v]? = some (w v)) → τ.readDecl key (.obj kvs) = some (declOf M w i)

theorem Good.decl (G : Good M m0 F n0 τ m l) {d : Decl} (h25 : l' 25 = l 25 + 1)
    (ho : ∀ y, y < 36 → y ≠ 25 → l' y = l y) (wf : DeclWf M (l 25))
    (hd : ∀ w : Nat → Tree, (∀ v, Cites M (l 25) v → τ.terms[v]? = some (w v)) → d = declOf M w (l 25))
    (ht : ∀ v, Cites M (l 25) v → (τ.terms[v]?).isSome) :
    Good M m0 F n0 { τ with decls := τ.decls.push d } m l' := by
  have N := G.nodes.frame (m' := m) (l' := l') (fun _ _ _ => rfl)
    ⟨ho _ (by decide) (by decide), ho _ (by decide) (by decide), ho _ (by decide) (by decide)⟩
  refine ⟨⟨N.first, N.few, N.dense, N.kept, N.low, N.own, N.blank, N.ids, N.old, N.next⟩,
    by rw [ho 33 (by decide) (by decide)]; exact G.names, by rw [ho 26 (by decide) (by decide)]; exact G.levels,
    by rw [ho 26 (by decide) (by decide)]; exact G.bounds,
    by rw [ho 26 (by decide) (by decide)]; exact G.levelsOk, ?_, G.like⟩
  obtain ⟨w, h1, h2, h3⟩ := G.decls
  rw [h25]
  generalize l 25 = n at *
  have get : ∀ {v : Nat}, (τ.terms[v]?).isSome → τ.terms[v]? = some ((τ.terms[v]?).getD (Tree.bvar 0)) := fun {v} h => by
    obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp h; rw [e]; rfl
  refine ⟨fun v => (τ.terms[v]?).getD (Tree.bvar 0), ?_, fun i hi => ?_, fun i hi v hv => ?_⟩
  · rw [List.range_succ, List.map_append, Array.toList_push, h1, hd _ fun v hv => get (ht v hv)]
    congr 1
    exact List.map_congr_left fun i hi => (declOf_congr fun v hv => by rw [h3 i (List.mem_range.mp hi) v hv]; rfl).symm
  · by_cases e : i = n
    · exact e ▸ wf
    · exact h2 i (by omega)
  · by_cases e : i = n
    · subst e; exact get (ht v hv)
    · exact get (by rw [h3 i (by omega) v hv]; rfl)

theorem decl_line {key : String} {kind : Nat} {next : Exp} {ts : List Test} {ms : Fds} (hts : ts.all (·.v.ok [50, 51, 52, 53]))
    (hms : ms.ok 54 [50, 51, 52, 53])
    (hn : ∀ {m l}, Like M m → At50 M (l 50) l → Small 54 [50, 51, 52, 53] l → gdAt M (l 50) 0 = kind →
      next.eval m l = gdAt M (l 50) 1 + size M (l 50))
    (conv : ∀ {τ l kvs}, At50 M (l 50) l → gdAt M (l 50) 0 = kind → gdAt M (l 50 + 1) 1 = gdAt M (l 50) 1 + size M (l 50) →
      (∀ t ∈ ts, t.holds M l) → ms.Says M τ 54 l kvs → Spells key M τ (l 50) kvs) :
    Long M (.obj (.last key.toList (.obj ms.tm))) (declB kind next ts ms) := by
  intro Pr k m0 F n0 τ m l ws j E A hw Gd L
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, h1, rfl⟩ := h0.last_iff
  obtain ⟨kvs, rfl, E2⟩ := h1.obj_iff
  refine wp_seq (wp_need fun g0 => wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))))))))
  have g0 : l 25 < 2 ^ 29 - 2 := g0
  have gd : ∀ q k, q < 2 ^ 30 → k < 16 → rd m .gd ((q * 2 ^ 3 % 2 ^ 64 + k) % 2 ^ 64) = gdAt M q k := fun q k h1 h2 => by
    rw [Nat.mod_eq_of_lt (a := q * 2 ^ 3) (by omega), Nat.mod_eq_of_lt (by omega), L.kept .gd (by decide), gdAt]
    congr 1; omega
  have gb : ∀ q k, gdAt M q k < 2 ^ 32 := fun q k => rd_lt M .gd _
  have b1 := gb (l 25) 1; have b2 := gb (l 25) 2; have b3 := gb (l 25) 3
  generalize hl1 : R.set _ 53 _ = l1
  have v43 : l1 43 = 0 := by subst hl1; simp [R.set, c, Exp.eval]
  have v50 : l1 50 = l 25 := by subst hl1; simp [R.set, x, Exp.eval]
  have v51 : l1 51 = gdAt M (l 25) 1 := by
    subst hl1; simp only [R.set, x, c, Exp.eval, D, Val.exp, Nat.reduceEqDiff, ite_true, ite_false]; exact gd _ _ (by omega) (by decide)
  have v52 : l1 52 = gdAt M (l 25) 1 + gdAt M (l 25) 2 := by
    subst hl1; simp only [R.set, x, c, Exp.eval, D, Val.exp, Nat.reduceEqDiff, ite_true, ite_false]
    rw [gd _ _ (by omega) (by decide), gd _ _ (by omega) (by decide)]; omega
  have v53 : l1 53 = gdAt M (l 25) 1 + gdAt M (l 25) 2 + gdAt M (l 25) 3 := by
    subst hl1; simp only [R.set, x, c, Exp.eval, D, Val.exp, Nat.reduceEqDiff, ite_true, ite_false]
    rw [gd _ _ (by omega) (by decide), gd _ _ (by omega) (by decide), gd _ _ (by omega) (by decide)]; omega
  have o1 : ∀ y, y < 43 → l1 y = l y := fun y hy => by
    subst hl1; simp only [R.set]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have A50 : At50 M (l1 50) l1 := by rw [v50]; exact ⟨v50, v51, v52, v53⟩
  have sm : Small 54 [50, 51, 52, 53] l1 := ⟨by decide, by decide, fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega⟩
  refine wp_need fun g1 => wp_seq (tests_ok (rs := [50, 51, 52, 53]) L sm (by simpa [Val.ok, D] using hts) fun T => ?_)
  have tk : gdAt M (l1 50) 0 = kind := by
    have h : gdAt M (l1 50) 0 / 2 ^ 0 % 2 ^ 32 = kind := T _ (List.mem_cons_self ..)
    have := gb (l1 50) 0
    omega
  have g1 : rd m .gd ((l1 50 * 2 ^ 3 % 2 ^ 64 + 9) % 2 ^ 64) = next.eval m l1 := g1
  rw [gd _ _ (by omega) (by decide), hn L A50 sm tk] at g1
  refine wp_seq (wp_mono (Fds.chk_ok ms (rs := [50, 51, 52, 53]) (p := 0) hms (by decide) (by decide) E2 v43 A (by omega)
    (Gd.locals fun y hy => o1 y (by omega)) L sm) ?_)
  rintro _ l2 ⟨rfl, -, S, o2⟩
  obtain ⟨wf, rd2, rd1⟩ := conv A50 tk g1 (fun t ht => T t (List.mem_cons_of_mem _ ht)) S
  rw [v50] at wf rd1 rd2
  have o3 : ∀ y, y < 36 ∨ y = 40 → l2 y = l y := fun y hy => (o2 y (by omega)).trans (o1 y (by omega))
  have e25 : (Exp.add (x 25) (c 1)).eval m l2 = l 25 + 1 := by simp only [Exp.eval, x, c, o3 25 (by omega)]; omega
  refine wp_set ?_
  rw [e25]
  have get : ∀ v, Cites M (l 25) v → τ.terms[v]? = some ((τ.terms[v]?).getD (Tree.bvar 0)) := fun v hv => by
    obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp (rd2 v hv); rw [e]; rfl
  refine ⟨_, ?_, Gd.decl (d := declOf M (fun v => (τ.terms[v]?).getD (Tree.bvar 0)) (l 25)) set_same (fun y h1 h2 => (set_ne h2).trans (o3 y (.inl h1))) wf
    (fun w hw => declOf_congr fun v hv => Option.some.inj ((get v hv).symm.trans (hw v hv))) rd2, fun y hy => (set_ne (by omega)).trans (o3 y (by omega))⟩
  simp only [String.ofList_toList, State.line, rd1 _ get, Option.bind_eq_bind, Option.bind_some]

theorem get_G {r n : Nat} : (G r n).get M l = gcAt M (l r) n := rfl
theorem get_D {n : Nat} : (D n).get M l = gdAt M (l 50) n := rfl
theorem get_U {r n : Nat} : (U r n).get M l = grAt M (l r) n := rfl

theorem isKind_iff {r n : Nat} : (isKind r n).holds M l ↔ gcAt M (l r) 1 = n := by
  have : gcAt M (l r) 1 < 2 ^ 32 := rd_lt M .gc _
  simp only [Test.holds, isKind, get_G]; omega

theorem below_iff {r s : Nat} : (below r s).holds M l ↔ gcAt M (l r) 10 < 2 ^ s := by
  have : gcAt M (l r) 10 < 2 ^ 32 := rd_lt M .gc _
  simp only [Test.holds, below, get_G]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) this), Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos s; omega

theorem flag_iff' {j s b : Nat} : gcAt M j 10 / 2 ^ s % 2 ^ 1 = b → R.flag M j s = decide (b = 1) := by
  rintro rfl; rw [R.flag, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]

theorem const_ok {r : Nat} {n us t : Json} (h1 : τ.name n = some (nameOf M (gcAt M r 0)) ∧ gcAt M r 0 ≤ lastName M)
    (h2 : us.list? τ.name = some (namesOf M (gcAt M r 5)) ∧ NamesWf M (gcAt M r 5))
    (h3 : τ.term t = some (treeOf M (gcAt M r 6)) ∧ SharedTerm M (gcAt M r 6)) (hk : gcAt M r 1 = k) :
    τ.const n us t = some (constOf M r) ∧ ConstWf M r k :=
  ⟨by simp [State.const, h1.1, h2.1, h3.1, constOf], ⟨h1.2, hk, h2.2⟩, h3.2⟩

theorem plain_ok {r : Nat} {n us t : Json} (h1 : τ.name n = some (nameOf M (gcAt M r 0)) ∧ gcAt M r 0 ≤ lastName M)
    (h2 : us.list? τ.name = some (namesOf M (gcAt M r 5)) ∧ NamesWf M (gcAt M r 5)) {T : Tree}
    (h3 : τ.term t = some T) (hT : T = termAt M w (gcAt M r 6)) (hk : gcAt M r 1 = k) :
    τ.const n us t = some (plainOf M w r) ∧ HeadWf M r k :=
  ⟨by simp [State.const, h1.1, h2.1, h3, hT, plainOf], h1.2, hk, h2.2⟩

theorem plain_term {t : Json} {c : Nat} (s : (c < 2 ^ 31 → τ.term t = some (treeOf M c) ∧ SharedTerm M c) ∧
    (2 ^ 31 ≤ c → ∃ T, τ.term t = some T ∧ τ.terms[c - 2 ^ 31]? = some T)) :
    TermWf M c ∧ (∀ v, c = 2 ^ 31 + v → (τ.terms[v]?).isSome) ∧
      ∀ w : Nat → Tree, (∀ v, c = 2 ^ 31 + v → τ.terms[v]? = some (w v)) → τ.term t = some (termAt M w c) := by
  refine ⟨fun h => (s.1 h).2, ?_, fun w hw => ?_⟩
  · rintro v rfl
    obtain ⟨T, -, e⟩ := s.2 (by omega)
    rw [Nat.add_sub_cancel_left] at e; rw [e]; rfl
  · by_cases h : c < 2 ^ 31
    · rw [termAt_low h]; exact (s.1 h).1
    · obtain ⟨T, e1, e2⟩ := s.2 (by omega)
      rw [termAt_high (by omega), e1]
      exact e2.symm.trans (hw _ (by omega))

theorem rows_list {α : Type} {item : Json → Option α} {js : List Json} {n : Nat} {g : Nat → α} (hn : js.length = n)
    (h : ∀ i (h : i < js.length), item js[i] = some (g i)) : (Json.arr js).list? item = some ((List.range n).map g) := by
  subst hn
  rw [Json.list?, mapM_some_iff]
  exact List.ext_getElem (by simp) fun i h1 h2 => by simpa using h i (by simpa using h1)

theorem single (ne : gdAt M i 0 ≠ 2) (next : gdAt M (i + 1) 1 = gdAt M i 1 + size M i)
    (cw : HeadWf M (gdAt M i 1) (if gdAt M i 0 = 1 then 5 else 1)) (hl : gdAt M i 0 < 2 → SharedTerm M (gcAt M (gdAt M i 1) 6))
    (ht : 2 < gdAt M i 0 → TermWf M (gcAt M (gdAt M i 1) 6)) (hq : gdAt M i 0 = 1 → gdAt M i 5 < 4)
    (hc : gdAt M i 0 = 1 ∨ gdAt M i 0 = 4 → R.flag M (gdAt M i 1) 0 = false)
    (hp : 4 < gdAt M i 0 → R.flag M (gdAt M i 1) 1 → R.flag M (gdAt M i 1) 0)
    (hv : 4 < gdAt M i 0 → TermWf M (gdAt M i 5)) : DeclWf M i :=
  ⟨next, fun _ => cw, hl, ht, hq, hc, hp, hv, fun h => absurd h ne, fun h => absurd h ne, fun h => absurd h ne⟩

theorem one_eval (_ : Like M m) (A : At50 M (l 50) l) (_ : Small 54 [50, 51, 52, 53] l) (h : gdAt M (l 50) 0 ≠ 2) :
    one.eval m l = gdAt M (l 50) 1 + size M (l 50) := by
  have : gdAt M (l 50) 1 < 2 ^ 32 := rd_lt M .gd _
  rw [size, ite_eq_right h]; simp only [one, x, c, Exp.eval, A.j]; omega

theorem axiom_line : Long M (.obj (.last "axiom".toList (.obj axiomF.tm))) (declB 0 one [isKind 51 1] axiomF) := by
  refine decl_line (by decide) (by decide) (fun L A s h => one_eval L A s (by omega)) fun {τ l kvs} A hk nx T S => ?_
  simp only [axiomF, Fds.Says, Fd.Says, get_G, A.j] at S
  obtain ⟨_, _, rfl, rfl, us, _, rfl, s2, n, _, rfl, s3, t, rfl, s4⟩ := S
  have ck := isKind_iff.mp (T _ (List.mem_singleton_self _)); rw [A.j] at ck
  obtain ⟨c1, c2⟩ := const_ok s3 s2 s4 ck
  refine ⟨single (by omega) nx (by rw [ite_eq_right (by omega)]; exact c2.toHeadWf) (fun _ => c2.type) (by omega) (by omega) (by omega) (by omega) (by omega),
    by unfold Cites; omega, fun w _ => ?_⟩
  have e : ∀ b, Json.fields ["name", "levelParams", "type", "isUnsafe"] (.obj [("isUnsafe", .bool b),
    ("levelParams", us), ("name", n), ("type", t)]) = some [n, us, t, .bool b] := fun _ => rfl
  simp [State.readDecl, e, c1, Json.bool?, declOf, hk, R.flag]

theorem quot_line : Long M (.obj (.last "quot".toList (.obj quotF.tm))) (declB 1 one [isKind 51 5, ⟨G 51 10, 0, 1, 0⟩] quotF) := by
  refine decl_line (by decide) (by decide) (fun L A s h => one_eval L A s (by omega)) fun {τ l kvs} A hk nx T S => ?_
  simp only [quotF, Fds.Says, Fd.Says, get_G, get_D, A.j] at S
  obtain ⟨q, _, rfl, s1, us, _, rfl, s2, n, _, rfl, s3, t, rfl, s4⟩ := S
  have ck := isKind_iff.mp (T (isKind 51 5) (by simp)); rw [A.j] at ck
  have cb := T ⟨G 51 10, 0, 1, 0⟩ (by simp)
  simp only [Test.holds, get_G, A.j] at cb
  obtain ⟨c1, c2⟩ := const_ok s3 s2 s4 ck
  refine ⟨single (by omega) nx (by rw [ite_eq_left hk]; exact c2.toHeadWf) (fun _ => c2.type) (by omega) (fun _ => s1.2) (fun _ => flag_iff' cb) (by omega) (by omega),
    by unfold Cites; omega, fun w _ => ?_⟩
  have e : Json.fields ["name", "levelParams", "type", "kind"] (.obj [("kind", q), ("levelParams", us), ("name", n), ("type", t)]) =
    some [n, us, t, q] := rfl
  simp [State.readDecl, e, c1, s1.1, declOf, hk]

theorem thm_line : Long M (.obj (.last "thm".toList (.obj thmF.tm))) (declB 4 one [isKind 51 1, ⟨G 51 10, 0, 1, 0⟩] thmF) := by
  refine decl_line (by decide) (by decide) (fun L A s h => one_eval L A s (by omega)) fun {τ l kvs} A hk nx T S => ?_
  simp only [thmF, Fds.Says, Fd.Says, get_G, get_D, A.j] at S
  obtain ⟨a, _, rfl, s1, us, _, rfl, s2, n, _, rfl, s3, t, _, rfl, s4, v, rfl, T0, s5, s6⟩ := S
  have ck := isKind_iff.mp (T (isKind 51 1) (by simp)); rw [A.j] at ck
  have cb := T ⟨G 51 10, 0, 1, 0⟩ (by simp)
  simp only [Test.holds, get_G, A.j] at cb
  obtain ⟨t1, t2, t3⟩ := plain_term s4
  refine ⟨single (by omega) nx (by rw [ite_eq_right (by omega)]; exact ⟨s3.2, ck, s2.2⟩) (by omega) (fun _ => t1) (by omega) (fun _ => flag_iff' cb) (by omega) (by omega),
    ?_, fun w hw => ?_⟩
  · rintro v (⟨-, rfl⟩ | ⟨-, h⟩ | ⟨h, -⟩) <;> [rw [s6]; exact t2 v h; omega]; rfl
  have c1 := (plain_ok s3 s2 (t3 w fun v h => hw v (.inr (.inl ⟨by omega, h⟩))) rfl ck).1
  have hw := Option.some.inj ((hw _ (.inl ⟨.inr hk, rfl⟩)).symm.trans s6)
  have e : Json.fields ["name", "levelParams", "type", "value", "all"] (.obj [("all", a), ("levelParams", us), ("name", n), ("type", t),
    ("value", v)]) = some [n, us, t, v, a] := rfl
  simp [State.readDecl, e, c1, s1.1, s5, declOf, hk, hw]

theorem opaque_line : Long M (.obj (.last "opaque".toList (.obj opaqueF.tm))) (declB 3 one [isKind 51 1] opaqueF) := by
  refine decl_line (by decide) (by decide) (fun L A s h => one_eval L A s (by omega)) fun {τ l kvs} A hk nx T S => ?_
  simp only [opaqueF, Fds.Says, Fd.Says, get_G, get_D, A.j] at S
  obtain ⟨a, _, rfl, s1, _, _, rfl, rfl, us, _, rfl, s2, n, _, rfl, s3, t, _, rfl, s4, v, rfl, T0, s5, s6⟩ := S
  have ck := isKind_iff.mp (T _ (List.mem_singleton_self _)); rw [A.j] at ck
  obtain ⟨t1, t2, t3⟩ := plain_term s4
  refine ⟨single (by omega) nx (by rw [ite_eq_right (by omega)]; exact ⟨s3.2, ck, s2.2⟩) (by omega) (fun _ => t1) (by omega) (by omega) (by omega) (by omega),
    ?_, fun w hw => ?_⟩
  · rintro v (⟨-, rfl⟩ | ⟨-, h⟩ | ⟨h, -⟩) <;> [rw [s6]; exact t2 v h; omega]; rfl
  have c1 := (plain_ok s3 s2 (t3 w fun v h => hw v (.inr (.inl ⟨by omega, h⟩))) rfl ck).1
  have hw := Option.some.inj ((hw _ (.inl ⟨.inl hk, rfl⟩)).symm.trans s6)
  have e : ∀ b, Json.fields ["name", "levelParams", "type", "value", "isUnsafe", "all"] (.obj [("all", a), ("isUnsafe", .bool b),
    ("levelParams", us), ("name", n), ("type", t), ("value", v)]) = some [n, us, t, v, .bool b, a] := fun _ => rfl
  simp [State.readDecl, e, c1, s1.1, s5, Json.bool?, declOf, hk, hw, R.flag]

theorem def_line : Long M (.obj (.last "def".toList (.obj defF.tm))) (declB 5 one [isKind 51 1] defF) := by
  refine decl_line (by decide) (by decide) (fun L A s h => one_eval L A s (by omega)) fun {τ l kvs} A hk nx T S => ?_
  simp only [defF, Fds.Says, Fd.Says, get_G, get_D, A.j] at S
  obtain ⟨a, _, rfl, s1, h, _, rfl, s0, us, _, rfl, s2, n, _, rfl, s3, s, _, rfl, s7, t, _, rfl, s4, v, rfl, s5⟩ := S
  have ck := isKind_iff.mp (T _ (List.mem_singleton_self _)); rw [A.j] at ck
  obtain ⟨t1, t2, t3⟩ := plain_term s4
  obtain ⟨v1, v2, v3⟩ := plain_term s5
  refine ⟨single (by omega) nx (by rw [ite_eq_right (by omega)]; exact ⟨s3.2, ck, s2.2⟩) (by omega) (fun _ => t1) (by omega) (by omega) (fun _ => s7.2) (fun _ => v1),
    ?_, fun w hw => ?_⟩
  · rintro v (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> [omega; exact t2 v h; exact v2 v h]
  have c1 := (plain_ok s3 s2 (t3 w fun v h => hw v (.inr (.inl ⟨by omega, h⟩))) rfl ck).1
  have s5 := v3 w fun v h => hw v (.inr (.inr ⟨by omega, h⟩))
  have e : Json.fields ["name", "levelParams", "type", "value", "hints", "safety", "all"] (.obj [("all", a), ("hints", h),
    ("levelParams", us), ("name", n), ("safety", s), ("type", t), ("value", v)]) = some [n, us, t, v, h, s, a] := rfl
  simp [State.readDecl, e, c1, s1.1, s0, s7.1, s5, declOf, hk, safetyOf, safetyOfBits, R.flag]

theorem ctor_ok {r : Nat} {kvs : List (String × Json)} (hr : l 54 = r) (T : ∀ t ∈ [isKind 54 3, below 54 1], t.holds M l)
    (S : ctorF.Says M τ 56 l kvs) : τ.readCtor (.obj kvs) = some (ctorOf M r) ∧ CtorWf M r := by
  subst hr
  simp only [ctorF, Fds.Says, Fd.Says, get_G] at S
  obtain ⟨_, _, rfl, rfl, ind, _, rfl, s2, _, _, rfl, rfl, us, _, rfl, s4, n, _, rfl, s5, _, _, rfl, rfl, _, _, rfl, rfl, t, rfl, s8⟩ := S
  obtain ⟨c1, c2⟩ := const_ok s5 s4 s8 (isKind_iff.mp (T (isKind 54 3) (by simp)))
  refine ⟨?_, c2, s2.2, below_iff.mp (T (below 54 1) (by simp))⟩
  have e : ∀ a b c d, Json.fields ["name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe"]
    (.obj [("cidx", a), ("induct", ind), ("isUnsafe", b), ("levelParams", us), ("name", n), ("numFields", c), ("numParams", d), ("type", t)]) =
    some [n, us, t, ind, a, d, c, b] := fun _ _ _ _ => rfl
  simp [State.readCtor, e, c1, s2.1, Json.bool?, Json.nat?, ctorOf, R.flag]

theorem rec_ok {r : Nat} {kvs : List (String × Json)} (hr : l 54 = r) (T : ∀ t ∈ [isKind 54 4, below 54 2], t.holds M l)
    (S : recF.Says M τ 56 l kvs) : τ.readRecursor (.obj kvs) = some (recOf M r) ∧ RecWf M r := by
  subst hr
  simp only [recF, Fds.Says, Fd.Says, get_G] at S
  obtain ⟨a, _, rfl, s1, _, _, rfl, rfl, _, _, rfl, rfl, us, _, rfl, s4, n, _, rfl, s5, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl,
    _, _, rfl, rfl, _, _, rfl, ⟨js, rfl, len, Q⟩, t, rfl, s8⟩ := S
  obtain ⟨c1, c2⟩ := const_ok s5 s4 s8 (isKind_iff.mp (T (isKind 54 4) (by simp)))
  have R' : ∀ i (h : i < js.length), τ.readRule js[i] = some (ruleOf M (gcAt M (l 54) 4 + i)) ∧
      grAt M (gcAt M (l 54) 4 + i) 0 ≤ lastName M ∧ SharedTerm M (grAt M (gcAt M (l 54) 4 + i) 2) := by
    intro i hi
    obtain ⟨-, kvs, h1, S⟩ := Q i hi
    simp only [ruleF, Fds.Says, Fd.Says, get_U, set_same] at S
    obtain ⟨c, _, rfl, s1, _, _, rfl, rfl, v, rfl, s3⟩ := S
    refine ⟨?_, s1.2, s3.2⟩
    have e : ∀ a, Json.fields ["ctor", "nfields", "rhs"] (.obj [("ctor", c), ("nfields", a), ("rhs", v)]) = some [c, a, v] := fun _ => rfl
    simp [h1, State.readRule, e, s1.1, s3.1, Json.nat?, ruleOf]
  refine ⟨?_, c2, s1.2, fun i hi => (R' i (len ▸ hi)).2, below_iff.mp (T (below 54 2) (by simp))⟩
  have e : ∀ b c d e f g h, Json.fields ["name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors", "rules",
    "k", "isUnsafe"] (.obj [("all", a), ("isUnsafe", b), ("k", c), ("levelParams", us), ("name", n), ("numIndices", d), ("numMinors", e),
    ("numMotives", f), ("numParams", g), ("rules", h), ("type", t)]) = some [n, us, t, a, g, d, f, e, h, c, b] := fun _ _ _ _ _ _ _ => rfl
  simp [State.readRecursor, e, c1, s1.1, Json.bool?, Json.nat?, recOf, R.flag, rows_list len fun i h => (R' i h).1]

def typeTests (v : Bool) : List Test :=
  isKind 54 2 :: if v then [below 54 8, ⟨G 54 10, 2, 1, 1⟩] else [below 54 4, ⟨G 54 10, 2, 1, 0⟩]

theorem type_ok {v : Bool} {r : Nat} {kvs : List (String × Json)} (hr : l 54 = r) (T : ∀ t ∈ typeTests v, t.holds M l)
    (S : (if v then type320 else type310).Says M τ 56 l kvs) : τ.readIndType (.obj kvs) = some (typeOf M r) ∧ TypeWf M r := by
  subst hr
  have ck := isKind_iff.mp (T _ (List.mem_cons_self ..))
  cases v
  · have b1 := below_iff.mp (T (below 54 4) (by simp [typeTests]))
    have b2 := flag_iff' (M := M) (j := l 54) (T ⟨G 54 10, 2, 1, 0⟩ (by simp [typeTests]))
    simp only [Bool.false_eq_true, ite_false, type310, typeEnd, Fds.Says, Fd.Says, get_G] at S
    obtain ⟨a, _, rfl, s1, ct, _, rfl, s2, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, us, _, rfl, s4, n, _, rfl, s5, _, _, rfl, rfl,
      _, _, rfl, rfl, _, _, rfl, rfl, t, rfl, s8⟩ := S
    obtain ⟨c1, c2⟩ := const_ok s5 s4 s8 ck
    refine ⟨?_, c2, s1.2, s2.2, by omega, fun _ => b1⟩
    have e : ∀ b c d e f g, Json.fields (State.indKeys ++ State.flags310) (.obj [("all", a), ("ctors", ct), ("isRec", b), ("isReflexive", c),
      ("isUnsafe", d), ("levelParams", us), ("name", n), ("numIndices", e), ("numNested", f), ("numParams", g), ("type", t)]) =
      some [n, us, t, g, e, a, ct, f, b, d, c] := fun _ _ _ _ _ _ => rfl
    simp only [State.readIndType, e]
    simp [c1, s1.1, s2.1, Json.bool?, Json.nat?, typeOf, State.readFlags, b2]
    simp [R.flag]
  · have b1 := below_iff.mp (T (below 54 8) (by simp [typeTests]))
    have b2 := flag_iff' (M := M) (j := l 54) (T ⟨G 54 10, 2, 1, 1⟩ (by simp [typeTests]))
    simp only [ite_true, type320, typeEnd, Fds.Says, Fd.Says, get_G] at S
    obtain ⟨a, _, rfl, s1, ct, _, rfl, s2, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl,
      _, _, rfl, rfl, us, _, rfl, s4, n, _, rfl, s5, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, t, rfl, s8⟩ := S
    obtain ⟨c1, c2⟩ := const_ok s5 s4 s8 ck
    refine ⟨?_, c2, s1.2, s2.2, b1, fun h => by rw [b2] at h; cases h⟩
    have e1 : ∀ b c d e f g h i j k, Json.fields (State.indKeys ++ State.flags310) (.obj [("all", a), ("ctors", ct), ("hasEta", b), ("hasLargeElim", c),
      ("hasProjections", d), ("isImpredicative", e), ("isK", f), ("isRec", g), ("isUnsafe", h), ("levelParams", us), ("name", n), ("numIndices", i),
      ("numNested", j), ("numParams", k), ("type", t)]) = none := fun _ _ _ _ _ _ _ _ _ _ => rfl
    have e2 : ∀ b c d e f g h i j k, Json.fields (State.indKeys ++ State.flags320) (.obj [("all", a), ("ctors", ct), ("hasEta", b), ("hasLargeElim", c),
      ("hasProjections", d), ("isImpredicative", e), ("isK", f), ("isRec", g), ("isUnsafe", h), ("levelParams", us), ("name", n), ("numIndices", i),
      ("numNested", j), ("numParams", k), ("type", t)]) = some [n, us, t, k, i, a, ct, j, g, h, e, f, d, b, c] := fun _ _ _ _ _ _ _ _ _ _ => rfl
    simp only [State.readIndType, e1, e2]
    simp [c1, s1.1, s2.1, Json.bool?, Json.nat?, typeOf, State.readFlags, b2]
    simp [R.flag]

theorem block_line {v : Bool} : Long M (.obj (.last "inductive".toList (.obj (blockF v).tm))) (declB 2 many [] (blockF v)) := by
  refine decl_line (by decide) (by cases v <;> decide) (fun {m l} L A s h => ?_) fun {τ l kvs} A hk nx _ S => ?_
  · have b : ∀ q, gdAt M (l 50) q < 2 ^ 32 := fun q => rd_lt M .gd _
    have := b 1; have := b 2; have := b 3; have := b 4
    rw [size, ite_eq_left h]
    simp only [many, Exp.eval, x, A.r]
    rw [Val.exp_eval (rs := [50, 51, 52, 53]) (by decide) L s, get_D]; omega
  · simp only [blockF, Fds.Says, Fd.Says, get_D, Val.get, A.j, A.c, A.r] at S
    obtain ⟨_, _, rfl, ⟨cs, rfl, cl, C⟩, _, _, rfl, ⟨rs, rfl, rl, Q⟩, _, rfl, ⟨ts, rfl, tl, T⟩⟩ := S
    have C' : ∀ i (h : i < cs.length), τ.readCtor cs[i] = some (ctorOf M (gdAt M (l 50) 1 + gdAt M (l 50) 2 + i)) ∧ CtorWf M (gdAt M (l 50) 1 + gdAt M (l 50) 2 + i) := by
      intro i h
      obtain ⟨h1, kvs, h2, h3⟩ := C i h; have := ctor_ok set_same h1 h3; rwa [← h2] at this
    have R' : ∀ i (h : i < rs.length), τ.readRecursor rs[i] = some (recOf M (gdAt M (l 50) 1 + gdAt M (l 50) 2 + gdAt M (l 50) 3 + i)) ∧ RecWf M (gdAt M (l 50) 1 + gdAt M (l 50) 2 + gdAt M (l 50) 3 + i) := by
      intro i h
      obtain ⟨h1, kvs, h2, h3⟩ := Q i h; have := rec_ok set_same h1 h3; rwa [← h2] at this
    have T' : ∀ i (h : i < ts.length), τ.readIndType ts[i] = some (typeOf M (gdAt M (l 50) 1 + i)) ∧ TypeWf M (gdAt M (l 50) 1 + i) := by
      intro i h
      obtain ⟨h1, kvs, h2, h3⟩ := T i h; have := type_ok (v := v) set_same h1 h3; rwa [← h2] at this
    refine ⟨⟨nx, fun h => absurd hk h, by omega, by omega, by omega, by omega, by omega, by omega, fun _ i h => (T' i (tl ▸ h)).2, fun _ i h => (C' i (cl ▸ h)).2,
      fun _ i h => (R' i (rl ▸ h)).2⟩, by unfold Cites; omega, fun w _ => ?_⟩
    have e : ∀ a b c, Json.fields ["types", "ctors", "recs"] (.obj [("ctors", a), ("recs", b), ("types", c)]) = some [c, a, b] :=
      fun _ _ _ => rfl
    simp [State.readDecl, e, rows_list cl fun i h => (C' i h).1, rows_list rl fun i h => (R' i h).1, rows_list tl fun i h => (T' i h).1, declOf, hk]
    exact ⟨rfl, rfl, rfl⟩

def declLine (key : String) (ms : Fds) (s : Stmt) : Stmt := lineOf Tm.fn? (.obj (.last key.toList (.obj ms.tm))) s

/-- Cell 147 of `gl` is the format of the blocks; a wrong value is refused. -/
def declLines : Stmt :=
  .ite (starts "{\"thm") (declLine "thm" thmF (declB 4 one [isKind 51 1, ⟨G 51 10, 0, 1, 0⟩] thmF))
  (.ite (starts "{\"def") (declLine "def" defF (declB 5 one [isKind 51 1] defF)) leave)

theorem declLines_ok : Line M m0 declLines := by
  refine .ite (thm_line.line ?_ ?_) (.ite (def_line.line ?_ ?_) .leave) <;> decide

def lineShapes : List (String × Tm × Stmt) :=
  [("app", appT, pair 0 2 1 0 (.eq P P)), ("forallE", piT, pair 2 4 3 1 (known 2)), ("lam", lamT, pair 1 0 4 2 (known 3)),
   ("letE", letT, letB), ("proj", projT, projB), ("sort", sortT, sortB), ("strVal", strT', strB .dg (c 2) (out 1)), ("natVal", natT, natB),
   ("byteArrayVal", bytesT', bytesB .dg 0 (c 2) (out 1)), ("const", constT, constB), ("bvar", bvarT, bvarB), ("str", strNameT', strNameB .dg (c 3) (out 2)),
   ("num", numNameT, numNameB), ("succ", succT, succB), ("param", paramT, paramB), ("max", twoT "max", twoB 2),
   ("imax", twoT "imax", twoB 3),
   ("thm", .obj (.last "thm".toList (.obj thmF.tm)), declB 4 one [isKind 51 1, ⟨G 51 10, 0, 1, 0⟩] thmF),
   ("def", .obj (.last "def".toList (.obj defF.tm)), declB 5 one [isKind 51 1] defF),
   ("opaque", .obj (.last "opaque".toList (.obj opaqueF.tm)), declB 3 one [isKind 51 1] opaqueF),
   ("axiom", .obj (.last "axiom".toList (.obj axiomF.tm)), declB 0 one [isKind 51 1] axiomF),
   ("quot", .obj (.last "quot".toList (.obj quotF.tm)), declB 1 one [isKind 51 5, ⟨G 51 10, 0, 1, 0⟩] quotF)]

def freeBlock (v : Bool) : Stmt :=
  lineWith gap Tm.fn? (.any (.last "inductive".toList (.any (blockF v).tm.free))) (declB 2 many [] (blockF v))

def freeLine : Stmt := anyLine (.ite (.eq (.load .gl (c 147)) (c 320)) (freeBlock true) (freeBlock false)) lineShapes

theorem freeLine_ok : Line M m0 freeLine := by
  have h : ∀ x ∈ lineShapes, Line M m0 (lineWith gap Tm.fn? x.2.1.free x.2.2) := by
    simp only [lineShapes, List.forall_mem_cons]
    refine ⟨app_body.free ?_ ?_ ?_, pi_body.free ?_ ?_ ?_, lam_body.free ?_ ?_ ?_, let_body.free ?_ ?_ ?_,
      proj_body.free ?_ ?_ ?_, sort_body.free ?_ ?_ ?_, str_body'.free ?_ ?_ ?_, nat_body.free ?_ ?_ ?_,
      bytes_body'.free ?_ ?_ ?_, const_body.free ?_ ?_ ?_, bvar_body.free ?_ ?_ ?_, strName_body'.free ?_ ?_ ?_,
      numName_body.free ?_ ?_ ?_, succ_body.free ?_ ?_ ?_, param_body.free ?_ ?_ ?_,
      Body.free (two_body (.inl ⟨rfl, rfl⟩)) ?_ ?_ ?_, Body.free (two_body (.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_,
      thm_line.free ?_ ?_ ?_, def_line.free ?_ ?_ ?_, opaque_line.free ?_ ?_ ?_, axiom_line.free ?_ ?_ ?_,
      quot_line.free ?_ ?_ ?_, by simp⟩ <;> decide
  have b : ∀ v, Line M m0 (freeBlock v) := fun v =>
    block_line.free (by cases v <;> decide) (by cases v <;> decide) (by cases v <;> decide)
  exact anyLine_ok (.ite (b _) (b _)) h

def readRun : Stmt := runLines (oneLine declLines) freeLine

end Soulgem.Reader
