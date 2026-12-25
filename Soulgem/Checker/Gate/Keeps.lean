module

public import Soulgem.Checker.Gate.Exact

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### The program

112 is the declaration, 113 their number, 114 the declaration of `Eq`, and 116 to 118 are not zero if the file has the
first, second and third standard axiom. 119 is the first constant, 120 its first level parameter and 121 its name. 122
is 1 if the declaration is stated as Lean does. Array 129 claims it of a declaration, for other tests. -/

def anyOf {α : Type} (p : α → Cnd) (l : List α) : Cnd := l.foldr (fun a c => .or (p a) c) (is (.lit 0) 1)
def allOf {α : Type} (p : α → Cnd) (l : List α) : Cnd := l.foldr (fun a c => .and (p a) c) (is (.lit 0) 0)

def axiomNeeds : List (Name × Nat × List Name) :=
  [(`propext, 116, [`propext, `Iff, `Eq]), (`Classical.choice, 117, [`Classical.choice, `Nonempty]),
    (`Quot.sound, 118, [`Quot.sound, `Quot, `Quot.mk, `Eq])]

def recordOf (s : File.Stated) (v : Version) : Option Decl :=
  match s with
  | .type (c :: _) => if same c.name `False then some (block (falseRaw v)) else if same c.name `Nat then some (block (natRaw v))
    else if same c.name `Eq then some (block (eqRaw v)) else if same c.name `Iff then some (block (iffRaw v))
    else if same c.name `Nonempty then some (block (nonemptyRaw v)) else none
  | .axiom c => if same c.name `propext then some (.axiom ⟨`propext, [], propextRaw⟩ false)
    else if same c.name `Classical.choice then some (.axiom ⟨`Classical.choice, [`u], choiceRaw⟩ false)
    else if same c.name `Quot.sound ∧ legacySort c.type = v.legacy then
      some (.axiom ⟨`Quot.sound, [`u], quotSoundRaw v⟩ false) else none
  | _ => none
where
  block (b : RawBlock) : Decl := .inductive b.types b.ctors b.recs
  legacySort : Tree → Bool
    | .pi _ b => legacySort b
    | .app f _ => legacySort f
    | .const _ [.param _] => true
    | _ => false

def firstName (s : File.Stated) : Name := ((constsS s).head?.map (·.name)).getD .anonymous

def isQuot : File.Stated → Bool | .quot _ => true | _ => false

def statedOk (s : File.Stated) : Stmt :=
  .ite (isName (firstName s) (v 121)) (test (v 112) (isStated isFirst s) ;; .ite (is (v 130) 1)
    (test (v 112) (restOf (recordOf s)) ;; RO.need (is (v 130) 1) ;; .set 122 (.lit 1)) .skip) .skip

def quotOk (c : Name) : Stmt :=
  .ite (isName c (v 121)) (test (v 112) (quotT c) ;; RO.need (is (v 130) 1) ;; .set 123 (.lit 1) ;;
    (if same c `Quot || same c `Quot.mk then .set 122 (.lit 1) else .skip)) .skip

def eqOk : Cnd :=
  .and (.lt (v 114) (v 113)) (.and (.not (is (.peek 129 (v 114)) 0)) (isName `Eq (.peek 66 (.peek 94 (v 114)))))

def axiomOk : Cnd :=
  .or (.not (is (.peek 93 (v 112)) 0)) (.or (is (.peek 70 (v 119)) 0) (.and
    (allOf (fun x => .or (.not (isName x.1 (v 121))) (.not (is (v x.2.1) 0))) axiomNeeds)
    (.or (.not (anyOf (fun x => isName x.1 (v 121)) axiomNeeds)) (is (v 122) 1))))

def declOk : Stmt :=
  .set 119 (.peek 94 (v 112)) ;; .set 120 (.peek 73 (.peek 87 (v 119))) ;; .set 121 (.peek 66 (v 119)) ;;
  .set 122 (.lit 0) ;; .set 123 (.lit 0) ;;
  .ite (is (.peek 93 (v 112)) 1) (each quotNames quotOk ;; RO.need (.and (is (v 123) 1) eqOk))
    (each (ownStated.filter (!isQuot ·)) statedOk) ;;
  RO.need (.and axiomOk (.or (is (.peek 129 (v 112)) 0) (is (v 122) 1)))

def decls : Stmt := forAll 112 (v 113) declOk

theorem anyOf_holds {α : Type} {m : Mem} {z : Scr} {l : Loc} {p : α → Cnd} {as : List α} :
    (anyOf p as).holds m z l ↔ ∃ a ∈ as, (p a).holds m z l := by
  induction as with
  | nil => simp [anyOf, is, Cnd.holds, Exp.eval]
  | cons a as ih =>
    simp only [anyOf] at ih
    simp only [anyOf, List.foldr, Cnd.holds, ih, List.mem_cons, exists_eq_or_imp]

theorem allOf_holds {α : Type} {m : Mem} {z : Scr} {l : Loc} {p : α → Cnd} {as : List α} :
    (allOf p as).holds m z l ↔ ∀ a ∈ as, (p a).holds m z l := by
  induction as with
  | nil => simp [allOf, is, Cnd.holds]
  | cons a as ih =>
    simp only [allOf] at ih
    simp only [allOf, List.foldr, Cnd.holds, ih, List.mem_cons, forall_eq_or_imp]

section
variable {f : File} {Φ : Table}

theorem block_of_decl (hP : f.IsTable Φ) {t : IndType} {cs : List Ctor} {rs : List Recursor}
    (hd : .inductive [t] cs rs ∈ f.decls) (hs : (Decl.inductive [t] cs rs).infos.all (·.1))
    (ha : t.all = [t.name]) (hc : t.ctors = cs.map (·.name))
    (hr : recNames t.all t.nnested = rs.map (·.name)) :
    Φ.decl t.name = some (.block ⟨[t], cs, rs⟩) := by
  have safe {i : Info} (h : ∃ s, (s, i) ∈ (Decl.inductive [t] cs rs).infos) : f.look i.name = some i := by
    obtain ⟨s, h⟩ := h
    have h' : s = true := by simpa using List.all_eq_true.mp hs _ h
    exact hP.look_of_mem (File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hd, h' ▸ h⟩))
  have ht : f.look t.name = some (.type t) := safe (i := .type t) ⟨_, by simp [Decl.infos]; rfl⟩
  have hcs : ∀ c ∈ cs, f.look c.name = some (.ctor c) := fun c h =>
    safe (i := .ctor c) ⟨!c.isUnsafe, by simp [Decl.infos, h]⟩
  have hrs : ∀ r ∈ rs, f.look r.name = some (.recursor r) := fun r h =>
    safe (i := .recursor r) ⟨!r.isUnsafe, by simp [Decl.infos, h]⟩
  have mapM_name {α : Type} {nm : α → Name} {pick : Info → Option α} {as : List α}
      (h : ∀ a ∈ as, (f.look (nm a)).bind pick = some a) :
      (as.map nm).mapM (fun c => (f.look c).bind pick) = some as := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp [List.mapM_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]
  have filter_name {as : List Recursor} (h : ∀ a ∈ as, f.look a.name = some (.recursor a)) :
      (as.map (·.name)).filterMap (fun c => (f.look c).bind Info.recursor?) = as := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp [h a (.head _), Info.recursor?, ih fun b hb => h b (.tail _ hb)]
  refine hP.decl_iff.mpr (hP.mem_lines.mpr (.inl ⟨.type t, (hP.of_look ht).1, [(t.name, _)], ?_, .head _⟩))
  have hb : blockOf f.look t = some ⟨[t], cs, rs⟩ := by
    have h1 := mapM_name (nm := fun c : Ctor => c.name) (pick := Info.ctor?) (as := cs)
      fun c h => by rw [hcs c h]; rfl
    simp only [blockOf, hr, filter_name hrs]
    simp [ha, ht, Info.type?, hc, h1]
  simp [Info.lines, ha, hb]

theorem keeps_of_exact (hP : f.IsTable Φ) {d : Decl} (hd : d ∈ f.decls) (h : d ∈ ownDecls Φ.version) :
    Φ.keeps d := by
  have ax {c : Const} (hd : .axiom c false ∈ f.decls) : Φ.decl c.name = some (.axiom c.params c.type) :=
    (hP.plain (File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hd, .head _⟩))).1
  have done {q : Name} {r : RawDecl} (h : Φ.decl q = some r) (hf : Φ.fixed q = some r)
      (hn : ∀ x ∈ d.consts, x.name ∈ r.declares q) : Φ.keeps d := fun x hx => by
    rw [Φ.home_of_declares h (hn x hx), h, hf]
  simp only [ownDecls, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done (ax hd) (by simp [Table.fixed, fixedRecord]) (by simp [Decl.consts, RawDecl.declares])
  · exact done (ax hd) (by simp [Table.fixed, fixedRecord]) (by simp [Decl.consts, RawDecl.declares])
  · exact done (ax hd) (by simp [Table.fixed, fixedRecord]) (by simp [Decl.consts, RawDecl.declares])
  all_goals
    exact done (block_of_decl hP hd rfl rfl rfl rfl) (by simp [Table.fixed, fixedRecord]; rfl)
      (by simp [Decl.consts, RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw, iffRaw,
        nonemptyRaw, natRaw, falseRaw])

theorem keeps_quot (hP : f.IsTable Φ) (hq : ∀ q ∈ f.quots, q.1.name ∈ quotNames) {c : Const} {k : QuotKind}
    (hd : .quot c k ∈ f.decls) : Φ.keeps (.quot c k) := by
  have h : (c, k) ∈ f.quots := List.mem_filterMap.mpr
    ⟨.quot c k, File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hd, .head _⟩), rfl⟩
  have hl : Φ.decl `Quot = some .quot :=
    hP.decl_iff.mpr (hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem h, rfl⟩))
  intro x hx
  simp only [Decl.consts, List.mem_singleton] at hx
  subst hx
  rw [Φ.home_of_declares hl (hq _ h), hl]
  simp [Table.fixed, fixedRecord]

theorem recordOf_spec {s : File.Stated} (hs : s ∈ ownStated) {v : Version} {d : Decl} (h : recordOf s v = some d) :
    d ∈ ownDecls v ∧ plainD d ∧ (∀ u, paramOf (some d) = some u → own u) ∧
      ∀ p, (∀ u, paramOf (some d) = some u → p = u) → File.stated d = some (renS (fun _ => p) s) := by
  have own' : ∀ v, ∀ d ∈ ownDecls v, plainD d ∧ ∀ u ∈ (paramOf (some d)).toList, own u := by
    intro v; cases v <;> decide +kernel
  have key : d ∈ ownDecls v ∧ ∀ p, (∀ u, paramOf (some d) = some u → p = u) → File.stated d = some (renS (fun _ => p) s) := by
    simp only [ownStated, File.usual, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases v <;>
      first
      | (cases h; done)
      | (cases h
         refine ⟨by simp [ownDecls, recordOf.block], fun p hp => ?_⟩
         first
         | rfl
         | (obtain rfl := hp _ rfl; rfl))
  have := own' v d key.1
  exact ⟨key.1, this.1, fun u hu => this.2 u (by simp [hu]), key.2⟩

structure DeclGood (z : Scr) (l : Loc) (n : Nat) (N : Nat → Name) (v : Version) (i : Word) (d : Decl) : Prop where
  quot : ∀ c k, d = .quot c k → fixedQuot v (c, k) ∧ l 114 < l 113 ∧ z 129 (l 114) ≠ 0 ∧
    ((z 66 (z 94 (l 114))).toNat ≤ n → N (z 66 (z 94 (l 114))).toNat = `Eq)
  exact : d.usual → (∃ c k, d = .quot c k) ∨ d ∈ ownDecls v
  «axiom» : ∀ c, d = .axiom c false → ∀ x ∈ axiomNeeds, c.name = x.1 → d.usual ∧ l x.2.1 ≠ 0
  flag : z 129 i ≠ 0 → d.usual

variable {m : Mem} {z : Scr} {l : Loc} {n : Nat} {N : Nat → Name}

theorem updL_ne {x y : Nat} {w : Word} (h : y ≠ x) : updL l x w y = l y := if_neg h

theorem firstName_ren {ρ : Name → Name} {s : File.Stated} : firstName (renS ρ s) = firstName s := by
  rcases s with cs | c | c
  · cases cs <;> rfl
  all_goals rfl

theorem firstName_at {i : Word} {d : Decl} (h : StatedAt m z n N i d) {s : File.Stated} (hd : File.stated d = some s)
    (hs : constsS s ≠ []) : (z 66 (z 94 i)).toNat ≤ n ∧ N (z 66 (z 94 i)).toNat = firstName s := by
  cases d <;> simp only [StatedAt] at h <;> simp only [File.stated, reduceCtorEq, Option.some.injEq] at hd <;>
    subst hd
  case «inductive» ts cs rs =>
    obtain ⟨-, -, -, -, h⟩ := h
    revert h hs
    simp only [firstName, constsS]
    generalize ts.map (·.toConst) ++ cs.map (·.toConst) = cs
    intro hs h
    cases h with
    | nil => exact absurd rfl hs
    | cons h _ => exact ⟨h.name.1, h.name.2.symm⟩
  all_goals exact ⟨h.2.name.1, h.2.name.2.symm⟩

theorem usual_quot {v : Version} {c : Const} {k : QuotKind} (h : fixedQuot v (c, k)) (hc : c.name = `Quot ∨ c.name = `Quot.mk) :
    (Decl.quot c k).usual := by
  obtain ⟨n', ps, t⟩ := c
  have h := h.1
  simp only at h hc
  refine (Decl.usual_iff' _).mpr ⟨`u, ?_⟩
  rcases hc with rfl | rfl <;>
    simp only [quotType, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq, Lean.Name.str.injEq, String.reduceEq,
      reduceCtorEq, and_false, and_true] at h <;> obtain ⟨rfl, rfl⟩ := h <;> cases v <;>
    simp [File.stated, ownStated, File.usual, renS, renC, renT, renL, Version.quotSort, Version.legacy]

section
variable (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
  (hi : ∀ a b : Word, a.toNat ≤ n → b.toNat ≤ n → N a.toNat = N b.toNat → a = b)
  {v' : Version} (hv : (z 119 3).toNat = code v')
include hC h73 hi hv

def During (l0 : Loc) (v' : Version) (d : Decl) (l : Loc) : Prop :=
  (∀ x < 130, x ≠ 122 → x ≠ 123 → l x = l0 x) ∧ (l 122 = 1 → d.usual) ∧
    (l 123 = 1 → ∀ c k, d = .quot c k → fixedQuot v' (c, k))

theorem statedOk_ok {l0 : Loc} {i : Word} {d : Decl} (h12 : l0 112 = i) (h20 : l0 120 = z 73 (z 87 (z 94 i)))
    (h21 : l0 121 = z 66 (z 94 i)) (h1 : StatedAt m z n N i d) (h2 : DeclAt m z n N i d) {s : File.Stated}
    (hs : s ∈ ownStated) (hl : During l0 v' d l) :
    (statedOk s).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ During l0 v' d l' ∧
      (File.stated d = some (renS (fun _ => N (l0 120).toNat) s) → d ∈ ownDecls v')) m z l := by
  have o : ∀ s ∈ ownStated, own (firstName s) ∧ constsS s ≠ [] := by
    have : ∀ s ∈ ownStated, own (firstName s) ∧ (constsS s).isEmpty = false := by decide +kernel
    exact fun s hs => ⟨(this s hs).1, fun e => by have := (this s hs).2; simp [e] at this⟩
  have ⟨o1, o2⟩ := o s hs
  have low (x : Nat) (hx : x < 130) (h : x ≠ 122) (h' : x ≠ 123) := hl.1 x hx h h'
  have nc : ∀ ρ, constsS (renS ρ s) ≠ [] := fun ρ e => by
    cases s <;> simp_all [constsS, renS]
  have le0 : (l0 120).toNat ≤ n := h20 ▸ h73 _
  have skip (h' : File.stated d ≠ some (renS (fun _ => N (l0 120).toNat) s)) : Stmt.skip.wp T (fun m' z' l' =>
      m' = m ∧ z' = z ∧ During l0 v' d l' ∧
        (File.stated d = some (renS (fun _ => N (l0 120).toNat) s) → d ∈ ownDecls v')) m z l :=
    wp_skip.mpr ⟨rfl, rfl, hl, fun h => absurd h h'⟩
  rw [statedOk, wp_ite]
  refine ⟨fun _ => ?_, fun hn => skip fun h => ?_⟩
  · rw [wp_seq]
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, k1, k2⟩ => ?_) test_ok
    subst e1 e2
    have e112 : (v 112).eval m1 z1 (updL l 130 1) = i := by simp [v, Exp.eval, updL, low, h12]
    have e120 (x : Loc) (hx : x = seen l 0) : (x 120) = l0 120 := by subst hx; simp [seen, low]
    rw [e112] at k2
    have hf := isFirst_holds (l := seen l 0) hC h73 hi (by rw [e120 _ rfl]; exact le0) hs h1
    rw [hf, e120 _ rfl] at k2
    have dur1 : During l0 v' d l1 := ⟨fun x hx a b => (k1 x hx).trans (low x hx a b), by rw [k1 122 (by omega)]; exact hl.2.1,
      by rw [k1 123 (by omega)]; exact hl.2.2⟩
    simp only [wp_ite, wp_seq, wp_set, wp_test, is, Cnd.holds, v, Exp.eval]
    refine ⟨fun h130 => ?_, fun h130 => ⟨rfl, rfl, dur1, fun h => absurd (k2.mpr h) h130⟩⟩
    have st := k2.mp h130
    refine wp_mono (fun m2 z2 l2 ⟨e1, e2, k3, k4⟩ => ?_) test_ok
    subst e1 e2
    rw [wp_test, wp_set]
    simp only [Cnd.holds, Exp.eval]
    intro h130'
    have e112' : (Exp.var 112).eval m2 z2 (updL l1 130 1) = i := by simp [Exp.eval, updL, dur1.1, h12]
    rw [e112'] at k4
    have rest := k4.mp h130'
    have us := usual_of_stated hs st
    refine ⟨by trivial, by trivial, ⟨fun x hx a b => ?_, fun _ => us, ?_⟩, fun _ => ?_⟩
    · exact (updL_ne a).trans ((k3 x hx).trans (dur1.1 x hx a b))
    · exact fun h => dur1.2.2 (((updL_ne (by omega)).trans (k3 123 (by omega))).symm.trans h)
    · cases hr : recordOf s v' with
      | none =>
        simp only [restOf, and_holds, byFormat_holds hv, hr, kindOf, kindT, Tst.holds] at rest
        exact rest.1.elim
      | some r =>
        obtain ⟨r1, r2, r3, r4⟩ := recordOf_spec hs hr
        have ep : (seen l1 0) 120 = l0 120 := by simp [seen, dur1.1]
        have hp : ∀ u, paramOf (some r) = some u → N (l0 120).toNat = u := fun u hu => by
          rw [← ep]
          exact rest_param hC hv (by rw [hr]; exact hu) (r3 u hu) (by rw [ep]; exact le0) rest
        rw [rest_eq hC h73 hv hr r2 h2 (st.trans (r4 _ hp).symm) rest]
        exact r1
  · obtain ⟨f1, f2⟩ := firstName_at h1 h (nc _)
    rw [firstName_ren] at f2
    have e : (v 121).eval m z l = z 66 (z 94 i) := by simp [v, Exp.eval, low, h21]
    exact hn ((isName_holds hC o1 (by rw [e]; exact f1)).mpr (by rw [e]; exact f2))

theorem quotOk_ok {l0 : Loc} {i : Word} {d : Decl} (h12 : l0 112 = i) (h2 : DeclAt m z n N i d) {c : Name}
    (hc : c ∈ quotNames) (hl : During l0 v' d l) (hq : ∃ c k, d = .quot c k) :
    (quotOk c).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ During l0 v' d l' ∧ True) m z l := by
  obtain ⟨c', k, rfl⟩ := hq
  rw [quotOk, wp_ite, wp_skip]
  refine ⟨fun _ => ?_, fun _ => ⟨rfl, rfl, hl, trivial⟩⟩
  simp only [wp_seq]
  refine wp_mono (fun m1 z1 l1 ⟨e1, e2, k1, k2⟩ => ?_) test_ok
  subst e1 e2
  have e112 : (v 112).eval m1 z1 (updL l 130 1) = i := by simp [v, Exp.eval, updL, hl.1, h12]
  rw [e112] at k2
  simp only [wp_set, wp_test, is, Cnd.holds, v, Exp.eval]
  intro h130
  obtain ⟨q1, q2⟩ := quot_eq hC h73 hv hc h2 (k2.mp h130)
  have dur : During l0 v' (.quot c' k) (updL l1 123 1) :=
    ⟨fun x hx a b => by simp only [updL, if_neg b]; exact (k1 x hx).trans (hl.1 x hx a b),
      by simp only [updL, Nat.reduceEqDiff, ite_false]; rw [k1 122 (by omega)]; exact hl.2.1,
      fun _ _ _ e => by cases e; exact q1⟩
  split
  · next hs =>
    refine wp_set.mpr ⟨rfl, rfl, ⟨fun x hx a b => ?_, fun _ => ?_, ?_⟩, trivial⟩
    · simp only [updL, if_neg a, if_neg b]; exact dur.1 x hx a b |>.symm ▸ by simp [updL, b]
    · refine usual_quot q1 ?_
      rw [q2]
      rcases Bool.or_eq_true _ _ ▸ hs with h | h
      · exact .inl (eq_of_same h)
      · exact .inr (eq_of_same h)
    · exact fun _ _ _ e => by cases e; exact q1
  · exact wp_skip.mpr ⟨rfl, rfl, dur, trivial⟩

theorem declOk_ok {d : Decl} (h1 : StatedAt m z n N (l 112) d) (h2 : DeclAt m z n N (l 112) d) :
    declOk.wp T (fun m' z' l' => m' = m ∧ z' = z ∧ (∀ x < 119, l' x = l x) ∧ DeclGood z l n N v' (l 112) d) m z l := by
  simp only [declOk, wp_seq, wp_set]
  generalize hL : updL (updL (updL (updL (updL l 119 _) 120 _) 121 _) 122 _) 123 _ = L
  have low : ∀ x < 119, L x = l x := fun x hx => by
    subst hL
    simp only [updL]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e12 : L 112 = l 112 := low 112 (by omega)
  have e19 : L 119 = z 94 (l 112) := by subst hL; simp [updL, v, Exp.eval]
  have e20 : L 120 = z 73 (z 87 (z 94 (l 112))) := by subst hL; simp [updL, v, Exp.eval]
  have e21 : L 121 = z 66 (z 94 (l 112)) := by subst hL; simp [updL, v, Exp.eval]
  have e22 : L 122 = 0 ∧ L 123 = 0 := by subst hL; simp [updL, Exp.eval]
  have start : During L v' d L := ⟨fun _ _ _ _ => rfl, by rw [e22.1]; exact fun h => absurd h (by decide),
    by rw [e22.2]; exact fun h => absurd h (by decide)⟩
  have finish {l1 : Loc} (dur : During L v' d l1) (hq : ∀ c k, d = .quot c k → fixedQuot v' (c, k) ∧ l 114 < l 113 ∧
      z 129 (l 114) ≠ 0 ∧ ((z 66 (z 94 (l 114))).toNat ≤ n → N (z 66 (z 94 (l 114))).toNat = `Eq))
      (he : d.usual → (∃ c k, d = .quot c k) ∨ d ∈ ownDecls v') :
      (RO.need (.and axiomOk (.or (is (.peek 129 (v 112)) 0) (is (v 122) 1)))).wp T
        (fun m' z' l' => m' = m ∧ z' = z ∧ (∀ x < 119, l' x = l x) ∧ DeclGood z l n N v' (l 112) d) m z l1 := by
    have at' (x : Nat) (hx : x < 119) : l1 x = l x := (dur.1 x (by omega) (by omega) (by omega)).trans (low x hx)
    rw [wp_test]
    simp only [axiomOk, Cnd.holds, allOf_holds, anyOf_holds, is, Exp.eval, v, at' 112 (by omega), dur.1 119 (by omega) (by omega) (by omega), e19]
    refine fun ⟨a1, a2⟩ => ⟨by trivial, by trivial, at', hq, he, fun c hc x hx hn => ?_, fun h => dur.2.1 (a2.resolve_left h)⟩
    subst hc
    have o : ∀ x ∈ axiomNeeds, own x.1 ∧ x.2.1 < 119 := by decide +kernel
    have ⟨b1, b2⟩ := (a1.resolve_left fun h => h h2.1).resolve_left fun h => absurd (h2.2.2.mpr h) (by simp)
    have en : l1 121 = z 66 (z 94 (l 112)) := (dur.1 121 (by omega) (by omega) (by omega)).trans e21
    have hx' : (isName x.1 (.var 121)).holds m z l1 := (isName_holds hC (o x hx).1 (by
      simp only [Exp.eval, en]; exact h2.2.1.name.1)).mpr (by simp only [Exp.eval, en]; exact h2.2.1.name.2.symm.trans hn)
    refine ⟨dur.2.1 (b2.resolve_left fun h => h ⟨x, hx, hx'⟩), ?_⟩
    rw [← at' _ (o x hx).2]
    exact (b1 x hx).resolve_left fun h => h hx'
  rw [wp_ite]
  constructor
  · intro hk
    have hk : z 93 (l 112) = 1 := by simpa [is, Cnd.holds, Exp.eval, v, e12] using hk
    have hq : ∃ c k, d = .quot c k := by
      cases d <;> simp only [DeclAt, hk] at h2 <;> first
        | exact ⟨_, _, rfl⟩
        | exact absurd h2.1 (by decide)
        | exact absurd h2 (by decide)
    simp only [wp_seq]
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, dur, _⟩ => ?_) (wp_each (During L v' d) (fun _ => True)
      (fun c hc l1 h => quotOk_ok hC h73 hi hv e12 h2 hc h hq) start)
    subst e1 e2
    have at' (x : Nat) (hx : x < 119) : l1 x = l x := (dur.1 x (by omega) (by omega) (by omega)).trans (low x hx)
    rw [wp_test]
    simp only [eqOk, Cnd.holds, is, Exp.eval, v, at' 114 (by omega), at' 113 (by omega)]
    refine fun ⟨a1, a2, a3, a4⟩ => finish dur (fun c k e => ⟨dur.2.2 a1 c k e, a2, a3, fun hn => ?_⟩) fun _ => .inl hq
    have := (isName_holds (m := m1) (l := l1) hC (c := `Eq) (by decide) (e := .peek 66 (.peek 94 (.var 114)))
      (by simpa only [Exp.eval, at' 114 (by omega)] using hn)).mp a4
    simpa only [Exp.eval, at' 114 (by omega)] using this
  · intro hk
    have hk : z 93 (l 112) ≠ 1 := by simpa [is, Cnd.holds, Exp.eval, v, e12] using hk
    have hq : ∀ c k, d ≠ .quot c k := fun c k e => by subst e; exact hk h2.1
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, dur, ha⟩ => ?_) (wp_each (During L v' d)
      (fun s => File.stated d = some (renS (fun _ => N (L 120).toNat) s) → d ∈ ownDecls v')
      (fun s hs l1 h => statedOk_ok hC h73 hi hv e12 e20 e21 h1 h2 (List.mem_filter.mp hs).1 h) start)
    subst e1 e2
    refine finish dur (fun c k e => absurd e (hq c k)) fun hu => .inr ?_
    obtain ⟨s, hs, h⟩ := stated_of_usual h1 hu
    refine ha s (List.mem_filter.mpr ⟨hs, ?_⟩) (by rw [e20]; exact h)
    cases s with
    | quot c => cases d <;> simp [File.stated, renS] at h; exact absurd rfl (hq _ _)
    | _ => rfl

end

end

end Soulgem.GateW
