module

public import Soulgem.Checker.Gate.Keeps
public import Soulgem.Checker.Gate.Owners

@[expose] public section

namespace Soulgem.GateW

open RO

def constOk (j : Exp) : Cnd :=
  .or (.not (is (.peek 104 j) 2)) (.or (.and (is (.peek 119 (.lit 3)) 310) (.eq (.and (.peek 91 j) (.lit 4)) (.lit 0)))
    (.and (is (.peek 119 (.lit 3)) 320) (.eq (.and (.peek 91 j) (.lit 4)) (.lit 4))))

def quotName (j : Exp) : Cnd :=
  .and (.or (.not (is (.peek 104 j) 5)) (.not (is (RO.Exp.var 115) 0)))
    (.or (is (RO.Exp.var 115) 0) (.or (is (.peek 104 j) 5)
      (.not (anyOf (fun c => isName c (.peek 66 j)) quotNames))))

def quotes : Stmt := forAll 112 (RO.Exp.var 107) (RO.need (quotName (RO.Exp.var 112)))

def rest : Stmt := decls ;; forAll 112 (RO.Exp.var 107) (RO.need (constOk (RO.Exp.var 112)))

theorem version_of_bits {t : IndType} {w : Word} (h : w.toNat = bits t.bools) :
    t.flags.version = if w &&& 4 = 0 then .v310 else .v320 := by
  have h : w = .ofNat 32 (bits t.bools) := by rw [← h]; simp
  subst h
  unfold IndType.bools
  cases t.flags with
  | v310 r => cases t.isRec <;> cases t.isUnsafe <;> cases r <;> rfl
  | v320 i k p e l =>
    cases t.isRec <;> cases t.isUnsafe <;> cases i <;> cases k <;> cases p <;> cases e <;> cases l <;> rfl

section
variable {f : File} {Φ : Table} {m : Mem} {z : Scr} {l : Loc} {n : Nat} {N : Nat → Name}
  {spell : String → List Nat}

structure Read (m : Mem) (z : Scr) (n nc nd : Nat) (N : Nat → Name)
    (I : Nat → Bool × Info) (f : File) : Prop where
  consts : Consts z n nc N I
  decls : Decls z nd nc I f.decls
  infos : f.infos = (List.range nc).map I
  at' : ∀ i : Word, ∀ h : i.toNat < f.decls.length,
    StatedAt m z n N i f.decls[i.toNat] ∧ DeclAt m z n N i f.decls[i.toNat]
  type : ∀ j : Word, j.toNat < nc → ∀ t, (I j.toNat).2 = .type t → TypeAt m z n N j t
  ctor : ∀ j : Word, j.toNat < nc → ∀ t, (I j.toNat).2 = .ctor t → CtorAt m z n N j t
  recr : ∀ j : Word, j.toNat < nc → ∀ t, (I j.toNat).2 = .recursor t → RecAt m z n N j t

theorem quotes_ok (hC : Coded z n N) {I : Nat → Bool × Info} {nd : Nat}
    (hr : Read m z n (l 107).toNat nd N I f) (hn : ∀ j < l 107, (z 66 j).toNat ≤ n) :
    quotes.wp T (Tested [112] m z l
      (f.quots ≠ [] → ∀ x ∈ f.infos, x.2.name ∈ quotNames → x.2.quot?.isSome)) m z l := by
  refine wp_mono (fun _ _ _ h => ?_) (wp_forAll [112]
    (fun j => ((I j.toNat).2.quot?.isSome → l 115 ≠ 0) ∧
      (l 115 ≠ 0 → (I j.toNat).2.name ∈ quotNames → (I j.toNat).2.quot?.isSome))
    (by simp) (fun _ h => h 107 (by simp)) fun l' h hc => ?_)
  · obtain ⟨e1, e2, s, h⟩ := h
    refine ⟨e1, e2, s, fun hq x hx hx' => ?_⟩
    have info {x : Bool × Info} (hx : x ∈ f.infos) : ∃ j < l 107, I j.toNat = x := by
      rw [hr.infos] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hj
      have hw := (l 107).isLt
      exact ⟨.ofNat 32 j, by bv_omega, by rw [show (BitVec.ofNat 32 j).toNat = j by bv_omega]⟩
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hq
    obtain ⟨i, hi, hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨j, hj, e⟩ := info (File.mem_safe.mp hi)
    obtain ⟨k, hk, rfl⟩ := info hx
    exact (h k hk).2 ((h j hj).1 (by rw [e]; simp [hq])) hx'
  · have hj : l' 112 < l 107 := hc
    have s : l' 115 = l 115 := h 115 (by simp)
    have ⟨_, c2, _⟩ := hr.consts.const _ (show (l' 112).toNat < _ by bv_omega)
    have k := hr.consts.raw _ (show (l' 112).toNat < _ by bv_omega)
    have five : z 104 (l' 112) = 5 ↔ (I (l' 112).toNat).2.quot?.isSome := by
      rw [k]
      cases (I (l' 112).toNat).2 <;> simp [rawKind, kind, Info.quot?]
    rw [wp_test]
    simp only [quotName, Cnd.holds, is, Exp.eval, anyOf_holds, s]
    refine fun ⟨a1, a2⟩ => ⟨⟨rfl, rfl, h, fun hq => a1.resolve_left fun h => h (five.mpr hq), fun hq hn' => ?_⟩, by trivial⟩
    rcases a2.resolve_left hq with h' | h'
    · exact five.mp h'
    · refine absurd ⟨_, hn', ?_⟩ h'
      have hp : ∀ c ∈ quotNames, own c := by decide
      rw [isName_holds hC (hp _ hn') (e := .peek 66 (RO.Exp.var 112)) (hn _ hj), c2]
      rfl

theorem eq_of_first {v : Version} {p : Name} {d : Decl} (h : d ∈ ownDecls v p) {s : File.Stated} (hs : File.stated d = some s)
    (hn : firstName s = `Eq) : d = .inductive (eqRaw v p).types (eqRaw v p).ctors (eqRaw v p).recs := by
  simp only [ownDecls, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hs <;>
    first | rfl | (simp [firstName, constsS, iffRaw, nonemptyRaw, natRaw, falseRaw] at hn; done)

theorem rest_ok (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
    (hi : ∀ a b : Word, a.toNat ≤ n → b.toNat ≤ n → N a.toNat = N b.toNat → a = b)
    (hv : (z 119 3).toNat = code Φ.version)
    (hP : f.IsTable Φ) {I : Nat → Bool × Info} (hr : Read m z n (l 107).toNat (l 113).toNat N I f)
    (hn : ∀ j < l 107, (z 66 j).toNat ≤ n) (ho : ∀ j < l 107, OwnerAt z (l 113) (l 107) j) :
    rest.wp T (fun m' z' l' => m' = m ∧ z' = z ∧ Kept119 112 l l' ∧
      ((∀ t ∈ f.infos.filterMap (·.2.type?), t.flags.version = Φ.version) ∧
        (∀ q ∈ f.quots, fixedQuot Φ.version q) ∧ (f.quots ≠ [] → Φ.decl `Eq = Φ.fixed `Eq) ∧
        (∀ d ∈ f.decls, d.usual → Φ.keeps d) ∧
        ∀ i : Word, ∀ h : i.toNat < f.decls.length, (z 129 i ≠ 0 → f.decls[i.toNat].usual) ∧
          (z 129 i = 0 → z 93 i ≠ 1 → ¬ f.decls[i.toNat].usual))) m z l := by
  have len := hr.decls.length
  have index {d : Decl} (h : d ∈ f.decls) : ∃ i < l 113, ∃ h : i.toNat < f.decls.length, f.decls[i.toNat] = d := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    have := (l 113).isLt
    have e : (BitVec.ofNat 32 i).toNat = i := by bv_omega
    exact ⟨.ofNat 32 i, by bv_omega, by rwa [e], by simp only [e]⟩
  rw [rest, wp_seq]
  refine wp_mono (fun m1 z1 l1 h0 => ?rest) (wp_forAll119 (x := 112)
    (fun i => ∀ h : i.toNat < f.decls.length, DeclGood z l n N Φ.version i f.decls[i.toNat])
    (by omega) (fun _ h => h 113 (by omega) (by omega)) fun l' h hc => ?decl)
  case decl =>
    have hc' : l' 112 < l 113 := by simpa only [Exp.eval, v] using hc
    have hd : (l' 112).toNat < f.decls.length := by rw [len]; bv_omega
    obtain ⟨h1, h2⟩ := hr.at' _ hd
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, h3, h4⟩ => ⟨e1, e2, fun y a b => (h3 y a).trans (h y a b), fun _ => ?_,
      h3 112 (by omega)⟩) (declOk_ok hC h73 hi hv h1 h2)
    have e (x : Nat) (hx : x < 119) (hx' : x ≠ 112) : l' x = l x := h x hx hx'
    refine ⟨fun c k hq => ?_, h4.exact, h4.flag, h4.unflagged⟩
    have := h4.quot c k hq
    rwa [e 114 (by omega) (by omega), e 113 (by omega) (by omega)] at this
  case rest =>
    obtain ⟨e1, e2, s1, h1⟩ := h0
    subst e1 e2
    refine wp_mono (fun m2 z2 l2 h0 => ?_) (wp_forAll [112]
      (fun j => ∀ t, (I j.toNat).2 = .type t → t.flags.version = Φ.version)
      (by simp) (fun _ h => h 107 (by simp)) fun l' h hc => ?_)
    · obtain ⟨e1, e2, s2, h2⟩ := h0
      refine ⟨e1, e2, fun y a b => (s2 y (by simpa using b)).trans (s1 y a b), ?_⟩
      subst e1 e2
      simp only [Exp.eval, v, s1 107 (by omega) (by omega)] at h1 h2
      have good {d : Decl} (h : d ∈ f.decls) : ∃ i, DeclGood z2 l n N Φ.version i d := by
        obtain ⟨i, hi, h', rfl⟩ := index h
        exact ⟨i, h1 i hi h'⟩
      have quots {q : Const × QuotKind} (hq : q ∈ f.quots) : .quot q.1 q.2 ∈ f.decls := by
        obtain ⟨i, hi, hq⟩ := List.mem_filterMap.mp hq
        obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
        cases i <;> cases hq
        cases d <;> simp [Decl.infos] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact hd
      have quot {q : Const × QuotKind} (hq : q ∈ f.quots) : fixedQuot Φ.version q ∧ l 114 < l 113 ∧ z2 129 (l 114) ≠ 0 ∧
          ((z2 66 (z2 94 (l 114))).toNat ≤ n → N (z2 66 (z2 94 (l 114))).toNat = `Eq) :=
        have ⟨_, g⟩ := good (quots hq)
        g.quot q.1 q.2 rfl
      have info {x : Bool × Info} (hx : x ∈ f.infos) : ∃ j < l 107, I j.toNat = x := by
        rw [hr.infos] at hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have := List.mem_range.mp hj
        have hw := (l 107).isLt
        exact ⟨.ofNat 32 j, by bv_omega, by rw [show (BitVec.ofNat 32 j).toNat = j by bv_omega]⟩
      have flag (i : Word) (h : i.toNat < f.decls.length) (hf : z2 129 i ≠ 0) : f.decls[i.toNat].usual :=
        (h1 i (by rw [len] at h; bv_omega) h).flag hf
      refine ⟨fun t ht => ?_, fun q hq => (quot hq).1, fun hq => ?_, fun d hd hu => ?_, fun i h => ⟨flag i h, (h1 i (by rw [len] at h; bv_omega) h).unflagged⟩⟩
      · obtain ⟨x, hx, ht⟩ := List.mem_filterMap.mp ht
        obtain ⟨j, hj, rfl⟩ := info hx
        refine h2 j hj t ?_
        revert ht
        cases (I j.toNat).2 <;> simp [Info.type?]
      · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hq
        obtain ⟨_, q1, q2, q3⟩ := quot hq
        have hd : (l 114).toNat < f.decls.length := by rw [len]; bv_omega
        have hu := flag _ hd q2
        obtain ⟨s, hs, st⟩ := stated_of_usual (hr.at' _ hd).1 hu
        obtain ⟨f1, f2⟩ := firstName_at (hr.at' _ hd).1 st (by
          have : ∀ s ∈ ownStated, (constsS s).isEmpty = false := by decide +kernel
          have := this s hs
          intro e
          cases s <;> simp_all [constsS, renS])
        have fe := f2.symm.trans (q3 f1)
        rcases (h1 _ q1 hd).exact hu with ⟨c, k, e⟩ | ⟨p, h⟩
        · have := ((h1 _ q1 hd).quot c k e).1.1
          rw [e] at st
          simp only [File.stated, Option.some.injEq] at st
          rw [← st] at fe
          have fe : c.name = `Eq := fe
          rw [show (c, k).1.name = `Eq from fe] at this
          simp [quotType] at this
        · have hm := List.getElem_mem hd
          rw [eq_of_first h st fe] at hm
          have e : Φ.decl `Eq = some (.block (eqRaw Φ.version p)) := block_of_decl hP hm rfl rfl rfl rfl
          exact Table.fixed_of e (by simp [fixedRecord, RawDecl.level, eqRaw])
      · obtain ⟨i, g⟩ := good hd
        rcases g.exact hu with ⟨c, k, rfl⟩ | ⟨_, h⟩
        · refine keeps_quot hP (fun q hq => ?_) hd
          have := (quot hq).1.1
          unfold quotType at this
          simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false]
          repeat' split at this
          all_goals simp_all
        · exact keeps_of_exact hP hd h
    · have hj : l' 112 < l 107 := by simpa only [Exp.eval, s1 107 (by omega) (by omega)] using hc
      have k := hr.consts.raw _ (show (l' 112).toNat < _ by bv_omega)
      rw [wp_test]
      have fv (k : Nat) (hk : k < 2 ^ 32) : z1 119 3 = .ofNat 32 k ↔ code Φ.version = k := by
        rw [← hv]; constructor <;> intro h <;> bv_omega
      simp only [constOk, Cnd.holds, is, Exp.eval, fv 310 (by decide), fv 320 (by decide)]
      refine fun a1 => ⟨⟨rfl, rfl, h, fun t ht => ?_⟩, by trivial⟩
      have b := (hr.type _ (show (l' 112).toNat < _ by bv_omega) t ht).bools
      have a1 := a1.resolve_left fun h => h (by rw [k, ht]; rfl)
      rw [version_of_bits b]
      revert a1
      generalize Φ.version = v
      cases v <;> intro a1 <;> simp only [code, Nat.reduceEqDiff, true_and, false_and, or_false, false_or] at a1
      · exact ite_eq_left a1
      · exact ite_eq_right fun h => absurd (h.symm.trans a1) (by decide)

end

end Soulgem.GateW
