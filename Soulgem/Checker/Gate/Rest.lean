module

public import Soulgem.Checker.Gate.Keeps
public import Soulgem.Checker.Gate.Owners

@[expose] public section

namespace Soulgem.GateW

open RO

def constOk (j : Exp) : Cnd :=
  .and (.or (.not (is (.peek 104 j) 2)) (.or (.and (is (.peek 119 (.lit 3)) 310) (.eq (.and (.peek 91 j) (.lit 4)) (.lit 0)))
      (.and (is (.peek 119 (.lit 3)) 320) (.eq (.and (.peek 91 j) (.lit 4)) (.lit 4)))))
    (.or (allOf (fun x => .or (is (RO.Exp.var x.2.1) 0) (.not (anyOf (fun c => isName c (.peek 66 j)) x.2.2)))
      axiomNeeds) (.not (is (.peek 129 (.peek 98 j)) 0)))

def quotName (j : Exp) : Cnd :=
  .and (.or (.not (is (.peek 104 j) 5)) (.not (is (RO.Exp.var 115) 0)))
    (.or (is (RO.Exp.var 115) 0) (.or (is (.peek 104 j) 5)
      (.not (anyOf (fun c => isName c (.peek 66 j)) quotNames))))

def quotes : Stmt := forAll 112 (RO.Exp.var 107) (RO.need (quotName (RO.Exp.var 112)))

def rest : Stmt := decls ;; forAll 112 (RO.Exp.var 107) (RO.need (constOk (RO.Exp.var 112)))

theorem uses_of_usual {c : Const} {u : Bool} (hu : (Decl.axiom c u).usual) {x : Name × Nat × List Name}
    (hx : x ∈ axiomNeeds) (hc : c.name = x.1) : ∀ y ∈ c.name :: c.type.uses, y ∈ x.2.2 := by
  obtain ⟨v, s, hs, h⟩ := (Decl.usual_iff' _).mp hu
  simp only [File.stated, Option.some.injEq] at h
  simp only [ownStated, File.usual, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  simp only [axiomNeeds, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [renS, reduceCtorEq, File.Stated.axiom.injEq] at h <;>
    subst h <;> rcases hx with rfl | rfl | rfl <;> simp only [renC, reduceCtorEq] at hc <;>
    first
    | (simp at hc; done)
    | (intro y hy; simp [renC, renT, Tree.uses] at hy ⊢; tauto)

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

theorem eq_of_first {v : Version} {d : Decl} (h : d ∈ ownDecls v) {s : File.Stated} (hs : File.stated d = some s)
    (hn : firstName s = `Eq) : d = .inductive (eqRaw v).types (eqRaw v).ctors (eqRaw v).recs := by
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
        (∀ d ∈ f.decls, f.usualAxiom d) ∧ (∀ d ∈ f.decls, d.usual → Φ.keeps d) ∧
        ∀ i : Word, ∀ h : i.toNat < f.decls.length, z 129 i ≠ 0 → f.decls[i.toNat].usual)) m z l := by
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
    have o : ∀ x ∈ axiomNeeds, x.2.1 < 119 ∧ x.2.1 ≠ 112 := by decide +kernel
    refine ⟨fun c k hq => ?_, h4.exact, fun c hq x hx hn => ?_, h4.flag⟩
    · have := h4.quot c k hq
      rwa [e 114 (by omega) (by omega), e 113 (by omega) (by omega)] at this
    · have := h4.axiom c hq x hx hn
      rwa [e _ (o x hx).1 (o x hx).2] at this
  case rest =>
    obtain ⟨e1, e2, s1, h1⟩ := h0
    subst e1 e2
    refine wp_mono (fun m2 z2 l2 h0 => ?_) (wp_forAll [112]
      (fun j => (∀ t, (I j.toNat).2 = .type t → t.flags.version = Φ.version) ∧
        ∀ x ∈ axiomNeeds, l x.2.1 ≠ 0 → (I j.toNat).2.name ∈ x.2.2 →
          ∀ h : (z1 98 j).toNat < f.decls.length, f.decls[(z1 98 j).toNat].usual)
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
      refine ⟨fun t ht => ?_, fun q hq => (quot hq).1, fun hq => ?_, fun d hd => ?_, fun d hd hu => ?_, flag⟩
      · obtain ⟨x, hx, ht⟩ := List.mem_filterMap.mp ht
        obtain ⟨j, hj, rfl⟩ := info hx
        refine (h2 j hj).1 t ?_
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
        rcases (h1 _ q1 hd).exact hu with ⟨c, k, e⟩ | h
        · have := ((h1 _ q1 hd).quot c k e).1.1
          rw [e] at st
          simp only [File.stated, Option.some.injEq] at st
          rw [← st] at fe
          have fe : c.name = `Eq := fe
          rw [show (c, k).1.name = `Eq from fe] at this
          simp [quotType] at this
        · have hm := List.getElem_mem hd
          rw [eq_of_first h st fe] at hm
          have e : Φ.decl `Eq = some (.block (eqRaw Φ.version)) := block_of_decl hP hm rfl rfl rfl rfl
          rw [e]
          simp [Table.fixed, fixedRecord]
      · unfold File.usualAxiom
        split
        · next c =>
          intro hc
          obtain ⟨x, hx, hx'⟩ : ∃ x ∈ axiomNeeds, c.name = x.1 := by
            simp only [File.standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with h | h | h <;> rw [h]
            · exact ⟨_, .head _, rfl⟩
            · exact ⟨_, .tail _ (.head _), rfl⟩
            · exact ⟨_, .tail _ (.tail _ (.head _)), rfl⟩
          obtain ⟨i, g⟩ := good hd
          obtain ⟨hu, hl⟩ := g.axiom c rfl x hx hx'
          refine ⟨hu, fun d' hd' ⟨y, hy, hy'⟩ => ?_⟩
          obtain ⟨w, hw, he⟩ := List.mem_map.mp (d'.infos_consts ▸ List.mem_map.mpr ⟨y, hy, rfl⟩ : y.name ∈ d'.infos.map (·.2.name))
          obtain ⟨k, hk, rfl, hk'⟩ := numbered hP.twice hr.decls ho hd'
          obtain ⟨j, hj, rfl, rfl⟩ := hk' w hw
          exact (h2 j hj).2 x hx hl (by rw [he]; exact uses_of_usual hu hx hx' _ hy') hk
        · trivial
      · obtain ⟨i, g⟩ := good hd
        rcases g.exact hu with ⟨c, k, rfl⟩ | h
        · refine keeps_quot hP (fun q hq => ?_) hd
          have := (quot hq).1.1
          unfold quotType at this
          simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false]
          repeat' split at this
          all_goals simp_all
        · exact keeps_of_exact hP hd h
    · have e : (RO.Exp.var 112).eval m1 z1 l' = l' 112 := rfl
      have hj : l' 112 < l 107 := by simpa only [Exp.eval, s1 107 (by omega) (by omega)] using hc
      have s : ∀ x < 119, x ≠ 112 → l' x = l x := fun x hx119 hx => (h x (by simpa using hx)).trans (s1 x hx119 hx)
      have ⟨_, c2, _⟩ := hr.consts.const _ (show (l' 112).toNat < _ by bv_omega)
      have name {c : Name} (hc : own c) : (isName c (.peek 66 (RO.Exp.var 112))).holds m1 z1 l' ↔
          (I (l' 112).toNat).2.name = c := by
        rw [isName_holds hC hc (e := .peek 66 (RO.Exp.var 112)) (hn _ hj), c2]
        rfl
      have k := hr.consts.raw _ (show (l' 112).toNat < _ by bv_omega)
      rw [wp_test]
      have fv (k : Nat) (hk : k < 2 ^ 32) : z1 119 3 = .ofNat 32 k ↔ code Φ.version = k := by
        rw [← hv]; constructor <;> intro h <;> bv_omega
      simp only [constOk, Cnd.holds, is, Exp.eval, allOf_holds, anyOf_holds, fv 310 (by decide), fv 320 (by decide)]
      refine fun ⟨a1, a3⟩ => ⟨⟨rfl, rfl, h, fun t ht => ?_,
        fun x hx hl hy h => ?_⟩, by trivial⟩
      · have b := (hr.type _ (show (l' 112).toNat < _ by bv_omega) t ht).bools
        have a1 := a1.resolve_left fun h => h (by rw [k, ht]; rfl)
        rw [version_of_bits b]
        revert a1
        generalize Φ.version = v
        cases v <;> intro a1 <;> simp only [code, Nat.reduceEqDiff, true_and, false_and, or_false, false_or] at a1
        · exact ite_eq_left a1
        · exact ite_eq_right fun h => absurd (h.symm.trans a1) (by decide)
      · have hx1 : ∀ x ∈ axiomNeeds, x.2.1 < 119 ∧ x.2.1 ≠ 112 := by decide +kernel
        have hx1 := hx1 x hx
        have a3 := a3.resolve_left fun h' =>
          ((h' x hx).resolve_left (by rw [s _ hx1.1 hx1.2]; exact hl)) ⟨_, hy, (name (by
            have : ∀ x ∈ axiomNeeds, ∀ y ∈ x.2.2, own y := by decide +kernel
            exact this x hx _ hy)).mpr rfl⟩
        exact (h1 _ (show z1 98 (l' 112) < l 113 by rw [len] at h; bv_omega) h).flag a3

end

end Soulgem.GateW
