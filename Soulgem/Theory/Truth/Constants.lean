module

public import Soulgem.Theory.Truth.StdBlocks
public import Soulgem.Theory.Truth.SetRep
public import Soulgem.Theory.Typing.Facts
public import Metalean.SetSemantics.Soundness

/-! What the constants of the fixed blocks denote in any model. -/

@[expose] public section

universe u

namespace Soulgem

open Metalean ZFSet

variable [Universes.{u}] {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0}

omit [Universes.{u}] in
theorem slots_nil (ps : Slots.{u} 0) : ps = ![] := funext nofun

omit [Universes.{u}] in
theorem vec_one (y : ZFSet.{u}) : (fun _ : Fin 1 => y) = ![y] :=
  funext fun i => by obtain rfl := Fin.eq_zero i; rfl

omit [Universes.{u}] in
theorem vec_two (x y : ZFSet.{u}) : Fin.vecCons x (fun _ : Fin 1 => y) = ![x, y] := by
  rw [vec_one]

omit [Universes.{u}] in
theorem own_level (ls : Fin 1 → Level 0) :
    InstLevel.inst ls (fun _ : Fin 1 => (Level.param 0 : Level 1)) = ls :=
  funext fun i => by obtain rfl := Fin.eq_zero i; rfl

theorem eq_fits {η : Head ζ (.inductive Eq.sig)}
    (hb : (E.get η).block = Eq.block) (ls : Fin 1 → Level 0) {α x : ZFSet.{u}}
    (hα : α ∈ S_ ((ls 0).eval ![])) (hx : x ∈ α) :
    ε[![]] ⊨ ![α, x] : (E.get η).block.params{ls} := by
  rw [hb]
  intro p
  refine Fin.cases ?_ (fun p => ?_) p
  · exact hα
  · obtain rfl := Fin.eq_zero p
    exact hx

theorem eqTerm_apps {η : Head ζ (.inductive Eq.sig)} (ls : Fin 1 → Level 0)
    {α x y : ZFSet.{u}} (hα : α ∈ S_ ((ls 0).eval ![])) (hx : x ∈ α) (hy : y ∈ α) :
    Aczel.app (Aczel.app (Aczel.app ε[![]]⟦(eqTerm η){ls}⟧ α) x) y =
      (ε.get η ls).block ![α, x] 0 ![y] := by
  simp! [eqTerm, Aczel.app_lam, hα, hx, hy, Fin.fun_vecCons, Fin.fun_vecEmpty]
  rw [own_level, vec_two, vec_one]

theorem eq_value {η : Head ζ (.inductive Eq.sig)} {ls : Fin 1 → Level 0}
    (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = Eq.block) {α x y : ZFSet.{u}}
    (hα : α ∈ S_ ((ls 0).eval ![])) (hx : x ∈ α) (r : Nat → ZFSet.{u}) :
    (ε.get η ls).block ![α, x] 0 ![y] = Ty.prop.rep r (x = y) := by
  have hp := eq_fits (ε := ε) hb ls hα hx
  obtain ⟨V, hV, e⟩ := h.container.own _ hp
  refine Ty.eq_rep_prop ?_ ⟨fun hm => ?_, ?_⟩
  · rw [e]
    by_cases hf : (((E.get η).block.types.sem (ε.instL ls) (Level.eval ![] ∘ ls) ![α, x]).dom 0).Fits ![y]
    · have := hV.fams.mem_sort hf
      rwa [show SemGroup.level _ = 0 by rw [hb]; simp [Group.sem]] at this
    · rw [eq_empty.mpr fun x hm => hf (hV.fams.fits hm)]
      exact mem_powerset.mpr (empty_subset _)
  · obtain ⟨V, c, δ, -, ht⟩ := h.invert hb hm
    simpa! [Group.sem, Fin.append, Fin.addCases, Fin.snoc] using congrFun ht 0
  · rintro rfl
    rw [e]
    have hm := hV.intro (s := 0) (c := 0) (δ := ![]) (by rw [hb]; exact nofun)
    rw [hb] at hm
    simpa! [SemGroup.con, Group.sem, Fin.append, Fin.addCases, Fin.snoc, vec_one, propVal_zero] using hm

theorem false_value {η : Head ζ (.inductive falseSig)}
    (hN : ∀ us, Inductive.Sound E ε η us)
    (hb : (E.get η).block = falseBlock) (ls : Fin 0 → Level 0) :
    ε[![]]⟦(falseTerm η){ls}⟧ = ∅ := by
  refine eq_empty.mpr fun x hx => ?_
  have ⟨_, c, _⟩ := (hN _).invert hb hx
  exact c.elim0

noncomputable def natRep : Nat → ZFSet.{u}
  | 0 => entryValue (m := 1) (l := 2) 0 0 (![] : Slots 0)
  | n + 1 => entryValue (m := 1) (l := 2) 0 1 (![natRep n] : Slots 1)

theorem natRep_injective : Function.Injective natRep.{u} := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      rw [natRep, natRep] at h
      have := numeral_injective (pair_inj.mp (pair_inj.mp h).1).2
      cases this
  | succ a ih =>
    rw [natRep] at h
    cases b with
    | zero =>
      rw [natRep] at h
      have := numeral_injective (pair_inj.mp (pair_inj.mp h).1).2
      cases this
    | succ b =>
      rw [natRep] at h
      have := encode_injective (pair_inj.mp h).2
      exact congrArg _ (ih (congrFun this 0))

section
variable {η : Head ζ (.inductive natSig)} (hN : ∀ us, Inductive.Sound E ε η us) (hb : (E.get η).block = natBlock)
  (ls : Fin 0 → Level 0)
include hN hb

theorem nat_level : (ε.get η ls).level = 1 := by
  rw [(hN ls).container.level, hb]
  have h : ((Level.succ .zero : Level 0){ls}).eval ![] = 1 := by simp
  exact h

theorem nat_blk : ((⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).blk E ε ![] ![]) =
    natBlock.semBlk E (ε.instL ls) (Level.eval ![] ∘ ls) ![] fun _ => (ε.get η ls).block ![] 0 ![] := by
  have hp : (⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).ParamsOK E ε ![] ![] := nofun
  rw [IndArgs.blk, show (⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).block E = natBlock from hb]
  congr 1
  · exact funext nofun
  · funext s
    obtain rfl := Fin.eq_zero s
    refine ((((hN ls).container.former hp).2 0 ![]).symm.trans ?_)
    exact congrArg (fun π => (ε.get η ls).block π 0 ![]) (funext nofun)

theorem nat_ok : ((⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).blk E ε ![] ![]).OK ∧
    ((⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).blk E ε ![] ![]).Inj :=
  ⟨(hN ls).blk_ok (a := ⟨η, ls, ![]⟩) nofun, (hN ls).blk_inj (a := ⟨η, ls, ![]⟩) nofun
    (by rw [show (⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).block E = natBlock from hb]; exact ⟨rfl, .inl le_rfl⟩)⟩

theorem nat_mem_iff (ps is : Slots.{u} 0) (x : ZFSet.{u}) :
    x ∈ (ε.get η ls).block ps 0 is ↔ ∃ n, natRep n = x := by
  obtain rfl := slots_nil ps
  obtain rfl := slots_nil is
  obtain ⟨V, hV, e⟩ := (hN ls).container.own ![] nofun
  rw [hb] at hV
  rw [e]
  constructor
  · intro hx
    refine hV.induct (fun _ _ x => ∃ n, natRep n = x) ?_ 0 ![] x hx
    intro s c δ hδ
    obtain rfl := Fin.eq_zero s
    match c with
    | 0 =>
      obtain rfl : δ = ![] := slots_nil δ
      exact ⟨0, by simp [natRep, SemGroup.con, Group.sem]⟩
    | 1 =>
      have h0 : δ (0 : Fin 1) ∈ Aczel.apps (SemGroup.sub
          ((natBlock (ζ := ζ)).types.sem (ε.instL ls) (Level.eval ![] ∘ ls) ![]) V
          (fun _ _ x => ∃ n, natRep n = x) 0) ![] := hδ (0 : Fin 1)
      obtain ⟨n, hn⟩ := (SemGroup.mem_sub.mp h0).2.2
      refine ⟨n + 1, ?_⟩
      obtain rfl : δ = ![natRep n] := by
        funext i
        obtain rfl := Fin.eq_zero i
        exact hn.symm
      simp [natRep, SemGroup.con, Group.sem]
  · rintro ⟨n, rfl⟩
    induction n with
    | zero =>
      have hm := hV.intro (s := 0) (c := 0) (δ := ![]) nofun
      rw [slots_nil (SemGroup.target _ V 0 0 ![] : Slots 0)] at hm
      simpa [natRep, SemGroup.con, Group.sem] using hm
    | succ n ih =>
      have hm := hV.intro (s := 0) (c := 1) (δ := ![natRep n]) fun f => by
        obtain rfl := Fin.eq_zero f
        simpa! [Group.sem, Fin.append, Fin.addCases, Fin.snoc] using (show natRep n ∈ V 0 from ih)
      rw [slots_nil (SemGroup.target _ V 0 1 ![natRep n] : Slots 0)] at hm
      simpa [natRep, SemGroup.con, Group.sem] using hm

theorem natTerm_value {k n : Nat} (us : Param k → Level 0) (γ : Slots.{u} n) :
    ε[γ]⟦(natTerm η : Expr ζ k n){us}⟧ = rangeNat natRep.{u} := by
  ext x
  rw [mem_rangeNat]
  exact nat_mem_iff hN hb _ _ _ x

theorem zeroTerm_value {k n : Nat} (us : Param k → Level 0) (γ : Slots.{u} n) :
    ε[γ]⟦(zeroTerm η : Expr ζ k n){us}⟧ = natRep 0 := by
  simp only [zeroTerm, Expr.inst_ctor, Expr.denote, nat_level hN hb, propVal_succ, natRep]
  exact congrArg _ (slots_nil _)

theorem succOf_value {k n : Nat} (us : Param k → Level 0) (γ : Slots.{u} n) (e : Expr ζ k n)
    (i : Nat) (he : ε[γ]⟦e{us}⟧ = natRep i) :
    ε[γ]⟦(succOf η e){us}⟧ = natRep (i + 1) := by
  simp only [succOf, Expr.inst_ctor, Expr.denote, nat_level hN hb, propVal_succ, natRep]
  refine congrArg _ (funext fun j => ?_)
  obtain rfl := Fin.eq_zero j
  exact he

theorem succTerm_value (n : Nat) :
    Aczel.app ε[![]]⟦(succTerm η){ls}⟧ (natRep n) = natRep (n + 1) := by
  rw [succTerm, Expr.inst_lam, Expr.denote, Aczel.app_lam]
  · exact succOf_value hN hb ls _ _ n (by simp [Expr.denote])
  · rw [natTerm_value hN hb]
    exact mem_rangeNat.mpr ⟨n, rfl⟩

omit [Universes.{u}] hN hb in
theorem slots_eq (a b : Slots.{u} 0) : a = b := funext nofun

theorem nat_run (z s : ZFSet.{u}) (f : Nat → ZFSet.{u}) (mins : natSig.Minors.{u})
    (hm : mins none 0 = ![z, s])
    (h0 : f 0 = z) (h1 : ∀ n, f (n + 1) = Aczel.app (Aczel.app s (natRep n)) (f n)) (n : Nat) :
    (ε.get η ls).run ![] mins ⟨none, 0⟩ ![] (natRep n) = f n := by
  obtain ⟨hO, hI⟩ := nat_ok hN hb ls
  have hl : (E.get η).block.LargeElim := by rw [hb]; exact ⟨rfl, .inl le_rfl⟩
  have hr (x) : (ε.get η ls).run ![] mins ⟨none, 0⟩ ![] x =
      ((⟨η, ls, ![]⟩ : IndArgs ζ 0 0 natSig).blk E ε ![] ![]).run mins ⟨none, 0⟩ ![] x := by
    rw [← (hN ls).run_eq (a := ⟨η, ls, ![]⟩) (γ := ![]) nofun hl]
    exact congrArg (fun π => (ε.get η ls).run π mins ⟨none, 0⟩ ![] x) (slots_eq _ _)
  rw [hr]
  rw [nat_blk hN hb] at hO hI ⊢
  generalize hB : natBlock.semBlk E (ε.instL ls) (Level.eval ![] ∘ ls) ![]
    (fun _ => (ε.get η ls).block ![] 0 ![]) = B at hO hI ⊢
  have step (c : Fin 2) (δ : Slots.{u} (natSig.nfields 0 c)) (hδ : B.Fields none 0 c δ) :
      B.run mins ⟨none, 0⟩ ![] (B.con none 0 c δ) = B.branch mins (B.run mins) none 0 c δ :=
    (congrArg (fun t => B.run mins ⟨none, 0⟩ t (B.con none 0 c δ)) (slots_eq _ _)).trans (hO.run_eq hI hδ)
  induction n with
  | zero =>
    have h := step 0 ![] nofun
    have e : B.con none 0 0 ![] = natRep 0 := by
      subst hB; simp [natRep, SemBlk.con, SemGroup.con, Inductive.semBlk, Inductive.group, Group.sem]
    rw [e] at h
    rw [h, h0]
    exact (congrFun hm 0 : mins none 0 0 = z)
  | succ n ih =>
    have h := step 1 ![natRep n] fun i => by
      obtain rfl := Fin.eq_zero i
      subst hB
      exact (nat_mem_iff hN hb ls ![] ![] (natRep n)).mpr ⟨n, rfl⟩
    have e : B.con none 0 1 ![natRep n] = natRep (n + 1) := by
      subst hB; simp [natRep, SemBlk.con, SemGroup.con, Inductive.semBlk, Inductive.group, Group.sem]
    have b : B.branch mins (B.run mins) none 0 1 ![natRep n] =
        Aczel.app (Aczel.app (mins none 0 1) (natRep n)) (B.run mins ⟨none, 0⟩ ![] (natRep n)) := by
      subst hB
      exact congrArg (fun t => Aczel.app (Aczel.app (mins none 0 1) (natRep n)) (SemBlk.run _ mins ⟨none, 0⟩ t (natRep n)))
        (slots_eq _ _)
    rw [e, b, ih, (congrFun hm 1 : mins none 0 1 = s)] at h
    rw [h, h1]
    rfl

theorem natRec_value (ls : Fin 1 → Level 0) {C z s : ZFSet.{u}} (f : Nat → ZFSet.{u})
    (hC : C ∈ Aczel.pi (rangeNat natRep.{u}) fun _ => S_ ((ls 0).eval ![]))
    (hz : z ∈ Aczel.app C (natRep 0))
    (hs : s ∈ Aczel.pi (rangeNat natRep.{u}) fun x => Aczel.pi (Aczel.app C x) fun _ =>
      Aczel.app C (natRep (Function.invFun natRep x + 1)))
    (h0 : f 0 = z) (h1 : ∀ n, f (n + 1) = Aczel.app (Aczel.app s (natRep n)) (f n)) (n : Nat) :
    Aczel.app (Aczel.app (Aczel.app (Aczel.app ε[![]]⟦(natRecTerm η){ls}⟧ C) z) s)
      (natRep n) = f n := by
  have hn : natRep n ∈ rangeNat natRep.{u} := mem_rangeNat.mpr ⟨n, rfl⟩
  simp only [natRecTerm, Expr.inst_lam, Expr.denote]
  rw [Aczel.app_lam (by simpa [Expr.denote, natTerm_value hN hb] using hC)]
  rw [Aczel.app_lam (by simpa [Expr.denote, zeroTerm_value hN hb] using hz)]
  rw [Aczel.app_lam ?_, Aczel.app_lam (by simp [natTerm_value hN hb])]
  · simp only [Expr.inst_recr, Expr.denote]
    have key (us : Fin 0 → Level 0) (ps is : Slots.{u} 0) (mins : natSig.Minors.{u})
        (hm : mins none 0 = ![z, s]) (x : ZFSet.{u}) (hx : x = natRep n) :
        (ε.get η us).run ps mins ⟨none, 0⟩ is x = f n := by
      obtain rfl := slots_nil ps
      obtain rfl := slots_nil is
      rw [hx]
      exact nat_run hN hb us z s f mins hm h0 h1 n
    refine key _ _ _ _ ?_ _ (by simp [Expr.denote])
    funext c
    match c with
    | 0 => simp [natMinor, Expr.denote]
    | 1 => simp [natMinor, Expr.denote]
  · convert hs using 1
    simp [Expr.denote, natTerm_value hN hb]
    refine Aczel.pi_congr fun x hx => Aczel.pi_congr fun y _ => ?_
    obtain ⟨k, rfl⟩ := mem_rangeNat.mp hx
    rw [← Expr.denote_instL, succOf_value hN hb ls _ (.var 2) k (by simp [Expr.denote]),
      Function.leftInverse_invFun natRep_injective]

end

end Soulgem
