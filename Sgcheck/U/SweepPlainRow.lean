module

public import Sgcheck.U.SweepPlain
public import Sgcheck.U.SweepBlockTab
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The plain row's passing theorem -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-! ## `detB` reads constants only -/

theorem hitB_cons {a b : VEnv} (h : ∀ c ci, a.constants c = some ci → b.constants c = some ci) {uv : Nat} {x D t : VExpr}
    (ht : hitB a uv x D t = true) : hitB b uv x D t = true := by
  unfold hitB at ht ⊢
  split at ht
  · rename_i c ls args hs
    cases hc : a.constants c with
    | none => simp only [hc] at ht; exact absurd ht (by simp)
    | some ci => simp only [hc] at ht; simp only [h c ci hc]; exact ht
  · exact absurd ht (by simp)

theorem occB_cons {a b : VEnv} (h : ∀ c ci, a.constants c = some ci → b.constants c = some ci) {uv : Nat} {x D : VExpr} :
    ∀ {t : VExpr}, occB a uv x D t = true → occB b uv x D t = true
  | .app f g, ht => by
    simp only [occB, Bool.or_eq_true] at ht ⊢
    rcases ht with (ht | ht) | ht
    · exact Or.inl (Or.inl (hitB_cons h ht))
    · exact Or.inl (Or.inr (occB_cons h ht))
    · exact Or.inr (occB_cons h ht)
  | .bvar _, ht | .sort _, ht | .const _ _, ht | .lam _ _, ht | .forallE _ _, ht => hitB_cons h ht

theorem detB_cons {a b : VEnv} (h : ∀ c ci, a.constants c = some ci → b.constants c = some ci) {df : VDefEq}
    (ht : detB a df = true) : detB b df = true := by
  unfold detB at ht ⊢
  simp only [List.all_eq_true] at ht ⊢
  exact fun i hi => occB_cons h (ht i hi)

theorem detB_det {a b : VEnv} (hO : b.Ordered) (h : ∀ c ci, a.constants c = some ci → b.constants c = some ci)
    {df : VDefEq} (ht : detB a df = true) : Det b df.uvars (lamSplit df.lhs).1 (lamSplit df.lhs).2 :=
  detB_sound hO (detB_cons h ht)

/-! ## The block's environments, sweep against chain -/

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, hnd, x, y, hx, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (hxy ▸ List.mem_map_of_mem (f := f) h2) hnd.1
    · subst h2; exact absurd (hxy.symm ▸ List.mem_map_of_mem (f := f) h1) hnd.1
    · exact inj_of_nodup_map hnd.2 h1 h2 hxy

theorem addFold_cons_mono {e1 e2 r1 r2 : VEnv} {cs : List (Name × VConstant)}
    (h1 : addFold e1 cs = some r1) (h2 : addFold e2 cs = some r2)
    (hle : ∀ c ci, e1.constants c = some ci → e2.constants c = some ci) :
    ∀ c ci, r1.constants c = some ci → r2.constants c = some ci := by
  obtain ⟨hn1, -, -, hs1, hnd, -⟩ := addFold_spec h1
  obtain ⟨hn2, -, hl2, hs2, -, hin2⟩ := addFold_spec h2
  intro c ci hc
  rcases hs1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hold
  · obtain ⟨ci', hci'⟩ := hin2 x hx
    rcases hs2 x.1 ci' hci' with ⟨x', hx', hxx, rfl⟩ | hold2
    · have : x' = x := by
        exact inj_of_nodup_map hnd hx' hx hxx
      subst this; exact hci'
    · rw [hn2 x hx] at hold2; cases hold2
  · exact VEnv.LE.constants hl2 (hle c ci hold)

theorem add_cons_mono {kp : Soulgem.Spec.KProfile} {b : SBlock} {e1 e2 r1 r2 : VEnv} (h1 : b.add kp e1 = some r1) (h2 : b.add kp e2 = some r2)
    (hle : ∀ c ci, e1.constants c = some ci → e2.constants c = some ci) :
    ∀ c ci, r1.constants c = some ci → r2.constants c = some ci := by
  obtain ⟨a1, a2, a3, t1, t2, t3, rfl⟩ := BlockModel.add_spec h1
  obtain ⟨b1, b2, b3, u1, u2, u3, rfl⟩ := BlockModel.add_spec h2
  rw [BlockModel.withTypes_eq] at t1 u1
  have s1 := addFold_cons_mono t1 u1 hle
  have s2 := addFold_cons_mono t2 u2 s1
  have s3 := addFold_cons_mono t3 u3 s2
  intro c ci hc
  rw [iotaFold_constants] at hc ⊢
  exact s3 c ci hc

end Sgcheck.U.Sweep

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-! ## The projection templates: one checked template -/

theorem projChkStep_sound {env : VEnv} {U : Nat} (hM : MetaK env) {pcx : Cx} (hI : ProjInj env pcx) {b : SBlock}
    {mark : Nat} {ts1 : TSt} (hm : mark = ts1.u.s.size) (hcx : CxOK env pcx ts1.u)
    {p : Array (Option Nat) × TSt × Tr} (hso : SOk p.2.1.u) (hpre : StPre ts1.u p.2.1.u) {j? : Option Nat}
    (hj : ∀ j, j? = some j → j < mark ∧ LevelsWF U (ts1.u.s.tm j 0 0)) :
    ∃ x? : Option Nat, (projChkStep b pcx mark p j?).1 = p.1.push x? ∧
      (∀ x, x? = some x → j? = some x ∧ ∃ T, env.HasType U [] (ts1.u.s.tm x 0 0) T) ∧
      SOk (projChkStep b pcx mark p j?).2.1.u ∧ StPre ts1.u (projChkStep b pcx mark p j?).2.1.u ∧
      (projChkStep b pcx mark p j?).2.1.src = p.2.1.src := by
  unfold projChkStep
  cases j? with
  | none => exact ⟨none, rfl, (fun _ h => nomatch h), hso, hpre, rfl⟩
  | some j =>
    obtain ⟨hjm, hjl⟩ := hj j rfl
    dsimp only
    by_cases hcl : (fresh p.2.1).u.s.rng j ≠ 0 ∨ (fresh p.2.1).u.s.lvl j ≠ 0
    · rw [if_pos hcl]; exact ⟨none, rfl, (fun _ h => nomatch h), hso, hpre, rfl⟩
    rw [if_neg hcl]
    simp only [not_or, Decidable.not_not] at hcl
    obtain ⟨hr0, hl0⟩ := hcl
    rcases hr : runTM (fresh p.2.1) (TM.u (M.check pcx M.depth 0 j)) with ⟨r1, tsC⟩
    cases r1 with
    | error m => simp only [hr]; exact ⟨none, rfl, (fun _ h => nomatch h), hso, hpre, trivial⟩
    | ok t =>
      obtain ⟨hrun, hsrc⟩ := runTM_u hr
      have hfr : StPre p.2.1.u (fresh p.2.1).u := ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      have hS := hso.fresh env U
      have hcx1 : CxOK env pcx (fresh p.2.1).u := (hcx.pre hpre).pre hfr
      have hjs : j < (fresh p.2.1).u.s.size := Nat.lt_of_lt_of_le hjm (hm ▸ hpre.size)
      have hP0 : StPre ts1.u (fresh p.2.1).u := hpre.trans hfr
      have hv : LevelsWF U ((fresh p.2.1).u.s.tm j 0 0) := by rw [hP0.tm j (hm ▸ hjm)]; exact hjl
      have hImg : ImgAt (fresh p.2.1).u.s [] j ((fresh p.2.1).u.s.tm j 0 0) :=
        ImgAt.of_closed hS.store hjs hr0 hl0 rfl
      obtain ⟨hS1, hE1, -, hty⟩ := ok_check_at hM hI M.depth 0 hS hcx1 hImg hv trivial _ _ hrun
      have hP1 : StPre ts1.u tsC.u := (hpre.trans hfr).trans (StPre.of_ext hE1)
      rcases hc : runTM tsC (TM.u (M.compactTo mark #[])) with ⟨r2, ts2⟩
      cases r2 with
      | error m => simp only [hr, hc]; exact ⟨none, rfl, (fun _ h => nomatch h), hso, hpre, trivial⟩
      | ok rs =>
        obtain ⟨hcp, hsrc2⟩ := runTM_u hc
        obtain ⟨hS3, hP3, -, -⟩ := compactTo_pre (env := env) (U := U) (st0 := ts1.u) (roots := #[]) hS1.store
          hP1.size hP1.tm hP1.zero hP1.succ hP1.btrue hP1.dbl (by rw [← hm]; exact hcp)
        have hT : ∃ T, env.HasType U [] (ts1.u.s.tm j 0 0) T := ⟨_, by rw [← hP0.tm j (hm ▸ hjm)]; exact hty⟩
        simp only [hr, hc]
        exact ⟨some j, rfl, fun x hx => by cases hx; exact ⟨rfl, hT⟩, hS3.sok, hP3, by rw [hsrc2, hsrc]; rfl⟩

end Sgcheck.U.Sweep

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-! ## The projection templates: interning -/

def IdOK (U : Nat) (S : Name) (envS : VEnv) (ts : TSt) (j : Nat) : Prop :=
  j < ts.u.s.size ∧ ∃ fe, ts.u.s.tm j = (fun _ _ => normLvE fe) ∧ levelsWFB U fe = true ∧
    detB envS { uvars := U, lhs := fe, rhs := fe, type := default } = true ∧ projShapeB S U fe = true

theorem IdOK.pre {U S envS} {ts ts' : TSt} {j : Nat} (h : IdOK U S envS ts j) (hp : StPre ts.u ts'.u) :
    IdOK U S envS ts' j :=
  ⟨Nat.lt_of_lt_of_le h.1 hp.size, let ⟨fe, h1, h2, h3, h4⟩ := h.2; ⟨fe, (hp.tm j h.1).trans h1, h2, h3, h4⟩⟩

theorem projIdStep_sound {kp : Soulgem.Spec.KProfile} (b : SBlock) (ps : PSite) (env₁ : VEnv) {p : Array (Option Nat) × TSt × Tr} (hso : SOk p.2.1.u)
    (i : Nat) :
    ∃ x? : Option Nat, (projIdStep kp b ps env₁ p i).1 = p.1.push x? ∧
      (∀ x, x? = some x → IdOK b.uvars (b.types[0]!).name env₁ (projIdStep kp b ps env₁ p i).2.1 x) ∧
      SOk (projIdStep kp b ps env₁ p i).2.1.u ∧ StPre p.2.1.u (projIdStep kp b ps env₁ p i).2.1.u ∧
      (projIdStep kp b ps env₁ p i).2.1.src = p.2.1.src := by
  unfold projIdStep
  obtain ⟨j, ts1, hr⟩ := runTM_ofV p.2.1 (Soulgem.Spec.lamTel (ps.tel.map Soulgem.Spec.consumeAnn) (ps.body kp i))
  obtain ⟨hso1, hpre1, hj, hjt, hsrc⟩ := sok_ofV_run hso hr
  simp only [hr]
  split
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    exact ⟨some j, rfl, fun x hx => by
      cases hx
      exact ⟨hj, _, hjt, hg.1.1, hg.1.2, hg.2⟩, hso1, hpre1, hsrc⟩
  · exact ⟨none, rfl, (fun _ h => nomatch h), hso1, hpre1, hsrc⟩

end Sgcheck.U.Sweep

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-! ## The projection templates: the two folds -/

theorem projId_fold_sound {kp : Soulgem.Spec.KProfile} (b : SBlock) (ps : PSite) (env₁ : VEnv) {ts0 : TSt} (_h0 : SOk ts0.u) :
    ∀ (xs : List Nat) (p : Array (Option Nat) × TSt × Tr), SOk p.2.1.u → StPre ts0.u p.2.1.u → p.2.1.src = ts0.src →
      (∀ x, some x ∈ p.1.toList → IdOK b.uvars (b.types[0]!).name env₁ p.2.1 x) →
      let q := xs.foldl (projIdStep kp b ps env₁) p
      SOk q.2.1.u ∧ StPre ts0.u q.2.1.u ∧ q.2.1.src = ts0.src ∧
        ∀ x, some x ∈ q.1.toList → IdOK b.uvars (b.types[0]!).name env₁ q.2.1 x := by
  intro xs
  induction xs with
  | nil => intro p h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | cons i xs ih =>
    intro p h1 h2 h3 h4
    obtain ⟨x?, hf, hid, hs, hp, hsrc⟩ := projIdStep_sound b ps env₁ h1 i
    refine ih _ hs (h2.trans hp) (hsrc.trans h3) fun x hx => ?_
    rw [hf] at hx
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact (h4 x hx).pre hp
    · exact hid x hx.symm

theorem projChk_fold_sound {env : VEnv} {U : Nat} (hM : MetaK env) {pcx : Cx} (hI : ProjInj env pcx) {b : SBlock}
    {S : Name} {envS : VEnv} {ts1 : TSt} {mark : Nat} (hm : mark = ts1.u.s.size) (hcx : CxOK env pcx ts1.u)
    (hU : ∀ j, IdOK U S envS ts1 j → LevelsWF U (ts1.u.s.tm j 0 0)) :
    ∀ (xs : List (Option Nat)) (p : Array (Option Nat) × TSt × Tr), SOk p.2.1.u → StPre ts1.u p.2.1.u →
      p.2.1.src = ts1.src → (∀ x, some x ∈ p.1.toList → ∃ T, env.HasType U [] (ts1.u.s.tm x 0 0) T) →
      (∀ j, some j ∈ xs → IdOK U S envS ts1 j) →
      let q := xs.foldl (projChkStep b pcx mark) p
      SOk q.2.1.u ∧ StPre ts1.u q.2.1.u ∧ q.2.1.src = ts1.src ∧
        (∀ x, some x ∈ q.1.toList → (some x ∈ p.1.toList ∨ some x ∈ xs) ∧ ∃ T, env.HasType U [] (ts1.u.s.tm x 0 0) T) := by
  intro xs
  induction xs with
  | nil => intro p h1 h2 h3 h4 _; exact ⟨h1, h2, h3, fun x hx => ⟨Or.inl hx, h4 x hx⟩⟩
  | cons j? xs ih =>
    intro p h1 h2 h3 h4 h5
    obtain ⟨x?, hf, hx?, hs, hp, hsrc⟩ := projChkStep_sound (b := b) hM hI hm hcx h1 h2 (j? := j?)
      (fun j hj => by
        have := h5 j (by rw [hj]; exact List.mem_cons_self ..)
        exact ⟨hm ▸ this.1, hU j this⟩)
    have h4' : ∀ x, some x ∈ (projChkStep b pcx mark p j?).1.toList → ∃ T, env.HasType U [] (ts1.u.s.tm x 0 0) T := by
      intro x hx
      rw [hf] at hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact h4 x hx
      · exact (hx? x hx.symm).2
    obtain ⟨r1, r2, r3, r4⟩ := ih _ hs hp (hsrc.trans h3) h4' (fun j hj => h5 j (List.mem_cons_of_mem _ hj))
    refine ⟨r1, r2, r3, fun x hx => ?_⟩
    obtain ⟨hmem, hT⟩ := r4 x hx
    refine ⟨?_, hT⟩
    rcases hmem with hmem | hmem
    · rw [hf] at hmem
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact Or.inl hmem
      · exact Or.inr (by rw [(hx? x hmem.symm).1]; exact List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

end Sgcheck.U.Sweep

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-! ## The projection templates: the table entry -/

theorem cxOK_projs_insert {env : VEnv} {cty defs rules etas kenv shapes fams cap projs} {st st' : St}
    (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st) (hp : StPre st st') (k : Name) (u : Nat)
    (ids : Array (Option Nat))
    (hn : ∀ f, some f ∈ ids.toList → f < st'.s.size ∧ ∃ fe Cs, st'.s.tm f = (fun _ _ => normLvE fe) ∧
      (∃ T, env.HasType u [] (st'.s.tm f 0 0) T) ∧
      (lamSplit fe).1 = Cs ++ [(varsL Cs.length).foldl .app (.const k.getPrefix ((List.range u).map .param))] ∧
      Det env u (lamSplit fe).1 (lamSplit fe).2) :
    CxOK env (cxOf cty defs rules etas kenv shapes fams cap (projs.insert k (u, ids))) st' := by
  have h0 := hx.pre hp
  refine ⟨h0.cty, h0.ds, h0.iota, fun {r u' fns} hpr f hf => ?_, h0.fams, h0.zero, h0.succ, h0.btrue, h0.dbl⟩
  have hpr' : (projs.insert k (u, ids))[r]? = some (u', fns) := hpr
  rw [Std.HashMap.getElem?_insert] at hpr'
  by_cases hk : k = r
  · subst hk
    simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hpr'
    obtain ⟨rfl, rfl⟩ := hpr'
    exact hn f hf
  · have hkb : (k == r) = false := by simpa using hk
    rw [hkb] at hpr'
    exact h0.projs (r := r) (u := u') (fns := fns) hpr' f hf

end Sgcheck.U.Sweep

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem projShapeB_sound {S : Name} {u : Nat} {fe : VExpr} (h : projShapeB S u fe = true) :
    ∃ Cs, (lamSplit fe).1 = Cs ++ [(varsL Cs.length).foldl .app (.const S ((List.range u).map .param))] := by
  unfold projShapeB at h
  split at h
  · cases h
  · rename_i A cs hs
    refine ⟨cs.reverse, ?_⟩
    have := of_decide_eq_true h
    have e : (lamSplit fe).1 = (A :: cs).reverse := by rw [← hs, List.reverse_reverse]
    rw [e, List.reverse_cons, List.length_reverse, this]

theorem projPhase_sound {cfg : Cfg} {st : SwSt} {ts : TSt} {b : SBlock} {env₁ env : VEnv} (hM : MetaK env)
    (hI : ProjInj env (st.cx cfg)) (hcx : CxOK env (st.cx cfg) ts.u) (hso : SOk ts.u)
    (hle : ∀ c ci, env₁.constants c = some ci → env.constants c = some ci) :
    SOk (projPhase cfg st ts b env₁).1.u ∧ StPre ts.u (projPhase cfg st ts b env₁).1.u ∧
      (projPhase cfg st ts b env₁).1.src = ts.src ∧
      CxOK env (cxOf st.cty st.defs st.rules st.etas st.kenv st.shapes st.famL cfg.cap (projPhase cfg st ts b env₁).2.1)
        (projPhase cfg st ts b env₁).1.u := by
  have hcx0 : CxOK env (cxOf st.cty st.defs st.rules st.etas st.kenv st.shapes st.famL cfg.cap st.projs) ts.u := hcx
  unfold projPhase
  split
  · rename_i b' c' hsite
    split
    · rename_i hnn
      split
      · dsimp only
        generalize hid : (List.range (PSite.block b' c').nfields).foldl (projIdStep cfg.km.prof b (PSite.block b' c') env₁) (#[], ts, #[]) = q1
        obtain ⟨ids, ts1, tr1⟩ := q1
        dsimp only
        have hId := projId_fold_sound (kp := cfg.km.prof) b (PSite.block b' c') env₁ hso (List.range (PSite.block b' c').nfields)
          (#[], ts, #[]) hso (StPre.refl _) rfl (fun x hx => by simp at hx)
        rw [hid] at hId
        obtain ⟨hs1, hp1, hsrc1, hids⟩ := hId
        simp only [] at hs1 hp1 hsrc1 hids
        have hcx1 : CxOK env (st.cx cfg) ts1.u := hcx.pre hp1
        have hU : ∀ j, IdOK b.uvars (b.types[0]!).name env₁ ts1 j → LevelsWF b.uvars (ts1.u.s.tm j 0 0) := by
          intro j hj
          obtain ⟨-, fe, h1, h2, -, -⟩ := hj
          rw [h1]; exact levelsWF_normLvE (levelsWFB_sound h2)
        generalize hch : ids.foldl (projChkStep b (st.cx cfg) ts1.u.s.size) (#[], ts1, #[]) = q2
        obtain ⟨ids', ts2, tr2⟩ := q2
        dsimp only
        have hCh := projChk_fold_sound (b := b) hM hI (S := (b.types[0]!).name) (envS := env₁) (U := b.uvars)
          (mark := ts1.u.s.size) rfl hcx1 hU ids.toList (#[], ts1, #[]) hs1 (StPre.refl _) rfl (fun x hx => by simp at hx)
          (fun j hj => hids j hj)
        simp only [Array.foldl_toList] at hCh
        rw [hch] at hCh
        obtain ⟨hs2, hp2, hsrc2, hmem⟩ := hCh
        split
        · refine ⟨hs2, hp1.trans hp2, hsrc2.trans hsrc1, ?_⟩
          refine cxOK_projs_insert hcx0 (hp1.trans hp2) (b.recName 0) b.uvars ids' fun f hf => ?_
          obtain ⟨hm1, hT⟩ := hmem f hf
          have hf1 : some f ∈ ids.toList := by simpa using hm1
          obtain ⟨hlt, fe, h1, -, h3, h4⟩ := hids f hf1
          obtain ⟨Cs, hCs⟩ := projShapeB_sound h4
          refine ⟨Nat.lt_of_lt_of_le hlt hp2.size, fe, Cs, (hp2.tm f hlt).trans h1, ?_, hCs, detB_det hM.ordered hle h3⟩
          rw [hp2.tm f hlt]; exact hT
        · exact ⟨hs2, hp1.trans hp2, hsrc2.trans hsrc1, hcx.pre (hp1.trans hp2)⟩
      · exact ⟨hso, StPre.refl _, rfl, hcx0⟩
    · exact ⟨hso, StPre.refl _, rfl, hcx0⟩
  · exact ⟨hso, StPre.refl _, rfl, hcx0⟩

end Sgcheck.U.Sweep


namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem rulesVAdd_get (dqs : List VDefEq) : ∀ (m : Std.HashMap Name (Array VDefEq)) (r : Name) (i : Nat) (df : VDefEq),
    ((rulesVAdd m dqs).getD r #[])[i]? = some df → (m.getD r #[])[i]? = some df ∨ df ∈ dqs := by
  induction dqs with
  | nil => intro m r i df h; exact Or.inl h
  | cons dq dqs ih =>
    intro m r i df h
    unfold rulesVAdd ShareCommon.shareCommon at h
    rw [List.foldl_cons] at h
    have h' := ih _ r i df h
    rcases h' with h' | h'
    · by_cases hr : vhead (lamBody dq.lhs) = r
      · subst hr
        simp only [Std.HashMap.getD_insert, beq_self_eq_true, ite_true, Array.getElem?_push] at h'
        split at h'
        · rename_i hi; cases h'; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h'
      · simp only [Std.HashMap.getD_insert, show ¬ (vhead (lamBody dq.lhs) == r) = true by simpa using hr] at h'
        exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem rulesVAdd_pres (dqs : List VDefEq) : ∀ (m : Std.HashMap Name (Array VDefEq)) (r : Name) (i : Nat) (df : VDefEq),
    (m.getD r #[])[i]? = some df → ((rulesVAdd m dqs).getD r #[])[i]? = some df := by
  induction dqs with
  | nil => intro m r i df h; exact h
  | cons dq dqs ih =>
    intro m r i df h
    unfold rulesVAdd ShareCommon.shareCommon; rw [List.foldl_cons]
    apply ih
    by_cases hr : vhead (lamBody dq.lhs) = r
    · subst hr
      simp only [Std.HashMap.getD_insert, beq_self_eq_true, ite_true, Array.getElem?_push]
      have : i ≠ (m.getD (vhead (lamBody dq.lhs)) #[]).size := by
        intro hi; rw [hi] at h; simp at h
      rw [ite_eq_right this]; exact h
    · simp only [Std.HashMap.getD_insert, show ¬ (vhead (lamBody dq.lhs) == r) = true by simpa using hr]
      exact h


theorem etaFold_get (cfg : Cfg) (st : SwSt) (ctyI : Std.HashMap Name (Nat × Nat))
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (dqs : List VDefEq) :
    ∀ (g : EtaSt) (k : Name) (df : VDefEq),
    ((dqs.foldl (plainEtaStep cfg st ctyI rules) g).etasV[k]? = some df →
      g.etasV[k]? = some df ∨ (df ∈ dqs ∧ vhead (lamBody df.rhs) = k)) ∧
    ((∀ dq ∈ dqs, vhead (lamBody dq.rhs) ≠ k) → g.etasV[k]? = some df →
      (dqs.foldl (plainEtaStep cfg st ctyI rules) g).etasV[k]? = some df) := by
  induction dqs with
  | nil => intro g k df; exact ⟨fun h => Or.inl h, fun _ h => h⟩
  | cons dq dqs ih =>
    intro g k df
    simp only [List.foldl_cons]
    obtain ⟨i1, i2⟩ := ih (plainEtaStep cfg st ctyI rules g dq) k df
    refine ⟨fun h => ?_, fun hne h => ?_⟩
    · rcases i1 h with h' | h'
      · by_cases hk : vhead (lamBody dq.rhs) = k
        · simp only [plainEtaStep] at h'
          rw [Std.HashMap.getElem?_insert] at h'
          simp only [hk, beq_self_eq_true, ite_true] at h'
          cases h'; exact Or.inr ⟨List.mem_cons_self .., hk⟩
        · simp only [plainEtaStep] at h'
          rw [Std.HashMap.getElem?_insert] at h'
          simp only [show ¬ (vhead (lamBody dq.rhs) == k) = true by simpa using hk] at h'
          exact Or.inl h'
      · exact Or.inr ⟨List.mem_cons_of_mem _ h'.1, h'.2⟩
    · apply i2 (fun d hd => hne d (List.mem_cons_of_mem _ hd))
      simp only [plainEtaStep]
      rw [Std.HashMap.getElem?_insert]
      simp only [show ¬ (vhead (lamBody dq.rhs) == k) = true by simpa using hne dq (List.mem_cons_self ..)]
      exact h

theorem plainEtas_head {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {b : SBlock}
    {dq : VDefEq} (hd : dq ∈ plainEtas kp tys b) : vhead (lamBody dq.rhs) ∈ plainNames b := by
  unfold plainEtas at hd
  split at hd
  · cases hd
  have hmem : ∀ c : SCtor, b.etaCtor? kp = some c → c.name ∈ plainNames b := by
    intro c hc
    obtain ⟨t, ht, -, -, hct, -⟩ := BlockModel.etaCtor_spec hc
    simp [plainNames, SBlock.ctors, ht, hct]
  unfold SBlock.etaRules at hd
  simp only [List.mem_append, Option.mem_toList] at hd
  rcases hd with (hd | hd) | hd
  rotate_right
  · obtain ⟨j, -, hM⟩ := List.mem_filterMap.1 hd
    obtain ⟨c, hc⟩ : ∃ c, b.etaCtorM? kp j = some c := by
      cases h : b.etaCtorM? kp j with
      | none => simp [SBlock.etaRuleM, h] at hM
      | some c => exact ⟨c, rfl⟩
    obtain ⟨-, hj, -, hcs, -⟩ := BlockModel.etaCtorM_spec hc
    rw [BlockModel.etaRuleM_eq hc] at hM
    obtain rfl := Option.some.inj hM
    dsimp only [BlockModel.ruleM]
    rw [vhead_lamBody_lamTel]
    have hct : c ∈ (b.types[j]!).ctors := by rw [show (b.types[j]!).ctors = BlockSem.ctorsOf b j from rfl, hcs]; simp
    have htm : b.types[j]! ∈ b.types := by rw [getElem!_pos b.types j hj]; exact List.getElem_mem hj
    have : c ∈ b.ctors := List.mem_flatMap.2 ⟨_, htm, hct⟩
    simp only [plainNames, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨c, this, rfl⟩)
  · unfold SBlock.etaRuleS at hd
    cases hc : b.etaCtor? kp with
    | none => simp [hc] at hd
    | some c =>
      simp [hc] at hd
      subst hd
      rw [vhead_lamBody_lamTel]; exact hmem c hc
  · unfold SBlock.etaRule at hd
    cases hc : b.etaCtor? kp with
    | none => simp [hc] at hd
    | some c =>
      simp [hc] at hd
      subst hd
      rw [vhead_lamBody_lamTel]; exact hmem c hc

theorem plainNames_sub {kp : Soulgem.Spec.KProfile} (b : SBlock) {c : Name} (hc : c ∈ plainNames b) :
    c ∈ (typeConsts b ++ ctorConsts b ++ recConsts kp b).map (·.1) := by
  unfold plainNames at hc
  simp only [List.mem_append] at hc
  simp only [List.map_append, List.mem_append]
  rcases hc with (hc | hc) | hc
  · left; left; simpa [BlockModel.typeConsts, List.map_map] using hc
  · left; right; simpa [BlockModel.ctorConsts, List.map_map] using hc
  · right; simpa [BlockModel.recConsts, List.map_map] using hc

theorem dsNow_grow {st stF : SwSt}
    (hr : ∀ (r : Name) (i : Nat) (df : VDefEq), (st.rulesV.getD r #[])[i]? = some df → (stF.rulesV.getD r #[])[i]? = some df)
    (he : ∀ (k : Name) (df : VDefEq), st.etasV[k]? = some df → stF.etasV[k]? = some df) (hd : stF.dfsV = st.dfsV) :
    ∀ c df, st.dsNow c = some df → ∃ c', stF.dsNow c' = some df := by
  intro c df h
  refine ⟨c, ?_⟩
  unfold SwSt.dsNow at h ⊢
  split at h
  · rename_i r i; exact hr r i df h
  · rename_i r i; exact hr r i df h
  · rename_i k; exact he k df h
  · rename_i hn; rw [hd]; exact h

theorem plainBlock_pass {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {b : SBlock}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false)) (hsp : spP.Inv E)
    (hbk : buildK cfg.km.prof linkFuel st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps nps tys = some b)
    (hrow : (plainBlock cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys b).1 = true) :
    ∃ env' envπ env₁ env₂, (∃ ax, AdmitsKT cfg.km ax (baseU cfg.km.prof) E envP rec) ∧
      PlainPrem cfg.km (baseU cfg.km.prof) E envP env env' envπ rec lps nps tys recs linkFuel b ∧ plainRefusedB cfg.km.prof tys b = true ∧
      b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧ Typed env₂ (plainGen cfg.km.prof tys b) envπ ∧
      SwInv cfg (plainBlock cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys b).2.1 envπ ∧
      (((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)).all (!isLitVB ·) = true) ∧
      (st.litOn = true → blockFreeB cfg.km.prof b = true) ∧ env ≤ envπ ∧ (∀ c, c ∉ plainNames b → envπ.constants c = env.constants c) ∧
      (∀ s, litName s ∉ plainNames b ∧ litNameQ s ∉ plainNames b ∧ litNameV s ∉ plainNames b) ∧
      StPre st.ts.u (plainBlock cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys b).2.1.ts.u ∧
      (st.ts.src.size = cfg.srcBase → SStore.Ext st.ts.src (plainBlock cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys b).2.1.ts.src ∧
        (plainBlock cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys b).2.1.ts.src.size = cfg.srcBase) := by
  unfold plainBlock at hrow ⊢
  rcases hadd : b.add cfg.km.prof { st with ts := (letPhase cfg st lps tys b).2.1 }.env with _ | senv₁
  · simp only [hadd] at hrow; exact absurd hrow (by simp)
  simp only [hadd, Bool.and_eq_true] at hrow ⊢
  obtain ⟨⟨⟨⟨⟨hS, hN⟩, hF⟩, hL⟩, hW⟩, hG⟩ := hrow
  obtain ⟨⟨hg1, hio⟩, hge⟩ := hG
  have hRef : plainRefusedB cfg.km.prof tys b = true := genConsts_ok_mono _ _ hg1
  obtain ⟨⟨hNa, hNd⟩, hV⟩ := hN
  obtain ⟨env', env₁, env₂, ⟨ax, hA⟩, hPrem, hadd', hw1, hw2, hCE, hinv1, hsb1, hpl, hxl⟩ :=
    plain_prem R hsp hbk hS hNa hNd hV hW hL hRef
  have hP := R.P
  obtain ⟨e1, e2, e3, h1, h2, h3, hen⟩ := BlockModel.add_spec hadd'
  obtain rfl : env₁ = e1 := (Option.some.inj (h1.symm.trans hw1)).symm
  obtain rfl : env₂ = e2 := (Option.some.inj (h2.symm.trans hw2)).symm
  have hSt : ∀ done envX, done <+: plainGen cfg.km.prof tys b → Typed env₂ done envX → CheckEnvKR cfg.km envX rec := fun done envX hp hT =>
    Or.inr (Or.inr (Or.inl ⟨_, E, envP, env, env', plainEnvK cfg.km.prof tys b env', env₁, env₂, lps, nps, tys, recs, linkFuel, b, done,
      hA, hPrem, hRef, hw1, hw2, hp, hT⟩))
  have hle12 : env ≤ env₂ := (addFold_spec (by rwa [BlockModel.withTypes_eq] at hw1)).2.2.1.trans (addFold_spec hw2).2.2.1
  have hcs : ∀ c ∈ typeConsts b ++ ctorConsts b, env₂.constants c.1 = some c.2 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact addFold_le hw2 (withTypes_get hw1 c hc)
    · exact addFold_get _ hw2 c hc
  obtain ⟨hcxA, hsoA, hpA, hsrcA⟩ := cxOK_addTyAll hle12 (typeConsts b ++ ctorConsts b) _ st.cty hinv1.cx hinv1.su hcs
  let st1 : SwSt := { st with ts := (letPhase cfg st lps tys b).2.1 }
  let g0 : GenSt := { ts := (addTyAll st1.ts st.cty (typeConsts b ++ ctorConsts b)).1, cty := (addTyAll st1.ts st.cty (typeConsts b ++ ctorConsts b)).2, ok := plainRefusedB cfg.km.prof tys b, tr := #[] }
  have hT1 := genConsts_sound (st := st1) hP R.PI (shapes := plainShapesNo cfg.km.prof st1 b) (kind := "rec") (gensAll := plainGen cfg.km.prof tys b) (env₂ := env₂) hSt
    (recConsts cfg.km.prof b) g0 [] Typed.nil (by simp [plainGen, constGens]) h3 (hcxA.congr rfl rfl rfl rfl) hsoA
    (by rw [hsrcA]; exact hinv1.src) hg1
  obtain ⟨hTc, hcx3, hso3, hsrc3, hpre3, hsrceq3⟩ := hT1
  have pf1 : constGens (recConsts cfg.km.prof b) <+: plainGen cfg.km.prof tys b := by
    simp only [plainGen, List.append_assoc]; exact List.prefix_append _ _
  have hE3 : CheckEnvKR cfg.km e3 rec := hSt _ _ pf1 hTc
  have hT2 := genRules_sound (cx := st1.cxL cfg (plainG1 cfg st1 tys b).cty (plainShapesNo cfg.km.prof st1 b) st1.rules st1.etas)
    (ts := (plainG1 cfg st1 tys b).ts) (kind := "iota") hP hE3 (fun {r u fns} hp => R.PI e3 hE3 hp) hcx3 hso3
    (dqs := iotaList cfg.km.prof b) hio
  have henv' : env' = (iotaList cfg.km.prof b).foldl VEnv.addDefEq e3 := by rw [hen]; exact iotaFold_eq b e3
  have hcons : ∀ c ci, senv₁.constants c = some ci → env'.constants c = some ci :=
    add_cons_mono hadd hadd' (fun c ci hc => hinv1.le.cons hc)
  have hdf : ∀ dq ∈ iotaList cfg.km.prof b, env'.defeqs dq := fun dq hdq => by
    rw [henv']; exact foldl_addDefEq_new _ hdq
  have hle3 : e3 ≤ env' := by rw [henv']; exact BlockModel.foldl_addDefEq_le _ _
  have hT2' : Typed e3 (ruleGens (iotaList cfg.km.prof b)) env' := by rw [henv']; exact hT2
  have hTc2 : Typed env₂ (constGens (recConsts cfg.km.prof b) ++ ruleGens (iotaList cfg.km.prof b)) env' := hTc.append hT2'
  have hO' : env'.Ordered := (R.P.1 _ ⟨rec, hSt _ _ (by
    simp only [plainGen, List.append_assoc]; exact (List.prefix_append_right_inj _).2 (List.prefix_append _ _)) hTc2⟩).ordered
  have hT3 := iotaSlots_sound (envR := senv₁) (envF := env') (cty := (plainG1 cfg st1 tys b).cty) (defs := st.defs)
    (etas := st.etas) (kenv := st.kenv) (shapes := plainShapesNo cfg.km.prof st1 b) (fams := st.famL) (cap := cfg.cap)
    (projs := st.projs) (dqs := iotaList cfg.km.prof b) hdf (fun dq _ hd => detB_det hO' hcons hd)
    ((plainG1 cfg st1 tys b).ts, st1.rules, #[]) (hcx3.mono hle3) hso3
  obtain ⟨hcx4, hso4, hpre4, hsrc4⟩ := hT3
  have hpg : piGen cfg.km.prof tys (RBlock.plain b) = [] := (plainRefusedB_sound hRef).2
  have hCEe : ∀ k, k < (plainEtas cfg.km.prof tys b).length → ∀ e, Typed env' (ruleGens ((plainEtas cfg.km.prof tys b).take k)) e →
      CheckEnvKR cfg.km e rec := by
    intro k _ e hT
    refine hSt _ _ ?_ (hTc2.append hT)
    have pk : ruleGens ((plainEtas cfg.km.prof tys b).take k) <+: ruleGens (plainEtas cfg.km.prof tys b) := by
      unfold ruleGens; rw [List.map_take]; exact List.take_prefix _ _
    simp only [plainGen, List.append_assoc]
    exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (pk.trans (List.prefix_append _ _)))
  have hT4 := plainEta_sound (cfg := cfg) (st := st1) (rec := rec) hP R.PI (ctyI := (plainG1 cfg st1 tys b).cty)
    (rules := (plainSlots cfg st1 senv₁ tys b).2.1) (plainEtas cfg.km.prof tys b)
    { ts := (plainSlots cfg st1 senv₁ tys b).1, etas := st1.etas, etasV := st1.etasV, ok := true, tr := #[] } env'
    (hcx4.congr rfl rfl rfl rfl) hso4 (fun _ h => nomatch h) hCEe hge
  have hfoldE : plainEnvK cfg.km.prof tys b env' = (plainEtas cfg.km.prof tys b).foldl VEnv.addDefEq env' := by
    unfold plainEnvK plainEtas SBlock.addEta; split <;> simp
  have hTall : Typed env₂ (plainGen cfg.km.prof tys b) (plainEnvK cfg.km.prof tys b env') := by
    rw [hfoldE]; unfold plainGen; rw [hpg, List.append_nil]
    simpa [List.append_assoc] using hTc2.append hT4.1
  refine ⟨env', plainEnvK cfg.km.prof tys b env', env₁, env₂, ⟨ax, hA⟩, hPrem, hRef, hw1, hw2, hTall, ?_⟩
  obtain ⟨hcx5, hso5, hpre5, hsrc5⟩ := hT4.2
  have hCEπ : CheckEnvKR cfg.km (plainEnvK cfg.km.prof tys b env') rec := hSt _ _ (List.prefix_refl _) hTall
  have hMπ : MetaK (plainEnvK cfg.km.prof tys b env') := R.P.1 _ ⟨rec, hCEπ⟩
  have hleπ : env ≤ plainEnvK cfg.km.prof tys b env' := (add_le hadd').trans (plainEnvK_le tys b env')
  have hconsπ : ∀ c, (plainEnvK cfg.km.prof tys b env').constants c = env'.constants c := fun c => by rw [plainEnvK_constants]
  have hsenv : ∀ c ∈ plainNames b, ∃ v, senv₁.constants c = some v := by
    intro c hc
    obtain ⟨v, hv⟩ := plain_added hadd hc
    exact ⟨v, by rwa [addEta_constants] at hv⟩
  have hnoneN : ∀ c ∈ plainNames b, env.constants c = none := fun c hc =>
    absent_of_check R.inv.dom hNa c (plainNames_sub b hc)
  obtain ⟨-, -, -, -, -, -, -, -, -, hLitG, -⟩ := hPrem
  have hlitN : ∀ s, litName s ∉ plainNames b ∧ litNameQ s ∉ plainNames b ∧ litNameV s ∉ plainNames b := by
    intro s
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hLitG _ (plainNames_sub b h); simp [IsLitNameG, litName] at this
    · have := hLitG _ (plainNames_sub b h); simp [IsLitNameG, litNameQ] at this
    · have := List.all_eq_true.1 hV _ (plainNames_sub b h); simp [isLitVB, litNameV] at this
  have hconN : ∀ c ∈ plainNames b, ∃ v, (plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b).ix.con.find? c = some v ∧
      (plainEnvK cfg.km.prof tys b env').constants c = some v := by
    intro c hc
    obtain ⟨v, hv⟩ := hsenv c hc
    refine ⟨v, ?_, by rw [hconsπ]; exact hcons c v hv⟩
    simp only [plainSt2]
    rw [conAdd_find?, ite_eq_left hc, plainEnvK_constants, hv]; rfl
  have hhd : ∀ dq ∈ plainEtas cfg.km.prof tys b, vhead (lamBody dq.rhs) ∈ plainNames b := fun dq hd =>
    plainEtas_head hd
  have hrulesπ : ∀ df ∈ iotaList cfg.km.prof b ++ plainEtas cfg.km.prof tys b, (plainEnvK cfg.km.prof tys b env').defeqs df := fun df hd =>
    plainK_defeqs hadd' hd
  have hrul : ∀ (r : Name) (i : Nat) (df : VDefEq),
      ((rulesVAdd st1.rulesV (iotaList cfg.km.prof b ++ plainEtas cfg.km.prof tys b)).getD r #[])[i]? = some df →
      (plainEnvK cfg.km.prof tys b env').defeqs df := by
    intro r i df h
    rcases rulesVAdd_get _ _ r i df h with h | h
    · exact hleπ.2 (hinv1.rul r i df h)
    · exact hrulesπ df h
  have hetaV : ∀ (k : Name) (df : VDefEq), (plainEtaG cfg st1 senv₁ tys b).etasV[k]? = some df →
      st1.etasV[k]? = some df ∨ (df ∈ plainEtas cfg.km.prof tys b ∧ vhead (lamBody df.rhs) = k) := fun k df h =>
    (etaFold_get cfg st1 (plainG1 cfg st1 tys b).cty (plainSlots cfg st1 senv₁ tys b).2.1 (plainEtas cfg.km.prof tys b) _ k df).1 h
  have heta : ∀ (k : Name) (df : VDefEq), (plainEtaG cfg st1 senv₁ tys b).etasV[k]? = some df →
      (plainEnvK cfg.km.prof tys b env').defeqs df := by
    intro k df h
    rcases hetaV k df h with h | h
    · exact hleπ.2 (hinv1.eta k df h)
    · exact hrulesπ df (List.mem_append_right _ h.1)
  have hetaK : ∀ k, ((plainEtaG cfg st1 senv₁ tys b).etasV[k]?).isSome → ((plainEnvK cfg.km.prof tys b env').constants k).isSome := by
    intro k hk
    obtain ⟨df, hdf'⟩ := Option.isSome_iff_exists.1 hk
    rcases hetaV k df hdf' with h | h
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hinv1.etaKeys k (by rw [h]; rfl))
      exact Option.isSome_iff_exists.2 ⟨ci, hleπ.1 hci⟩
    · obtain ⟨v, hv⟩ := hsenv k (h.2 ▸ hhd df h.1)
      exact Option.isSome_iff_exists.2 ⟨v, by rw [hconsπ]; exact hcons k v hv⟩
  have hds : ∀ c df, st1.dsNow c = some df → ∃ c', (plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b).dsNow c' = some df := by
    refine dsNow_grow (fun r i df h => rulesVAdd_pres _ st1.rulesV r i df h) (fun k df h => ?_) rfl
    refine (etaFold_get cfg st1 (plainG1 cfg st1 tys b).cty (plainSlots cfg st1 senv₁ tys b).2.1 (plainEtas cfg.km.prof tys b) _ k df).2
      (fun dq hd hk => ?_) h
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hinv1.etaKeys k (by rw [h]; rfl))
    rw [← hk, hnoneN _ (hhd dq hd)] at hci; cases hci
  have hconF : ∀ c, c ∉ plainNames b →
      (plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b).ix.con.find? c = st1.ix.con.find? c := by
    intro c hc
    show (conAdd _ _ _).find? c = _
    rw [conAdd_find?, ite_eq_right hc]; rfl
  have hfrN : ∀ c, c ∉ plainNames b → (plainEnvK cfg.km.prof tys b env').constants c = env.constants c := by
    intro c hc
    have := plain_frame hadd' hc
    rw [addEta_constants] at this
    rw [hconsπ]; exact this
  have hx5 : CxOK (plainEnvK cfg.km.prof tys b env') (cxOf (plainG1 cfg st1 tys b).cty st1.defs (plainSlots cfg st1 senv₁ tys b).snd.fst
      (plainEtaG cfg st1 senv₁ tys b).etas st1.kenv st1.shapes st1.famL cfg.cap st1.projs) (plainEtaG cfg st1 senv₁ tys b).ts.u := by
    rw [hfoldE]; exact hcx5
  have hcsN : ∀ c ∈ (plainNames b).filterMap (fun nm =>
      ((plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b).ix.con.find? nm).map (nm, ·)),
      (plainEnvK cfg.km.prof tys b env').constants c.1 = some c.2 := by
    intro c hc
    obtain ⟨nm, hnm, hh⟩ := List.mem_filterMap.1 hc
    obtain ⟨v, hv1, hv2⟩ := hconN nm hnm
    rw [hv1] at hh
    simp only [Option.map_some, Option.some.injEq] at hh
    subst hh; exact hv2
  obtain ⟨hx6, hso6, hpre6, hsrc6⟩ := cxOK_addTyAll VEnv.LE.rfl _ (plainEtaG cfg st1 senv₁ tys b).ts (plainG1 cfg st1 tys b).cty hx5 hso5 hcsN
  have hP2 := projPhase_sound (cfg := cfg) (st := plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b)
    (ts := (plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b).ts)
    (b := b) (env₁ := senv₁) hMπ (fun {r u fns} hp => R.PI _ hCEπ hp) hx6 hso6
    (fun c ci h => by rw [hconsπ]; exact hcons c ci h)
  obtain ⟨hsoF, hpreF, hsrcF, hcxF⟩ := hP2
  have hsrcT : (projPhase cfg (plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b)
      (plainSt2 cfg st1 ⟨.inductDecl lps nps tys false, recs⟩ senv₁ tys b).ts b senv₁).1.src.Inv := by
    rw [hsrcF]
    have := hsrc6.trans (hsrc5.trans (hsrc4.trans (hsrceq3.trans hsrcA)))
    have h := hinv1.src; rw [← this] at h; exact h
  refine ⟨blockTables_inv (plainNames b) hinv1 hleπ hcxF hsoF hsrcT rfl rfl rfl rfl hconF hconN hfrN hnoneN hlitN hrul heta hetaK hds, hV, fun hl => ?_, hleπ, hfrN, hlitN, ?_, fun hz => ?_⟩
  · rw [hl] at hF; simpa using hF
  · exact hpl.trans (hpA.trans (hpre3.trans (hpre4.trans (hpre5.trans (hpre6.trans hpreF)))))
  · have hs := hsrcF.trans (hsrc6.trans (hsrc5.trans (hsrc4.trans (hsrceq3.trans hsrcA))))
    obtain ⟨e1, e2⟩ := hxl hz
    exact ⟨by rw [hs]; exact e1, by rw [hs]; exact e2⟩

end Sgcheck.U.Sweep
