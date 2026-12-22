module

public import Sgcheck.U.Sound
import all Init.Prelude
import all Init.Data.Nat.Bitwise.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Raw

@[expose] public section

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK.NatOps

section
variable {env : VEnv} {U : Nat}

def NatQ (n j : Nat) (st : St) : Prop :=
  j < st.s.size ∧ (∀ L k, st.s.tm j L k = Soulgem.Spec.natB n) ∧ st.s.lvl j = 0 ∧ st.s.rng j = 0

theorem NatQ.ext {n j : Nat} {st st' : St} (h : st.Ext st') (hq : NatQ n j st) : NatQ n j st' :=
  ⟨h.lt hq.1, fun L k => by rw [h.store.tm _ hq.1]; exact hq.2.1 L k, by rw [h.store.lvl _ hq.1]; exact hq.2.2.1,
    by rw [h.store.rng _ hq.1]; exact hq.2.2.2⟩

theorem ok_insert_nat {st : St} {n i : Nat} (hS : StOK env U st) (hq : NatQ n i st) :
    Ok env U (modify fun st : St => let m := st.nat; let l := st.lit; let st := { st with nat := {}, lit := {} }
      { st with nat := m.insert n i, lit := l.insert i n }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, fun hm => ?_, fun hm => ?_⟩,
    ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  · rw [Std.HashMap.getElem?_insert] at hm
    split at hm
    · rename_i heq
      obtain rfl := beq_iff_eq.1 heq
      cases hm; exact hq
    · exact hS.nat hm
  · rw [Std.HashMap.getElem?_insert] at hm
    split at hm
    · rename_i heq
      obtain rfl := beq_iff_eq.1 heq
      cases hm; exact hq
    · exact hS.lit hm

theorem ok_intern_lr {st : St} {x : Node} (hS : StOK env U st) (hx : x.Below st.s.size) :
    Ok env U (M.intern x) st (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = x.normLv.denote st.s.v L k) ∧
      st'.s.lvl j = x.normLv.level st'.s.lv ∧ st'.s.rng j = x.normLv.range st'.s.r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Store.intern_full hS.store x hx
  exact ok_onStore hS (p := ((st.s.intern x).2, (st.s.intern x).1)) (by cases st.s.intern x; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4, h5, h6⟩

theorem ok_intern_const0 {st : St} (c : Name) (hS : StOK env U st) :
    Ok env U (M.intern (.const c [])) st (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = .const c []) ∧
      st'.s.lvl j = 0 ∧ st'.s.rng j = 0) :=
  ok_weaken (ok_intern_lr hS trivial) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩

theorem ok_intern_app {st : St} {f a : Nat} (hS : StOK env U st) (hf : f < st.s.size) (ha : a < st.s.size) :
    Ok env U (M.intern (.app f a)) st (fun j st' => j < st'.s.size ∧
      (∀ L k, st'.s.tm j L k = .app (st.s.tm f L k) (st.s.tm a L k)) ∧
      st'.s.lvl j = max (st.s.lvl f) (st.s.lvl a) ∧ st'.s.rng j = max (st.s.rng f) (st.s.rng a)) := by
  refine ok_weaken (ok_intern_lr hS ⟨hf, ha⟩) fun j st' _ hE ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ?_, ?_⟩
  · rw [h3]; show max (st'.s.lvl f) (st'.s.lvl a) = _; rw [hE.store.lvl _ hf, hE.store.lvl _ ha]
  · rw [h4]; show max (st'.s.rng f) (st'.s.rng a) = _; rw [hE.store.rng _ hf, hE.store.rng _ ha]

theorem ok_natSet {st : St} {n : Nat} {m : M Nat} (hS : StOK env U st) (hm : Ok env U m st (NatQ n)) :
    Ok env U (M.natSet n m) st (NatQ n) := by
  unfold M.natSet
  exact ok_bind _ hm fun i st2 hS2 _ hq =>
    ok_bind _ (ok_insert_nat hS2 hq) fun _ st3 hS3 hE3 _ => ok_pure _ hS3 (hq.ext hE3)

theorem ok_natB {st : St} (hS : StOK env U st) (n : Nat) : Ok env U (M.natB n) st (NatQ n) := by
  unfold M.natB
  split
  · exact ok_weaken (ok_ofV hS _) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, fun L k => (h2 L k).trans (normLvE_natB n), h3, Nat.le_zero.1 (h4 0 (Soulgem.SpecK.natB_closed n))⟩
  · exact ok_weaken (ok_intern_lr hS trivial) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩

theorem ok_natBV {st : St} (hS : StOK env U st) (n : Nat) :
    Ok env U (M.natB n) st (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = normLvE (Soulgem.Spec.natB n)) ∧
      st'.s.lvl j = 0 ∧ ∀ m, (Soulgem.Spec.natB n).ClosedN m → st'.s.rng j ≤ m) :=
  ok_weaken (ok_natB hS n) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, fun L k => (h2 L k).trans (normLvE_natB n).symm, h3, fun m _ => by rw [h4]; exact Nat.zero_le m⟩

theorem ok_succNode {st : St} {a m : Nat} (hS : StOK env U st) (ha : NatQ m a st) :
    Ok env U (do let s ← M.intern (.const ``Nat.succ []); M.intern (.app s a)) st
      (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = Soulgem.Spec.natSuccV (Soulgem.Spec.natB m)) ∧
        st'.s.lvl j = 0 ∧ st'.s.rng j = 0) := by
  refine ok_bind _ (ok_intern_const0 _ hS) fun s st1 hS1 hE1 hs => ?_
  have ha1 := ha.ext hE1
  refine ok_weaken (ok_intern_app hS1 hs.1 ha1.1) fun j st2 _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, fun L k => ?_, ?_, ?_⟩
  · rw [h2, hs.2.1, ha1.2.1]; rfl
  · rw [h3, hs.2.2.1, ha1.2.2.1]; rfl
  · rw [h4, hs.2.2.2, ha1.2.2.2]; rfl

theorem ok_natGo : ∀ (f : Nat) {st : St} (n : Nat), StOK env U st → Ok env U (M.natGo f n) st (NatQ n)
  | 0, _, n, hS => ok_natB hS n
  | f + 1, st, n, hS => by
    unfold M.natGo
    refine ok_bind _ (ok_get hS) fun a st1 hS1 _ ha => ?_
    subst ha
    split
    · rename_i i hi; exact ok_pure _ hS1 (hS1.nat hi)
    refine ok_natSet hS1 ?_
    split
    · subst n
      exact ok_weaken (ok_intern_const0 _ hS1) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩
    rename_i hn0
    split
    · rename_i hlt
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ok_bind _ (ok_natGo f (m + 1 - 1) hS1) fun a st2 hS2 _ ha => ?_
      refine ok_weaken (ok_succNode hS2 ha) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, fun L k => ?_, h3, h4⟩
      rw [h2, Soulgem.SpecK.natB_lt hlt, Soulgem.SpecK.natB_lt (by omega)]; rfl
    rename_i hge
    refine ok_bind _ (ok_natGo f (n / 2) hS1) fun a st2 hS2 _ ha => ?_
    refine ok_bind _ (ok_ofV hS2 Soulgem.Spec.dblV) fun d st3 hS3 hE3 hd => ?_
    have ha3 := ha.ext hE3
    refine ok_bind _ (ok_intern_app hS3 hd.1 ha3.1) fun x st4 hS4 hE4 hx => ?_
    have hxq : x < st4.s.size ∧ (∀ L k, st4.s.tm x L k = .app Soulgem.Spec.dblV (Soulgem.Spec.natB (n / 2))) ∧
        st4.s.lvl x = 0 ∧ st4.s.rng x = 0 :=
      ⟨hx.1, fun L k => by rw [hx.2.1, hd.2.1, normLvE_dblV, ha3.2.1],
        by rw [hx.2.2.1, hd.2.2.1, ha3.2.2.1]; rfl,
        by rw [hx.2.2.2, Nat.le_zero.1 (hd.2.2.2 0 Soulgem.SpecK.dblV_closed), ha3.2.2.2]; rfl⟩
    have hb := Soulgem.SpecK.natB_ge (n := n) (by omega)
    split
    · rename_i hev
      exact ok_pure _ hS4 ⟨hxq.1, fun L k => by rw [hxq.2.1, hb, if_pos hev], hxq.2.2⟩
    · rename_i hod
      refine ok_bind _ (ok_intern_const0 _ hS4) fun s st5 hS5 hE5 hs => ?_
      refine ok_weaken (ok_intern_app hS5 hs.1 (hE5.lt hxq.1)) fun _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, fun L k => ?_, ?_, ?_⟩
      · rw [h2, hs.2.1, hE5.store.tm _ hxq.1, hxq.2.1, hb, if_neg hod]; rfl
      · rw [h3, hs.2.2.1, hE5.store.lvl _ hxq.1, hxq.2.2.1]; rfl
      · rw [h4, hs.2.2.2, hE5.store.rng _ hxq.1, hxq.2.2.2]; rfl

theorem ok_natC {st : St} (hS : StOK env U st) (n : Nat) :
    Ok env U (M.natC n) st (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = normLvE (Soulgem.Spec.natB n)) ∧
      st'.s.lvl j = 0 ∧ ∀ m, (Soulgem.Spec.natB n).ClosedN m → st'.s.rng j ≤ m) :=
  ok_weaken (show Ok env U (M.natC n) st (NatQ n) by
      unfold M.natC; split
      · exact ok_natGo (n + 1) n hS
      · exact ok_natB hS n)
    fun _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, fun L k => (h2 L k).trans (normLvE_natB n).symm, h3, fun m _ => by rw [h4]; exact Nat.zero_le m⟩

theorem stepVal?_rhsB {q : NatStep} {v : Nat} (h : M.stepVal? q = some v) : q.rhsB = Soulgem.Spec.natB v := by
  cases q <;> simp only [M.stepVal?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem ok_rhsC {st : St} (hS : StOK env U st) (q : NatStep) :
    Ok env U (M.rhsC q) st (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = normLvE q.rhsB) ∧
      st'.s.lvl j = 0 ∧ ∀ n, q.rhsB.ClosedN n → st'.s.rng j ≤ n) := by
  unfold M.rhsC
  split
  · rename_i v hv; rw [stepVal?_rhsB hv]; exact ok_natC hS v
  · exact ok_ofV hS _

end
end Sgcheck.U
