import Sgcheck.U.Src

/-! # Lowering a source term out of binders it does not use

A node met under binders it never mentions is the same term as one in an outer context, lifted: `liftE d e' k`.
The translator translates `e'` once, out there, and lifts its image (`TM.tr`), so the lifted copies a `let`
substitution makes (`sinst` under binders) share one translation. `slowerGo` computes `e'` on ids and refuses a
variable in the lowered window or a projection (`TrK`'s projection premises read `inferK` in the context, which the
weakening lemma does not cover). It allocates nothing for an unchanged node (`smkEq`), so a decoder record is never
copied, and a node closed below the cutoff is checked once, at key `(0, i, 0)`. -/

namespace Sgcheck.U
open Lean Soulgem.SpecK

/-- Node `i` (which is `x0`) rebuilt as `x`: `i` itself when nothing changed. -/
@[inline] def smkEq (i : Nat) (x0 x : SNode) : SOpM Nat := if x = x0 then pure i else smk x

/-- `liftE d · k` inverted on id `i`: `some j` with `liftE d (tm j) k = tm i` and no projection in `tm j`; `none` at a
variable in `[k, k + d)` or a projection. Memo by `(d, i, k)` in the third component. -/
def slowerGo (d i k : Nat) : SOpM (Option Nat) := do
  let r ← srd (·.1.rng i)
  if h : d + k ≠ 0 ∧ r ≤ k then
    let o ← slowerGo 0 i 0
    return o
  if let some j := (← srd (·.2.2[(d, i, k)]?)) then return some j
  let o ← (match (← srd (·.1.nodes[i]?)) with
    | some (.bvar b) =>
      if k ≤ b ∧ b < k + d then pure none
      else do let j ← smkEq i (.bvar b) (.bvar (if b < k then b else b - d)); pure (some j)
    | some (.app f a) =>
      if hb : f < i ∧ a < i then do
        let some f' ← slowerGo d f k | pure none
        let some a' ← slowerGo d a k | pure none
        let j ← smkEq i (.app f a) (.app f' a'); pure (some j)
      else throw ()
    | some (.lam x t b bi) =>
      if hb : t < i ∧ b < i then do
        let some t' ← slowerGo d t k | pure none
        let some b' ← slowerGo d b (k + 1) | pure none
        let j ← smkEq i (.lam x t b bi) (.lam x t' b' bi); pure (some j)
      else throw ()
    | some (.pi x t b bi) =>
      if hb : t < i ∧ b < i then do
        let some t' ← slowerGo d t k | pure none
        let some b' ← slowerGo d b (k + 1) | pure none
        let j ← smkEq i (.pi x t b bi) (.pi x t' b' bi); pure (some j)
      else throw ()
    | some (.letE x t w b nd) =>
      if hb : t < i ∧ w < i ∧ b < i then do
        let some t' ← slowerGo d t k | pure none
        let some w' ← slowerGo d w k | pure none
        let some b' ← slowerGo d b (k + 1) | pure none
        let j ← smkEq i (.letE x t w b nd) (.letE x t' w' b' nd); pure (some j)
      else throw ()
    | some (.proj S f x) =>
      if hb : x < i then do
        let some x' ← slowerGo d x k | pure none
        let j ← smkEq i (.proj S f x) (.proj S f x'); pure (some j)
      else throw ()
    | some (.sort _) | some (.const ..) | some (.lit _) => pure (some i)
    | none => throw () : SOpM (Option Nat))
  if let some j := o then modify fun (s, m, l) => (s, m, l.insert (d, i, k) j)
  return o
termination_by 2 * i + min (d + k) 1
decreasing_by all_goals omega

/-! ## Specification -/

/-- The lowering memo's entries are right. -/
def MemoW (s : SStore) (l : Std.HashMap (Nat × Nat × Nat) Nat) : Prop :=
  ∀ {d i k j}, l[(d, i, k)]? = some j → i < s.size ∧ j < s.size ∧ s.tm i = liftE d (s.tm j) k

theorem MemoW.ext {s t : SStore} {l} (h : MemoW s l) (e : SStore.Ext s t) : MemoW t l := fun hm =>
  let ⟨h1, h2, h3⟩ := h hm
  ⟨Nat.lt_of_lt_of_le h1 e.size, Nat.lt_of_lt_of_le h2 e.size, by rw [e.tm h2, e.tm h1, h3]⟩

theorem liftE_zero : ∀ (e : Expr) (k : Nat), liftE 0 e k = e
  | .bvar i, k => by simp only [liftE]; split <;> rfl
  | .app f a, k => by simp only [liftE, liftE_zero f, liftE_zero a]
  | .lam _ t b _, k => by simp only [liftE, liftE_zero t, liftE_zero b]
  | .forallE _ t b _, k => by simp only [liftE, liftE_zero t, liftE_zero b]
  | .letE _ t v b _, k => by simp only [liftE, liftE_zero t, liftE_zero v, liftE_zero b]
  | .mdata _ e, k => by simp only [liftE, liftE_zero e]
  | .proj _ _ e, k => by simp only [liftE, liftE_zero e]
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .lit _, _ => by simp only [liftE]

/-- What a run of `slowerGo d i k` from `c` delivers. -/
def LowQ (c : SMS) (d i k : Nat) (r : Option Nat) (c' : SMS) : Prop :=
  SStore.Inv c'.1 ∧ SStore.Ext c.1 c'.1 ∧ MemoW c'.1 c'.2.2 ∧ c'.2.1 = c.2.1 ∧
    ∀ j, r = some j → j < c'.1.size ∧ c.1.tm i = liftE d (c'.1.tm j) k

theorem smkEq_spec {c : SMS} (hs : SStore.Inv c.1) {i : Nat} {x0 x : SNode} (h0 : c.1.nodes[i]? = some x0)
    (hb : x.Below c.1.size) :
    SOk (smkEq i x0 x) c fun j c' => SStore.Inv c'.1 ∧ SStore.Ext c.1 c'.1 ∧ c'.2 = c.2 ∧ j < c'.1.size ∧
      c'.1.tm j = x.denote c.1.v := by
  unfold smkEq
  split
  · rename_i hx
    subst hx
    exact sok_pure _ ⟨hs, .refl _, rfl, SStore.Inv.lt h0, hs.tm_node h0⟩
  · exact smk_spec hs hb

/-- The memo write and the result, from a state meeting `LowQ` for the node's answer. -/
theorem sok_jpW {d i k : Nat} {c0 c' : SMS} {o : Option Nat} (hP : LowQ c0 d i k o c') (hi : i < c0.1.size) :
    SOk (do
        if let some j := o then modify fun (x : SMS) => match x with | (s, m, l) => (s, m, l.insert (d, i, k) j)
        return o : SOpM (Option Nat)) c' (LowQ c0 d i k) := by
  obtain ⟨hI, hE, hM, hm, hr⟩ := hP
  cases o with
  | none => exact sok_pure _ ⟨hI, hE, hM, hm, fun _ h => by cases h⟩
  | some j =>
    obtain ⟨s, m, l⟩ := c'
    intro a c'' h
    simp only [bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
      EStateM.pure] at h
    cases h
    obtain ⟨hj, ht⟩ := hr j rfl
    refine ⟨hI, hE, ?_, hm, fun j' hj' => by cases hj'; exact ⟨hj, ht⟩⟩
    intro d' i' k' j' hj'
    simp only [Std.HashMap.getElem?_insert] at hj'
    split at hj'
    · rename_i hk; cases hj'
      simp only [beq_iff_eq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      exact ⟨Nat.lt_of_lt_of_le hi hE.size, hj, by rw [hE.tm hi]; exact ht⟩
    · exact hM hj'

/-- A child's answer `none` ends the node with `none`. -/
theorem lowQ_none {c c' : SMS} {d i k : Nat} (hI : SStore.Inv c'.1) (hE : SStore.Ext c.1 c'.1)
    (hM : MemoW c'.1 c'.2.2) (hm : c'.2.1 = c.2.1) : LowQ c d i k none c' :=
  ⟨hI, hE, hM, hm, fun _ h => by cases h⟩

/-- `slowerGo` inverts `liftE`: an answer `some j` denotes a projection-free term whose lift is the node's term. -/
theorem slowerGo_spec : ∀ (i d k : Nat) (c : SMS), SStore.Inv c.1 → MemoW c.1 c.2.2 → i < c.1.size →
    SOk (slowerGo d i k) c (LowQ c d i k) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have body : ∀ d k (c : SMS), ¬(d + k ≠ 0 ∧ c.1.rng i ≤ k) → SStore.Inv c.1 → MemoW c.1 c.2.2 → i < c.1.size →
        SOk (slowerGo d i k) c (LowQ c d i k) := by
      intro d k c hn hs hl hi
      rw [slowerGo.eq_1]
      refine sok_bind (fun a c' => a = c.1.rng i ∧ c = c') (sok_srd _ c) ?_
      rintro a c₁ ⟨rfl, rfl⟩
      rw [dif_neg hn]
      refine sok_bind (fun a c' => a = c.2.2[(d, i, k)]? ∧ c = c') (sok_srd _ c) ?_
      rintro a c₁ ⟨rfl, rfl⟩
      split
      · rename_i j hj
        obtain ⟨-, h2, h3⟩ := hl hj
        exact sok_pure _ ⟨hs, .refl _, hl, rfl, fun j' hj' => by cases hj'; exact ⟨h2, h3⟩⟩
      · refine sok_bind (fun a c' => a = c.1.nodes[i]? ∧ c = c') (sok_srd _ c) ?_
        rintro a c₁ ⟨rfl, rfl⟩
        refine sok_bind (LowQ c d i k) ?_ (fun o c' hP => sok_jpW hP hi)
        obtain ⟨x, hx⟩ : ∃ x, c.1.nodes[i]? = some x := TArr.exists_of_lt hi
        rw [hx]
        have htm := hs.tm_node hx
        have hbl := (hs.node hx).1
        cases x with
        | bvar b =>
          dsimp only
          split
          · exact sok_pure _ (lowQ_none hs (.refl _) hl rfl)
          · rename_i hw
            refine sok_bind _ (smkEq_spec hs hx (x := .bvar (if b < k then b else b - d)) trivial) ?_
            rintro j c₂ ⟨hI2, hE2, hc2, hj2, ht2⟩
            refine sok_pure _ ⟨hI2, hE2, by rw [hc2]; exact hl.ext hE2, by rw [hc2], fun j' hj' => ?_⟩
            cases hj'
            refine ⟨hj2, ?_⟩
            rw [ht2, htm]
            simp only [SNode.denote, liftE]
            by_cases hb : b < k
            · simp only [hb, ↓reduceIte]
            · have h2 : ¬ b - d < k := by omega
              simp only [hb, h2, ↓reduceIte, Expr.bvar.injEq]
              omega
        | sort u =>
          exact sok_pure _ ⟨hs, .refl _, hl, rfl, fun j h => by
            cases h; exact ⟨hi, by rw [htm]; simp only [SNode.denote, liftE]⟩⟩
        | const nm us =>
          exact sok_pure _ ⟨hs, .refl _, hl, rfl, fun j h => by
            cases h; exact ⟨hi, by rw [htm]; simp only [SNode.denote, liftE]⟩⟩
        | lit l =>
          exact sok_pure _ ⟨hs, .refl _, hl, rfl, fun j h => by
            cases h; exact ⟨hi, by rw [htm]; simp only [SNode.denote, liftE]⟩⟩
        | proj S f e =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl, ↓reduceDIte]
          have hei := Nat.lt_trans hbl hi
          refine sok_bind _ (ih e hbl d k c hs hl hei) ?_
          rintro o₁ c₁ ⟨hI1, hE1, hM1, hm1, hr1⟩
          cases o₁ with
          | none => exact sok_pure _ (lowQ_none hI1 hE1 hM1 hm1)
          | some e' =>
            obtain ⟨he', hte⟩ := hr1 e' rfl
            dsimp only
            refine sok_bind _ (smkEq_spec hI1 (i := i) (x := .proj S f e')
              (by rw [hE1.nodes hi]; exact hx) he') ?_
            rintro j c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
            refine sok_pure _ ⟨hI3, hE1.trans hE3, by rw [hc3]; exact hM1.ext hE3,
              by rw [hc3, hm1], fun j' hj' => ?_⟩
            cases hj'
            refine ⟨hj3, ?_⟩
            rw [ht3, htm]
            show Expr.proj S f (c.1.tm e) = liftE d (Expr.proj S f (c₁.1.tm e')) k
            rw [hte]
            simp only [liftE]
        | app f a =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hfi := Nat.lt_trans hbl.1 hi
          have hai := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih f hbl.1 d k c hs hl hfi) ?_
          rintro o₁ c₁ ⟨hI1, hE1, hM1, hm1, hr1⟩
          cases o₁ with
          | none => exact sok_pure _ (lowQ_none hI1 hE1 hM1 hm1)
          | some f' =>
            obtain ⟨hf', htf⟩ := hr1 f' rfl
            dsimp only
            refine sok_bind _ (ih a hbl.2 d k c₁ hI1 hM1 (Nat.lt_of_lt_of_le hai hE1.size)) ?_
            rintro o₂ c₂ ⟨hI2, hE2, hM2, hm2, hr2⟩
            cases o₂ with
            | none => exact sok_pure _ (lowQ_none hI2 (hE1.trans hE2) hM2 (hm2.trans hm1))
            | some a' =>
              obtain ⟨ha', hta⟩ := hr2 a' rfl
              dsimp only
              refine sok_bind _ (smkEq_spec hI2 (i := i) (x := .app f' a')
                (by rw [(hE1.trans hE2).nodes hi]; exact hx) ⟨Nat.lt_of_lt_of_le hf' hE2.size, ha'⟩) ?_
              rintro j c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
              refine sok_pure _ ⟨hI3, (hE1.trans hE2).trans hE3, by rw [hc3]; exact hM2.ext hE3,
                by rw [hc3, hm2, hm1], fun j' hj' => ?_⟩
              cases hj'
              refine ⟨hj3, ?_⟩
              · rw [ht3, htm]
                show Expr.app (c.1.tm f) (c.1.tm a) = liftE d (Expr.app (c₂.1.tm f') (c₂.1.tm a')) k
                rw [htf, ← hE1.tm hai, hta, hE2.tm hf']
                simp only [liftE]
        | lam x t b bi =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hbi := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih t hbl.1 d k c hs hl hti) ?_
          rintro o₁ c₁ ⟨hI1, hE1, hM1, hm1, hr1⟩
          cases o₁ with
          | none => exact sok_pure _ (lowQ_none hI1 hE1 hM1 hm1)
          | some t' =>
            obtain ⟨ht', htt⟩ := hr1 t' rfl
            dsimp only
            refine sok_bind _ (ih b hbl.2 d (k + 1) c₁ hI1 hM1 (Nat.lt_of_lt_of_le hbi hE1.size)) ?_
            rintro o₂ c₂ ⟨hI2, hE2, hM2, hm2, hr2⟩
            cases o₂ with
            | none => exact sok_pure _ (lowQ_none hI2 (hE1.trans hE2) hM2 (hm2.trans hm1))
            | some b' =>
              obtain ⟨hb', htb⟩ := hr2 b' rfl
              dsimp only
              refine sok_bind _ (smkEq_spec hI2 (i := i) (x := .lam x t' b' bi)
                (by rw [(hE1.trans hE2).nodes hi]; exact hx) ⟨Nat.lt_of_lt_of_le ht' hE2.size, hb'⟩) ?_
              rintro j c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
              refine sok_pure _ ⟨hI3, (hE1.trans hE2).trans hE3, by rw [hc3]; exact hM2.ext hE3,
                by rw [hc3, hm2, hm1], fun j' hj' => ?_⟩
              cases hj'
              refine ⟨hj3, ?_⟩
              · rw [ht3, htm]
                show Expr.lam x (c.1.tm t) (c.1.tm b) bi = liftE d (Expr.lam x (c₂.1.tm t') (c₂.1.tm b') bi) k
                rw [htt, ← hE1.tm hbi, htb, hE2.tm ht']
                simp only [liftE]
        | pi x t b bi =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hbi := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih t hbl.1 d k c hs hl hti) ?_
          rintro o₁ c₁ ⟨hI1, hE1, hM1, hm1, hr1⟩
          cases o₁ with
          | none => exact sok_pure _ (lowQ_none hI1 hE1 hM1 hm1)
          | some t' =>
            obtain ⟨ht', htt⟩ := hr1 t' rfl
            dsimp only
            refine sok_bind _ (ih b hbl.2 d (k + 1) c₁ hI1 hM1 (Nat.lt_of_lt_of_le hbi hE1.size)) ?_
            rintro o₂ c₂ ⟨hI2, hE2, hM2, hm2, hr2⟩
            cases o₂ with
            | none => exact sok_pure _ (lowQ_none hI2 (hE1.trans hE2) hM2 (hm2.trans hm1))
            | some b' =>
              obtain ⟨hb', htb⟩ := hr2 b' rfl
              dsimp only
              refine sok_bind _ (smkEq_spec hI2 (i := i) (x := .pi x t' b' bi)
                (by rw [(hE1.trans hE2).nodes hi]; exact hx) ⟨Nat.lt_of_lt_of_le ht' hE2.size, hb'⟩) ?_
              rintro j c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
              refine sok_pure _ ⟨hI3, (hE1.trans hE2).trans hE3, by rw [hc3]; exact hM2.ext hE3,
                by rw [hc3, hm2, hm1], fun j' hj' => ?_⟩
              cases hj'
              refine ⟨hj3, ?_⟩
              · rw [ht3, htm]
                show Expr.forallE x (c.1.tm t) (c.1.tm b) bi =
                  liftE d (Expr.forallE x (c₂.1.tm t') (c₂.1.tm b') bi) k
                rw [htt, ← hE1.tm hbi, htb, hE2.tm ht']
                simp only [liftE]
        | letE x t w b nd =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2.1, hbl.2.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hwi := Nat.lt_trans hbl.2.1 hi
          have hbi := Nat.lt_trans hbl.2.2 hi
          refine sok_bind _ (ih t hbl.1 d k c hs hl hti) ?_
          rintro o₁ c₁ ⟨hI1, hE1, hM1, hm1, hr1⟩
          cases o₁ with
          | none => exact sok_pure _ (lowQ_none hI1 hE1 hM1 hm1)
          | some t' =>
            obtain ⟨ht', htt⟩ := hr1 t' rfl
            dsimp only
            refine sok_bind _ (ih w hbl.2.1 d k c₁ hI1 hM1 (Nat.lt_of_lt_of_le hwi hE1.size)) ?_
            rintro o₂ c₂ ⟨hI2, hE2, hM2, hm2, hr2⟩
            cases o₂ with
            | none => exact sok_pure _ (lowQ_none hI2 (hE1.trans hE2) hM2 (hm2.trans hm1))
            | some w' =>
              obtain ⟨hw', htw⟩ := hr2 w' rfl
              dsimp only
              refine sok_bind _ (ih b hbl.2.2 d (k + 1) c₂ hI2 hM2
                (Nat.lt_of_lt_of_le hbi (Nat.le_trans hE1.size hE2.size))) ?_
              rintro o₃ c₃ ⟨hI3, hE3, hM3, hm3, hr3⟩
              cases o₃ with
              | none =>
                exact sok_pure _ (lowQ_none hI3 ((hE1.trans hE2).trans hE3) hM3 ((hm3.trans hm2).trans hm1))
              | some b' =>
                obtain ⟨hb', htb⟩ := hr3 b' rfl
                dsimp only
                have ht'3 := Nat.lt_of_lt_of_le ht' (Nat.le_trans hE2.size hE3.size)
                refine sok_bind _ (smkEq_spec hI3 (i := i) (x := .letE x t' w' b' nd)
                  (by rw [((hE1.trans hE2).trans hE3).nodes hi]; exact hx)
                  ⟨ht'3, Nat.lt_of_lt_of_le hw' hE3.size, hb'⟩) ?_
                rintro j c₄ ⟨hI4, hE4, hc4, hj4, ht4⟩
                refine sok_pure _ ⟨hI4, ((hE1.trans hE2).trans hE3).trans hE4, by rw [hc4]; exact hM3.ext hE4,
                  by rw [hc4, hm3, hm2, hm1], fun j' hj' => ?_⟩
                cases hj'
                have e1 : c₃.1.tm t' = c₁.1.tm t' := (hE2.trans hE3).tm ht'
                have e2 : c₃.1.tm w' = c₂.1.tm w' := hE3.tm hw'
                refine ⟨hj4, ?_⟩
                · rw [ht4, htm]
                  show Expr.letE x (c.1.tm t) (c.1.tm w) (c.1.tm b) nd =
                    liftE d (Expr.letE x (c₃.1.tm t') (c₃.1.tm w') (c₃.1.tm b') nd) k
                  rw [htt, ← hE1.tm hwi, htw, ← (hE1.trans hE2).tm hbi, htb, e1, e2]
                  simp only [liftE]
    intro d k c hs hl hi
    by_cases hsc : d + k ≠ 0 ∧ c.1.rng i ≤ k
    · rw [slowerGo.eq_1]
      refine sok_bind (fun a c' => a = c.1.rng i ∧ c = c') (sok_srd _ c) ?_
      rintro a c₁ ⟨rfl, rfl⟩
      rw [dif_pos hsc]
      intro o c' h
      obtain ⟨hI, hE, hM, hm, hr⟩ := body 0 0 c (fun h => h.1 rfl) hs hl hi o c' h
      refine ⟨hI, hE, hM, hm, fun j hj => ?_⟩
      obtain ⟨h1, h2⟩ := hr j hj
      rw [liftE_zero] at h2
      refine ⟨h1, ?_⟩
      rw [← h2]
      exact (SStore.liftE_cl d _ (SStore.Cl.mono _ (hs.cl i hi) hsc.2)).symm
    · exact body d k c hsc hs hl hi

end Sgcheck.U
