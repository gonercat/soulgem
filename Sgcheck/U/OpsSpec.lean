import Sgcheck.U.Ops

/-! # The store operations meet their specifications (c34u log 16)

`liftGo`, `instGo` and `instLGo` are proved by strong induction on the id, through a small triple `Spec x st Q`
(every success of `x` from `st` satisfies `Q`). Each call's memo tables carry an invariant (`LiftMemoOK`,
`InstMemoOK`, `InstLMemoOK`): an entry names ids of the store and the term the operation gives, so it stays true as
the store grows (`Store.Le`). `instGo` shares `liftGo`'s memo and never writes it but through `liftGo`. -/
namespace Sgcheck.U
open Lean Lean4Lean

/-- `x` from `st`: every success satisfies `Q`. -/
def Spec {α : Type} (x : OpM α) (st : MS) (Q : α → MS → Prop) : Prop := ∀ a st', x st = .ok a st' → Q a st'

theorem spec_pure {α} {a : α} {st Q} (h : Q a st) : Spec (EStateM.pure a) st Q := by
  intro a' st' he; cases he; exact h

theorem spec_bind {α β} {x : OpM α} {f : α → OpM β} {st Q} (h : Spec x st fun a st₁ => Spec (f a) st₁ Q) :
    Spec (EStateM.bind x f) st Q := by
  intro b st' he
  simp only [EStateM.bind] at he
  split at he
  · rename_i a st₁ hx; exact h a st₁ hx b st' he
  · cases he

theorem spec_throw {α} {st Q} : Spec (throw () : OpM α) st Q := by
  intro a st' he; cases he

theorem spec_rd {α} {g : MS → α} {st Q} (h : Q (g st) st) : Spec (rd g) st Q := by
  intro a st' he; cases he; exact h

theorem spec_modifyGet {α} {f : MS → α × MS} {st Q} (h : Q (f st).1 (f st).2) : Spec (EStateM.modifyGet f) st Q := by
  intro a st' he; simp only [EStateM.modifyGet] at he; cases he; exact h

theorem spec_mkM {x : Node} {st : MS} {Q} (hs : st.1.Inv) (hx : x.Below st.1.size)
    (h : ∀ t j, t.Inv → st.1.Le t → j < t.size → t.tm j = x.normLv.denote st.1.v → Q j (t, st.2.1, st.2.2)) :
    Spec (mkM x) st Q := by
  intro a st' he
  obtain ⟨s, m, l⟩ := st
  simp only [mkM] at he; cases he
  obtain ⟨h1, h2, h3, h4⟩ := Store.intern_spec hs hx
  exact h _ _ h1 h2 h3 h4

theorem spec_mono {α} {x : OpM α} {st} {Q Q' : α → MS → Prop} (h : Spec x st Q) (hq : ∀ a s, Q a s → Q' a s) :
    Spec x st Q' := fun a st' he => hq a st' (h a st' he)

/-- The lift memo's entries hold in store `s`. -/
def LiftMemoOK (s : Store) (l : Std.HashMap (Nat × Nat × Nat) Nat) : Prop :=
  ∀ n i k j, l[(n, i, k)]? = some j → i < s.size ∧ j < s.size ∧ s.tm j = (s.tm i).liftN n k

theorem LiftMemoOK.mono {s t : Store} {l} (h : LiftMemoOK s l) (hle : s.Le t) : LiftMemoOK t l := by
  intro n i k j hj
  obtain ⟨hi, hj', he⟩ := h n i k j hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, Nat.lt_of_lt_of_le hj' hle.size, by rw [hle.tm _ hj', hle.tm _ hi, he]⟩

theorem LiftMemoOK.insert {s : Store} {l} {n i k j : Nat} (h : LiftMemoOK s l) (hi : i < s.size) (hj : j < s.size)
    (he : s.tm j = (s.tm i).liftN n k) : LiftMemoOK s (l.insert (n, i, k) j) := by
  intro n' i' k' j' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    cases hj'; exact ⟨hi, hj, he⟩
  · exact h n' i' k' j' hj'

/-- What `liftGo n i k` gives from `st`. -/
def LQ (n i k : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ LiftMemoOK st'.1 st'.2.2 ∧ st'.2.1 = st.2.1 ∧ j < st'.1.size ∧
    st'.1.tm j = (st.1.tm i).liftN n k

theorem tm_of_node {s : Store} (hs : s.Inv) {i : Nat} {x : Node} (h : s.nodes[i]? = some x) :
    s.tm i = x.denote s.v := (hs.node i x h).2

theorem liftGo_spec (n : Nat) : ∀ i k (st : MS), st.1.Inv → LiftMemoOK st.1 st.2.2 → i < st.1.size →
    Spec (liftGo n i k) st (LQ n i k st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro k st hs hm hi
  rw [liftGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  split
  · rename_i hr
    exact spec_pure ⟨hs, .refl _, hm, rfl, hi, ((hs.closed i).liftN_eq hr).symm⟩
  apply spec_bind; apply spec_rd
  split
  · rename_i j hj
    obtain ⟨-, hj', he⟩ := hm n i k j hj
    exact spec_pure ⟨hs, .refl _, hm, rfl, hj', he⟩
  apply spec_bind; apply spec_rd
  -- the node; then the memo insert
  have fin : ∀ (j : Nat) (st₂ : MS), LQ n i k st j st₂ →
      Spec (EStateM.bind (EStateM.modifyGet fun s => (PUnit.unit, s.fst, s.2.fst, s.2.snd.insert (n, i, k) j))
        fun _ => EStateM.pure j) st₂ (LQ n i k st) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5, h6⟩
    apply spec_bind; apply spec_modifyGet; apply spec_pure
    have hi₂ : i < st₂.1.size := Nat.lt_of_lt_of_le hi h2.size
    exact ⟨h1, h2, h3.insert hi₂ h5 (by rw [h6, h2.tm i hi]), h4, h5, h6⟩
  split
  · rename_i b hb
    apply spec_bind
    refine spec_mkM hs trivial fun t j ht hle hj he => fin _ _ ⟨ht, hle, hm.mono hle, rfl, hj, ?_⟩
    rw [he, tm_of_node hs hb]; rfl
  · rename_i f a hb
    split
    · rename_i hfa
      apply spec_bind
      refine spec_mono (ih f hfa.1 k st hs hm (by omega)) fun f' st₁ ⟨s1, l1, m1, e1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih a hfa.2 k st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun a' st₂ ⟨s2, l2, m2, e2, a2, t2⟩ => ?_
      apply spec_bind
      have hf₂ : f' < st₂.1.size := Nat.lt_of_lt_of_le f1 l2.size
      refine spec_mkM s2 ⟨hf₂, a2⟩ fun t j ht hle hj he => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono hle, e2.trans e1, hj, ?_⟩
      rw [he, tm_of_node hs hb]
      simp only [Node.normLv, Node.denote, VExpr.liftN]
      show VExpr.app (st₂.1.tm f') (st₂.1.tm a') = _
      rw [l2.tm f' f1, t1, t2, l1.tm a (by omega)]; rfl
    · exact spec_bind spec_throw
  · rename_i A b hb
    split
    · rename_i hAb
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hm (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, a2, t2⟩ => ?_
      apply spec_bind
      have hA₂ : A' < st₂.1.size := Nat.lt_of_lt_of_le f1 l2.size
      refine spec_mkM s2 ⟨hA₂, a2⟩ fun t j ht hle hj he => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono hle, e2.trans e1, hj, ?_⟩
      rw [he, tm_of_node hs hb]
      simp only [Node.normLv, Node.denote, VExpr.liftN]
      show VExpr.lam (st₂.1.tm A') (st₂.1.tm b') = _
      rw [l2.tm A' f1, t1, t2, l1.tm b (by omega)]; rfl
    · exact spec_bind spec_throw
  · rename_i A b hb
    split
    · rename_i hAb
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hm (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, a2, t2⟩ => ?_
      apply spec_bind
      have hA₂ : A' < st₂.1.size := Nat.lt_of_lt_of_le f1 l2.size
      refine spec_mkM s2 ⟨hA₂, a2⟩ fun t j ht hle hj he => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono hle, e2.trans e1, hj, ?_⟩
      rw [he, tm_of_node hs hb]
      simp only [Node.normLv, Node.denote, VExpr.liftN]
      show VExpr.forallE (st₂.1.tm A') (st₂.1.tm b') = _
      rw [l2.tm A' f1, t1, t2, l1.tm b (by omega)]; rfl
    · exact spec_bind spec_throw
  · rename_i u hb
    apply spec_bind; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hm, rfl, hi, ?_⟩
    rw [tm_of_node hs hb]; rfl
  · rename_i c us hb
    apply spec_bind; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hm, rfl, hi, ?_⟩
    rw [tm_of_node hs hb]; rfl
  · exact spec_bind spec_throw

/-- The inst memo's entries hold in store `s`, for the substituted term `a`. -/
def InstMemoOK (a : Nat) (s : Store) (m : Std.HashMap (Nat × Nat) Nat) : Prop :=
  ∀ i k j, m[(i, k)]? = some j → i < s.size ∧ j < s.size ∧ s.tm j = (s.tm i).inst (s.tm a) k

theorem InstMemoOK.mono {a : Nat} {s t : Store} {m} (h : InstMemoOK a s m) (hle : s.Le t) (ha : a < s.size) :
    InstMemoOK a t m := by
  intro i k j hj
  obtain ⟨hi, hj', he⟩ := h i k j hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, Nat.lt_of_lt_of_le hj' hle.size,
    by rw [hle.tm _ hj', hle.tm _ hi, hle.tm _ ha, he]⟩

theorem InstMemoOK.insert {a : Nat} {s : Store} {m} {i k j : Nat} (h : InstMemoOK a s m) (hi : i < s.size)
    (hj : j < s.size) (he : s.tm j = (s.tm i).inst (s.tm a) k) : InstMemoOK a s (m.insert (i, k) j) := by
  intro i' k' j' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hj'; exact ⟨hi, hj, he⟩
  · exact h i' k' j' hj'

/-- What `instGo a i k` gives from `st`. -/
def IQ (a i k : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ LiftMemoOK st'.1 st'.2.2 ∧ InstMemoOK a st'.1 st'.2.1 ∧ j < st'.1.size ∧
    st'.1.tm j = (st.1.tm i).inst (st.1.tm a) k

theorem instGo_spec (a : Nat) : ∀ i k (st : MS), st.1.Inv → LiftMemoOK st.1 st.2.2 → InstMemoOK a st.1 st.2.1 →
    a < st.1.size → i < st.1.size → Spec (instGo a i k) st (IQ a i k st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro k st hs hl hm ha hi
  rw [instGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  split
  · rename_i hr
    exact spec_pure ⟨hs, .refl _, hl, hm, hi, ((hs.closed i).instN_eq hr).symm⟩
  apply spec_bind; apply spec_rd
  split
  · rename_i j hj
    obtain ⟨-, hj', he⟩ := hm i k j hj
    exact spec_pure ⟨hs, .refl _, hl, hm, hj', he⟩
  apply spec_bind; apply spec_rd
  have fin : ∀ (j : Nat) (st₂ : MS), IQ a i k st j st₂ →
      IQ a i k st j (st₂.1, st₂.2.1.insert (i, k) j, st₂.2.2) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5, h6⟩
    have hi₂ : i < st₂.1.size := Nat.lt_of_lt_of_le hi h2.size
    exact ⟨h1, h2, h3, h4.insert hi₂ h5 (by rw [h6, h2.tm i hi, h2.tm a ha]), h5, h6⟩
  split
  · rename_i b hb
    split
    · rename_i hbk
      apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨hs, .refl _, hl, hm, hi, ?_⟩
      rw [tm_of_node hs hb]; simp [Node.denote, VExpr.inst, VExpr.instVar, hbk]
    split
    · rename_i hbk' hbk
      apply spec_bind
      refine spec_mono (liftGo_spec k a 0 st hs hl ha) fun j st₁ ⟨s1, l1, m1, e1, j1, t1⟩ => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨s1, l1, m1, e1 ▸ hm.mono l1 ha, j1, ?_⟩
      rw [t1, tm_of_node hs hb]; simp [Node.denote, VExpr.inst, VExpr.instVar, hbk]
    · rename_i hbk' hbk
      apply spec_bind
      refine spec_mkM hs trivial fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, hle, hl.mono hle, hm.mono hle ha, hj, ?_⟩
      rw [he, tm_of_node hs hb]; simp [Node.denote, Node.normLv, VExpr.inst, VExpr.instVar, hbk, hbk']
  · rename_i f x hb
    split
    · rename_i hfx
      apply spec_bind
      refine spec_mono (ih f hfx.1 k st hs hl hm ha (by omega)) fun f' st₁ ⟨s1, l1, n1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 k st₁ s1 n1 m1 (Nat.lt_of_lt_of_le ha l1.size)
        (Nat.lt_of_lt_of_le (by omega) l1.size)) fun x' st₂ ⟨s2, l2, n2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, n2.mono hle, m2.mono hle (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le ha l1.size) l2.size), hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.app (st₂.1.tm f') (st₂.1.tm x') = _
      rw [l2.tm f' f1, t1, t2, l1.tm x (by omega), l1.tm a ha]; rfl
    · exact spec_bind spec_throw
  · rename_i A b hb
    split
    · rename_i hAb
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hl hm ha (by omega)) fun A' st₁ ⟨s1, l1, n1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 n1 m1 (Nat.lt_of_lt_of_le ha l1.size)
        (Nat.lt_of_lt_of_le (by omega) l1.size)) fun b' st₂ ⟨s2, l2, n2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, n2.mono hle, m2.mono hle (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le ha l1.size) l2.size), hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.lam (st₂.1.tm A') (st₂.1.tm b') = _
      rw [l2.tm A' f1, t1, t2, l1.tm b (by omega), l1.tm a ha]; rfl
    · exact spec_bind spec_throw
  · rename_i A b hb
    split
    · rename_i hAb
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hl hm ha (by omega)) fun A' st₁ ⟨s1, l1, n1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 n1 m1 (Nat.lt_of_lt_of_le ha l1.size)
        (Nat.lt_of_lt_of_le (by omega) l1.size)) fun b' st₂ ⟨s2, l2, n2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, n2.mono hle, m2.mono hle (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le ha l1.size) l2.size), hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.forallE (st₂.1.tm A') (st₂.1.tm b') = _
      rw [l2.tm A' f1, t1, t2, l1.tm b (by omega), l1.tm a ha]; rfl
    · exact spec_bind spec_throw
  · rename_i u hb
    apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hl, hm, hi, ?_⟩
    rw [tm_of_node hs hb]; rfl
  · rename_i c us hb
    apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hl, hm, hi, ?_⟩
    rw [tm_of_node hs hb]; rfl
  · exact spec_bind spec_throw

/-! ### One-pass telescope substitution (`instManyGo`) -/

/-- The one-argument passes in order: `a` (the outermost of the telescope's arguments) at the highest variable. -/
def instSeq : VExpr → List VExpr → Nat → VExpr
  | e, [], _ => e
  | e, a :: as, k => instSeq (e.inst a (k + as.length)) as k

theorem instSeq_app : ∀ (as : List VExpr) (f x : VExpr) (k : Nat),
    instSeq (.app f x) as k = .app (instSeq f as k) (instSeq x as k)
  | [], _, _, _ => rfl
  | _ :: as, _, _, k => instSeq_app as _ _ k

theorem instSeq_lam : ∀ (as : List VExpr) (A b : VExpr) (k : Nat),
    instSeq (.lam A b) as k = .lam (instSeq A as k) (instSeq b as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, b, k => by
    show instSeq (.lam (A.inst a (k + as.length)) (b.inst a (k + as.length + 1))) as k = _
    rw [instSeq_lam as]
    show _ = VExpr.lam _ (instSeq (b.inst a (k + 1 + as.length)) as (k + 1))
    rw [Nat.add_right_comm k 1 as.length]; rfl

theorem instSeq_forallE : ∀ (as : List VExpr) (A b : VExpr) (k : Nat),
    instSeq (.forallE A b) as k = .forallE (instSeq A as k) (instSeq b as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, b, k => by
    show instSeq (.forallE (A.inst a (k + as.length)) (b.inst a (k + as.length + 1))) as k = _
    rw [instSeq_forallE as]
    show _ = VExpr.forallE _ (instSeq (b.inst a (k + 1 + as.length)) as (k + 1))
    rw [Nat.add_right_comm k 1 as.length]; rfl

theorem instSeq_closed : ∀ (as : List VExpr) {e : VExpr} {k : Nat}, e.ClosedN k → instSeq e as k = e
  | [], _, _, _ => rfl
  | a :: as, e, k, h => by
    show instSeq (e.inst a (k + as.length)) as k = e
    rw [h.instN_eq (Nat.le_add_right _ _)]; exact instSeq_closed as h

theorem instSeq_liftN : ∀ (as : List VExpr) (a : VExpr) (k : Nat),
    instSeq (a.liftN (k + as.length)) as k = a.liftN k
  | [], _, _ => rfl
  | b :: as, a, k => by
    show instSeq ((a.liftN (k + (as.length + 1))).inst b (k + as.length)) as k = _
    rw [← Nat.add_assoc, VExpr.inst_liftN_lo]; exact instSeq_liftN as a k

theorem instSeq_bvar_hi : ∀ (as : List VExpr) {j k : Nat}, k + as.length ≤ j →
    instSeq (.bvar j) as k = .bvar (j - as.length)
  | [], _, _, _ => rfl
  | a :: as, j, k, h => by
    simp only [List.length_cons] at h
    show instSeq (VExpr.instVar j a (k + as.length)) as k = _
    rw [VExpr.instVar, if_neg (by omega), if_neg (by omega), instSeq_bvar_hi as (by omega)]
    simp only [List.length_cons]; congr 1; omega

theorem instSeq_bvar_mid : ∀ (as : List VExpr) {t k : Nat} (ht : t < as.length),
    instSeq (.bvar (k + t)) as k = (as.reverse[t]'(by simpa using ht)).liftN k
  | [], _, _, ht => absurd ht (Nat.not_lt_zero _)
  | a :: as, t, k, ht => by
    simp only [List.length_cons] at ht
    show instSeq (VExpr.instVar (k + t) a (k + as.length)) as k = _
    simp only [List.reverse_cons]
    by_cases h : t < as.length
    · rw [VExpr.instVar, if_pos (by omega), instSeq_bvar_mid as h, List.getElem_append_left]
    · have ht' : t = as.length := by omega
      subst ht'
      rw [VExpr.instVar, if_neg (by omega), if_pos rfl, instSeq_liftN as]
      simp

/-- The variable case as the store walk computes it. -/
theorem instSeq_bvar (as : List VExpr) (b k : Nat) :
    instSeq (.bvar b) as k = if b < k then .bvar b else if h : b - k < as.length then
      (as.reverse[b - k]'(by simpa using h)).liftN k else .bvar (b - as.length) := by
  split
  · exact instSeq_closed as (show b < k from ‹_›)
  · split
    · rename_i h1 h2
      have := instSeq_bvar_mid as (k := k) h2
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · exact instSeq_bvar_hi as (by omega)

/-- The memo's entries hold in store `s`: `rs` innermost first, so the spec's arguments are `rs` reversed. -/
def ManyArgs (s : Store) (rs : Array Nat) : List VExpr := (rs.toList.map s.tm).reverse

def InstManyMemoOK (rs : Array Nat) (s : Store) (m : Std.HashMap (Nat × Nat) Nat) : Prop :=
  ∀ i k j, m[(i, k)]? = some j → i < s.size ∧ j < s.size ∧ s.tm j = instSeq (s.tm i) (ManyArgs s rs) k

theorem ManyArgs.le {s t : Store} {rs : Array Nat} (hle : s.Le t) (hr : ∀ r ∈ rs, r < s.size) :
    ManyArgs t rs = ManyArgs s rs := by
  unfold ManyArgs; congr 1
  exact List.map_congr_left fun r h => hle.tm r (hr r (Array.mem_toList_iff.1 h))

theorem InstManyMemoOK.mono {rs : Array Nat} {s t : Store} {m} (h : InstManyMemoOK rs s m) (hle : s.Le t)
    (hr : ∀ r ∈ rs, r < s.size) : InstManyMemoOK rs t m := by
  intro i k j hj
  obtain ⟨hi, hj', he⟩ := h i k j hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, Nat.lt_of_lt_of_le hj' hle.size,
    by rw [hle.tm _ hj', hle.tm _ hi, ManyArgs.le hle hr, he]⟩

theorem InstManyMemoOK.insert {rs : Array Nat} {s : Store} {m} {i k j : Nat} (h : InstManyMemoOK rs s m)
    (hi : i < s.size) (hj : j < s.size) (he : s.tm j = instSeq (s.tm i) (ManyArgs s rs) k) :
    InstManyMemoOK rs s (m.insert (i, k) j) := by
  intro i' k' j' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hj'; exact ⟨hi, hj, he⟩
  · exact h i' k' j' hj'

/-- What `instManyGo rs i k` gives from `st`. -/
def IMQ (rs : Array Nat) (i k : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ LiftMemoOK st'.1 st'.2.2 ∧ InstManyMemoOK rs st'.1 st'.2.1 ∧ j < st'.1.size ∧
    st'.1.tm j = instSeq (st.1.tm i) (ManyArgs st.1 rs) k

theorem instManyGo_spec (rs : Array Nat) : ∀ i k (st : MS), st.1.Inv → LiftMemoOK st.1 st.2.2 →
    InstManyMemoOK rs st.1 st.2.1 → (∀ r ∈ rs, r < st.1.size) → i < st.1.size →
    Spec (instManyGo rs i k) st (IMQ rs i k st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro k st hs hl hm hr hi
  rw [instManyGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  split
  · rename_i hrg
    exact spec_pure ⟨hs, .refl _, hl, hm, hi, (instSeq_closed _ ((hs.closed i).mono hrg)).symm⟩
  apply spec_bind; apply spec_rd
  split
  · rename_i j hj
    obtain ⟨-, hj', he⟩ := hm i k j hj
    exact spec_pure ⟨hs, .refl _, hl, hm, hj', he⟩
  apply spec_bind; apply spec_rd
  have hrle : ∀ {t : Store}, st.1.Le t → ∀ r ∈ rs, r < t.size :=
    fun hle r h => Nat.lt_of_lt_of_le (hr r h) hle.size
  have fin : ∀ (j : Nat) (st₂ : MS), IMQ rs i k st j st₂ →
      IMQ rs i k st j (st₂.1, st₂.2.1.insert (i, k) j, st₂.2.2) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5, h6⟩
    have hi₂ : i < st₂.1.size := Nat.lt_of_lt_of_le hi h2.size
    exact ⟨h1, h2, h3, h4.insert hi₂ h5 (by rw [h6, h2.tm i hi, ManyArgs.le h2 hr]), h5, h6⟩
  have hlen : (ManyArgs st.1 rs).length = rs.size := by simp [ManyArgs]
  split
  · rename_i b hb
    have hbv : st.1.tm i = .bvar b := by rw [tm_of_node hs hb]; rfl
    split
    · rename_i hbk
      apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨hs, .refl _, hl, hm, hi, ?_⟩
      rw [hbv, instSeq_bvar, if_pos hbk]
    split
    · rename_i hbk' hbk
      have hrb : rs[b - k] < st.1.size := hr _ (Array.getElem_mem hbk)
      apply spec_bind
      refine spec_mono (liftGo_spec k rs[b - k] 0 st hs hl hrb) fun j st₁ ⟨s1, l1, m1, e1, j1, t1⟩ => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨s1, l1, m1, e1 ▸ hm.mono l1 hr, j1, ?_⟩
      rw [t1, hbv, instSeq_bvar, if_neg hbk', dif_pos (by rw [hlen]; exact hbk)]
      congr 1
      simp [ManyArgs]
    · rename_i hbk' hbk
      apply spec_bind
      refine spec_mkM hs trivial fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, hle, hl.mono hle, hm.mono hle hr, hj, ?_⟩
      rw [he, hbv, instSeq_bvar, if_neg hbk', dif_neg (by rw [hlen]; exact hbk), hlen]; rfl
  · rename_i f x hb
    split
    · rename_i hfx
      apply spec_bind
      refine spec_mono (ih f hfx.1 k st hs hl hm hr (by omega)) fun f' st₁ ⟨s1, l1, n1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 k st₁ s1 n1 m1 (hrle l1)
        (Nat.lt_of_lt_of_le (by omega) l1.size)) fun x' st₂ ⟨s2, l2, n2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, n2.mono hle, m2.mono hle (hrle (l1.trans l2)), hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.app (st₂.1.tm f') (st₂.1.tm x') = _
      rw [l2.tm f' f1, t1, t2, l1.tm x (by omega), ManyArgs.le l1 hr]
      exact (instSeq_app _ _ _ _).symm
    · exact spec_bind spec_throw
  · rename_i A b hb
    split
    · rename_i hAb
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hl hm hr (by omega)) fun A' st₁ ⟨s1, l1, n1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 n1 m1 (hrle l1)
        (Nat.lt_of_lt_of_le (by omega) l1.size)) fun b' st₂ ⟨s2, l2, n2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, n2.mono hle, m2.mono hle (hrle (l1.trans l2)), hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.lam (st₂.1.tm A') (st₂.1.tm b') = _
      rw [l2.tm A' f1, t1, t2, l1.tm b (by omega), ManyArgs.le l1 hr]
      exact (instSeq_lam _ _ _ _).symm
    · exact spec_bind spec_throw
  · rename_i A b hb
    split
    · rename_i hAb
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hl hm hr (by omega)) fun A' st₁ ⟨s1, l1, n1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 n1 m1 (hrle l1)
        (Nat.lt_of_lt_of_le (by omega) l1.size)) fun b' st₂ ⟨s2, l2, n2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, n2.mono hle, m2.mono hle (hrle (l1.trans l2)), hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.forallE (st₂.1.tm A') (st₂.1.tm b') = _
      rw [l2.tm A' f1, t1, t2, l1.tm b (by omega), ManyArgs.le l1 hr]
      exact (instSeq_forallE _ _ _ _).symm
    · exact spec_bind spec_throw
  · rename_i u hb
    apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hl, hm, hi, ?_⟩
    rw [tm_of_node hs hb]; exact (instSeq_closed (e := .sort u) (k := k) _ trivial).symm
  · rename_i c us hb
    apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hl, hm, hi, ?_⟩
    rw [tm_of_node hs hb]; exact (instSeq_closed (e := .const c us) (k := k) _ trivial).symm
  · exact spec_bind spec_throw

/-- The instL memo's entries hold in store `s` (keys `(i, 0)`). -/
def InstLMemoOK (ls : List VLevel) (s : Store) (m : Std.HashMap (Nat × Nat) Nat) : Prop :=
  ∀ i j, m[(i, 0)]? = some j → i < s.size ∧ j < s.size ∧ s.tm j = normLvE ((s.tm i).instL ls)

theorem InstLMemoOK.mono {ls} {s t : Store} {m} (h : InstLMemoOK ls s m) (hle : s.Le t) : InstLMemoOK ls t m := by
  intro i j hj
  obtain ⟨hi, hj', he⟩ := h i j hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, Nat.lt_of_lt_of_le hj' hle.size, by rw [hle.tm _ hj', hle.tm _ hi, he]⟩

theorem InstLMemoOK.insert {ls} {s : Store} {m} {i j : Nat} (h : InstLMemoOK ls s m) (hi : i < s.size)
    (hj : j < s.size) (he : s.tm j = normLvE ((s.tm i).instL ls)) : InstLMemoOK ls s (m.insert (i, 0) j) := by
  intro i' j' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    cases hj'; exact ⟨hi, hj, he⟩
  · exact h i' j' hj'

/-- What `instLGo ls i` gives from `st`. -/
def LLQ (ls : List VLevel) (i : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ InstLMemoOK ls st'.1 st'.2.1 ∧ j < st'.1.size ∧
    st'.1.tm j = normLvE ((st.1.tm i).instL ls)

theorem instLGo_spec (ls : List VLevel) : ∀ i (st : MS), st.1.Inv → InstLMemoOK ls st.1 st.2.1 →
    i < st.1.size → Spec (instLGo ls i) st (LLQ ls i st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro st hs hm hi
  rw [instLGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  split
  · rename_i j hj
    obtain ⟨-, hj', he⟩ := hm i j hj
    exact spec_pure ⟨hs, .refl _, hm, hj', he⟩
  apply spec_bind; apply spec_rd
  have fin : ∀ (j : Nat) (st₂ : MS), LLQ ls i st j st₂ → LLQ ls i st j (st₂.1, st₂.2.1.insert (i, 0) j, st₂.2.2) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.insert (Nat.lt_of_lt_of_le hi h2.size) h4 (by rw [h5, h2.tm i hi]), h4, h5⟩
  split
  · rename_i b hb
    apply spec_bind; apply spec_pure; apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨hs, .refl _, hm, hi, ?_⟩
    rw [tm_of_node hs hb]; rfl
  · rename_i u hb
    apply spec_bind
    refine spec_mkM hs trivial fun t j ht hle hj he => ?_
    apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨ht, hle, hm.mono hle, hj, ?_⟩
    rw [he, tm_of_node hs hb]; rfl
  · rename_i c us hb
    apply spec_bind
    refine spec_mkM hs trivial fun t j ht hle hj he => ?_
    apply spec_bind; apply spec_modifyGet; apply spec_pure
    refine fin _ _ ⟨ht, hle, hm.mono hle, hj, ?_⟩
    rw [he, tm_of_node hs hb]; simp [Node.normLv, Node.denote, VExpr.instL, normLvE]
  · rename_i f x hb
    split
    · rename_i hfx
      apply spec_bind
      refine spec_mono (ih f hfx.1 st hs hm (by omega)) fun f' st₁ ⟨s1, l1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, m2.mono hle, hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.app (st₂.1.tm f') (st₂.1.tm x') = _
      rw [l2.tm f' f1, t1, t2, l1.tm x (by omega)]; rfl
    · exact spec_bind spec_throw
  · rename_i f x hb
    split
    · rename_i hfx
      apply spec_bind
      refine spec_mono (ih f hfx.1 st hs hm (by omega)) fun f' st₁ ⟨s1, l1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, m2.mono hle, hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.lam (st₂.1.tm f') (st₂.1.tm x') = _
      rw [l2.tm f' f1, t1, t2, l1.tm x (by omega)]; rfl
    · exact spec_bind spec_throw
  · rename_i f x hb
    split
    · rename_i hfx
      apply spec_bind
      refine spec_mono (ih f hfx.1 st hs hm (by omega)) fun f' st₁ ⟨s1, l1, m1, f1, t1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, x2, t2⟩ => ?_
      apply spec_bind
      refine spec_mkM s2 ⟨Nat.lt_of_lt_of_le f1 l2.size, x2⟩ fun t j ht hle hj he => ?_
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      refine fin _ _ ⟨ht, (l1.trans l2).trans hle, m2.mono hle, hj, ?_⟩
      rw [he, tm_of_node hs hb]
      show VExpr.forallE (st₂.1.tm f') (st₂.1.tm x') = _
      rw [l2.tm f' f1, t1, t2, l1.tm x (by omega)]; rfl
    · exact spec_bind spec_throw
  · exact spec_bind spec_throw


namespace Store

theorem lift_spec {s t : Store} {n i k j : Nat} (hs : s.Inv) (hi : i < s.size)
    (h : s.lift n i k = (some j, t)) : t.Inv ∧ s.Le t ∧ j < t.size ∧ t.tm j = (s.tm i).liftN n k := by
  unfold Store.lift at h
  split at h
  · rename_i hn; subst hn; cases h; exact ⟨hs, .refl _, hi, (VExpr.liftN_zero ..).symm⟩
  · unfold Store.runOp EStateM.run at h
    cases hr : liftGo n i k (s, {}, {}) with
    | ok j' st' =>
      obtain ⟨s', m', l'⟩ := st'
      rw [hr] at h; cases h
      obtain ⟨h1, h2, -, -, h5, h6⟩ :=
        liftGo_spec n i k (s, {}, {}) hs (fun _ _ _ _ he => by simp at he) hi _ _ hr
      exact ⟨h1, h2, h5, h6⟩
    | error e st' => rw [hr] at h; cases h

theorem inst_spec {s t : Store} {i a k j : Nat} (hs : s.Inv) (hi : i < s.size) (ha : a < s.size)
    (h : s.inst i a k = (some j, t)) : t.Inv ∧ s.Le t ∧ j < t.size ∧ t.tm j = (s.tm i).inst (s.tm a) k := by
  unfold Store.inst Store.runOp EStateM.run at h
  cases hr : instGo a i k (s, {}, {}) with
  | ok j' st' =>
    obtain ⟨s', m', l'⟩ := st'
    rw [hr] at h; cases h
    obtain ⟨h1, h2, -, -, h5, h6⟩ := instGo_spec a i k (s, {}, {}) hs (fun _ _ _ _ he => by simp at he)
      (fun _ _ _ he => by simp at he) ha hi _ _ hr
    exact ⟨h1, h2, h5, h6⟩
  | error e st' => rw [hr] at h; cases h

theorem instMany_spec {s t : Store} {i j : Nat} {rs : Array Nat} (hs : s.Inv) (hi : i < s.size)
    (hr : ∀ r ∈ rs, r < s.size) (h : s.instMany i rs = (some j, t)) :
    t.Inv ∧ s.Le t ∧ j < t.size ∧ t.tm j = instSeq (s.tm i) (ManyArgs s rs) 0 := by
  unfold Store.instMany Store.runOp EStateM.run at h
  cases hres : instManyGo rs i 0 (s, {}, {}) with
  | ok j' st' =>
    obtain ⟨s', m', l'⟩ := st'
    rw [hres] at h; cases h
    obtain ⟨h1, h2, -, -, h5, h6⟩ := instManyGo_spec rs i 0 (s, {}, {}) hs (fun _ _ _ _ he => by simp at he)
      (fun _ _ _ he => by simp at he) hr hi _ _ hres
    exact ⟨h1, h2, h5, h6⟩
  | error e st' => rw [hres] at h; cases h

/-! The same operations with the `liftN` memo carried across calls (`runOpL`). -/

theorem liftL_spec {s t : Store} {l l' : Std.HashMap (Nat × Nat × Nat) Nat} {n i k j : Nat} (hs : s.Inv)
    (hl : LiftMemoOK s l) (hi : i < s.size) (h : s.liftL l n i k = (some j, t, l')) :
    t.Inv ∧ s.Le t ∧ LiftMemoOK t l' ∧ j < t.size ∧ t.tm j = (s.tm i).liftN n k := by
  unfold Store.liftL at h
  split at h
  · rename_i hn; subst hn; cases h; exact ⟨hs, .refl _, hl, hi, (VExpr.liftN_zero ..).symm⟩
  · unfold Store.runOpL EStateM.run at h
    cases hr : liftGo n i k (s, {}, l) with
    | ok j' st' =>
      obtain ⟨s', m', l2⟩ := st'
      rw [hr] at h; cases h
      obtain ⟨h1, h2, h3, -, h5, h6⟩ := liftGo_spec n i k (s, {}, l) hs hl hi _ _ hr
      exact ⟨h1, h2, h3, h5, h6⟩
    | error e st' => rw [hr] at h; cases h

theorem instLm_spec {s t : Store} {l l' : Std.HashMap (Nat × Nat × Nat) Nat} {i a k j : Nat} (hs : s.Inv)
    (hl : LiftMemoOK s l) (hi : i < s.size) (ha : a < s.size) (h : s.instLm l i a k = (some j, t, l')) :
    t.Inv ∧ s.Le t ∧ LiftMemoOK t l' ∧ j < t.size ∧ t.tm j = (s.tm i).inst (s.tm a) k := by
  unfold Store.instLm Store.runOpL EStateM.run at h
  cases hr : instGo a i k (s, {}, l) with
  | ok j' st' =>
    obtain ⟨s', m', l2⟩ := st'
    rw [hr] at h; cases h
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := instGo_spec a i k (s, {}, l) hs hl (fun _ _ _ he => by simp at he) ha hi _ _ hr
    exact ⟨h1, h2, h3, h5, h6⟩
  | error e st' => rw [hr] at h; cases h

theorem instManyAtL_spec {s t : Store} {l l' : Std.HashMap (Nat × Nat × Nat) Nat} {i j k : Nat} {rs : Array Nat}
    (hs : s.Inv) (hl : LiftMemoOK s l) (hi : i < s.size) (hr : ∀ r ∈ rs, r < s.size)
    (h : s.instManyAtL l i rs k = (some j, t, l')) :
    t.Inv ∧ s.Le t ∧ LiftMemoOK t l' ∧ j < t.size := by
  unfold Store.instManyAtL Store.runOpL EStateM.run at h
  cases hres : instManyGo rs i k (s, {}, l) with
  | ok j' st' =>
    obtain ⟨s', m', l2⟩ := st'
    rw [hres] at h; cases h
    obtain ⟨h1, h2, h3, -, h5, -⟩ := instManyGo_spec rs i k (s, {}, l) hs hl (fun _ _ _ he => by simp at he)
      hr hi _ _ hres
    exact ⟨h1, h2, h3, h5⟩
  | error e st' => rw [hres] at h; cases h

theorem instManyL_spec {s t : Store} {l l' : Std.HashMap (Nat × Nat × Nat) Nat} {i j : Nat} {rs : Array Nat}
    (hs : s.Inv) (hl : LiftMemoOK s l) (hi : i < s.size) (hr : ∀ r ∈ rs, r < s.size)
    (h : s.instManyL l i rs = (some j, t, l')) :
    t.Inv ∧ s.Le t ∧ LiftMemoOK t l' ∧ j < t.size ∧ t.tm j = instSeq (s.tm i) (ManyArgs s rs) 0 := by
  unfold Store.instManyL Store.runOpL EStateM.run at h
  cases hres : instManyGo rs i 0 (s, {}, l) with
  | ok j' st' =>
    obtain ⟨s', m', l2⟩ := st'
    rw [hres] at h; cases h
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := instManyGo_spec rs i 0 (s, {}, l) hs hl (fun _ _ _ he => by simp at he)
      hr hi _ _ hres
    exact ⟨h1, h2, h3, h5, h6⟩
  | error e st' => rw [hres] at h; cases h

/-- `instL` with no levels returns its argument (no pass): equal to `instL []` on a term whose levels name no
parameter, which the callers read from level well-formedness at zero universes. -/
theorem instL_spec {s t : Store} {ls : List VLevel} {i j : Nat} (hs : s.Inv) (hi : i < s.size)
    (h : s.instL ls i = (some j, t)) : t.Inv ∧ s.Le t ∧ j < t.size ∧
      t.tm j = if ls.isEmpty then s.tm i else normLvE ((s.tm i).instL ls) := by
  unfold Store.instL at h
  split at h
  · rename_i hn; cases h; exact ⟨hs, .refl _, hi, by simp [hn]⟩
  · rename_i hn
    unfold Store.runOp EStateM.run at h
    cases hr : instLGo ls i (s, {}, {}) with
    | ok j' st' =>
      obtain ⟨s', m', l'⟩ := st'
      rw [hr] at h; cases h
      obtain ⟨h1, h2, -, h5, h6⟩ := instLGo_spec ls i (s, {}, {}) hs (fun _ _ he => by simp at he) hi _ _ hr
      exact ⟨h1, h2, h5, by simp [hn, h6]⟩
    | error e st' => rw [hr] at h; cases h

theorem ofV_spec {s : Store} (hs : s.Inv) (e : VExpr) :
    (s.ofV e).1.Inv ∧ s.Le (s.ofV e).1 ∧ (s.ofV e).2 < (s.ofV e).1.size ∧
      (s.ofV e).1.tm (s.ofV e).2 = normLvE e := by
  induction e generalizing s with
  | bvar _ | sort _ | const _ _ => exact intern_spec hs trivial
  | app f a ihf iha =>
    obtain ⟨s1, l1, f1, t1⟩ := ihf hs
    obtain ⟨s2, l2, a2, t2⟩ := iha s1
    have hb : (Node.app (s.ofV f).2 ((s.ofV f).1.ofV a).2).Below ((s.ofV f).1.ofV a).1.size :=
      ⟨Nat.lt_of_lt_of_le f1 l2.size, a2⟩
    obtain ⟨s3, l3, j3, t3⟩ := intern_spec s2 hb
    refine ⟨s3, (l1.trans l2).trans l3, j3, ?_⟩
    refine t3.trans ?_
    show VExpr.app (tmOf _ _) (tmOf _ _) = _
    rw [show tmOf ((s.ofV f).1.ofV a).1.v (s.ofV f).2 = (s.ofV f).1.tm (s.ofV f).2 from l2.tm _ f1, t1]
    exact congrArg _ t2
  | lam f a ihf iha =>
    obtain ⟨s1, l1, f1, t1⟩ := ihf hs
    obtain ⟨s2, l2, a2, t2⟩ := iha s1
    have hb : (Node.lam (s.ofV f).2 ((s.ofV f).1.ofV a).2).Below ((s.ofV f).1.ofV a).1.size :=
      ⟨Nat.lt_of_lt_of_le f1 l2.size, a2⟩
    obtain ⟨s3, l3, j3, t3⟩ := intern_spec s2 hb
    refine ⟨s3, (l1.trans l2).trans l3, j3, ?_⟩
    refine t3.trans ?_
    show VExpr.lam (tmOf _ _) (tmOf _ _) = _
    rw [show tmOf ((s.ofV f).1.ofV a).1.v (s.ofV f).2 = (s.ofV f).1.tm (s.ofV f).2 from l2.tm _ f1, t1]
    exact congrArg _ t2
  | forallE f a ihf iha =>
    obtain ⟨s1, l1, f1, t1⟩ := ihf hs
    obtain ⟨s2, l2, a2, t2⟩ := iha s1
    have hb : (Node.pi (s.ofV f).2 ((s.ofV f).1.ofV a).2).Below ((s.ofV f).1.ofV a).1.size :=
      ⟨Nat.lt_of_lt_of_le f1 l2.size, a2⟩
    obtain ⟨s3, l3, j3, t3⟩ := intern_spec s2 hb
    refine ⟨s3, (l1.trans l2).trans l3, j3, ?_⟩
    refine t3.trans ?_
    show VExpr.forallE (tmOf _ _) (tmOf _ _) = _
    rw [show tmOf ((s.ofV f).1.ofV a).1.v (s.ofV f).2 = (s.ofV f).1.tm (s.ofV f).2 from l2.tm _ f1, t1]
    exact congrArg _ t2

end Store

/-- The term `f a₁ … aₙ` for argument ids. -/
def Store.tmApps (s : Store) (f : VExpr) (as : List Nat) : VExpr := as.foldl (fun e a => .app e (s.tm a)) f

theorem Store.tmApps_le {s t : Store} (hle : s.Le t) {f : VExpr} :
    ∀ {as : List Nat}, (∀ a ∈ as, a < s.size) → t.tmApps f as = s.tmApps f as
  | [], _ => rfl
  | a :: as, h => by
    simp only [Store.tmApps, List.foldl_cons]
    rw [hle.tm a (h a (List.mem_cons_self ..))]
    exact Store.tmApps_le hle (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem spine_go_spec {s : Store} (hs : s.Inv) : ∀ (n i : Nat) (acc : List Nat), i < s.size →
    (∀ a ∈ acc, a < s.size) → (Store.spine.go s i acc n).1 < s.size ∧ (∀ a ∈ (Store.spine.go s i acc n).2, a < s.size) ∧
      s.tmApps (s.tm (Store.spine.go s i acc n).1) (Store.spine.go s i acc n).2 = s.tmApps (s.tm i) acc
  | 0, i, acc, hi, ha => ⟨hi, ha, rfl⟩
  | n + 1, i, acc, hi, ha => by
    simp only [Store.spine.go]
    split
    · rename_i f a hx
      have hb := (hs.node i _ hx).1
      have ht := tm_of_node hs hx
      have hf : f < s.size := Nat.lt_trans hb.1 hi
      have ha' : a < s.size := Nat.lt_trans hb.2 hi
      obtain ⟨h1, h2, h3⟩ := spine_go_spec hs n f (a :: acc) hf
        (fun b hb' => by
          rcases List.mem_cons.1 hb' with rfl | hb'
          · exact ha'
          · exact ha b hb')
      refine ⟨h1, h2, h3.trans ?_⟩
      simp only [Store.tmApps, List.foldl_cons, ht, Node.denote]; rfl
    · exact ⟨hi, ha, rfl⟩

/-- `spine i`: a head and arguments of the store whose application is `i`'s term. -/
theorem spine_spec {s : Store} (hs : s.Inv) {i : Nat} (hi : i < s.size) :
    (s.spine i).1 < s.size ∧ (∀ a ∈ (s.spine i).2, a < s.size) ∧
      s.tmApps (s.tm (s.spine i).1) (s.spine i).2 = s.tm i :=
  spine_go_spec hs _ i [] hi (fun _ h => nomatch h)

/-- `mkApps f as`: the application, in a store that extends `s`. -/
theorem mkApps_spec : ∀ {s : Store} {f : Nat} {as : List Nat}, s.Inv → f < s.size → (∀ a ∈ as, a < s.size) →
    (s.mkApps f as).1.Inv ∧ s.Le (s.mkApps f as).1 ∧ (s.mkApps f as).2 < (s.mkApps f as).1.size ∧
      (s.mkApps f as).1.tm (s.mkApps f as).2 = s.tmApps (s.tm f) as
  | s, f, [], hs, hf, _ => ⟨hs, .refl _, hf, rfl⟩
  | s, f, a :: as, hs, hf, ha => by
    have ha0 : a < s.size := ha a (List.mem_cons_self ..)
    obtain ⟨i1, l1, j1, t1⟩ := Store.intern_spec hs (x := .app f a) ⟨hf, ha0⟩
    have has : ∀ b ∈ as, b < (s.intern (.app f a)).1.size :=
      fun b hb => Nat.lt_of_lt_of_le (ha b (List.mem_cons_of_mem _ hb)) l1.size
    obtain ⟨i2, l2, j2, t2⟩ := mkApps_spec i1 j1 has
    simp only [Store.mkApps]
    refine ⟨i2, l1.trans l2, j2, t2.trans ?_⟩
    rw [t1, Store.tmApps_le l1 (fun b hb => ha b (List.mem_cons_of_mem _ hb))]
    simp only [Store.tmApps, List.foldl_cons, Node.normLv, Node.denote]; rfl

end Sgcheck.U
