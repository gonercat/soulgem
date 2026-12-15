import Sgcheck.U.SweepRows
import Sgcheck.U.SweepCert

/-! # The literal phase against the chain

`declLitsS` (the walk over the source store's node ids) lists exactly Spec_K's `declLits` (as a set), and `litRow`
introduces them as `LitsPre` does. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- The walk's state is consistent: every visited node but the open ones (the ones whose children are being walked)
has its literals recorded, and every recorded literal belongs to a visited node. -/
def LI (s : SStore) (A : List Nat) (st : Std.HashSet Nat × Array String) : Prop :=
  (∀ x, st.1.contains x = true → x ∉ A → ∀ y ∈ exprLits (s.tm x), y ∈ st.2.toList) ∧
  (∀ y ∈ st.2.toList, ∃ x, st.1.contains x = true ∧ y ∈ exprLits (s.tm x))

theorem LI.close {s : SStore} {A : List Nat} {i : Nat} {S : Std.HashSet Nat × Array String}
    (h : LI s (i :: A) S) (hi : ∀ y ∈ exprLits (s.tm i), y ∈ S.2.toList) : LI s A S :=
  ⟨fun x hx hxA y hy => by
    by_cases hxi : x = i
    · subst hxi; exact hi y hy
    · exact h.1 x hx (by simp [hxi, hxA]) y hy, h.2⟩

theorem litsId_finish {s : SStore} {A : List Nat} {i : Nat} {st S : Std.HashSet Nat × Array String}
    (hLS : LI s (i :: A) S) (hm1 : ∀ x, (st.1.insert i).contains x = true → S.1.contains x = true)
    (hm2 : ∀ y ∈ st.2.toList, y ∈ S.2.toList) (hlits : ∀ y ∈ exprLits (s.tm i), y ∈ S.2.toList)
    (hsnd : ∀ y ∈ S.2.toList, y ∈ st.2.toList ∨ y ∈ exprLits (s.tm i)) :
    LI s A S ∧ (∀ y ∈ exprLits (s.tm i), y ∈ S.2.toList) ∧ (∀ x, st.1.contains x = true → S.1.contains x = true) ∧
      (∀ y ∈ st.2.toList, y ∈ S.2.toList) ∧ (∀ y ∈ S.2.toList, y ∈ st.2.toList ∨ y ∈ exprLits (s.tm i)) :=
  ⟨hLS.close hlits, hlits, fun x hx => hm1 x (by simp [Std.HashSet.contains_insert, hx]), hm2, hsnd⟩

theorem litsId_tm {s : SStore} (hs : s.Inv) {i : Nat} {x : SNode} (h : s.nodes[i]? = some x) :
    x.Below i ∧ s.tm i = x.denote s.v := by
  obtain ⟨hb, hv, -⟩ := hs.node h
  refine ⟨hb, ?_⟩
  unfold SStore.tm tmOfE
  rw [hv]; rfl

/-- The walk keeps what it has and records the node's literals. -/
theorem litsId_spec {s : SStore} (hs : s.Inv) : ∀ (fuel i : Nat) (st : Std.HashSet Nat × Array String) (A : List Nat),
    i < fuel → i < s.size → (∀ a ∈ A, i < a) → LI s A st →
    LI s A (litsId s fuel i st) ∧ (∀ y ∈ exprLits (s.tm i), y ∈ (litsId s fuel i st).2.toList) ∧
      (∀ x, st.1.contains x = true → (litsId s fuel i st).1.contains x = true) ∧
      (∀ y ∈ st.2.toList, y ∈ (litsId s fuel i st).2.toList) ∧
      (∀ y ∈ (litsId s fuel i st).2.toList, y ∈ st.2.toList ∨ y ∈ exprLits (s.tm i)) := by
  intro fuel
  induction fuel with
  | zero => intro i st A h; omega
  | succ n ih =>
    intro i st A hi hsz hA hL
    have hiA : i ∉ A := fun h => absurd (hA i h) (Nat.lt_irrefl _)
    unfold litsId
    by_cases hv : st.1.contains i = true
    · simp only [hv, if_true]
      exact ⟨hL, hL.1 i hv hiA, fun _ h => h, fun _ h => h, fun y h => Or.inl h⟩
    · have hv' : st.1.contains i = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, if_false]
      have hL1 : LI s (i :: A) (st.1.insert i, st.2) := by
        refine ⟨fun x hx hxA y hy => ?_, fun y hy => ?_⟩
        · have hx' : x = i ∨ st.1.contains x = true := by
            simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
            rcases hx with h | h
            · exact Or.inl h.symm
            · exact Or.inr h
          rcases hx' with rfl | hx'
          · exact absurd (List.mem_cons_self ..) hxA
          · exact hL.1 x hx' (fun h => hxA (List.mem_cons_of_mem _ h)) y hy
        · obtain ⟨x, hx, hy'⟩ := hL.2 y hy
          exact ⟨x, by simp [Std.HashSet.contains_insert, hx], hy'⟩
      have hiv : (st.1.insert i).contains i = true := by simp [Std.HashSet.contains_insert]
      have hA' : ∀ j, j < i → ∀ a ∈ i :: A, j < a := fun j hj a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hj
        · exact Nat.lt_trans hj (hA a ha)
      have hnode : ∃ x, s.nodes[i]? = some x := TArr.exists_of_lt (a := s.nodes) hsz
      obtain ⟨x, hx⟩ := hnode
      obtain ⟨hB, htm⟩ := litsId_tm hs hx
      rw [hx]
      cases x with
      | bvar j => exact litsId_finish hL1 (fun x h => h) (fun y h => h) (by rw [htm]; simp [SNode.denote, exprLits]) (fun y h => Or.inl h)
      | sort u => exact litsId_finish hL1 (fun x h => h) (fun y h => h) (by rw [htm]; simp [SNode.denote, exprLits]) (fun y h => Or.inl h)
      | const c us => exact litsId_finish hL1 (fun x h => h) (fun y h => h) (by rw [htm]; simp [SNode.denote, exprLits]) (fun y h => Or.inl h)
      | lit l =>
        cases l with
        | natVal m => exact litsId_finish hL1 (fun x h => h) (fun y h => h) (by rw [htm]; simp [SNode.denote, exprLits]) (fun y h => Or.inl h)
        | strVal y0 =>
          have hL2 : LI s (i :: A) (st.1.insert i, st.2.push y0) := by
            refine ⟨fun x hx hxA y hy => ?_, fun y hy => ?_⟩
            · by_cases hxi : x = i
              · subst hxi
                rw [htm] at hy; simp [SNode.denote, exprLits] at hy; subst hy; simp
              · have hx' : st.1.contains x = true := by simpa [Std.HashSet.contains_insert, Ne.symm hxi] using hx
                have := hL.1 x hx' (fun h => hxA (List.mem_cons_of_mem _ h)) y hy
                simpa using Or.inl this
            · have hy' : y ∈ st.2.toList ∨ y = y0 := by simpa using hy
              rcases hy' with hy' | rfl
              · obtain ⟨x, hx, hyx⟩ := hL.2 y hy'
                exact ⟨x, by simp [Std.HashSet.contains_insert, hx], hyx⟩
              · exact ⟨i, hiv, by rw [htm]; simp [SNode.denote, exprLits]⟩
          exact litsId_finish hL2 (fun x h => h) (fun y h => by simpa using Or.inl h)
            (by rw [htm]; simp [SNode.denote, exprLits])
            (fun y h => by
              have h' : y ∈ st.2.toList ∨ y = y0 := by simpa using h
              rcases h' with h' | rfl
              · exact Or.inl h'
              · exact Or.inr (by rw [htm]; simp [SNode.denote, exprLits]))
      | app f a =>
        obtain ⟨hf, ha⟩ := hB
        obtain ⟨h1, h1l, h1a, h1b, h1s⟩ := ih f (st.1.insert i, st.2) (i :: A) (by omega) (by omega) (hA' f hf) hL1
        obtain ⟨h2, h2l, h2a, h2b, h2s⟩ := ih a (litsId s n f (st.1.insert i, st.2)) (i :: A) (by omega) (by omega) (hA' a ha) h1
        refine litsId_finish h2 (fun x h => h2a x (h1a x h)) (fun y h => h2b y (h1b y h)) ?_ ?_
        rw [htm]; intro y hy
        simp only [SNode.denote, exprLits, List.mem_append] at hy
        rcases hy with hy | hy
        · exact h2b y (h1l y hy)
        · exact h2l y hy
        intro y hy
        rcases h2s y hy with h | h
        · rcases h1s y h with h | h
          · exact Or.inl h
          · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inl h
        · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inr h
      | lam nm t b bi =>
        obtain ⟨ht, hb⟩ := hB
        obtain ⟨h1, h1l, h1a, h1b, h1s⟩ := ih t (st.1.insert i, st.2) (i :: A) (by omega) (by omega) (hA' t ht) hL1
        obtain ⟨h2, h2l, h2a, h2b, h2s⟩ := ih b (litsId s n t (st.1.insert i, st.2)) (i :: A) (by omega) (by omega) (hA' b hb) h1
        refine litsId_finish h2 (fun x h => h2a x (h1a x h)) (fun y h => h2b y (h1b y h)) ?_ ?_
        rw [htm]; intro y hy
        simp only [SNode.denote, exprLits, List.mem_append] at hy
        rcases hy with hy | hy
        · exact h2b y (h1l y hy)
        · exact h2l y hy
        intro y hy
        rcases h2s y hy with h | h
        · rcases h1s y h with h | h
          · exact Or.inl h
          · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inl h
        · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inr h
      | pi nm t b bi =>
        obtain ⟨ht, hb⟩ := hB
        obtain ⟨h1, h1l, h1a, h1b, h1s⟩ := ih t (st.1.insert i, st.2) (i :: A) (by omega) (by omega) (hA' t ht) hL1
        obtain ⟨h2, h2l, h2a, h2b, h2s⟩ := ih b (litsId s n t (st.1.insert i, st.2)) (i :: A) (by omega) (by omega) (hA' b hb) h1
        refine litsId_finish h2 (fun x h => h2a x (h1a x h)) (fun y h => h2b y (h1b y h)) ?_ ?_
        rw [htm]; intro y hy
        simp only [SNode.denote, exprLits, List.mem_append] at hy
        rcases hy with hy | hy
        · exact h2b y (h1l y hy)
        · exact h2l y hy
        intro y hy
        rcases h2s y hy with h | h
        · rcases h1s y h with h | h
          · exact Or.inl h
          · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inl h
        · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inr h
      | letE nm t w b nd =>
        obtain ⟨ht, hw, hb⟩ := hB
        obtain ⟨h1, h1l, h1a, h1b, h1s⟩ := ih t (st.1.insert i, st.2) (i :: A) (by omega) (by omega) (hA' t ht) hL1
        obtain ⟨h2, h2l, h2a, h2b, h2s⟩ := ih w (litsId s n t (st.1.insert i, st.2)) (i :: A) (by omega) (by omega) (hA' w hw) h1
        obtain ⟨h3, h3l, h3a, h3b, h3s⟩ := ih b (litsId s n w (litsId s n t (st.1.insert i, st.2))) (i :: A) (by omega) (by omega) (hA' b hb) h2
        refine litsId_finish h3 (fun x h => h3a x (h2a x (h1a x h))) (fun y h => h3b y (h2b y (h1b y h))) ?_ ?_
        rw [htm]; intro y hy
        simp only [SNode.denote, exprLits, List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · exact h3b y (h2b y (h1l y hy))
        · exact h3b y (h2l y hy)
        · exact h3l y hy
        intro y hy
        rcases h3s y hy with h | h
        · rcases h2s y h with h | h
          · rcases h1s y h with h | h
            · exact Or.inl h
            · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inl (Or.inl h)
          · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inl (Or.inr h)
        · right; rw [htm]; simp only [SNode.denote, exprLits, List.mem_append]; exact Or.inr h
      | proj nm k e =>
        obtain ⟨he⟩ : e < i ∧ True := ⟨hB, trivial⟩
        obtain ⟨h1, h1l, h1a, h1b, h1s⟩ := ih e (st.1.insert i, st.2) (i :: A) (by omega) (by omega) (hA' e hB) hL1
        refine litsId_finish h1 h1a h1b (fun y hy => ?_) (fun y hy => ?_)
        · rw [htm] at hy; simp only [SNode.denote, exprLits] at hy; exact h1l y hy
        · rcases h1s y hy with h | h
          · exact Or.inl h
          · right; rw [htm]; simpa [SStore.tm, SNode.denote, exprLits] using h

theorem walk_two {s : SStore} (hs : s.Inv) {a b : Nat} (ha : a < s.size) (hb : b < s.size) (y : String) :
    y ∈ (litsId s (b + 1) b (litsId s (a + 1) a ({}, #[]))).2.toList ↔ y ∈ exprLits (s.tm a) ∨ y ∈ exprLits (s.tm b) := by
  have h0 : LI s [] (({} : Std.HashSet Nat), (#[] : Array String)) :=
    ⟨fun x hx => by simp at hx, fun y hy => by simp at hy⟩
  obtain ⟨hL1, hl1, -, -, hs1⟩ := litsId_spec hs (a + 1) a _ [] (by omega) ha (by simp) h0
  obtain ⟨hL2, hl2, -, hm2, hs2⟩ := litsId_spec hs (b + 1) b _ [] (by omega) hb (by simp) hL1
  constructor
  · intro hy
    rcases hs2 y hy with h | h
    · rcases hs1 y h with h | h
      · simp at h
      · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact hm2 y (hl1 y h)
    · exact hl2 y h

theorem declLits_val {d : Declaration} {ty val : Expr} (h : valTV d = some (ty, val)) (y : String) :
    y ∈ declLits d ↔ y ∈ exprLits ty ∨ y ∈ exprLits val := by
  cases d <;> simp [valTV] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [declLits, declTerms, List.mem_eraseDups]

/-- The walk over the source store lists Spec_K's `declLits` (as a set). -/
theorem declLitsS_mem {s : SStore} (hs : s.Inv) {d : Declaration} {eid : Array Nat}
    (hl : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV d = some (ty, val) →
      s.tm a = ty ∧ s.tm b = val ∧ a < s.size ∧ b < s.size) (y : String) :
    y ∈ declLitsS s d eid ↔ y ∈ declLits d := by
  have key : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV d = some (ty, val) →
      (y ∈ (litsId s (b + 1) b (litsId s (a + 1) a ({}, #[]))).2.toList.eraseDups ↔ y ∈ declLits d) := by
    intro a b ty val h0 h1 hv
    obtain ⟨ht, hv', ha, hb⟩ := hl a b ty val h0 h1 hv
    rw [List.mem_eraseDups, walk_two hs ha hb, declLits_val hv, ht, hv']
  cases d with
  | defnDecl v =>
    cases h0 : eid[0]? <;> cases h1 : eid[1]? <;> simp only [declLitsS, h0, h1]
    exact key _ _ v.type v.value h0 h1 rfl
  | thmDecl v =>
    cases h0 : eid[0]? <;> cases h1 : eid[1]? <;> simp only [declLitsS, h0, h1]
    exact key _ _ v.type v.value h0 h1 rfl
  | opaqueDecl v =>
    cases h0 : eid[0]? <;> cases h1 : eid[1]? <;> simp only [declLitsS, h0, h1]
    exact key _ _ v.type v.value h0 h1 rfl
  | axiomDecl v => rfl
  | quotDecl => rfl
  | mutualDefnDecl vs => rfl
  | inductDecl lps n tys b => rfl


/-! ## The literal tables against the chain -/

/-- What the sweep's literal tables say of the chain environment: the introduced literals are exactly the chain's `_lit`
constants (of type `String`, their equations in the chain), the string type's store id is faithful, and no definition's
table entry uses a literal name (so `withLazy` never overrides a literal's constant). -/
structure SwLit (cfg : Cfg) (st : SwSt) (env : VEnv) : Prop where
  mirror : ∀ s, st.litIn.contains s = true ↔ (env.constants (litName s)).isSome = true
  ty : ∀ s, st.litIn.contains s = true → env.constants (litName s) = some ⟨0, strTy⟩
  eq : ∀ s, st.litIn.contains s = true → env.defeqs (litRule s)
  pend : ∀ s ∈ st.litPend.toList, st.litIn.contains s = true
  strTP : cfg.strTP < st.ts.u.s.size ∧ st.ts.u.s.tm cfg.strTP = normLvE strTy
  lzNone : ∀ s, st.lz.find? (litName s) = none
  /-- a literal's `dfsV` entry, when present, is the literal's own equation -/
  dfsLit : ∀ s, st.dfsV[litName s]? = none ∨ st.dfsV[litName s]? = some (Thunk.pure (some (litRule s)))

theorem nt_foldl_insert (V : VConstant) : ∀ (ls : List String) (t : NT VConstant) (c : Name),
    (ls.foldl (fun m sl => m.insert (litName sl) V) t).find? c = if ∃ sl ∈ ls, litName sl = c then some V else t.find? c := by
  intro ls
  induction ls with
  | nil => intro t c; simp
  | cons a l ih =>
    intro t c
    simp only [List.foldl_cons, ih, NT.find?_insert]
    by_cases h1 : litName a = c
    · simp [h1]
    · by_cases h2 : ∃ sl ∈ l, litName sl = c
      · simp [h1, h2]
      · have h3 : ¬ ∃ sl ∈ a :: l, litName sl = c := by
          rintro ⟨sl, hs, hc⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact h1 hc
          · exact h2 ⟨sl, hs, hc⟩
        simp [h1, h2, h3]

theorem hm_foldl_insert (V : Nat × Nat) : ∀ (ls : List String) (t : Std.HashMap Name (Nat × Nat)) (c : Name),
    (ls.foldl (fun m sl => m.insert (litName sl) V) t)[c]? = if ∃ sl ∈ ls, litName sl = c then some V else t[c]? := by
  intro ls
  induction ls with
  | nil => intro t c; simp
  | cons a l ih =>
    intro t c
    simp only [List.foldl_cons, ih, Std.HashMap.getElem?_insert]
    by_cases h1 : litName a = c
    · simp [h1]
    · by_cases h2 : ∃ sl ∈ l, litName sl = c
      · simp [h1, h2]
      · have h3 : ¬ ∃ sl ∈ a :: l, litName sl = c := by
          rintro ⟨sl, hs, hc⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact h1 hc
          · exact h2 ⟨sl, hs, hc⟩
        simp [h1, h2, h3]

theorem hs_foldl_insert : ∀ (ls : List String) (t : Std.HashSet String) (x : String),
    (ls.foldl (fun m sl => m.insert sl) t).contains x = true ↔ t.contains x = true ∨ x ∈ ls := by
  intro ls
  induction ls with
  | nil => intro t x; simp
  | cons a l ih =>
    intro t x
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h

theorem arr_foldl_push : ∀ (ls : List String) (a : Array String), (ls.foldl (fun a sl => a.push sl) a).toList = a.toList ++ ls := by
  intro ls
  induction ls with
  | nil => intro a; simp
  | cons x l ih => intro a; simp [List.foldl_cons, ih]

/-- A constant's type entry added (the families are those of the new environment). -/
theorem cxOK_cty {env env' : VEnv} (hle : env ≤ env') {cty defs rules etas kenv shapes fams cap projs} {st : St}
    (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st) {nm : Name} {u t : Nat}
    (ht : t < st.s.size ∧ ∃ ci, env'.constants nm = some ci ∧ ci.uvars = u ∧ st.s.tm t = normLvE ci.type)
    (hf : ∀ f ∈ fams, f.Facts env') :
    CxOK env' (cxOf (cty.insert nm (u, t)) defs rules etas kenv shapes fams cap projs) st :=
  cxOK_commit hle hx ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩ ht (ent := none) (fun w hw => by cases hw) hf

/-- An equation entry added for a name (a definition or literal): the checker's δ reads it. -/
theorem cxOK_def {env : VEnv} {cty defs rules etas kenv shapes fams cap projs} {st0 st1 : St}
    (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st0) (hp : StPre st0 st1) {nm : Name}
    {w : Nat × Nat × Nat}
    (he : w.2.1 < st1.s.size ∧ w.2.2 < st1.s.size ∧ ∃ df, env.defeqs df ∧ df.uvars = w.1 ∧
      st1.s.tm w.2.1 = normLvE df.lhs ∧ st1.s.tm w.2.2 = normLvE df.rhs) :
    CxOK env (cxOf cty (defs.insert nm w) rules etas kenv shapes fams cap projs) st1 := by
  have hx' := hx.pre hp
  refine ⟨fun {n u' t'} h => ?_, fun {n u' l r} h => ?_, fun {r q u' l rr} h => ?_,
    fun {r u' fns} h f hf => hx'.projs h f hf, hx'.fams, hx'.zero, hx'.succ, hx'.btrue, hx'.dbl⟩
  · exact hx'.cty (by simpa [cxOf] using h)
  · by_cases hn : n = nm
    · subst hn
      rcases cxOf_ds_nm cty rules etas kenv shapes fams cap projs n w (defs := defs) with h1 | h1
      · rw [h1] at h; obtain rfl := Option.some.inj h
        obtain ⟨hl, hr, df, hd, hu, htl, htr⟩ := he
        exact ⟨hl, hr, df, hd, hu, htl, htr⟩
      · rw [h1] at h; exact hx'.ds h
    · rw [cxOf_ds_ne cty rules etas kenv shapes fams cap projs hn w] at h; exact hx'.ds h
  · rw [cxOf_ds_iota cty rules etas kenv shapes fams cap projs nm w r q] at h; exact hx'.iota h

/-! ### Introducing a declaration's new literals -/

theorem litName_ne_Q (s t : String) : litName s ≠ litNameQ t := by
  intro h; unfold litName litNameQ at h; injection h with h1 _; injection h1 with _ h2; exact absurd h2 (by decide)
theorem litName_ne_V (s t : String) : litName s ≠ litNameV t := by
  intro h; unfold litName litNameV at h; injection h with h1 _; injection h1 with _ h2; exact absurd h2 (by decide)

/-- What the chain's literal phase and the sweep's tables say of a declaration's new literals. -/
structure NewLits (st : SwSt) (envP envL : VEnv) (N : List String) : Prop where
  mem : ∀ x, x ∈ N → envL.constants (litName x) = some ⟨0, strTy⟩ ∧ envL.defeqs (litRule x) ∧ st.litIn.contains x = false
  /-- a name that is no new literal's keeps its constant -/
  keep : ∀ c, (∀ x ∈ N, c ≠ litName x) → envL.constants c = envP.constants c
  /-- every declared literal is old or new -/
  all : ∀ x, envL.constants (litName x) ≠ none → st.litIn.contains x = true ∨ x ∈ N

theorem newLits_of {st : SwSt} {cfg : Cfg} {envP envL : VEnv} {E : List KDecl} {d : Declaration} {eid : Array Nat}
    (hlit : SwLit cfg st envP) (hL : LitPhase E d envP envL)
    (hmem : ∀ y, y ∈ declLitsS st.ts.src d eid ↔ y ∈ declLits d) :
    NewLits st envP envL ((declLitsS st.ts.src d eid).filter (!st.litIn.contains ·)) := by
  obtain ⟨-, hle, hc3, hc4, -⟩ := hL
  have hN : ∀ x, x ∈ (declLitsS st.ts.src d eid).filter (!st.litIn.contains ·) ↔
      x ∈ declLits d ∧ st.litIn.contains x = false := by
    intro x; simp [List.mem_filter, hmem]
  refine ⟨fun x hx => ?_, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨hxd, hxn⟩ := (hN x).1 hx
    have hnone : envP.constants (litName x) = none := by
      cases h : envP.constants (litName x) with
      | none => rfl
      | some ci => have := (hlit.mirror x).2 (by simp [h]); rw [hxn] at this; cases this
    obtain ⟨h1, h2⟩ := hc4 x hxd hnone
    exact ⟨h1, h2, hxn⟩
  · by_cases hd : ∃ s ∈ declLits d, c = litName s
    · obtain ⟨s, hs, rfl⟩ := hd
      have hin : st.litIn.contains s = true := Classical.byContradiction fun hn =>
        hc s ((hN s).2 ⟨hs, by simpa using hn⟩) rfl
      have hsome := (hlit.mirror s).1 hin
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hsome
      rw [hci]; exact hle.1 hci
    · exact hc3 c (fun s hs h => hd ⟨s, hs, h⟩)
  · intro hne
    by_cases hd : x ∈ declLits d
    · by_cases hin : st.litIn.contains x = true
      · exact Or.inl hin
      · exact Or.inr ((hN x).2 ⟨hd, by simpa using hin⟩)
    · have : envL.constants (litName x) = envP.constants (litName x) :=
        hc3 _ (fun s hs h => hd (litName_injective h ▸ hs))
      rw [this] at hne
      have hsome : (envP.constants (litName x)).isSome = true := by
        cases h : envP.constants (litName x) with
        | none => exact absurd h hne
        | some _ => rfl
      exact Or.inl ((hlit.mirror x).2 hsome)

theorem litS2_constants {cfg : Cfg} {st : SwSt} {envP : VEnv} (hinv : SwInv cfg st envP) (hlit : SwLit cfg st envP)
    (N : List String) (c : Name) :
    (litS2 cfg st N).env.constants c = if ∃ x ∈ N, litName x = c then some ⟨0, strTy⟩ else st.env.constants c := by
  have hnew : (litS2 cfg st N).env = withLazy (reix cfg.base (litIntro cfg st N).ix.con cfg.base) st.lz := rfl
  rw [hnew, withLazy_constants, reix_constants]
  have hold := hinv.envEq
  have hoc : st.env.constants c = match st.lz.find? c with
      | some (u, th) => (th.get).map fun ty => (⟨u, ty⟩ : VConstant)
      | none => match st.ix.con.find? c with | some v => some v | none => cfg.base.constants c := by
    rw [hold]; rfl
  by_cases h : ∃ x ∈ N, litName x = c
  · rw [if_pos h]
    obtain ⟨x, hx, rfl⟩ := h
    have hl : st.lz.find? (litName x) = none := hlit.lzNone x
    simp only [hl]
    have : (litIntro cfg st N).ix.con.find? (litName x) = some ⟨0, strTy⟩ := by
      show (N.foldl (fun m sl => m.insert (litName sl) { uvars := 0, type := strTy }) st.ix.con).find? (litName x) = _
      rw [nt_foldl_insert, if_pos (⟨x, hx, rfl⟩ : ∃ sl ∈ N, litName sl = litName x)]
    rw [this]
  · have : (litIntro cfg st N).ix.con.find? c = st.ix.con.find? c := by
      show (N.foldl (fun m sl => m.insert (litName sl) { uvars := 0, type := strTy }) st.ix.con).find? c = _
      rw [nt_foldl_insert]; simp only [if_neg h]
    rw [this, if_neg h, hoc]
    rfl

theorem cxOK_intro {env : VEnv} {defs rules etas kenv shapes fams cap projs} {st : St} {tP : Nat}
    (htP : tP < st.s.size ∧ st.s.tm tP = normLvE strTy) (hf : ∀ f ∈ fams, f.Facts env) :
    ∀ (ls : List String) (cty : Std.HashMap Name (Nat × Nat)),
      (∀ x ∈ ls, env.constants (litName x) = some ⟨0, strTy⟩) →
      CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st →
      CxOK env (cxOf (ls.foldl (fun m sl => m.insert (litName sl) (0, tP)) cty) defs rules etas kenv shapes fams cap projs) st := by
  intro ls
  induction ls with
  | nil => intro cty _ hx; exact hx
  | cons a l ih =>
    intro cty hl hx
    simp only [List.foldl_cons]
    refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    exact cxOK_cty (show env ≤ env from .rfl) hx ⟨htP.1, ⟨0, strTy⟩, hl a (List.mem_cons_self ..), rfl, htP.2⟩ hf

theorem litS2_inv {cfg : Cfg} {st : SwSt} {envP envL : VEnv} {N : List String} (hinv : SwInv cfg st envP)
    (hlit : SwLit cfg st envP) (hle : envP ≤ envL) (hn : NewLits st envP envL N) :
    SwInv cfg (litS2 cfg st N) envL ∧ SwLit cfg (litS2 cfg st N) envL := by
  have hcons := litS2_constants hinv hlit N
  have hNc : ∀ x ∈ N, envL.constants (litName x) = some ⟨0, strTy⟩ := fun x hx => (hn.mem x hx).1
  have hmono : ∀ c ci, st.env.constants c = some ci → envL.constants c = some ci := fun c ci h =>
    hle.1 (hinv.le.cons h)
  have hother : ∀ c, (∀ x ∈ N, litName x ≠ c) → (litS2 cfg st N).env.constants c = st.env.constants c := fun c hc => by
    rw [hcons, if_neg (fun ⟨x, hx, h⟩ => hc x hx h)]
  have holdnone : ∀ x ∈ N, st.env.constants (litName x) = none := fun x hx => by
    cases h : st.env.constants (litName x) with
    | none => rfl
    | some ci =>
      have h1 := hinv.le.cons h
      have h2 := (hlit.mirror x).2 (by simp [h1])
      rw [(hn.mem x hx).2.2] at h2; cases h2
  have hle2 : EnvLE (litS2 cfg st N).env envL := by
    refine ⟨fun {c ci} h => ?_, fun s => ?_⟩
    · rw [hcons] at h
      by_cases hc : ∃ x ∈ N, litName x = c
      · rw [if_pos hc] at h; obtain ⟨x, hx, rfl⟩ := hc; cases h; exact hNc x hx
      · rw [if_neg hc] at h; exact hmono c ci h
    · have eQ : (litS2 cfg st N).env.constants (litNameQ s) = envL.constants (litNameQ s) := by
        rw [hother _ (fun x _ h => litName_ne_Q x s h), (hinv.le.lit s).2.1,
          hn.keep _ (fun x _ h => litName_ne_Q x s h.symm)]
      have eV : (litS2 cfg st N).env.constants (litNameV s) = envL.constants (litNameV s) := by
        rw [hother _ (fun x _ h => litName_ne_V x s h), (hinv.le.lit s).2.2,
          hn.keep _ (fun x _ h => litName_ne_V x s h.symm)]
      refine ⟨?_, eQ, eV⟩
      by_cases hs : s ∈ N
      · rw [hcons, if_pos ⟨s, hs, rfl⟩, hNc s hs]
      · have hne : ∀ x ∈ N, litName x ≠ litName s := fun x hx h => hs (litName_injective h ▸ hx)
        rw [hother _ hne, (hinv.le.lit s).1, hn.keep _ (fun x hx h => hne x hx h.symm)]
  have hgrow : st.Grows (litS2 cfg st N) := by
    refine ⟨fun c ci h => ?_, fun c df h => ⟨c, h⟩⟩
    rw [hcons]
    by_cases hc : ∃ x ∈ N, litName x = c
    · obtain ⟨x, hx, rfl⟩ := hc; rw [holdnone x hx] at h; cases h
    · rw [if_neg hc]; exact h
  have hcon' : ∀ c, (litS2 cfg st N).ix.con.find? c = if ∃ x ∈ N, litName x = c then some ⟨0, strTy⟩ else st.ix.con.find? c := fun c =>
    nt_foldl_insert ⟨0, strTy⟩ N st.ix.con c
  refine ⟨⟨?_, hinv.su, hinv.src, rfl, hle2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hf : ∀ f ∈ (litS2 cfg st N).famL, f.Facts envL := fun f hf => Soulgem.SpecK.NatOps.NumFam.Facts.mono hle (hinv.cx.fams f hf)
    exact cxOK_intro hlit.strTP hf N st.cty hNc (hinv.cx.mono hle)
  · intro c
    rw [hcon']
    by_cases hc : ∃ x ∈ N, litName x = c
    · obtain ⟨x, hx, rfl⟩ := hc
      rw [if_pos (⟨x, hx, rfl⟩ : ∃ y ∈ N, litName y = litName x), hNc x hx]
      simp
    · rw [if_neg hc, hn.keep c (fun x hx h => hc ⟨x, hx, h.symm⟩)]
      exact hinv.dom c
  · exact fun c df h => hle.2 (hinv.dfs c df h)
  · exact fun r i df h => hle.2 (hinv.rul r i df h)
  · exact fun k df h => hle.2 (hinv.eta k df h)
  · intro c hc
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hinv.dfsKeys c hc)
    simp [hle.1 hci]
  · exact hinv.famsOK_of_grows hgrow rfl
  · intro k hk
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hinv.etaKeys k hk)
    simp [hle.1 hci]
  · have hin : ∀ s, (litS2 cfg st N).litIn.contains s = true ↔ st.litIn.contains s = true ∨ s ∈ N := fun s =>
      hs_foldl_insert N st.litIn s
    have hpend : (litS2 cfg st N).litPend.toList = st.litPend.toList ++ N := arr_foldl_push N st.litPend
    refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, hlit.strTP, hlit.lzNone, hlit.dfsLit⟩
    · rw [hin]
      constructor
      · rintro (h | h)
        · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 ((hlit.mirror s).1 h)
          simp [hle.1 hci]
        · simp [hNc s h]
      · intro h
        have hne : envL.constants (litName s) ≠ none := by
          intro h0; rw [h0] at h; simp at h
        exact hn.all s hne
    · rcases (hin s).1 hs with h | h
      · exact hle.1 (hlit.ty s h)
      · exact hNc s h
    · rcases (hin s).1 hs with h | h
      · exact hle.2 (hlit.eq s h)
      · exact (hn.mem s h).2.1
    · rw [hpend] at hs
      rcases List.mem_append.mp hs with h | h
      · exact (hin s).2 (Or.inl (hlit.pend s h))
      · exact (hin s).2 (Or.inr h)


/-! ### Equating the ready literals -/

theorem dsNow_mono' {st st' : SwSt} {nm : Name} (hr : st'.rulesV = st.rulesV) (he : st'.etasV = st.etasV)
    (hd : ∀ c, c ≠ nm → st'.dfsV[c]? = st.dfsV[c]?)
    (hn : ∀ df, ((st.dfsV[nm]?).bind (·.get)) = some df → ((st'.dfsV[nm]?).bind (·.get)) = some df) :
    ∀ c df, st.dsNow c = some df → st'.dsNow c = some df := by
  intro c df h
  unfold SwSt.dsNow at h ⊢
  rw [hr, he]
  split at h
  · rename_i r i; simpa using h
  · rename_i r i; simpa using h
  · rename_i k; simpa using h
  · rename_i hh
    by_cases hc : c = nm
    · subst hc; exact hn df h
    · rw [hd c hc]; exact h

theorem litEquate_litIn (st : SwSt) (sl : String) : (litEquate st sl).2.litIn = st.litIn := by
  unfold litEquate
  split
  · split
    · rfl
    · rfl
  · rfl

theorem litEquate_inv {cfg : Cfg} {st : SwSt} {envL : VEnv} {sl : String} (hinv : SwInv cfg st envL)
    (hlit : SwLit cfg st envL) (hsl : st.litIn.contains sl = true) :
    SwInv cfg (litEquate st sl).2 envL ∧ SwLit cfg (litEquate st sl).2 envL := by
  unfold litEquate
  obtain ⟨r1, ts1, h1⟩ : ∃ r1 ts1, runTM (fresh st.ts) (TM.u (M.intern (.const (litName sl) []))) = (r1, ts1) := ⟨_, _, rfl⟩
  rw [h1]
  cases r1 with
  | error _ => exact ⟨hinv, hlit⟩
  | ok l =>
    simp only []
    obtain ⟨r2, ts2, h2⟩ : ∃ r2 ts2, runTM ts1 (TM.u (M.ofV (strC sl))) = (r2, ts2) := ⟨_, _, rfl⟩
    rw [h2]
    cases r2 with
    | error _ => exact ⟨hinv, hlit⟩
    | ok rr =>
      simp only []
      obtain ⟨hm1, hs1⟩ := runTM_u h1
      obtain ⟨hm2, hs2⟩ := runTM_u h2
      have hSf : StOK envL 0 (fresh st.ts).u := SOk.fresh hinv.su envL 0
      obtain ⟨hS1, hE1, hl1, hl1tm⟩ := ok_ofV hSf (.const (litName sl) []) l ts1.u hm1
      obtain ⟨hS2, hE2, hr2, hr2tm⟩ := ok_ofV hS1 (strC sl) rr ts2.u hm2
      have hP : StPre st.ts.u ts2.u := (show StPre st.ts.u (fresh st.ts).u from ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩).trans ((StPre.of_ext hE1).trans (StPre.of_ext hE2))
      have hsrc : ts2.src = st.ts.src := by rw [hs2, hs1]; rfl
      have heq := hlit.eq sl hsl
      have he : (0, l, rr).2.1 < ts2.u.s.size ∧ (0, l, rr).2.2 < ts2.u.s.size ∧ ∃ df, envL.defeqs df ∧ df.uvars = (0, l, rr).1 ∧
          ts2.u.s.tm (0, l, rr).2.1 = normLvE df.lhs ∧ ts2.u.s.tm (0, l, rr).2.2 = normLvE df.rhs :=
        ⟨Nat.lt_of_lt_of_le hl1 hE2.store.size, hr2, litRule sl, heq, rfl,
          (hE2.store.tm l hl1).trans hl1tm, hr2tm⟩
      have hdk : ∀ c, c ≠ litName sl → (st.dfsV.insert (litName sl) (Thunk.pure (some (litRule sl))))[c]? = st.dfsV[c]? := by
        intro c hc
        have : ¬ (litName sl == c) = true := fun h => hc (beq_iff_eq.1 h).symm
        simp [Std.HashMap.getElem?_insert, this]
      refine ⟨⟨?_, hS2.sok, by rw [hsrc]; exact hinv.src, hinv.envEq, hinv.le, hinv.dom, ?_, hinv.rul, hinv.eta, ?_, ?_, hinv.etaKeys⟩, ?_⟩
      · exact cxOK_def (nm := litName sl) (w := (0, l, rr)) hinv.cx hP he
      · intro c df h
        by_cases hc : litName sl = c
        · subst hc
          simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, if_true, Option.bind_some] at h
          have h' : some (litRule sl) = some df := h
          obtain rfl := Option.some.inj h'
          exact heq
        · rw [hdk c (Ne.symm hc)] at h
          exact hinv.dfs c df h
      · intro c hc
        by_cases hk : litName sl = c
        · subst hk
          exact (hlit.mirror sl).1 hsl
        · rw [hdk c (Ne.symm hk)] at hc
          exact hinv.dfsKeys c hc
      · refine hinv.famsOK_of_grows ⟨fun c ci h => h, ?_⟩ rfl
        intro c df h
        refine ⟨c, dsNow_mono' (st := st) (st' := { st with dfsV := st.dfsV.insert (litName sl) (Thunk.pure (some (litRule sl))) }) (nm := litName sl) rfl rfl (fun c' hc' => hdk c' hc') ?_ c df h⟩
        intro df hdf
        simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, if_true, Option.bind_some]
        rcases hlit.dfsLit sl with h0 | h0
        · rw [h0] at hdf; simp at hdf
        · rw [h0] at hdf; simpa using hdf
      · refine ⟨hlit.mirror, hlit.ty, hlit.eq, hlit.pend, ⟨Nat.lt_of_lt_of_le hlit.strTP.1 hP.size, (hP.tm _ hlit.strTP.1).trans hlit.strTP.2⟩, hlit.lzNone, fun s => ?_⟩
        by_cases hs : litName sl = litName s
        · have : sl = s := litName_injective hs
          subst this
          right; simp [Std.HashMap.getElem?_insert]
        · rw [hdk _ (Ne.symm hs)]; exact hlit.dfsLit s


theorem SwInv.setPend {cfg : Cfg} {s : SwSt} {envL : VEnv} (a : Array String) (h : SwInv cfg s envL) :
    SwInv cfg ({ s with litPend := a } : SwSt) envL :=
  ⟨h.cx, h.su, h.src, h.envEq, h.le, h.dom, h.dfs, h.rul, h.eta, h.dfsKeys, h.famsOK, h.etaKeys⟩

theorem litFold_inv {cfg : Cfg} {envL : VEnv} : ∀ (xs : List String) (b0 : Bool) (st : SwSt),
    SwInv cfg st envL → SwLit cfg st envL → (∀ x ∈ xs, st.litIn.contains x = true) →
    SwInv cfg (xs.foldl (fun (p : Bool × SwSt) sl => let (b, s) := litEquate p.2 sl; (p.1 && b, s)) (b0, st)).2 envL ∧
    SwLit cfg (xs.foldl (fun (p : Bool × SwSt) sl => let (b, s) := litEquate p.2 sl; (p.1 && b, s)) (b0, st)).2 envL := by
  intro xs
  induction xs with
  | nil => intro b0 st h1 h2 _; exact ⟨h1, h2⟩
  | cons x xs ih =>
    intro b0 st h1 h2 hx
    obtain ⟨i1, l1⟩ := litEquate_inv h1 h2 (hx x (List.mem_cons_self ..))
    have hl : (litEquate st x).2.litIn = st.litIn := litEquate_litIn st x
    refine ih (b0 && (litEquate st x).1) (litEquate st x).2 i1 l1 fun y hy => ?_
    rw [hl]; exact hx y (List.mem_cons_of_mem _ hy)

/-- The literal row keeps the sweep-to-chain relation at the entry's `LitPhase` environment `envL`. -/
theorem litRow_sound {cfg : Cfg} {st : SwSt} {envP envL : VEnv} {e : KDecl} {eid : Array Nat}
    (hinv : SwInv cfg st envP) (hlit : SwLit cfg st envP) (hle : envP ≤ envL)
    (hn : NewLits st envP envL ((declLitsS st.ts.src e.decl eid).filter (!st.litIn.contains ·))) :
    SwInv cfg (litRow cfg st e eid).2.1 envL ∧ SwLit cfg (litRow cfg st e eid).2.1 envL := by
  obtain ⟨i2, l2⟩ := litS2_inv hinv hlit hle hn
  unfold litRow
  simp only []
  generalize litS2 cfg st ((declLitsS st.ts.src e.decl eid).filter (!st.litIn.contains ·)) = s2 at i2 l2
  refine litFold_inv _ true _ (i2.setPend _) ?_ ?_
  · refine ⟨l2.mirror, l2.ty, l2.eq, fun s hs => l2.pend s ?_, l2.strTP, l2.lzNone, l2.dfsLit⟩
    simp only [Array.toList_filter, List.mem_filter] at hs
    exact hs.1
  · intro x hx
    simp only [Array.toList_filter, List.mem_filter] at hx
    exact l2.pend x hx.1
end Sgcheck.U.Sweep
