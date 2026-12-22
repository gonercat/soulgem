module

public import Sgcheck.U.DecInv
public import Sgcheck.U.SpecPass
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Iterate
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix

@[expose] public section

/-! # The decoder's recorded ids name the declaration's type and value -/

namespace Sgcheck
open Lean Soulgem.SpecK Sgcheck.U Sgcheck.Rd

theorem keeps_names (j : JV) (k : String) : Keeps (Rd.names j k) := by
  unfold Rd.names
  exact keeps_bind keeps_get fun _ => keeps_bind (keeps_idxs _ _) fun _ => keeps_listMapM (fun _ => keeps_at' _ _ _) _

theorem keeps_hintsOf (d : JV) : Keeps (Rd.hintsOf d) := by
  unfold Rd.hintsOf
  split
  · split
    · exact keeps_pure _
    · exact keeps_pure _
    · exact keeps_bind (keeps_nat _ _) fun _ => keeps_pure _
  · intro s a s' h; cases h

theorem exprD_spec {j : JV} {k : String} {s s' : Dec} {e : Expr} (h : Rd.exprD j k s = .ok (e, s')) :
    ∃ i, s' = { s with cur := s.cur.push i } ∧ i < s.exprs.size ∧ e = tmOfE s.exprs i := by
  unfold Rd.exprD at h
  obtain ⟨i, s1, h1, h2⟩ := bind_inv h
  have hs1 : s1 = s := keeps_nat j k s i s1 h1
  subst hs1
  obtain ⟨u, s2, h3, h4⟩ := bind_inv h2
  cases h3
  obtain ⟨g, s3, h5, h6⟩ := bind_inv h4
  obtain ⟨rfl, rfl⟩ := get_inv h5
  obtain ⟨hs3, hlt, he⟩ := at_inv h6
  refine ⟨i, hs3, hlt, ?_⟩
  rw [he]; simp only [tmOfE, Array.getElem?_eq_getElem hlt, Option.getD_some]

theorem cval_spec {d : JV} {s s' : Dec} {cv : ConstantVal} (h : Rd.cval d s = .ok (cv, s')) :
    ∃ i, s' = { s with cur := s.cur.push i } ∧ i < s.exprs.size ∧ cv.type = tmOfE s.exprs i := by
  unfold Rd.cval at h
  obtain ⟨n, s1, h1, h2⟩ := bind_inv h
  have hs1 : s1 = s := keeps_name d "name" s n s1 h1
  subst hs1
  obtain ⟨ns, s2, h3, h4⟩ := bind_inv h2
  have hs2 : s2 = s1 := keeps_names d "levelParams" s1 ns s2 h3
  subst hs2
  obtain ⟨t, s3, h5, h6⟩ := bind_inv h4
  obtain ⟨hr, hs⟩ := pure_inv h6
  obtain ⟨i, hi, hlt, he⟩ := exprD_spec h5
  refine ⟨i, ?_, hlt, ?_⟩
  · rw [hs, hi]
  · rw [hr]; exact he

/-- The declaration's type (and value) are the expressions the table holds at the recorded ids. -/
def EidLink (ex : Array Expr) (k : KDecl) (c : Array Nat) : Prop :=
  match k.decl with
  | .defnDecl v => ∃ i j, c = #[i, j] ∧ i < ex.size ∧ j < ex.size ∧ v.type = tmOfE ex i ∧ v.value = tmOfE ex j
  | .thmDecl v => ∃ i j, c = #[i, j] ∧ i < ex.size ∧ j < ex.size ∧ v.type = tmOfE ex i ∧ v.value = tmOfE ex j
  | .opaqueDecl v => ∃ i j, c = #[i, j] ∧ i < ex.size ∧ j < ex.size ∧ v.type = tmOfE ex i ∧ v.value = tmOfE ex j
  | .axiomDecl v => ∃ i, c = #[i] ∧ i < ex.size ∧ v.type = tmOfE ex i
  | _ => True

/-- A computation whose every result satisfies `P`. -/
def Post {α : Type} (m : DM α) (P : α → Prop) : Prop := ∀ s a s', m s = .ok (a, s') → P a

theorem Post_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Post (pure a : DM α) P := by
  intro s b s' hh; obtain ⟨rfl, rfl⟩ := pure_inv hh; exact h
theorem Post_throw {α : Type} {P : α → Prop} (e : String) : Post (throw e : DM α) P := by
  intro s b s' hh; cases hh
theorem Post_bind {α β : Type} {m : DM α} {f : α → DM β} {P : β → Prop} (hf : ∀ a, Post (f a) P) :
    Post (m >>= f) P := by
  intro s b s' hh
  obtain ⟨a, s1, h1, h2⟩ := bind_inv hh
  exact hf a s1 b s' h2
theorem Post_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {m n : DM α} (hm : Post m P) (hn : Post n P) :
    Post (if c then m else n) P := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

def IsInd (k : KDecl) : Prop := ∃ a b c d, k.decl = .inductDecl a b c d

set_option maxHeartbeats 1000000 in
theorem inductive_isInd (d : JV) : Post (Rd.inductive_ d) IsInd := by
  unfold Rd.inductive_
  refine Post_bind fun _ => Post_bind fun _ => Post_bind fun _ => Post_bind fun _ => ?_
  split
  · dsimp only
    repeat' first | refine Post_bind fun _ => ?_ | refine Post_ite ?_ ?_ | exact Post_throw _ | (refine Post_pure ?_; exact ⟨_, _, _, _, rfl⟩)
  · exact Post_throw _

theorem keeps_arr (d : JV) (k : String) : Keeps (Rd.arr d k) := by
  unfold Rd.arr
  split
  · exact keeps_pure _
  · exact keeps_throw _

theorem keeps_expr (j : JV) (k : String) : Keeps (Rd.expr j k) := by
  unfold Rd.expr
  exact keeps_bind keeps_get fun _ => keeps_bind (keeps_nat _ _) fun _ => keeps_at' _ _ _

macro "keeps" : tactic => `(tactic| (repeat' (first | exact keeps_pure _ | exact keeps_throw _ | exact keeps_get | exact keeps_nat _ _ | exact keeps_name _ _ | exact keeps_names _ _ | exact keeps_bool _ _ | exact keeps_idxs _ _ | exact keeps_at' _ _ _ | exact keeps_arr _ _ | exact keeps_expr _ _ | refine keeps_bind ?_ fun _ => ?_ | split)))

theorem keeps_nameOf (j : JV) : Keeps (Rd.nameOf j) := by
  unfold Rd.nameOf; keeps

theorem keeps_levelOf (j : JV) : Keeps (Rd.levelOf j) := by
  unfold Rd.levelOf; keeps

/-- A computation that leaves the decoded declarations and their recorded ids alone. -/
def KOE {α : Type} (m : DM α) : Prop := ∀ s a s', m s = .ok (a, s') → s'.out = s.out ∧ s'.eids = s.eids

theorem Keeps.koe {α : Type} {m : DM α} (h : Keeps m) : KOE m := by
  intro s a s' hh; rw [h s a s' hh]; exact ⟨rfl, rfl⟩
theorem koe_pure {α : Type} (a : α) : KOE (pure a : DM α) := (keeps_pure a).koe
theorem koe_throw {α : Type} (e : String) : KOE (throw e : DM α) := (keeps_throw e).koe
theorem koe_bind {α β : Type} {m : DM α} {f : α → DM β} (hm : KOE m) (hf : ∀ a, KOE (f a)) : KOE (m >>= f) := by
  intro s b s' hh
  obtain ⟨a, s1, h1, h2⟩ := bind_inv hh
  obtain ⟨a1, a2⟩ := hm s a s1 h1
  obtain ⟨b1, b2⟩ := hf a s1 b s' h2
  exact ⟨b1.trans a1, b2.trans a2⟩
theorem koe_listMapM {α β : Type} {f : α → DM β} (hf : ∀ a, KOE (f a)) : ∀ l : List α, KOE (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact koe_pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact koe_bind (hf a) fun _ => koe_bind (koe_listMapM hf l) fun _ => koe_pure _
theorem koe_arrayMapM {α β : Type} {f : α → DM β} (hf : ∀ a, KOE (f a)) (xs : Array α) : KOE (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp]
  exact koe_bind (koe_listMapM hf _) fun _ => koe_pure _
theorem koe_cval (d : JV) : KOE (Rd.cval d) := by
  intro s a s' h
  obtain ⟨i, hi, _⟩ := cval_spec h
  rw [hi]; exact ⟨rfl, rfl⟩

macro "koe" : tactic => `(tactic| (repeat' (first | exact koe_pure _ | exact koe_throw _ | exact koe_cval _ | (apply koe_listMapM; intro _) | (apply koe_arrayMapM; intro _) | refine koe_bind ?_ fun _ => ?_ | (apply Keeps.koe; keeps) | split)))

theorem koe_modify (g : Dec → Dec) (hg : ∀ s, (g s).out = s.out ∧ (g s).eids = s.eids) :
    KOE (modify g : DM Unit) := by
  intro s a s' h; cases h; exact hg s

theorem koe_flags (t : JV) : KOE (Rd.flags? t) := by
  unfold Rd.flags?
  dsimp only
  repeat' (first | exact koe_pure _ | exact koe_throw _ | (apply koe_modify; intro _; exact ⟨rfl, rfl⟩) | refine koe_bind ?_ fun _ => ?_ | split | (apply Keeps.koe; keeps))

set_option maxHeartbeats 1000000 in
theorem inductive_koe (d : JV) : KOE (Rd.inductive_ d) := by
  unfold Rd.inductive_
  dsimp only
  repeat' (first | exact koe_pure _ | exact koe_throw _ | exact koe_cval _ | exact koe_flags _ | (apply koe_modify; intro _; exact ⟨rfl, rfl⟩) | (apply koe_listMapM; intro _) | (apply koe_arrayMapM; intro _) | refine koe_bind ?_ fun _ => ?_ | split)
  all_goals (try (apply Keeps.koe; keeps; done))
  all_goals (try (apply koe_listMapM))
theorem declOf_spec {j : JV} {s s' : Dec} {k : KDecl} (h : Rd.declOf j s = .ok (k, s')) (hc : s.cur = #[]) :
    EidLink s.exprs k s'.cur ∧ s'.out = s.out ∧ s'.eids = s.eids := by
  unfold Rd.declOf at h
  rcases hd : j.getObjVal? "def" with _ | d
  · simp only [hd] at h
    rcases ht : j.getObjVal? "thm" with _ | d
    · simp only [ht] at h
      rcases ho : j.getObjVal? "opaque" with _ | d
      · simp only [ho] at h
        rcases ha : j.getObjVal? "axiom" with _ | d
        · simp only [ha] at h
          rcases hq : j.getObjVal? "quot" with _ | d
          · simp only [hq] at h
            rcases hi : j.getObjVal? "inductive" with _ | d
            · simp only [hi] at h; cases h
            · simp only [hi] at h
              obtain ⟨a, b, c, e, he⟩ := inductive_isInd d s k s' h
              exact ⟨by simp only [EidLink, he], inductive_koe d s k s' h⟩
          · simp only [hq] at h
            obtain ⟨hr, hs'⟩ := pure_inv h
            subst hr hs'; exact ⟨by simp only [EidLink], rfl, rfl⟩
        · simp only [ha] at h
          obtain ⟨cv, s1, h2, h3⟩ := bind_inv h
          obtain ⟨i, hi1, hi2, hi3⟩ := cval_spec h2
          obtain ⟨b, s2, h4, h5⟩ := bind_inv h3
          have e2 := keeps_bool d "isUnsafe" s1 b s2 h4
          obtain ⟨hr, hs'⟩ := pure_inv h5
          subst hi1
          rw [e2] at hs'
          subst hr hs'
          exact ⟨⟨i, by simp only [hc]; rfl, hi2, hi3⟩, rfl, rfl⟩
      · simp only [ho] at h
        obtain ⟨cv, s1, h2, h3⟩ := bind_inv h
        obtain ⟨i, hi1, hi2, hi3⟩ := cval_spec h2
        obtain ⟨v, s2, h4, h5⟩ := bind_inv h3
        obtain ⟨j', hj1, hj2, hj3⟩ := exprD_spec h4
        obtain ⟨ub, s3, h6, h7⟩ := bind_inv h5
        have e3 := keeps_bool d "isUnsafe" s2 ub s3 h6
        obtain ⟨al, s4, h8, h9⟩ := bind_inv h7
        have e4 := keeps_names d "all" s3 al s4 h8
        obtain ⟨hr, hs'⟩ := pure_inv h9
        subst hi1 hj1
        rw [e4, e3] at hs'
        subst hr hs'
        exact ⟨⟨i, j', by simp only [hc]; rfl, hi2, hj2, hi3, hj3⟩, rfl, rfl⟩
    · simp only [ht] at h
      obtain ⟨cv, s1, h2, h3⟩ := bind_inv h
      obtain ⟨i, hi1, hi2, hi3⟩ := cval_spec h2
      obtain ⟨v, s2, h4, h5⟩ := bind_inv h3
      obtain ⟨j', hj1, hj2, hj3⟩ := exprD_spec h4
      obtain ⟨al, s3, h6, h7⟩ := bind_inv h5
      have e3 := keeps_names d "all" s2 al s3 h6
      obtain ⟨hr, hs'⟩ := pure_inv h7
      subst hi1 hj1
      rw [e3] at hs'
      subst hr hs'
      exact ⟨⟨i, j', by simp only [hc]; rfl, hi2, hj2, hi3, hj3⟩, rfl, rfl⟩
  · simp only [hd] at h
    rcases hs : d.getObjValAs? String "safety" with e | str
    · simp only [hs] at h; cases h
    · simp only [hs] at h
      by_cases h1 : str = "safe"
      · subst h1; simp only at h
        obtain ⟨sf, s0, h0, h1⟩ := bind_inv h
        obtain ⟨rfl, rfl⟩ := pure_inv h0
        obtain ⟨cv, s1, h2, h3⟩ := bind_inv h1
        obtain ⟨i, hi1, hi2, hi3⟩ := cval_spec h2
        obtain ⟨v, s2, h4, h5⟩ := bind_inv h3
        obtain ⟨j', hj1, hj2, hj3⟩ := exprD_spec h4
        obtain ⟨ht, s3, h6, h7⟩ := bind_inv h5
        have e3 := keeps_hintsOf d s2 ht s3 h6
        obtain ⟨al, s4, h8, h9⟩ := bind_inv h7
        have e4 := keeps_names d "all" s3 al s4 h8
        obtain ⟨hr, hs'⟩ := pure_inv h9
        subst hi1 hj1
        rw [e4, e3] at hs'
        subst hr hs'
        exact ⟨⟨i, j', by simp only [hc]; rfl, hi2, hj2, hi3, hj3⟩, rfl, rfl⟩

      · by_cases h2 : str = "unsafe"
        · subst h2; simp only at h
          obtain ⟨sf, s0, h0, h1⟩ := bind_inv h
          obtain ⟨rfl, rfl⟩ := pure_inv h0
          obtain ⟨cv, s1, h2, h3⟩ := bind_inv h1
          obtain ⟨i, hi1, hi2, hi3⟩ := cval_spec h2
          obtain ⟨v, s2, h4, h5⟩ := bind_inv h3
          obtain ⟨j', hj1, hj2, hj3⟩ := exprD_spec h4
          obtain ⟨ht, s3, h6, h7⟩ := bind_inv h5
          have e3 := keeps_hintsOf d s2 ht s3 h6
          obtain ⟨al, s4, h8, h9⟩ := bind_inv h7
          have e4 := keeps_names d "all" s3 al s4 h8
          obtain ⟨hr, hs'⟩ := pure_inv h9
          subst hi1 hj1
          rw [e4, e3] at hs'
          subst hr hs'
          exact ⟨⟨i, j', by simp only [hc]; rfl, hi2, hj2, hi3, hj3⟩, rfl, rfl⟩
        · by_cases h3 : str = "partial"
          · subst h3; simp only at h
            obtain ⟨sf, s0, h0, h1⟩ := bind_inv h
            obtain ⟨rfl, rfl⟩ := pure_inv h0
            obtain ⟨cv, s1, h2, h3⟩ := bind_inv h1
            obtain ⟨i, hi1, hi2, hi3⟩ := cval_spec h2
            obtain ⟨v, s2, h4, h5⟩ := bind_inv h3
            obtain ⟨j', hj1, hj2, hj3⟩ := exprD_spec h4
            obtain ⟨ht, s3, h6, h7⟩ := bind_inv h5
            have e3 := keeps_hintsOf d s2 ht s3 h6
            obtain ⟨al, s4, h8, h9⟩ := bind_inv h7
            have e4 := keeps_names d "all" s3 al s4 h8
            obtain ⟨hr, hs'⟩ := pure_inv h9
            subst hi1 hj1
            rw [e4, e3] at hs'
            subst hr hs'
            exact ⟨⟨i, j', by simp only [hc]; rfl, hi2, hj2, hi3, hj3⟩, rfl, rfl⟩
          · simp [h1, h2, h3] at h
            obtain ⟨a, s1, h0, _⟩ := bind_inv h
            cases h0

theorem tmOfE_push {ex : Array Expr} {e : Expr} {i : Nat} (h : i < ex.size) : tmOfE (ex.push e) i = tmOfE ex i := by
  simp only [tmOfE, Array.getElem?_push, show i ≠ ex.size by omega, ite_false]

theorem EidLink.push {ex : Array Expr} {k : KDecl} {c : Array Nat} (e : Expr) (h : EidLink ex k c) :
    EidLink (ex.push e) k c := by
  obtain ⟨d, recs⟩ := k
  cases d <;> simp only [EidLink] at h ⊢
  · obtain ⟨i, h1, h2, h3⟩ := h
    exact ⟨i, h1, by simp only [Array.size_push]; omega, by rw [tmOfE_push h2]; exact h3⟩
  all_goals first
    | trivial
    | (obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := h
       exact ⟨i, j, h1, by simp only [Array.size_push]; omega, by simp only [Array.size_push]; omega,
         by rw [tmOfE_push h2]; exact h4, by rw [tmOfE_push h3]; exact h5⟩)

/-- A definition, theorem or opaque record carries no recursors (only an inductive record has them). -/
def DeclRecs (k : KDecl) : Prop :=
  (∀ v, k.decl = .defnDecl v → k.recs = []) ∧ (∀ v, k.decl = .thmDecl v → k.recs = []) ∧
  (∀ v, k.decl = .opaqueDecl v → k.recs = [])

theorem DeclRecs.of_ind {k : KDecl} (h : IsInd k) : DeclRecs k := by
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨(fun v hv => by rw [h] at hv; cases hv), (fun v hv => by rw [h] at hv; cases hv),
    (fun v hv => by rw [h] at hv; cases hv)⟩

theorem Post_bind' {α β : Type} {m : DM α} {f : α → DM β} {Q : α → Prop} {P : β → Prop} (hm : Post m Q)
    (hf : ∀ a, Q a → Post (f a) P) : Post (m >>= f) P := by
  intro s b s' hh
  obtain ⟨a, s1, h1, h2⟩ := bind_inv hh
  exact hf a (hm s a s1 h1) s1 b s' h2

set_option maxHeartbeats 1000000 in
theorem declOf_recs (j : JV) : Post (Rd.declOf j) DeclRecs := by
  unfold Rd.declOf
  repeat' first
    | refine Post_bind fun _ => ?_
    | refine Post_ite ?_ ?_
    | exact Post_throw _
    | (refine Post_bind' (inductive_isInd _) fun k hk => Post_pure (DeclRecs.of_ind hk))
    | (refine Post_pure ⟨?_, ?_, ?_⟩ <;> intro v hv <;> first | rfl | cases hv)
    | split

/-- The recorded ids of each decoded declaration name its type and value in the expression table. -/
structure EidInv (d : Dec) : Prop where
  sz : d.eids.size = d.out.size
  link : ∀ {n : Nat} {k c}, d.out[n]? = some k → d.eids[n]? = some c → EidLink d.exprs k c
  recs0 : ∀ {n : Nat} {k}, d.out[n]? = some k → DeclRecs k

theorem EidInv.empty : EidInv {} := ⟨rfl, fun h => by simp at h, fun h => by simp at h⟩

theorem EidInv.congr {d d' : Dec} (eo : d'.out = d.out) (ei : d'.eids = d.eids) (ee : d'.exprs = d.exprs)
    (h : EidInv d) : EidInv d' :=
  ⟨by rw [eo, ei]; exact h.sz, fun {n : Nat} {k c} h1 h2 => by rw [eo] at h1; rw [ei] at h2; rw [ee]; exact h.link h1 h2,
    fun {n : Nat} {k} h1 => by rw [eo] at h1; exact h.recs0 h1⟩

theorem frozen_keeps {α : Type} {m : DM α} (hm : Keeps m) {s s' : Dec} {a : α} (h : Rd.frozen m s = .ok (a, s')) :
    s' = s := by
  unfold Rd.frozen at h
  obtain ⟨g, s1, h1, h2⟩ := bind_inv h
  obtain ⟨rfl, rfl⟩ := get_inv h1
  obtain ⟨b, s2, h3, h4⟩ := bind_inv h2
  have := hm _ _ _ h3; subst this
  obtain ⟨u, s3, h5, h6⟩ := bind_inv h4
  obtain ⟨hr, hs⟩ := pure_inv h6
  cases h5; rw [hs]

theorem EidInv.pushE {d : Dec} (h : EidInv d) (e : Expr) (k : Nat) :
    EidInv { d with exprs := d.exprs.push e, kids := d.kids.push k } :=
  ⟨h.sz, fun h1 h2 => (h.link h1 h2).push e, fun h1 => h.recs0 h1⟩

theorem EidInv.pushDecl {d : Dec} (h : EidInv d) {k : KDecl} {c : Array Nat} (hl : EidLink d.exprs k c) (hr : DeclRecs k) :
    EidInv { d with out := d.out.push k, eids := d.eids.push c } := by
  refine ⟨by simp only [Array.size_push, h.sz], fun {n} {k' c'} h1 h2 => ?_, fun {n} {k'} h1 => ?_⟩
  · simp only [Array.getElem?_push] at h1 h2
    split at h1
    · rename_i hn
      have hn' : n = d.out.size := hn
      rw [ite_eq_left (by rw [h.sz]; exact hn')] at h2
      cases h1; cases h2; exact hl
    · rename_i hn
      rw [ite_eq_right (by rw [h.sz]; exact hn)] at h2
      exact h.link h1 h2
  · simp only [Array.getElem?_push] at h1
    split at h1
    · cases h1; exact hr
    · exact h.recs0 h1

theorem frozen_decl {α : Type} {m : DM α} {s s3 : Dec} {a : α} (h : Rd.frozen m s = .ok (a, s3)) :
    ∃ s4, m s = .ok (a, s4) ∧ s3 = { s4 with exprs := s.exprs, kids := s.kids } := by
  unfold Rd.frozen at h
  obtain ⟨g, s1, h1, h2⟩ := bind_inv h
  obtain ⟨rfl, rfl⟩ := get_inv h1
  obtain ⟨b, s2, h3, h4⟩ := bind_inv h2
  obtain ⟨u, s5, h5, h6⟩ := bind_inv h4
  obtain ⟨hr, hs⟩ := pure_inv h6
  cases h5
  subst hr
  exact ⟨s2, h3, hs⟩

theorem record_eid {j : JV} {s s' : Dec} (hI : EidInv s) (h : Rd.record j s = .ok ((), s')) : EidInv s' := by
  unfold Rd.record at h
  simp only at h
  rcases hin : (j.getObjValAs? Nat "in").toOption with _ | i
  · simp only [hin] at h
    rcases hil : (j.getObjValAs? Nat "il").toOption with _ | i
    · simp only [hil] at h
      rcases hie : (j.getObjValAs? Nat "ie").toOption with _ | i
      · simp only [hie] at h
        rcases hm : j.getObjVal? "meta" with _ | m
        · simp only [hm] at h
          obtain ⟨g, s1, h1, h2⟩ := bind_inv h
          obtain ⟨rfl, rfl⟩ := get_inv h1
          split at h2
          · obtain ⟨u, s2, h3, h4⟩ := bind_inv h2
            cases h3
            obtain ⟨k, s3, h5, h6⟩ := bind_inv h4
            obtain ⟨s4, h7, h8⟩ := frozen_decl h5
            have hd := declOf_spec h7 rfl
            cases h6
            rw [h8]
            have := (hI.pushDecl (k := k) (c := s4.cur) hd.1 (declOf_recs j _ _ _ h7))
            refine EidInv.congr ?_ ?_ ?_ this
            all_goals simp only [hd.2.1, hd.2.2]
          · obtain ⟨u, s3, h5, h6⟩ := bind_inv h2; cases h5
        · simp only [hm] at h
          split at h
          · obtain ⟨g, s1, h1, h2⟩ := bind_inv h
            obtain ⟨rfl, rfl⟩ := get_inv h1
            split at h2
            · obtain ⟨u, s3, h5, h6⟩ := bind_inv h2; cases h5
            · cases h2; exact hI.congr (by rfl) (by rfl) (by rfl)
          · obtain ⟨u, s3, h5, h6⟩ := bind_inv h; cases h5
      · simp only [hie] at h
        obtain ⟨⟨e, x⟩, s1, h1, h2⟩ := bind_inv h
        obtain ⟨hs1, hb, he⟩ := exprOf_spec h1; subst hs1
        obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
        obtain ⟨rfl, rfl⟩ := get_inv h3
        split at h4
        · cases h4; exact hI.pushE e _
        · obtain ⟨u, s3, h5, h6⟩ := bind_inv h4; cases h5
    · simp only [hil] at h
      obtain ⟨n, s1, h1, h2⟩ := bind_inv h
      have p1 := frozen_keeps (keeps_levelOf j) h1; subst p1
      obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
      obtain ⟨rfl, rfl⟩ := get_inv h3
      split at h4
      · cases h4; exact hI.congr (by rfl) (by rfl) (by rfl)
      · obtain ⟨u, s3, h5, h6⟩ := bind_inv h4; cases h5
  · simp only [hin] at h
    obtain ⟨n, s1, h1, h2⟩ := bind_inv h
    have p1 := frozen_keeps (keeps_nameOf j) h1; subst p1
    obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
    obtain ⟨rfl, rfl⟩ := get_inv h3
    split at h4
    · cases h4; exact hI.congr (by rfl) (by rfl) (by rfl)
    · obtain ⟨u, s3, h5, h6⟩ := bind_inv h4; cases h5

theorem decodeLine_eid {s s' : Dec} {l : ByteArray} (hI : EidInv s) (h : decodeLineAny s l = .ok s') : EidInv s' := by
  unfold decodeLineAny at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i j hj
    split at h
    · rename_i p hp
      obtain ⟨u, t⟩ := p
      cases h
      exact record_eid (s := { s with line := s.line + 1 }) (EidInv.congr (d := s) rfl rfl rfl hI) hp
    · cases h

theorem decodeLines_eid {ls : List ByteArray} {s s0 : Dec} (hI : EidInv s0) (h : ls.foldlM decodeLineAny s0 = .ok s) :
    EidInv s := by
  induction ls generalizing s0 with
  | nil => simp only [List.foldlM_nil] at h; cases h; exact hI
  | cons l ls ih =>
    simp only [List.foldlM_cons] at h
    cases h1 : decodeLineAny s0 l with
    | error e => rw [h1] at h; cases h
    | ok s1 => rw [h1] at h; exact ih (decodeLine_eid hI h1) h

theorem srcOf_link {d : Dec} (h : EidInv d) {n : Nat} {k : KDecl} {c : Array Nat} (h1 : d.out[n]? = some k)
    (h2 : d.eids[n]? = some c) : EidLink d.exprs k c := h.link h1 h2

end Sgcheck

