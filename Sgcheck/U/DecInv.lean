module

public import Sgcheck.Decode
public import Sgcheck.U.Src
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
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
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The decoder's records form a well-formed source store -/

namespace Sgcheck
open Lean Soulgem.SpecK Sgcheck.U Sgcheck.Rd

/-- The tables of a decoder state, as the source store reads them. -/
structure DecInv (d : Dec) : Prop where
  sz : d.kids.size = d.exprs.size
  node : ∀ {i} {x : SNode}, d.snodes[i]? = some x → x.Below i ∧ d.exprs[i]? = some (x.denote d.exprs)

theorem DecInv.empty : DecInv {} := ⟨rfl, fun h => absurd (KTab.lt_size_of_getElem? h) (Nat.not_lt_zero _)⟩

theorem bind_inv {α β : Type} {m : DM α} {f : α → DM β} {s : Dec} {r : β × Dec} (h : (m >>= f) s = .ok r) :
    ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok r := by
  simp only [bind, StateT.bind] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem pure_inv {α : Type} {a b : α} {s s' : Dec} (h : (pure a : DM α) s = .ok (b, s')) : b = a ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

/-- A computation that leaves the state alone. -/
def Keeps {α : Type} (m : DM α) : Prop := ∀ s a s', m s = .ok (a, s') → s' = s

theorem at_inv {α : Type} [Inhabited α] {a : Array α} {i : Nat} {w : String} {s b : _} {s' : Dec}
    (h : (at! a i w) s = .ok (b, s')) : s' = s ∧ ∃ hi : i < a.size, b = a[i] := by
  unfold at! at h
  split at h
  · rename_i hi; cases h; exact ⟨rfl, hi, rfl⟩
  · cases h

theorem keeps_nat (j : JV) (k : String) : Keeps (nat j k) := by
  intro s a s' h
  unfold nat at h
  cases hn : j.getObjValAs? Nat k <;> simp only [hn] at h <;> cases h
  rfl

theorem eid_spec {j : JV} {k : String} {s s' : Dec} {i : Nat} {e : Expr} (h : eid j k s = .ok ((i, e), s')) :
    s' = s ∧ i < s.exprs.size ∧ e = tmOfE s.exprs i := by
  unfold eid at h
  obtain ⟨i', s1, h1, h2⟩ := bind_inv h
  have hs1 : s1 = s := keeps_nat j k s i' s1 h1
  subst hs1
  obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
  have hg : s2 = s1 ∧ g = s1 := by cases h3; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hg
  obtain ⟨e', s3, h5, h6⟩ := bind_inv h4
  obtain ⟨hr, hs⟩ := pure_inv h6
  obtain ⟨hs3, hlt, he⟩ := at_inv h5
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  refine ⟨?_, hlt, ?_⟩
  · rw [hs, hs3]
  · rw [he]; simp only [tmOfE, Array.getElem?_eq_getElem hlt, Option.getD_some]

theorem get_inv {s s' a : Dec} (h : (get : DM Dec) s = .ok (a, s')) : a = s ∧ s' = s := by cases h; exact ⟨rfl, rfl⟩

theorem keeps_bind {α β : Type} {m : DM α} {f : α → DM β} (hm : Keeps m) (hf : ∀ a, Keeps (f a)) : Keeps (m >>= f) := by
  intro s b s'' h
  obtain ⟨a, s1, h1, h2⟩ := bind_inv h
  have := hm s a s1 h1; subst this
  exact hf a s1 b s'' h2

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : DM α) := fun _s _b _s' h => (pure_inv h).2
theorem keeps_throw {α : Type} (e : String) : Keeps (throw e : DM α) := fun s b s' h => by cases h
theorem keeps_get : Keeps (get : DM Dec) := fun _s _b _s' h => (get_inv h).2
theorem keeps_at' {α : Type} [Inhabited α] (a : Array α) (i : Nat) (w : String) : Keeps (at! a i w) :=
  fun _s _b _s' h => (at_inv h).1

theorem keeps_listMapM {α β : Type} {f : α → DM β} (hf : ∀ a, Keeps (f a)) : ∀ l : List α, Keeps (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact keeps_pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact keeps_bind (hf a) fun _ => keeps_bind (keeps_listMapM hf l) fun _ => keeps_pure _

theorem keeps_name (j : JV) (k : String) : Keeps (name j k) := by
  unfold name; exact keeps_bind keeps_get fun _ => keeps_bind (keeps_nat _ _) fun _ => keeps_at' _ _ _

theorem keeps_idxs (j : JV) (k : String) : Keeps (idxs j k) := by
  intro s a s' h
  unfold idxs at h
  cases hn : j.getObjValAs? (Array Nat) k <;> simp only [hn] at h <;> cases h
  rfl

theorem keeps_levelsOf (j : JV) (k : String) : Keeps (levelsOf j k) := by
  unfold levelsOf
  exact keeps_bind keeps_get fun _ => keeps_bind (keeps_idxs _ _) fun _ => keeps_listMapM (fun _ => keeps_at' _ _ _) _

theorem keeps_bool (j : JV) (k : String) : Keeps (Rd.bool j k) := by
  intro s a s' h
  unfold Rd.bool at h
  cases hn : j.getObjValAs? Bool k <;> simp only [hn] at h <;> cases h
  rfl

theorem keeps_binfo (str : String) : Keeps (binfo str) := by
  unfold binfo; split <;> first | exact keeps_pure _ | exact keeps_throw _

theorem keeps_binderI (j : JV) : Keeps (binderI j) := by
  unfold binderI
  exact keeps_bind (keeps_name _ _) fun _ => keeps_bind (fun s a s' h => (eid_spec (i := a.1) (e := a.2) h).1)
    fun _ => keeps_bind (fun s a s' h => (eid_spec (i := a.1) (e := a.2) h).1) fun _ => keeps_bind (keeps_binfo _) fun _ => keeps_pure _

theorem binderI_spec {j : JV} {s s' : Dec} {n : Name} {it ib : Nat} {t b : Expr} {bi : BinderInfo}
    (h : binderI j s = .ok ((n, (it, t), (ib, b), bi), s')) :
    s' = s ∧ it < s.exprs.size ∧ t = tmOfE s.exprs it ∧ ib < s.exprs.size ∧ b = tmOfE s.exprs ib := by
  unfold binderI at h
  obtain ⟨n', s1, h1, h2⟩ := bind_inv h
  have e1 := keeps_name _ _ s n' s1 h1; subst e1
  obtain ⟨⟨i1, e1⟩, s2, h3, h4⟩ := bind_inv h2
  obtain ⟨hs2, hi1, he1⟩ := eid_spec h3; subst hs2
  obtain ⟨⟨i2, e2⟩, s3, h5, h6⟩ := bind_inv h4
  obtain ⟨hs3, hi2, he2⟩ := eid_spec h5; subst hs3
  obtain ⟨bi', s4, h7, h8⟩ := bind_inv h6
  have e4 := keeps_binfo _ _ _ _ h7; subst e4
  obtain ⟨hr, hs⟩ := pure_inv h8
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := hr
  exact ⟨hs, hi1, he1, hi2, he2⟩

theorem fin {s s' s1 : Dec} {e e0 : Expr} {x x0 : SNode} (hs : s1 = s) (h : (pure (e0, x0) : DM (Expr × SNode)) s1 = .ok ((e, x), s'))
    (hb : x0.Below s.exprs.size) (hd : e0 = x0.denote s.exprs) : s' = s ∧ x.Below s.exprs.size ∧ e = x.denote s.exprs := by
  obtain ⟨hr, hs'⟩ := pure_inv h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs'.trans hs, hb, hd⟩

theorem exprOf_spec {j : JV} {s s' : Dec} {e : Expr} {x : SNode} (h : exprOf j s = .ok ((e, x), s')) :
    s' = s ∧ x.Below s.exprs.size ∧ e = x.denote s.exprs := by
  unfold exprOf at h
  rcases hb : j.getObjValAs? Nat "bvar" with _ | v
  · simp only [hb] at h
    rcases hb : j.getObjValAs? Nat "sort" with _ | v
    · simp only [hb] at h
      rcases hb : j.getObjValAs? String "natVal" with _ | str
      · simp only [hb] at h
        rcases hb : j.getObjValAs? String "strVal" with _ | str
        · simp only [hb] at h
          rcases hb : j.getObjVal? "const" with _ | c
          · simp only [hb] at h
            rcases hb : j.getObjVal? "app" with _ | a
            · simp only [hb] at h
              rcases hb : j.getObjVal? "lam" with _ | b
              · simp only [hb] at h
                rcases hb : j.getObjVal? "forallE" with _ | b
                · simp only [hb] at h
                  rcases hb : j.getObjVal? "letE" with _ | l
                  · simp only [hb] at h
                    rcases hb : j.getObjVal? "proj" with _ | pj
                    · simp only [hb] at h
                      rcases hb : j.getObjValAs? String "byteArrayVal" with _ | str
                      · simp only [hb] at h; cases h
                      · simp only [hb] at h
                        obtain ⟨g, s1, h1, h2⟩ := bind_inv h
                        obtain ⟨rfl, rfl⟩ := get_inv h1
                        split at h2
                        · cases h2
                        · cases hx : hexBytes? str <;> simp only [hx] at h2
                          · cases h2
                          · exact fin rfl h2 trivial rfl
                    · simp only [hb] at h
                      obtain ⟨S, s1, h1, h2⟩ := bind_inv h
                      have e1 := keeps_name _ _ s S s1 h1; subst e1
                      obtain ⟨i, s2, h3, h4⟩ := bind_inv h2
                      have e2 := keeps_nat _ _ s1 i s2 h3; subst e2
                      obtain ⟨⟨is, ee⟩, s3, h5, h6⟩ := bind_inv h4
                      obtain ⟨hs3, hi, he⟩ := eid_spec h5; subst hs3
                      simp only at h6
                      exact fin rfl h6 hi (by simp only [SNode.denote, he])
                  · simp only [hb] at h
                    obtain ⟨n, s1, h1, h2⟩ := bind_inv h
                    have e1 := keeps_name _ _ s n s1 h1; subst e1
                    obtain ⟨nd, s2, h3, h4⟩ := bind_inv h2
                    have e2 := keeps_bool _ _ s1 nd s2 h3; subst e2
                    obtain ⟨⟨i1, e1⟩, s3, h5, h6⟩ := bind_inv h4
                    obtain ⟨hs3, hi1, he1⟩ := eid_spec h5; subst hs3
                    simp only at h6
                    obtain ⟨⟨i2, e2⟩, s4, h7, h8⟩ := bind_inv h6
                    obtain ⟨hs4, hi2, he2⟩ := eid_spec h7; subst hs4
                    simp only at h8
                    obtain ⟨⟨i3, e3⟩, s5, h9, h10⟩ := bind_inv h8
                    obtain ⟨hs5, hi3, he3⟩ := eid_spec h9; subst hs5
                    simp only at h10
                    exact fin rfl h10 ⟨hi1, hi2, hi3⟩ (by simp only [SNode.denote, he1, he2, he3])
                · simp only [hb] at h
                  obtain ⟨⟨n, ⟨it, t⟩, ⟨ib, b⟩, bi⟩, s1, h1, h2⟩ := bind_inv h
                  obtain ⟨hs1, hit, ht, hib, hbd⟩ := binderI_spec h1; subst hs1
                  simp only at h2
                  exact fin rfl h2 ⟨hit, hib⟩ (by simp only [SNode.denote, ht, hbd])
              · simp only [hb] at h
                obtain ⟨⟨n, ⟨it, t⟩, ⟨ib, b⟩, bi⟩, s1, h1, h2⟩ := bind_inv h
                obtain ⟨hs1, hit, ht, hib, hbd⟩ := binderI_spec h1; subst hs1
                simp only at h2
                exact fin rfl h2 ⟨hit, hib⟩ (by simp only [SNode.denote, ht, hbd])
            · simp only [hb] at h
              obtain ⟨⟨f, ef⟩, s1, h1, h2⟩ := bind_inv h
              obtain ⟨hs1, hf, hef⟩ := eid_spec h1
              subst hs1
              simp only at h2
              obtain ⟨⟨g, eg⟩, s2, h3, h4⟩ := bind_inv h2
              obtain ⟨hs2, hg, heg⟩ := eid_spec h3
              subst hs2
              simp only at h4
              exact fin rfl h4 ⟨hf, hg⟩ (by simp only [SNode.denote, hef, heg])
          · simp only [hb] at h
            obtain ⟨n, s1, h1, h2⟩ := bind_inv h
            have e1 := keeps_name _ _ s n s1 h1; subst e1
            obtain ⟨us, s2, h3, h4⟩ := bind_inv h2
            have e2 := keeps_levelsOf _ _ s1 us s2 h3; subst e2
            exact fin rfl h4 trivial rfl
        · simp only [hb] at h
          exact fin rfl h trivial rfl
      · simp only [hb] at h
        obtain ⟨g, s1, h1, h2⟩ := bind_inv h
        obtain ⟨-, hs1⟩ := get_inv h1
        subst hs1
        cases hn : natRead g.profile str <;> simp only [hn] at h2
        · cases h2
        · exact fin rfl h2 trivial rfl
    · simp only [hb] at h
      obtain ⟨g, s1, h1, h2⟩ := bind_inv h
      obtain ⟨rfl, rfl⟩ := get_inv h1
      obtain ⟨u, s2, h3, h4⟩ := bind_inv h2
      exact fin (at_inv h3).1 h4 trivial rfl
  · simp only [hb] at h
    exact fin rfl h trivial rfl

/-- A computation leaves the expression tables alone. -/
@[irreducible] def Pres {α : Type} (m : DM α) : Prop :=
  ∀ s a s', m s = .ok (a, s') → s'.exprs = s.exprs ∧ s'.kids = s.kids

theorem Pres.run {α : Type} {m : DM α} (hp : Pres m) {s : Dec} {a : α} {s' : Dec} (h : m s = .ok (a, s')) :
    s'.exprs = s.exprs ∧ s'.kids = s.kids := by unfold Pres at hp; exact hp s a s' h

theorem Pres_pure {α : Type} (a : α) : Pres (pure a : DM α) := by
  unfold Pres; intro s a' s' h; cases h; exact ⟨rfl, rfl⟩
theorem Pres_throw {α : Type} (e : String) : Pres (throw e : DM α) := by
  unfold Pres; intro s a s' h; cases h
theorem Pres_get : Pres (get : DM Dec) := by
  unfold Pres; intro s a s' h; cases h; exact ⟨rfl, rfl⟩
theorem Pres_bind {α β : Type} {m : DM α} {f : α → DM β} (hm : Pres m) (hf : ∀ a, Pres (f a)) :
    Pres (m >>= f) := by
  unfold Pres at *; intro s b s'' h
  obtain ⟨a, s1, h1, h2⟩ := bind_inv h
  obtain ⟨e1, n1⟩ := hm s a s1 h1
  obtain ⟨e2, n2⟩ := hf a s1 b s'' h2
  exact ⟨e2.trans e1, n2.trans n1⟩
theorem Pres_modify (f : Dec → Dec) (hf : ∀ s, (f s).exprs = s.exprs ∧ (f s).kids = s.kids) :
    Pres (modify f : DM Unit) := by
  unfold Pres; intro s a s' h; cases h; exact hf s
theorem Pres_ite {α : Type} {c : Prop} [Decidable c] {m n : DM α} (hm : Pres m) (hn : Pres n) : Pres (if c then m else n) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption
theorem Pres_frozen {α : Type} (m : DM α) : Pres (frozen m) := by
  unfold Pres; intro s a s' h
  unfold frozen at h
  obtain ⟨g, s1, h1, h2⟩ := bind_inv h
  obtain ⟨rfl, rfl⟩ := get_inv h1
  obtain ⟨b, s2, h3, h4⟩ := bind_inv h2
  obtain ⟨u, s3, h5, h6⟩ := bind_inv h4
  obtain ⟨hr, hs⟩ := pure_inv h6
  cases h5
  rw [hs]; exact ⟨rfl, rfl⟩

theorem DecInv.congr {d d' : Dec} (e : d'.exprs = d.exprs) (n : d'.kids = d.kids) (h : DecInv d) : DecInv d' := by
  have hn : d'.snodes = d.snodes := by simp only [Dec.snodes, e, n]
  exact ⟨by rw [e, n]; exact h.sz, fun {i x} hx => by rw [hn] at hx; rw [e]; exact h.node hx⟩

theorem DecInv.push {d : Dec} (h : DecInv d) {e : Expr} {x : SNode} (hb : x.Below d.exprs.size)
    (he : e = x.denote d.exprs) :
    DecInv { d with exprs := d.exprs.push e, kids := d.kids.push (x.pack d.kids.size) } := by
  have hsz := h.sz
  have hb' : x.Below d.snodes.size := by simp only [Dec.snodes, KTab.size]; rw [hsz]; exact hb
  have hk : ({ d with exprs := d.exprs.push e, kids := d.kids.push (x.pack d.kids.size) } : Dec).snodes =
      d.snodes.push (x.denote d.snodes.ex) (x.pack d.snodes.size) := by
    simp only [Dec.snodes, KTab.push, KTab.size, he]
  refine ⟨by simp only [Array.size_push]; rw [hsz], fun {i y} hy => ?_⟩
  rw [hk, KTab.getElem?_push (by simp only [Dec.snodes, KTab.size]; exact hsz.symm) hb'] at hy
  simp only [Array.getElem?_push]
  by_cases hi : i = d.snodes.size
  · rw [ite_eq_left hi] at hy; cases hy
    have hi' : i = d.kids.size := hi
    subst hi'
    refine ⟨?_, ?_⟩
    · rw [hsz]; exact hb
    · simp only [hsz, ite_true]; rw [SStore.denote_push d.exprs e hb (by omega), he]
  · rw [ite_eq_right hi] at hy
    obtain ⟨h1, h2⟩ := h.node hy
    have hlt : i < d.kids.size := KTab.lt_size_of_getElem? hy
    have hi : i ≠ d.kids.size := hi
    refine ⟨h1, ?_⟩
    simp only [show i ≠ d.exprs.size by omega, ite_false, SStore.denote_push d.exprs e h1 (by omega)]; exact h2

macro "pres" : tactic => `(tactic| (repeat' (first | apply Pres_frozen | apply Pres_pure | apply Pres_throw | apply Pres_get | apply Pres_ite | apply Pres_bind | apply Pres_modify | (intro _; exact ⟨rfl, rfl⟩) | intro _)))

theorem record_inv {j : JV} {s s' : Dec} (hI : DecInv s) (h : Rd.record j s = .ok ((), s')) : DecInv s' := by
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
          have p := Pres.run (by pres) h
          exact hI.congr p.1 p.2
        · simp only [hm] at h
          have p := Pres.run (by pres) h
          exact hI.congr p.1 p.2
      · simp only [hie] at h
        obtain ⟨⟨e, x⟩, s1, h1, h2⟩ := bind_inv h
        obtain ⟨hs1, hb, he⟩ := exprOf_spec h1; subst hs1
        simp only at h2
        obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
        obtain ⟨rfl, rfl⟩ := get_inv h3
        split at h4
        · cases h4; exact hI.push hb he
        · obtain ⟨u, s3, h5, h6⟩ := bind_inv h4; cases h5
    · simp only [hil] at h
      obtain ⟨n, s1, h1, h2⟩ := bind_inv h
      have p1 := (Pres_frozen _).run h1
      obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
      obtain ⟨rfl, rfl⟩ := get_inv h3
      split at h4
      · cases h4; exact hI.congr p1.1 p1.2
      · obtain ⟨u, s3, h5, h6⟩ := bind_inv h4; cases h5
  · simp only [hin] at h
    obtain ⟨n, s1, h1, h2⟩ := bind_inv h
    have p1 := (Pres_frozen _).run h1
    obtain ⟨g, s2, h3, h4⟩ := bind_inv h2
    obtain ⟨rfl, rfl⟩ := get_inv h3
    split at h4
    · cases h4; exact hI.congr p1.1 p1.2
    · obtain ⟨u, s3, h5, h6⟩ := bind_inv h4; cases h5

theorem range_congr {r1 r2 : NArr} {n : Nat} {x : SNode} (hb : x.Below n)
    (h : ∀ c, c < n → r1[c]?.getD 0 = r2[c]?.getD 0) : x.range r1 = x.range r2 := by
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.range]
  · rw [h _ hb.1, h _ hb.2]
  · rw [h _ hb.1, h _ hb.2]
  · rw [h _ hb.1, h _ hb.2]
  · rw [h _ hb.1, h _ hb.2.1, h _ hb.2.2]
  · rw [h _ hb]

/-- The ranges of the decoder's records, in order. -/
def rngOf (d : Dec) : NArr :=
  d.kids.foldl (fun r k => r.pushF ((nodeAt (d.exprs[r.size]?.getD default) k r.size).range r)) {}

/-- The source store over the decoder's records: their nodes and expressions, ranges computed once. -/
def U.srcOf (d : Dec) : SStore :=
  { nodes := ⟨d.snodes, #[]⟩, r := (rngOf d).freeze, den := gden (tmOfE d.exprs) }

theorem srcOf_v (d : Dec) : (U.srcOf d).v = ⟨tmOfE d.exprs, d.kids.size⟩ := by
  simp only [U.srcOf, SStore.v, NTab.size, Dec.snodes, KTab.size, Array.size_empty, Nat.add_zero]
  congr 1
  funext i
  exact epsilon_gden _ i
theorem srcOf_nodes (d : Dec) : (U.srcOf d).nodes = ⟨d.snodes, #[]⟩ := rfl

theorem rngOf_spec {d : Dec} (hI : DecInv d) : (rngOf d).size = d.kids.size ∧
    ∀ j x, j < d.kids.size → d.snodes[j]? = some x → (rngOf d)[j]? = some (x.range (rngOf d)) := by
  unfold rngOf
  refine Array.foldl_induction (as := d.kids)
    (motive := fun i (r : NArr) => r.size = i ∧ ∀ j x, j < i → d.snodes[j]? = some x → r[j]? = some (x.range r))
    (init := {}) (f := fun r k => r.pushF ((nodeAt (d.exprs[r.size]?.getD default) k r.size).range r))
    ⟨NArr.size_empty, fun j x hj _ => absurd hj (Nat.not_lt_zero _)⟩ (fun i r ⟨hs, hr⟩ => ?_)
  have hy : d.snodes[i.1]? = some (nodeAt (d.exprs[r.size]?.getD default) d.kids[i] r.size) := by
    rw [KTab.getElem?_def, dite_eq_left (show (i : Nat) < d.snodes.size from i.2)]; simp only [KTab.get, hs]; rfl
  have hbi := (hI.node hy).1
  have hag : ∀ {j} (c : Nat), c < j → j ≤ i.1 → ∀ w : Nat, (r.pushF w)[c]?.getD 0 = r[c]?.getD 0 :=
    fun c hc hj w => by rw [NArr.getElem?_pushF, ite_eq_right (by omega)]
  refine ⟨by simp only [NArr.size_pushF, hs], fun j x hj hx => ?_⟩
  by_cases hji : j = i.1
  · subst hji
    rw [hy] at hx; cases hx
    rw [NArr.getElem?_pushF, ite_eq_left hs.symm,
      range_congr hbi fun c hc => hag (j := i.1) c hc (Nat.le_refl _) _]
  · have hji' : j < i.1 := by omega
    rw [NArr.getElem?_pushF, ite_eq_right (by omega), hr j x hji' hx,
      range_congr (hI.node hx).1 fun c hc => hag c hc (Nat.le_of_lt hji') _]

theorem srcOf_inv {d : Dec} (hI : DecInv d) : (U.srcOf d).Inv := by
  obtain ⟨h1, h2⟩ := rngOf_spec hI
  have hv := srcOf_v d
  have vget : ∀ {i}, i < d.kids.size → (U.srcOf d).v[i]? = some (tmOfE d.exprs i) := fun hi => by
    rw [hv, GTab.getElem?_def, ite_eq_left hi]
  refine ⟨?_, fun {i x} hx => ?_, fun {i e} he => ?_⟩
  · simp only [U.srcOf, NArr.size_freeze, NTab.size, Dec.snodes, KTab.size, Array.size_empty, Nat.add_zero]; exact h1
  · rw [srcOf_nodes, NTab.getElem?_base] at hx
    have hlt := KTab.lt_size_of_getElem? hx
    obtain ⟨hb, hd⟩ := hI.node hx
    refine ⟨hb, ?_, by
      rw [show (U.srcOf d).r = (rngOf d).freeze from rfl, NArr.getElem?_freeze, h2 i x hlt hx]
      exact congrArg some (range_congr hb fun c _ => by rw [NArr.getElem?_freeze]).symm⟩
    rw [vget hlt]
    refine congrArg some ?_
    rw [SStore.denote_congr (v := d.exprs) hb fun c hc => ?_]
    · simp only [tmOfE, hd, Option.getD_some]
    · rw [tmOfE, vget (Nat.lt_trans hc hlt), Option.getD_some]
  · change NTab.cellE ⟨d.snodes, #[]⟩ _ = _ at he
    unfold NTab.cellE at he
    dsimp only at he
    split at he
    · rename_i hi
      have hi' : i < d.kids.size := hi
      rw [vget hi']
      cases ho : d.exprs[i]? with
      | none => simp only [Dec.snodes, ho] at he; cases he
      | some e0 =>
        simp only [Dec.snodes, ho] at he
        split at he
        · cases he
        · cases he; simp only [tmOfE, ho, Option.getD_some]
    · cases he

theorem decodeLine_inv {s s' : Dec} {l : ByteArray} (hI : DecInv s) (h : decodeLineAny s l = .ok s') : DecInv s' := by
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
      exact record_inv (s := { s with line := s.line + 1 }) (DecInv.congr (d := s) rfl rfl hI) hp
    · cases h

theorem decodeLines_inv {ls : List ByteArray} {s : Dec} {s0 : Dec} (hI : DecInv s0)
    (h : ls.foldlM decodeLineAny s0 = .ok s) : DecInv s := by
  induction ls generalizing s0 with
  | nil => simp only [List.foldlM_nil] at h; cases h; exact hI
  | cons l ls ih =>
    simp only [List.foldlM_cons] at h
    cases h1 : decodeLineAny s0 l with
    | error e => rw [h1] at h; cases h
    | ok s1 => rw [h1] at h; exact ih (decodeLine_inv hI h1) h

end Sgcheck
