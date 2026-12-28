module

public import Soulgem.Rules.Connect.Fits

/-! The hypotheses for recursive fields, and the minor premises. -/

@[expose] public section

set_option autoImplicit false

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term Laws
open Soulgem (RawLevel Tree RawBlock Table DSkel DForm GroupAt varsAt argsAt)

theorem move_instL {X K p s e : Nat} {t : Term} {L : List Level} : (Block.move X K p s e t).instL L = Block.move X K p s e (t.instL L) := by
  simp only [Block.move, instL_shift]

theorem mapIdx_instL {X K p s e : Nat} {γ : Tele} {L : List Level} :
    (γ.mapIdx fun i A => Block.move X K p s (e + i) (A.instL L)) = (γ.mapIdx fun i A => Block.move X K p s (e + i) A).map (·.instL L) := by
  refine List.ext_getElem? fun i => ?_
  simp [Option.map_map, Function.comp_def, move_instL]

section

variable {S : DSkel} {Φ : Table} {b : RawBlock} {ps' : List Name} {ls : List RawLevel} {rest : List Level}
variable (hl : ls.length = b.params.length) {X K s p g a D : Nat} (hD : D = S.np + X + K + s) (ha : a = S.np + X) (hp : p < K)
include hl hD ha hp

/-- A term of a form, put below the fields. -/
theorem form_term {t : Tree} {G : Term} {e : Nat} (h1 : t.levelsIn b.params) (h2 : tm b.params t = G.shift (ntypes S Φ b g) (p + e))
    (h3 : G.Below (S.np + p + e)) : tm ps' ((t.instL b.params ls).put (S.formVar Φ b D a g p) e) =
      Block.move X K p s e (G.instL (ls.map (lv ps') ++ rest)) := by
  rw [tm_put, tm_instL (rest := rest) hl h1, h2, instL_shift, shift_subst, Block.move]
  simp only [shift_eq_subst (k := e), shift_subst]
  refine Below.congr (k := S.np + p + e) (below_instL.2 (h3)) fun i hi => ?_
  by_cases h4 : i < e
  · simp only [upn_eq, show i < p + e by omega, h4, ite_true]
  · by_cases h5 : i < p + e
    · simp only [upn_eq, h5, h4, ite_true, ite_false, DSkel.formVar, show i - e < p by omega, tm, Term.shift, Nat.not_lt_zero]
      congr 1; omega
    · have h6 : ¬ i + ntypes S Φ b g < e := by omega
      have h7 : ¬ i + ntypes S Φ b g - e < p := by omega
      have h8 : ¬ i + X < e := by omega
      simp only [upn_eq, h5, h6, h7, h8, ite_false, DSkel.formVar, tm_argsAt]
      rw [show (varsAt D 0 S.np).map (tm ps') = vars S.np (D - S.np) by rw [varsAt_vars (by omega)]; congr 1]
      have h9 : i + ntypes S Φ b g - e - p - (S.record Φ b g).types.length - (if g = 0 then 0 else b.types.length) = i - e - p := by
        unfold ntypes; omega
      rw [h9, vars, ← List.map_reverse, List.reverse_reverse, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, Term.shift, Nat.not_lt_zero, ite_false]
      congr 1; omega

variable {c : Tree → Tree → Tree} {d : Term → Term → Term}

theorem hyp_mv (hc : Bind c d) (H : Nat → Nat × Nat → List Tree → Tree → Tree) : ∀ {γ : Tele} {φ : DForm} {e j : Nat} {is : List Term},
    FormFits S Φ b (ntypes S Φ b g) p e φ γ j is → ∃ k ts, (S.classes Φ b)[j]? = some k ∧
      ts.map (tm ps') = (is.map fun t => Block.move X K p s (e + γ.length) (t.instL (ls.map (lv ps') ++ rest))) ∧
      tm ps' (S.hypAt Φ b ls c H D a g p e φ) = (γ.mapIdx fun i A => Block.move X K p s (e + i) (A.instL (ls.map (lv ps') ++ rest))).foldr d
        (tm ps' (H (D + (e + γ.length)) k ts ((Tree.bvar (D + (e + γ.length) - 1 - (a + p))).apps (varsAt (D + (e + γ.length)) D (e + γ.length)))))
  | [], .recur k is', e, j, is, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨k, _, h1, ?_, rfl⟩
    refine List.ext_getElem (by simpa using congrArg List.length h3) fun i h5 h6 => ?_
    simp only [List.length_map] at h5 h6
    have h7 : (is'.map (tm b.params))[i]'(by simpa) = (is.map (·.shift (ntypes S Φ b g) (p + e)))[i]'(by simpa) := by simp only [h3]
    simp only [List.getElem_map] at h7 ⊢
    exact form_term hl hD ha hp (h2 _ (List.getElem_mem _)) h7 (h4 _ (List.getElem_mem _))
  | G :: γ, .pi A φ, e, j, is, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨k, ts, h5, h6, h7⟩ := hyp_mv hc H h4
    have e1 : e + (G :: γ).length = e + 1 + γ.length := by simp only [List.length_cons]; omega
    refine ⟨k, ts, h5, by rw [e1]; exact h6, ?_⟩
    rw [e1, DSkel.hypAt, hc.tm, h7, form_term (rest := rest) hl hD ha hp h1 h2 h3, List.mapIdx_cons]
    simp only [List.foldr, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

end

/-! ### The recursive fields -/

theorem rec_pairs {S : DSkel} {Φ : Table} {b : RawBlock} {m : Nat} : ∀ {φs : List DForm} {fs : List Field} {n : Nat}, φs.length = fs.length →
    (∀ (p : Nat) φ a, φs[p]? = some φ → fs[p]? = some a → FieldFits S Φ b m (n + p) φ a.recur) →
    ∃ l : List (DForm × Nat × Tele × Nat × List Term),
      ((φs.zipIdx n).filter fun x => match x.1 with | .const => false | _ => true) = l.map (fun x => (x.1, x.2.1)) ∧
      ((fs.zipIdx n).filterMap fun (a, p) => a.recur.map (p, ·)) = l.map (·.2) ∧
      ∀ x ∈ l, x.2.1 < n + fs.length ∧ FormFits S Φ b m x.2.1 0 x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  | [], [], n, _, _ => ⟨[], rfl, rfl, nofun⟩
  | φ :: φs, a :: fs, n, hl, h => by
    obtain ⟨l, h1, h2, h3⟩ := rec_pairs (n := n + 1) (Nat.succ.inj hl) fun p φ a hφ ha => by
      rw [show n + 1 + p = n + (p + 1) by omega]; exact h (p + 1) φ a hφ ha
    have h0 := h 0 φ a rfl rfl
    have h3' : ∀ x ∈ l, x.2.1 < n + (a :: fs).length ∧ FormFits S Φ b m x.2.1 0 x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := fun x hx =>
      ⟨by have := (h3 x hx).1; simp only [List.length_cons]; omega, (h3 x hx).2⟩
    rw [List.zipIdx_cons, List.zipIdx_cons]
    cases hr : a.recur with
    | none =>
      rw [hr] at h0
      cases φ with
      | const =>
        refine ⟨l, ?_, ?_, h3'⟩
        · rw [List.filter_cons_of_neg (by simp)]; exact h1
        · rw [List.filterMap_cons_none (by simp [hr])]; exact h2
      | _ => exact h0.elim
    | some x =>
      obtain ⟨γ, j, is⟩ := x
      rw [hr] at h0
      have hφ : FormFits S Φ b m n 0 φ γ j is := by cases φ <;> exact h0
      refine ⟨(φ, n, γ, j, is) :: l, ?_, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by cases φ <;> first | rfl | (cases γ <;> exact hφ.elim)), h1]; rfl
      · rw [List.filterMap_cons_some (b := (n, γ, j, is)) (by simp [hr]), h2]; rfl
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by simp only [List.length_cons]; omega, hφ⟩
        · exact h3' x hx

/-! ### The last arguments -/

theorem tm_argR {ps : List Name} {F : Term} : ∀ {bs : List Term} {r : Tree} {i : Nat} (h : i < bs.length), r.headed → tm ps r = apps F bs.reverse →
    tm ps (r.argR i) = bs[i]
  | a :: bs, r, i, h, hr, e => by
    rw [List.reverse_cons, apps_append] at e
    cases r with
    | app f x =>
      injection e with e1 e2
      cases i with
      | zero => exact e2
      | succ i => exact tm_argR (Nat.lt_of_succ_lt_succ h) hr e1
    | const => cases e
    | _ => cases hr

theorem tm_lastArgs {ps : List Name} {F : Term} {as : List Term} {r : Tree} (hr : r.headed) (h : tm ps r = apps F as) : (r.lastArgs as.length).map (tm ps) = as := by
  refine List.ext_getElem (by simp [Tree.lastArgs]) fun i h1 h2 => ?_
  simp only [Tree.lastArgs, List.getElem_map, List.getElem_range]
  rw [tm_argR (bs := as.reverse) (by simp; omega) hr (by rw [List.reverse_reverse]; exact h), List.getElem_reverse]
  congr 1; omega

end Port
