module

public import Soulgem.Theory.Native.DutyFact
public import Soulgem.Theory.Native.DutySound

/-! The terms of the duties are without loose variables, and speak of the variables of their duty. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

variable {Φ : Table} {B : Blocks Φ} {N M : Nat} {O : Holes}

def Tidy (N : Nat) (t : Tree) : Prop := t.Closed ∧ t.Upto N

theorem Tidy.mono {t : Tree} (h : Tidy N t) (hN : N ≤ M) : Tidy M t :=
  ⟨h.1, fun x hx => Nat.lt_of_lt_of_le (h.2 x hx) hN⟩

theorem Tidy.app {f a : Tree} (h1 : Tidy N f) (h2 : Tidy N a) : Tidy N (.app f a) :=
  ⟨fun j h => h.elim (h1.1 j) (h2.1 j), fun x hx => hx.elim (h1.2 x) (h2.2 x)⟩

theorem Tidy.apps {f : Tree} {as : List Tree} (h1 : Tidy N f) (h2 : ∀ a ∈ as, Tidy N a) : Tidy N (f.apps as) := by
  induction as generalizing f with
  | nil => exact h1
  | cons a as ih =>
    simp only [List.forall_mem_cons] at h2
    exact ih (h1.app h2.1) h2.2

theorem Tidy.of_closed {t : Tree} (h : t.Closed) (ha : t.atoms = ∅) : Tidy N t :=
  ⟨h, fun x hx => by simp [ha] at hx⟩

theorem Tidy.const {c ls} : Tidy N (.const c ls) := .of_closed (fun _ h => h) rfl

theorem Tidy.sort {l} : Tidy N (.sort l) := .of_closed (fun _ h => h) rfl

theorem Tidy.neat {Ts : List Tree} {t : Tree} (h : t.neat Ts 0 = true) (hN : Ts.length ≤ N) : Tidy N t :=
  Tidy.mono (Tree.neat.ok h) hN

theorem reads_sub {s : Nat × Tree → Tree} (hs : ∀ x, (s x).Closed) (t : Tree) : ∀ j, (t.sub s).reads j → t.reads j := by
  induction t with
  | atom k A => exact fun j h => absurd h (hs _ j)
  | bvar | sort | const | lit => exact fun _ h => h
  | app f a hf ha => exact fun j h => h.imp (hf j) (ha j)
  | lam A b hA hb | pi A b hA hb => exact fun j h => h.imp (hA j) (hb _)
  | letE A v b hA hv hb => exact fun j h => h.imp (hA j) (.imp (hv j) (hb _))
  | proj _ _ e he => exact he

theorem num_tidy (n : Nat) : Tidy N (num n) := by
  refine .of_closed ?_ ?_ <;> induction n <;> simp_all [Closed, reads, Tree.atoms]

variable {G : Fn → Tree} {T : Nat → Tree}

theorem tree_tidy {hs : List (RT × RT)} (h3 : 3 ≤ N) (hT : ∀ i, 3 ≤ i → i < N → Tidy N (T i)) (hc : ∀ i, (T i).Closed) :
    ∀ {t : RT}, t.wf hs = true → (∀ j ∈ t.fns, Tidy (3 + j.hyps) (G j)) →
      (∀ j ∈ t.fns, 1 ≤ j.hyps → 3 + hs.length ≤ N) → Tidy N (t.tree G T)
  | .var i, h, _, _ => by
    simp only [RT.wf, decide_eq_true_eq] at h
    refine ⟨closed_atom _ _, ?_⟩
    rintro x (rfl | hx)
    · exact Nat.lt_of_lt_of_le h h3
    · exact hx.elim
  | .num n, _, _, _ => num_tidy n
  | .zero, _, _, _ => .const
  | .succ t, h, hG, hN => .app .const (tree_tidy (t := t) h3 hT hc h hG hN)
  | .call j a b c p q, h, hG, hN => by
    simp only [RT.wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hc'⟩, h1⟩, h2⟩ := h
    simp only [RT.fns, List.forall_mem_cons, List.mem_append] at hG hN
    have ea := tree_tidy h3 hT hc ha (fun j hj => hG.2 j (.inl (.inl hj))) fun j hj => hN.2 j (.inl (.inl hj))
    have eb := tree_tidy h3 hT hc hb (fun j hj => hG.2 j (.inl (.inr hj))) fun j hj => hN.2 j (.inl (.inr hj))
    have ec := tree_tidy h3 hT hc hc' (fun j hj => hG.2 j (.inr hj)) fun j hj => hN.2 j (.inr hj)
    have atom {p : Nat} (h4 : 3 ≤ p) (h5 : p < N) : Tidy N (.atom p (T p)) :=
      ⟨closed_atom _ _, by rintro x (rfl | hx); exacts [h5, (hT p h4 h5).2 x hx]⟩
    refine ⟨fun k hk => hG.1.1 k (reads_sub (fun ⟨i, A⟩ => ?_) _ k hk), fun y hy => ?_⟩
    · match i with
      | 0 => exact ea.1
      | 1 => exact eb.1
      | 2 => exact ec.1
      | 3 => exact closed_atom _ _
      | 4 => exact closed_atom _ _
      | i + 5 => exact fun _ h => h
    · obtain ⟨⟨i, A⟩, hx, hy⟩ := atoms_sub hy
      have hi := hG.1.2 _ hx
      match i with
      | 0 => exact ea.2 y hy
      | 1 => exact eb.2 y hy
      | 2 => exact ec.2 y hy
      | 3 =>
        have h6 : 1 ≤ j.hyps := by simp only at hi; omega
        simp only [h6, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        have := (List.getElem?_eq_some_iff.mp h1.2).1
        have := hN.1 h6
        exact (atom h1.1 (by omega)).2 y hy
      | 4 =>
        have h6 : 2 ≤ j.hyps := by simp only at hi; omega
        simp only [h6, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h2
        have := (List.getElem?_eq_some_iff.mp h2.2).1
        have := hN.1 (by omega)
        exact (atom h2.1 (by omega)).2 y hy
      | i + 5 => exact hy.elim

theorem Fn.rows_types (j : Fn) : ∀ r ∈ j.rows, ∀ h ∈ r.hs, (h.1.wf r.hs = true ∧ h.2.wf r.hs = true) ∧
    ∀ k ∈ h.1.fns ++ h.2.fns, k.hyps = 0 := by
  cases j
  case bitGo o => cases o <;> decide
  case bit o => cases o <;> decide
  all_goals decide

theorem lt_tidy {a b : Tree} (h1 : Tidy N a) (h2 : Tidy N b) : Tidy N (lt a b) :=
  .app (.app .const (.app .const h1)) h2

theorem nat_tidy : Tidy N nat := .const

theorem row_tidy {j : Fn} {r : NRow} (hr : r ∈ j.rows)
    (hG : ∀ t ∈ r.lhs :: r.terms, ∀ k ∈ t.fns, Tidy (3 + k.hyps) (G k)) :
    Tele (r.types G) ∧ Tidy (r.types G).length (r.tree G r.lhs) ∧ Tidy (r.types G).length (r.tree G r.rhs) := by
  have hwf := (j.rows_wf r hr).2
  simp only [NRow.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  have hl : (r.types G).length = 3 + r.hs.length := by simp [NRow.types]; omega
  have ty : ∀ i (hi : i < (r.types G).length), Tidy 3 (r.types G)[i] ∧ (i < 3 → Tidy 0 (r.types G)[i]) := by
    intro i hi
    match i with
    | 0 | 1 | 2 => exact ⟨nat_tidy, fun _ => nat_tidy⟩
    | i + 3 =>
      refine ⟨?_, fun h => absurd h (by omega)⟩
      have hi' : i < r.hs.length := by omega
      have e : (r.types G)[i + 3] = lt (r.hs[i].1.tree G fun _ => .sort .zero) (r.hs[i].2.tree G fun _ => .sort .zero) := by
        simp [NRow.types]
      rw [e]
      have hm : r.hs[i] ∈ r.hs := List.getElem_mem hi'
      obtain ⟨⟨w1, w2⟩, h0⟩ := j.rows_types r hr _ hm
      have mem {t} (ht : t = r.hs[i].1 ∨ t = r.hs[i].2) : t ∈ r.lhs :: r.terms := by
        refine .tail _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)))
        simpa using ht
      exact lt_tidy
        (tree_tidy le_rfl (fun _ _ _ => .sort) (fun _ _ h => h) w1 (hG _ (mem (.inl rfl))) fun k hk h => by
          have := h0 k (List.mem_append_left _ hk); omega)
        (tree_tidy le_rfl (fun _ _ _ => .sort) (fun _ _ h => h) w2 (hG _ (mem (.inr rfl))) fun k hk h => by
          have := h0 k (List.mem_append_right _ hk); omega)
  have T (i : Nat) (hi : i < (r.types G).length) : Tidy 3 ((r.types G).getD i (.sort .zero)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact (ty i hi).1
  have c (i : Nat) : ((r.types G).getD i (.sort .zero)).Closed := by
    by_cases hi : i < (r.types G).length
    · exact (T i hi).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact fun _ h => h
  have side {t : RT} (hw : t.wf r.hs = true) (ht : t ∈ r.lhs :: r.terms) :
      Tidy (r.types G).length (r.tree G t) :=
    tree_tidy (by omega) (fun i _ h2 => (T i h2).mono (by omega)) c hw (hG t ht) fun _ _ _ => by omega
  refine ⟨fun i hi => ?_, side hwf.1.2 (.head _), ?_⟩
  · by_cases h : i < 3
    · exact ((ty i hi).2 h).mono (Nat.zero_le i)
    · exact (ty i hi).1.mono (by omega)
  · have : r.rhs ∈ r.terms := by simp [NRow.terms]
    exact side (hwf.2 _ this) (.tail _ this)

theorem term_tidy (hO : O.Ok) (j : Fn) : Tidy (3 + j.hyps) (term O j) := by
  have fix (j : Fn) {ls} : Tidy 4 ((Tree.const `WellFounded.Nat.fix.go ls).apps (O.args j ++
        [z, (Tree.const `PSigma.mk [.succ .zero, .succ .zero]).apps [nat, .lam nat nat, x, y],
          .atom 3 (lt x z)])) := by
    refine .apps .const fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact .of_closed (hO.args j a ha).2 (hO.args j a ha).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;>
        exact .neat (Ts := [nat, nat, nat, lt x z]) (by simp [Tree.neat, Tree.apps]) le_rfl
  cases j with
  | gcdGo | bitGo o => exact fix _
  | divGo | modGo => exact .neat (Ts := [nat, nat, nat, lt x z, lt zero (succ y)]) (by simp [term, Tree.neat, Tree.apps]) le_rfl
  | _ => exact .neat (Ts := [nat, nat, nat]) (by simp [term, Tree.neat]) le_rfl

theorem list_tidy {A : Tree} (hA : Tidy N A) : ∀ {l : List Tree}, (∀ a ∈ l, Tidy N a) → Tidy N (Tree.list A l)
  | [], _ => .app .const hA
  | a :: l, h => by
    simp only [List.forall_mem_cons] at h
    exact .app (.app (.app .const hA) h.1) (list_tidy hA h.2)

theorem charRows_ok : ∀ r ∈ charRows, ∀ t ∈ r.bytes, t.wf [] = true ∧
    ∀ j ∈ t.fns, j.hyps = 0 ∧ (j = .add ∨ j = .div ∨ j = .mod) := by decide

theorem duty_neat (hO : O.Ok) {once : Bool} : ∀ d ∈ duties O once, d.Neat := by
  intro d hd
  simp only [duties, List.mem_append] at hd
  rcases hd with (((((((((hd | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd)
  · simp only [baseDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right]
  · obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hd
    simp only [rowDuties, List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨r, hr, rfl⟩
    · trivial
    · exact row_tidy hr fun _ _ k _ => term_tidy hO k
  · simp only [testDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right]
  · simp only [testDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right]
  · simp only [byteDuties, listDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl) | rfl | rfl | rfl | rfl <;> simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right]
  · simp only [sizeDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right, consBytes]
  · simp only [getDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right, consBytes]
  · cases once
    · simp only [arrayDuties, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right]
    · simp only [arrayDuties, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      simp [Duty.Neat, neatTele, Tree.neat]
  · simp only [strDuties, listDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Duty.Neat, neatTele, Tree.neat, Nat.forall_lt_succ_right]
  · simp only [charDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hd
    rcases hd with (rfl | rfl) | ⟨r, hr, rfl⟩
    · trivial
    · simp [Duty.Neat, neatTele, Tree.neat]
    · refine ⟨fun i hi => ?_, Tidy.neat (Ts := [nat, nat, nat]) (by simp [Tree.neat]) le_rfl, ?_⟩
      · match i, hi with
        | 0, _ | 1, _ | 2, _ => exact nat_tidy
      · refine list_tidy .const fun a ha => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        obtain ⟨h1, h2⟩ := charRows_ok r hr t ht
        refine .app .const (tree_tidy (hs := []) le_rfl (fun _ _ _ => .sort) (fun _ _ h => h) h1 (fun j _ => term_tidy hO j)
          fun j hj h => by have := (h2 j hj).1; omega)

theorem certs_of_found (hO : O.Ok) {once : Bool} (H : ∀ d ∈ duties O once, d.Found B) : Certs B :=
  ⟨O, once, hO, fun d hd => (H d hd).holds fun _ => duty_neat hO d hd⟩

end Soulgem
