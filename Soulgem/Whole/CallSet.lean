module

public import Soulgem.Checker.Evaluate.Names
public import Soulgem.Checker.Infer.Frame
public import Soulgem.Checker.Evaluate.Sure

/-! A set of procedures that is closed under calls, computed by a walk that tests each of them once. -/

@[expose] public section

namespace Soulgem.R

def walk (P : Fn → Stmt) (q : Stmt → Bool) : Nat → List Fn → Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | n + 1, f :: todo, seen => cond (seen.testBit f.no) (walk P q n todo seen)
      (q (P f) && walk P q n ((P f).calls ++ todo) (seen ||| 1 <<< f.no))

theorem walk_spec {P : Fn → Stmt} {q : Stmt → Bool} {n : Nat} {todo : List Fn} {seen : Nat} (h : walk P q n todo seen = true) :
    ∃ S : List Fn, (∀ f ∈ todo, f ∈ S ∨ seen.testBit f.no = true) ∧
      ∀ f ∈ S, q (P f) = true ∧ ∀ g ∈ (P f).calls, g ∈ S ∨ seen.testBit g.no = true := by
  induction n generalizing todo seen with
  | zero => cases todo with
    | nil => exact ⟨[], nofun, nofun⟩
    | cons => cases h
  | succ n ih => cases todo with
    | nil => exact ⟨[], nofun, nofun⟩
    | cons f todo =>
      rw [walk] at h
      cases e : seen.testBit f.no with
      | true =>
        rw [e] at h
        obtain ⟨S, h1, h2⟩ := ih h
        exact ⟨S, fun g hg => (List.mem_cons.mp hg).elim (fun e' => .inr (e' ▸ e)) (h1 g), h2⟩
      | false =>
        rw [e, Bool.cond_false, Bool.and_eq_true] at h
        obtain ⟨S, h1, h2⟩ := ih h.2
        have more {g : Fn} : g ∈ S ∨ (seen ||| 1 <<< f.no).testBit g.no = true → g ∈ f :: S ∨ seen.testBit g.no = true := by
          rintro (h3 | h3)
          · exact .inl (List.mem_cons_of_mem _ h3)
          · rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h3
            exact h3.elim .inr fun h4 => .inl (Fn.no_inj h4 ▸ List.mem_cons_self)
        refine ⟨f :: S, fun g hg => (List.mem_cons.mp hg).elim (fun e' => .inl (e' ▸ List.mem_cons_self)) fun hg => more (h1 g (List.mem_append_right _ hg)), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨h.1, fun g hg => more (h1 g (List.mem_append_left _ hg))⟩
        · exact ⟨(h2 g hg).1, fun k hk => more ((h2 g hg).2 k hk)⟩

theorem closed {P : Fn → Stmt} {q : Stmt → Bool} {n : Nat} {start : List Fn} (h : walk P q n start 0 = true) :
    ∃ S : List Fn, (∀ f ∈ start, f ∈ S) ∧ ∀ f ∈ S, q (P f) = true ∧ ∀ g ∈ (P f).calls, g ∈ S := by
  obtain ⟨S, h1, h2⟩ := walk_spec h
  have out {g : Fn} : g ∈ S ∨ (0).testBit g.no = true → g ∈ S := by simp
  exact ⟨S, fun f hf => out (h1 f hf), fun f hf => ⟨(h2 f hf).1, fun g hg => out ((h2 f hf).2 g hg)⟩⟩

end Soulgem.R
