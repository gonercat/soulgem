module

public import Soulgem.Checker.Infer.Frame
public import Soulgem.Checker.Evaluate.Sure

/-! A set of procedures that is closed under calls, computed by a walk that tests each of them once. -/

@[expose] public section

namespace Soulgem.R

theorem Fn.ctorIdx_inj {f g : Fn} (h : f.ctorIdx = g.ctorIdx) : f = g := by
  have e : ∀ f : Fn, Fn.ofNat f.ctorIdx = f := fun f => by cases f <;> rfl
  rw [← e f, ← e g, h]

def walk (P : Fn → Stmt) (q : Stmt → Bool) : Nat → List Fn → Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | n + 1, f :: todo, seen => cond (seen.testBit f.ctorIdx) (walk P q n todo seen)
      (q (P f) && walk P q n ((P f).calls ++ todo) (seen ||| 1 <<< f.ctorIdx))

theorem walk_spec {P : Fn → Stmt} {q : Stmt → Bool} {n : Nat} {todo : List Fn} {seen : Nat} (h : walk P q n todo seen = true) :
    ∃ S : List Fn, (∀ f ∈ todo, f ∈ S ∨ seen.testBit f.ctorIdx = true) ∧
      ∀ f ∈ S, q (P f) = true ∧ ∀ g ∈ (P f).calls, g ∈ S ∨ seen.testBit g.ctorIdx = true := by
  induction n generalizing todo seen with
  | zero => cases todo with
    | nil => exact ⟨[], nofun, nofun⟩
    | cons => cases h
  | succ n ih => cases todo with
    | nil => exact ⟨[], nofun, nofun⟩
    | cons f todo =>
      rw [walk] at h
      cases e : seen.testBit f.ctorIdx with
      | true =>
        rw [e] at h
        obtain ⟨S, h1, h2⟩ := ih h
        exact ⟨S, fun g hg => (List.mem_cons.mp hg).elim (fun e' => .inr (e' ▸ e)) (h1 g), h2⟩
      | false =>
        rw [e, Bool.cond_false, Bool.and_eq_true] at h
        obtain ⟨S, h1, h2⟩ := ih h.2
        have more {g : Fn} : g ∈ S ∨ (seen ||| 1 <<< f.ctorIdx).testBit g.ctorIdx = true → g ∈ f :: S ∨ seen.testBit g.ctorIdx = true := by
          rintro (h3 | h3)
          · exact .inl (List.mem_cons_of_mem _ h3)
          · rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h3
            exact h3.elim .inr fun h4 => .inl (Fn.ctorIdx_inj h4 ▸ List.mem_cons_self)
        refine ⟨f :: S, fun g hg => (List.mem_cons.mp hg).elim (fun e' => .inl (e' ▸ List.mem_cons_self)) fun hg => more (h1 g (List.mem_append_right _ hg)), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨h.1, fun g hg => more (h1 g (List.mem_append_left _ hg))⟩
        · exact ⟨(h2 g hg).1, fun k hk => more ((h2 g hg).2 k hk)⟩

theorem closed {P : Fn → Stmt} {q : Stmt → Bool} {n : Nat} {start : List Fn} (h : walk P q n start 0 = true) :
    ∃ S : List Fn, (∀ f ∈ start, f ∈ S) ∧ ∀ f ∈ S, q (P f) = true ∧ ∀ g ∈ (P f).calls, g ∈ S := by
  obtain ⟨S, h1, h2⟩ := walk_spec h
  have out {g : Fn} : g ∈ S ∨ (0).testBit g.ctorIdx = true → g ∈ S := by simp
  exact ⟨S, fun f hf => out (h1 f hf), fun f hf => ⟨(h2 f hf).1, fun g hg => out ((h2 f hf).2 g hg)⟩⟩

def Stmt.surely (F : List Stmt) (s : Stmt) : Bool := (match s with
  | store c i e => sureStore c i e
  | seq s t | ite _ s t => s.surely F && t.surely F
  | loop _ s => s.surely F
  | _ => true) || F.contains s

theorem Stmt.surely_eq (F : List Stmt) (s : Stmt) : s.surely F = s.sure F := by
  induction s with
  | seq _ _ h1 h2 | ite _ _ _ h1 h2 => rw [Stmt.surely, Stmt.sure, h1, h2, Bool.or_comm]
  | loop _ _ h => rw [Stmt.surely, Stmt.sure, h, Bool.or_comm]
  | _ => rw [Stmt.surely, Stmt.sure, Bool.or_comm] <;> nofun

end Soulgem.R
