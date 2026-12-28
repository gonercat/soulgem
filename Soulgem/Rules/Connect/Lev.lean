module

public import Soulgem.Rules.Connect.Built

@[expose] public section

set_option autoImplicit false
namespace Soulgem.Conn
open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

theorem levelsIn_of_scoped {ps : List Name} : ∀ {l : RawLevel}, (lv ps l).Scoped ps.length → l.levelsIn ps
  | .zero, _ => rfl
  | .succ a, h => levelsIn_of_scoped (l := a) h
  | .max a b, h | .imax a b, h => Bool.and_eq_true_iff.mpr ⟨levelsIn_of_scoped h.1, levelsIn_of_scoped h.2⟩
  | .param u, h => by
    have h : ps.idxOf u < ps.length := h
    simpa [RawLevel.levelsIn] using List.idxOf_lt_length_iff.1 h

theorem ctxOK_append {ps : List Name} : ∀ {As Γ : List Tree}, CtxOK E ps.length (ctxOf ps Γ) →
    (∀ (i : Nat) A, As[i]? = some A → IsType E ps.length (ctxOf ps (Γ ++ As.take i)) (tm ps A)) → CtxOK E ps.length (ctxOf ps (Γ ++ As))
  | [], Γ, h, _ => by simpa using h
  | A :: As, Γ, h, h1 => by
    have := ctxOK_append (As := As) (Γ := Γ ++ [A]) (by rw [ctxOf_snoc]; exact h.cons (by simpa using h1 0 A rfl)) fun i B hB => by simpa using h1 (i + 1) B hB
    simpa using this

theorem level_in {Y : Judgements Φ} (H : Delivered Y D c r S F Ms Gs) : S.level.levelsIn r.params = true := by
  obtain ⟨t, _, h, -⟩ := H.facts.record.first
  have h0 : 0 < F.own.length := by
    rw [H.flat.count]; exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h).1 (own_le H)
  obtain ⟨ix, -, h2⟩ := ix_get H h0
  have h3 := H.flatOwn _ (List.mem_of_getElem? h2)
  have key : ∀ {l : List Tree} {t : Tree}, Tree.levelsIn r.params (l.foldr .pi t) = true → t.levelsIn r.params = true := by
    intro l t h
    induction l with
    | nil => exact h
    | cons a l ih => exact ih (Bool.and_eq_true_iff.mp h).2
  exact key h3

end Soulgem.Conn
