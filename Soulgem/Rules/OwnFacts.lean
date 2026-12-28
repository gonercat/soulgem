module

public import Soulgem.Rules.OwnLaws
public import Soulgem.Rules.Steps
public import Soulgem.Judge.Facts

/-! What the declarations of a file give the program, over the rules within a budget. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx)
open Inj Judge.Lawful
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

instance {Φ : Table} {H : Heights} : (own Φ H).Lawful := own_lawful

/-! ### Literals -/

section
variable {Φ : Table} {B : Judge Φ}

/-- Equal in each world where one of them is typed. -/
def Same (B : Judge Φ) (t u : Tree) : Prop := ∀ w : World B, w.IsTyped t ∨ w.IsTyped u → w.DefEq t u

variable [B.Lawful] {f g a b c : Tree}

theorem Same.refl (t : Tree) : Same B t t := fun _ h => Judge.Lawful.refl (h.elim id id)

theorem Same.trans (h : Same B a b) (h' : Same B b c) : Same B a c := fun w t => by
  rcases t with t | t
  · have e := h w (.inl t); exact Judge.Lawful.trans e (h' w (.inl (left (symm e))))
  · have e := h' w (.inr t); exact Judge.Lawful.trans (h w (.inr (left e))) e

theorem Same.app (h : Same B f g) (h' : Same B a b) : Same B (.app f a) (.app g b) := fun w t => by
  rcases t with t | t
  · exact app_eq t (h w (.inl (.inl (app_parts t).1))) (h' w (.inl (.inl (app_parts t).2)))
  · exact symm (app_eq t (symm (h w (.inr (.inl (app_parts t).1)))) (symm (h' w (.inr (.inl (app_parts t).2)))))
end

section
variable {Φ : Table} {H : Heights}

/-- One step of the expansion of a literal in the rules. -/
theorem lit_step {l : Literal} {t : Tree} (h : ∀ n lv v d, tr n lv v d t = l.term.expand) : Same (own Φ H) (.lit l) t := fun w ht => by
  have R := w.at_.ready
  show ∃ T, J _ _ _ (.lit l.term) (tr _ _ _ 0 t) T
  rw [h]
  rcases ht with ht | ht <;> obtain ⟨T, ht⟩ := of_typed R w.at_.ctx ht
  · have ht : J _ _ _ (.lit l.term) (.lit l.term) T := ht
    cases ht.gen R w.at_.ctx with | lit _ h1 => exact ⟨_, .lit h1⟩
  · have ht : J _ _ _ (tr _ _ _ 0 t) (tr _ _ _ 0 t) T := ht
    rw [h] at ht; exact ⟨_, .lit ht⟩

theorem same_nat : ∀ n : Nat, Same (own Φ H) (.lit (.nat n)) (natTree n)
  | 0 => lit_step fun _ _ _ _ => rfl
  | n + 1 => .trans (lit_step (t := .app (.const `Nat.succ []) (.lit (.nat n))) fun _ _ _ _ => rfl) (.app (.refl _) (same_nat n))

theorem same_list {α : Type} (A : Tree) {f g : α → Tree} (h : ∀ b, Same (own Φ H) (f b) (g b)) : ∀ bs : List α, Same (own Φ H) (Tree.list A (bs.map f)) (Tree.list A (bs.map g))
  | [] => .refl _
  | b :: bs => .app (.app (.refl _) (h b)) (same_list A h bs)

theorem tr_list {α : Type} {n : Nat} {lv : Lean.Name → Level} {v : Nat × Tree → Term} {d : Nat} {T c : Lean.Name} {k : α → Nat} : ∀ l : List α,
    tr n lv v d (Tree.list (.const T []) (l.map fun a => .app (.const c []) (.lit (.nat (k a))))) =
      LeanRules.Literal.list (.const T []) (l.map fun a => .app (.const c []) (.lit (.nat (k a))))
  | [] => rfl
  | _ :: l => congrArg (Term.app _) (tr_list l)

theorem same_bytes (bs : List UInt8) : Same (own Φ H) (.lit (.bytes bs)) (Tree.bytesTree bs) :=
  .trans (b := Tree.mkBytes (Tree.list Tree.u8 (bs.map fun b => .app (.const `UInt8.ofNat []) (.lit (.nat b.toNat)))))
    (lit_step fun _ _ _ _ => congrArg (fun t => Term.app (.const `ByteArray.mk []) (.app (.app (.const `Array.mk [.zero]) (.const `UInt8 [])) t)) (tr_list bs))
    (.app (.refl _) (.app (.refl _) (same_list _ (fun _ => .app (.refl _) (same_nat _)) bs)))

theorem same_str (s : String) : Same (own Φ H) (.lit (.str s)) (Tree.strTree s.toList) :=
  .trans (b := .app (.const `String.ofList []) (Tree.list Tree.char (s.toList.map fun c => .app (.const `Char.ofNat []) (.lit (.nat c.toNat)))))
    (lit_step fun _ _ _ _ => congrArg (Term.app _) (tr_list s.toList))
    (.app (.refl _) (same_list _ (fun _ => .app (.refl _) (same_nat _)) s.toList))

theorem own_lit : LitExpand (own Φ H)
  | w, .nat n, h => same_nat n w h
  | w, .bytes bs, h => same_bytes bs w h
  | w, .str s, h => same_str s w h
end

end Soulgem.Rules
