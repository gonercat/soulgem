module

public import Soulgem.Rules.FileOf
public import Soulgem.Rules.Connect.Trans

/-! The two readings of a closed stored term are one. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term
open Soulgem.Rules
open Port (tm lv)

theorem named_tm {ps : List Name} {n : Nat} {v : Nat × Tree → Term} : ∀ {t : Tree} {d : Nat}, t.atoms = ∅ → Inj.Below d (tm ps t) →
    tr n (fun u => .param (ps.idxOf u)) v d t = tm ps t := by
  have lev_lv : ∀ l : RawLevel, lev (fun u => .param (ps.idxOf u)) l = lv ps l := fun l => by
    induction l with
    | zero | param => rfl
    | succ a h => simp only [lev, lv, h]
    | max a b h h' | imax a b h h' => simp only [lev, lv, h, h']
  intro t
  induction t with
  | atom k A => intro d h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar i => intro d _ h; exact ite_eq_left h
  | sort l => intro d _ _; exact congrArg Term.sort (lev_lv l)
  | const c ls => intro d _ _; exact congrArg (Term.const c) (List.map_congr_left fun l _ => lev_lv l)
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 =>
    intro d ha h
    have ha := Set.union_empty_iff.1 ha
    simp only [tr, tm, h1 ha.1 h.1, h2 ha.2 h.2]
  | letE a b c h1 h2 h3 =>
    intro d ha h
    have ha := Set.union_empty_iff.1 ha; have ha' := Set.union_empty_iff.1 ha.1
    simp only [tr, tm, h1 ha'.1 h.1, h2 ha'.2 h.2.1, h3 ha.2 h.2.2]
  | proj S i e h1 => intro d ha h; simp only [tr, tm, h1 (d := d) ha h]
  | lit => intro d _ _; rfl

/-- The other way round: the reading of an open variable has a level out of range. -/
theorem below_tm {ps : List Name} {n : Nat} {v : Nat × Tree → Term} {lw : Name → Level} : ∀ {t : Tree} {d : Nat}, t.atoms = ∅ → Term.LScoped n (tr n lw v d t) → Inj.Below d (tm ps t) := by
  intro t
  induction t with
  | atom k A => intro d h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar i =>
    intro d _ h
    simp only [tr] at h
    split at h
    · assumption
    · exact absurd (show n < n from h) (Nat.lt_irrefl n)
  | sort l => intro d _ _; trivial
  | const c ls => intro d _ _; trivial
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 =>
    intro d ha h
    have ha := Set.union_empty_iff.1 ha
    exact ⟨h1 ha.1 h.1, h2 ha.2 h.2⟩
  | letE a b c h1 h2 h3 =>
    intro d ha h
    have ha := Set.union_empty_iff.1 ha; have ha' := Set.union_empty_iff.1 ha.1
    exact ⟨h1 ha'.1 h.1, h2 ha'.2 h.2.1, h3 ha.2 h.2.2⟩
  | proj S i e h1 => intro d ha h; exact h1 (d := d) ha h.2
  | lit => intro d _ _; trivial

theorem named_eq {ps : List Name} {t : Tree} (ha : t.atoms = ∅) (h : Term.LScoped ps.length (named ps t)) : named ps t = tm ps t := named_tm ha (below_tm ha h)

end Soulgem.Conn
