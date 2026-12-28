module

public import Soulgem.Theory.Blocks.NestScan
public import Soulgem.Theory.Blocks.Reads

/-! The types of a block as variables; the spelling of levels does not matter here. -/

@[expose] public section

namespace Soulgem

namespace Tree

def Clean (N : Name → Prop) (ps : List Name) : Tree → Prop
  | atom _ _ | bvar _ | lit _ => True
  | sort l => l.levelsIn ps
  | const c us => us.all (·.levelsIn ps) ∧ (N c → us = ps.map .param)
  | app f a => f.Clean N ps ∧ a.Clean N ps
  | lam A b | pi A b => A.Clean N ps ∧ b.Clean N ps
  | letE A v b => A.Clean N ps ∧ v.Clean N ps ∧ b.Clean N ps
  | proj _ _ e => e.Clean N ps

variable {N : Name → Prop} {ps : List Name}

theorem Clean.levelsIn {t : Tree} (h : t.Clean N ps) : t.levelsIn ps := by
  induction t with
  | atom | bvar | lit => rfl
  | sort => exact h
  | const => exact h.1
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Tree.levelsIn, h1 h.1, h2 h.2, Bool.and_self]
  | letE _ _ _ h1 h2 h3 => simp only [Tree.levelsIn, h1 h.1, h2 h.2.1, h3 h.2.2, Bool.and_self]
  | proj _ _ _ h1 => exact h1 h

theorem clean_apps {as : List Tree} : ∀ {f : Tree}, (f.apps as).Clean N ps ↔ f.Clean N ps ∧ ∀ a ∈ as, a.Clean N ps := by
  induction as with
  | nil => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
  | cons a as ih =>
    intro f
    refine (ih (f := .app f a)).trans ?_
    simp only [Clean, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem levelsIn_own (ps : List Name) : (ps.map RawLevel.param).all (·.levelsIn ps) = true := by
  simp [RawLevel.levelsIn]

theorem clean_ownApp (S : Name) (np d : Nat) : (ownApp S ps np d).Clean N ps := by
  refine clean_apps.mpr ⟨⟨levelsIn_own ps, fun _ => rfl⟩, fun a ha => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  trivial

end Tree

end Soulgem
