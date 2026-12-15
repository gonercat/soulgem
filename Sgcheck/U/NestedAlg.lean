import Sgcheck.U.NestedRestore
import Soulgem.Model.NestedScope
import Soulgem.Model.NestedShift
import Sgcheck.U.GluedCtor

/-! # Restoration commutes with placement

A nested rule's field binders are the translated fields restored at their depth in the rule's telescope
(`restoreBody` at depth `pre + a`), while the user constructor's field types are restored at depth `np + a` and placed
past the shared binders. The two agree when every auxiliary key is closed over the parameters and the placement fixes
the parameters (`restore_remap`). -/

namespace Soulgem.Nested
open Lean4Lean Soulgem Soulgem.Spec

/-- Placing a key closed over the parameters at depth `F + k`, then renaming past `k` binders, is placing it at depth
`F' + k`, when the renaming carries the parameters from depth `F` to depth `F'`. -/
theorem remap_place_key {n F F' k : Nat} (hF : n ≤ F) (hF' : n ≤ F') (g : Nat → Nat)
    (hg : ∀ i < n, g (F - n + i) = F' - n + i) :
    ∀ (key : VExpr) (j : Nat), key.ClosedN (n + j) →
      remap g (remap (fun i => (F + k) - 1 - id (n - 1 - i)) key j) (k + j) =
        remap (fun i => (F' + k) - 1 - id (n - 1 - i)) key j
  | .bvar i, j, hc => by
    simp only [VExpr.ClosedN] at hc
    by_cases hi : i < j
    · simp [remap, hi, show i < k + j by omega]
    · have h1 : (F + k) - 1 - (n - 1 - (i - j)) = F - n + (i - j) + k := by omega
      have h2 : (F' + k) - 1 - (n - 1 - (i - j)) = F' - n + (i - j) + k := by omega
      simp only [remap, hi, if_false, id, h1, h2]
      rw [if_neg (by omega), show F - n + (i - j) + k + j - (k + j) = F - n + (i - j) by omega, hg _ (by omega)]
      congr 1; omega
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, j, hc => by
    simp only [VExpr.ClosedN] at hc
    simp only [remap, remap_place_key (k := k) hF hF' g hg f j hc.1, remap_place_key (k := k) hF hF' g hg a j hc.2]
  | .lam A B, j, hc => by
    simp only [VExpr.ClosedN] at hc
    have := remap_place_key (k := k) hF hF' g hg B (j + 1) (by rw [← Nat.add_assoc] at *; exact hc.2)
    simp only [remap, remap_place_key hF hF' g hg A j hc.1]
    rw [show k + (j + 1) = k + j + 1 by omega] at this
    rw [this]
  | .forallE A B, j, hc => by
    simp only [VExpr.ClosedN] at hc
    have := remap_place_key (k := k) hF hF' g hg B (j + 1) (by rw [← Nat.add_assoc] at *; exact hc.2)
    simp only [remap, remap_place_key hF hF' g hg A j hc.1]
    rw [show k + (j + 1) = k + j + 1 by omega] at this
    rw [this]

section Commute
variable {tr : Translated} {ar : List (Name × Name)} {n : Nat}

/-- The part of `restoreNode` after the recursor-name test: the node's head is the constant `c` applied to `args`. -/
def tailNode (tr : Translated) (n d : Nat) (c : Name) (args : List VExpr) : Option VExpr := do
  if let some a := tr.aux.find? (·.name == c) then return appN (place n id d a.key) (args.drop n)
  let a ← tr.auxOfCtor? c
  let (I, Ds) := headArgs (place n id d a.key)
  let .const Ic Ils := I | none
  return appN (.const (c.replacePrefix a.name Ic) Ils) (Ds ++ args.drop n)

theorem restoreNode_const (c : Name) (ls : List VLevel) (d : Nat) :
    tr.restoreNode ar n d (.const c ls) = match ar.find? (·.1 == c) with
      | some (_, r) => some (.const r ls)
      | none => tailNode tr n d c [] := by
  unfold Translated.restoreNode tailNode
  cases hf : ar.find? (·.1 == c) with
  | none => simp only [hf, headArgs]; rfl
  | some p => obtain ⟨_, r⟩ := p; simp [hf]

theorem restoreNode_app (f x : VExpr) (d : Nat) :
    tr.restoreNode ar n d (.app f x) = match headArgs (.app f x) with
      | (.const c _, args) => tailNode tr n d c args
      | _ => none := by
  unfold Translated.restoreNode tailNode
  rcases hh : headArgs (.app f x) with ⟨h, args⟩
  cases h <;> simp only [hh] <;> rfl

theorem restoreNode_nonconst (t : VExpr) (hc : ∀ c ls, t ≠ .const c ls) (hl : ∀ f x, t ≠ .app f x) (d : Nat) :
    tr.restoreNode ar n d t = none := by
  cases t <;> first | exact absurd rfl (hc _ _) | exact absurd rfl (hl _ _) | (unfold Translated.restoreNode; simp [headArgs])


theorem tailNode_remap {g : Nat → Nat} {k D D' : Nat}
    (hkey : ∀ a ∈ tr.aux, remap g (place n id D a.key) k = place n id D' a.key) (c : Name) (args : List VExpr) :
    tailNode tr n D' c (args.map (remap g · k)) = (tailNode tr n D c args).map (remap g · k) := by
  unfold tailNode
  cases hf : tr.aux.find? (·.name == c) with
  | some a =>
    have ha := List.mem_of_find?_eq_some hf
    simp [hf, remap_appN, hkey a ha, List.map_drop]
  | none =>
    cases hct : tr.auxOfCtor? c with
    | none => rfl
    | some a =>
      have ha : a ∈ tr.aux := by
        unfold Translated.auxOfCtor? at hct; exact List.mem_of_find?_eq_some hct
      have hk := headArgs_remap g k (place n id D a.key)
      rw [hkey a ha] at hk
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [hk]
      rcases hh : headArgs (place n id D a.key) with ⟨h, Ds⟩
      cases h with
      | const Ic Ils => simp [remap, remap_appN, List.map_drop]
      | bvar i => obtain ⟨j, hj⟩ := Soulgem.Spec.remap_bvar g i k; simp [hj]
      | sort => simp [remap]
      | lam => simp [remap]
      | forallE => simp [remap]
      | app f x => exact absurd hh (fun h' => headArgs_not_app _ _ _ (by rw [h']))

theorem restoreNode_remap {g : Nat → Nat} {k D D' : Nat}
    (hkey : ∀ a ∈ tr.aux, remap g (place n id D a.key) k = place n id D' a.key) (t : VExpr) :
    tr.restoreNode ar n D' (remap g t k) = (tr.restoreNode ar n D t).map (remap g · k) := by
  cases t with
  | const c ls =>
    simp only [remap, restoreNode_const]
    cases hf : ar.find? (·.1 == c) with
    | some p => obtain ⟨_, r⟩ := p; simp [remap]
    | none =>
      simp only []
      have := tailNode_remap (tr := tr) (n := n) hkey c []
      simpa using this
  | app f x =>
    have hh := headArgs_remap g k (.app f x)
    rw [show remap g (.app f x) k = .app (remap g f k) (remap g x k) from rfl, restoreNode_app,
      restoreNode_app]
    rw [show VExpr.app (remap g f k) (remap g x k) = remap g (.app f x) k from rfl, hh]
    rcases hh' : headArgs (.app f x) with ⟨h, args⟩
    cases h with
    | const c ls => simpa [remap] using tailNode_remap (tr := tr) (n := n) hkey c args
    | bvar i => obtain ⟨j, hj⟩ := Soulgem.Spec.remap_bvar g i k; simp [hj]
    | sort => simp [remap]
    | lam => simp [remap]
    | forallE => simp [remap]
    | app f x => exact absurd hh' (fun h' => headArgs_not_app _ _ _ (by rw [h']))
  | bvar i =>
    obtain ⟨j, hj⟩ := Soulgem.Spec.remap_bvar g i k
    rw [hj, restoreNode_nonconst _ (fun _ _ => by simp) (fun _ _ => by simp),
      restoreNode_nonconst _ (fun _ _ => by simp) (fun _ _ => by simp)]
    rfl
  | sort => simp [remap, restoreNode_nonconst]
  | lam => simp [remap, restoreNode_nonconst]
  | forallE => simp [remap, restoreNode_nonconst]


/-- Restoration commutes with renaming that carries the parameters from depth `F` to depth `F'`: restoring a renamed
term at the new depth is renaming the restored term. Every auxiliary key is closed over the parameters. -/
theorem restore_remap (hkc : ∀ a ∈ tr.aux, a.key.ClosedN n) {F F' : Nat} (hF : n ≤ F) (hF' : n ≤ F')
    (g : Nat → Nat) (hg : ∀ i < n, g (F - n + i) = F' - n + i) :
    ∀ (e : VExpr) (k : Nat),
      tr.restoreBody ar n (remap g e k) (F' + k) = remap g (tr.restoreBody ar n e (F + k)) k
  | e, k => by
    have hkey : ∀ a ∈ tr.aux, remap g (place n id (F + k) a.key) k = place n id (F' + k) a.key := fun a ha => by
      unfold place
      simpa using remap_place_key (k := k) hF hF' g hg a.key 0 (by simpa using hkc a ha)
    have hnode := restoreNode_remap (tr := tr) (ar := ar) (g := g) (D := F + k) (D' := F' + k) hkey e
    cases hn : tr.restoreNode ar n (F + k) e with
    | some r =>
      rw [hn] at hnode
      rw [Soulgem.restoreBody_some tr ar n _ hn, Soulgem.restoreBody_some tr ar n _ hnode]
    | none =>
      rw [hn] at hnode
      cases e with
      | app f x =>
        rw [show remap g (.app f x) k = .app (remap g f k) (remap g x k) from rfl] at hnode ⊢
        rw [Soulgem.restoreBody_app tr ar n _ hn, Soulgem.restoreBody_app tr ar n _ hnode]
        simp only [remap, restore_remap hkc hF hF' g hg f k, restore_remap hkc hF hF' g hg x k]
      | lam A B =>
        rw [Soulgem.restoreBody_lam, show remap g (.lam A B) k = .lam (remap g A k) (remap g B (k + 1)) from rfl,
          Soulgem.restoreBody_lam, restore_remap hkc hF hF' g hg A k]
        have := restore_remap hkc hF hF' g hg B (k + 1)
        rw [show F + (k + 1) = F + k + 1 by omega, show F' + (k + 1) = F' + k + 1 by omega] at this
        rw [this]; rfl
      | forallE A B =>
        rw [Soulgem.restoreBody_forallE,
          show remap g (.forallE A B) k = .forallE (remap g A k) (remap g B (k + 1)) from rfl,
          Soulgem.restoreBody_forallE, restore_remap hkc hF hF' g hg A k]
        have := restore_remap hkc hF hF' g hg B (k + 1)
        rw [show F + (k + 1) = F + k + 1 by omega, show F' + (k + 1) = F' + k + 1 by omega] at this
        rw [this]; rfl
      | bvar i =>
        obtain ⟨j, hj⟩ := Soulgem.Spec.remap_bvar g i k
        rw [hj, Soulgem.restoreBody_bvar, Soulgem.restoreBody_bvar, hj]
      | sort u => simp [remap, Soulgem.restoreBody_sort]
      | const c ls =>
        simp only [remap]
        rw [Soulgem.restoreBody_const tr ar n _ hn]
        rw [Soulgem.restoreBody_const tr ar n _ (by simpa [remap] using hnode)]
        rfl

end Commute

section InstL
variable {tr : Translated} {ar : List (Name × Name)} {n : Nat}

theorem tailNode_instL (ls : List VLevel) (c : Name) (args : List VExpr) :
    tailNode (shiftTr tr ls) n d c (args.map (·.instL ls)) = (tailNode tr n d c args).map (·.instL ls) := by
  unfold tailNode
  have hf : (shiftTr tr ls).aux.find? (·.name == c) =
      (tr.aux.find? (·.name == c)).map fun (a : Aux) => { a with key := a.key.instL ls } := by
    simp only [shiftTr, List.find?_map]; rfl
  have hct := shiftTr_auxOfCtor tr ls c
  rw [hf]
  cases hfa : tr.aux.find? (·.name == c) with
  | some a => simp [Lean4Lean.VEnv.Glued.place_instL, appN_instL, List.map_drop]
  | none =>
    rw [hct]
    cases hca : tr.auxOfCtor? c with
    | none => rfl
    | some a =>
      simp only [Option.map_none, Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [← Lean4Lean.VEnv.Glued.place_instL, headArgs_instL]
      rcases hh : headArgs (place n id d a.key) with ⟨h, Ds⟩
      cases h with
      | const Ic Ils => simp [VExpr.instL, appN_instL, List.map_drop]
      | app f x => exact absurd hh (fun h' => headArgs_not_app _ _ _ (by rw [h']))
      | _ => simp [VExpr.instL]

theorem restoreNode_instL (ls : List VLevel) (t : VExpr) :
    (shiftTr tr ls).restoreNode ar n d (t.instL ls) = (tr.restoreNode ar n d t).map (·.instL ls) := by
  cases t with
  | const c us =>
    simp only [VExpr.instL, restoreNode_const]
    cases hf : ar.find? (·.1 == c) with
    | some p => obtain ⟨_, r⟩ := p; simp [VExpr.instL]
    | none => simpa using tailNode_instL (tr := tr) (n := n) (d := d) ls c []
  | app f x =>
    rw [show (VExpr.app f x).instL ls = .app (f.instL ls) (x.instL ls) from rfl, restoreNode_app, restoreNode_app]
    rw [show VExpr.app (f.instL ls) (x.instL ls) = (VExpr.app f x).instL ls from rfl, headArgs_instL]
    rcases hh' : headArgs (.app f x) with ⟨h, args⟩
    cases h with
    | const c us => simpa [VExpr.instL] using tailNode_instL (tr := tr) (n := n) (d := d) ls c args
    | app f x => exact absurd hh' (fun h' => headArgs_not_app _ _ _ (by rw [h']))
    | _ => simp [VExpr.instL]
  | bvar i =>
    rw [VExpr.instL, restoreNode_nonconst _ (fun _ _ => by simp) (fun _ _ => by simp),
      restoreNode_nonconst _ (fun _ _ => by simp) (fun _ _ => by simp)]
    rfl
  | sort => simp [VExpr.instL, restoreNode_nonconst]
  | lam => simp [VExpr.instL, restoreNode_nonconst]
  | forallE => simp [VExpr.instL, restoreNode_nonconst]

/-- Restoration commutes with level instantiation, when the keys are instantiated alike. -/
theorem restoreBody_instL (ls : List VLevel) :
    ∀ (e : VExpr) (d : Nat), (shiftTr tr ls).restoreBody ar n (e.instL ls) d = (tr.restoreBody ar n e d).instL ls
  | e, d => by
    have hnode := restoreNode_instL (tr := tr) (ar := ar) (n := n) (d := d) ls e
    cases hn : tr.restoreNode ar n d e with
    | some r =>
      rw [hn] at hnode
      rw [Soulgem.restoreBody_some tr ar n _ hn, Soulgem.restoreBody_some _ ar n _ hnode]
    | none =>
      rw [hn] at hnode
      cases e with
      | app f x =>
        rw [show (VExpr.app f x).instL ls = .app (f.instL ls) (x.instL ls) from rfl] at hnode ⊢
        rw [Soulgem.restoreBody_app tr ar n _ hn, Soulgem.restoreBody_app _ ar n _ hnode]
        simp only [VExpr.instL, restoreBody_instL ls f d, restoreBody_instL ls x d]
      | lam A B =>
        rw [Soulgem.restoreBody_lam, show (VExpr.lam A B).instL ls = .lam (A.instL ls) (B.instL ls) from rfl,
          Soulgem.restoreBody_lam, restoreBody_instL ls A d, restoreBody_instL ls B (d + 1)]; rfl
      | forallE A B =>
        rw [Soulgem.restoreBody_forallE,
          show (VExpr.forallE A B).instL ls = .forallE (A.instL ls) (B.instL ls) from rfl,
          Soulgem.restoreBody_forallE, restoreBody_instL ls A d, restoreBody_instL ls B (d + 1)]; rfl
      | bvar i => simp [VExpr.instL, Soulgem.restoreBody_bvar]
      | sort u => simp [VExpr.instL, Soulgem.restoreBody_sort]
      | const c us =>
        simp only [VExpr.instL]
        rw [Soulgem.restoreBody_const tr ar n _ hn]
        rw [Soulgem.restoreBody_const _ ar n _ (by simpa [VExpr.instL] using hnode)]
        rfl

end InstL

end Soulgem.Nested

#print axioms Soulgem.Nested.restore_remap
