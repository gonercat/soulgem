module

public import Sgcheck.U.Sweep
import all Init.Prelude

@[expose] public section

/-! # One radix trie holding a name's constant, value and lazy type -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer

structure SRec where
  con : Option VConstant := none
  dv : Option (List Name × Thunk Expr) := none
  lz : Option (Nat × Thunk (Option VExpr)) := none

/-- A trie on the base-4 digits of the key, low digit first; a leaf holds what is left of its key. -/
inductive T4 where
  | nil
  | leaf (k : Nat) (c : Name) (r : SRec) (rest : List (Name × SRec))
  | node (t0 t1 t2 t3 : T4)

namespace T4

def bucket (k : Nat) : T4 → List (Name × SRec)
  | nil => []
  | leaf k' c r b => if k = k' then (c, r) :: b else []
  | node t0 t1 t2 t3 =>
    if k % 4 = 0 then bucket (k / 4) t0 else if k % 4 = 1 then bucket (k / 4) t1
    else if k % 4 = 2 then bucket (k / 4) t2 else bucket (k / 4) t3

def look (c : Name) (b : List (Name × SRec)) : SRec := (b.lookup c).getD {}

def find (t : T4) (c : Name) : SRec := look c (bucket (keyT c) t)

/-- `t` as the child of a node at `k`'s digit. -/
@[inline] def setC (k : Nat) (t : T4) : T4 → T4
  | node t0 t1 t2 t3 =>
    if k % 4 = 0 then node t t1 t2 t3 else if k % 4 = 1 then node t0 t t2 t3
    else if k % 4 = 2 then node t0 t1 t t3 else node t0 t1 t2 t
  | t' => t'

/-- Two leaves of different keys. -/
def join (k : Nat) (c : Name) (r : SRec) (b : List (Name × SRec)) (k' : Nat) (c' : Name) (r' : SRec) : T4 :=
  if h : k % 4 = k' % 4 ∧ k ≠ k' then
    setC k (join (k / 4) c r b (k' / 4) c' r') (node nil nil nil nil)
  else setC k' (leaf (k' / 4) c' r' []) (setC k (leaf (k / 4) c r b) (node nil nil nil nil))
termination_by k + k'
decreasing_by omega

def updK (c : Name) (f : SRec → SRec) (k : Nat) : T4 → T4
  | nil => leaf k c (f {}) []
  | leaf k' c' r b =>
    if k = k' then (if c == c' then leaf k' c' (f r) b else leaf k' c (f (look c b)) ((c', r) :: b))
    else join k' c' r b k c (f {})
  | node t0 t1 t2 t3 =>
    if k % 4 = 0 then node (updK c f (k / 4) t0) t1 t2 t3
    else if k % 4 = 1 then node t0 (updK c f (k / 4) t1) t2 t3
    else if k % 4 = 2 then node t0 t1 (updK c f (k / 4) t2) t3
    else node t0 t1 t2 (updK c f (k / 4) t3)

def upd (t : T4) (c : Name) (f : SRec → SRec) : T4 := updK c f (keyT c) t

theorem bucket_setC (x k : Nat) (t t0 t1 t2 t3 : T4) : bucket x (setC k t (node t0 t1 t2 t3)) =
    if x % 4 = k % 4 then bucket (x / 4) t else bucket x (node t0 t1 t2 t3) := by
  have h1 := Nat.mod_lt x (show 4 > 0 by decide)
  have h2 := Nat.mod_lt k (show 4 > 0 by decide)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h' | h' | h' | h' <;>
  simp [setC, bucket, h, h']

theorem bucket_nil4 (x : Nat) : bucket x (node nil nil nil nil) = [] := by
  simp only [bucket]; repeat' split
  all_goals rfl

theorem setC_node (k : Nat) (t t0 t1 t2 t3 : T4) : ∃ a b c d, setC k t (node t0 t1 t2 t3) = node a b c d := by
  unfold setC; dsimp only; repeat' split
  all_goals exact ⟨_, _, _, _, rfl⟩

theorem bucket_join (x : Nat) (k : Nat) (c : Name) (r : SRec) (b : List (Name × SRec)) (k' : Nat) (c' : Name)
    (r' : SRec) (hne : k ≠ k') : bucket x (join k c r b k' c' r') =
      if x = k then (c, r) :: b else if x = k' then [(c', r')] else [] := by
  induction hn : k + k' using Nat.strongRecOn generalizing x k k' with
  | ind n ih =>
    rw [join]
    by_cases h : k % 4 = k' % 4 ∧ k ≠ k'
    · rw [dite_eq_left h, bucket_setC, bucket_nil4, ih (k / 4 + k' / 4) (by omega) (x / 4) (k / 4) (k' / 4) (by omega) rfl]
      repeat' split
      all_goals first | rfl | (exfalso; omega)
    · rw [dite_eq_right h]
      have hd : k % 4 ≠ k' % 4 := fun hh => h ⟨hh, hne⟩
      obtain ⟨t0, t1, t2, t3, e⟩ := setC_node k (leaf (k / 4) c r b) nil nil nil nil
      rw [e, bucket_setC, ← e, bucket_setC, bucket_nil4]
      simp only [bucket]
      repeat' split
      all_goals first | rfl | (exfalso; omega)

theorem look_updK (c c' : Name) (f : SRec → SRec) : ∀ (t : T4) (k k' : Nat), (c = c' → k = k') →
    look c' (bucket k' (updK c f k t)) =
      if c = c' then f (look c (bucket k t)) else look c' (bucket k' t)
  | nil, k, k', hk => by
    simp only [updK, bucket]
    by_cases h : c = c'
    · subst h; rw [ite_eq_left (hk rfl).symm, ite_eq_left rfl]; simp [look]
    · rw [ite_eq_right h]
      split
      · have : (c' == c) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
        simp only [look, List.lookup, this]
      · rfl
  | leaf k0 c0 r b, k, k', hk => by
    simp only [updK]
    by_cases h0 : k = k0
    · subst h0
      rw [ite_eq_left rfl]
      by_cases hc : c = c0
      · subst hc
        simp only [beq_self_eq_true, ite_true, bucket]
        by_cases h : c = c'
        · subst h; rw [ite_eq_left (hk rfl).symm, ite_eq_left rfl]; simp [look]
        · have : (c' == c) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
          rw [ite_eq_right h]; split <;> simp only [look, List.lookup, this]
      · have hc1 : (c == c0) = false := beq_eq_false_iff_ne.2 hc
        simp only [hc1, bucket, Bool.false_eq_true, ite_false]
        by_cases h : c = c'
        · subst h; rw [ite_eq_left (hk rfl).symm, ite_eq_left rfl]
          simp only [look, List.lookup, hc1, beq_self_eq_true, Option.getD_some, ite_true]
        · have : (c' == c) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
          rw [ite_eq_right h]; split <;> simp only [look, List.lookup, this]
    · rw [ite_eq_right h0, bucket_join k' k0 c0 r b k c (f {}) (fun e => h0 e.symm)]
      simp only [bucket]
      by_cases h : c = c'
      · subst h
        rw [← hk rfl, ite_eq_right h0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h0]
        simp [look]
      · have : (c' == c) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
        rw [ite_eq_right h]
        repeat' split
        all_goals simp only [look, List.lookup, this]
  | node t0 t1 t2 t3, k, k', hk => by
    have h1 := Nat.mod_lt k (show 4 > 0 by decide)
    have h2 := Nat.mod_lt k' (show 4 > 0 by decide)
    have hk4 : c = c' → k / 4 = k' / 4 := fun h => by rw [hk h]
    have hm : c = c' → k % 4 = k' % 4 := fun h => by rw [hk h]
    have i0 := look_updK c c' f t0 (k / 4) (k' / 4) hk4
    have i1 := look_updK c c' f t1 (k / 4) (k' / 4) hk4
    have i2 := look_updK c c' f t2 (k / 4) (k' / 4) hk4
    have i3 := look_updK c c' f t3 (k / 4) (k' / 4) hk4
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    rcases (by omega : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3) with h' | h' | h' | h' <;>
    simp only [updK, bucket, h, h', i0, i1, i2, i3, ite_true, ite_false, Nat.reduceEqDiff] <;>
    first
      | rfl
      | (rw [ite_eq_right (fun e => by have := hm e; omega)])

theorem find_upd (t : T4) (c c' : Name) (f : SRec → SRec) :
    (t.upd c f).find c' = if c = c' then f (t.find c) else t.find c' :=
  look_updK c c' f t (keyT c) (keyT c') (fun h => h ▸ rfl)

theorem find_nil (c : Name) : nil.find c = {} := rfl

/-- The constants of `ns` replaced by `con`'s. -/
def reCon (con : NT VConstant) (ns : List Name) (t : T4) : T4 :=
  ns.foldl (fun t n => t.upd n fun r => { r with con := con.find? n }) t

theorem find_reCon (con : NT VConstant) (c : Name) : ∀ (ns : List Name) (t : T4),
    (t.reCon con ns).find c = if c ∈ ns then { t.find c with con := con.find? c } else t.find c
  | [], t => by simp [reCon]
  | n :: ns, t => by
    have ih := find_reCon con c ns (t.upd n fun r => { r with con := con.find? n })
    unfold reCon at ih ⊢
    rw [List.foldl_cons, ih, find_upd]
    by_cases hn : n = c
    · subst hn; simp
    · have hc : c ≠ n := fun h => hn h.symm
      simp only [List.mem_cons, hn, hc, false_or, ite_false]

def addK (k : KDecl) (th : Thunk Expr) (t : T4) : T4 :=
  match k.decl with
  | .defnDecl v => t.upd v.name fun r => { r with dv := some (v.levelParams, th) }
  | .thmDecl v => t.upd v.name fun r => { r with dv := some (v.levelParams, th) }
  | _ => t

end T4

/-- A trie whose record of each name is what the three trees hold. -/
structure Snap (con : NT VConstant) (dv : NT (List Name × Thunk Expr)) (lz : Lazy) where
  t : T4
  ok : ∀ c, t.find c = ⟨con.find? c, dv.find? c, lz.find? c⟩

namespace Snap

variable {con : NT VConstant} {dv : NT (List Name × Thunk Expr)} {lz : Lazy}

def empty : Snap .nil .nil .nil := ⟨.nil, fun _ => rfl⟩

@[inline] def reCon (s : Snap con dv lz) (con' : NT VConstant) (ns : List Name)
    (h : ∀ c, c ∉ ns → con'.find? c = con.find? c) : Snap con' dv lz :=
  ⟨s.t.reCon con' ns, fun c => by
    rw [T4.find_reCon, s.ok]
    split
    · rfl
    · rename_i hc; rw [h c hc]⟩

@[inline] def insVal (s : Snap con dv lz) (n : Name) (v : VConstant) (l : Nat × Thunk (Option VExpr)) :
    Snap (con.insert n v) dv (lz.insert n l) :=
  ⟨s.t.upd n fun r => { r with con := some v, lz := some l }, fun c => by
    rw [T4.find_upd, NT.find?_insert, NT.find?_insert]
    split
    · subst_vars; rw [s.ok]
    · exact s.ok c⟩

theorem addK_ok {t : T4} {ix : Ix} (ok : ∀ c, t.find c = ⟨con.find? c, ix.dv.find? c, lz.find? c⟩) (k : KDecl)
    (th : Thunk Expr) (c : Name) : (t.addK k th).find c = ⟨con.find? c, (ix.addEWith k th).dv.find? c, lz.find? c⟩ := by
  unfold T4.addK Ix.addEWith
  cases k.decl with
  | defnDecl v | thmDecl v =>
    dsimp only
    rw [T4.find_upd, NT.find?_insert]
    split
    · subst_vars; rw [ok]
    · exact ok c
  | _ => exact ok c

@[inline] def addK {ix : Ix} (s : Snap con ix.dv lz) (k : KDecl) (th : Thunk Expr) :
    Snap con (ix.addEWith k th).dv lz := ⟨s.t.addK k th, addK_ok s.ok k th⟩

theorem _root_.Soulgem.SpecK.Transfer.Ix.addEWith_con (ix : Ix) (k : KDecl) (th : Thunk Expr) :
    (ix.addEWith k th).con = ix.con := by
  unfold Ix.addEWith; split <;> rfl

/-- The snapshot of a core entry's index. -/
@[inline] def addCore {ix : Ix} (s : Snap ix.con ix.dv lz) (k : KDecl) :
    Snap (ix.addCore k).con (ix.addCore k).dv lz :=
  ⟨s.t.addK k (Thunk.pure (kValE k)), fun c => by
    rw [addK_ok s.ok]
    unfold Ix.addCore
    split <;> (show _ = SRec.mk ((ix.addEWith k _).con.find? c) _ _; rw [Ix.addEWith_con]; rfl)⟩

def _root_.Sgcheck.U.Sweep.T4.lookE (t : T4) (c : Name) : Option (List Name × Expr) := (t.find c).dv.map fun p => (p.1, p.2.get)

theorem look_eq {ix : Ix} (s : Snap con ix.dv lz) : s.t.lookE = ix.look := by
  funext c; simp only [T4.lookE, Ix.look, s.ok]

end Snap

def snapEnv (base : VEnv) (t : T4) : VEnv :=
  { base with constants := fun c => match t.find c with
    | ⟨_, _, some (u, th)⟩ => th.get.map fun ty => ⟨u, ty⟩
    | ⟨some v, _, none⟩ => some v
    | ⟨none, _, none⟩ => base.constants c }

def envOf (base : VEnv) (con : NT VConstant) (dv : NT (List Name × Thunk Expr)) (lz : Lazy) (_ : Snap con dv lz) : VEnv :=
  withLazy (reix base con base) lz

def envOfC (base : VEnv) (con : NT VConstant) (dv : NT (List Name × Thunk Expr)) (lz : Lazy) (s : Snap con dv lz) : VEnv :=
  snapEnv base s.t

@[csimp] theorem envOf_eq_envOfC : @envOf = @envOfC := by
  funext base con dv lz s
  unfold envOf envOfC withLazy reix snapEnv
  congr 1
  funext c
  rw [s.ok]
  dsimp only
  cases lz.find? c with
  | some p => rfl
  | none => cases con.find? c <;> rfl

end Sgcheck.U.Sweep
