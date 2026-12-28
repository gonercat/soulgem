module

public import Soulgem.Checker.Read.Meaning
public import Soulgem.Checker.Evaluate.Evaluator
public import Soulgem.Theory.Native.NativeStep
public import Soulgem.Judge.Cert
public import Soulgem.Theory.Native.NamesProg

/-! A table of names, levels and terms; an entry refers to earlier entries only. -/

@[expose] public section

namespace Soulgem

open Lean (Name)

def holeLevel : RawLevel → Option Nat
  | .param (.num .anonymous i) => some i
  | _ => none

abbrev marker (i : Nat) : Tree := .sort (.param (.num .anonymous i))

def Tree.fillIn (σ : Nat → Tree) : Tree → Tree
  | .atom k A => .atom k (A.fillIn σ)
  | .sort l => match holeLevel l with
    | some i => σ i
    | none => .sort l
  | .app f a => .app (f.fillIn σ) (a.fillIn σ)
  | .lam A b => .lam (A.fillIn σ) (b.fillIn σ)
  | .pi A b => .pi (A.fillIn σ) (b.fillIn σ)
  | .letE A v b => .letE (A.fillIn σ) (v.fillIn σ) (b.fillIn σ)
  | .proj S i e => .proj S i (e.fillIn σ)
  | t => t

namespace R

/-- An entry; its numbers are entry numbers except literal values, lengths and cell positions. -/
inductive Ent
  | app (a b : Nat) | lam (a b : Nat) | pi (a b : Nat) | bvar (i : Nat) | sort (a : Nat) | const (a b : Nat)
  | nat (n : Nat) | proj (a b : Nat) | hole (k : Nat) | zero | succ (a : Nat) | reps (a n : Nat) | anon
  | str (a : Nat) (s : String) (n o : Nat)

inductive Mean
  | tree (t : Tree) | level (u : RawLevel) | levels (us : List RawLevel) | name (x : Name) | none

def Ent.mean (env : List Mean) (i : Nat) : Ent → Mean :=
  let at_ := fun a => env.getD (i - 1 - a) .none
  let two := fun (f : Tree → Tree → Tree) a b => match at_ a, at_ b with
    | .tree x, .tree y => .tree (f x y)
    | _, _ => .none
  fun
  | .app a b => two .app a b
  | .lam a b => two .lam a b
  | .pi a b => two .pi a b
  | .bvar j => .tree (.bvar j)
  | .sort a => match at_ a with
    | .level u => match holeLevel u with
      | some _ => .none
      | none => .tree (.sort u)
    | _ => .none
  | .const a b => match at_ a, at_ b with
    | .name c, .levels us => .tree (.const c us)
    | _, _ => .none
  | .nat n => .tree (.lit (.nat n))
  | .proj a b => match at_ a, at_ b with
    | .name S, .tree e => .tree (.proj S 0 e)
    | _, _ => .none
  | .hole _ => .tree (marker (i - 1))
  | .zero => .level .zero
  | .succ a => match at_ a with
    | .level .zero => .level (.succ .zero)
    | _ => .none
  | .reps a n => match at_ a with
    | .level u => .levels (.replicate n u)
    | _ => .none
  | .anon => .name .anonymous
  | .str a s _ _ => match at_ a with
    | .name p => .name (.str p s)
    | _ => .none

def means : List Ent → List Mean → Nat → List Mean
  | [], env, _ => env
  | e :: es, env, i => means es (e.mean env i :: env) (i + 1)

def pack (k a b : Nat) : Nat := k * 2 ^ 28 + a * 2 ^ 14 + b

def Ent.code : Ent → Nat
  | .app a b => pack 0 a b
  | .lam a b => pack 1 a b
  | .pi a b => pack 2 a b
  | .bvar i => pack 3 i 0
  | .sort a => pack 4 a 0
  | .const a b => pack 5 a b
  | .nat n => 6 * 2 ^ 28 + n
  | .proj a b => pack 7 a b
  | .hole k => pack 8 k 0
  | .zero => pack 9 0 0
  | .succ a => pack 10 a 0
  | .reps a n => pack 11 a n
  | .anon => pack 12 0 0
  | .str a _ n o => pack 13 a (o * 32 + n)

def byteAt (B : List Nat) (o j : Nat) : Nat := B.getD (o + j / 4) 0 / 2 ^ (8 * (j % 4)) % 256

def Ent.fits (B : List Nat) (i : Nat) : Ent → Bool
  | .app a b | .lam a b | .pi a b | .const a b | .proj a b => decide (a < i ∧ b < i)
  | .bvar j => decide (j < 2 ^ 14)
  | .sort a | .succ a => decide (a < i)
  | .nat n => decide (n < 2 ^ 28)
  | .hole k => decide (k < 2 ^ 14 ∧ 0 < i)
  | .zero | .anon => true
  | .reps a n => decide (a < i ∧ n ≤ 2)
  | .str a s n o => decide (a < i ∧ 0 < n ∧ n < 32 ∧ o < 2 ^ 9 ∧ o + (n + 3) / 4 ≤ B.length) &&
      (s.toByteArray.data.toList.map UInt8.toNat != [81, 117, 111, 116]) && (s.toByteArray.data.toList.map UInt8.toNat == (List.range n).map (byteAt B o))

def hintBase : Nat := 2 ^ 31
def entBase : Nat := 2 ^ 31 + 2 ^ 14
def byteBase : Nat := 2 ^ 31 + 2 ^ 15

/-- The number of nodes that the loader made for its own terms. -/
def madeCell : Nat := 2 ^ 31 + 2 ^ 17 + 1

def among : List Stmt → Nat → Stmt
  | [], _ => 0 ≔ #0
  | s :: ss, k => .ite (&4 ≐ #k) s (among ss (k + 1))

def askC (c : Cnd) : Stmt := .ite c .skip (0 ≔ #0)

def byteE : Exp := .low 8 (.shrv (L .st (#byteBase ⊞ .shr 5 &6 ⊞ .shr 2 &11)) (.shl 3 (.low 2 &11)))

def scanP : Stmt :=
  let nm (j : Nat) : Exp := L .nm (.shl 2 &10 ⊞ #j)
  10 ≔ #0 ;; .loop (.not (C 144 ≺ &10)) (
    when (nm 0 ≐ #1 ⋏ nm 1 ≐ &7 ⋏ nm 3 ≐ .low 5 &6) (
      11 ≔ #0 ;; .loop (&11 ≺ .low 5 &6 ⋏ L .nb (nm 2 ⊞ &11) ≐ byteE) (11 ≔ &11 ⊞ #1) ;;
      when (.not (&11 ≺ .low 5 &6)) (0 ≔ #0)) ;;
    10 ≔ &10 ⊞ #1)

/-- Its row in `ci` does not tell: it is 0 also for a constant whose type is not in the store. -/
def ownerP : Stmt :=
  10 ≔ #0 ;; .loop (&10 ≺ C 145) (when (L .gc (.shl 4 &10) ≐ &7) (0 ≔ #0) ;; 10 ≔ &10 ⊞ #1)

def absentP : Stmt :=
  let gone (j : Nat) : Cnd := &j ≐ #absent
  .ite (&4 ≐ #13) (.ite (gone 7) .skip (askC (.not (C 144 ≺ &7)) ;; scanP))
    (askC ((&4 ≺ #3 ⋏ (gone 7 ⋎ gone 8)) ⋎ (&4 ≐ #7 ⋏ gone 8) ⋎ (&4 ≐ #5 ⋏ (gone 7 ⋎ .not (C 144 ≺ &7))) ⋎ &4 ≐ #8) ;;
      when (&4 ≐ #5 ⋏ .not (gone 7)) ownerP)

/-- Locals: 2 entry, 3 hint, 4-6 fields, 7 8 field hints, 9 node. Mask and parts are tested. -/
def entP : Stmt :=
  let mask (j : Nat) : Exp := L .mk &j
  let term (k : Exp) : Cnd := &3 ≺ #(2 ^ 30) ⋏ L .mk &3 ≐ k
  let pair (k : Exp) := askC (term k ⋏ &9 ≐ .shl 62 &4 ⊞ .shl 31 &7 ⊞ &8 ⋏ &7 ≺ &3 ⋏ &8 ≺ &3 ⋏ .shr 30 (.or (mask 7) (mask 8)) ≐ #0)
  let under := pair (.or (mask 7) (.shr 1 (mask 8)))
  let there (j : Nat) : Cnd := .not (#j ≺ L .dw &8 ⊞ #1) ⋎ L .dw (&8 ⊞ #j) ≺ C 35
  let nm (j : Nat) : Exp := L .nm (.shl 2 &3 ⊞ #j)
  2 ≔ L .st (#entBase ⊞ &1) ;; 3 ≔ L .st (#hintBase ⊞ &1) ;; 4 ≔ .shr 28 &2 ;; 5 ≔ .low 14 (.shr 14 &2) ;; 6 ≔ .low 14 &2 ;;
  7 ≔ L .st (#hintBase ⊞ &5) ;; 8 ≔ L .st (#hintBase ⊞ &6) ;; 9 ≔ L .nd &3 ;;
  .ite (&3 ≐ #absent) absentP (among [pair (.or (mask 7) (mask 8)), under, under,
    askC (term (.shlv #1 &5) ⋏ &9 ≐ #(48 * 2 ^ 58) ⊞ .shl 27 &5 ⋏ &5 ≺ #30),
    askC (term #0 ⋏ &9 ≐ #(49 * 2 ^ 58) ⊞ .shl 27 &7 ⋏ &7 ≺ C 35),
    askC (term #0 ⋏ &9 ≐ #(50 * 2 ^ 58) ⊞ .shl 27 &7 ⊞ &8 ⋏ .not (C 144 ≺ &7) ⋏ L .dw &8 ≺ #3 ⋏ there 1 ⋏ there 2),
    askC (term #0 ⋏ &9 ≐ #(53 * 2 ^ 58) ⊞ .shl 27 (.low 28 &2)),
    10 ≔ .mul (idxE &9) #3 ;;
      askC (term (mask 8) ⋏ &8 ≺ &3 ⋏ .not (C 144 ≺ &7) ⋏ .shr 58 &9 ≐ #52 ⋏ L .jt &10 ≐ &7 ⋏ L .jt (&10 ⊞ #1) ≐ #0 ⋏ L .jt (&10 ⊞ #2) ≐ &8),
    askC (&3 ≺ C 36 ⊞ L .st #madeCell ⋏ .not (&9 ≐ #0) ⋏ .low 31 (mask 3) ≺ &5 ⊞ #1),
    askC (&3 ≐ #0),
    askC (&7 ≺ &3 ⋏ &3 ≺ #(2 ^ 31) ⋏ .shr 31 (L .rl &3) ≐ &7),
    askC (&3 ≺ #(2 ^ 27) ⋏ L .dw &3 ≐ &6 ⋏ (&6 ≐ #0 ⋎ L .dw (&3 ⊞ #1) ≐ &7) ⋏ (&6 ≺ #2 ⋎ L .dw (&3 ⊞ #2) ≐ &7)),
    askC (&3 ≐ #0 ⋏ L .nm #0 ≐ #0),
    askC (&7 ≺ &3 ⋏ &3 ≺ #(2 ^ 31) ⋏ nm 0 ≐ #1 ⋏ nm 1 ≐ &7 ⋏ nm 3 ≐ .low 5 &6) ;; 10 ≔ nm 2 ;; 11 ≔ #0 ;;
      .loop (&11 ≺ .low 5 &6) (askC (L .nb (&10 ⊞ &11) ≐ byteE) ;; 11 ≔ &11 ⊞ #1)] 0)

/-- Node `&1`: a pair of nodes before it, a projection of one, a variable, or a constant whose levels are 0 or 1. -/
def nodeP : Stmt :=
  let mask (j : Nat) : Exp := L .mk &j
  let small (j : Nat) : Cnd := .not (#j ≺ L .dw &8 ⊞ #1) ⋎ L .dw (&8 ⊞ #j) ≺ C 35 ⋏ .shr 31 (L .rl (L .dw (&8 ⊞ #j))) ≐ #0
  let pair (k : Exp) : Stmt := askC (mask 1 ≐ k ⋏ &7 ≺ &1 ⋏ &8 ≺ &1 ⋏ .not (L .nd &7 ≐ #0) ⋏ .not (L .nd &8 ≐ #0) ⋏ .shr 30 (.or (mask 7) (mask 8)) ≐ #0)
  9 ≔ L .nd &1 ;; .ite (&9 ≺ #(3 * 2 ^ 62))
    (7 ≔ fnE &9 ;; 8 ≔ argE &9 ;; .ite (&9 ≺ #(2 ^ 62)) (pair (.or (mask 7) (mask 8))) (pair (.or (mask 7) (.shr 1 (mask 8)))))
    (.ite (.shr 58 &9 ≐ #52)
      (10 ≔ .mul (idxE &9) #3 ;; 7 ≔ L .jt &10 ;; 8 ≔ L .jt (&10 ⊞ #2) ;; askC (mask 1 ≐ mask 8 ⋏ &8 ≺ &1 ⋏ .not (L .nd &8 ≐ #0) ⋏ .not (C 144 ≺ &7)))
      (7 ≔ idxE &9 ;; 8 ≔ listE &9 ;; .ite (.shr 58 &9 ≐ #48) (askC (&7 ≺ #30 ⋏ mask 1 ≐ .shlv #1 &7))
        (askC (.shr 58 &9 ≐ #50 ⋏ mask 1 ≐ #0 ⋏ .not (C 144 ≺ &7) ⋏ L .dw &8 ≺ #3 ⋏ small 1 ⋏ small 2))))

def madeP : Stmt := 1 ≔ C 36 ;; 2 ≔ &1 ⊞ L .st #madeCell ;; askC (&2 ≺ #(2 ^ 30)) ;; .loop (&1 ≺ &2) (nodeP ;; 1 ≔ &1 ⊞ #1)

def tableP : Stmt := 0 ≔ #1 ;; madeP ;; 1 ≔ #0 ;; .loop (&1 ≺ &12) (entP ;; 1 ≔ &1 ⊞ #1)

variable {P : Fn → Stmt} {n : Nat} {m : Mem} {l : Loc} {σ : Nat → Tree}

/-- The nodes below `N` that are not 0 are terms. -/
def TermsTo (m : Mem) (N : Nat) : Prop := ∀ c < N, rd m .nd c ≠ 0 → c < 2 ^ 30 ∧ Wf m c

abbrev TermsAt (m : Mem) : Prop := TermsTo m (rd m .gl 36)

/-- The levels of the table: no parameters, value 0 or 1. -/
def NoParam (u : RawLevel) : Prop := (∀ ps us, u.subst ps us = u) ∧ u.depth ≤ 1

def IdOf (m : Mem) (σ : Nat → Tree) (c : Nat) : Mean → Prop
  | .tree t => c < 2 ^ 30 ∧ Wf m c ∧ treeOf m c = t.fillIn σ
  | .level u => c < 2 ^ 31 ∧ levelOf m c = u ∧ NoParam u
  | .levels us => c < 2 ^ 27 ∧ (items m c).map (levelOf m) = us ∧ ∀ u ∈ us, NoParam u
  | .name x => c < 2 ^ 31 ∧ nameOf m c = x
  | .none => True

def Gone (Φ : Table) (V : Name → Prop) (m : Mem) (σ : Nat → Tree) : Mean → Prop
  | .tree t => ∃ h ∈ (t.fillIn σ).consts Φ, V h
  | .name x => ∀ a ≤ rd m .gl 144, nameOf m a ≠ x
  | .none => True
  | _ => False

structure HintSays (Φ : Table) (V : Name → Prop) (m : Mem) (σ : Nat → Tree) (c : Nat) (M : Mean) : Prop where
  id : c ≠ absent → IdOf m σ c M
  gone : c = absent → Gone Φ V m σ M

structure NamesOk (Φ : Table) (V : Name → Prop) (m : Mem) : Prop where
  small : rd m .gl 144 < 2 ^ 31
  count : rd m .gl 145 < 2 ^ 28
  inj : ∀ a ≤ rd m .gl 144, ∀ b ≤ rd m .gl 144, nameOf m a = nameOf m b → a = b
  up : ∀ a ≤ rd m .gl 144, nameOf m a ≠ .anonymous → rd m .nm (4 * a + 1) < a
  free : ∀ x ∉ quotNames, (∀ a ≤ rd m .gl 144, nameOf m a = x → ∀ j < rd m .gl 145, rd m .gc (16 * j) ≠ a) → V (Φ.home x)

def holeAt (g : Name) (m : Mem) (k : Nat) : Tree :=
  if rd m .st (hintBase + (1 + k)) = absent then .const g [] else treeOf m (rd m .st (hintBase + (1 + k)))

def TabAt (m : Mem) (b : Nat) (ws : List Nat) : Prop := ∀ k (h : k < ws.length), rd m .st (b + k) = ws[k]

theorem rd_wrap (c : Col) (i : Nat) : rd m c (i % 2 ^ 64) = rd m c i := by
  unfold rd; rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem wp_askC {c : Cnd} {Q : Mem → Loc → Prop} (h : ∀ v, (v 0 ≠ 0 → l 0 ≠ 0 ∧ c.holds m l) → (∀ x, x ≠ 0 → v x = l x) → Q m v) :
    wp P (fun _ => True) n (askC c) Q m l :=
  wp_ite (fun hc => wp_skip (h l (fun h0 => ⟨h0, hc⟩) fun _ _ => rfl))
    fun _ => wp_set (h _ (fun h0 => absurd rfl h0) fun x hx => by simp only [set, hx, ite_false])

theorem wp_among {Q : Mem → Loc → Prop} : ∀ {ss : List Stmt} {k j : Nat} (hj : j < ss.length), l 4 = k + j →
    wp P (fun _ => True) n ss[j] Q m l → wp P (fun _ => True) n (among ss k) Q m l
  | s :: ss, k, 0, _, h4, h => wp_ite (fun _ => h) fun hn => absurd h4 hn
  | s :: ss, k, j + 1, hj, h4, h => wp_ite (fun he => absurd (h4.symm.trans he) (by simp only [Exp.eval]; omega))
      fun _ => wp_among (Nat.lt_of_succ_lt_succ hj) (by omega) h

theorem pack_fields {k a b : Nat} (hb : b < 2 ^ 14) (ha : a < 2 ^ 14) :
    pack k a b / 2 ^ 28 = k ∧ pack k a b / 2 ^ 14 % 2 ^ 14 = a ∧ pack k a b % 2 ^ 14 = b := by unfold pack; omega

end R

end Soulgem
