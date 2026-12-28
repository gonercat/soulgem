module

public import Init.Data.Nat.Bitwise.Lemmas
import all Init.Data.Nat.Bitwise.Basic
import Init.Omega

/-! The native operations on numbers as one recursive program with Lean's values. -/

@[expose] public section

namespace Soulgem

inductive BitOp
  | land | lor | xor
deriving DecidableEq

def BitOp.fn : BitOp → Bool → Bool → Bool
  | land => and
  | lor => or
  | xor => bne

inductive Fn
  | pred | add | sub | mul | pow | divGo | div | modGo | mod | gcdGo | gcd
  | bitGo (o : BitOp) | bit (o : BitOp) | shl | shr
deriving DecidableEq

namespace Fn

/-- The value at `a`, `b` and fuel `c`. The loops of division divide by `b + 1`. -/
def val : Fn → Nat → Nat → Nat → Nat
  | pred, a, _, _ => a - 1
  | add, a, b, _ => a + b
  | sub, a, b, _ => a - b
  | mul, a, b, _ => a * b
  | pow, a, b, _ => a ^ b
  | divGo, a, b, _ => a / (b + 1)
  | div, a, b, _ => a / b
  | modGo, a, b, _ => a % (b + 1)
  | mod, a, b, _ => a % b
  | gcdGo, a, b, _ | gcd, a, b, _ => Nat.gcd a b
  | bitGo o, a, b, _ | bit o, a, b, _ => Nat.bitwise o.fn a b
  | shl, a, b, _ => Nat.shiftLeft a b
  | shr, a, b, _ => Nat.shiftRight a b

def hyps : Fn → Nat
  | divGo | modGo => 2
  | gcdGo | bitGo _ => 1
  | _ => 0

def rank : Fn → Nat
  | pred => 0 | add => 1 | sub => 2 | mul => 3 | pow => 4 | divGo => 5 | div => 6 | modGo => 7
  | mod => 8 | gcdGo => 9 | gcd => 10 | bitGo _ => 11 | bit _ => 12 | shl => 13 | shr => 14

def size (j : Fn) (b c : Nat) : Nat := if j.hyps = 0 then b else c

end Fn

inductive RT
  | var (i : Nat)
  | num (n : Nat)
  | zero
  | succ (t : RT)
  | call (j : Fn) (a b c : RT) (p q : Nat)
deriving DecidableEq

structure OpCall where
  fn : Fn
  a : Nat
  b : Nat
  c : Nat
  p : Nat
  q : Nat

namespace RT

variable (ρ : Nat → Nat)

def eval : RT → Nat
  | var i => ρ i
  | num n => n
  | zero => 0
  | succ t => t.eval + 1
  | call j a b c _ _ => j.val a.eval b.eval c.eval

def calls : RT → List OpCall
  | var _ | num _ | zero => []
  | succ t => t.calls
  | call j a b c p q => ⟨j, a.eval ρ, b.eval ρ, c.eval ρ, p, q⟩ :: (a.calls ++ b.calls ++ c.calls)

end RT

inductive Test
  | ble | beq | mod
deriving DecidableEq

def Test.val : Test → Nat → Nat → Nat
  | ble, a, b => (Nat.ble a b).toNat
  | beq, a, b => (Nat.beq a b).toNat
  | mod, a, b => a % b

structure Cmp where
  op : Test
  a : RT
  b : RT
  val : Nat
deriving DecidableEq

def Cmp.fn (le : Bool) (a b : Nat) : Bool := if le then Nat.ble a b else Nat.beq a b

/-- `fn a b c = rhs`, for all numbers that meet `eqs`; variable `3 + i` is a proof of `hs[i]`. -/
structure NRow where
  fn : Fn
  a : RT
  b : RT
  c : RT
  hs : List (RT × RT) := []
  eqs : List Cmp := []
  rhs : RT
deriving DecidableEq

open RT in
def Fn.rows (j : Fn) : List NRow :=
  let x := var 0
  let y := var 1
  let z := var 2
  let op (j : Fn) (a b : RT) : RT := call j a b zero 9 9
  let two := num 2
  let hy := (zero, succ y)
  match j with
  | pred => [⟨pred, zero, y, z, [], [], zero⟩, ⟨pred, succ x, y, z, [], [], x⟩]
  | add => [⟨add, x, zero, z, [], [], x⟩, ⟨add, x, succ y, z, [], [], succ (op add x y)⟩]
  | sub => [⟨sub, x, zero, z, [], [], x⟩, ⟨sub, x, succ y, z, [], [], op pred (op sub x y) zero⟩]
  | mul => [⟨mul, x, zero, z, [], [], zero⟩, ⟨mul, x, succ y, z, [], [], op add (op mul x y) x⟩]
  | pow => [⟨pow, x, zero, z, [], [], succ zero⟩, ⟨pow, x, succ y, z, [], [], op mul (op pow x y) x⟩]
  | divGo =>
    let d := op sub x (succ y)
    [⟨divGo, x, y, succ z, [(x, succ z), hy, (d, z)], [⟨.ble, succ y, x, 1⟩],
        succ (call divGo d y z 5 4)⟩,
      ⟨divGo, x, y, succ z, [(x, succ z), hy], [⟨.ble, succ y, x, 0⟩], zero⟩]
  | div => [⟨div, x, zero, z, [], [], zero⟩,
      ⟨div, x, succ y, z, [(x, succ x), hy], [], call divGo x y (succ x) 3 4⟩]
  | modGo =>
    let d := op sub x (succ y)
    [⟨modGo, x, y, succ z, [(x, succ z), hy, (d, z)], [⟨.ble, succ y, x, 1⟩],
        call modGo d y z 5 4⟩,
      ⟨modGo, x, y, succ z, [(x, succ z), hy], [⟨.ble, succ y, x, 0⟩], x⟩]
  | mod =>
    let d := op sub (succ x) (succ y)
    [⟨mod, zero, y, z, [], [], zero⟩,
      ⟨mod, succ x, zero, z, [], [], succ x⟩,
      ⟨mod, succ x, succ y, z, [(d, succ x), hy], [⟨.ble, succ y, succ x, 1⟩], call modGo d y (succ x) 3 4⟩,
      ⟨mod, succ x, succ y, z, [], [⟨.ble, succ y, succ x, 0⟩], succ x⟩]
  | gcdGo =>
    let r := op mod y (succ x)
    [⟨gcdGo, zero, y, succ z, [(zero, succ z)], [], y⟩,
      ⟨gcdGo, succ x, y, succ z, [(succ x, succ z), (r, z)], [], call gcdGo r (succ x) z 4 9⟩]
  | gcd => [⟨gcd, x, y, z, [(x, succ x)], [⟨.beq, succ x, succ x, 1⟩],
      call gcdGo x y (succ x) 3 9⟩]
  | bitGo o =>
    let h := op div (succ x) two
    let r := call (bitGo o) h (op div (succ y) two) z 4 9
    let odd (t : RT) (v : Bool) : Cmp := ⟨.mod, t, two, v.toNat⟩
    let both (u v : Bool) : NRow := ⟨bitGo o, succ x, succ y, succ z, [(succ x, succ z), (h, z)],
      [odd (succ x) u, odd (succ y) v], if o.fn u v then succ (op add r r) else op add r r⟩
    [⟨bitGo o, zero, y, succ z, [(zero, succ z)], [], if o.fn false true then y else zero⟩,
      ⟨bitGo o, succ x, zero, succ z, [(succ x, succ z)], [],
        if o.fn true false then succ x else zero⟩,
      both true true, both true false, both false true, both false false]
  | bit o => [⟨bit o, x, y, z, [(x, succ x)], [⟨.beq, succ x, succ x, 1⟩],
      call (bitGo o) x y (succ x) 3 9⟩]
  | shl => [⟨shl, x, zero, z, [], [], x⟩, ⟨shl, x, succ y, z, [], [], op shl (op mul two x) y⟩]
  | shr => [⟨shr, x, zero, z, [], [], x⟩, ⟨shr, x, succ y, z, [], [], op div (op shr x y) two⟩]

def RT.wf (hs : List (RT × RT)) : RT → Bool
  | var i => decide (i < 3)
  | num _ | zero => true
  | succ t => t.wf hs
  | call j a b c p q => a.wf hs && b.wf hs && c.wf hs &&
      (if 1 ≤ j.hyps then decide (3 ≤ p) && decide (hs[p - 3]? = some (a, c))
        else decide (3 + hs.length ≤ p)) &&
      (if 2 ≤ j.hyps then decide (3 ≤ q) && decide (hs[q - 3]? = some (.zero, .succ b))
        else decide (3 + hs.length ≤ q))

def RT.plain : RT → Bool
  | var _ | num _ | zero => true
  | succ t => t.plain
  | call .. => false

def RT.fns : RT → List Fn
  | var _ | num _ | zero => []
  | succ t => t.fns
  | call j a b c _ _ => j :: (a.fns ++ b.fns ++ c.fns)

theorem RT.fn_mem (ρ : Nat → Nat) {x : OpCall} : ∀ {t : RT}, x ∈ t.calls ρ → x.fn ∈ t.fns
  | succ t, h => fn_mem ρ (t := t) h
  | call _ a b c _ _, h => by
    simp only [calls, List.mem_cons, List.mem_append] at h
    simp only [fns, List.mem_cons, List.mem_append]
    rcases h with rfl | (h | h) | h
    · exact .inl rfl
    · exact .inr (.inl (.inl (fn_mem ρ h)))
    · exact .inr (.inl (.inr (fn_mem ρ h)))
    · exact .inr (.inr (fn_mem ρ h))

def NRow.terms (r : NRow) : List RT :=
  [r.a, r.b, r.c, r.rhs] ++ r.hs.flatMap (fun h => [h.1, h.2]) ++ r.eqs.flatMap fun e => [e.a, e.b]

def NRow.lhs (r : NRow) : RT :=
  .call r.fn r.a r.b r.c (if 1 ≤ r.fn.hyps then 3 else 9) (if 2 ≤ r.fn.hyps then 4 else 9)

def NRow.wf (r : NRow) : Bool :=
  decide (r.hs.length ≤ 6) && r.lhs.wf r.hs && r.terms.all (·.wf r.hs)

theorem Fn.rows_plain (j : Fn) : ∀ r ∈ j.rows, ∀ e ∈ r.eqs, e.a.plain = true ∧ e.b.plain = true := by
  cases j
  case bitGo o => cases o <;> decide
  case bit o => cases o <;> decide
  all_goals decide

theorem Fn.rows_mod (j : Fn) : ∀ r ∈ j.rows, ∀ e ∈ r.eqs, e.op = .mod → Fn.mod.rank < j.rank := by
  cases j
  case bitGo o => cases o <;> decide
  case bit o => cases o <;> decide
  all_goals decide

theorem Fn.rows_wf (j : Fn) : ∀ r ∈ j.rows, r.fn = j ∧ r.wf = true := by
  cases j
  case bitGo o => cases o <;> decide
  case bit o => cases o <;> decide
  all_goals decide

structure NRow.Fits (r : NRow) (ρ : Nat → Nat) (a b c : Nat) : Prop where
  args : r.a.eval ρ = a ∧ r.b.eval ρ = b ∧ r.c.eval ρ = c
  eqs : ∀ e ∈ r.eqs, e.op.val (e.a.eval ρ) (e.b.eval ρ) = e.val
  hs : ∀ h ∈ r.hs, h.1.eval ρ < h.2.eval ρ
  value : r.rhs.eval ρ = r.fn.val a b c
  calls : ∀ t ∈ r.terms, ∀ x ∈ t.calls ρ,
      x.fn.rank < r.fn.rank ∨ x.fn = r.fn ∧ x.fn.size x.b x.c < r.fn.size b c

def env (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _ => c

theorem Nat.ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

theorem Nat.beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem bitwise_zero_left (f : Bool → Bool → Bool) (b : Nat) :
    Nat.bitwise f 0 b = if f false true then b else 0 := by simp [Nat.bitwise]

theorem bitwise_zero_right (f : Bool → Bool → Bool) (a : Nat) :
    Nat.bitwise f (a + 1) 0 = if f true false then a + 1 else 0 := by simp [Nat.bitwise]

theorem bitwise_succ (f : Bool → Bool → Bool) (a b : Nat) :
    Nat.bitwise f (a + 1) (b + 1) =
      let r := Nat.bitwise f ((a + 1) / 2) ((b + 1) / 2)
      if f (decide ((a + 1) % 2 = 1)) (decide ((b + 1) % 2 = 1)) then r + r + 1 else r + r := by
  rw [Nat.bitwise]; simp

macro "fits" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (constructor <;> simp [NRow.terms, RT.eval, RT.calls, env, Fn.val, Fn.rank, Fn.size, Fn.hyps, Test.val,
    Nat.ble_eq_decide, Nat.beq_eq_decide, $ls,*] <;>
    try omega))

theorem Fn.covered (j : Fn) (a b c : Nat) (h : 1 ≤ j.hyps → a < c) :
    ∃ r ∈ j.rows, ∃ ρ, r.Fits ρ a b c := by
  cases j
  case pred =>
    cases a with
    | zero => exact ⟨_, .head _, env 0 b c, by fits []⟩
    | succ a => exact ⟨_, .tail _ (.head _), env a b c, by fits []⟩
  case add =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits []⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits []⟩
  case sub =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits []⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits []⟩
  case mul =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits []⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits [Nat.mul_succ]⟩
  case pow =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits []⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits [Nat.pow_succ]⟩
  case shl =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits [Nat.shiftLeft]⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits [Nat.shiftLeft]⟩
  case shr =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits [Nat.shiftRight]⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits [Nat.shiftRight]⟩
  case div =>
    cases b with
    | zero => exact ⟨_, .head _, env a 0 c, by fits []⟩
    | succ b => exact ⟨_, .tail _ (.head _), env a b c, by fits []⟩
  case divGo =>
    cases c with
    | zero => exact absurd (h (by decide)) (Nat.not_lt_zero _)
    | succ c =>
      have h := h (by decide)
      by_cases hb : b + 1 ≤ a
      · have e : a / (b + 1) = (a - (b + 1)) / (b + 1) + 1 := by
          rw [Nat.div_eq_ite, ite_eq_left ⟨Nat.succ_pos b, hb⟩]
        exact ⟨_, .head _, env a b c, by fits [hb, e]⟩
      · have e : a / (b + 1) = 0 := Nat.div_eq_of_lt (by omega)
        exact ⟨_, .tail _ (.head _), env a b c, by fits [e]⟩
  case modGo =>
    cases c with
    | zero => exact absurd (h (by decide)) (Nat.not_lt_zero _)
    | succ c =>
      have h := h (by decide)
      by_cases hb : b + 1 ≤ a
      · have e : a % (b + 1) = (a - (b + 1)) % (b + 1) := Nat.mod_eq_sub_mod hb
        exact ⟨_, .head _, env a b c, by fits [hb, e]⟩
      · have e : a % (b + 1) = a := Nat.mod_eq_of_lt (by omega)
        exact ⟨_, .tail _ (.head _), env a b c, by fits [e]⟩
  case mod =>
    cases a with
    | zero => exact ⟨_, .head _, env 0 b c, by fits []⟩
    | succ a =>
      cases b with
      | zero => exact ⟨_, .tail _ (.head _), env a 0 c, by fits []⟩
      | succ b =>
        by_cases hb : b + 1 ≤ a + 1
        · have e : (a - b) % (b + 1) = (a + 1) % (b + 1) := by rw [Nat.mod_eq_sub_mod hb, Nat.add_sub_add_right]
          exact ⟨_, .tail _ (.tail _ (.head _)), env a b c, by fits [hb, e]⟩
        · have e : (a + 1) % (b + 1) = a + 1 := Nat.mod_eq_of_lt (by omega)
          exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), env a b c, by fits [e]⟩
  case gcd => exact ⟨_, .head _, env a b c, by fits []⟩
  case bit o => exact ⟨_, .head _, env a b c, by fits []⟩
  case gcdGo =>
    cases c with
    | zero => exact absurd (h (by decide)) (Nat.not_lt_zero _)
    | succ c =>
      have h := h (by decide)
      cases a with
      | zero => exact ⟨_, .head _, env 0 b c, by fits []⟩
      | succ a =>
        have : b % (a + 1) < c := Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos a)) (by omega)
        exact ⟨_, .tail _ (.head _), env a b c, by fits [Nat.gcd_succ, this]⟩
  case bitGo o =>
    have h := h (by simp [hyps])
    cases c with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ c =>
      cases a with
      | zero =>
        refine ⟨_, .head _, env 0 b c, ?_⟩
        cases o <;> fits [BitOp.fn, bitwise_zero_left]
      | succ a =>
        cases b with
        | zero =>
          refine ⟨_, .tail _ (.head _), env a 0 c, ?_⟩
          cases o <;> fits [BitOp.fn, bitwise_zero_right]
        | succ b =>
          have e := bitwise_succ o.fn a b
          have hc : (a + 1) / 2 < c := by omega
          have fin : ∀ u v, decide ((a + 1) % 2 = 1) = u → decide ((b + 1) % 2 = 1) = v →
              ∃ r ∈ (bitGo o).rows, ∃ ρ, r.Fits ρ (a + 1) (b + 1) (c + 1) := by
            intro u v hu hv
            rw [hu, hv] at e
            have hu : (a + 1) % 2 = u.toNat := by cases u <;> simp at hu <;> simp <;> omega
            have hv : (b + 1) % 2 = v.toNat := by cases v <;> simp at hv <;> simp <;> omega
            cases u <;> cases v
            · refine ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), env a b c, ?_⟩
              cases o <;> simp [BitOp.fn] at e <;> fits [BitOp.fn, e, hu, hv, hc]
            · refine ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), env a b c, ?_⟩
              cases o <;> simp [BitOp.fn] at e <;> fits [BitOp.fn, e, hu, hv, hc]
            · refine ⟨_, .tail _ (.tail _ (.tail _ (.head _))), env a b c, ?_⟩
              cases o <;> simp [BitOp.fn] at e <;> fits [BitOp.fn, e, hu, hv, hc]
            · refine ⟨_, .tail _ (.tail _ (.head _)), env a b c, ?_⟩
              cases o <;> simp [BitOp.fn] at e <;> fits [BitOp.fn, e, hu, hv, hc]
          exact fin _ _ rfl rfl

end Soulgem
