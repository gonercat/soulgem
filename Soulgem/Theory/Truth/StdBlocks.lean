module

public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Metalean.Builtin.Env

@[expose] public section

namespace Soulgem

open Metalean

@[reducible] def falseSig : IndSig :=
  .mk 0 0 ⟨1, fun _ => 0, fun _ => 0, fun _ => nofun⟩ (fun _ => false) (fun _ => false) true (ninsts := 0) nofun

@[reducible] def falseBlock {ζ : Sigs} : Inductive ζ falseSig where
  params := .nil
  types := {
    indices _ := .nil
    level := .zero
    fieldLevel _ := nofun
    type _ := nofun
    target _ := nofun }
  inst := nofun
  forms
    | none => fun _ => nofun
    | some g => g.elim0

@[reducible] def natSig : IndSig :=
  .mk 0 0 ⟨1, fun _ => 0, fun _ => 2, fun _ => ![0, 1]⟩ (fun _ => false) (fun _ => false) true (ninsts := 0) nofun

@[reducible] def natBlock {ζ : Sigs} : Inductive ζ natSig where
  params := .nil
  types := {
    indices _ := .nil
    level := .succ .zero
    fieldLevel _ _ _ := .succ .zero
    type _ _ _ := .var ⟨0, by simp; omega⟩
    target _ _ := nofun }
  inst := nofun
  forms
    | none => fun _ _ _ => .recur ⟨none, 0⟩ nofun
    | some g => g.elim0

section
variable {ζ₁ ζ₂ : Sigs} (pre : Sigs.Prefix ζ₁ ζ₂)

theorem falseBlock_map : (@falseBlock ζ₁).map pre = falseBlock := by
  simp only [Inductive.map, falseBlock, Group.map]
  congr 1
  · congr 1
    · funext s c; exact c.elim0
    · funext s c; exact c.elim0
  · funext g; exact g.elim0
  · funext g s c
    match g with
    | none => exact c.elim0
    | some g => exact g.elim0

theorem natBlock_map : (@natBlock ζ₁).map pre = natBlock := by
  simp only [Inductive.map, natBlock, Group.map]
  congr 1
  · congr 1
    funext s c i; exact i.elim0
  · funext g; exact g.elim0
  · funext g s c f
    match g with
    | none => simp only [Form.map]; congr 1; funext i; exact i.elim0
    | some g => exact g.elim0

end

variable {ζ : Sigs} {ℓ n : Nat}

def eqTerm (η : Head ζ (.inductive Eq.sig)) : Expr ζ 1 0 :=
  .lam (.sort (.param 0)) (.lam (.var 0) (.lam (.var 0)
    (.ind η 0 (fun _ => .param 0) ![.var 0, .var 1] ![.var 2])))

def iffTerm (η : Head ζ (.inductive Iff.sig)) : Expr ζ 0 0 :=
  .lam .prop (.lam .prop (.ind η 0 nofun ![.var 0, .var 1] nofun))

def nonemptyTerm {r : Bool} (η : Head ζ (.inductive (Nonempty.sig r))) : Expr ζ 1 0 :=
  .lam (.sort (.param 0)) (.ind η 0 (fun _ => .param 0) (fun _ => .var 0) nofun)

def falseTerm (η : Head ζ (.inductive falseSig)) : Expr ζ 0 0 :=
  .ind η 0 nofun nofun nofun

def natTerm (η : Head ζ (.inductive natSig)) : Expr ζ ℓ n :=
  .ind η 0 nofun nofun nofun

def zeroTerm (η : Head ζ (.inductive natSig)) : Expr ζ ℓ n :=
  .ctor η 0 0 nofun nofun nofun

def succOf (η : Head ζ (.inductive natSig)) (k : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor η 0 1 nofun nofun fun _ => k

def succTerm (η : Head ζ (.inductive natSig)) : Expr ζ 0 0 :=
  .lam (natTerm η) (succOf η (.var 0))

def natMinor (z s : Expr ζ ℓ n) :
    (g : natSig.Grp) → (t : Fin (natSig.sigOf g).nsorts) → Fin ((natSig.sigOf g).nctors t) → Expr ζ ℓ n
  | none => fun _ => ![z, s]
  | some g => g.elim0

def natRecTerm (η : Head ζ (.inductive natSig)) : Expr ζ 1 0 :=
  .lam (.forallE (natTerm η) (.sort (.param 0)))
    (.lam (.app (.var 0) (zeroTerm η))
      (.lam (.forallE (natTerm η) (.forallE (.app (.var 0) (.var 2))
          (.app (.var 0) (succOf η (.var 2)))))
        (.lam (natTerm η)
          (.recr η ⟨none, 0⟩ nofun nofun (.param 0) (fun _ => .var 0) (natMinor (.var 1) (.var 2)) nofun
            (.var 3)))))

structure Blocks.Std {Φ : Table} (B : Blocks Φ) : Prop where
  own : ∀ {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) b c x,
    B.term E η b c = some x → c ∈ b.names
  eqBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c (eqRaw Φ.version) = some r → r = ⟨_, Eq.block⟩
  iffBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c (iffRaw Φ.version) = some r → r = ⟨_, Iff.block⟩
  nonemptyBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r,
    B.entry E pl c (nonemptyRaw Φ.version) = some r → r = ⟨_, Nonempty.block Φ.version.legacy⟩
  natBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c (natRaw Φ.version) = some r → r = ⟨_, natBlock⟩
  falseBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r,
    B.entry E pl c (falseRaw Φ.version) = some r → r = ⟨_, falseBlock⟩
  eq : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Eq.block →
    B.term E η (eqRaw Φ.version) `Eq = some x → x = ⟨1, eqTerm η⟩
  iff : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Iff.block →
    B.term E η (iffRaw Φ.version) `Iff = some x → x = ⟨0, iffTerm η⟩
  nonempty : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Nonempty.block Φ.version.legacy →
    B.term E η (nonemptyRaw Φ.version) `Nonempty = some x → x = ⟨1, nonemptyTerm η⟩
  false : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.falseBlock →
    B.term E η (falseRaw Φ.version) `False = some x → x = ⟨0, falseTerm η⟩
  nat : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat = some x → x = ⟨0, natTerm η⟩
  zero : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat.zero = some x → x = ⟨0, zeroTerm η⟩
  succ : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat.succ = some x → x = ⟨0, succTerm η⟩
  natRec : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat.rec = some x → x = ⟨1, natRecTerm η⟩

end Soulgem
