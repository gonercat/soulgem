module

public import Soulgem.Statement.Term

@[expose] public section

namespace Soulgem

inductive Ty
  | prop
  | nat
  | fn (a b : Ty)

@[reducible] def Ty.El : Ty → Type
  | prop => Prop
  | nat => Nat
  | fn a b => a.El → b.El

inductive Var : List Ty → Ty → Type
  | here {Γ : List Ty} {a : Ty} : Var (a :: Γ) a
  | there {Γ : List Ty} {a b : Ty} : Var Γ a → Var (b :: Γ) a

inductive Tm (W : Ty → Type) : List Ty → Ty → Type
  | var {Γ a} : Var Γ a → Tm W Γ a
  | app {Γ a b} : Tm W Γ (.fn a b) → Tm W Γ a → Tm W Γ b
  | lam {Γ a b} : Tm W (a :: Γ) b → Tm W Γ (.fn a b)
  | zero {Γ} : Tm W Γ .nat
  | succ {Γ} : Tm W Γ .nat → Tm W Γ .nat
  | natRec {Γ a} : Tm W Γ a → Tm W Γ (.fn .nat (.fn a a)) → Tm W Γ .nat → Tm W Γ a
  | false {Γ} : Tm W Γ .prop
  | eq {Γ a} : Tm W Γ a → Tm W Γ a → Tm W Γ .prop
  | not {Γ} : Tm W Γ .prop → Tm W Γ .prop
  | imp {Γ} : Tm W Γ .prop → Tm W Γ .prop → Tm W Γ .prop
  | all {Γ} (a : Ty) : Tm W (a :: Γ) .prop → Tm W Γ .prop
  | ex {Γ} (a : Ty) : Tm W (a :: Γ) .prop → Tm W Γ .prop
  | un {Γ a b} : W (.fn a b) → Tm W Γ a → Tm W Γ b
  | bin {Γ a b c} : W (.fn a (.fn b c)) → Tm W Γ a → Tm W Γ b → Tm W Γ c

def Vals (Γ : List Ty) : Type := ∀ a, Var Γ a → a.El

def Vals.nil : Vals [] := nofun

def Vals.cons {Γ : List Ty} {a : Ty} (x : a.El) (ρ : Vals Γ) : Vals (a :: Γ)
  | _, .here => x
  | _, .there v => ρ _ v

def Tm.eval {W : Ty → Type} (V : ∀ a, W a → a.El) {Γ : List Ty} {a : Ty} : Tm W Γ a → Vals Γ → a.El
  | .var v, ρ => ρ _ v
  | .app f x, ρ => f.eval V ρ (x.eval V ρ)
  | .lam t, ρ => fun x => t.eval V (ρ.cons x)
  | .zero, _ => (0 : Nat)
  | .succ n, ρ => Nat.succ (n.eval V ρ)
  | .natRec z s n, ρ => Nat.rec (z.eval V ρ) (fun k x => s.eval V ρ k x) (n.eval V ρ)
  | .false, _ => False
  | .eq x y, ρ => x.eval V ρ = y.eval V ρ
  | .not p, ρ => ¬ p.eval V ρ
  | .imp p q, ρ => p.eval V ρ → q.eval V ρ
  | .all a p, ρ => ∀ x : a.El, p.eval V (ρ.cons x)
  | .ex a p, ρ => ∃ x : a.El, p.eval V (ρ.cons x)
  | .un o x, ρ => V _ o (x.eval V ρ)
  | .bin o x y, ρ => V _ o (x.eval V ρ) (y.eval V ρ)

inductive Op : Ty → Type
  | add : Op (.fn .nat (.fn .nat .nat))
  | sub : Op (.fn .nat (.fn .nat .nat))
  | mul : Op (.fn .nat (.fn .nat .nat))
  | div : Op (.fn .nat (.fn .nat .nat))
  | mod : Op (.fn .nat (.fn .nat .nat))
  | pow : Op (.fn .nat (.fn .nat .nat))
  | gcd : Op (.fn .nat (.fn .nat .nat))
  | le : Op (.fn .nat (.fn .nat .prop))
  | lt : Op (.fn .nat (.fn .nat .prop))
  | dvd : Op (.fn .nat (.fn .nat .prop))
  | prime : Op (.fn .nat .prop)
  | and : Op (.fn .prop (.fn .prop .prop))
  | or : Op (.fn .prop (.fn .prop .prop))

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

def Op.eval : (a : Ty) → Op a → a.El
  | _, add => fun (m n : Nat) => m + n
  | _, sub => fun (m n : Nat) => m - n
  | _, mul => fun (m n : Nat) => m * n
  | _, div => fun (m n : Nat) => m / n
  | _, mod => fun (m n : Nat) => m % n
  | _, pow => fun (m n : Nat) => m ^ n
  | _, gcd => fun (m n : Nat) => Nat.gcd m n
  | _, le => fun (m n : Nat) => m ≤ n
  | _, lt => fun (m n : Nat) => m < n
  | _, dvd => fun (m n : Nat) => m ∣ n
  | _, prime => IsPrime
  | _, and => And
  | _, or => Or

abbrev Sentence := Tm Op [] .prop

def Sentence.Holds (φ : Sentence) : Prop := φ.eval Op.eval .nil

inductive NoWord : Ty → Type

def NoWord.eval (a : Ty) (w : NoWord a) : a.El := nomatch w

abbrev Plain := Tm NoWord [] .prop

def Plain.Holds (φ : Plain) : Prop := φ.eval NoWord.eval .nil

def Ty.enc : Ty → Tree
  | prop => .sort .zero
  | nat => .const `Nat []
  | fn a b => .pi a.enc b.enc

def Var.index {Γ : List Ty} {a : Ty} : Var Γ a → Nat
  | here => 0
  | there v => v.index + 1

def underBinder (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => σ i + 1

/-- The raw term. `σ` sends the index of a variable to its index at this place. -/
def Tm.enc {Γ : List Ty} {a : Ty} (σ : Nat → Nat) : Tm NoWord Γ a → Tree
  | .var v => .bvar (σ v.index)
  | .app f x => .app (f.enc σ) (x.enc σ)
  | .lam (a := a) t => .lam a.enc (t.enc (underBinder σ))
  | .zero => .const `Nat.zero []
  | .succ n => .app (.const `Nat.succ []) (n.enc σ)
  | .natRec (a := a) z s n =>
    .app (.app (.app (.app (.const `Nat.rec [.succ .zero])
      (.lam (.const `Nat []) a.enc)) (z.enc σ)) (s.enc σ)) (n.enc σ)
  | .false => .const `False []
  | .eq (a := a) x y => .app (.app (.app (.const `Eq [.succ .zero]) a.enc) (x.enc σ)) (y.enc σ)
  | .not p => .pi (p.enc σ) (.const `False [])
  | .imp p q => .pi (p.enc σ) (q.enc fun i => σ i + 1)
  | .all a p => .pi a.enc (p.enc (underBinder σ))
  | .ex a p => .pi (.pi a.enc (.pi (p.enc (underBinder σ)) (.const `False []))) (.const `False [])

def Plain.tree (φ : Plain) : Tree := φ.enc id

def Plain.absurd : Plain := .all .prop (.var .here)

theorem Plain.not_absurd : ¬ absurd.Holds := fun h => h False

theorem Plain.absurd_tree : absurd.tree = .pi (.sort .zero) (.bvar 0) := rfl

end Soulgem
