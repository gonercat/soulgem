module

public import Soulgem.Statement.Sentence

/-! The words of a sentence are abbreviations of terms without words, with the same meaning. -/

@[expose] public section

namespace Soulgem

abbrev Core := Tm NoWord

namespace Core

variable {Γ : List Ty}

abbrev v0 {a : Ty} : Core (a :: Γ) a := .var .here
abbrev v1 {a b : Ty} : Core (b :: a :: Γ) a := .var (.there .here)
abbrev v2 {a b c : Ty} : Core (c :: b :: a :: Γ) a := .var (.there (.there .here))
abbrev v3 {a b c d : Ty} : Core (d :: c :: b :: a :: Γ) a := .var (.there (.there (.there .here)))
abbrev two {a b c : Ty} (f : Core Γ (.fn a (.fn b c))) (x : Core Γ a) (y : Core Γ b) : Core Γ c :=
  .app (.app f x) y

def add : Core Γ (.fn .nat (.fn .nat .nat)) := .lam (.lam (.natRec v1 (.lam (.lam (.succ v0))) v0))
def pred : Core Γ (.fn .nat .nat) := .lam (.natRec .zero (.lam (.lam v1)) v0)
def sub : Core Γ (.fn .nat (.fn .nat .nat)) := .lam (.lam (.natRec v1 (.lam (.lam (.app pred v0))) v0))
def mul : Core Γ (.fn .nat (.fn .nat .nat)) := .lam (.lam (.natRec .zero (.lam (.lam (two add v0 v3))) v0))
def pow : Core Γ (.fn .nat (.fn .nat .nat)) :=
  .lam (.lam (.natRec (.succ .zero) (.lam (.lam (two mul v0 v3))) v0))
def le : Core Γ (.fn .nat (.fn .nat .prop)) := .lam (.lam (.eq (two sub v1 v0) .zero))
def lt : Core Γ (.fn .nat (.fn .nat .prop)) := .lam (.lam (two le (.succ v1) v0))
def dvd : Core Γ (.fn .nat (.fn .nat .prop)) := .lam (.lam (.ex .nat (.eq v1 (two mul v2 v0))))
def and : Core Γ (.fn .prop (.fn .prop .prop)) := .lam (.lam (.not (.imp v1 (.not v0))))
def or : Core Γ (.fn .prop (.fn .prop .prop)) := .lam (.lam (.imp (.not v1) v0))
def prime : Core Γ (.fn .nat .prop) :=
  .lam (two and (two le (.succ (.succ .zero)) v0)
    (.all .nat (.imp (two dvd v0 v1) (two or (.eq v0 (.succ .zero)) (.eq v0 v1)))))

def ifZero : Core Γ (.fn .nat (.fn .nat (.fn .nat .nat))) := .lam (.lam (.lam (.natRec v1 (.lam (.lam v2)) v2)))

def mod : Core Γ (.fn .nat (.fn .nat .nat)) :=
  .lam (.lam (.natRec .zero (.lam (.lam (.app (two ifZero
    (two add (two sub (.succ v0) v2) (two sub v2 (.succ v0))) .zero) (.succ v0)))) v1))

def div : Core Γ (.fn .nat (.fn .nat .nat)) :=
  .lam (.lam (.natRec .zero (.lam (.lam (.app (two ifZero (two mod (.succ v1) v2) (.succ v0)) v0))) v1))

def gcd : Core Γ (.fn .nat (.fn .nat .nat)) :=
  .lam (.lam (.natRec .zero (.lam (.lam (.app (two ifZero
    (two add (two mod v3 (.succ v1)) (two mod v2 (.succ v1))) (.succ v1)) v0))) (two add v1 v0)))

end Core

def Op.core {Γ : List Ty} : {a : Ty} → Op a → Core Γ a
  | _, add => Core.add
  | _, sub => Core.sub
  | _, mul => Core.mul
  | _, div => Core.div
  | _, mod => Core.mod
  | _, pow => Core.pow
  | _, gcd => Core.gcd
  | _, le => Core.le
  | _, lt => Core.lt
  | _, dvd => Core.dvd
  | _, prime => Core.prime
  | _, and => Core.and
  | _, or => Core.or

def Tm.expand {Γ : List Ty} {a : Ty} : Tm Op Γ a → Core Γ a
  | .var v => .var v
  | .app f x => .app f.expand x.expand
  | .lam t => .lam t.expand
  | .zero => .zero
  | .succ n => .succ n.expand
  | .natRec z s n => .natRec z.expand s.expand n.expand
  | .false => .false
  | .eq x y => .eq x.expand y.expand
  | .not p => .not p.expand
  | .imp p q => .imp p.expand q.expand
  | .all a p => .all a p.expand
  | .ex a p => .ex a p.expand
  | .un o x => .app o.core x.expand
  | .bin o x y => .app (.app o.core x.expand) y.expand

def Sentence.tree (φ : Sentence) : Tree := Plain.tree φ.expand

def Sentence.absurd : Sentence := .all .prop (.var .here)

theorem Sentence.not_absurd : ¬ absurd.Holds := fun h => h False

theorem Sentence.absurd_tree : absurd.tree = .pi (.sort .zero) (.bvar 0) := rfl

theorem Op.core_enc {Γ : List Ty} {a : Ty} (o : Op a) (σ : Nat → Nat) :
    (o.core (Γ := Γ)).enc σ = (o.core (Γ := [])).enc id := by
  cases o <;> simp [core, Core.add, Core.pred, Core.sub, Core.mul, Core.pow, Core.le, Core.lt, Core.dvd,
    Core.and, Core.or, Core.prime, Core.ifZero, Core.mod, Core.div, Core.gcd, Tm.enc, Var.index, underBinder]

theorem mod_rec (m n : Nat) :
    Nat.rec 0 (fun _ r => if r + 1 - n + (n - (r + 1)) = 0 then 0 else r + 1) m = m % n := by
  induction m with
  | zero => exact (Nat.zero_mod n).symm
  | succ m ih =>
    refine (congrArg (fun r => if r + 1 - n + (n - (r + 1)) = 0 then 0 else r + 1) ih).trans ?_
    show (if m % n + 1 - n + (n - (m % n + 1)) = 0 then 0 else m % n + 1) = (m + 1) % n
    conv => rhs; rw [← Nat.div_add_mod m n, Nat.add_assoc, Nat.mul_add_mod]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := Nat.mod_lt m hn
      by_cases h : m % n + 1 = n
      · rw [ite_eq_left (by omega), h, Nat.mod_self]
      · rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (a := m % n + 1) (by omega)]

theorem div_rec (m n : Nat) : Nat.rec 0 (fun k r => if (k + 1) % n = 0 then r + 1 else r) m = m / n := by
  induction m with
  | zero => exact (Nat.zero_div n).symm
  | succ m ih =>
    refine (congrArg (fun r => if (m + 1) % n = 0 then r + 1 else r) ih).trans ?_
    rw [Nat.succ_div]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split <;> rfl

theorem gcd_rec (m n : Nat) :
    Nat.rec 0 (fun k r => if m % (k + 1) + n % (k + 1) = 0 then k + 1 else r) (m + n) = Nat.gcd m n := by
  have key : ∀ b, b ≤ m + n → Nat.gcd m n ≤ b →
      Nat.rec (motive := fun _ => Nat) 0 (fun k r => if m % (k + 1) + n % (k + 1) = 0 then k + 1 else r) b =
        Nat.gcd m n := by
    intro b
    induction b with
    | zero => intro _ h; exact (Nat.le_zero.mp h).symm
    | succ b ih =>
      intro hb h
      show (if m % (b + 1) + n % (b + 1) = 0 then b + 1 else _) = _
      split
      · next h0 =>
        have hd : b + 1 ∣ Nat.gcd m n :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
        rcases Nat.eq_zero_or_pos (Nat.gcd m n) with hz | hp
        · have := Nat.gcd_eq_zero_iff.mp hz
          omega
        · exact Nat.le_antisymm (Nat.le_of_dvd hp hd) h
      · next h0 =>
        refine ih (by omega) (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h fun he => h0 ?_))
        have he : Nat.gcd m n = b + 1 := he
        rw [← he, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left m n),
          Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right m n)]
  refine key _ (Nat.le_refl _) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Nat.le_trans (Nat.gcd_le_left n hm) (Nat.le_add_right m n)

namespace Core

variable {Γ : List Ty} (ρ : Vals Γ)

local notation "V" => NoWord.eval

theorem eval_add : (add (Γ := Γ)).eval V ρ = fun (m n : Nat) => m + n := by
  funext m n
  show Nat.rec m (fun _ r => Nat.succ r) n = m + n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem eval_pred : (pred (Γ := Γ)).eval V ρ = Nat.pred := by
  funext n; cases n <;> rfl

theorem eval_sub : (sub (Γ := Γ)).eval V ρ = fun (m n : Nat) => m - n := by
  funext m n
  simp only [sub, Tm.eval, eval_pred]
  show Nat.rec m (fun _ r => Nat.pred r) n = m - n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.pred ih

theorem eval_mul : (mul (Γ := Γ)).eval V ρ = fun (m n : Nat) => m * n := by
  funext m n
  simp only [mul, Tm.eval, eval_add]
  show Nat.rec 0 (fun _ r => r + m) n = m * n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + m) ih

theorem eval_pow : (pow (Γ := Γ)).eval V ρ = fun (m n : Nat) => m ^ n := by
  funext m n
  simp only [pow, Tm.eval, eval_mul]
  show Nat.rec 1 (fun _ r => r * m) n = m ^ n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· * m) ih

theorem eval_le : (le (Γ := Γ)).eval V ρ = fun (m n : Nat) => m ≤ n := by
  funext m n
  simp only [le, Tm.eval, eval_sub]
  exact propext Nat.sub_eq_zero_iff_le

theorem eval_lt : (lt (Γ := Γ)).eval V ρ = fun (m n : Nat) => m < n := by
  funext m n
  simp only [lt, Tm.eval, eval_le]
  rfl

theorem eval_dvd : (dvd (Γ := Γ)).eval V ρ = fun (m n : Nat) => m ∣ n := by
  funext m n
  simp only [dvd, Tm.eval, eval_mul]
  rfl

theorem eval_and : (and (Γ := Γ)).eval V ρ = And := by
  funext p q
  exact propext ⟨fun h => Classical.byContradiction fun hn => h fun hp hq => hn ⟨hp, hq⟩, fun h k => k h.1 h.2⟩

theorem eval_or : (or (Γ := Γ)).eval V ρ = Or := by
  funext p q
  exact propext ⟨fun h => (Classical.em p).imp_right h, fun h hn => h.resolve_left hn⟩

theorem eval_prime : (prime (Γ := Γ)).eval V ρ = IsPrime := by
  funext p
  simp only [prime, Tm.eval, eval_and, eval_or, eval_le, eval_dvd]
  rfl

theorem eval_ifZero : (ifZero (Γ := Γ)).eval V ρ = fun (c x y : Nat) => if c = 0 then x else y := by
  funext c x y; cases c <;> rfl

theorem eval_mod : (mod (Γ := Γ)).eval V ρ = fun (m n : Nat) => m % n := by
  funext m n
  simp only [mod, Tm.eval, eval_add, eval_sub, eval_ifZero]
  exact mod_rec m n

theorem eval_div : (div (Γ := Γ)).eval V ρ = fun (m n : Nat) => m / n := by
  funext m n
  simp only [div, Tm.eval, eval_mod, eval_ifZero]
  exact div_rec m n

theorem eval_gcd : (gcd (Γ := Γ)).eval V ρ = fun (m n : Nat) => Nat.gcd m n := by
  funext m n
  simp only [gcd, Tm.eval, eval_add, eval_mod, eval_ifZero]
  exact gcd_rec m n

end Core

theorem Op.core_eval {Γ : List Ty} {a : Ty} (o : Op a) (ρ : Vals Γ) :
    o.core.eval NoWord.eval ρ = o.eval := by
  cases o
  · exact Core.eval_add _
  · exact Core.eval_sub _
  · exact Core.eval_mul _
  · exact Core.eval_div _
  · exact Core.eval_mod _
  · exact Core.eval_pow _
  · exact Core.eval_gcd _
  · exact Core.eval_le _
  · exact Core.eval_lt _
  · exact Core.eval_dvd _
  · exact Core.eval_prime _
  · exact Core.eval_and _
  · exact Core.eval_or _

theorem Tm.expand_eval {Γ : List Ty} {a : Ty} (t : Tm Op Γ a) (ρ : Vals Γ) :
    t.expand.eval NoWord.eval ρ = t.eval Op.eval ρ := by
  induction t <;> simp only [expand, eval, Op.core_eval, *]

theorem Sentence.expand_holds (φ : Sentence) : Plain.Holds φ.expand = φ.Holds := φ.expand_eval .nil

end Soulgem
