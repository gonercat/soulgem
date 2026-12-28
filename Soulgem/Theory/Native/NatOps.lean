module

public import Soulgem.Judge.Cert
public import Soulgem.Judge.Facts
public import Soulgem.Checker.Equality.World1
public import Soulgem.Theory.Typing.Literals

/-! The native operations on numbers, the numbers of a file, their order, and the two tests. Soulgem/Theory/Native/Rows.lean has the operations. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {S : Set Name}

namespace Tree

abbrev z : Tree := .atom 2 nat
abbrev bl : Bool → Tree
  | true => .const `Bool.true []
  | false => .const `Bool.false []
@[simp] theorem bl_sub (v : Bool) (s : Nat × Tree → Tree) : (bl v).sub s = bl v := by cases v <;> rfl
abbrev op₂ (c : Name) (a b : Tree) : Tree := app₂ (.const c []) a b
abbrev app₃ (f a b c : Tree) : Tree := .app (app₂ f a b) c

end Tree

def Num₂ (B : Judge Φ) (S : Set Name) (op : Tree) (f : Nat → Nat → Nat) : Prop :=
  ∀ m n, Cv B S [] (app₂ op (num m) (num n)) (num (f m n))

def Bool₂ (B : Judge Φ) (S : Set Name) (op : Tree) (f : Nat → Nat → Bool) : Prop :=
  ∀ m n, Cv B S [] (app₂ op (num m) (num n)) (bl (f m n))

macro "rws" : tactic =>
  `(tactic| repeat' first | exact .refl _ | exact .of (by assumption) | apply Rw.app)

macro "row " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " using " t:term : tactic =>
  `(tactic| simpa [Tree.sub, at_, $ls,*] using $t)

theorem always_app {f a A C : Tree} (h1 : Always B f (.pi A C)) (h2 : Always B a A) (hC : C.inst a = C) : Always B (.app f a) C :=
  ⟨⟨fun _ hx => .inl (h1.1.atoms (.inr hx)), fun w hw c hc => h1.1.consts w (fun c hc => hw c (.inl hc)) c (.inr hc)⟩, fun w hw =>
    have ⟨s1, s2⟩ := World.sat_app.mp hw; hC ▸ World.HasType.app (h1.2 w s1) (h2.2 w s2)⟩

theorem nat_typed (hL : LitExpand B) (hz : Always B Tree.zero nat) (hs : Always B (.const `Nat.succ []) (.pi nat nat)) (k : Nat) :
    Always B (.lit (.nat k)) nat := by
  have h : Always B (natTree k) nat := by
    induction k with
    | zero => exact hz
    | succ k ih => exact always_app hs ih rfl
  obtain ⟨-, p1, p2⟩ := Φ.plain_expand (.nat k)
  have hc := lit_consts Φ (.nat k) p1
  refine ⟨⟨fun _ hx => hx, fun w hw => h.1.consts w (hc ▸ hw)⟩, fun w hw => ?_⟩
  have t := h.2 w ⟨hc ▸ hw.1, fun x hx => by have : x ∈ (∅ : Set _) := p2 ▸ hx; exact this.elim⟩
  exact Judge.Lawful.term (Judge.Lawful.symm (hL w (.nat k) (.inr (.inl ⟨_, t⟩)))) t

structure Nums (B : Judge Φ) (S : Set Name) : Prop where
  facts : B.Facts
  zero : Always B Tree.zero nat
  succ : Always B (.const `Nat.succ []) (.pi nat nat)
  decl : ∀ w : World B, w.Declares S → w.Declares {Φ.home `Nat.zero, Φ.home `Nat.succ}

/-- `L a b` says `a < b`; `P` and `Q` prove `a < a + 1` and `a < b + 1` from `a < b`. -/
structure LtCert (B : Judge Φ) (S : Set Name) (L P Q : Tree) : Prop where
  closed : L.atoms = ∅ ∧ P.atoms = ∅ ∧ Q.atoms = ∅
  base : NTy B S [nat] (.app P x) (app₂ L x (Tree.succ x))
  step : NTy B S [nat, nat, app₂ L x y] (app₃ Q x y (.atom 2 (app₂ L x y))) (app₂ L x (Tree.succ y))

namespace Nums

variable (h : Nums B S)
include h

theorem num (k : Nat) : NTy B S [] (num k) nat :=
  .of_always (nat_typed h.facts.lit h.zero h.succ k) (by simp [Covers, Tree.atoms])
    fun w hw c hc => h.decl w hw c (RecCert.num_consts Φ k hc)

theorem zero_num : Cv B S [] Tree.zero (Tree.num 0) := fun w hw =>
  Judge.Lawful.symm (h.facts.lit w (.nat 0) (.inl (.inl ⟨_, h.num 0 w hw⟩)))

theorem succ_num (k : Nat) : Cv B S [] (Tree.succ (Tree.num k)) (Tree.num (k + 1)) := fun w hw => by
  have h1 := h.facts.lit w (.nat (k + 1)) (.inl (.inl ⟨_, h.num (k + 1) w hw⟩))
  have ⟨h2, h3⟩ := Judge.Lawful.app_parts (World.right h1)
  exact Judge.Lawful.symm (Judge.Lawful.trans h1 (Judge.Lawful.app_eq (World.right h1) (Judge.Lawful.refl (.inl h2))
    (Judge.Lawful.symm (h.facts.lit w (.nat k) (.inr (.inl h3))))))

theorem lt_proof {L P Q : Tree} (l : LtCert B S L P Q) {a b : Nat} (hab : a < b) :
    ∃ q, NTy B S [] q (app₂ L (Tree.num a) (Tree.num b)) := by
  obtain ⟨c1, c2, c3⟩ := l.closed
  induction hab with
  | refl =>
    have := h.succ_num a
    have h1 := l.base.inst (Us := []) [Tree.num a] (by simpa [Tree.sub] using h.num a)
    exact ⟨_, NTy.rw (by row [sub_closed c1, sub_closed c2] using h1) (by rws)⟩
  | @step b _ ih =>
    obtain ⟨q, hq⟩ := ih
    have := h.succ_num b
    have h1 := l.step.inst (Us := []) [Tree.num a, Tree.num b, q]
      (by simpa [Tree.sub, at_, sub_closed c1] using ⟨h.num a, h.num b, hq⟩)
    exact ⟨_, NTy.rw (by row [sub_closed c1, sub_closed c3] using h1) (by rws)⟩

end Nums

structure CmpCert (B : Judge Φ) (S : Set Name) (op : Tree) (zz zs sz : Bool) : Prop where
  closed : op.atoms = ∅
  zz : Cv B S [] (app₂ op Tree.zero Tree.zero) (bl zz)
  zs : Cv B S [nat] (app₂ op Tree.zero (succ x)) (bl zs)
  sz : Cv B S [nat] (app₂ op (succ x) Tree.zero) (bl sz)
  ss : Cv B S [nat, nat] (app₂ op (succ x) (succ y)) (app₂ op x y)

theorem CmpCert.value {op : Tree} {zz zs sz : Bool} (h : CmpCert B S op zz zs sz) (hc : Nums B S)
    {f : Nat → Nat → Bool} (h0 : f 0 0 = zz) (h1 : ∀ n, f 0 (n + 1) = zs) (h2 : ∀ n, f (n + 1) 0 = sz)
    (h3 : ∀ m n, f (m + 1) (n + 1) = f m n) : Bool₂ B S op f := by
  have z0 := hc.zero_num
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero => rw [h0]; exact (h.zz.symm.rw (.app (.app (.refl _) (.of z0)) (.of z0))).symm
    | succ n =>
      have e : Cv B S [] (app₂ op Tree.zero (succ (num n))) (bl zs) := by
        row [sub_closed h.closed] using
          h.zs.inst (Us := []) [num n] (by simpa [Tree.sub] using hc.num n)
      rw [h1]
      exact (e.symm.rw (.app (.app (.refl _) (.of z0)) (.of (hc.succ_num n)))).symm
  | succ m ih =>
    intro n
    cases n with
    | zero =>
      have e : Cv B S [] (app₂ op (succ (num m)) Tree.zero) (bl sz) := by
        row [sub_closed h.closed] using
          h.sz.inst (Us := []) [num m] (by simpa [Tree.sub] using hc.num m)
      rw [h2]
      exact (e.symm.rw (.app (.app (.refl _) (.of (hc.succ_num m))) (.of z0))).symm
    | succ n =>
      have e : Cv B S [] (app₂ op (succ (num m)) (succ (num n))) (app₂ op (num m) (num n)) := by
        row [sub_closed h.closed] using h.ss.inst (Us := []) [num m, num n]
          (by simpa [Tree.sub, at_] using ⟨hc.num m, hc.num n⟩)
      rw [h3]
      exact ((e.symm.rw (.app (.app (.refl _) (.of (hc.succ_num m))) (.of (hc.succ_num n)))).symm).trans
        (ih n)

end Soulgem
