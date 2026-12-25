module

public import Soulgem.Checker.Infer.Redex
public import Soulgem.Checker.Infer.Prog
public import Soulgem.Checker.Infer.Frame
public import Soulgem.Checker.Evaluate.EvalappOk
public import Soulgem.Checker.Infer.ValTy

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table}

def inner : List Fn := [.infer, .typed, .inferapp, .check, .checkin, .lamok, .sort, .letv, .push, .pushvar, .owe,
  .base, .see]

def drivers : List Fn := [.record, .mark, .reset, .again, .owed, .bstep, .bform, .bgroup, .bplace, .bblock,
  .native, .nall, .nshut, .cred, .gate, .top]

def allFn : List Fn := (List.range 140).map Fn.ofNat

def outer : List Fn := allFn.filter fun f => !(inner ++ drivers).contains f

section
variable (m : Mem) (G : Ghost)

structure CtxOk (n : Nat) (E τ : Nat → Nat) (I : Nat) : Prop where
  lt : n + 1 < border
  inst : (G.inst I).isSome
  lt32 : I < 2 ^ 32
  is : ∀ i < n, Is m (E i) ∧ Is m (τ i)
  val : ∀ i < n, rd m .cx (n - i) % 2 ^ 32 = E i
  ty : ∀ i < n, rd m .tc (n - i) % 2 ^ 32 = τ i
  vals : ∀ i ≤ n, ∃ E', G.hist (rd m .cx (n - i) / 2 ^ 32) = some (E', I) ∧ ∀ j, i + j < n → E' j = E (i + j)
  tys : ∀ i ≤ n, ∃ E', G.hist (rd m .tc (n - i) / 2 ^ 32) = some (E', I) ∧ E' (2 * (n - i)) = 0 ∧
    ∀ j, i + j < n → E' (2 * j) = τ (i + j) ∧ E' (2 * j + 1) = E (i + j)

structure TyFrame (g : Nat) (M : Nat → Prop) (E : Nat → Nat) (J : Nat) : Prop where
  frame : Frame m G g M E J
  high : ∀ i, M i → border + i < g
  lt32 : J < 2 ^ 32
  lo : border < g
  hi : g ≤ 2 ^ 31

structure SI (B : Blocks Φ) [Stat B] [Tabs B] (m' : Mem) (G' : Ghost) (F sp : Nat) : Prop where
  step : Step m G B m' G' F
  tc : ∀ i < F, rd m' .tc i = rd m .tc i
  kept : ∀ i, border ≤ i → i < sp → i < 2 ^ 32 → rd m' .cx i = rd m .cx i
  pairs : Pairs m m'
  me : rd m' .gl 9 = rd m .gl 9
  seen : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t

end

section
variable (B : Blocks Φ) [Stat B] [Tabs B] (P : Fn → Stmt) (k : Nat)

def TermSpec (f : Fn) (pre : Mem → Nat → Prop) (args : Nat → Nat → Nat → List Nat)
    (Q : Mem → Ghost → Nat → Nat → Named B → Tree → Prop) : Prop :=
  ∀ m G t tt n E τ I sp, Inv m G B → G.term t = some tt → pre m t → (∀ i, tt.reads i → i < n) →
    rd m .gl 9 = I → CtxOk m G n E τ I → border ≤ sp → sp ≤ 2 ^ 31 →
    Runs P k f (args t (n + 1) sp) m fun m' r => ∃ G', SI m G B m' G' (n + 1) sp ∧ Is m' r ∧
      Got m' G' B n E τ I tt fun N => Q m' G' N r

def InferSpec : Prop := TermSpec B P k .infer (fun _ _ => True) (fun t F sp => [t, F, sp]) HasTy

def SortSpec : Prop := TermSpec B P k .sort (fun _ _ => True) (fun t F sp => [t, F, sp]) fun m G _ => HasSort m G

def InferappSpec : Prop := TermSpec B P k .inferapp (fun m t => rd m .nd t < 2 ^ 62 ∨ rd m .nd t / 2 ^ 58 = 50)
  (fun t F sp => [t, F, sp]) HasTy

def TyKey (m : Mem) (G : Ghost) (t : Nat) (tt : Tree) (k n : Nat) (E τ : Nat → Nat) (I : Nat) : Prop :=
  ∃ E' I', G.hist k = some (E', I') ∧ if rd m .mk t % 2 ^ 31 = 0 then I' = I ∨ ∀ ps us, tt.instL ps us = tt
    else I' = I ∧ from_ m t ≤ n ∧ E' (2 * (n - from_ m t)) = 0 ∧ ∀ i, i < n → from_ m t ≤ i →
      typesOf E' (from_ m t) i = τ i ∧ valsOf E' (from_ m t) i = E i

def TypedSpec : Prop := ∀ m G t tt n E τ I sp key row, Inv m G B → G.term t = some tt →
  rd m .nd t / 2 ^ 58 ≠ 48 → (rd m .nd t / 2 ^ 62 = 1 → rd m .mk t % 2 ^ 31 = 0) → (∀ i, tt.reads i → i < n) →
  rd m .gl 9 = I → CtxOk m G n E τ I → border ≤ sp → sp ≤ 2 ^ 31 → TyKey m G t tt key n E τ I →
  Runs P k .typed [t, n + 1, sp, key, row] m fun m' r => ∃ G', SI m G B m' G' (n + 1) sp ∧ Is m' r ∧
    Got m' G' B n E τ I tt fun N => HasTy m' G' N r

def LamokSpec : Prop := ∀ m G t tt n E τ I sp, Inv m G B → G.term t = some tt → (∀ i, tt.reads i → i < n) →
  rd m .gl 9 = I → CtxOk m G n E τ I → border ≤ sp → sp ≤ 2 ^ 31 →
  Runs P k .lamok [t, n + 1, sp] m fun m' r => ∃ G', SI m G B m' G' (n + 1) sp ∧
    Got m' G' B n E τ I tt (fun _ W s => W.IsTyped s) ∧ Is m' r ∧
      (Ground m' r → Got m' G' B n E τ I tt fun _ => ArrTy m' G' r (lamsOf tt))

def CheckSpec : Prop := ∀ m G t tt n E τ I D sp, Inv m G B → G.term t = some tt → (∀ i, tt.reads i → i < n) →
  rd m .gl 9 = I → CtxOk m G n E τ I → Is m D → border ≤ sp → sp ≤ 2 ^ 31 →
  Runs P k .check [t, n + 1, D, sp] m fun m' _ => ∃ G', SI m G B m' G' (n + 1) sp ∧
    Got m' G' B n E τ I tt fun N => HasAll N fun W T => Fill m' G' W D T

def CheckinSpec : Prop := ∀ m G t tt n E τ I s ss g E₂ J, Inv m G B → G.term t = some tt → (∀ i, tt.reads i → i < n) →
  rd m .gl 9 = I → CtxOk m G n E τ I → G.term s = some ss → TyFrame m G g ss.reads E₂ J →
  Runs P k .checkin [t, n + 1, s, g, J] m fun m' _ => ∃ G', SI m G B m' G' (n + 1) g ∧
    Got m' G' B n E τ I tt fun N => HasAll N (Cl m' G' ss E₂ J)

def PushSpec : Prop := ∀ m G n E τ I y D, Inv m G B → rd m .gl 9 = I → CtxOk m G n E τ I → Is m y → Is m D →
  Runs P k .push [n + 1, y, D] m fun m' _ => ∃ G', (∀ sp, SI m G B m' G' (n + 1) sp) ∧
    CtxOk m' G' (n + 1) (pushN y E) (pushN D τ) I

def PushvarSpec : Prop := ∀ m G A tt n E τ I sp, Inv m G B → G.term A = some tt → (∀ i, tt.reads i → i < n) →
  rd m .gl 9 = I → CtxOk m G n E τ I → border ≤ sp → sp ≤ 2 ^ 31 →
  Runs P k .pushvar [A, n + 1, sp] m fun m' y => ∃ G' D, SI m G B m' G' (n + 1) sp ∧ Is m' y ∧ Is m' D ∧
    VarV m' y D n ∧ Ok (B := B) m' G' (Cl m' G' tt E I) D ∧
    CtxOk m' G' (n + 1) (pushN y E) (pushN D τ) I

def LetvSpec : Prop := ∀ m G A v tA tv n E τ I sp, Inv m G B → G.term A = some tA → G.term v = some tv →
  (∀ i, tA.reads i → i < n) → (∀ i, tv.reads i → i < n) →
  rd m .gl 9 = I → CtxOk m G n E τ I → border ≤ sp → sp ≤ 2 ^ 31 →
  Runs P k .letv [A, v, n + 1, sp] m fun m' _ => ∃ G' y D x, SI m G B m' G' (n + 1) sp ∧ Is m' D ∧ Is m' x ∧
    Got m' G' B n E τ I tA (fun _ => HasSort m' G' x) ∧ Ok (B := B) m' G' (Cl m' G' tA E I) D ∧
    Got m' G' B n E τ I tv (fun N => HasAll N fun W T => Fill m' G' W D T) ∧
    Ok (B := B) m' G' (Cl m' G' tv E I) y ∧
    CtxOk m' G' (n + 1) (pushN y E) (pushN D τ) I

def OweSpec : Prop := ∀ m G a b, Inv m G B → Is m a → Is m b →
  Runs P k .owe [a, b] m fun m' _ => (∀ F sp, SI m G B m' G F sp) ∧ (Owed m' G B → PairOk m' G B a b)

def WhnfSpec : Prop := ∀ m G v sp, Inv m G B → Is m v → border ≤ sp → sp ≤ 2 ^ 31 →
  Runs P k .whnf [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 →
    (kind m v = 11 → r = v) ∧ Ok (B := B) m' G' (fun W s => Fill m' G' W v s) r)

def TypeofSpec : Prop := ∀ m G v sp, Inv m G B → Is m v → border ≤ sp → sp ≤ 2 ^ 31 →
  Runs P k .typeof [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Is m' r ∧ TypeOfOk m' G' B v r)

def SeeSpec : Prop := ∀ m G t tt I, Inv m G B → G.term t = some tt → rd m .gl 9 = I → (G.inst I).isSome →
  (rd m .nd t / 2 ^ 58 = 50 ∨ rd m .nd t / 2 ^ 58 = 49 ∨ 52 ≤ rd m .nd t / 2 ^ 58) →
  Runs P k .see [t] m fun m' _ => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧
    ((∀ S i e, tt = .proj S i e → Stat.seen B m' G' I e) → Stat.seen B m' G' I tt)

def ImaxSpec : Prop := ∀ m G a b, Inv m G B → Is m a → Is m b →
  Runs P k .imax [a, b] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ Is m' r ∧
    ∀ l₁ l₂, SortV m' G' a l₁ → SortV m' G' b l₂ → ∃ l, SortV m' G' r l ∧ LevelEq (.imax l₁ l₂) l

def ContySpec : Prop := ∀ m G a l c us, Inv m G B → G.con a l = some (c, us) → a < 2 ^ 31 → l < 2 ^ 32 →
  Runs P k .conty [a, l] m fun m' r => ∃ G' ps A, (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    G'.inst r = some (ps, us) ∧ us.length = ps.length ∧ Φ.typeOf c = some (ps, A) ∧
    G'.term (rd m' .ct (rd m' .ci a)) = some A ∧ (∀ i, ¬ A.reads i)

def ProjtySpec : Prop := ∀ m G a S i v T sp, Inv m G B → G.name a = some S → a < 2 ^ 32 → i < 2 ^ 32 → Is m v → Is m T →
  border ≤ sp → sp ≤ 2 ^ 31 → Runs P k .projty [a, i, v, T, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Is m' r ∧
    ∀ (W : Named B) n s, (∃ u, Fill m' G' W v u ∧ W.Red s u) → HasTy m' G' n T W s → W.Sat s → s.Below n →
      HasTy m' G' n r W (.proj S i s)

def ImaxLevel : Prop := ∀ m G a b x y u v, Inv m G B → G.leaf 1 a x = some (.sort u) → G.leaf 1 b y = some (.sort v) →
  Runs P k .lnode [3, a, b] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    ∃ w, (∀ z, G'.leaf 1 r z = some (.sort w)) ∧ LevelEq (.imax u v) w

def SuccLevel : Prop := ∀ m G a x u, Inv m G B → G.leaf 1 a x = some (.sort u) →
  Runs P k .lnode [0, a, 0] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    ∃ w, (∀ z, G'.leaf 1 r z = some (.sort w)) ∧ LevelEq (.succ u) w

def DomSpec : Prop := ∀ m G v sp, Inv m G B → Is m v → kind m v = 6 ∨ kind m v = 7 → sp ≤ 2 ^ 31 →
  Runs P k .dom [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Is m' r ∧ DomV m' G' B v r ∧ BindV m' G' B (kind m v - 5) v

def CodSpec : Prop := ∀ m G v y sp, Inv m G B → Is m v → kind m v = 6 ∨ kind m v = 7 → Is m y → sp ≤ 2 ^ 31 →
  Runs P k .cod [v, y, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Is m' r ∧ BodV m' G' B v y r

structure Helpers : Prop where
  whnf : WhnfSpec B P k
  imaxl : ImaxLevel B P k
  succl : SuccLevel B P k
  dom : DomSpec B P k
  cod : CodSpec B P k
  conty : ContySpec B P k
  see : SeeSpec B P k

structure Infers : Prop where
  infer : InferSpec B P k
  typed : TypedSpec B P k
  inferapp : InferappSpec B P k
  check : CheckSpec B P k
  checkin : CheckinSpec B P k
  lamok : LamokSpec B P k
  sort : SortSpec B P k
  letv : LetvSpec B P k
  push : PushSpec B P k
  pushvar : PushvarSpec B P k
  owe : OweSpec B P k

def ConstLaw : Prop := ∀ c ps A ls, Φ.typeOf c = some (ps, A) → ls.length = ps.length →
  Typed B (.const c ls) (A.instL ps ls)

end

variable {B : Blocks Φ} [Stat B] [Tabs B] {P : Fn → Stmt} {m m' m'' : Mem} {G G' G'' : Ghost} {W : Named B}
  {n I F F' sp sp' k : Nat} {E τ : Nat → Nat} {tt : Tree}

macro "vals" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| evloc $[$l]?)

theorem SI.refl (h : Inv m G B) (F sp : Nat) : SI m G B m G F sp :=
  ⟨.refl h F, fun _ _ => rfl, fun _ _ _ _ => rfl, .refl m, rfl, fun _ _ => id⟩

theorem SI.trans (h : SI m G B m' G' F sp) (h' : SI m' G' B m'' G'' F' sp') (hF : F ≤ F') (hs : sp ≤ sp') :
    SI m G B m'' G'' F sp where
  step := h.step.trans h'.step hF
  tc i hi := (h'.tc i (Nat.lt_of_lt_of_le hi hF)).trans (h.tc i hi)
  kept i a b c := (h'.kept i a (Nat.lt_of_lt_of_le b hs) c).trans (h.kept i a b c)
  pairs := h.pairs.trans h'.pairs
  me := h'.me.trans h.me
  seen I t := h'.seen I t ∘ h.seen I t

theorem SI.mono (h : SI m G B m' G' F sp) (hF : F' ≤ F) : SI m G B m' G' F' sp :=
  { h with step := h.step.mono hF, tc := fun i hi => h.tc i (Nat.lt_of_lt_of_le hi hF) }

theorem SI.of (S : Step m G B m' G' F) (a : Apart own (8 :: 9 :: Stat.gls B) m m') (k : ∀ i, border ≤ i → i < sp → rd m' .cx i = rd m .cx i) :
    SI m G B m' G' F sp where
  step := S
  tc i _ := a.1 .tc (by decide) (by decide) i
  kept i a b _ := k i a b
  pairs := by
    have e := a.2 8 (by simp) (by decide)
    exact ⟨Nat.le_of_eq e.symm, fun j _ => ⟨a.1 .oa (by decide) (by decide) j, a.1 .ob (by decide) (by decide) j⟩⟩
  me := a.2 9 (by simp) (by decide)
  seen _ _ := Stat.keep S.grow S.epoch fun i hi => a.2 i (by simp [hi]) (Stat.high i hi).2

theorem SI.high (S : Step m G B m' G' sp) (a : Apart own (8 :: 9 :: Stat.gls B) m m') (hF : F ≤ sp) : SI m G B m' G' F sp :=
  .of (S.mono hF) a fun i _ h => S.cx i h

theorem SI.all (S : ∀ F, Step m G B m' G' F) (a : Apart own (8 :: 9 :: Stat.gls B) m m') : SI m G B m' G' F sp :=
  .of (S F) a fun i _ _ => (S (i + 1)).cx i (Nat.lt_succ_self i)

theorem CtxOk.step (h : CtxOk m G n E τ I) (S : SI m G B m' G' F sp) (hF : n + 1 ≤ F) : CtxOk m' G' n E τ I := by
  have K := S.step.grow
  have c : ∀ i, rd m' .cx (n - i) = rd m .cx (n - i) := fun i => S.step.cx _ (by omega)
  have t : ∀ i, rd m' .tc (n - i) = rd m .tc (n - i) := fun i => S.tc _ (by omega)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.inst
  exact {
    lt := h.lt
    inst := by rw [K.ghost.inst hx]; rfl
    lt32 := h.lt32
    is := fun i hi => (h.is i hi).imp K.is K.is
    val := fun i hi => by rw [c]; exact h.val i hi
    ty := fun i hi => by rw [t]; exact h.ty i hi
    vals := fun i hi => by obtain ⟨E', h1, h2⟩ := h.vals i hi; exact ⟨E', by rw [c]; exact K.ghost.hist h1, h2⟩
    tys := fun i hi => by obtain ⟨E', h1, h2⟩ := h.tys i hi; exact ⟨E', by rw [t]; exact K.ghost.hist h1, h2⟩ }

theorem CtxOk.frame (h : CtxOk m G n E τ I) {M : Nat → Prop} (hM : ∀ i, M i → i < n) : Frame m G (n + 1) M E I where
  pos := Nat.succ_pos n
  var i hi := by
    have hi := hM i hi
    rw [Nat.add_sub_cancel]
    obtain ⟨E', h1, h2⟩ := h.vals i (Nat.le_of_lt hi)
    exact ⟨by omega, h.val i hi, (h.is i hi).1, E', h1, fun j hj => h2 j (hM _ hj)⟩
  top := by
    rw [Nat.add_sub_cancel]
    obtain ⟨E', h1, h2⟩ := h.vals 0 (Nat.zero_le _)
    exact ⟨E', h1, fun j hj => (h2 j (by have := hM j hj; omega)).trans (by rw [Nat.zero_add])⟩

theorem TyFrame.mono {g J : Nat} {M M' : Nat → Prop} (h : TyFrame m G g M E J) (hM : ∀ i, M' i → M i) :
    TyFrame m G g M' E J :=
  ⟨h.frame.mono hM, fun i hi => h.high i (hM i hi), h.lt32, h.lo, h.hi⟩

theorem TyFrame.step {g J : Nat} {M : Nat → Prop} (h : TyFrame m G g M E J) (S : SI m G B m' G' F sp) (hs : g ≤ sp) :
    TyFrame m' G' g M E J := by
  have K := S.step.grow
  have lo := h.lo
  have hi := h.hi
  refine ⟨⟨h.frame.pos, fun i hM => ?_, ?_⟩, h.high, h.lt32, h.lo, h.hi⟩
  · obtain ⟨h1, h2, h3, E', h4, h5⟩ := h.frame.var i hM
    have := h.high i hM
    rw [S.kept _ (by omega) (by omega) (by omega)]
    exact ⟨h1, h2, K.is h3, E', K.ghost.hist h4, h5⟩
  · obtain ⟨E', h4, h5⟩ := h.frame.top
    rw [S.kept _ (by omega) (by omega) (by omega)]
    exact ⟨E', K.ghost.hist h4, h5⟩

theorem Got.step {P P' : Nat → Named B → Tree → Prop} (S : SI m G B m' G' F sp) (hI : Inv m G B) (c : CtxOk m G n E τ I)
    (hr : ∀ i, tt.reads i → i < n) (h : Got m G B n E τ I tt P) (hP : ∀ N W s, P N W s → P' N W s) :
    Got m' G' B n E τ I tt P' := ⟨S.seen _ _ h.1,
  fun N hN => (h.2 N hN).fwd S.step.grow hI.vals S.pairs c.inst (fun i hi => c.is i (hr i hi)) (hP N)⟩

theorem Runs.spares {S : List Fn} {cs : List Col} {gs : List Nat} {n : Nat} {f : Fn} {as : List Nat} {Q : Mem → Nat → Prop} (h : Runs P n f as m Q)
    (hS : Spares P S cs gs) (hf : f ∈ S) : Runs P n f as m fun m' r => Q m' r ∧ Apart cs gs m m' :=
  wp_and h (wp_spares hS (hS f hf).1 (hS f hf).2)

theorem Runs.apart {f : Fn} {as : List Nat} {Q : Mem → Nat → Prop} (h : Runs P k f as m Q)
    (hS : Spares P outer own (8 :: 9 :: Stat.gls B)) (hf : f ∈ outer := by decide) :
    Runs P k f as m fun m' r => Q m' r ∧ Apart own (8 :: 9 :: Stat.gls B) m m' := h.spares hS hf

theorem EvalSpec.to (h : EvalSpec B P k .eval) (hP : Spares P outer own (8 :: 9 :: Stat.gls B)) {t : Nat} (hI : Inv m G B)
    (ht : G.term t = some tt) (hr : ∀ i, tt.reads i → i < n) (c : CtxOk m G n E τ I) (hs : border ≤ sp)
    (hsp : sp ≤ 2 ^ 31) (hi : I < 2 ^ 32) : Runs P k .eval [t, n + 1, I, sp] m fun m' r => ∃ G',
      SI m G B m' G' (n + 1) sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r := by
  have hF := c.lt
  refine wp_mono ((h m G t tt (n + 1) I sp E hI ht (c.frame hr) (by omega) hsp hi).apart hP) ?_
  rintro m' l ⟨⟨G', S, k, h⟩, a⟩
  exact ⟨G', .of S a (k hF hs), h⟩

end Soulgem.R
