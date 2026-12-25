module

public import Soulgem.Checker.Infer.ContextOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k n I F sp g J : Nat} {m m' : Mem} {G G' : Ghost}
  {E E₂ τ : Nat → Nat} {tt ss A b : Tree} {W : Named B} {t v r r' x : Nat} {P Q : Named B → Tree → Prop} {M : Nat → Prop}

structure Outs0 (B : Blocks Φ) [Stat B] [Tabs B] (X : Fn → Stmt) : Prop where
  hosts : Hosts B
  spares : Spares (IP X) outer own (8 :: 9 :: Stat.gls B)
  inside : ∀ j, Inside B (IP X) j
  outside : ∀ j, Outside B (IP X) j
  help : ∀ j, Helpers B (IP X) j
  const : ConstLaw B
  lit : ∀ {m G I l}, Stat.seen B m G I (.lit l) → ∀ w : World B, w.Sat (.lit l) → w.IsTyped (.lit l)
  leaf : ∀ {m G c a b t}, Inv m G B → c = 2 ∨ c = 3 ∨ c = 4 → rd m .gl (c + 14) ≠ 0 → G.leaf c a b = some t → t.Closed →
    rd m .gl (c + 14) < 2 ^ 32 ∧ ∃ T, G.con (rd m .gl (c + 14)) 0 = some (T, []) ∧ TyOnly B t (.const T [])
  zero : ∀ {m G b t}, Inv m G B → G.leaf 1 0 b = some t → t = .sort .zero
  struct : ∀ {m G a S}, Inv m G B → G.name a = some S → rd m .rr (rd m .ci a * 4) = 0 → rd m .rr (rd m .ci a * 4 + 1) ≠ 0 →
    ∃ k, G.name (rd m .rr (rd m .ci a * 4 + 1) - 1) = some k ∧ rd m .rr (rd m .ci a * 4 + 1) - 1 < 2 ^ 31 ∧
      ProjLaw B S k (rd m .rr (rd m .ci a * 4 + 2)) (rd m .rr (rd m .ci a * 4 + 3) % 2 = 1)

structure Outs (B : Blocks Φ) [Stat B] [Tabs B] (X : Fn → Stmt) : Prop extends Outs0 B X where
  imax : ∀ j, ImaxSpec B (IP X) j
  typeof : ∀ j, TypeofSpec B (IP X) j
  projty : ∀ j, ProjtySpec B (IP X) j

theorem node_lam (T : TermOk m G t tt) (N : NodeX m G t tt) (h : rd m .nd t / 2 ^ 62 = 1) : ∃ A b, tt = .lam A b ∧
    G.term (fnOf (rd m .nd t)) = some A ∧ G.term (argOf (rd m .nd t)) = some b := by
  cases T.node with
  | lam _ h1 =>
    cases N with
    | lam _ h3 => exact ⟨_, _, rfl, h3, h1⟩
  | _ => omega

theorem node_pi (T : TermOk m G t tt) (N : NodeX m G t tt) (h : rd m .nd t / 2 ^ 62 = 2) : ∃ A b, tt = .pi A b ∧
    G.term (fnOf (rd m .nd t)) = some A ∧ G.term (argOf (rd m .nd t)) = some b := by
  cases T.node with
  | pi _ h1 =>
    cases N with
    | pi _ h3 => exact ⟨_, _, rfl, h3, h1⟩
  | _ => omega

theorem node_letE (T : TermOk m G t tt) (N : NodeX m G t tt) (h : rd m .nd t / 2 ^ 58 = 51) : ∃ A v b, tt = .letE A v b ∧
    G.term (part m t 0) = some A ∧ G.term (part m t 1) = some v ∧ G.term (part m t 2) = some b := by
  cases T.node with
  | letE _ h1 h2 =>
    cases N with

    | letE _ h3 => exact ⟨_, _, _, rfl, h3, h1, h2⟩
  | _ => omega

theorem node_var (T : TermOk m G t tt) (h : rd m .nd t / 2 ^ 58 = 48) : tt = .bvar (idxOf (rd m .nd t)) := by
  cases T.node with
  | bvar => rfl
  | _ => omega

theorem HasTy.sort (R : Rows m G B) {s : Tree} (h : HasTy m G n r W s) (hk : kind m r = 1) : HasSort m G r W s := by
  obtain ⟨T, f, -, -, h2⟩ := h.fill (by omega)
  cases f with
  | leaf _ _ h3 =>
    rw [hk] at h3
    obtain ⟨l, rfl⟩ := R.sorts _ _ _ h3
    exact ⟨l, ⟨hk, h3⟩, h2⟩
  | clo _ h => omega
  | _ => omega

theorem HasTy.whnf {s : Tree} (h : HasTy m G n r W s) (h1 : kind m r = 11 → r' = r)
    (h2 : Ok (B := B) m G (fun W s => Fill m G W r s) r') : HasTy m G n r' W s := by
  by_cases hk : kind m r = 11
  · rwa [h1 hk]
  · obtain ⟨T, h3, s3, b3, h4⟩ := h.fill hk
    obtain ⟨u, h5, h6⟩ := h2.2 W T h3 (h4.good s3)
    exact .inl ⟨u, h5, h6.1.sat s3, b3.supp h6.1, h4.red s3 h6⟩

theorem jd_var {i : Nat} : Jd m G B n E τ I (.bvar i) (HasTy m G n (τ i)) := by
  intro _ ps us _ W ρ he _
  obtain ⟨T, h1, h2, h3, h4⟩ := (he.entry i rfl).ty
  exact .inl ⟨T, h1, h3, h4, h2⟩

theorem Ok.step (S : SI m G B m' G' F sp) (hI : Inv m G B) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n)
    (h : Ok (B := B) m G (Cl m G tt E I) v) : Ok (B := B) m' G' (Cl m' G' tt E I) v :=
  h.fwd S.step.grow hI.vals fun _ _ hs => hs.back S.step.grow hI.vals c.inst fun i hi => (c.is i (hr i hi)).1

theorem TyFrame.back (f : TyFrame m G g ss.reads E₂ J) (S : SI m G B m' G' F sp) (hI : Inv m G B) {s : Tree}
    (h : Cl m' G' ss E₂ J W s) : Cl m G ss E₂ J W s :=
  h.back S.step.grow hI.vals (f.frame.inst hI) f.frame.is

theorem Ok.stepT (f : TyFrame m G g ss.reads E₂ J) (S : SI m G B m' G' F sp) (hI : Inv m G B)
    (h : Ok (B := B) m G (Cl m G ss E₂ J) v) : Ok (B := B) m' G' (Cl m' G' ss E₂ J) v :=
  h.fwd S.step.grow hI.vals fun _ _ hs => f.back S hI hs

theorem HasAll.sub {S S' : Named B → Tree → Prop} {s : Tree} (h : HasAll n S W s) (h' : ∀ T, S' W T → S W T) :
    HasAll n S' W s := fun T h1 => h T (h' T h1)

theorem Got.sort (S : SI m G B m' G' F sp) (hI : Inv m G B) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n)
    (hx : Is m x) (h : Got m G B n E τ I tt fun _ => HasSort m G x) : Got m' G' B n E τ I tt fun _ => HasSort m' G' x :=
  h.step S hI c hr fun _ _ _ h => h.fwd S.step.grow hx

theorem Got.ty (S : SI m G B m' G' F sp) (hI : Inv m G B) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n)
    (hx : Is m x) (h : Got m G B n E τ I tt fun N => HasTy m G N x) : Got m' G' B n E τ I tt fun N => HasTy m' G' N x :=
  h.step S hI c hr fun _ _ _ h => h.fwd S.step.grow hI.vals hx

theorem TyFrame.bindF (f : TyFrame m G g M E₂ J) (hI : Inv m G B) {M' : Nat → Prop} {E' : Nat → Nat} (hr : r < 2 ^ 32)
    (hv : v < 2 ^ 32) (hh : G.hist r = some (pushN v E', J)) (hE : ∀ j, M j → E' j = E₂ j) (h0 : M' 0 → Is m v)
    (h1 : ∀ i, M' (i + 1) → M i) (hg : g < 2 ^ 30) (hF : F ≤ border) :
    SI m G B (wr m .cx g (r * 2 ^ 32 + v)) G F g ∧
      TyFrame (wr m .cx g (r * 2 ^ 32 + v)) G (g + 1) M' (pushN v E₂) J := by
  have lo := f.lo
  refine ⟨cx_SI hI (by omega) (by omega) (.inr (Nat.le_refl g)), f.frame.bind (by omega) hr hv hh hE h0 h1, fun i hi => ?_,
    f.lt32, by omega, by omega⟩
  cases i with
  | zero => omega
  | succ i => have := f.high i (h1 i hi); omega

theorem TyFrame.bind (f : TyFrame m G g M E₂ J) (hI : Inv m G B) {M' : Nat → Prop} {E' : Nat → Nat} (hr : r < 2 ^ 32)
    (hv : v < 2 ^ 32) (hh : G.hist r = some (pushN v E', J)) (hE : ∀ j, M j → E' j = E₂ j) (h0 : M' 0 → Is m v)
    (h1 : ∀ i, M' (i + 1) → M i) (hg : g < 2 ^ 30) (hF : n + 1 < border) :
    SI m G B (wr m .cx g (r * 2 ^ 32 + v)) G (n + 1) g ∧
      TyFrame (wr m .cx g (r * 2 ^ 32 + v)) G (g + 1) M' (pushN v E₂) J :=
  f.bindF hI hr hv hh hE h0 h1 hg (Nat.le_of_lt hF)

theorem idx32 {a : Nat} (h : a < 2 ^ 31) : a < 2 ^ 32 := Nat.lt_trans h (by decide)

theorem Inv.lt32 (hI : Inv m G B) (h : Is m v) : v < 2 ^ 32 := idx32 (hI.is_lt h)

section
variable (O : Outs0 B X)
include O

theorem eval_call (hI : Inv m G B) (ht : G.term t = some tt) (hr : ∀ i, tt.reads i → i < n) (c : CtxOk m G n E τ I)
    (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) (j : Nat) : Runs (IP X) j .eval [t, n + 1, I, sp] m fun m' r => ∃ G',
      SI m G B m' G' (n + 1) sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r :=
  (O.inside j).eval.to O.spares hI ht hr c hs hsp c.lt32

theorem evalT_call (hI : Inv m G B) (ht : G.term t = some ss) (f : TyFrame m G g ss.reads E₂ J) (hF : F ≤ border)
    (j : Nat) : Runs (IP X) j .eval [t, g, J, g] m fun m' r => ∃ G', SI m G B m' G' F g ∧
      Ok (B := B) m' G' (Cl m' G' ss E₂ J) r := by
  have lo := f.lo
  refine wp_mono (((O.inside j).eval m G t ss g J g E₂ hI ht f.frame (Nat.le_refl g) f.hi f.lt32).apart O.spares) ?_
  rintro m' l ⟨⟨G', S, _, h⟩, a⟩
  exact ⟨G', .high S a (by omega), h⟩

theorem scope_call (hI : Inv m G B) {j v : Nat} {E : Nat → Nat} (hj : G.hist j = some (E, I)) (hv : v < 2 ^ 32) (i : Nat) :
    Runs (IP X) i .scope [j, v] m fun m' r => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧ r < 2 ^ 32 ∧
      G'.hist r = some (pushN v E, I) := scope_SI (O.inside i).scope O.spares hI hj hv

theorem whnf_call (hI : Inv m G B) (hv : Is m v) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) (hF : F ≤ sp) (j : Nat) :
    Runs (IP X) j .whnf [v, sp] m fun m' r => ∃ G', SI m G B m' G' F sp ∧ (r ≠ 0 →
      (kind m v = 11 → r = v) ∧ Ok (B := B) m' G' (fun W s => Fill m' G' W v s) r) := by
  refine wp_mono (((O.help j).whnf m G v sp hI hv hs hsp).apart O.spares) ?_
  rintro m' l ⟨⟨G', S, h⟩, a⟩
  exact ⟨G', .high S a hF, h⟩

theorem typeof_call {j : Nat} (ht : TypeofSpec B (IP X) j) (hI : Inv m G B) (hv : Is m v) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) (hF : F ≤ sp) :
    Runs (IP X) j .typeof [v, sp] m fun m' r => ∃ G', SI m G B m' G' F sp ∧ (r ≠ 0 → Is m' r ∧ TypeOfOk m' G' B v r) := by
  refine wp_mono ((ht m G v sp hI hv hs hsp).apart O.spares) ?_
  rintro m' l ⟨⟨G', S, h⟩, a⟩
  exact ⟨G', .high S a hF, h⟩

end

variable (O : Outs B X)
include O

theorem sort_ok (ih : ∀ j < k, Infers B (IP X) j) : SortSpec B (IP X) k := by
  intro m G t tt n E τ I sp hI ht _ hr hme c hs hsp
  have hF := c.lt
  refine wp_seq (call_eq (fun j hj => (ih j hj).infer m G t tt n E τ I sp hI ht trivial hr hme c hs hsp) (by evloc) ?_)
  rintro m₁ r₁ ⟨G₁, S₁, i₁, g₁⟩
  have I₁ := S₁.step.inv
  have fin : ∀ m₂ G₂ r₂, SI m G B m₂ G₂ (n + 1) sp → Is m₂ r₂ → Got m₂ G₂ B n E τ I tt (fun N => HasTy m₂ G₂ N r₂) →
      ∀ l : Loc, l 3 = r₂ → wp (IP X) (fun _ => True) k (must (isKind &3 1) (formE &3) ;; 0 ≔ &3) (fun m' l => ∃ G',
        SI m G B m' G' (n + 1) sp ∧ Is m' (l 0) ∧ Got m' G' B n E τ I tt fun _ => HasSort m' G' (l 0)) m₂ l := by
    intro m₂ G₂ r₂ S i g l e
    refine wp_seq (wp_must fun hk => wp_set ?_)
    evloc [isKind, e] at hk
    evloc [e]
    exact ⟨G₂, S, i, g.1, fun N hN => (g.2 N hN).imp fun _ W s h => h.sort (O.hosts.get S.step.inv.tabs) hk⟩
  refine wp_seq (wp_when (fun _ => wp_seq ?_) fun _ => fin _ _ r₁ S₁ i₁ g₁ _ (by evloc))
  refine call_eq (fun j _ => whnf_call O.toOuts0 I₁ i₁ hs hsp (F := n + 1) (by omega) j) (by evloc) ?_
  rintro m₂ r₂ ⟨G₂, S₂, h⟩
  refine wp_need fun h0 => ?_
  evloc at h0
  obtain ⟨h1, h2⟩ := h h0
  have c₁ := c.step S₁ (Nat.le_refl _)
  refine fin m₂ G₂ r₂ (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)) h2.1 ⟨(g₁.ty S₂ I₁ c₁ hr i₁).1, ?_⟩ _ (by evloc)
  exact fun N hN => ((g₁.ty S₂ I₁ c₁ hr i₁).2 N hN).imp fun _ W s h => h.whnf (fun hk => h1 ((S₂.step.grow.kind i₁).symm.trans hk)) h2

theorem pushvar_ok (ih : ∀ j < k, Infers B (IP X) j) : PushvarSpec B (IP X) k := by
  intro m G A tt n E τ I sp hI ht hr hme c hs hsp
  have hF := c.lt
  unfold border at hF
  refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 hI ht hr c hs hsp j) (by simp only [me]; evloc; rw [hme]) ?_)
  rintro m₁ D ⟨G₁, S₁, h₁⟩
  have I₁ := S₁.step.inv
  have D32 := I₁.lt32 h₁.1
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => m₁ = m' ∧ l 1 = n + 1 ∧ l 3 = D ∧ l 4 = max (bnd m₁ D) (n + 1)) ?_ ?_)))
  · refine wp_when (fun h => wp_set ?_) fun h => ?_ <;> evloc at h <;> evloc <;> refine ⟨trivial, trivial, trivial, ?_⟩
    · exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
    · exact (Nat.max_eq_left (Nat.le_of_not_lt h)).symm
  rintro _ l ⟨rfl, l1, l3, l4⟩
  refine wp_seq (wp_need fun h18 => ?_)
  evloc [l4] at h18
  generalize hb : max (bnd m₁ D) (n + 1) = b at *
  have b1 : bnd m₁ D ≤ b ∧ n < b := by omega
  have e0 : (n + 1 + 2 ^ 64 - 1) % 2 ^ 64 = n := by omega
  have e1 : (5 * 2 ^ 28 + b) % 2 ^ 64 = 5 * 2 ^ 28 + b := by omega
  have k5 : (5 * 2 ^ 28 + b) / 2 ^ 28 = 5 := by omega
  refine wp_seq (call_eq (fun j _ => ((O.inside j).intern m₁ G₁ (5 * 2 ^ 28 + b) D n 0 0 I₁ (by omega) (by omega)
    (by omega) D32 (by omega) (by decide) (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun m' v K a1 _ a3 a4 a5 _ => ?_)).apart O.spares)
      (by evloc [l1, l3, l4, e0, e1]) ?_)
  · rw [k5] at a1
    have a5 : b ≤ bnd m' v := by omega
    exact .var a1 (a3 ▸ K.is h₁.1) (by rw [a3, K.bnd h₁.1]; omega) (by omega)
  rintro m₂ y ⟨⟨G₂, S₂, i₂, y1, -, y3, y4, -⟩, a₂⟩
  rw [k5] at y1
  have S₂ : ∀ F sp, SI m₁ G₁ B m₂ G₂ F sp := fun F sp => .all S₂ a₂
  have S₁₂ := S₁.trans (S₂ (n + 1) sp) (Nat.le_refl _) (Nat.le_refl _)
  have K₂ := (S₂ 0 0).step.grow
  refine wp_seq (call_eq (fun j hj => (ih j hj).push m₂ G₂ n E τ I y D S₁₂.step.inv (S₁₂.me.trans hme)
    (c.step S₁₂ (Nat.le_refl _)) i₂ (K₂.is h₁.1)) (by
      evloc [l1, y3]) ?_)
  rintro m₃ _ ⟨G₃, S₃, c₃⟩
  have K₃ := (S₃ sp).step.grow
  refine wp_set ?_
  evloc
  exact ⟨G₃, D, S₁₂.trans (S₃ sp) (Nat.le_refl _) (Nat.le_refl _), K₃.is i₂, K₃.is (K₂.is h₁.1),
    ⟨(K₃.kind i₂).trans y1, (K₃.va i₂).trans y3, (K₃.vb i₂).trans y4⟩,
    h₁.step ((S₂ (n + 1) sp).trans (S₃ sp) (Nat.le_refl _) (Nat.le_refl _)) I₁ (c.step S₁ (Nat.le_refl _)) hr, c₃⟩

theorem letv_ok (ih : ∀ j < k, Infers B (IP X) j) : LetvSpec B (IP X) k := by
  intro m G A v tA tv n E τ I sp hI hA hv rA rv hme c hs hsp
  have le := Nat.le_refl (n + 1)
  refine wp_seq (call_eq (fun j hj => (ih j hj).sort m G A tA n E τ I sp hI hA trivial rA hme c hs hsp) (by evloc) ?_)
  rintro m₁ x ⟨G₁, S₁, i₁, g₁⟩
  have c₁ := c.step S₁ le
  have t₁ := S₁.step.grow.ghost.term
  refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 S₁.step.inv (t₁ ▸ hA) rA c₁ hs hsp j)
    (by simp only [me]; evloc; rw [S₁.me, hme]) ?_)
  rintro m₂ D ⟨G₂, S₂, h₂⟩
  have T₂ := S₁.trans S₂ le (Nat.le_refl _)
  have c₂ := c.step T₂ le
  have t₂ := T₂.step.grow.ghost.term
  refine wp_seq (call_eq (fun j hj => (ih j hj).check m₂ G₂ v tv n E τ I D sp T₂.step.inv (t₂ ▸ hv) rv (T₂.me.trans hme) c₂
    h₂.1 hs hsp) (by evloc) ?_)
  rintro m₃ _ ⟨G₃, S₃, g₃⟩
  have T₃ := T₂.trans S₃ le (Nat.le_refl _)
  have c₃ := c.step T₃ le
  have t₃ := T₃.step.grow.ghost.term
  refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 T₃.step.inv (t₃ ▸ hv) rv c₃ hs hsp j)
    (by simp only [me]; evloc; rw [T₃.me, hme]) ?_)
  rintro m₄ y ⟨G₄, S₄, h₄⟩
  have T₄ := T₃.trans S₄ le (Nat.le_refl _)
  have D₃ := S₃.step.grow.is h₂.1
  have D₄ := S₄.step.grow.is D₃
  refine call_eq (fun j hj => (ih j hj).push m₄ G₄ n E τ I y D T₄.step.inv (T₄.me.trans hme) (c.step T₄ le) h₄.1 D₄)
    (by evloc) ?_
  rintro m₅ _ ⟨G₅, S₅, c₅⟩
  have S₅ := S₅ sp
  have U₄ := S₄.trans S₅ le (Nat.le_refl _)
  have U₃ := S₃.trans U₄ le (Nat.le_refl _)
  have U₂ := S₂.trans U₃ le (Nat.le_refl _)
  exact ⟨G₅, y, D, x, S₁.trans U₂ le (Nat.le_refl _), U₃.step.grow.is h₂.1, U₂.step.grow.is i₁,
    g₁.sort U₂ S₁.step.inv c₁ rA i₁, h₂.step U₃ T₂.step.inv c₂ rA,
    g₃.step U₄ T₃.step.inv c₃ rv fun _ W s h => h.sub fun T hT => hT.back U₄.step.grow T₃.step.inv.vals D₃,
    h₄.step S₅ T₄.step.inv (c.step T₄ le) rv, c₅⟩

theorem lamok_ok (ih : ∀ j < k, Infers B (IP X) j) : LamokSpec B (IP X) k := by
  intro m G t tt n E τ I sp hI ht hr hme c hs hsp
  have le := Nat.le_refl (n + 1)
  have hF := c.lt
  unfold border at hF
  refine wp_seq (wp_set (wp_ite (fun h => ?_) fun h => ?_))
  · evloc at h
    obtain ⟨at0, N⟩ := (O.hosts.get hI.tabs).term t tt ht
    obtain ⟨A, b, rfl, hA, hb⟩ := node_lam (hI.terms t _ ht) N h
    have rA : ∀ i, A.reads i → i < n := fun i hi => hr i (.inl hi)
    have rb : ∀ i, b.reads i → i < n + 1 := fun i hi => by
      cases i with
      | zero => omega
      | succ i => exact Nat.succ_lt_succ (hr i (.inr hi))
    refine wp_seq (call_eq (fun j hj => (ih j hj).sort m G _ A n E τ I sp hI hA trivial rA hme c hs hsp)
      (by simp only [fnE]; evloc; rfl) ?_)
    rintro m₁ x ⟨G₁, S₁, i₁, g₁⟩
    have c₁ := c.step S₁ le
    have t₁ := S₁.step.grow.ghost.term
    refine wp_seq (call_eq (fun j hj => (ih j hj).pushvar m₁ G₁ _ A n E τ I sp S₁.step.inv (t₁ ▸ hA) rA (S₁.me.trans hme) c₁ hs hsp)
      (by simp only [fnE]; evloc; rfl) ?_)
    rintro m₂ y ⟨G₂, D, S₂, i₂, d₂, v₂, h₂, c₂⟩
    have T₂ := S₁.trans S₂ le (Nat.le_refl _)
    have t₂ := T₂.step.grow.ghost.term
    have e1 : (n + 1 + 1) % 2 ^ 64 = n + 1 + 1 := by omega
    refine call_eq (fun j hj => (ih j hj).lamok m₂ G₂ _ b (n + 1) _ _ I sp T₂.step.inv (t₂ ▸ hb) rb (T₂.me.trans hme) c₂ hs hsp)
      (by simp only [argE]; evloc; rw [e1]; rfl) ?_
    rintro m₃ r ⟨G₃, S₃, g₃, i₃, p₃⟩
    have S₃' := S₃.mono (Nat.le_succ _)
    have K₃ := S₃.step.grow
    have U₂ := S₂.trans S₃' le (Nat.le_refl _)
    have gA := g₁.sort U₂ S₁.step.inv c₁ rA i₁
    have oD := h₂.step S₃' T₂.step.inv (c.step T₂ le) rA
    have vy : VarV m₃ y D n := ⟨(K₃.kind i₂).trans v₂.1, (K₃.va i₂).trans v₂.2.1, (K₃.vb i₂).trans v₂.2.2⟩
    refine ⟨G₃, S₁.trans U₂ le (Nat.le_refl _), ⟨Stat.lam gA.1 g₃.1, fun N hN => jd_lam hN at0 (gA.2 N hN) oD vy
      (g₃.2 _ (Nat.le_refl _))⟩, by evloc; exact i₃, ?_⟩
    evloc
    exact fun hp => ⟨Stat.lam gA.1 g₃.1, fun N hN => jd_lamTy (O.hosts.get S₃.step.inv.tabs) S₃.step.inv.vals i₃ hN at0 (gA.2 N hN) oD vy hp
      ((p₃ hp).2 _ (Nat.le_refl _))⟩
  · evloc at h
    have h0 : lamsOf tt = 0 := by
      cases tt with
      | lam A b => cases (hI.terms t _ ht).node with | lam h' _ => omega
      | _ => rfl
    refine call_eq (fun j hj => (ih j hj).infer m G t tt n E τ I sp hI ht trivial hr hme c hs hsp) (by evloc) ?_
    rintro m₁ r ⟨G₁, S₁, i₁, g₁⟩
    refine ⟨G₁, S₁, ⟨g₁.1, fun N hN => (g₁.2 N hN).imp fun _ W s h => h.typed⟩, by evloc; exact i₁, ?_⟩
    evloc
    rw [h0]
    exact fun hp => ⟨g₁.1, fun N hN => (g₁.2 N hN).imp fun _ W s h => .of hp h⟩

omit O in
theorem owe_ok (H : Hosts B) : OweSpec B (IP X) k := by
  intro m G a b hI ha hb
  have a32 := hI.lt32 ha
  have b32 := hI.lt32 hb
  refine wp_ite (fun h => wp_skip ?_) fun _ => ?_
  · evloc at h
    exact ⟨fun F sp => .refl hI F sp, fun _ => h ▸ pair_refl a⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun ⟨h1, h2, h3⟩ => wp_skip ?_) fun _ => ?_))))
  · evloc at h1
    evloc at h2
    evloc at h3
    refine ⟨fun F sp => .refl hI F sp, fun o => ?_⟩
    have := o _ h1
    rw [h2, h3] at this; exact this ha hb
  refine wp_seq (wp_set (wp_seq (wp_need fun h31 => wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_)))))))))
  evloc at h31
  evloc
  generalize Nat.mod _ _ / 2 ^ 48 = i
  generalize hj : rd m .gl 8 = j at *
  have e1 : (j + 1) % 2 ^ 64 = j + 1 := by omega
  rw [e1]
  generalize hm : wr _ .gl 8 _ = m'
  have hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i := by
    subst hm; intro c hc h j; simp only [wrote, own, List.mem_cons, not_or] at hc; simp [rd_wr, hc, h]
  have hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i := by
    subst hm; intro i h1 _ h2; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
    rw [ite_eq_right (by omega)]
  have g8 : rd m' .gl 8 = j + 1 := by
    subst hm; rw [rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
  have g9 : rd m' .gl 9 = rd m .gl 9 := by
    subst hm; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]; rw [ite_eq_right (by omega)]
  have oa : ∀ i < 2 ^ 32, rd m' .oa i = if i = j then a else rd m .oa i := by
    subst hm; intro i hi; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
    split
    · exact Nat.mod_eq_of_lt a32
    · rfl
  have ob : ∀ i < 2 ^ 32, rd m' .ob i = if i = j then b else rd m .ob i := by
    subst hm; intro i hi; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
    split
    · exact Nat.mod_eq_of_lt b32
    · rfl
  have hr : ∀ c ∈ [Col.gk, .gt, .gv, .tc, .m4], ∀ i, rd m' c i = rd m c i := by
    subst hm; intro c hc j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [rd_wr]
  have p : Pairs m m' := ⟨by omega, fun i hi => by
    rw [oa i (by omega), ob i (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩⟩
  have R := rows_own H hI hq hg p fun c hc => hr c (by simp at hc ⊢; tauto)
  refine ⟨fun F sp => ⟨own_step H hI hq hg p R, fun i _ => hr _ (by simp) i, fun i _ _ _ => hq _ (by decide) (by decide) i, p, g9,
    stat_own hq hg⟩, fun o => ?_⟩
  have := o j (by omega)
  rw [oa j (by omega), ob j (by omega), ite_eq_left rfl, ite_eq_left rfl] at this
  have K := own_grow (G := G) hq hg
  exact this (K.is ha) (K.is hb)

end Soulgem.R
