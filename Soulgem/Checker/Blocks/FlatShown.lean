module

public import Soulgem.Checker.Blocks.FlatProg
public import Soulgem.Checker.Blocks.ShownRaw
public import Soulgem.Checker.Blocks.CmpNode
public import Soulgem.Checker.Blocks.RecGroup

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

inductive Tree.Heads (Φ : Table) : Tree → Tree → Prop
  | refl {t : Tree} : Heads Φ t t
  | single {t u : Tree} : t.HeadStep Φ u → Heads Φ t u
  | trans {t u v : Tree} : Heads Φ t u → Heads Φ u v → Heads Φ t v

theorem Tree.Heads.app {f g a : Tree} (h : Tree.Heads Φ f g) : Tree.Heads Φ (.app f a) (.app g a) := by
  induction h with
  | refl => exact .refl
  | single h => exact .single (.app h)
  | trans _ _ h1 h2 => exact h1.trans h2

theorem Tree.Heads.shown {N : Nat → Prop} {t u : Tree} (h : Tree.Heads Φ t u) (hu : u.Shown Φ N) : t.Shown Φ N := by
  induction h with
  | refl => exact hu
  | single h => exact .step h hu
  | trans _ _ h1 h2 => exact h1 (h2 hu)

inductive Tree.Opens (Φ : Table) : Tree → Tree → Prop
  | heads {t u : Tree} : Tree.Heads Φ t u → Opens Φ t u
  | body {A b b' : Tree} : Opens Φ b b' → Opens Φ (.pi A b) (.pi A b')
  | trans {t u v : Tree} : Opens Φ t u → Opens Φ u v → Opens Φ t v

theorem Tree.Shown.pi_inv {N : Nat → Prop} {A b : Tree} (h : (Tree.pi A b).Shown Φ N) : A.Free N ∧ b.Shown Φ (upVars N) := by
  generalize e : Tree.pi A b = t at h
  cases h with
  | free h =>
    subst e
    exact ⟨fun i hi => h i (.inl hi), .free fun i hi hN => by
      cases i with
      | zero => exact hN
      | succ i => exact h i (.inr hi) hN⟩
  | pi h1 h2 => cases e; exact ⟨h1, h2⟩
  | type _ _ =>
    rename_i i as _ _
    rcases as.eq_nil_or_concat with rfl | ⟨as, a, rfl⟩
    · cases e
    · simp [Tree.apps] at e
  | step h _ => subst e; cases h

theorem Tree.Opens.shown {t u : Tree} (h : Tree.Opens Φ t u) : ∀ {N : Nat → Prop}, u.Shown Φ N → t.Shown Φ N := by
  induction h with
  | heads h => exact fun hu => h.shown hu
  | body _ ih => exact fun hu => have ⟨h1, h2⟩ := hu.pi_inv; .pi h1 (ih h2)
  | trans _ _ h1 h2 => exact fun hu => h1 (h2 hu)

theorem Tree.Heads.apps {f g : Tree} (as : List Tree) (h : Tree.Heads Φ f g) : Tree.Heads Φ (f.apps as) (g.apps as) := by
  induction as generalizing f g with
  | nil => exact h
  | cons a as ih => exact ih h.app

theorem Tree.put_lifted (n : Nat) (a : Tree) (W : Nat → Tree) (c : Nat) (h : ∀ i, W (i + n) = .bvar i) : (a.lift n c).put W c = a := by
  induction a generalizing c with
  | atom | sort | const | lit => rfl
  | bvar i =>
    simp only [lift]
    split
    · next hi => simp only [put, ite_eq_left hi]
    · next hi =>
      simp only [put, ite_eq_right (show ¬ i + n < c by omega), show i + n - c = i - c + n by omega, h, lift, Nat.not_lt_zero, ite_false]
      congr 1; omega
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [lift, put, h1, h2]
  | letE _ _ _ h1 h2 h3 => simp only [lift, put, h1, h2, h3]
  | proj _ _ _ h1 => simp only [lift, put, h1]

theorem argsAt_high {as : List Tree} (i : Nat) : argsAt as (i + as.length) = .bvar i := by
  simp [argsAt]

theorem Tree.put_cons (x a : Tree) (as : List Tree) : (x.put (argsAt [a]) as.length).put (argsAt as) 0 = x.put (argsAt (a :: as)) 0 := by
  have h := Tree.put_below (argsAt [a]) as.length x 0
  rw [Nat.zero_add] at h
  rw [h, Tree.put_put]
  refine congrArg (fun W => x.put W 0) (funext fun i => ?_)
  split
  · next hi =>
    simp only [put, Nat.not_lt_zero, ite_false, Nat.sub_zero, Tree.lift_zero]
    simp [argsAt, List.getElem?_append_left, hi]
  · next hi =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [Nat.add_sub_cancel_left, Tree.put_lifted _ _ _ _ argsAt_high]
    cases j with
    | zero => simp [argsAt]
    | succ j =>
      rw [show as.length + (j + 1) = j + (a :: as).length by simp only [List.length_cons]; omega, argsAt_high]
      exact argsAt_high (as := [a]) j

theorem Tree.put_lams (W : Nat → Tree) (x : Tree) : ∀ (Ds : List Tree) (d : Nat), ∃ Es : List Tree, Es.length = Ds.length ∧
    (Ds.foldr .lam x).put W d = Es.foldr .lam (x.put W (d + Ds.length))
  | [], d => ⟨[], rfl, rfl⟩
  | D :: Ds, d => by
    obtain ⟨Es, h1, h2⟩ := put_lams W x Ds (d + 1)
    refine ⟨D.put W d :: Es, by simp [h1], ?_⟩
    simp only [List.foldr_cons, put, h2, List.length_cons]
    rw [show d + 1 + Ds.length = d + (Ds.length + 1) by omega]

theorem Tree.Heads.betas : ∀ (as Ds : List Tree) (x : Tree), Ds.length = as.length → Tree.Heads Φ ((Ds.foldr .lam x).apps as) (x.put (argsAt as) 0)
  | [], [], x, _ => by
    rw [show x.put (argsAt []) 0 = x from (congrArg (fun W => x.put W 0) (funext fun i => argsAt_high (as := []) i)).trans put_bvar]
    exact .refl
  | a :: as, D :: Ds, x, h => by
    obtain ⟨Es, h1, h2⟩ := put_lams (argsAt [a]) x Ds 0
    have h := Nat.succ.inj h
    refine .trans (.apps as (.single .beta)) ?_
    rw [h2, Nat.zero_add, h, ← put_cons]
    exact betas as Es _ (h1.trans h)

theorem Tree.instL_lams (ps : List Name) (us : List RawLevel) (x : Tree) : ∀ Ds : List Tree, (Ds.foldr .lam x).instL ps us = (Ds.map (·.instL ps us)).foldr .lam (x.instL ps us)
  | [] => rfl
  | D :: Ds => congrArg (Tree.lam _) (instL_lams ps us x Ds)

theorem Tree.Heads.unfold {c : Name} {us : List RawLevel} {ps T} {x : Tree} {as Ds : List Tree} (h : Φ.decl c = some (.def ps T (Ds.foldr .lam x))) (hx : x.instL ps us = x)
    (hl : Ds.length = as.length) : Tree.Heads Φ ((Tree.const c us).apps as) (x.put (argsAt as) 0) := by
  refine .trans (.apps as (.single (.delta h fun _ => .refl _))) ?_
  rw [Tree.instL_lams, hx]
  exact .betas as _ x (by rw [List.length_map, hl])

namespace R.Blk

variable {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l l' : Loc} {x : Nat} {b : Nat → Nat} {T : Nat → Option Tree} {nm : Nat → Name}

/-! A step has 16 cells: 0 kind, 1 term, 2 result, 3 4 parts, 5 number. Kinds: 0 head of an application by step 3; 1
steps 3 and 4; 2 function and 3 `let`, by row 3 in frame 4 (puts the last argument); 4 unfold a definition at 5
arguments, by row 3 in frame 4; 5 body of a function type by step 3; 6 steps 3 and 4. The steps in 0 and 1 have kinds 0
to 4. -/

def putC (p e g t k : Exp) : Cnd :=
  rawC p g t e ⋏ e ≺ C 161 ⋏ L .we (.shl 3 e ⊞ #1) ≐ k ⋏ L .we (.shl 3 e ⊞ #2) ≐ #0 ⋏ L .we (.shl 3 e ⊞ #7) ≐ #0

def oneC (p e g t a : Exp) : Cnd := putC p e g t #1 ⋏ L .nd (L .we (.shl 3 e)) ≺ #(2 ^ 62) ⋏ argE (L .nd (L .we (.shl 3 e))) ≐ a

def underP (x : Nat) (v n : Exp) : Stmt := x ≔ v ;; upto (x + 1) n (need (.shr 62 (L .nd (&x)) ≐ #1) ;; x ≔ argE (L .nd (&x)))

def valE (w : Exp) : Exp := L .cp (L .ci (idxE w))

def defC (w : Exp) : Cnd := .shr 58 w ≐ #50 ⋏ L .ck (L .ci (idxE w)) ≐ #4 ⋏ .not (valE w ≐ #0)

def goHeadP (x : Nat) (z : Exp) : Stmt :=
  let e := &(x + 1); let t := &(x + 2); let u := &(x + 3); let w := &(x + 4); let v := &(x + 5)
  let s3 := nth z (at' e 3); let s4 := nth z (at' e 4)
  .ite (at' e 0 ≐ #0) (x + 5 ≔ L .nd u ;; need (w ≺ #(2 ^ 62) ⋏ v ≺ #(2 ^ 62) ⋏ argE w ≐ argE v ⋏ at' e 3 ≺ &x ⋏ at' s3 0 ≺ #5 ⋏ at' s3 1 ≐ fnE w ⋏ at' s3 2 ≐ fnE v)) <|
  .ite (at' e 0 ≐ #1) (need (at' e 3 ≺ &x ⋏ at' e 4 ≺ &x ⋏ at' s3 0 ≺ #5 ⋏ at' s4 0 ≺ #5 ⋏ at' s3 1 ≐ t ⋏ at' s3 2 ≐ at' s4 1 ⋏ at' s4 2 ≐ u)) <|
  .ite (at' e 0 ≐ #2) (x + 5 ≔ L .nd (fnE w) ;; need (w ≺ #(2 ^ 62) ⋏ .shr 62 v ≐ #1 ⋏ oneC (at' e 3) (at' e 4) (argE v) u (argE w))) <|
  .ite (at' e 0 ≐ #3) (need (.shr 58 w ≐ #51) ;; Blk.cellOf .lt .wt t w 1 (x + 5) ;; Blk.cellOf .lt .wt t w 2 (x + 6) ;;
    need (oneC (at' e 3) (at' e 4) (&(x + 6)) u v)) <|
  (sameArgsP (x + 5) t t (at' e 5) ;; x + 7 ≔ L .nd (&(x + 6)) ;; need (defC (&(x + 7))) ;; underP (x + 8) (valE (&(x + 7)) ⊟ #1) (at' e 5) ;;
    need (L .mk (&(x + 8)) ≺ #(2 ^ 31)) ;;
    .ite (at' e 5 ≐ #0) (need (u ≐ &(x + 8))) (need (L .we (.shl 3 (at' e 4)) ≐ t ⋏ putC (at' e 3) (at' e 4) (&(x + 8)) u (at' e 5))))

def goStepP (x : Nat) (z : Exp) : Stmt :=
  let e := &(x + 1); let t := &(x + 2); let u := &(x + 3); let w := &(x + 4); let v := &(x + 5)
  let s3 := nth z (at' e 3); let s4 := nth z (at' e 4)
  .ite (at' e 0 ≺ #5) (goHeadP x z) <|
  .ite (at' e 0 ≐ #5) (x + 5 ≔ L .nd u ;; need (.shr 62 w ≐ #2 ⋏ .shr 62 v ≐ #2 ⋏ fnE w ≐ fnE v ⋏ at' e 3 ≺ &x ⋏ at' s3 1 ≐ argE w ⋏ at' s3 2 ≐ argE v))
  (need (at' e 3 ≺ &x ⋏ at' e 4 ≺ &x ⋏ at' s3 1 ≐ t ⋏ at' s3 2 ≐ at' s4 1 ⋏ at' s4 2 ≐ u))

def stepsP (x : Nat) (z n : Exp) : Stmt :=
  forP x n (x + 1 ≔ nth z (&x) ;; x + 2 ≔ at' (&(x + 1)) 1 ;; x + 3 ≔ at' (&(x + 1)) 2 ;; need (usedC (&(x + 2)) ⋏ usedC (&(x + 3))) ;; x + 4 ≔ L .nd (&(x + 2)) ;; goStepP x z)

def shownP (x : Nat) (q z n : Exp) : Stmt :=
  forP x (at' q 3) (x + 1 ≔ nth (at' q 4) (&x) ;; forP (x + 2) (at' (&(x + 1)) 3) (x + 3 ≔ nth (at' (&(x + 1)) 4) (&(x + 2)) ;;
    forP (x + 4) (L .bs (&(x + 3))) (x + 5 ≔ L .bs (at' (&(x + 3)) 2 ⊞ &(x + 4)) ;; forP (x + 6) (L .bs (&(x + 5)) ⊞ #1) (
      pickP (x + 7) (&(x + 6) ≐ #0) (L .bs (at' (&(x + 3)) 1 ⊞ .shl 1 (&(x + 4)))) (argE (L .nd (L .bs (at' (&(x + 5)) 1 ⊞ .shl 2 (&(x + 6) ⊟ #1))))) ;;
      pickP (x + 8) (&(x + 6) ≺ L .bs (&(x + 5))) (L .bs (at' (&(x + 5)) 1 ⊞ .shl 2 (&(x + 6)))) (at' (&(x + 5)) 2) ;;
      when (.not (&(x + 7) ≐ &(x + 8))) (x + 9 ≔ L .bs (at' (&(x + 5)) 13 ⊞ &(x + 6)) ;;
        need (&(x + 9) ≺ n ⋏ at' (nth z (&(x + 9))) 1 ≐ &(x + 7) ⋏ at' (nth z (&(x + 9))) 2 ≐ &(x + 8)))))))

def StepSays (Φ : Table) (k : Nat) (t u : Tree) : Prop := if k < 5 then Tree.Heads Φ t u else Tree.Opens Φ t u

theorem StepSays.opens {k : Nat} {t u : Tree} (h : StepSays Φ k t u) : Tree.Opens Φ t u := by
  unfold StepSays at h
  split at h
  · exact .heads h
  · exact h

def HeadsAt (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (z j : Nat) : Prop :=
  StepSays Φ (b (z + 16 * j)) (tmAt T (b (z + 16 * j + 1))) (tmAt T (b (z + 16 * j + 2)))

theorem putC_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {ep ee eg et ek : Exp} {e g t k : Nat} (he : ee.eval m l = e) (hg : eg.eval m l = g) (ht : et.eval m l = t)
    (hk : ek.eval m l = k) (g32 : g < 2 ^ 32) (t32 : t < 2 ^ 32) (e32 : e < 2 ^ 32) (h : (putC ep ee eg et ek).holds m l) : ∃ w c, G.term (rd m .we (8 * e)) = some w ∧
      G.term g = some c ∧ G.term t = some (c.put (fun i => if i < k then w.argR i else .bvar (i - k)) 0) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have e0 : e * 2 ^ 3 % 2 ^ 64 = 8 * e := by omega
  have ad : ∀ i < 16, (8 * e + i) % 2 ^ 64 = 8 * e + i := fun i hi => by omega
  simp only [Cnd.holds, Exp.eval, he, hk, e0, ad _ (by decide : 1 < 16), ad _ (by decide : 2 < 16), ad _ (by decide : 7 < 16)] at h1 h2 h3 h4
  obtain ⟨f, F, -⟩ := (CmpHost.rows (N := N) hI.tabs).frm e h1
  obtain ⟨c, u, k1, k2, k3⟩ := rawC_ok N hI hg ht he g32 t32 e32 F h0
  refine ⟨f.w, c, F.w, k1, ?_⟩
  rw [k2, ← k3]
  refine congrArg (fun W => some (c.put W 0)) (funext fun i => ?_)
  have k := F.k.symm.trans h2; have s := F.sh.symm.trans h3; have v := F.mv.symm.trans h4
  simp only [Frm.raw, Frm.place, Frm.cut, k, s, v, Nat.zero_div, Nat.not_lt_zero, ite_false, Nat.sub_zero, Tree.lift_zero, Nat.add_zero]

theorem oneC_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {ep ee eg et ea : Exp} {e g t a : Nat} (he : ee.eval m l = e) (hg : eg.eval m l = g) (ht : et.eval m l = t)
    (ha : ea.eval m l = a) (g32 : g < 2 ^ 32) (t32 : t < 2 ^ 32) (e32 : e < 2 ^ 32) (h : (oneC ep ee eg et ea).holds m l) {c d : Tree} (hc : G.term g = some c)
    (hd : G.term a = some d) : G.term t = some (c.put (argsAt [d]) 0) := by
  obtain ⟨h0, h5, h6⟩ := h
  obtain ⟨w, c', w0, k1, k2⟩ := putC_ok N hI he hg ht (k := 1) rfl g32 t32 e32 h0
  have e0 : e * 2 ^ 3 % 2 ^ 64 = 8 * e := by omega
  simp only [Cnd.holds, Exp.eval, argE, he, ha, e0] at h5 h6
  cases hc.symm.trans k1
  obtain ⟨f₁, a₁, w1, w2, w3⟩ := node_app hI w0 h5
  have w3 : G.term a = some a₁ := h6 ▸ w3
  cases hd.symm.trans w3
  rw [k2, w1]
  refine congrArg (fun W => some (c.put W 0)) (funext fun i => ?_)
  cases i with
  | zero => rfl
  | succ i => simp [argsAt]

theorem Shows.under (N : Naming) [CmpHost N B] (hI : Inv m G B) {k n : Nat} {ev en : Exp} {V : Tree} {s : Stmt} {F : Prop} (hk : k ≤ x) (hV : G.term (ev.eval m l) = some V)
    (hn : Val m x l en n) (n32 : n < 2 ^ 32)
    (h : ∀ l' (c : Tree) (Ds : List Tree), Below x l l' → G.term (l' x) = some c → Ds.length = n → V = Ds.foldr .lam c → Shows P m (x + 1) s l' F) :
    Shows P m k (underP x ev en ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_upto (k := n) (fun j l' => Below x l l' ∧ ∃ (c : Tree) (Ds : List Tree), G.term (l' x) = some c ∧ Ds.length = j ∧
    V = Ds.foldr .lam c) ?_ (by omega) (fun j l' h _ => hn l' h.1) ?_ ?_)))
  · exact ⟨.trans (.set (Nat.le_refl _)) (.set (by omega)), V, [], by simpa [set] using hV, rfl, rfl⟩
  · rintro _ - j hj l' ⟨L, c, Ds, h1, h2, h3⟩ hi
    refine wp_seq (wp_need fun g => ?_)
    obtain ⟨A, d, rfl, -, a2⟩ := node_lam (N := N) hI h1 g
    refine wp_set ⟨rfl, ?_, L.trans (.trans (.set (Nat.le_refl _)) (.set (by omega))), d, Ds ++ [A], ?_, by simp [h2], ?_⟩
    · simp only [set, show x + 1 ≠ x by omega, ite_false]; exact hi
    · simp only [set, show x ≠ x + 1 by omega, ite_false, ite_true, argE, Exp.eval]; exact a2
    · rw [h3]; simp
  · rintro l' ⟨L, c, Ds, h1, h2, h3⟩ -
    refine wp_mono (h l' c Ds L h1 h2 h3 fu) ?_
    rintro _ l2 ⟨rfl, L2, w⟩
    exact ⟨rfl, (L.mono hk).trans (L2.mono (by omega)), w⟩

theorem defC_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {e : Exp} {t : Nat} {c : Tree} (ht : G.term t = some c) (he : e.eval m l = rd m .nd t) (h : (defC e).holds m l) :
    ∃ n us ps A v, c = .const n us ∧ Φ.decl n = some (.def ps A v) ∧ G.term ((valE e ⊟ #1).eval m l) = some v ∧ G.list (rd m .nd t % 2 ^ 27) = some us := by
  obtain ⟨h1, h2, h3⟩ := h
  have hi : (idxE e).eval m l = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, he]; rfl
  have h1 : e.eval m l / 2 ^ 58 = 50 := h1
  have h2 : rd m .ck (rd m .ci ((idxE e).eval m l)) = 4 := h2
  have h3 : rd m .cp (rd m .ci ((idxE e).eval m l)) ≠ 0 := h3
  rw [he] at h1; rw [hi] at h2 h3
  obtain ⟨n, us, rfl, c1, c2⟩ := node_const hI ht h1
  obtain ⟨ps, A, v, dv, tv⟩ := CmpHost.defn N hI.tabs c1 h2 h3
  refine ⟨n, us, ps, A, v, rfl, dv, ?_, c2⟩
  have := rd_lt m .cp (rd m .ci (idxOf (rd m .nd t)))
  simp only [Col.size] at this
  have e2 : (valE e ⊟ #1).eval m l = rd m .cp (rd m .ci (idxOf (rd m .nd t))) - 1 := by
    show (rd m .cp (rd m .ci ((idxE e).eval m l)) + 2 ^ 64 - 1) % 2 ^ 64 = _
    rw [hi]; omega
  exact (congrArg G.term e2).trans tv

section
variable (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
include N hI hb

theorem goHeadP_ok {z : Exp} {Z j : Nat} (hz : Val m x l z Z) (Z32 : Z < 2 ^ 32) (j32 : j < 2 ^ 32) (h0 : l x = j) (h1 : l (x + 1) = Z + 16 * j) (h2 : l (x + 2) = b (Z + 16 * j + 1))
    (h3 : l (x + 3) = b (Z + 16 * j + 2)) (h4 : l (x + 4) = rd m .nd (b (Z + 16 * j + 1))) {t u : Tree} (ht : G.term (b (Z + 16 * j + 1)) = some t)
    (hu : G.term (b (Z + 16 * j + 2)) = some u) :
    Shows P m (x + 5) (goHeadP x z) l ((∀ i < j, HeadsAt Φ G.term b Z i) → Tree.Heads Φ t u) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨E, hE⟩ : ∃ E, E = Z + 16 * j := ⟨_, rfl⟩
  rw [← hE] at h1 h2 h3 h4 ht hu
  have E41 : E < 2 ^ 41 := by omega
  have z' : ∀ {y : Nat}, x + 5 ≤ y → Val m y l z Z := fun hy => hz.up (by omega)
  have ve : ∀ {y : Nat}, x + 5 ≤ y → Val m y l (&(x + 1)) E := fun hy => .loc h1 (by omega)
  have vj : ∀ {y : Nat}, x + 5 ≤ y → Val m y l (&x) j := fun hy => .loc h0 (by omega)
  have vt : ∀ {y : Nat}, x + 5 ≤ y → Val m y l (&(x + 2)) (b (E + 1)) := fun hy => .loc h2 (by omega)
  have vu : ∀ {y : Nat}, x + 5 ≤ y → Val m y l (&(x + 3)) (b (E + 2)) := fun hy => .loc h3 (by omega)
  have vw : ∀ {y : Nat}, x + 5 ≤ y → Val m y l (&(x + 4)) (rd m .nd (b (E + 1))) := fun hy => .loc h4 (by omega)
  have sub : ∀ {y : Nat}, x + 5 ≤ y → ∀ i < 16, ∀ k < 16, Val m y l (at' (nth z (at' (&(x + 1)) i)) k) (b (Z + 16 * b (E + i) + k)) := fun hy i hi k hk => by
    have := b32 (E + i)
    exact ((z' hy).nth ((ve hy).at_ hb E41 i hi) Z32 (b32 _)).at_ hb (by omega) k hk
  have cell : ∀ {y : Nat}, x + 5 ≤ y → ∀ i < 16, Val m y l (at' (&(x + 1)) i) (b (E + i)) := fun hy i hi => (ve hy).at_ hb E41 i hi
  have at_ : ∀ {i}, HeadsAt Φ G.term b Z i → b (Z + 16 * i) < 5 → ∀ {c d}, G.term (b (Z + 16 * i + 1)) = some c → G.term (b (Z + 16 * i + 2)) = some d → Tree.Heads Φ c d := fun h h5 c d hc hd => by
    simpa [HeadsAt, StepSays, h5, tmAt, hc, hd] using h
  have R5 := Nat.le_refl (x + 5)
  refine .ite (fun _ => .let_ R5 fun l1 L1 e1 => .need fun ⟨g1, g2, g3, g4, g0, g5, g6⟩ => ?_) fun _ =>
    .ite (fun _ => .need fun ⟨g1, g2, g01, g02, g3, g4, g5⟩ => ?_) fun _ => .ite (fun _ => .let_ R5 fun l1 L1 e1 => .need fun ⟨g1, g2, g3⟩ => ?_) fun _ =>
    .ite (fun _ => .need' fun g1 => ?_) fun _ => ?_
  · have up : ∀ {e : Exp} {v}, Val m (x + 5) l e v → e.eval m l1 = v := fun h => h _ L1
    have e1 : l1 (x + 5) = rd m .nd (b (E + 2)) := e1.trans ((vu R5).col .nd).now
    have w1 := up (vw R5)
    have g1 : _ < _ := g1
    have g2 : _ < _ := g2
    have g3 : _ = _ := g3
    have g4 : _ < _ := g4
    have g5 : _ = _ := g5
    have g6 : _ = _ := g6
    have v1 : (&(x + 5) : Exp).eval m l1 = _ := e1
    rw [w1] at g1; rw [v1] at g2
    rw [up (cell R5 3 (by decide)), up (vj R5)] at g4
    have g0 : _ < 5 := g0
    rw [up (sub R5 3 (by decide) 0 (by decide))] at g0
    rw [up (sub R5 3 (by decide) 1 (by decide))] at g5
    rw [up (sub R5 3 (by decide) 2 (by decide))] at g6
    obtain ⟨f, a, rfl, f1, a1⟩ := node_app hI ht g1
    obtain ⟨f', a', rfl, f2, a2⟩ := node_app hI hu g2
    have g3 : argOf (rd m .nd (b (E + 1))) = argOf (rd m .nd (b (E + 2))) := by
      have : (&(x + 4) : Exp).eval m l1 % 2 ^ 31 = (&(x + 5) : Exp).eval m l1 % 2 ^ 31 := g3
      rwa [w1, v1] at this
    have g5 : b (Z + 16 * b (E + 3) + 1) = fnOf (rd m .nd (b (E + 1))) := by rw [g5]; show (&(x + 4) : Exp).eval m l1 / 2 ^ 31 % 2 ^ 31 = _; rw [w1]; rfl
    have g6 : b (Z + 16 * b (E + 3) + 2) = fnOf (rd m .nd (b (E + 2))) := by rw [g6]; show (&(x + 5) : Exp).eval m l1 / 2 ^ 31 % 2 ^ 31 = _; rw [v1]; rfl
    rw [g3] at a1; cases a1.symm.trans a2
    exact fun H => (at_ (H _ g4) g0 (g5 ▸ f1) (g6 ▸ f2)).app
  · have g1 : _ < _ := g1
    have g2 : _ < _ := g2
    have g3 : _ = _ := g3
    have g4 : _ = _ := g4
    have g5 : _ = _ := g5
    rw [(cell R5 3 (by decide)).now, (vj R5).now] at g1
    rw [(cell R5 4 (by decide)).now, (vj R5).now] at g2
    rw [(sub R5 3 (by decide) 1 (by decide)).now, (vt R5).now] at g3
    rw [(sub R5 3 (by decide) 2 (by decide)).now, (sub R5 4 (by decide) 1 (by decide)).now] at g4
    rw [(sub R5 4 (by decide) 2 (by decide)).now, (vu R5).now] at g5
    intro H
    have k1 := H _ g1; have k2 := H _ g2
    have g01 : _ < 5 := g01
    have g02 : _ < 5 := g02
    rw [(sub R5 3 (by decide) 0 (by decide)).now] at g01
    rw [(sub R5 4 (by decide) 0 (by decide)).now] at g02
    simp only [HeadsAt, StepSays, ite_eq_left (show b (Z + 16 * b (E + 3)) < 5 from g01), ite_eq_left (show b (Z + 16 * b (E + 4)) < 5 from g02), g3, g4, g5] at k1 k2
    simpa [tmAt, ht, hu] using k1.trans k2
  · have up : ∀ {e : Exp} {v}, Val m (x + 5) l e v → e.eval m l1 = v := fun h => h _ L1
    have w1 := up (vw R5)
    have g1 : _ < _ := g1
    rw [w1] at g1
    obtain ⟨f, a, rfl, f1, a1⟩ := node_app hI ht g1
    have e1 : l1 (x + 5) = rd m .nd (fnOf (rd m .nd (b (E + 1)))) := by
      rw [e1]; show rd m .nd ((&(x + 4) : Exp).eval m l / 2 ^ 31 % 2 ^ 31) = _; rw [(vw R5).now]; rfl
    have g2 : l1 (x + 5) / 2 ^ 62 = 1 := g2
    rw [e1] at g2
    obtain ⟨D, c, rfl, -, c1⟩ := node_lam (N := N) hI f1 g2
    have := oneC_ok N hI (up (cell R5 4 (by decide))) (g := argOf (l1 (x + 5))) rfl (up (vu R5)) (a := argOf (rd m .nd (b (E + 1))))
      (by show (&(x + 4) : Exp).eval m l1 % 2 ^ 31 = _; rw [w1]; rfl) (by have : argOf (l1 (x + 5)) < 2 ^ 31 := Nat.mod_lt _ (by decide); omega) (b32 _) (b32 _) g3 (e1 ▸ c1) a1
    cases hu.symm.trans this
    exact fun _ => .single .beta
  · have g1 : (&(x + 4) : Exp).eval m l / 2 ^ 58 = 51 := g1
    rw [(vw R5).now] at g1
    refine .cellOf R5 (by decide) (vt R5).now (vw R5).now fun l1 L1 e1 => .cellOf (Nat.le_refl _) (by decide) ((vt R5) _ L1) ((vw R5) _ L1) fun l2 L2 e2 => .need fun g2 => ?_
    have L2' := L1.trans (L2.mono (by omega))
    cases (hI.terms _ _ ht).node with
    | @letE A v c _ hv hc =>
      have e1 : l2 (x + 5) = part m (b (E + 1)) 1 := (L2 _ (by omega)).trans e1
      have e2 : l2 (x + 6) = part m (b (E + 1)) 2 := e2
      have p31 : part m (b (E + 1)) 2 < 2 ^ 32 := by have := (hI.terms _ _ hc).id; omega
      have := oneC_ok N hI ((cell R5 4 (by decide)) _ L2') (show (&(x + 6) : Exp).eval m l2 = _ from e2) ((vu R5) _ L2') (show (&(x + 5) : Exp).eval m l2 = _ from e1) p31 (b32 _) (b32 _) g2 hc hv
      cases hu.symm.trans this
      exact fun _ => .single .zeta
    | _ => omega
  · have k32 := b32 (E + 5)
    refine .sameArgs hI R5 (by rw [(vt R5).now]; exact ht) (fun l1 L1 => by rw [((vt (y := x + 6) (by omega)) _ L1)]; exact ht) (cell R5 5 (by decide)) k32
      fun l1 f _ as L1 f1 al e1 _ => .let_ (by omega) fun l2 L2 e2 => .need' fun g1 => ?_
    have L12 := L1.trans L2
    obtain ⟨n, us, ps, A, v, rfl, d1, d2, -⟩ := defC_ok N hI f1 (show (&(x + 7) : Exp).eval m l2 = _ from e2) g1
    refine .under N hI (Nat.le_refl _) d2 (((cell R5 5 (by decide)).on L12 (Nat.le_refl _)).up (by omega)) k32 fun l3 c Ds L3 c1 dl e3 => .need' fun g2 => ?_
    have L13 := L12.trans (L3.mono (by omega))
    have cl := (hI.terms _ _ c1).plain g2 ps us
    have key := e1 ▸ Tree.Heads.unfold (Φ := Φ) (us := us) (T := A) (as := as) (by rw [d1, e3]) cl (dl.trans al.symm)
    have k5 := cell R5 5 (by decide) _ L13
    refine .ite (fun g3 => .need fun g4 => ?_) fun _ => .need fun ⟨g4, g5⟩ => ?_
    · have g3 : _ = 0 := g3
      rw [k5] at g3
      have g4 : _ = _ := g4
      rw [(vu R5) _ L13] at g4
      have g4 : b (E + 2) = l3 (x + 8) := g4
      rw [g4, c1] at hu
      cases hu
      obtain rfl := List.length_eq_zero_iff.mp (al.trans g3)
      rw [show u.put (argsAt []) 0 = u from (congrArg (fun W => u.put W 0) (funext fun i => argsAt_high (as := []) i)).trans Tree.put_bvar] at key
      exact fun _ => key
    · have k4 := (cell R5 4 (by decide)) _ L13
      obtain ⟨w, c', w0, h1, h2⟩ := putC_ok N hI k4 (show (&(x + 8) : Exp).eval m l3 = _ from rfl) ((vu R5) _ L13) k5 (Nat.lt_trans (hI.terms _ _ c1).id (by decide)) (b32 _) (b32 _) g5
      cases c1.symm.trans h1
      have g4 : rd m .we ((at' (&(x + 1)) 4).eval m l3 * 2 ^ 3 % 2 ^ 64) = _ := g4
      rw [k4, (vt R5) _ L13, show b (E + 4) * 2 ^ 3 % 2 ^ 64 = 8 * b (E + 4) by have := b32 (E + 4); omega] at g4
      rw [g4, ht] at w0
      cases w0
      cases hu.symm.trans h2
      rw [show (fun i => if i < b (E + 5) then t.argR i else .bvar (i - b (E + 5))) = argsAt as from funext fun i => ?_]
      · exact fun _ => key
      · split
        · next hi => rw [e1]; exact argR_argsAt _ as i (al ▸ hi)
        · next hi =>
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
          rw [Nat.add_sub_cancel_left, Nat.add_comm, ← al, argsAt_high]

theorem goStepP_ok {z : Exp} {Z j : Nat} (hz : Val m x l z Z) (Z32 : Z < 2 ^ 32) (j32 : j < 2 ^ 32) (h0 : l x = j) (h1 : l (x + 1) = Z + 16 * j) (h2 : l (x + 2) = b (Z + 16 * j + 1))
    (h3 : l (x + 3) = b (Z + 16 * j + 2)) (h4 : l (x + 4) = rd m .nd (b (Z + 16 * j + 1))) {t u : Tree} (ht : G.term (b (Z + 16 * j + 1)) = some t)
    (hu : G.term (b (Z + 16 * j + 2)) = some u) :
    Shows P m (x + 5) (goStepP x z) l ((∀ i < j, HeadsAt Φ G.term b Z i) → StepSays Φ (b (Z + 16 * j)) t u) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have E41 : Z + 16 * j < 2 ^ 41 := by omega
  have ve : Val m (x + 5) l (&(x + 1)) (Z + 16 * j) := .loc h1 (by omega)
  have vj : Val m (x + 5) l (&x) j := .loc h0 (by omega)
  have vu : Val m (x + 5) l (&(x + 3)) (b (Z + 16 * j + 2)) := .loc h3 (by omega)
  have vw : Val m (x + 5) l (&(x + 4)) (rd m .nd (b (Z + 16 * j + 1))) := .loc h4 (by omega)
  have z' := hz.up (y := x + 5) (by omega)
  have sub : ∀ i < 16, ∀ k < 16, Val m (x + 5) l (at' (nth z (at' (&(x + 1)) i)) k) (b (Z + 16 * b (Z + 16 * j + i) + k)) := fun i hi k hk => by
    have := b32 (Z + 16 * j + i)
    exact (z'.nth (ve.at_ hb E41 i hi) Z32 (b32 _)).at_ hb (by omega) k hk
  have cell : ∀ i < 16, Val m (x + 5) l (at' (&(x + 1)) i) (b (Z + 16 * j + i)) := fun i hi => ve.at_ hb E41 i hi
  have k0 : (at' (&(x + 1)) 0 ≺ #5 : Cnd).holds m l ↔ b (Z + 16 * j) < 5 := by
    show (at' (&(x + 1)) 0).eval m l < _ ↔ _; rw [(cell 0 (by decide)).now]; rfl
  refine .ite (fun h => (goHeadP_ok N hI hb hz Z32 j32 h0 h1 h2 h3 h4 ht hu).weaken fun h' H => ?_) fun h =>
    .ite (fun _ => .let_ (Nat.le_refl _) fun l1 L1 e1 => .need fun ⟨g1, g2, g3, g4, g5, g6⟩ => ?_) fun _ => .need fun ⟨g1, g2, g3, g4, g5⟩ => ?_
  · rw [StepSays, ite_eq_left (k0.mp h)]; exact h' H
  · rw [StepSays, ite_eq_right (mt k0.mpr h)]
    have e1 : l1 (x + 5) = rd m .nd (b (Z + 16 * j + 2)) := e1.trans (vu.col .nd).now
    have w1 := vw _ L1
    have v1 : (&(x + 5) : Exp).eval m l1 = _ := e1
    have g1 : (&(x + 4) : Exp).eval m l1 / 2 ^ 62 = 2 := g1
    have g2 : (&(x + 5) : Exp).eval m l1 / 2 ^ 62 = 2 := g2
    have g3 : fnOf ((&(x + 4) : Exp).eval m l1) = fnOf ((&(x + 5) : Exp).eval m l1) := g3
    have g4 : _ < _ := g4
    have g5 : _ = argOf ((&(x + 4) : Exp).eval m l1) := g5
    have g6 : _ = argOf ((&(x + 5) : Exp).eval m l1) := g6
    rw [w1] at g1 g3 g5; rw [v1] at g2 g3 g6
    rw [cell 3 (by decide) _ L1, vj _ L1] at g4
    rw [sub 3 (by decide) 1 (by decide) _ L1] at g5
    rw [sub 3 (by decide) 2 (by decide) _ L1] at g6
    obtain ⟨A, d, rfl, a1, a2⟩ := binder_of N hI ht (.inr rfl) g1
    obtain ⟨A', d', rfl, a3, a4⟩ := binder_of N hI hu (.inr rfl) g2
    rw [g3] at a1; cases a1.symm.trans a3
    refine fun H => .body ?_
    have := (H _ g4).opens
    simpa only [g5, g6, tmAt, a2, a4, Option.getD_some] using this
  · rw [StepSays, ite_eq_right (mt k0.mpr h)]
    have g1 : _ < _ := g1
    have g2 : _ < _ := g2
    have g3 : _ = _ := g3
    have g4 : _ = _ := g4
    have g5 : _ = _ := g5
    rw [(cell 3 (by decide)).now, vj.now] at g1
    rw [(cell 4 (by decide)).now, vj.now] at g2
    rw [(sub 3 (by decide) 1 (by decide)).now, show (&(x + 2) : Exp).eval m l = _ from h2] at g3
    rw [(sub 3 (by decide) 2 (by decide)).now, (sub 4 (by decide) 1 (by decide)).now] at g4
    rw [(sub 4 (by decide) 2 (by decide)).now, vu.now] at g5
    intro H
    have k1 := (H _ g1).opens; have k2 := (H _ g2).opens
    rw [g3, g4] at k1; rw [g5] at k2
    simpa only [tmAt, ht, hu, Option.getD_some] using k1.trans k2

theorem stepsP_ok {z n : Exp} {Z K : Nat} (hz : Val m x l z Z) (hn : Val m x l n K) (Z32 : Z < 2 ^ 32) (K32 : K < 2 ^ 32) :
    Shows P m x (stepsP x z n) l (∀ j < K, HeadsAt Φ G.term b Z j) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine Shows.weaken (F := ∀ j < K, (∀ i < j, HeadsAt Φ G.term b Z i) → HeadsAt Φ G.term b Z j) (.all (Nat.le_refl _) hn (by omega) fun j hj l1 L1 e1 =>
    .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => .need' fun ⟨g1, g2⟩ =>
      .let_ (Nat.le_refl _) fun l5 L5 e5 => ?_) fun h j hj => ?_
  rotate_left
  · induction j using Nat.strongRecOn with
    | _ j ih => exact h j hj fun i hi => ih i hi (by omega)
  have L1z := hz.on L1 (Nat.le_refl _)
  have e2 : l2 (x + 1) = Z + 16 * j := e2.trans (((L1z.up (by omega)).nth (.loc e1 (by omega)) Z32 (by omega) : Val m (x + 1) l1 _ _).now)
  have e3 : l3 (x + 2) = b (Z + 16 * j + 1) := e3.trans ((Val.loc e2 (by omega) : Val m (x + 2) l2 _ _).at_ hb (by omega) 1).now
  have e4 : l4 (x + 3) = b (Z + 16 * j + 2) := e4.trans ((Val.loc ((L3 (x + 1) (by omega)).trans e2) (by omega) : Val m (x + 3) l3 _ _).at_ hb (by omega) 2).now
  have f3 : l4 (x + 2) = b (Z + 16 * j + 1) := (L4 (x + 2) (by omega)).trans e3
  obtain ⟨t, ht⟩ := usedC_ok N hI (show (&(x + 2) : Exp).eval m l4 = _ from f3) g1
  obtain ⟨u, hu⟩ := usedC_ok N hI (show (&(x + 3) : Exp).eval m l4 = _ from e4) g2
  have L15 := L2.trans ((L3.mono (by omega)).trans ((L4.mono (by omega)).trans (L5.mono (by omega))))
  have := goStepP_ok (Φ := Φ) (P := P) (x := x) N hI hb (hz.on (L1.trans (L15.mono (by omega))) (Nat.le_refl _)) Z32 (show j < 2 ^ 32 by omega) ((L15 x (by omega)).trans e1)
    ((L5 (x + 1) (by omega)).trans ((L4 (x + 1) (by omega)).trans ((L3 (x + 1) (by omega)).trans e2))) ((L5 (x + 2) (by omega)).trans f3) ((L5 (x + 3) (by omega)).trans e4)
    (e5.trans ((Val.loc f3 (by omega) : Val m (x + 4) l4 _ _).col .nd).now) ht hu
  exact .lower (this.weaken fun h h' => by simpa [HeadsAt, tmAt, ht, hu] using h h') (by omega)

def FormHeads (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (f a : Nat) : Prop :=
  ∀ j < b f + 1, Tree.Opens Φ (restAt T b f (tmAt T a) j) (if j < b f then piAt T b f j else tmAt T (b (f + 2)))

def ShownSays (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) : Prop :=
  ∀ p < b (q + 3), ∀ i < b (b (q + 4) + 16 * p + 3), let c := ctorCell b (b (q + 4) + 16 * p) i
    ∀ f < b c, FormHeads Φ T b (b (b (c + 2) + f)) (b (b (c + 1) + 2 * f))

omit N [CmpHost N B] in
theorem shownP_ok {eq z n : Exp} {q Z K : Nat} (hq : Val m x l eq q) (q32 : q < 2 ^ 32) (hz : Val m x l z Z) (hn : Val m x l n K) (Z32 : Z < 2 ^ 32)
    (H : ∀ j < K, HeadsAt Φ G.term b Z j) (R : ∀ p < b (q + 3), ∀ i < b (b (q + 4) + 16 * p + 3), let c := ctorCell b (b (q + 4) + 16 * p) i
      ∀ f < b c, let F := b (b (c + 2) + f); ∀ j < b F, piAt G.term b F j = .pi (piDom (piAt G.term b F j)) (piCod (piAt G.term b F j))) :
    Shows P m x (shownP x eq z n) l (ShownSays Φ G.term b q) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have q4 := b32 (q + 4)
  refine .all (Nat.le_refl _) (hq.at_ hb (by omega) 3) (by have := b32 (q + 3); omega) fun p hp l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => ?_
  have p32 : p < 2 ^ 32 := by have := b32 (q + 3); omega
  obtain ⟨A, hA⟩ : ∃ A, A = b (q + 4) + 16 * p := ⟨_, rfl⟩
  have e2 : l2 (x + 1) = A := e2.trans (((((hq.on L1 (Nat.le_refl _)).up (by omega)).at_ hb (by omega) 4).nth (.loc e1 (by omega)) q4 p32 : Val m (x + 1) l1 _ _).now.trans hA.symm)
  rw [← hA]
  have R := R p hp
  rw [← hA] at R
  have A41 : A < 2 ^ 41 := by omega
  have vA : Val m (x + 2) l2 (&(x + 1)) A := .loc e2 (by omega)
  refine .all (Nat.le_refl _) (vA.at_ hb A41 3) (by have := b32 (A + 3); omega) fun i hi l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  have i32 : i < 2 ^ 32 := by have := b32 (A + 3); omega
  obtain ⟨c, hc⟩ : ∃ c, c = ctorCell b A i := ⟨_, rfl⟩
  have e4 : l4 (x + 3) = c := e4.trans (((((vA.on L3 (Nat.le_refl _)).up (by omega)).at_ hb A41 4).nth (.loc e3 (by omega)) (b32 _) i32 : Val m (x + 3) l3 _ _).now.trans hc.symm)
  have R := R i hi
  simp only [← hc] at R ⊢
  have c41 : c < 2 ^ 41 := by rw [hc]; unfold ctorCell; have := b32 (A + 4); omega
  have vc : Val m (x + 4) l4 (&(x + 3)) c := .loc e4 (by omega)
  refine .all (Nat.le_refl _) (vc.cell hb) (by have := b32 c; omega) fun f hf l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => ?_
  have f32 : f < 2 ^ 32 := by have := b32 c; omega
  have c1 := b32 (c + 1); have c2 := b32 (c + 2)
  obtain ⟨F, hF⟩ : ∃ F, F = b (b (c + 2) + f) := ⟨_, rfl⟩
  have F32 : F < 2 ^ 32 := hF ▸ b32 _
  have vc5 : Val m (x + 5) l5 (&(x + 3)) c := (vc.on L5 (Nat.le_refl _)).up (by omega)
  have e6 : l6 (x + 5) = F := e6.trans (((((vc5.at_ hb c41 2).add (.loc e5 (by omega)) (by omega)).cell hb)).now.trans hF.symm)
  have R := R f hf
  simp only [← hF] at R ⊢
  have vF : Val m (x + 6) l6 (&(x + 5)) F := .loc e6 (by omega)
  have F0 := b32 F; have F1 := b32 (F + 1); have F13 := b32 (F + 13)
  refine .all (Nat.le_refl _) ((vF.cell hb).add .lit (by omega)) (by omega) fun j hj l7 L7 e7 => ?_
  have L26 : Below x l l6 := L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans ((L4.mono (by omega)).trans ((L5.mono (by omega)).trans (L6.mono (by omega))))))
  have L27 : Below x l l7 := L26.trans (L7.mono (by omega))
  have vF7 : Val m (x + 7) l7 (&(x + 5)) F := (vF.on L7 (Nat.le_refl _)).up (by omega)
  have vj7 : Val m (x + 7) l7 (&(x + 6)) j := .loc e7 (by omega)
  have vc7 : Val m (x + 7) l7 (&(x + 3)) c := .loc ((L7 (x + 3) (by omega)).trans ((L6 (x + 3) (by omega)).trans ((L5 (x + 3) (by omega)).trans e4))) (by omega)
  have vf7 : Val m (x + 7) l7 (&(x + 4)) f := .loc ((L7 (x + 4) (by omega)).trans ((L6 (x + 4) (by omega)).trans e5)) (by omega)
  have hx0 : (&(x + 6) ≐ #0 : Cnd).holds m l7 ↔ j = 0 := by show l7 (x + 6) = 0 ↔ _; rw [e7]
  refine .lower (.pick (v := if j = 0 then b (b (c + 1) + 2 * f) else argOf (rd m .nd (b (b (F + 1) + 4 * (j - 1))))) (fun h => ?_) (fun h => ?_) fun l8 L8 i8 => ?_) (Nat.le_refl _)
  · rw [ite_eq_left (hx0.mp h)]
    have := (((vc7.at_ hb c41 1).add (vf7.shl 1 (by omega)) (by omega)).cell hb).now
    rwa [Nat.mul_comm f] at this
  · have h : j ≠ 0 := fun h' => h (hx0.mpr h')
    rw [ite_eq_right h]
    have h1 : Val m (x + 7) l7 (&(x + 6) ⊟ #1) (j - 1) := fun l' L => by
      show ((&(x + 6) : Exp).eval m l' + 2 ^ 64 - 1) % 2 ^ 64 = _
      rw [vj7 _ L]; omega
    have := (((vF7.at_ hb (by omega) 1).add (h1.shl 2 (by omega)) (by omega)).cell hb).now
    show rd m .nd (Exp.eval m l7 _) % 2 ^ 31 = _
    rw [this, Nat.mul_comm (j - 1)]; rfl
  have i8 := i8.s
  have vF8 : Val m (x + 8) l8 (&(x + 5)) F := (vF7.on L8 (Nat.le_refl _)).up (by omega)
  have vj8 : Val m (x + 8) l8 (&(x + 6)) j := (vj7.on L8 (Nat.le_refl _)).up (by omega)
  have hx1 : (&(x + 6) ≺ L .bs (&(x + 5)) : Cnd).holds m l8 ↔ j < b F := by
    show (&(x + 6) : Exp).eval m l8 < (L .bs (&(x + 5))).eval m l8 ↔ _; rw [vj8.now, (vF8.cell hb).now]
  refine .lower (.pick (v := if j < b F then b (b (F + 1) + 4 * j) else b (F + 2)) (fun h => ?_) (fun h => ?_) fun l9 L9 i9 => ?_) (Nat.le_refl _)
  · rw [ite_eq_left (hx1.mp h)]
    have := (((vF8.at_ hb (by omega) 1).add (vj8.shl 2 (by omega)) (by omega)).cell hb).now
    rwa [Nat.mul_comm j] at this
  · rw [ite_eq_right fun h' => h (hx1.mpr h')]
    exact (vF8.at_ hb (by omega) 2).now
  have i9 := i9.s
  have i8 := (L9 (x + 7) (by omega)).trans i8
  have eL : restAt G.term b F (tmAt G.term (b (b (c + 1) + 2 * f))) j = tmAt G.term (l9 (x + 7)) := by
    rw [i8]
    cases j with
    | zero => rfl
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      have h := R j (by omega)
      show piCod (piAt G.term b F j) = _
      cases hT : G.term (b (b (F + 1) + 4 * j)) with
      | none => rw [piAt, tmAt, hT] at h; cases h
      | some t =>
        have e : piAt G.term b F j = t := by simp [piAt, tmAt, hT]
        rw [e] at h ⊢
        rw [h] at hT ⊢
        cases (hI.terms _ _ hT).node with
        | pi _ h1 => simp [tmAt, h1, piCod]
  have eR : (if j < b F then piAt G.term b F j else tmAt G.term (b (F + 2))) = tmAt G.term (l9 (x + 8)) := by
    rw [i9]; split <;> rfl
  rw [eL, eR]
  refine .ite (fun _ => .let_ (Nat.le_refl _) fun l10 L10 e10 => .need fun ⟨g1, g2, g3⟩ => ?_) fun h => .skip ?_
  · have L910 := L8.trans ((L9.mono (by omega)).trans (L10.mono (by omega)))
    have vF9 : Val m (x + 9) l9 (&(x + 5)) F := (vF8.on L9 (Nat.le_refl _)).up (by omega)
    have vj9 : Val m (x + 9) l9 (&(x + 6)) j := (vj8.on L9 (Nat.le_refl _)).up (by omega)
    obtain ⟨w, hw⟩ : ∃ w, w = b (b (F + 13) + j) := ⟨_, rfl⟩
    have w32 : w < 2 ^ 32 := hw ▸ b32 _
    have e10 : l10 (x + 9) = w := e10.trans ((((vF9.at_ hb (by omega) 13).add vj9 (by omega)).cell hb).now.trans hw.symm)
    have L210 : Below x l l10 := L27.trans (L910.mono (by omega))
    have vw : Val m (x + 10) l10 (&(x + 9)) w := .loc e10 (by omega)
    have vz : Val m (x + 10) l10 z Z := (hz.on L210 (Nat.le_refl _)).up (by omega)
    have g1 : _ < _ := g1
    have g2 : _ = _ := g2
    have g3 : _ = _ := g3
    rw [vw.now, ((hn.on L210 (Nat.le_refl _))).now] at g1
    rw [((vz.nth vw Z32 w32).at_ hb (by omega) 1).now] at g2
    rw [((vz.nth vw Z32 w32).at_ hb (by omega) 2).now] at g3
    have := (H w g1).opens
    rw [g2, g3] at this
    rwa [show (&(x + 7) : Exp).eval m l10 = l9 (x + 7) from L10 _ (by omega), show (&(x + 8) : Exp).eval m l10 = l9 (x + 8) from L10 _ (by omega)] at this
  · have h : l9 (x + 7) = l9 (x + 8) := Classical.byContradiction h
    rw [h]
    exact .heads .refl

end

end R.Blk

end Soulgem
