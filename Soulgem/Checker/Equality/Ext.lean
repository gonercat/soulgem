module

public import Soulgem.Checker.Equality.Mean

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

namespace World

variable {w : World B} {k : Nat} {P X t s : Tree}

theorem same_ext (hP : w.IsType P) {C D : (w.push k P hP).Tm} (h1 : w.Has (w.tm t) (fn C)) (h2 : w.Has (w.tm s) (fn D))
    (f1 : (k, P) ∉ t.atoms) (f2 : (k, P) ∉ s.atoms)
    (h : (w.push k P hP).Same (.app t (.atom k P)) (.app s (.atom k P))) : w.Same t s := by
  have a1 := fn_app h1 f1
  have a2 := fn_app h2 f2
  have prf {t : Tree} {C : (w.push k P hP).Tm} (h : w.Has (w.tm t) (fn C)) (a : (w.push k P hP).Has _ C)
      (p : (w.push k P hP).IsProof (.app t (.atom k P))) : w.IsProof t :=
    have ⟨_, hQ, hq⟩ := p
    ⟨_, fn_prop (term (uniq hq a) hQ), h⟩
  rcases h with ⟨p1, p2⟩ | h
  · exact .inl ⟨prf h1 a1 p1, prf h2 a2 p2⟩
  · have e := h (.inl ⟨_, a1⟩) (.inl ⟨_, a2⟩)
    exact .of_eq (ext h1 (conv h2 (fn_eq (regular a2) (uniq a2 (term e a1)))) f1 f2 e)

theorem same_struct {S : Name} {nf : Nat} {A : Tree} (st : w.Sat t) (ss : w.Sat s) (h1 : w.HasType t A) (h2 : w.HasType s A)
    (hS : w.Struct S nf (w.tm A)) (h : ∀ i < nf, w.Good (.proj S i t) → w.Good (.proj S i s) → w.Same (.proj S i t) (.proj S i s)) :
    w.Same t s :=
  have sat {x : Tree} {i} (hx : w.Sat x) : w.Sat (.proj S i x) := ⟨fun c hc => hc.elim (fun h => h ▸ hS.1) (hx.1 c), hx.2⟩
  .of_eq (hS.2.2 t s h1 h2 fun i hi t1 t2 => h i hi ⟨sat st, t1⟩ ⟨sat ss, t2⟩)

theorem push_isType (h : w.IsType P) (f : (k, P) ∉ t.atoms) (ht : w.IsType t) : (w.push k P h).IsType t :=
  lam_dom (push_elem (t := .lam t (.bvar 0)) h (fun h => h.elim f id)
    ⟨_, Judge.Lawful.lam (k := 0) ht ht.refl (fun h => h) (atom ht)⟩).typed

theorem same_one {l : Nat} {Q : Tree} (hP : w.IsType P) (hQ : (w.push k P hP).IsType Q) (q1 : w.DefEq P X) (q2 : (w.push k P hP).DefEq Q X)
    (cX : X.Closed) (f1 : (k, P) ∉ X.atoms) (f2 : (l, Q) ∉ X.atoms) (f3 : (l, Q) ∉ (Tree.atom k P).atoms)
    (h : ((w.push k P hP).push l Q hQ).Same (.atom k P) (.atom l Q)) (ct : t.Closed) (ht : w.HasType t X) (hs : w.HasType s X) : w.DefEq t s := by
  have cl (a : Tree) (d : Nat) : Tree.instAt a d X = X := Tree.instAt_of_reads a X d fun j hj => absurd hj (cX j)
  have x1 : (w.push k P hP).HasType (.atom k P) X := conv (atom hP) (push_eq hP (Tree.not_mem_own k P) f1 q1)
  have hx := push_has hQ f3 f2 x1
  have hy : ((w.push k P hP).push l Q hQ).HasType (.atom l Q) X := conv (atom hQ) (push_eq hQ (Tree.not_mem_own l Q) f2 q2)
  have e1 : (w.push k P hP).DefEq (.lam X (.atom k P)) (.lam X (.bvar 0)) :=
    xi (b := .atom k P) (b' := .bvar 0) hQ q2 q2 f3 (fun h => h) ⟨_, hx⟩ (h.at hx hy)
  have t1 : (w.push k P hP).HasType (.lam X (.atom k P)) (.pi X X) :=
    conv (Judge.Lawful.lam (b := .atom k P) hQ q2 f3 hx) (symm (by
      have := Judge.Lawful.pi (b := X) hQ q2 f2 (by rw [Tree.inst, cl]; exact regular hx)
      rwa [Tree.inst, cl] at this))
  have f4 (i : Nat) : (k, P) ∉ (Tree.lam X (.bvar i)).atoms := fun h => h.elim f1 id
  have f5 : (k, P) ∉ (Tree.pi X X).atoms := fun h => h.elim f1 f1
  have i1 : (Tree.lam X (.bvar 1)).inst (.atom k P) = .lam X (.atom k P) := congrArg (Tree.lam · _) (cl _ 0)
  have i2 : (Tree.lam X (.bvar 0)).inst (.atom k P) = .lam X (.bvar 0) := congrArg (Tree.lam · _) (cl _ 0)
  have i3 (a : Tree) : (Tree.pi X X).inst a = .pi X X := congrArg₂ Tree.pi (cl a 0) (cl a 1)
  have e2 : w.DefEq (.lam X (.lam X (.bvar 1))) (.lam X (.lam X (.bvar 0))) :=
    xi hP q1 q1 (f4 1) (f4 0) (i1 ▸ ⟨_, t1⟩) (by rw [i1, i2]; exact e1)
  have t2 : w.HasType (.lam X (.lam X (.bvar 1))) (.pi X (.pi X X)) :=
    conv (Judge.Lawful.lam hP q1 (f4 1) (by rw [i1]; exact t1)) (symm (by
      have := Judge.Lawful.pi (b := .pi X X) hP q1 f5 (by rw [i3]; exact regular t1)
      rwa [i3] at this))
  have t3 := t2.app ht
  rw [i3] at t3
  have t4 := t3.app hs
  have e3 := app_eq t4.typed (app_eq t3.typed e2 (Judge.Lawful.refl ht.typed)) (Judge.Lawful.refl hs.typed)
  have run {i : Nat} {r : Tree} (hr : (Tree.lam X (.bvar i)).inst t = .lam X r) (h : w.IsTyped (.app (.app (.lam X (.lam X (.bvar i))) t) s)) :
      w.DefEq (.app (.app (.lam X (.lam X (.bvar i))) t) s) (r.inst s) := by
    have e := app_eq h (beta (app_parts h).1.typed) (Judge.Lawful.refl (app_parts h).2.typed)
    rw [hr] at e
    exact trans e (beta (right e))
  have r1 := run (i := 1) (r := t) (congrArg (Tree.lam · _) (cl _ 0)) t4.typed
  have r0 := run (i := 0) (r := .bvar 0) (congrArg (Tree.lam · _) (cl _ 0)) (right e3)
  rw [show t.inst s = t from Tree.inst_of_closed ct s] at r1
  exact trans (symm r1) (trans e3 r0)

theorem ty_not_one (hT : w.IsType t) (ht : w.HasType t X) (ct : t.Closed)
    (h : ∀ t s : Tree, t.Closed → w.HasType t X → w.HasType s X → w.DefEq t s) : False := by
  have zero {v : World B} : v.HasType (.sort .zero) (.sort (.succ .zero)) := sort room_zero
  have ty {v : World B} : v.IsType (.sort .zero) := ty_sort zero
  -- `F` is the proposition `∀ p : Prop, p`.
  have pF {v : World B} : v.HasType (.pi (.sort .zero) (.bvar 0)) (.sort .zero) :=
    term (symm (Judge.Lawful.pi (k := 0) (b := .bvar 0) ty ty.refl (fun h => h) (ty_sort (atom ty)))) (fn_prop (atom ty))
  have cF : (Tree.pi (.sort .zero) (.bvar 0)).Closed := fun j hj => hj.elim id nofun
  have ct' (a : Tree) (d : Nat) : Tree.instAt a d t = t := Tree.instAt_of_reads a t d fun j hj => absurd hj (ct j)
  have into {P : Tree} {l} (cP : P.Closed) (hl : LevelEq (.imax l (.succ .zero)) (.succ .zero)) (hP : w.HasType P (.sort l)) :
      w.HasType (.pi P t) X ∧ (Tree.pi P t).Closed := by
    obtain ⟨k, -, f⟩ := Tree.exists_fresh P P t
    have hP' := ty_sort hP
    have e : t.inst (.atom k P) = t := ct' _ 0
    have p := Judge.Lawful.pi (b := t) hP' (Judge.Lawful.refl (ty_typed hP')) f (by rw [e]; exact push_isType hP' f hT)
    rw [e, tm_push hP' f] at p
    exact ⟨term (symm p) (fn_small hl hP hT ht), fun j hj => hj.elim (cP j) (ct (j + 1))⟩
  have ⟨a1, c1⟩ := into (P := .sort .zero) (fun _ h => h) (fun _ => rfl) zero
  have a2 := (into cF (fun _ => rfl) pF).1
  have e := h _ _ c1 a1 a2
  have h1 := pi_type a1.typed
  obtain ⟨k, f1, f2⟩ := Tree.exists_fresh (.pi (.sort .zero) t) (.pi (.sort .zero) t) (.pi (.pi (.sort .zero) (.bvar 0)) t)
  have f := conv (atom h1) (push_eq h1 f1 f2 e)
  have g := atom (k := k) h1
  obtain ⟨l, f3, f4⟩ := Tree.exists_fresh (.sort .zero) (.atom k (.pi (.sort .zero) t)) (.pi (.pi (.sort .zero) t) (.pi (.pi (.sort .zero) (.bvar 0)) t))
  have g := push_has (k := l) ty f3 (fun h => f4 (.inl h)) g
  have f := push_has (k := l) ty f3 (fun h => f4 (.inr h)) f
  have p := atom (w := w.push k _ h1) (k := l) ty
  exact ty_not_proof (ty_sort p) ⟨_, pF, f.arg (g.app p).typed⟩

end World

namespace R

variable {m : Mem} {G : Ghost} {W : Named B} {a b r v y D E C C' k : Nat}

section
variable (m : Mem) (G : Ghost)

def StructV (B : Judge Φ) (T : Nat) (S : Name) (n : Nat) : Prop := ∀ (W : Named B) A, Fill m G W T A → W.Good A →
  W.Struct S n (W.tm A)

def IsProj (p z i v : Nat) : Prop := kind m p = 10 ∧ rd m .va p = z ∧ rd m .vb p = i ∧ rd m .vc p = v

end

theorem EqV.ext (V : Vals m G) (ia : Is m a) (ba : bnd m a ≤ k) (ib : Is m b) (bb : bnd m b ≤ k)
    (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (hD : FunV m G B a D) (hE : FunV m G B b E) (iD : Is m D)
    (bD : bnd m D ≤ k) (hy : IsVar m y D k) (hC : AppV m G B a y C) (hC' : AppV m G B b y C') (h1 : EqV m G B D E)
    (h2 : EqV m G B C C') : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  obtain ⟨A₁, u₁, s1, T₁, c1, r1, d1, x₁, t1⟩ := hD W t f1 g1
  obtain ⟨A₂, u₂, s2, T₂, c2, r2, d2, x₂, t2⟩ := hE W s f2 g2
  obtain ⟨P, hP, sP, h5, h6, h7, h8⟩ := open_var V hy iD bD s1 T₁ c1 r1 d1 [t, s, x₁, x₂]
  have hA := World.tyEq_of (T₁.good s1) (T₂.good s2) r1 r2 (h1.fill d1 d2 (r1.1.sat s1) (r2.1.sat s2)) T₁ T₂
  obtain ⟨C₁, t1⟩ := t1 k P hP h5 (h6 _ (by simp))
  obtain ⟨C₂, t2⟩ := t2 k P hP (trans h5 hA) (h6 _ (by simp))
  have good {t : Tree} {C : (W.push k P hP).Tm} (g : W.Good t) (f : (k, P) ∉ t.atoms) (h : W.Has (W.tm t) (World.fn C)) :
      (W.push k P hP).Good (.app t (.atom k P)) :=
    have h1 := World.push_sat_old hP f g.1
    have h2 := World.push_atom_sat (k := k) hP sP
    ⟨⟨fun c hc => hc.elim (h1.1 c) (h2.1 c), fun x hx => hx.elim (h1.2 x) (h2.2 x)⟩, .inl ⟨_, fn_app h f⟩⟩
  have k1 := good g1 (h6 t (by simp)) t1
  have k2 := good g2 (h6 s (by simp)) t2
  obtain ⟨x₁, d3, r3⟩ := hC (W.push k P hP) t _ (h8 a t (by simp) ia ba f1) h7 k1
  obtain ⟨x₂, d4, r4⟩ := hC' (W.push k P hP) s _ (h8 b s (by simp) ib bb f2) h7 k2
  exact World.same_ext hP t1 t2 (h6 t (by simp)) (h6 s (by simp)) ((h2.fill d3 d4 (r3.1.sat k1.1) (r4.1.sat k2.1)).unred₂ r3 r4 k1 k2)

theorem EqV.one {x l : Nat} (V : Vals m G) (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (kD : kind m D ≠ 11) (hD : TyV m G B a D)
    (hE : TyV m G B b E) (iD : Is m D) (bD : bnd m D ≤ k) (hx : IsVar m x D k) (ix : Is m x) (bx : bnd m x ≤ l)
    (bD' : bnd m D ≤ l) (hy : IsVar m y D l) (h1 : EqV m G B D E) (h2 : EqV m G B x y) : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  have key (W : Named B) (f1 : Fill m G W a t) (f2 : Fill m G W b s) (g1 : W.GoodE t) (g2 : W.GoodE s) :
      ∃ X, W.HasType t X ∧ W.HasType s X ∧ ∀ t s : Tree, t.Closed → W.HasType t X → W.HasType s X → W.DefEq t s := by
    obtain ⟨X, d1, s1, t1⟩ := hD.fill kD f1 g1
    obtain ⟨Y, d2, t2⟩ := hE W s f2 g2
    have tX := regular t1
    refine ⟨X, t1, conv t2 (Judge.Lawful.symm ((h1 W _ Y (.inl ⟨X, d1, s1, rfl⟩) d2).types tX (regular t2))), fun t s ct ht hs => ?_⟩
    obtain ⟨P, hP, sP, h3, h4, h5, h6⟩ := open_var V hx iD bD s1 tX d1.closed (.refl X) d1 [X]
    have fX := h4 X (.head _)
    obtain ⟨Q, hQ, sQ, h7, h8, h9, h10⟩ := open_var (W := W.push k P hP) V hy iD bD' (World.push_sat_old hP fX s1) (World.push_isType hP fX tX)
      d1.closed (.refl X) (h6 D X (.head _) iD bD d1) [X, .atom k P]
    have f3 := h8 (.atom k P) (by simp)
    exact World.same_one hP hQ h3 h7 d1.closed fX (h8 X (by simp)) f3
      (h2.fill (h10 x _ (by simp) ix bx h5) h9 (World.push_sat_old hQ f3 (World.push_atom_sat hP sP)) (World.push_atom_sat hQ sQ)) ct ht hs
  have ⟨X, x1, x2, x3⟩ := key W.up f1.up f2.up (World.Good.up g1) (World.Good.up g2)
  have ⟨_, t1, t2, h⟩ := key W f1 f2 ⟨g1.1, g1.2.resolve_right fun h => World.ty_not_one (World.up_isType h) x1 f1.closed x3⟩
    ⟨g2.1, g2.2.resolve_right fun h => World.ty_not_one (World.up_isType h) x2 f2.closed x3⟩
  exact .of_eq (h t s f1.closed t1 t2)

theorem FunV.lam (hv : BindV m G B 1 v) (hD : DomV m G B v D) : FunV m G B v D := by
  intro W t f g
  obtain ⟨A, b, rfl⟩ := hv W t f
  obtain ⟨s1, -, t1⟩ := binder_parts g
  obtain ⟨u, d1, r1⟩ := hD W 1 A b f (t1.good s1)
  refine ⟨A, u, s1, t1, closed_parts f.closed, r1, d1, b, fun k P h q fr => ?_⟩
  obtain ⟨C, hC⟩ := lam_body h g.2 q fr
  exact ⟨C, Judge.Lawful.lam h q fr hC⟩

theorem FunV.of_type {T T' : Nat} (h1 : TyV m G B v T) (h2 : RedV m G B T T') (kT : kind m T' ≠ 11)
    (hv : BindV m G B 2 T') (hD : DomV m G B T' D) : FunV m G B v D := by
  have key (W : Named B) (t : Tree) (f : Fill m G W v t) (g : W.GoodE t) : ∃ A b, Fill m G W T' (.pi A b) ∧ W.Sat (.pi A b) ∧ W.HasType t (.pi A b) := by
    obtain ⟨X, d1, s1, t1⟩ := h1.fill (fun h => kT (h2.1 h ▸ h)) f g
    obtain ⟨u, d2, r1⟩ := h2.2 W X d1 (World.IsType.good (regular t1) s1)
    obtain ⟨A, b, rfl⟩ := hv W u d2
    exact ⟨A, b, d2, r1.1.sat s1, World.HasType.red t1 s1 r1⟩
  intro W t f g
  have ⟨A, b, d2, s2, t2⟩ := key W t f ⟨g.1, g.2.resolve_right fun h =>
    have ⟨_, _, _, _, h'⟩ := key W.up t f.up (World.Good.up g); World.ty_not_pi (World.up_isType h) h'⟩
  have g : W.Good (binder 2 A b) := World.IsType.good (regular t2) s2
  obtain ⟨s3, -, t3⟩ := binder_parts g
  obtain ⟨u, d3, r3⟩ := hD W 2 A b d2 (t3.good s3)
  exact ⟨A, u, s3, t3, closed_parts (q := 2) d2.closed, r3, d3, b, fun k P h q fr =>
    ⟨_, conv t2 (Judge.Lawful.pi h q fr (pi_body h g.2 q fr))⟩⟩

theorem EqV.struct {A A' T z n : Nat} {S : Name} (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (hA : TyV m G B a A)
    (hA' : TyV m G B b A') (hT : RedV m G B A T) (kT : kind m T ≠ 11) (hS : StructV m G B T S n)
    (hz : G.name z = some S) (h1 : EqV m G B A A')
    (h : ∀ i < n, ∃ p q, IsProj m p z i a ∧ IsProj m q z i b ∧ EqV m G B p q) : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  have key (W : Named B) (f1 : Fill m G W a t) (f2 : Fill m G W b s) (g1 : W.GoodE t) (g2 : W.GoodE s) :
      ∃ u, W.Struct S n (W.tm u) ∧ W.HasType t u ∧ W.HasType s u := by
    obtain ⟨X, d1, s1, t1⟩ := hA.fill (fun h => kT (hT.1 h ▸ h)) f1 g1
    obtain ⟨Y, d2, t2⟩ := hA' W s f2 g2
    obtain ⟨u, d3, r1⟩ := hT.2 W X d1 (World.IsType.good (regular t1) s1)
    have t3 : W.HasType s X := conv t2 (Judge.Lawful.symm ((h1 W _ Y (.inl ⟨X, d1, s1, rfl⟩) d2).types (regular t1) (regular t2)))
    have t1 := World.HasType.red t1 s1 r1
    exact ⟨u, hS W u d3 (World.IsType.good (regular t1) (r1.1.sat s1)), t1, World.HasType.red t3 s1 r1⟩
  have ⟨_, hS', x1, x2⟩ := key W.up f1.up f2.up (World.Good.up g1) (World.Good.up g2)
  have ⟨u, hS, t1, t2⟩ := key W f1 f2 ⟨g1.1, g1.2.resolve_right fun h => hS'.2.1 _ x1 (World.up_isType h)⟩
    ⟨g2.1, g2.2.resolve_right fun h => hS'.2.1 _ x2 (World.up_isType h)⟩
  refine World.same_struct g1.1 g2.1 t1 t2 hS fun i hi k1 k2 => ?_
  obtain ⟨p, q, ⟨p1, p2, rfl, p4⟩, ⟨q1, q2, q3, q4⟩, hpq⟩ := h i hi
  refine hpq.fill (.proj p1 (p2 ▸ hz) (p4 ▸ f1)) ?_ k1.1 k2.1
  exact q3 ▸ .proj q1 (q2 ▸ hz) (q4 ▸ f2)

end R

end Soulgem
