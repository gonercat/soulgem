module

public import Soulgem.Checker.Infer.App
public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ}

noncomputable def Named.base (W : Named B) : Named B where
  toWorld := ⟨W.env, W.place, W.builds, .nil, .nil, W.lv, fun _ => none⟩
  nm := fun _ => none

section
variable {W : Named B} {m : Mem} {G : Ghost} {s t T : Tree} {v r : Nat}

theorem base_tr {e} (h : W.base.tr t = some e) : W.tr t = some e.wkClosed := by
  have h1 := go_subst (interp B W.env W.place W.lv) t (fun _ => none) [] (fun i : Var 0 => i.elim0) (m := W.n)
  have h2 : (Val.sub (fun _ => none) (fun i : Var 0 => i.elim0) : Val W.ζ W.ℓ W.n) = fun _ => none := rfl
  rw [h2, List.map_nil] at h1
  have h1 := h1.trans (congrArg (Option.map _) h)
  have h3 : ∀ {n} (t : Tree) (v : Val W.ζ W.ℓ n) (bv) x,
      go (interp B W.env W.place W.lv) (fun _ => none) bv t = some x → go (interp B W.env W.place W.lv) v bv t = some x := by
    intro n t
    induction t generalizing n with
    | atom => intro v bv x h; simp [go] at h
    | bvar | sort | const | lit => exact fun _ _ _ h => h
    | app f a hf ha =>
      intro v bv x h
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨a₁, h1, a₂, h2, h3⟩ := h
      exact ⟨a₁, hf _ _ _ h1, a₂, ha _ _ _ h2, h3⟩
    | lam A b hf ha | pi A b hf ha =>
      intro v bv x h
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨a₁, h1, a₂, h2, h3⟩ := h
      exact ⟨a₁, hf _ _ _ h1, a₂, ha _ _ _ h2, h3⟩
    | letE A v b hA hv hb =>
      intro v bv x h
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨a₁, h1, a₂, h2, a₃, h3, h4⟩ := h
      exact ⟨a₁, hA _ _ _ h1, a₂, hv _ _ _ h2, a₃, hb _ _ _ h3, h4⟩
    | proj S i e he =>
      intro v bv x h
      rw [go] at h ⊢
      split at h
      · obtain ⟨a₂, h2, h3⟩ := Option.map_eq_some_iff.mp h
        rw [ite_eq_left ‹_›]; exact Option.map_eq_some_iff.mpr ⟨a₂, he _ _ _ h2, h3⟩
      · cases h
  rw [World.tr, h3 t W.val [] _ h1]
  exact congrArg some (wkClosed_subst (n := 0) e _)

theorem base_ty {e T : Expr W.ζ W.ℓ 0} (h : W.env[.nil] ⊢ e : T) : W.env[W.Γ] ⊢ e.wkClosed : T.wkClosed :=
  Defeq.wkClosed h

theorem base_hasType (h : W.base.HasType s T) : W.HasType s T := by
  obtain ⟨s', T', e1, e2, h⟩ := h
  exact ⟨_, _, base_tr e1, base_tr e2, base_ty (W := W) h⟩

theorem base_same (h : W.base.SameTy s t) : W.SameTy s t := by
  obtain ⟨s', t', T, e1, e2, h1, h2⟩ := h
  exact ⟨_, _, _, base_tr e1, base_tr e2, base_ty (W := W) h1, base_ty (W := W) h2⟩

theorem base_atoms (h : W.base.Sat t) : t.atoms = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨_, _, e, _⟩ := h.2 x hx
  simp [World.tr, go, Named.base] at e

theorem base_sat (h : W.base.Sat t) : W.Sat t :=
  ⟨h.1, by simp [base_atoms h]⟩

theorem sat_base (h : W.Sat t) (ha : t.atoms = ∅) : W.base.Sat t := ⟨h.1, by simp [ha]⟩

theorem base_fill (h : Fill m G W.base v t) : Fill m G W v t := by
  induction h with
  | blank h1 h2 h3 =>
    obtain ⟨t', P, e, hP, ht⟩ := h2
    exact .blank h1 ⟨_, _, base_tr e, by rw [← Expr.wkClosed_sort]; exact base_ty (W := W) hP, base_ty (W := W) ht⟩ h3
  | leaf h1 h2 h3 h4 => exact .leaf h1 h2 h3 h4
  | var _ h => cases h
  | clo ρ h1 h2 h3 h4 _ ih => exact .clo ρ h1 h2 h3 h4 ih
  | capp as h1 h2 h3 _ ih => exact .capp as h1 h2 h3 ih
  | happ as h1 _ h3 _ ih1 ih2 => exact .happ as h1 ih1 h3 ih2
  | proj h1 h2 _ ih => exact .proj h1 h2 ih

theorem below_of_atoms {n : Nat} (h : t.atoms = ∅) : t.Below n := fun _ _ hk => by simp [h] at hk

theorem Jd.closed {n k I : Nat} {E τ E' τ' : Nat → Nat} {tt : Tree} (h : Jd m G B n E τ I tt (HasTy m G n r))
    (hr : ∀ i, ¬ tt.reads i) (ha : tt.atoms = ∅) :
    Jd m G B k E' τ' I tt (HasTy m G k r) := by
  intro o ps us hi W ρ he hs
  have a0 : ((tt.instL ps us).close ρ 0).atoms = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    rcases Tree.atoms_close_reads _ 0 x hx with h' | ⟨j, h1, -⟩
    · simp [Tree.atoms_instL _ _ _ ha] at h'
    · exact hr _ ((Tree.reads_instL _ _ _ _).mp h1)
  exact (h o ps us hi W.base ρ ⟨he.closed, fun i hi => absurd hi (hr i)⟩ (sat_base hs a0)).imp
    (fun ⟨T, h1, h2, _, h3⟩ => ⟨T, base_fill h1, base_sat h2, below_of_atoms (base_atoms h2), base_hasType h3⟩)
    fun ⟨h1, f, h2, h3, _, h4⟩ => ⟨h1, f, base_fill h2, base_sat h3, below_of_atoms (base_atoms h3), base_same h4⟩

end

class Stat (B : Blocks Φ) where
  gls : List Nat
  high : ∀ i ∈ gls, 10 ≤ i ∧ i < 2 ^ 32
  seen : Mem → Ghost → Nat → Tree → Prop
  keep : ∀ {m m' G G' I t}, Grow m G m' G' → epoch m' = epoch m → (∀ i ∈ gls, rd m' .gl i = rd m .gl i) →
    seen m G I t → seen m' G' I t
  plain : ∀ {m G I I' t}, (∀ ps us, t.instL ps us = t) → seen m G I t → (G.inst I').isSome → seen m G I' t
  bvar : ∀ {m G I} i, (G.inst I).isSome → seen m G I (.bvar i)
  app : ∀ {m G I f a}, seen m G I f → seen m G I a → seen m G I (.app f a)
  lam : ∀ {m G I A b}, seen m G I A → seen m G I b → seen m G I (.lam A b)
  pi : ∀ {m G I A b}, seen m G I A → seen m G I b → seen m G I (.pi A b)
  letE : ∀ {m G I A v b}, seen m G I A → seen m G I v → seen m G I b → seen m G I (.letE A v b)

variable [Stat B]

section
variable (m : Mem) (G : Ghost)

def Got (B : Blocks Φ) [Stat B] (n : Nat) (E τ : Nat → Nat) (I : Nat) (tt : Tree) (P : Nat → Named B → Tree → Prop) : Prop :=
  Stat.seen B m G I tt ∧ ∀ N ≤ n, Jd m G B N E τ I tt (P N)

def from_ (t : Nat) : Nat := if (rd m .mk t).testBit 30 then 0 else ctz (rd m .mk t)

def valsOf (E : Nat → Nat) (l i : Nat) : Nat := E (2 * (i - l) + 1)
def typesOf (E : Nat → Nat) (l i : Nat) : Nat := E (2 * (i - l))

def InRow (B : Blocks Φ) (l : Nat) (E : Nat → Nat) (I : Nat) (tt : Tree) (P : Nat → Named B → Tree → Prop) : Prop :=
  ∀ n, l ≤ n → E (2 * (n - l)) = 0 → (∀ j < n - l, E (2 * j) ≠ 0) →
    (∀ i, tt.reads i → Is m (valsOf E l i) ∧ Is m (typesOf E l i)) ∧
      ∀ N ≤ n, Jd m G B N (valsOf E l) (typesOf E l) I tt (P N)

def RowP (t r N : Nat) (W : Named B) (s : Tree) : Prop :=
  if rd m .nd t / 2 ^ 62 = 1 then HasAll N (fun W T => Fill m G W r T) W s else HasTy m G N r W s

def KeyRow (B : Blocks Φ) [Stat B] (t k r : Nat) : Prop := ∀ tt E I, G.term t = some tt → G.hist k = some (E, I) → Is m r ∧
  Stat.seen B m G I tt ∧ if rd m .mk t % 2 ^ 31 = 0 then (∀ i, ¬ tt.reads i) ∧ ∀ N,
    Jd m G B N (fun _ => 0) (fun _ => 0) I tt (HasTy m G N r)
  else InRow m G B (from_ m t) E I tt (RowP m G t r)

open Classical in
noncomputable def chain (M : Nat → Prop) (n : Nat) (E τ E₀ : Nat → Nat) : Nat → Nat → Nat
  | 0 => pushN (n + 1) E₀
  | p + 1 => if M p then pushN (E p) (pushN (τ p) (chain M n E τ E₀ p)) else chain M n E τ E₀ p

def ExactRow (B : Blocks Φ) [Stat B] (t k r : Nat) : Prop := ∀ u tt n E τ E₀ I, t = u + 2 ^ 31 → G.term u = some tt →
  (∀ i, tt.reads i → i < n) → G.hist k = some (chain tt.reads n E τ E₀ n, I) → Is m r ∧
    (∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) ∧ Stat.seen B m G I tt ∧ ∀ N ≤ n, Jd m G B N E τ I tt (RowP m G u r N)

def RowOk (B : Blocks Φ) [Stat B] (t k r : Nat) : Prop := KeyRow m G B t k r ∧ ExactRow m G B t k r

variable {m G} in
theorem RowOk.of_none {B : Blocks Φ} [Stat B] {t k r : Nat} (h : G.hist k = none) : RowOk m G B t k r :=
  ⟨fun _ _ _ _ h' => absurd (h.symm.trans h') nofun, fun _ _ _ _ _ _ _ _ _ _ h' => absurd (h.symm.trans h') nofun⟩

inductive NodeX (t : Nat) : Tree → Prop
  | lam {A b} : rd m .nd t / 2 ^ 62 = 1 → G.term (fnOf (rd m .nd t)) = some A → NodeX t (.lam A b)
  | pi {A b} : rd m .nd t / 2 ^ 62 = 2 → G.term (fnOf (rd m .nd t)) = some A → NodeX t (.pi A b)
  | letE {A v b} : rd m .nd t / 2 ^ 58 = 51 → G.term (part m t 0) = some A → NodeX t (.letE A v b)
  | proj {S i e} : rd m .nd t / 2 ^ 58 = 52 →
      G.term (rd m (if t < 2 ^ 30 then .jt else .jw) (idxOf (rd m .nd t) * 3 + 2)) = some e → NodeX t (.proj S i e)
  | app {f a} : rd m .nd t < 2 ^ 62 → NodeX t (.app f a)
  | bvar {i} : rd m .nd t / 2 ^ 58 = 48 → NodeX t (.bvar i)
  | sort {l} : rd m .nd t / 2 ^ 58 = 49 → NodeX t (.sort l)
  | const {c us} : rd m .nd t / 2 ^ 58 = 50 → NodeX t (.const c us)
  | lit {l} : 52 < rd m .nd t / 2 ^ 58 → NodeX t (.lit l)

structure Rows (B : Blocks Φ) [Stat B] : Prop where
  term : ∀ t tt, G.term t = some tt → tt.atoms = ∅ ∧ NodeX m G t tt
  sorts : ∀ a b t, G.leaf 1 a b = some t → ∃ l, t = .sort l
  kept : ∀ i, rd m .gt i ≤ ser m ∧ RowOk m G B (rd m .gk i) (rd m .gt i) (rd m .gv i)
  blank : rd m .m4 1 = 0
  types : ∀ v, Is m v → rd m .m4 v ≠ 0 → Is m (rd m .m4 v) ∧ TypeOfOk m G B v (rd m .m4 v)

end

variable {m m' m'' : Mem} {G G' G'' : Ghost} {W : Named B} {n I r a b : Nat} {E τ : Nat → Nat} {tt : Tree}
  {P P' : Named B → Tree → Prop}

theorem HasTy.fwd (K : Grow m G m' G') (V : Vals m G) (hr : Is m r) {W : Named B} {s} (h : HasTy m G n r W s) :
    HasTy m' G' n r W s := by
  refine h.imp (fun ⟨T, h1, h2⟩ => ⟨T, h1.fwd K V hr, h2⟩) fun ⟨h1, f, h2, h3⟩ => ⟨(K.kind hr).trans h1, f, ?_, h3⟩
  rw [K.va hr]
  refine h2.fwd K V ?_
  cases (V r hr).shape <;> first | assumption | omega

theorem TypeOfOk.fwd {v : Nat} (K : Grow m G m' G') (V : Vals m G) (iv : Is m v) (ir : Is m r) (h : TypeOfOk m G B v r) :
    TypeOfOk m' G' B v r := fun W n u f g b => (h W n u (f.back K V iv) g b).fwd K V ir

theorem PairOk.move (K : Grow m G m' G') (V : Vals m G) (ha : Is m a) (hb : Is m b) :
    PairOk m' G' B a b ↔ PairOk m G B a b := by
  have h11 : kind m a = 11 → Is m (rd m .va a) := fun h => by cases (V a ha).shape <;> first | assumption | omega
  constructor <;> intro h W n T' h1 h2 h3 h4
  · obtain ⟨p, q⟩ := h W n T' (h1.fwd K V hb) h2 h3 h4
    exact ⟨fun T h => p T (h.fwd K V ha), fun e f h => q ((K.kind ha).trans e) f (by rw [K.va ha]; exact h.fwd K V (h11 e))⟩
  · obtain ⟨p, q⟩ := h W n T' (h1.back K V hb) h2 h3 h4
    refine ⟨fun T h => p T (h.back K V ha), fun e f h => ?_⟩
    rw [K.kind ha] at e; rw [K.va ha] at h
    exact q e f (h.back K V (h11 e))

theorem PairOk.back (K : Grow m G m' G') (V : Vals m G) (ha : Is m a) (hb : Is m b) (h : PairOk m' G' B a b) :
    PairOk m G B a b := (PairOk.move K V ha hb).mp h

structure Pairs (m m' : Mem) : Prop where
  le : rd m .gl 8 ≤ rd m' .gl 8
  same : ∀ j < rd m .gl 8, rd m' .oa j = rd m .oa j ∧ rd m' .ob j = rd m .ob j

theorem Pairs.refl (m : Mem) : Pairs m m := ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Pairs.trans (h : Pairs m m') (h' : Pairs m' m'') : Pairs m m'' :=
  ⟨Nat.le_trans h.le h'.le, fun j hj => ⟨(h'.same j (Nat.lt_of_lt_of_le hj h.le)).1.trans (h.same j hj).1,
    (h'.same j (Nat.lt_of_lt_of_le hj h.le)).2.trans (h.same j hj).2⟩⟩

theorem Owed.back (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m') (h : Owed m' G' B) : Owed m G B :=
  fun j hj ha hb => by
    obtain ⟨e1, e2⟩ := p.same j hj
    have := h j (Nat.lt_of_lt_of_le hj p.le)
    rw [e1, e2] at this
    exact (this (K.is ha) (K.is hb)).back K V ha hb

theorem EntryOk.back {e t a} (K : Grow m G m' G') (V : Vals m G) (he : Is m e) (ht : Is m t)
    (h : EntryOk m' G' W n e t a) : EntryOk m G W n e t a := by
  obtain ⟨h1, h2, ⟨u, h3, h4⟩, T, h5, h6⟩ := h
  exact ⟨h1, h2, ⟨u, h3.back K V he, h4⟩, T, h5.back K V ht, h6⟩

theorem Jd.fwd (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m') (hI : (G.inst I).isSome)
    (he : ∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) (h : Jd m G B n E τ I tt P) (hP : ∀ W s, P W s → P' W s) :
    Jd m' G' B n E τ I tt P' := by
  intro o ps us hi W ρ e hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hI
  cases (K.ghost.inst hx).symm.trans hi
  exact hP _ _ (h (o.back K V p) _ _ hx W ρ ⟨e.closed, fun i hi =>
    (e.entry i hi).back K V (he i hi).1 (he i hi).2⟩ hs)

theorem SortV.fwd (K : Grow m G m' G') (hr : Is m r) {l} (h : SortV m G r l) : SortV m' G' r l :=
  ⟨(K.kind hr).trans h.1, by rw [K.va hr, K.vb hr]; exact K.ghost.leaf h.2⟩

theorem HasSort.fwd (K : Grow m G m' G') (hr : Is m r) {W : Named B} {s} (h : HasSort m G r W s) :
    HasSort m' G' r W s := by
  obtain ⟨l, h1, h2⟩ := h; exact ⟨l, h1.fwd K hr, h2⟩

theorem RowP.fwd {t : Nat} (K : Grow m G m' G') (V : Vals m G) (hr : Is m r) {W : Named B} {s} (h : RowP m G t r n W s) :
    RowP m' G' t r n W s := by
  unfold RowP at h ⊢
  rw [K.fixed .nd (by simp)]
  split <;> rename_i hl
  · rw [ite_eq_left hl] at h; exact fun T a => h T (a.back K V hr)
  · rw [ite_eq_right hl] at h; exact h.fwd K V hr

theorem InRow.map {P P' : Nat → Named B → Tree → Prop} {l : Nat} (h : InRow m G B l E I tt P) (hi : ∀ v, Is m v → Is m' v)
    (hJ : ∀ N E τ, (∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) → Jd m G B N E τ I tt (P N) → Jd m' G' B N E τ I tt (P' N)) :
    InRow m' G' B l E I tt P' := fun n a1 a2 a3 => by
  obtain ⟨h3, h4⟩ := h n a1 a2 a3
  exact ⟨fun i h => (h3 i h).imp (hi _) (hi _), fun N hN => hJ N _ _ h3 (h4 N hN)⟩

theorem RowOk.fwd {t k} (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m')
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t) (hh : ∀ x, G'.hist k = some x → G.hist k = some x)
    (hi : ∀ x, G.hist k = some x → (G.inst x.2).isSome) (h : RowOk m G B t k r) : RowOk m' G' B t k r := by
  obtain ⟨h, x⟩ := h
  refine ⟨?_, fun u tt n E τ E₀ I e ht hr hk => ?_⟩
  swap
  · have hk := hh _ hk
    rw [K.ghost.term] at ht
    obtain ⟨a1, a2, a3, a4⟩ := x u tt n E τ E₀ I e ht hr hk
    exact ⟨K.is a1, fun i h => (a2 i h).imp K.is K.is, hn _ _ a3, fun N hN =>
      (a4 N hN).fwd K V p (hi _ hk) a2 fun _ _ => .fwd K V a1⟩
  intro tt E I ht hk
  have hk := hh _ hk
  rw [K.ghost.term] at ht
  obtain ⟨h1, h0, h2⟩ := h tt E I ht hk
  refine ⟨K.is h1, hn _ _ h0, ?_⟩
  simp only [from_, K.fixed .mk (by simp), K.fixed .nd (by simp)] at h2 ⊢
  split at h2
  · next h0 =>
    rw [ite_eq_left h0]
    exact ⟨h2.1, fun N => (h2.2 N).fwd K V p (hi _ hk) (fun i hi => absurd hi (h2.1 i)) fun _ _ => .fwd K V h1⟩
  · next h0 =>
    rw [ite_eq_right h0]
    exact h2.map (fun _ => K.is) fun _ _ _ h3 h4 => h4.fwd K V p (hi _ hk) h3 fun _ _ => .fwd K V h1

theorem NodeX.same {t} (h : NodeX m G t tt) (ht : G'.term = G.term)
    (hq : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw], ∀ i, rd m' c i = rd m c i) : NodeX m' G' t tt := by
  have e := hq .nd (by simp) t
  cases h with
  | lam h h2 => exact .lam (e ▸ h) (by rw [ht, e]; exact h2)
  | pi h h2 => exact .pi (e ▸ h) (by rw [ht, e]; exact h2)
  | letE h h1 =>
    refine .letE (e ▸ h) ?_
    rw [ht, part, e, show rd m' (if t < 2 ^ 30 then .lt else .wt) = rd m (if t < 2 ^ 30 then .lt else .wt) from
      funext (hq _ (by split <;> simp))]
    exact h1
  | proj h1 h2 =>
    refine .proj (e ▸ h1) ?_
    rw [ht, e, hq _ (by split <;> simp)]; exact h2
  | app h => exact .app (e ▸ h)
  | bvar h => exact .bvar (e ▸ h)
  | sort h => exact .sort (e ▸ h)
  | const h => exact .const (e ▸ h)
  | lit h => exact .lit (e ▸ h)

theorem Rows.fwd (K : Grow m G m' G') (C : Core m G B) (l : Later m G m' G') (p : Pairs m m') (hl : G'.leaf 1 = G.leaf 1)
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t)
    (hq : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv], ∀ i, rd m' c i = rd m c i)
    (hm : ∀ v, Is m' v → Is m v ∧ rd m' .m4 v = rd m .m4 v ∨ rd m' .m4 v = 0) (h1 : Is m' 1) (h : Rows m G B) : Rows m' G' B := by
  have old : ∀ {t k r}, k ≤ ser m → RowOk m G B t k r → RowOk m' G' B t k r := fun hk h =>
    h.fwd K C.vals p hn (fun x hx => (l.2 _ x hx).resolve_right (Nat.not_lt.mpr hk)) fun x hx => (C.hist _ x hx).2.2
  exact {
    term := fun t tt ht => by
      rw [K.ghost.term] at ht
      obtain ⟨h1, h2⟩ := h.term t tt ht
      exact ⟨h1, h2.same K.ghost.term fun c hc => hq c (by simp at hc ⊢; tauto)⟩
    sorts := by rw [hl]; exact h.sorts
    kept := fun i => by
      rw [hq .gk (by simp), hq .gt (by simp), hq .gv (by simp)]
      exact ⟨Nat.le_trans (h.kept i).1 l.1, old (h.kept i).1 (h.kept i).2⟩
    blank := (hm 1 h1).elim (fun e => e.2.trans h.blank) id
    types := fun v iv h0 => by
      obtain ⟨iv, e⟩ := (hm v iv).resolve_right h0
      rw [e] at h0 ⊢
      obtain ⟨a, b⟩ := h.types v iv h0
      exact ⟨K.is a, b.fwd K C.vals iv a⟩ }

theorem Quiet.pairs (q : Quiet m m') : Pairs m m' := by
  have e := q.2.1 8 (Nat.le_refl _) (by decide)
  exact ⟨Nat.le_of_eq e.symm, fun j _ => ⟨q.1 .oa (by decide) j, q.1 .ob (by decide) j⟩⟩

@[instance_reducible] def rows (B : Blocks Φ) [Stat B] : Tabs B where
  holds m G := Rows m G B
  keep C C' K e s q l h := h.fwd K C l q.pairs s.2.2.2.2 (fun _ _ => Stat.keep K e fun i hi => q.2.1 i
    (Nat.le_trans (by decide) (Stat.high i hi).1) (Stat.high i hi).2) (fun c hc => q.1 c (by revert hc; cases c <;> decide))
    (q.2.2 .m4 (by simp)) ⟨by decide, C'.blank.1⟩
  drop {m m' G G'} C C' D h := by
    have none : ∀ {t k r}, k ≤ ser m → RowOk m' G' B t k r := fun {t k r} hk => .of_none <| Option.eq_none_iff_forall_ne_some.mpr fun x hx => by
      obtain ⟨rfl⟩ := D.ghost
      have := D.next
      simp only [Ghost.fresh] at hx
      rw [ite_eq_right (by omega)] at hx; cases hx
    have q : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv], ∀ i, rd m' c i = rd m c i :=
      fun c hc => D.same c (by rintro rfl; simp at hc) (by rintro rfl; simp at hc)
    have t : G'.term = G.term := by rw [D.ghost]; rfl
    exact {
      term := fun i tt ht => by
        rw [t] at ht
        obtain ⟨h1, h2⟩ := h.term i tt ht
        exact ⟨h1, h2.same t fun c hc => q c (by simp at hc ⊢; tauto)⟩
      sorts := by
        rw [show G'.leaf 1 = G.leaf 1 by rw [D.ghost]; funext a b; simp [Ghost.fresh]]; exact h.sorts
      kept := fun i => by
        rw [q .gk (by simp), q .gt (by simp), q .gv (by simp)]
        exact ⟨Nat.le_trans (h.kept i).1 (Nat.le_of_lt D.next), none (h.kept i).1⟩
      blank := (D.same .m4 (by decide) (by decide) 1).trans h.blank
      types := fun v iv h0 => by
        have h1 := iv.1
        have h2 := iv.2
        have := D.two
        obtain rfl : v = 1 := by omega
        exact absurd ((D.same .m4 (by decide) (by decide) 1).trans h.blank) h0 }

def own : List Col := [.tc, .gk, .gt, .gv, .oa, .ob, .oh]

def wrote : List Col := .m4 :: own

structure Hosts (B : Blocks Φ) [Stat B] [Tabs B] : Prop where
  get : ∀ {m G}, Tabs.holds B m G → Rows m G B
  put : ∀ {m G m'}, Core m G B → Grow m G m' G → Pairs m m' → Tabs.holds B m G → Rows m' G B → (∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i) →
    (∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) → Tabs.holds B m' G

end Soulgem.R
