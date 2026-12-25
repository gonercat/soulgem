module

public import Soulgem.Checker.Infer.App
public import Soulgem.Checker.Infer.State

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {m m' : Mem} {G G' : Ghost} {W : Named B} {n I D x y r c : Nat}
  {E τ : Nat → Nat} {A b s T : Tree}

def lamsOf : Tree → Nat
  | .lam _ b => lamsOf b + 1
  | _ => 0

inductive Ground (m : Mem) : Nat → Prop
  | sort {v} : kind m v = 1 → Ground m v
  | node {v} : kind m v = 8 ∨ kind m v = 7 → (∀ j < cnt m v, Ground m (arg m v j)) → Ground m v

theorem Ground.kind (h : Ground m r) : kind m r ≠ 11 := by cases h <;> omega

theorem Ground.fwd (K : Grow m G m' G') (V : Vals m G) (h : Ground m r) (hr : Is m r) : Ground m' r := by
  induction h with
  | sort h => exact .sort ((K.kind hr).trans h)
  | node h _ ih =>
    exact .node (by rwa [K.kind hr]) fun j hj => by
      rw [K.cnt hr] at hj
      rw [K.argOf hr (V _ hr) hj]
      exact ih j hj ((V _ hr).args j hj).1

theorem Ground.back (K : Grow m G m' G') (V : Vals m G) (h : Ground m' r) : Is m r → Ground m r := by
  induction h with
  | sort h => exact fun hr => .sort ((K.kind hr).symm.trans h)
  | node h _ ih =>
    exact fun hr => .node (by rwa [K.kind hr] at h) fun j hj => by
      have := ih j (by rwa [K.cnt hr])
      rw [K.argOf hr (V _ hr) hj] at this
      exact this ((V _ hr).args j hj).1

theorem atoms_of_apps {x} : ∀ (as : List Tree) (h : Tree), x ∈ (h.apps as).atoms → x ∈ h.atoms ∨ ∃ a ∈ as, x ∈ a.atoms
  | [], _, hx => .inl hx
  | a :: as, h, hx => (atoms_of_apps as (.app h a) hx).elim
      (fun h' => h'.elim .inl fun h' => .inr ⟨a, .head _, h'⟩) fun ⟨b, hb, h'⟩ => .inr ⟨b, .tail _ hb, h'⟩

theorem Ground.fill [Stat B] (H : Rows m G B) (V : Vals m G) (h : Ground m r) : ∀ {T}, Is m r → Fill m G W r T →
    T.atoms = ∅ ∧ ∀ W' : Named B, Fill m G W' r T := by
  induction h with
  | sort h =>
    intro T _ f
    cases f with
    | leaf h1 h2 h3 h4 =>
      refine ⟨?_, fun _ => .leaf h1 h2 h3 h4⟩
      rw [h] at h3
      obtain ⟨l, rfl⟩ := H.sorts _ _ _ h3
      rfl
    | clo _ h1 => omega
    | _ => omega
  | @node v h _ ih =>
    intro T hr f
    have ha := fun j hj => ((V v hr).args j hj).1
    cases f with
    | leaf _ h2 => omega
    | @clo _ t ps us ρ h1 h2 h3 h4 h5 =>
      have hc : ∀ i, t.reads i → varsBelow t i < cnt m v := by
        cases (V v hr).shape with
        | clo _ e _ h' => cases e.symm.trans h2; exact h'
        | _ => omega
      have q := fun i hi => ih _ (hc i hi) (ha _ (hc i hi)) (h5 i hi)
      refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, fun W' => .clo ρ h1 h2 h3 h4 fun i hi => (q i hi).2 W'⟩
      rcases Tree.atoms_close_reads _ 0 x hx with h' | ⟨j, h6, h7⟩
      · simp [Tree.atoms_instL _ _ _ (H.term _ _ h2).1] at h'
      · have := (q j ((Tree.reads_instL _ _ _ _).mp (by simpa using h6))).1
        simp [this] at h7
    | capp as h1 h2 h3 h4 =>
      have q := fun j (hj : j < as.length) => ih j (h3 ▸ hj) (ha j (h3 ▸ hj)) (h4 j hj)
      refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, fun W' => .capp as h1 h2 h3 fun j hj => (q j hj).2 W'⟩
      rcases atoms_of_apps as _ hx with h' | ⟨a, h5, h6⟩
      · exact h'
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h5
        simp [(q j hj).1] at h6
    | _ => omega

def Takes {ζ : Sigs} {ℓ : Nat} : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | 0, _, S, T => S = T
  | c + 1, _, S, T => ∃ D R, S = .forallE D R ∧ Takes c R T.wk

theorem Takes.subst {ζ : Sigs} {ℓ : Nat} : ∀ {c n p : Nat} {S T : Expr ζ ℓ n} (σ : Subst ζ ℓ n p),
    Takes c S T → Takes c (S.subst σ) (T.subst σ)
  | 0, _, _, _, _, _, h => by cases h; exact rfl
  | c + 1, _, _, _, T, σ, ⟨D, R, e, h⟩ => ⟨D.subst σ, R.subst σ.lift, by rw [e]; rfl, by
      have := h.subst σ.lift
      rwa [Expr.wk_subst_lift] at this⟩

def ArrTy (m : Mem) (G : Ghost) (r c : Nat) (W : Named B) (s : Tree) : Prop :=
  ∃ T s' S T', Fill m G W r T ∧ W.Sat T ∧ W.tr s = some s' ∧ W.tr T = some T' ∧ W.env[W.Γ] ⊢ s' : S ∧ Takes c S T'

theorem ArrTy.of (hp : Ground m r) (h : HasTy m G n r W s) : ArrTy m G r 0 W s := by
  obtain ⟨T, h1, h2, -, s', T', e1, e2, h3⟩ := h.fill hp.kind
  exact ⟨T, s', T', T', h1, h2, e1, e2, h3, rfl⟩

theorem ArrTy.has [Stat B] (H : Rows m G B) (V : Vals m G) (hr : Is m r) (hp : Ground m r) (h : ArrTy m G r 0 W s) : HasTy m G n r W s := by
  obtain ⟨T, s', S, T', h1, h2, e1, e2, h3, rfl⟩ := h
  exact .inl ⟨T, h1, h2, below_of_atoms (hp.fill H V hr h1).1, s', _, e1, e2, h3⟩

theorem ArrTy.fwd (K : Grow m G m' G') (V : Vals m G) (hr : Is m r) (h : ArrTy m G r c W s) : ArrTy m' G' r c W s := by
  obtain ⟨T, s', S, T', h1, h2⟩ := h
  exact ⟨T, s', S, T', h1.fwd K V hr, h2⟩

theorem ArrTy.app {f a : Tree} (h : ArrTy m G r (c + 1) W f) (ht : W.IsTyped (.app f a)) : ArrTy m G r c W (.app f a) := by
  have hE := W.builds.envWF
  have hΓ := W.ctxWF
  obtain ⟨T, f', _, T', h1, h2, e1, e2, h3, D, R, rfl, h4⟩ := h
  obtain ⟨x, X, e, hx⟩ := ht
  have e' := e
  simp only [World.tr] at e1
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e'
  obtain ⟨f₁, e3, a', e4, rfl⟩ := e'
  cases e1.symm.trans e3
  obtain ⟨t₁, t₂, h5, h6, -⟩ := hx.app_inv
  obtain ⟨h7, -, -⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ h5 h3)
  refine ⟨T, _, _, T', h1, h2, e, e2, h3.app (h7.conv h6), ?_⟩
  have := h4.subst (Subst.id.extend a')
  have h8 : T'.wk.subst (Subst.id.extend a') = T' := Expr.inst_wk T' a'
  rwa [h8] at this

theorem jd_arrApp {f a : Tree} (h : Jd m G B n E τ I f (ArrTy m G r (c + 1))) (ht : Jd m G B n E τ I (.app f a) fun W s => W.IsTyped s) :
    Jd m G B n E τ I (.app f a) (ArrTy m G r c) := fun o ps us hi W ρ he hs =>
  (h o ps us hi W ρ (he.mono fun _ hi => .inl hi) (sat_parts rfl rfl hs).1).app (ht o ps us hi W ρ he hs)

theorem jd_lamTy [Stat B] {k : Nat} (H : Rows m G B) (V : Vals m G) (hr : Is m r) (hn : n ≤ k) (hat : (Tree.lam A b).atoms = ∅) (hA : Jd m G B n E τ I A (HasSort m G x))
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hy : VarV m y D k) (hp : Ground m r)
    (hb : Jd m G B (k + 1) (pushN y E) (pushN D τ) I b (ArrTy m G r c)) :
    Jd m G B n E τ I (.lam A b) (ArrTy m G r (c + 1)) :=
  (jd_bind hn .lam (.inl rfl) hat hA HasSort.typed hD hy hb).imp fun _ W s h => by
    obtain ⟨A', b', rfl, -, s1, s2, b1, b2, h1, h2⟩ := h
    obtain ⟨A₁, l, e, hA₁⟩ := h1.tr
    obtain ⟨T, b₁, C, T₁, f, sT, e3, e4, hbC, h4⟩ := h2 A₁ ⟨_, hA₁⟩ e
    obtain ⟨aT, f'⟩ := hp.fill H V hr f
    have e5 := (go_open (interp B W.env W.place W.lv) W.val (b2.mono hn).fresh).symm.trans e3
    have e6 := (World.push_tr (w := W.toWorld) ⟨_, hA₁⟩ (by rw [aT]; exact fun h => h)).symm.trans e4
    obtain ⟨T₂, e7, rfl⟩ := Option.map_eq_some_iff.mp e6
    obtain ⟨_, hCs⟩ := hbC.regular
    simp only [World.tr] at e
    exact ⟨T, .lam A₁ b₁, .forallE A₁ C, T₂, f' W, ⟨sT.1, fun x hx => by simp [aT] at hx⟩, by simp only [World.tr, go, e, e5]; rfl, e7,
      .lamDF hA₁ hCs hCs hbC hbC, _, _, rfl, h4⟩

end Soulgem.R
