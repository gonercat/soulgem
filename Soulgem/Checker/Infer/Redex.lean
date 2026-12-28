module

public import Soulgem.Checker.Infer.App
public import Soulgem.Checker.Infer.State
public import Soulgem.Checker.Infer.Forms

@[expose] public section

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m m' : Mem} {G G' : Ghost} {W : Named B} {n I D x y r c : Nat}
  {E τ : Nat → Nat} {A b s T : Tree}

def lamsOf : Tree → Nat
  | .lam _ b => lamsOf b + 1
  | _ => 0

def pisN : Nat → Tree → Tree → Tree
  | c + 1, .lam A b, T => .pi A (pisN c b T)
  | _, _, T => T

def Takes : Nat → Tree → Tree → Prop
  | 0, S, T => S = T
  | c + 1, S, T => ∃ D R, S = .pi D R ∧ Takes c R T

theorem Tree.instAt_closed {T : Tree} (h : T.Closed) (a : Tree) (d : Nat) : Tree.instAt a d T = T :=
  Tree.instAt_of_reads a T d fun j hj => absurd hj (h j)

theorem Takes.inst (hT : T.Closed) (a : Tree) : ∀ {c d : Nat} {S : Tree}, Takes c S T → Takes c (Tree.instAt a d S) T
  | 0, d, _, h => by cases h; exact Tree.instAt_closed hT a d
  | _ + 1, _, _, ⟨_, _, e, h⟩ => ⟨_, _, congrArg (Tree.instAt a _) e, h.inst hT a⟩

theorem takes_pisN : ∀ {c : Nat} {s : Tree} (T : Tree), c ≤ lamsOf s → Takes c (pisN c s T) T
  | 0, _, _, _ => rfl
  | _ + 1, .lam A _, T, h => ⟨A, _, rfl, takes_pisN T (Nat.le_of_succ_le_succ h)⟩

theorem pisN_atoms : ∀ (c : Nat) (s T : Tree), c ≤ lamsOf s → (pisN c s T).atoms ⊆ s.atoms ∪ T.atoms
  | 0, _, _, _ => fun _ h => .inr h
  | c + 1, .lam A b, T, h => by
    rintro x (h' | h')
    · exact .inl (.inl h')
    · exact (pisN_atoms c b T (Nat.le_of_succ_le_succ h) h').imp .inr id

theorem lamsOf_inst (k : Nat) (P : Tree) : ∀ (s : Tree) (d : Nat), lamsOf (Tree.instAt (.atom k P) d s) = lamsOf s
  | .lam _ b, d => congrArg (· + 1) (lamsOf_inst k P b (d + 1))
  | .bvar i, d => by simp only [Tree.instAt]; split <;> [rfl; split <;> rfl]
  | .atom _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .app _ _, _ | .pi _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ => rfl

theorem pisN_inst {T : Tree} (hT : T.Closed) (k : Nat) (P : Tree) :
    ∀ (c : Nat) (s : Tree) (d : Nat), c ≤ lamsOf s → pisN c (Tree.instAt (.atom k P) d s) T = Tree.instAt (.atom k P) d (pisN c s T)
  | 0, _, d, _ => (Tree.instAt_closed hT _ d).symm
  | c + 1, .lam _ b, d, h => congrArg (Tree.pi _) (pisN_inst hT k P c b (d + 1) (Nat.le_of_succ_le_succ h))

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
      rcases (Tree.atoms_close_iff _ 0 x).mp hx with h' | ⟨j, h6, h7⟩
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

def LamTy (m : Mem) (G : Ghost) (r c : Nat) (W : Named B) (s : Tree) : Prop :=
  ∃ T, Fill m G W r T ∧ W.Sat T ∧ c ≤ lamsOf s ∧ W.HasType s (pisN c s T)

def ArrTy (m : Mem) (G : Ghost) (r c : Nat) (W : Named B) (s : Tree) : Prop :=
  ∃ T S, Fill m G W r T ∧ W.Sat T ∧ W.HasType s S ∧ Takes c S T

theorem LamTy.arr (h : LamTy m G r c W s) : ArrTy m G r c W s := by
  obtain ⟨T, h1, h2, hc, h3⟩ := h
  exact ⟨T, _, h1, h2, h3, takes_pisN T hc⟩

theorem ArrTy.app {f a : Tree} (h : ArrTy m G r (c + 1) W f) (ht : W.IsTyped (.app f a)) : ArrTy m G r c W (.app f a) := by
  obtain ⟨T, _, h1, h2, h3, D, R, rfl, h4⟩ := h
  exact ⟨T, _, h1, h2, h3.app_of ht, h4.inst h1.closed a⟩

theorem lamTy_lam {k : Nat} (hc : c ≤ lamsOf b) (h1 : W.IsType A) (fb : (k, A) ∉ b.atoms) (fT : T.atoms = ∅) (cT : T.Closed)
    (h : (W.push k A h1).HasType (b.inst (.atom k A)) (pisN c (b.inst (.atom k A)) T)) : W.HasType (.lam A b) (pisN (c + 1) (.lam A b) T) := by
  rw [Tree.inst, pisN_inst cT _ _ _ _ _ hc] at h
  exact .lam h1 fb (fun h' => (pisN_atoms c b T hc h').elim fb (by simp [fT])) h

theorem ArrTy.has [Stat B] (H : Rows m G B) (V : Vals m G) (hr : Is m r) (hp : Ground m r) (h : ArrTy m G r 0 W s) : HasTy m G n r W s := by
  obtain ⟨T, _, h1, h2, h3, rfl⟩ := h
  exact .inl ⟨_, h1, h2, below_of_atoms (hp.fill H V hr h1).1, h3⟩

theorem LamTy.of (hp : Ground m r) (h : HasTy m G n r W s) : LamTy m G r 0 W s := by
  obtain ⟨T, h1, h2, -, h3⟩ := h.fill hp.kind
  exact ⟨T, h1, h2, Nat.zero_le _, h3⟩

theorem ArrTy.fwd (K : Grow m G m' G') (V : Vals m G) (hr : Is m r) (h : ArrTy m G r c W s) : ArrTy m' G' r c W s := by
  obtain ⟨T, S, h1, h2⟩ := h
  exact ⟨T, S, h1.fwd K V hr, h2⟩

theorem jd_arrApp {f a : Tree} (h : Jd m G B n E τ I f (ArrTy m G r (c + 1))) (ht : Jd m G B n E τ I (.app f a) fun W s => W.IsElem s) :
    Jd m G B n E τ I (.app f a) (ArrTy m G r c) := fun o ps us hi W ρ he ft hs =>
  (h o ps us hi W ρ (he.mono fun _ hi => .inl hi) ft.1 (sat_parts rfl rfl hs).1).app (ht o ps us hi W ρ he ft hs).typed

theorem jd_lamTy [Stat B] {k : Nat} (H : Rows m G B) (V : Vals m G) (hr : Is m r) (hn : n ≤ k) (hat : (Tree.lam A b).atoms = ∅) (hA : Jd m G B n E τ I A (HasSort m G x))
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hy : VarV m y D k) (hp : Ground m r)
    (hb : Jd m G B (k + 1) (pushN y E) (pushN D τ) I b (LamTy m G r c)) :
    Jd m G B n E τ I (.lam A b) (LamTy m G r (c + 1)) :=
  (jd_bind hn .lam (.inl rfl) hat hA HasSort.typed hD hy hb).imp fun _ W s h => by
    obtain ⟨A', b', rfl, -, s1, s2, b1, b2, h1, h2⟩ := h
    obtain ⟨T, f, sT, h3, h4⟩ := h2 h1.isType
    rw [Tree.inst, lamsOf_inst] at h3
    obtain ⟨aT, f'⟩ := hp.fill H V hr f
    exact ⟨T, f' W, ⟨fun c hc => (declared_push h1.isType).mp (sT.1 c hc), fun x hx => by simp [aT] at hx⟩,
      Nat.succ_le_succ h3, lamTy_lam h3 h1.isType (b2.mono hn).fresh aT f.closed h4⟩

end Soulgem.R

