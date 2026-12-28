module

public import Soulgem.Theory.Native.Duty
public import Soulgem.Checker.Evaluate.Spine
public import Soulgem.Checker.Equality.World1

/-! A row as two closed functions; their equation at closed arguments gives the row. -/

@[expose] public section

namespace Soulgem

namespace Tree

def abs (n : Nat) : Nat → Tree → Tree
  | d, atom k _ => bvar (d + (n - 1 - k))
  | _, bvar i => bvar i
  | _, sort l => sort l
  | _, const c ls => const c ls
  | d, app f a => app (abs n d f) (abs n d a)
  | d, lam A b => lam (abs n d A) (abs n (d + 1) b)
  | d, pi A b => pi (abs n d A) (abs n (d + 1) b)
  | d, letE A v b => letE (abs n d A) (abs n d v) (abs n (d + 1) b)
  | d, proj S i e => proj S i (abs n d e)
  | _, lit l => lit l

def lams : Nat → List Tree → Tree → Tree
  | n, [], b => abs n 0 b
  | n, T :: Ts, b => lam (abs n 0 T) (lams (n + 1) Ts b)

def pis : Nat → List Tree → Tree → Tree
  | n, [], b => abs n 0 b
  | n, T :: Ts, b => pi (abs n 0 T) (pis (n + 1) Ts b)

def argEnv (as : List Tree) (j : Nat) : Tree := as.reverse.getD j (.sort .zero)

theorem argEnv_push (as : List Tree) (a : Tree) : argEnv (as ++ [a]) = push a (argEnv as) := by
  funext j; cases j <;> simp [argEnv, push]

theorem argEnv_closed {as : List Tree} (h : ∀ a ∈ as, a.Closed) (j : Nat) : (argEnv as j).Closed := by
  simp only [argEnv, List.getD_eq_getElem?_getD]
  rcases e : as.reverse[j]? with _ | a
  · exact fun _ h => h
  · exact h a (List.mem_reverse.mp (List.mem_of_getElem? e))

def Upto (n : Nat) (t : Tree) : Prop := ∀ x ∈ t.atoms, x.1 < n

theorem abs_close {as : List Tree} (t : Tree) (d : Nat) (h : t.Upto as.length) (hc : ∀ j, t.reads j → j < d) :
    (abs as.length d t).close (argEnv as) d = t.sub (at_ as) :=
  hom_eq (Φ := fun k t => (abs as.length (d + k) t).close (argEnv as) (d + k)) (Ψ := fun _ => sub (at_ as)) t
    (fun k i hi => by
      have : k ≤ i → i - k < d := fun h' => hc _ (hi h')
      simp only [abs, close, sub, ite_eq_left (show i < d + k by omega)])
    fun k x hx => by
      have hk := h x hx
      simp only [abs, close, sub, show ¬ d + k + (as.length - 1 - x.1) < d + k by omega, ite_false, Nat.add_sub_cancel_left, argEnv, at_, List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse (by omega)]
      congr 2; omega

end Tree

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {w : World B}

structure Args (w : World B) (Ts as : List Tree) : Prop where
  length : as.length = Ts.length
  closed : ∀ a ∈ as, a.Closed
  typed : ∀ i (h : i < as.length), w.HasType as[i] ((Ts[i]'(length ▸ h)).sub (at_ as))

def Tele (Ts : List Tree) : Prop := ∀ i (h : i < Ts.length), Ts[i].Closed ∧ Ts[i].Upto i

theorem lams_red (Ts : List Tree) {us : List Tree} (t : Tree) (pre : List Tree) (h : us.length = Ts.length)
    (hp : ∀ a ∈ pre, a.Closed) (hu : ∀ a ∈ us, a.Closed) :
    w.Red (((lams pre.length Ts t).close (argEnv pre) 0).apps us)
      ((abs (pre ++ us).length 0 t).close (argEnv (pre ++ us)) 0) := by
  induction Ts generalizing pre us with
  | nil => obtain rfl := List.length_eq_zero_iff.mp h; simpa [lams, Tree.apps] using .refl _
  | cons T Ts ih =>
    match us, h with
    | u :: us, h =>
      simp only [List.forall_mem_cons] at hu
      refine (beta_env (argEnv_closed hp) _ _ u us).trans ?_
      have := ih (us := us) (pre ++ [u]) (by simpa using h)
        (fun a ha => by rcases List.mem_append.mp ha with h | h
                        · exact hp a h
                        · obtain rfl := List.mem_singleton.mp h; exact hu.1) hu.2
      simpa [argEnv_push] using this

theorem lams_type {C : Tree} (Ts : List Tree) {us : List Tree} {f : Tree} (pre : List Tree) (h : us.length = Ts.length)
    (hp : ∀ a ∈ pre, a.Closed) (hu : ∀ a ∈ us, a.Closed)
    (hT : ∀ i (h : i < Ts.length), Ts[i].Closed ∧ Ts[i].Upto (pre.length + i))
    (ht : ∀ i (h1 : i < us.length), w.HasType us[i] ((Ts[i]'(h ▸ h1)).sub (at_ (pre ++ us))))
    (hf : w.HasType f ((pis pre.length Ts C).close (argEnv pre) 0)) :
    w.HasType (f.apps us) ((abs (pre ++ us).length 0 C).close (argEnv (pre ++ us)) 0) := by
  induction Ts generalizing pre us f with
  | nil => obtain rfl := List.length_eq_zero_iff.mp h; simpa [pis, Tree.apps] using hf
  | cons T Ts ih =>
    match us, h with
    | u :: us, h =>
      simp only [List.forall_mem_cons] at hu
      have hT0 := hT 0 (by simp)
      have e : (T.abs pre.length 0).close (argEnv pre) 0 = T.sub (at_ (pre ++ u :: us)) := by
        rw [abs_close T 0 (by simpa using hT0.2) fun j hj => absurd hj (hT0.1 j)]
        refine sub_congr T fun x hx => ?_
        have hx : x.1 < pre.length := by simpa using hT0.2 x hx
        simp [at_, List.getD_eq_getElem?_getD, List.getElem?_append_left hx]
      have h1 : w.HasType (.app f u) _ :=
        World.HasType.app (A := (T.abs pre.length 0).close (argEnv pre) 0) hf (e ▸ ht 0 (by simp))
      rw [inst_close (argEnv_closed hp), ← argEnv_push] at h1
      have := ih (us := us) (f := .app f u) (pre ++ [u]) (by simpa using h)
        (fun a ha => by rcases List.mem_append.mp ha with h | h
                        · exact hp a h
                        · obtain rfl := List.mem_singleton.mp h; exact hu.1) hu.2
        (fun i hi => by
          have := hT (i + 1) (by simpa using hi)
          exact ⟨this.1, by simpa [Nat.add_assoc, Nat.add_comm 1] using this.2⟩)
        (fun i hi => by
          have := ht (i + 1) (by simpa using hi)
          simpa only [List.getElem_cons_succ, List.append_assoc, List.singleton_append] using this) (by simpa using h1)
      simpa [Tree.apps] using this

theorem row_at {Ts as : List Tree} {a b C : Tree} (hT : Tele Ts) (hC : C.Closed ∧ C.Upto Ts.length)
    (ha : a.Closed ∧ a.Upto Ts.length) (hb : b.Closed ∧ b.Upto Ts.length) (h : Args w Ts as)
    (h1 : w.HasType (lams 0 Ts a) (pis 0 Ts C)) (h2 : w.HasType (lams 0 Ts b) (pis 0 Ts C))
    (s1 : w.Sat ((lams 0 Ts a).apps as)) (s2 : w.Sat ((lams 0 Ts b).apps as))
    (hs : w.Same ((lams 0 Ts a).apps as) ((lams 0 Ts b).apps as)) :
    w.DefEq (a.sub (at_ as)) (b.sub (at_ as)) ∧ w.HasType (a.sub (at_ as)) (C.sub (at_ as)) := by
  have n0 : ∀ x ∈ ([] : List Tree), x.Closed := by simp
  have shut {t : Tree} (ht : t.Closed ∧ t.Upto Ts.length) :
      (abs as.length 0 t).close (argEnv as) 0 = t.sub (at_ as) :=
    abs_close t 0 (h.length ▸ ht.2) fun j hj => absurd hj (ht.1 j)
  have shut0 {t : Tree} (ht : t.Closed) (ρ) : t.close ρ 0 = t := close_closed ρ t 0 fun j hj => absurd hj (ht j)
  have side {t : Tree} (ht : t.Closed ∧ t.Upto Ts.length) (h1 : w.HasType (lams 0 Ts t) (pis 0 Ts C))
      (s1 : w.Sat ((lams 0 Ts t).apps as)) : w.HasType ((lams 0 Ts t).apps as) (C.sub (at_ as)) ∧
        w.DefEq ((lams 0 Ts t).apps as) (t.sub (at_ as)) := by
    have c1 : (lams 0 Ts t).Closed := Judge.Lawful.closed (.inl ⟨_, h1⟩)
    have c2 : (pis 0 Ts C).Closed := Judge.Lawful.closed (.inr (Judge.Lawful.regular h1))
    have r := lams_red (w := w) Ts t [] h.length n0 h.closed
    have ty := lams_type (w := w) (C := C) Ts [] h.length n0 h.closed (by simpa [Tele] using hT)
      (by simpa using h.typed) (f := lams 0 Ts t) (by rw [List.length_nil, shut0 c2]; exact h1)
    simp only [List.nil_append, List.length_nil, shut0 c1, shut ht, shut hC] at r ty
    exact ⟨ty, r.here s1 (.inl ⟨_, ty⟩)⟩
  obtain ⟨t1, r1⟩ := side ha h1 s1
  obtain ⟨t2, r2⟩ := side hb h2 s2
  exact ⟨Judge.Lawful.trans (Judge.Lawful.symm r1) (Judge.Lawful.trans (hs.at t1 t2) r2), Judge.Lawful.term r1 t1⟩

end Soulgem
