module

public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Rules
public import Soulgem.Theory.Blocks.RawTerms

@[expose] public section

namespace Soulgem

namespace Tree

def argR : Nat → Tree → Tree
  | 0, app _ a => a
  | j + 1, app f _ => f.argR j
  | _, _ => bvar 0

variable {t : Tree}

theorem low_body {b : Tree} {P : Nat → Prop} {c : Nat} (h : ∀ i, P i ∨ b.reads (i + 1) → i < c) (i : Nat)
    (hi : b.reads i) : i < c + 1 := by
  cases i with
  | zero => omega
  | succ i => have := h i (.inr hi); omega

theorem lift_low {s c : Nat} (h : ∀ i, t.reads i → i < c) : t.lift s c = t := by
  induction t generalizing c with
  | atom | sort | const | lit => rfl
  | bvar i => simp only [lift, ite_eq_left (h i rfl)]
  | app f a h1 h2 => simp only [lift, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr hi)]
  | lam A b h1 h2 | pi A b h1 h2 => simp only [lift, h1 fun i hi => h i (.inl hi), h2 (low_body h)]
  | letE A v b h1 h2 h3 =>
    simp only [lift, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (.inl hi)),
      h3 (low_body fun i hi => h i (hi.imp id .inr))]
  | proj S i e h1 => simp only [lift, h1 h]

theorem put_low {W : Nat → Tree} {d : Nat} (h : ∀ i, t.reads i → i < d) : t.put W d = t := by
  induction t generalizing d with
  | atom | sort | const | lit => rfl
  | bvar i => simp only [put, ite_eq_left (h i rfl)]
  | app f a h1 h2 => simp only [put, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr hi)]
  | lam A b h1 h2 | pi A b h1 h2 => simp only [put, h1 fun i hi => h i (.inl hi), h2 (low_body h)]
  | letE A v b h1 h2 h3 =>
    simp only [put, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (.inl hi)),
      h3 (low_body fun i hi => h i (hi.imp id .inr))]
  | proj S i e h1 => simp only [put, h1 h]

theorem reads_instL' {ps us} : ∀ {t : Tree} {i}, (t.instL ps us).reads i ↔ t.reads i
  | atom _ _, _ | sort _, _ | const _ _, _ | lit _, _ | bvar _, _ => Iff.rfl
  | app f a, i => or_congr reads_instL' reads_instL'
  | lam A b, i | pi A b, i => or_congr reads_instL' reads_instL'
  | letE A v b, i => or_congr reads_instL' (or_congr reads_instL' reads_instL')
  | proj _ _ e, i => reads_instL' (t := e)

end Tree

theorem Spelt.go {ζ : Metalean.Sigs} {ℓ : Nat} (I : Interp ζ ℓ) {t u : Tree} (h : Spelt t u) :
    ∀ {n : Nat} (v : Val ζ ℓ n) (bv), Soulgem.go I v bv t = Soulgem.go I v bv u := by
  induction h with
  | refl => exact fun _ _ => rfl
  | sort h => intro n v bv; simp only [Soulgem.go, h]
  | const h => intro n v bv; simp only [Soulgem.go, h]
  | proj _ ih => intro n v bv; simp only [Soulgem.go, ih]
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro n v bv; simp only [Soulgem.go, h1, h2]
  | letE _ _ _ h1 h2 h3 => intro n v bv; simp only [Soulgem.go, h1, h2, h3]

inductive Sim (A : Name → Nat → Prop) : Tree → Tree → Prop
  | refl (t : Tree) : Sim A t t
  | app {f g a b : Tree} : Sim A f g → Sim A a b → Sim A (.app f a) (.app g b)
  | lam {a b a' b' : Tree} : Sim A a a' → Sim A b b' → Sim A (.lam a b) (.lam a' b')
  | pi {a b a' b' : Tree} : Sim A a a' → Sim A b b' → Sim A (.pi a b) (.pi a' b')
  | sort {l l' : RawLevel} : (∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), l.eval lv = l'.eval lv) → Sim A (.sort l) (.sort l')
  | const {c : Name} {ls ls' : List RawLevel} :
    (∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), ls.map (·.eval lv) = ls'.map (·.eval lv)) → Sim A (.const c ls) (.const c ls')
  | proj {S : Name} {i : Nat} {a b : Tree} : Sim A a b → Sim A (.proj S i a) (.proj S i b)
  | letE {a a' v v' b b' : Tree} : Sim A a a' → Spelt v v' → Sim A b b' → Sim A (.letE a v b) (.letE a' v' b')
  | ann1 {c : Name} {ls : List RawLevel} {t u : Tree} : A c 1 → Sim A t u → Sim A (.app (.const c ls) t) u
  | ann2 {c : Name} {ls : List RawLevel} {t u d : Tree} : A c 2 → Sim A t u → Sim A (.app (.app (.const c ls) t) d) u

def EqUpTo (A : Name → Nat → Prop) : Nat → Tree → Tree → Prop
  | 0 => Sim A
  | 1 => Spelt
  | _ => Eq

namespace EqUpTo

variable {A : Name → Nat → Prop} {x : Nat} {a b a' b' v w : Tree}

theorem of_eq : ∀ {x : Nat}, a = b → EqUpTo A x a b
  | 0, rfl => .refl _
  | 1, rfl => .refl _
  | _ + 2, h => h

theorem app : ∀ {x : Nat}, EqUpTo A x a a' → EqUpTo A x b b' → EqUpTo A x (.app a b) (.app a' b')
  | 0 => Sim.app | 1 => Spelt.app | _ + 2 => Metalean.congrArg₂ _
theorem lam : ∀ {x : Nat}, EqUpTo A x a a' → EqUpTo A x b b' → EqUpTo A x (.lam a b) (.lam a' b')
  | 0 => Sim.lam | 1 => Spelt.lam | _ + 2 => Metalean.congrArg₂ _
theorem pi : ∀ {x : Nat}, EqUpTo A x a a' → EqUpTo A x b b' → EqUpTo A x (.pi a b) (.pi a' b')
  | 0 => Sim.pi | 1 => Spelt.pi | _ + 2 => Metalean.congrArg₂ _
theorem proj {S i} : ∀ {x : Nat}, EqUpTo A x a a' → EqUpTo A x (.proj S i a) (.proj S i a')
  | 0 => Sim.proj | 1 => Spelt.proj | _ + 2 => congrArg _
theorem letE (hx : x < 4) (h : EqUpTo A x a a') (e : EqUpTo A (x ||| 1) v w) (h' : EqUpTo A x b b') :
    EqUpTo A x (.letE a v b) (.letE a' w b') := by
  match x, hx with
  | 0, _ => exact Sim.letE h e h'
  | 1, _ => exact Spelt.letE h e h'
  | 2, _ | 3, _ => cases h; cases (e : v = w); cases h'; rfl
theorem sort {l l' : RawLevel} (hx : x < 2) (h : ∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), l.eval lv = l'.eval lv) :
    EqUpTo A x (.sort l) (.sort l') := by
  match x, hx with
  | 0, _ => exact Sim.sort h
  | 1, _ => exact Spelt.sort h
theorem const {c : Name} {ls ls' : List RawLevel} (hx : x < 2)
    (h : ∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), ls.map (·.eval lv) = ls'.map (·.eval lv)) :
    EqUpTo A x (.const c ls) (.const c ls') := by
  match x, hx with
  | 0, _ => exact Sim.const h
  | 1, _ => exact Spelt.const h

end EqUpTo

/-- `mv = cut * 2 ^ 16 + gap`: the first `cut` variables stay and move up by `gap`. -/
structure Frm where
  w : Tree
  k : Nat
  sh : Nat
  ps : List Name
  us : List RawLevel
  ps₀ : List Name
  us₀ : List RawLevel
  mv : Nat := 0

theorem Tree.lift_lift (a b : Nat) (t : Tree) (c : Nat) : (t.lift a c).lift b c = t.lift (a + b) c := by
  induction t generalizing c with
  | bvar i =>
    by_cases h : i < c
    · simp [lift, h]
    · simp [lift, h, show ¬ i + a < c by omega, Nat.add_assoc]
  | _ => simp_all only [lift]

namespace Frm

variable (f : Frm)

def cut : Nat := f.mv / 2 ^ 16
def gap : Nat := f.mv % 2 ^ 16

def place (h : Nat → Tree) (i : Nat) : Tree :=
  if i < f.cut then .bvar (i + f.gap) else if i - f.cut < f.k then (h (i - f.cut)).lift f.sh 0 else .bvar (i - f.cut - f.k + f.sh)

def at_ : Nat → Tree := f.place fun i => (f.w.argR i).instL f.ps₀ f.us₀

def gen (s d : Nat) (g : Tree) : Tree :=
  if s = 0 then (g.instL f.ps f.us).put f.at_ d else (g.instL f.ps₀ f.us₀).lift (s - 1) d

def lps (s : Nat) : List Name × List RawLevel := if s = 0 then (f.ps, f.us) else (f.ps₀, f.us₀)

variable {s d : Nat} {a b v : Tree}

theorem gen_app : f.gen s d (.app a b) = .app (f.gen s d a) (f.gen s d b) := by unfold gen; split <;> rfl
theorem gen_lam : f.gen s d (.lam a b) = .lam (f.gen s d a) (f.gen s (d + 1) b) := by unfold gen; split <;> rfl
theorem gen_pi : f.gen s d (.pi a b) = .pi (f.gen s d a) (f.gen s (d + 1) b) := by unfold gen; split <;> rfl
theorem gen_letE : f.gen s d (.letE a v b) = .letE (f.gen s d a) (f.gen s d v) (f.gen s (d + 1) b) := by
  unfold gen; split <;> rfl
theorem gen_proj {S i} : f.gen s d (.proj S i a) = .proj S i (f.gen s d a) := by unfold gen; split <;> rfl
theorem gen_sort {l} : f.gen s d (.sort l) = .sort (l.subst (f.lps s).1 (f.lps s).2) := by
  unfold gen lps; split <;> rfl
theorem gen_const {c ls} : f.gen s d (.const c ls) = .const c (ls.map (·.subst (f.lps s).1 (f.lps s).2)) := by
  unfold gen lps; split <;> rfl

theorem gen_bvar {i : Nat} : f.gen s d (.bvar i) = if i < d then .bvar i else
    if s = 0 then (if i - d < f.cut then .bvar (i - d + f.gap + d) else if i - d - f.cut < f.k then
        f.gen (d + f.sh + 1) 0 (f.w.argR (i - d - f.cut)) else .bvar (i - d - f.cut - f.k + f.sh + d))
      else .bvar (i + (s - 1)) := by
  by_cases h : i < d
  · unfold gen; split <;> simp [Tree.instL, Tree.put, Tree.lift, h]
  · rw [ite_eq_right h]
    by_cases hs : s = 0
    · rw [ite_eq_left hs, hs]
      simp only [gen, ite_eq_left, Tree.instL, Tree.put, ite_eq_right h, at_, place]
      split
      · simp [Tree.lift]
      · split
        · simp [Tree.lift_lift, Nat.add_comm]
        · simp [Tree.lift]
    · simp only [gen, ite_eq_right hs, Tree.instL, Tree.lift, ite_eq_right h]

theorem gen_low {t : Tree} (h : ∀ i, t.reads i → i < d)
    (hl : t.instL (f.lps s).1 (f.lps s).2 = t.instL f.ps₀ f.us₀) : f.gen s d t = t.instL f.ps₀ f.us₀ := by
  have h' : ∀ ps us i, (t.instL ps us).reads i → i < d := fun ps us i hi => h i (Tree.reads_instL'.mp hi)
  unfold gen
  split
  · next hs => rw [Tree.put_low (h' _ _), ← hl, lps, ite_eq_left hs]
  · exact Tree.lift_low (h' _ _)

structure Like (x : Nat) (f' : Frm) : Prop where
  w : f'.w = f.w
  k : f'.k = f.k
  sh : f'.sh = f.sh
  mv : f'.mv = f.mv
  lv : f' = f ∨ 2 ≤ x ∧ f'.ps = f'.ps₀ ∧ f'.us = f'.us₀

variable {f} {x y : Nat} {f' : Frm}

theorem Like.refl : f.Like x f := ⟨rfl, rfl, rfl, rfl, .inl rfl⟩

theorem Like.low (h : f.Like x f') (hx : x < 2) : f' = f := h.lv.resolve_right fun h => by omega

theorem Like.mono (h : f.Like x f') (hx : 2 ≤ x → 2 ≤ y) : f.Like y f' := ⟨h.w, h.k, h.sh, h.mv, h.lv.imp id fun h => ⟨hx h.1, h.2⟩⟩

theorem Like.lps (h : f.Like x f') (e : f.lps s = (f.ps₀, f.us₀)) : f'.lps s = (f'.ps₀, f'.us₀) := by
  rcases h.lv with rfl | ⟨_, h1, h2⟩
  · exact e
  · unfold Frm.lps; split
    · rw [h1, h2]
    · rfl

def Says (A : Name → Nat → Prop) (f : Frm) (x s d : Nat) (g t : Tree) : Prop :=
  ∀ f', f.Like x f' → EqUpTo A x (f'.gen s d g) (t.instL f'.ps₀ f'.us₀)

theorem Says.rel {A} {g t : Tree} (h : Says A f x s d g t) : EqUpTo A x (f.gen s d g) (t.instL f.ps₀ f.us₀) := h f .refl

end Frm

def RawLevel.lnames : RawLevel → List Name
  | .zero => []
  | .succ a => a.lnames
  | .max a b | .imax a b => a.lnames ++ b.lnames
  | .param n => [n]

def Tree.lnames : Tree → List Name
  | atom _ _ | bvar _ | lit _ => []
  | sort l => l.lnames
  | const _ us => us.flatMap (·.lnames)
  | app a b | lam a b | pi a b => a.lnames ++ b.lnames
  | letE a v b => a.lnames ++ (v.lnames ++ b.lnames)
  | proj _ _ e => e.lnames

theorem RawLevel.subst_own {ps : List Name} : ∀ {l : RawLevel}, l.lnames ⊆ ps → l.subst ps (ps.map .param) = l
  | .zero, _ => rfl
  | .succ a, h => congrArg _ (subst_own (l := a) h)
  | .max a b, h | .imax a b, h => by
    have := List.append_subset.mp h
    simp only [subst, subst_own this.1, subst_own this.2]
  | .param n, h => by
    have h1 : ps.idxOf n < ps.length := List.idxOf_lt_length_iff.mpr (h (List.mem_singleton.mpr rfl))
    simp [subst, List.getD, h1]

theorem Tree.instL_own {ps : List Name} : ∀ {t : Tree}, t.lnames ⊆ ps → t.instL ps (ps.map .param) = t
  | atom _ _, _ | bvar _, _ | lit _, _ => rfl
  | sort l, h => congrArg _ (RawLevel.subst_own h)
  | const c us, h => by
    simp only [instL]
    exact congrArg _ ((List.map_congr_left fun l hl => RawLevel.subst_own fun n hn =>
      h (List.mem_flatMap.mpr ⟨l, hl, hn⟩)).trans (List.map_id _))
  | app a b, h | lam a b, h | pi a b, h => by
    have := List.append_subset.mp h
    simp only [instL, instL_own this.1, instL_own this.2]
  | letE a v b, h => by
    have h1 := List.append_subset.mp h
    have h2 := List.append_subset.mp h1.2
    simp only [instL, instL_own h1.1, instL_own h2.1, instL_own h2.2]
  | proj S i e, h => congrArg _ (instL_own (t := e) h)

theorem Tree.argR_lnames {ps : List Name} : ∀ (i : Nat) {t : Tree}, t.lnames ⊆ ps → (argR i t).lnames ⊆ ps
  | 0, app _ _, h => (List.append_subset.mp h).2
  | i + 1, app f _, h => argR_lnames i (t := f) (List.append_subset.mp h).1
  | 0, atom _ _, _ | 0, bvar _, _ | 0, sort _, _ | 0, const _ _, _ | 0, lam _ _, _ | 0, pi _ _, _ | 0, letE _ _ _, _
  | 0, proj _ _ _, _ | 0, lit _, _ | _ + 1, atom _ _, _ | _ + 1, bvar _, _ | _ + 1, sort _, _ | _ + 1, const _ _, _
  | _ + 1, lam _ _, _ | _ + 1, pi _ _, _ | _ + 1, letE _ _ _, _ | _ + 1, proj _ _ _, _ | _ + 1, lit _, _ => List.nil_subset _

namespace Frm

def raw (f : Frm) : Nat → Tree := f.place fun i => f.w.argR i

theorem Says.raw {f : Frm} {A} {x s d : Nat} {g t : Tree} (h : Says A f x s d g t) (hx : 2 ≤ x) :
    (if s = 0 then g.put f.raw d else g.lift (s - 1) d) = t := by
  let ps := g.lnames ++ (t.lnames ++ f.w.lnames)
  have hg : g.instL ps (ps.map .param) = g := Tree.instL_own (List.subset_append_left ..)
  have ht : t.instL ps (ps.map .param) = t := Tree.instL_own ((List.subset_append_left ..).trans (List.subset_append_right ..))
  have hw : f.w.lnames ⊆ ps := (List.subset_append_right ..).trans (List.subset_append_right ..)
  have e0 : ∀ i, (f.w.argR i).instL ps (ps.map .param) = f.w.argR i := fun i => Tree.instL_own (Tree.argR_lnames i hw)
  have h1 := h ⟨f.w, f.k, f.sh, ps, ps.map .param, ps, ps.map .param, f.mv⟩ ⟨rfl, rfl, rfl, rfl, .inr ⟨hx, rfl, rfl⟩⟩
  have e : (⟨f.w, f.k, f.sh, ps, ps.map .param, ps, ps.map .param, f.mv⟩ : Frm).at_ = f.raw :=
    congrArg (Frm.place f) (funext e0)
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have h2 : (_ : Tree) = _ := h1
  rw [gen, e, hg] at h2
  exact h2.trans ht

end Frm

end Soulgem
