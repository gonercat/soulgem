module

public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Judge.Facts

@[expose] public section

namespace Soulgem

namespace Tree

def lift (s : Nat) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | c, bvar i => bvar (if i < c then i else i + s)
  | _, sort l => sort l
  | _, const a us => const a us
  | c, app f a => app (f.lift s c) (a.lift s c)
  | c, lam A b => lam (A.lift s c) (b.lift s (c + 1))
  | c, pi A b => pi (A.lift s c) (b.lift s (c + 1))
  | c, letE A v b => letE (A.lift s c) (v.lift s c) (b.lift s (c + 1))
  | c, proj S i e => proj S i (e.lift s c)
  | _, lit l => lit l

def put (W : Nat → Tree) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | d, bvar i => if i < d then bvar i else (W (i - d)).lift d 0
  | _, sort l => sort l
  | _, const a us => const a us
  | d, app f a => app (f.put W d) (a.put W d)
  | d, lam A b => lam (A.put W d) (b.put W (d + 1))
  | d, pi A b => pi (A.put W d) (b.put W (d + 1))
  | d, letE A v b => letE (A.put W d) (v.put W d) (b.put W (d + 1))
  | d, proj S i e => proj S i (e.put W d)
  | _, lit l => lit l

def spine : Tree → List Tree → Tree × List Tree
  | .app f a, as => f.spine (a :: as)
  | t, as => (t, as)

section
variable {α : Type} {F : Tree → Set α} (hF : Part (fun _ => F) F) {x : α}
include hF

theorem Part.lift (s : Nat) (t : Tree) (c : Nat) : F (t.lift s c) = F t := by
  ext x
  exact (hF.mem (Φ := fun k t => t.lift s (c + k)) (fun _ => ∅) t (fun k i _ => by simp only [Tree.lift, hF.bvar]; exact id)
    fun k v => by simp only [Tree.lift, hF.bvar]).trans ⟨fun h => h.elim id fun ⟨_, _, h⟩ => h.elim, .inl⟩

theorem Part.put {W : Nat → Tree} (t : Tree) (d : Nat) : x ∈ F (t.put W d) ↔ x ∈ F t ∨ ∃ j, t.reads (d + j) ∧ x ∈ F (W j) := by
  refine (hF.mem (Φ := fun k t => t.put W (d + k)) (fun v => {x | ∃ j, v = d + j ∧ x ∈ F (W j)}) t (fun k i h => ?_) fun k v => ?_).trans (or_congr_right ?_)
  · simp only [Tree.put, ite_eq_left (show i < d + k by omega), hF.bvar]; exact id
  · simp only [Tree.put]
    split
    · rw [hF.bvar]; exact ⟨fun h => h.elim, fun ⟨j, h, _⟩ => by omega⟩
    · rw [hF.lift]
      exact ⟨fun h => ⟨v - d, by omega, by rwa [show v - d = k + v - (d + k) by omega]⟩, fun ⟨j, h1, h2⟩ => by rwa [show k + v - (d + k) = j by omega]⟩
  · exact ⟨fun ⟨_, h, j, e, h'⟩ => ⟨j, e ▸ h, h'⟩, fun ⟨j, h, h'⟩ => ⟨_, h, j, rfl, h'⟩⟩
end

theorem lift_reads {s : Nat} {t : Tree} {c j : Nat} : (t.lift s c).reads j ↔ (j < c ∧ t.reads j) ∨ (c + s ≤ j ∧ t.reads (j - s)) := by
  have := reads_part.mem (Φ := fun k t => t.lift s (c + k)) (fun v => {j | j = if v < c then v else v + s}) (x := j) t
    (fun k i h => by simp only [Tree.lift, ite_eq_left (show i < c + k by omega)]; show ¬ i = k + j; omega)
    fun k v => by simp only [Tree.lift, reads, Set.mem]; split <;> split <;> omega
  simp only [Set.mem, Nat.zero_add, Nat.add_zero, false_or] at this
  rw [this]
  constructor
  · rintro ⟨v, h, rfl⟩
    split
    · exact .inl ⟨‹_›, h⟩
    · exact .inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨j, h2, (ite_eq_left h1).symm⟩
    · exact ⟨_, h2, by rw [ite_eq_right (by omega)]; omega⟩

theorem put_reads {W : Nat → Tree} {t : Tree} {d j : Nat} :
    (t.put W d).reads j ↔ (j < d ∧ t.reads j) ∨ (d ≤ j ∧ ∃ i, t.reads (d + i) ∧ (W i).reads (j - d)) := by
  have := reads_part.mem (Φ := fun k t => t.put W (d + k)) (fun v => {j | (j < d ∧ j = v) ∨ d ≤ j ∧ d ≤ v ∧ (W (v - d)).reads (j - d)}) (x := j) t
    (fun k i h => by simp only [Tree.put, ite_eq_left (show i < d + k by omega)]; show ¬ i = k + j; omega)
    fun k v => by
      simp only [Tree.put, Set.mem]
      split
      · simp only [reads]; omega
      · rw [show k + v - (d + k) = v - d by omega, lift_reads, show k + j - (d + k) = j - d by omega]; simp only [Nat.not_lt_zero, false_and, false_or]
        exact ⟨fun h => .inr ⟨by omega, by omega, h.2⟩, fun h => h.elim (by omega) fun h => ⟨by omega, h.2.2⟩⟩
  simp only [Set.mem, Nat.zero_add, Nat.add_zero, false_or] at this
  rw [this]
  constructor
  · rintro ⟨v, h, ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩⟩
    · exact .inl ⟨h1, h⟩
    · exact .inr ⟨h1, v - d, by rwa [Nat.add_sub_cancel' h2], h3⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, i, h2, h3⟩)
    · exact ⟨j, h2, .inl ⟨h1, rfl⟩⟩
    · exact ⟨_, h2, .inr ⟨h1, Nat.le_add_right .., by rwa [Nat.add_sub_cancel_left]⟩⟩

section
variable {W W' : Nat → Tree} {t : Tree}

theorem lift_mid {a d : Nat} (hd : d ≤ a) (s : Nat) (t : Tree) (c : Nat) : (t.lift a c).lift s (c + d) = t.lift (a + s) c :=
  hom_eq (Φ := fun k t => (t.lift a (c + k)).lift s (c + d + k)) (Ψ := fun k => lift (a + s) (c + k)) t fun k i _ => by
    simp only [lift]; congr 1; repeat' split
    all_goals omega

theorem lift_lift (a b : Nat) (t : Tree) (c : Nat) : (t.lift a c).lift b c = t.lift (a + b) c := lift_mid (Nat.zero_le a) b t c

theorem lift_low {s c : Nat} (h : ∀ i, t.reads i → i < c) : t.lift s c = t :=
  hom_eq (Φ := fun k => lift s (c + k)) (Ψ := fun _ t => t) t fun k i hi => by
    simp only [lift]; split
    · rfl
    · have := h _ (hi (by omega)); omega

theorem put_low {d : Nat} (h : ∀ i, t.reads i → i < d) : t.put W d = t :=
  hom_eq (Φ := fun k => put W (d + k)) (Ψ := fun _ t => t) t fun k i hi => by
    simp only [put]; split
    · rfl
    · have := h _ (hi (by omega)); omega

theorem lift_put {W W' : Nat → Tree} (j : Nat) (t : Tree) (e : Nat) (h : ∀ i, t.reads (e + i) → W' i = (W i).lift j 0) : t.put W' e = (t.put W e).lift j e :=
  hom_eq (Φ := fun k => put W' (e + k)) (Ψ := fun k t => (t.put W (e + k)).lift j (e + k)) t fun k i hi => by
    simp only [put]; split
    · next h' => simp only [lift, ite_eq_left h']
    · have := lift_mid (Nat.le_refl (e + k)) j (W (i - (e + k))) 0
      rw [Nat.zero_add] at this
      rw [this, h _ (by rw [show e + (i - (e + k)) = i - k by omega]; exact hi (by omega)), lift_lift, Nat.add_comm]

theorem put_lift_under (Z : Nat → Tree) (s : Nat) (t : Tree) (c : Nat) : (t.lift s c).put Z (c + s) = (t.put Z c).lift s c :=
  hom_eq (Φ := fun k t => (t.lift s (c + k)).put Z (c + s + k)) (Ψ := fun k t => (t.put Z (c + k)).lift s (c + k)) t fun k i _ => by
    by_cases h : i < c + k
    · simp only [lift, put, h, ite_true, ite_eq_left (show i < c + s + k by omega)]
    · simp only [lift, put, h, ite_false, ite_eq_right (show ¬ i + s < c + s + k by omega)]
      have := lift_mid (Nat.le_refl (c + k)) s (Z (i - (c + k))) 0
      rw [show i + s - (c + s + k) = i - (c + k) by omega, show c + s + k = c + k + s by omega, ← this, Nat.zero_add]

theorem put_congr {d : Nat} (h : ∀ i, t.reads (i + d) → W i = W' i) : t.put W d = t.put W' d :=
  hom_eq (Φ := fun k => put W (d + k)) (Ψ := fun k => put W' (d + k)) t fun k i hi => by
    simp only [put]; split
    · rfl
    · rw [h _ (by rw [show i - (d + k) + d = i - k by omega]; exact hi (by omega))]

theorem put_put (X Z : Nat → Tree) (t : Tree) (d : Nat) : (t.put X d).put Z d = t.put (fun i => (X i).put Z 0) d :=
  hom_eq (Φ := fun k t => (t.put X (d + k)).put Z (d + k)) (Ψ := fun k => put (fun i => (X i).put Z 0) (d + k)) t fun k i _ => by
    simp only [put]; split
    · next h => simp only [put, ite_eq_left h]
    · have := put_lift_under Z (d + k) (X (i - (d + k))) 0
      rwa [Nat.zero_add] at this

theorem put_lifted (n : Nat) (a : Tree) (W : Nat → Tree) (c : Nat) (h : ∀ i, W (i + n) = .bvar i) : (a.lift n c).put W c = a :=
  hom_eq (Φ := fun k t => (t.lift n (c + k)).put W (c + k)) (Ψ := fun _ t => t) a fun k i _ => by
    by_cases hi : i < c + k
    · simp only [lift, put, hi, ite_true]
    · simp only [lift, put, hi, ite_false, ite_eq_right (show ¬ i + n < c + k by omega), show i + n - (c + k) = i - (c + k) + n by omega, h, Nat.not_lt_zero]
      congr 1; omega

theorem lift_none (t : Tree) (d : Nat) : t.lift 0 d = t :=
  hom_eq (Φ := fun k => lift 0 (d + k)) (Ψ := fun _ t => t) t fun k i _ => by simp [lift]

theorem put_bvar {d : Nat} : t.put (fun i => .bvar i) d = t := by
  have := put_lifted 0 t (fun i => .bvar i) d fun _ => rfl
  rwa [lift_none] at this

theorem lift_put_at {W : Nat → Tree} (n h : Nat) (t : Tree) (d : Nat) : (t.put W (d + n)).lift h d =
    t.put (fun i => if i < n then .bvar (i + h) else (W (i - n)).lift (n + h) 0) d :=
  hom_eq (Φ := fun k t => (t.put W (d + n + k)).lift h (d + k)) (Ψ := fun k => put _ (d + k)) t fun k i _ => by
    by_cases h1 : i < d + k
    · simp only [put, h1, ite_true, ite_eq_left (show i < d + n + k by omega), lift]
    · by_cases h2 : i < d + n + k
      · simp only [put, h1, h2, ite_true, ite_false, ite_eq_left (show i - (d + k) < n by omega), lift, Nat.not_lt_zero]
        congr 1; omega
      · have := lift_mid (show d + k ≤ d + n + k by omega) h (W (i - (d + n + k))) 0
        rw [Nat.zero_add] at this
        simp only [put, h1, h2, ite_false, ite_eq_right (show ¬ i - (d + k) < n by omega), this, lift_lift, show i - (d + k) - n = i - (d + n + k) by omega,
          show n + h + (d + k) = d + n + k + h by omega]

theorem put_below (W : Nat → Tree) (k : Nat) (t : Tree) (d : Nat) : t.put W (d + k) = t.put (fun i => if i < k then .bvar i else (W (i - k)).lift k 0) d := by
  have := lift_put_at (W := W) k 0 t d
  simpa only [Nat.add_zero, lift_none] using this
end

theorem lift_apps (s d : Nat) (as : List Tree) : ∀ f : Tree, (f.apps as).lift s d = (f.lift s d).apps (as.map (·.lift s d)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

theorem levelsIn_put_iff {ps : List Name} {W : Nat → Tree} {t : Tree} {d : Nat} :
    (t.put W d).levelsIn ps ↔ t.levelsIn ps ∧ ∀ j, t.reads (d + j) → (W j).levelsIn ps := by
  have := (levels_part ps).put (W := W) (x := ()) t d
  simp only [Set.mem] at this
  rw [← Bool.not_eq_false, this]; simp

theorem levelsIn_put {ps : List Name} {W : Nat → Tree} (hW : ∀ i, (W i).levelsIn ps) {t : Tree} (h : t.levelsIn ps) (d : Nat) : (t.put W d).levelsIn ps :=
  levelsIn_put_iff.mpr ⟨h, fun i _ => hW i⟩

theorem levelsIn_lift {ps : List Name} (s : Nat) (t : Tree) (d : Nat) : (t.lift s d).levelsIn ps = t.levelsIn ps :=
  by have : _ = _ := congrFun ((levels_part ps).lift s t d) (); cases h : levelsIn ps t <;> simp_all [Set.ofPred]

end Tree

instance Tree.decNames (n : Name) : ∀ t : Tree, Decidable (n ∈ t.names)
  | .atom _ A => decNames n A
  | .bvar _ | .sort _ | .lit _ => .isFalse id
  | .const c _ => inferInstanceAs (Decidable (n = c))
  | .app f a => @instDecidableOr _ _ (decNames n f) (decNames n a)
  | .lam A b | .pi A b => @instDecidableOr _ _ (decNames n A) (decNames n b)
  | .letE A v b => @instDecidableOr _ _ (@instDecidableOr _ _ (decNames n A) (decNames n v)) (decNames n b)
  | .proj S _ e => @instDecidableOr _ _ (inferInstanceAs (Decidable (n = S))) (decNames n e)

def Tree.ownApp (S : Name) (ps : List Name) (np d : Nat) : Tree :=
  Tree.apps (.const S (ps.map .param)) ((List.range np).map fun i => .bvar (d - 1 - i))

inductive Spelt : Tree → Tree → Prop
  | refl (t : Tree) : Spelt t t
  | app {f g a b : Tree} : Spelt f g → Spelt a b → Spelt (.app f a) (.app g b)
  | lam {a b a' b' : Tree} : Spelt a a' → Spelt b b' → Spelt (.lam a b) (.lam a' b')
  | pi {a b a' b' : Tree} : Spelt a a' → Spelt b b' → Spelt (.pi a b) (.pi a' b')
  | sort {l l' : RawLevel} : (∀ v, l.at v = l'.at v) → Spelt (.sort l) (.sort l')
  | const {c : Name} {ls ls' : List RawLevel} :
    (∀ v, ls.map (·.at v) = ls'.map (·.at v)) → Spelt (.const c ls) (.const c ls')
  | proj {S : Name} {i : Nat} {a b : Tree} : Spelt a b → Spelt (.proj S i a) (.proj S i b)
  | letE {a a' v v' b b' : Tree} : Spelt a a' → Spelt v v' → Spelt b b' → Spelt (.letE a v b) (.letE a' v' b')

end Soulgem
