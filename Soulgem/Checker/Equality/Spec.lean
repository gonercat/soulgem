module

public import Soulgem.Checker.Equality.GoalOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table}

def Reduct (m : Mem) (G' : Ghost) (m' : Mem) (B : Judge Φ) (v r : Nat) : Prop := r ≠ 0 →
  (kind m v = 11 → r = v) ∧ Ok (B := B) m' G' (fun W s => Fill m' G' W v s) r

/-- 0 means no result: no step, or a pair that must be decided first. -/
structure Beyond (B : Judge Φ) [Tabs B] (P : Fn → Stmt) : Prop where
  eval : ∀ n, Inside B P n
  whnf : ∀ n m G v sp, Inv m G B → Is m v → border ≤ sp → sp ≤ 2 ^ 31 →
    Runs P n .whnf [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Reduct m G' m' B v r
  reduct : ∀ n m G v how, Inv m G B → Is m v →
    Runs P n .reduct [v, how, border] m fun m' r => ∃ G', Step m G B m' G' border ∧ Tables m m' ∧ Reduct m G' m' B v r
  typeof : ∀ n m G v sp, Inv m G B → Is m v → border ≤ sp → sp ≤ 2 ^ 31 →
    Runs P n .typeof [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Is m' r ∧ TyV m' G' B v r)
  structof : ∀ n m G T, Inv m G B → Is m T → Runs P n .structof [T] m fun m' r => m' = m ∧
    (r ≠ 0 → r < 2 ^ 32 ∧ kind m T = 8 ∧ ∃ S, G.name (rd m .va T) = some S ∧ StructV m G B T S (r - 1))
  ncmp : ∀ n m G a b, Inv m G B → Is m a → Is m b → kind m a = 2 → kind m b = 2 →
    Runs P n .ncmp [a, b] m fun m' r => ∃ G', Step m G B m' G' border ∧ (r = 0 → EqV m G B a b)
  texts : ∀ {m G k a b n}, Inv m G B → k = 3 ∨ k = 4 → (∀ i < n, rd m .nb (a + i) = rd m .nb (b + i)) → G.leaf k a n = G.leaf k b n

def Stays (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (f : Fn) : Prop :=
  ∀ m G as n, Inv m G B → Runs P n f as m fun m' _ => ∃ G', Inv m' G' B

def Moves (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (f : Fn) : Prop :=
  ∀ m G as n, Inv m G B → Runs P n f as m fun m' _ => ∃ G', Step m G B m' G' border

theorem Moves.stays {B : Judge Φ} [Tabs B] {P : Fn → Stmt} {f : Fn} (h : Moves B P f) : Stays B P f :=
  fun m G as n hI => wp_mono (h m G as n hI) fun _ _ ⟨G', S⟩ => ⟨G', S.inv⟩

variable {B : Judge Φ} [B.Lawful] {m m' : Mem} {G G' : Ghost} {v r : Nat}

theorem call_to {P : Fn → Stmt} {n x : Nat} {l : Loc} {Q : Mem → Loc → Prop} {f : Fn} {as : List Exp} {vs : List Nat}
    {R : Mem → Nat → Prop} (e : as.map (·.eval m l) = vs) (h : ∀ k < n, Runs P k f vs m R)
    (hQ : ∀ m' r, R m' r → Q m' (set l x r)) : wp P (fun _ => True) n (.call x f as) Q m l := call_of (e ▸ h) hQ

theorem Reduct.red (h : Reduct m G' m' B v r) (hr : r ≠ 0) (hk : kind m' v = kind m v) : Is m' r ∧ RedV m' G' B v r := by
  obtain ⟨h1, h2⟩ := h hr
  refine ⟨h2.1, ?_⟩
  by_cases k : kind m v = 11
  · rw [h1 k]; exact .refl v
  · exact .of_ok (hk ▸ k) h2

end Soulgem.R
