module

public import Soulgem.Checker.Blocks.BlkMeet
public import Soulgem.Checker.Blocks.BlkTerms
public import Soulgem.Checker.Blocks.RecFlags
public import Soulgem.Theory.Blocks.NestScan

/-! Terms stored after their parts, containers in the order of their numbers (`RawBlock.Scans`). Cells of an entry: 0
term, 1 binders above, 2 3 containers known before and after, 4 5 6 places of the parts, 7 head or 0, 8 rows for unread
variables, 9 not 0 if a type variable may occur, 10 group of the head variable if it is a container type, else 0. -/

@[expose] public section

namespace Soulgem

theorem Tree.head_reads : ∀ {t : Tree} {i : Nat}, t.head = .bvar i → t.reads i
  | .app f _, _, h => .inl (head_reads (t := f) h)
  | .bvar _, _, h => by cases h; rfl

namespace RawBlock

variable {find : Name → Option RawBlock} {κ : Nat → Option (Nat × Nat)}

theorem _root_.Soulgem.Tree.spine_fst : ∀ (t : Tree) (as : List Tree), (t.spine as).1 = t.head
  | .app f a, as => Tree.spine_fst f (a :: as)
  | .atom .., _ | .bvar _, _ | .sort _, _ | .const .., _ | .lit _, _ | .lam .., _ | .pi .., _ | .letE .., _ | .proj .., _ => rfl

theorem Scans.free (t : Tree) : ∀ {d n}, (∀ i, t.reads (d + i) → κ i = none) → t.atoms = ∅ → Scans find κ d t n n := by
  have up {t : Tree} {d : Nat} (h : ∀ i, t.reads (d + i + 1) → κ i = none) : ∀ i, t.reads (d + 1 + i) → κ i = none := fun i hi => h i (by rwa [Nat.add_right_comm])
  have two {A B : Set (Nat × Tree)} (h : A ∪ B = ∅) := Set.union_empty_iff.mp h
  induction t with
  | atom k A => exact fun _ h => (h ▸ (.inl rfl : (k, A) ∈ (Tree.atom k A).atoms) : (k, A) ∈ (∅ : Set _)).elim
  | bvar i =>
    intro d n h _
    by_cases hi : i < d
    · exact .bound hi
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hi)
      exact .plain (h j rfl)
  | sort => exact fun _ _ => .sort
  | const => exact fun _ _ => .const
  | lit => exact fun _ _ => .lit
  | app f a h1 h2 =>
    intro d n h ha
    refine .app ⟨fun i g s e => by rw [h i (Tree.head_reads ((Tree.spine_fst _ _).symm.trans e))]; exact nofun, fun c us as k e _ _ x hx i hi =>
      h i (((Tree.app f a).spine_reads (as := []) (by rw [e]; exact List.mem_of_mem_take hx) hi).resolve_right fun ⟨_, h, _⟩ => nomatch h)⟩ (h1 (fun i hi => h i (.inl hi)) (two ha).1) (h2 (fun i hi => h i (.inr hi)) (two ha).2)
  | lam A c h1 h2 => exact fun h ha => .lam (h1 (fun i hi => h i (.inl hi)) (two ha).1) (h2 (up fun i hi => h i (.inr hi)) (two ha).2)
  | pi A c h1 h2 => exact fun h ha => .pi (h1 (fun i hi => h i (.inl hi)) (two ha).1) (h2 (up fun i hi => h i (.inr hi)) (two ha).2)
  | letE A v c h1 h2 h3 => exact fun h ha => .letE (h1 (fun i hi => h i (.inl hi)) (two (two ha).1).1) (h2 (fun i hi => h i (.inr (.inl hi))) (two (two ha).1).2) (h3 (up fun i hi => h i (.inr (.inr hi))) (two ha).2)
  | proj S i e h1 => exact fun h ha => .proj (h1 h ha)

def NotHead (κ : Nat → Option (Nat × Nat)) (d : Nat) (t : Tree) : Prop := ∀ i g s, t.head = .bvar (d + i) → κ i ≠ some (g + 1, s)

theorem free_of_head {d : Nat} {t : Tree} (h0 : NotHead κ d t) (h : ∀ c us, t.head = .const c us → find c = none) : Free find κ d t := by
  refine ⟨fun i g s e => h0 i g s ((Tree.spine_fst t ([])).symm.trans e), fun c us as k e hc => ?_⟩
  rw [h c us ((Tree.spine_fst t ([])).symm.trans (congrArg Prod.fst e))] at hc
  cases hc

def Flagged (κ : Nat → Option (Nat × Nat)) (d : Nat) (t : Tree) (n n' f : Nat) : Prop := (f = 0 → NotHead κ d t) ∧ (f ≠ 0 → Heads κ d t n n')

end RawBlock

namespace R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {x : Nat} {b : Nat → Nat}
  {find : Name → Option RawBlock} {κ : Nat → Option (Nat × Nat)} {z j : Nat}

def EntGood (find : Name → Option RawBlock) (κ : Nat → Option (Nat × Nat)) (T : Nat → Option Tree) (b : Nat → Nat) (z j : Nat) (t : Tree) : Prop :=
  RawBlock.Scans find κ (b (z + 16 * j + 1)) t (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) ∧ (b (z + 16 * j + 7) ≠ 2 ^ 31 → T (b (z + 16 * j + 7)) = some t.head) ∧
    RawBlock.Flagged κ (b (z + 16 * j + 1)) t (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) (b (z + 16 * j + 10))

def EntBefore (find : Name → Option RawBlock) (κ : Nat → Option (Nat × Nat)) (T : Nat → Option Tree) (b : Nat → Nat) (z j : Nat) : Prop :=
  ∀ p < j, ∀ t, T (b (z + 16 * p)) = some t → EntGood find κ T b z p t

def EntStep (find : Name → Option RawBlock) (κ : Nat → Option (Nat × Nat)) (T : Nat → Option Tree) (b : Nat → Nat) (z j : Nat) : Prop :=
  ∃ t, T (b (z + 16 * j)) = some t ∧ (EntBefore find κ T b z j → EntGood find κ T b z j t)

theorem before_of_ents {T : Nat → Option Tree} {n : Nat} (H : ∀ j < n, EntStep find κ T b z j) : EntBefore find κ T b z n := by
  intro j hj
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro u hu
    obtain ⟨t, h1, h2⟩ := H j hj
    cases hu.symm.trans h1
    exact h2 fun p hp => ih p hp (by omega)

/-! Locals from `x`: 0 table, 1 binder codes, 2 their number, 3 number of types, 4 classes before each group, 5 number
of containers, 6 entry, 7 its cells, 8 its term, 9 node, 10 head. -/

def subC (x i : Nat) (a d n n' : Exp) : Cnd :=
  let p := &x ⊞ .shl 4 (at_ (&(x + 7)) i)
  at_ (&(x + 7)) i ≺ &(x + 6) ⋏ L .bs p ≐ a ⋏ at_ p 1 ≐ d ⋏ at_ p 2 ≐ n ⋏ at_ p 3 ≐ n'

def partE (x i k : Nat) : Exp := at_ (&x ⊞ .shl 4 (at_ (&(x + 7)) i)) k

abbrev outE (x i : Nat) : Exp := partE x i 3

def noTypeP (y : Nat) (a : Exp) : Stmt := y ≔ L .ci a ⊟ #1 ;; need (&y ≺ C 145 ⋏ gcE (&y) 0 ≐ a ⋏ .not (gcE (&y) 1 ≐ #2))

def entHeadP (x : Nat) : Stmt :=
  .ite (&(x + 10) ≐ #(2 ^ 31)) .skip (.ite (&(x + 9) ≺ #(2 ^ 62))
    (let p := &x ⊞ .shl 4 (at_ (&(x + 7)) 4)
     need (at_ (&(x + 7)) 4 ≺ &(x + 6) ⋏ L .bs p ≐ fnE (&(x + 9)) ⋏ at_ p 7 ≐ &(x + 10))) (need (&(x + 10) ≐ &(x + 8))))

def entVarP (x : Nat) : Stmt :=
  let e := &(x + 7); let g := at_ e 4
  x + 11 ≔ idxE (&(x + 9)) ⊟ at_ e 1 ;; need (.not (idxE (&(x + 9)) ≺ at_ e 1) ⋏ &(x + 11) ≺ &(x + 3)) ;; x + 12 ≔ &(x + 3) ⊟ #1 ⊟ &(x + 11) ;;
  need (at_ e 10 ≐ g ⋏ .not (&(x + 5) ≺ g) ⋏ .not (&(x + 12) ≺ L .bs (&(x + 4) ⊞ g)) ⋏ &(x + 12) ≺ L .bs (&(x + 4) ⊞ g ⊞ #1) ⋏
    ((.not (at_ e 2 ≺ g) ⋏ at_ e 3 ≐ at_ e 2) ⋎ (g ≐ at_ e 2 ⊞ #1 ⋏ at_ e 3 ≐ g)))

def entP (x : Nat) : Stmt :=
  let e := &(x + 7); let w := &(x + 9)
  .ite (at_ e 9 ≐ #0) (need (at_ e 3 ≐ at_ e 2 ⋏ &(x + 2) ⊞ at_ e 1 ≺ #(2 ^ 32) ⋏ at_ e 10 ≐ #0) ;; onlyP (x + 11) (&(x + 8)) (&(x + 2) ⊞ at_ e 1) (&(x + 2)) (&(x + 1)) (at_ e 8) 1) (
  .ite (w ≺ #(2 ^ 62)) (need (subC x 4 (fnE w) (at_ e 1) (at_ e 2) (outE x 4) ⋏ at_ e 10 ≐ partE x 4 10) ;;
    .ite (at_ e 10 ≐ #0) (need (subC x 5 (argE w) (at_ e 1) (outE x 4) (at_ e 3) ⋏ .not (&(x + 10) ≐ #(2 ^ 31))) ;;
      .ite (.shr 58 (L .nd (&(x + 10))) ≐ #50) (noTypeP (x + 11) (idxE (L .nd (&(x + 10))))) .skip)
      (need (at_ e 3 ≐ outE x 4 ⋏ &(x + 2) ⊞ at_ e 1 ≺ #(2 ^ 32)) ;;
        onlyE (x + 11) (argE w) (&(x + 2) ⊞ at_ e 1) (&(x + 2)) (&(x + 1)) (at_ e 8) (#(2 ^ 16) ⊞ L .bs (&(x + 4) ⊞ #1)))) (
  .ite (w ≺ #(3 * 2 ^ 62)) (need (subC x 4 (fnE w) (at_ e 1) (at_ e 2) (outE x 4) ⋏ subC x 5 (argE w) (at_ e 1 ⊞ #1) (outE x 4) (at_ e 3) ⋏ at_ e 10 ≐ #0)) (
  .ite (.shr 58 w ≐ #48) (entVarP x) (
  .ite (.shr 58 w ≐ #51)
    (need (at_ e 10 ≐ #0) ;; cellOf .lt .wt (&(x + 8)) w 0 (x + 11) ;; cellOf .lt .wt (&(x + 8)) w 1 (x + 12) ;; cellOf .lt .wt (&(x + 8)) w 2 (x + 13) ;;
      need (subC x 4 (&(x + 11)) (at_ e 1) (at_ e 2) (outE x 4) ⋏ subC x 5 (&(x + 12)) (at_ e 1) (outE x 4) (outE x 5) ⋏
        subC x 6 (&(x + 13)) (at_ e 1 ⊞ #1) (outE x 5) (at_ e 3)))
    (need (.shr 58 w ≐ #52 ⋏ at_ e 10 ≐ #0) ;; cellOf .jt .jw (&(x + 8)) w 2 (x + 11) ;; need (subC x 4 (&(x + 11)) (at_ e 1) (at_ e 2) (at_ e 3)))))))

def scanP (x : Nat) (n : Exp) : Stmt :=
  forP (x + 6) n (x + 7 ≔ &x ⊞ .shl 4 (&(x + 6)) ;; x + 8 ≔ L .bs (&(x + 7)) ;;
    need (&(x + 8) ≺ #(2 ^ 31) ⋏ keptE (&(x + 8)) ⋏ .not (L .nd (&(x + 8)) ≐ #0)) ;; x + 9 ≔ L .nd (&(x + 8)) ;; x + 10 ≔ at_ (&(x + 7)) 7 ;;
    entHeadP x ;; entP x)

structure ScanEnv (m : Mem) (b : Nat → Nat) (κ : Nat → Option (Nat × Nat)) (l : Loc) (x z r np nF o ni : Nat) : Prop where
  h0 : l x = z
  h1 : l (x + 1) = r
  h2 : l (x + 2) = np + nF
  h3 : l (x + 3) = nF
  h4 : l (x + 4) = o
  h5 : l (x + 5) = ni
  small : np + nF < 2 ^ 32
  r32 : r < 2 ^ 32
  o32 : o < 2 ^ 32
  z32 : z < 2 ^ 32
  ni32 : ni < 2 ^ 32
  codes : ∀ p < nF, b (r + (np + p)) = 2 ^ 16 + p
  only : ∀ i, nF ≤ i → κ i = none
  class_ : ∀ i < nF, ∀ g ≤ ni, b (o + g) ≤ nF - 1 - i → nF - 1 - i < b (o + g + 1) → ∃ s, κ i = some (g, s)
  conts : ∀ i g s, κ i = some (g + 1, s) → i < nF ∧ b (o + 1) ≤ nF - 1 - i

structure AtEnt (m : Mem) (b : Nat → Nat) (l : Loc) (x z j t : Nat) : Prop where
  tab : l x = z
  ix : l (x + 6) = j
  ad : l (x + 7) = z + 16 * j
  tm : l (x + 8) = t
  nd : l (x + 9) = rd m .nd t
  hd : l (x + 10) = b (z + 16 * j + 7)

section
variable {t : Nat} {tt : Tree} (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)

omit [Tabs B] in
theorem bmod (hb : ∀ i, rd m .bs i = b i) (a : Nat) : b (a % 2 ^ 64) = b a := by rw [← hb, ← hb, rd_mod]

omit [Tabs B] in
theorem bmod_add (hb : ∀ i, rd m .bs i = b i) (a k : Nat) : b (a % 2 ^ 64 + k) = b (a + k) := by rw [← bmod hb, Nat.mod_add_mod, bmod hb]

omit [Tabs B] in
include hb in
theorem AtEnt.cell (A : AtEnt m b l x z j t) (i : Nat) : (at_ (&(x + 7)) i).eval m l = b (z + 16 * j + i) := by
  ev [Blk.at_, A.ad]; rw [hb]

omit [Tabs B] in
theorem AtEnt.on (A : AtEnt m b l x z j t) (L : Below (x + 11) l l') : AtEnt m b l' x z j t where
  tab := (L _ (by omega)).trans A.tab
  ix := (L _ (by omega)).trans A.ix
  ad := (L _ (by omega)).trans A.ad
  tm := (L _ (by omega)).trans A.tm
  nd := (L _ (by omega)).trans A.nd
  hd := (L _ (by omega)).trans A.hd

omit [Tabs B] in
include hb in
theorem AtEnt.part (A : AtEnt m b l x z j t) (i k : Nat) : (partE x i k).eval m l = b (z + 16 * b (z + 16 * j + i) + k) := by
  have h := A.cell hb i
  simp only [partE, Blk.at_, Exp.eval] at h ⊢
  rw [rd_mod, h, A.tab, hb, bmod_add hb, shl4, ← bmod hb, Nat.add_right_comm, Nat.add_mod_mod, bmod hb, Nat.add_right_comm]

omit [Tabs B] in
include hb in
theorem AtEnt.sub (A : AtEnt m b l x z j t) {i d n n' : Nat} {a ed en en' : Exp} {u : Tree} (hd : ed.eval m l = d) (hn : en.eval m l = n) (hn' : en'.eval m l = n')
    (h : (subC x i a ed en en').holds m l) (hu : G.term (a.eval m l) = some u) (H : EntBefore find κ G.term b z j) :
    RawBlock.Scans find κ d u n n' ∧ RawBlock.Flagged κ d u n n' (b (z + 16 * b (z + 16 * j + i) + 10)) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  have hc := A.cell hb i
  have g1 : _ < _ := g1
  rw [hc, show (&(x + 6) : Exp).eval m l = j from A.ix] at g1
  simp only [Cnd.holds, hd, hn, hn'] at g2 g3 g4 g5
  simp only [Blk.at_, Exp.eval] at hc g2 g3 g4 g5
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, hc, A.tab, shl4, hb, bmod hb] at g2 g3 g4 g5
  have := H _ g1 u (by rw [g2]; exact hu)
  unfold EntGood at this
  rw [g3, g4, g5] at this
  exact ⟨this.1, this.2.2⟩

include hI hb in
theorem entHeadP_ok (A : AtEnt m b l x z j t) (hu : G.term t = some tt) :
    Shows P m (x + 11) (entHeadP x) l (EntBefore find κ G.term b z j → b (z + 16 * j + 7) ≠ 2 ^ 31 → G.term (b (z + 16 * j + 7)) = some tt.head) := by
  have node := (hI.terms _ _ hu).node
  refine .ite (fun c => .skip fun _ h => absurd (A.hd.symm.trans c) h) fun c => .ite (fun c1 => .need fun ⟨g1, g2, g3⟩ H _ => ?_) fun c1 => .need fun g _ _ => ?_
  · have c1 : rd m .nd t < 2 ^ 62 := A.nd ▸ c1
    cases node with
    | app _ hf _ =>
      have hc := A.cell hb 4
      have g1 : _ < _ := g1
      rw [hc, show (&(x + 6) : Exp).eval m l = j from A.ix] at g1
      have ef : (fnE (&(x + 9))).eval m l = fnOf (rd m .nd t) := by simp only [fnE, Exp.eval, A.nd]; rfl
      simp only [Cnd.holds, ef] at g2 g3
      simp only [Blk.at_, Exp.eval] at hc g2 g3
      simp only [Nat.mod_add_mod, Nat.add_mod_mod, hc, A.tab, shl4, hb, bmod hb, A.hd] at g2 g3
      have := (H _ g1 _ (by rw [g2]; exact hf)).2.1 (by rw [g3]; exact fun h => c (A.hd.trans h))
      rwa [g3] at this
    | _ => omega
  · have c1 : ¬ rd m .nd t < 2 ^ 62 := A.nd ▸ c1
    have g : l (x + 10) = l (x + 8) := g
    rw [← A.hd, g, A.tm, hu]
    cases node with
    | app h _ _ => exact absurd h c1
    | _ => rfl

include N hI hb in
theorem entP_ok {r np nF o ni : Nat} (E : ScanEnv m b κ l x z r np nF o ni) (A : AtEnt m b l x z j t) (hu : G.term t = some tt) (ha : tt.atoms = ∅)
    (hf : ∀ {l' : Loc} {y a : Nat} {e : Exp}, Is m l' y e a → Shows P m y (noTypeP y e) l' (∀ c, G.name a = some c → find c = none)) :
    Shows P m (x + 11) (entP x) l (EntBefore find κ G.term b z j → (b (z + 16 * j + 7) ≠ 2 ^ 31 → G.term (b (z + 16 * j + 7)) = some tt.head) →
      RawBlock.Scans find κ (b (z + 16 * j + 1)) tt (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) ∧
        RawBlock.Flagged κ (b (z + 16 * j + 1)) tt (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) (b (z + 16 * j + 10))) := by
  have node := (hI.terms _ _ hu).node
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have q1 := A.cell hb 1; have q2 := A.cell hb 2; have q3 := A.cell hb 3; have q10 := A.cell hb 10
  have ew : (&(x + 9)).eval m l = rd m .nd t := A.nd
  have ef : (fnE (&(x + 9))).eval m l = fnOf (rd m .nd t) := by simp only [fnE, Exp.eval, A.nd]; rfl
  have ea : (argE (&(x + 9))).eval m l = argOf (rd m .nd t) := by simp only [argE, Exp.eval, A.nd]; rfl
  have ei : (idxE (&(x + 9))).eval m l = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, A.nd]; rfl
  have d32 := b32 (z + 16 * j + 1)
  have q1' : (at_ (&(x + 7)) 1 ⊞ #1).eval m l = b (z + 16 * j + 1) + 1 := by
    show (_ + 1) % 2 ^ 64 = _
    rw [q1]; omega
  refine .ite (fun _ => .need' fun ⟨g1, g2, g10⟩ => ?_) fun _ => .ite (fun c1 => .need' fun ⟨g1, g10⟩ => ?_) fun c1 => .ite (fun c2 => .need fun ⟨g1, g2, g10⟩ => ?_) fun c2 =>
    .ite (fun c3 => ?_) fun c3 => .ite (fun c4 => ?_) fun c4 => .need' fun ⟨c5, g10⟩ => ?_
  · have g1 : _ = _ := g1
    have g2 : _ < 2 ^ 32 := g2
    have g10 : _ = 0 := g10
    rw [q3, q2] at g1
    rw [q10] at g10
    have ed : (&(x + 2) ⊞ at_ (&(x + 7)) 1).eval m l = np + nF + b (z + 16 * j + 1) := by
      show (l (x + 2) + _) % 2 ^ 64 = _
      rw [E.h2, q1]; have := E.small; omega
    rw [ed] at g2
    have keep : ∀ {v y : Nat}, y < x + 11 → set l (x + 11) v y = l y := fun {v y} h => by simp [set, show y ≠ x + 11 by omega]
    refine fun n => wp_only N hI hu (d := np + nF + b (z + 16 * j + 1)) (k := np + nF) (r := r) ?_ ?_ ?_ ?_ (Nat.le_add_right _ _) g2
      (by have := E.r32; have := E.small; omega) (by decide) fun a h => ⟨rfl, .set (Nat.le_refl _), fun _ _ => ?_⟩
    · intro a; exact (keep (by omega)).trans A.tm
    · intro a
      have := (A.on (l' := set l (x + 11) a) (.set (Nat.le_refl _))).cell hb 1
      show (set l (x + 11) a (x + 2) + _) % 2 ^ 64 = _
      rw [this, keep (by omega), E.h2]; have := E.small; omega
    · intro a; exact (keep (by omega)).trans E.h2
    · intro a; exact (keep (by omega)).trans E.h1
    · have key : ∀ i, tt.reads (b (z + 16 * j + 1) + i) → κ i = none := fun i hi => ?_
      · rw [g1, g10]
        refine ⟨.free tt key ha, fun _ i g s e => ?_, fun h => absurd rfl h⟩
        rw [key i (Tree.head_reads e)]
        exact nofun
      by_cases hn : nF ≤ i
      · exact E.only i hn
      · have h1 := h (np + (nF - 1 - i)) (by omega) (by rw [hb, E.codes _ (by omega)]; omega)
        exact absurd (by rwa [show np + nF + b (z + 16 * j + 1) - 1 - (np + (nF - 1 - i)) = b (z + 16 * j + 1) + i by omega]) h1
  · have c1 : rd m .nd t < 2 ^ 62 := A.nd ▸ c1
    cases node with
    | @app f a _ h1 h2 =>
      have g10 : _ = _ := g10
      rw [q10, A.part hb 4 10] at g10
      have fst := A.sub (find := find) (κ := κ) hb q1 q2 (A.part hb 4 3) g1 (ef ▸ h1)
      rw [← g10] at fst
      refine .ite (fun c0 => .need' fun ⟨g2, g3⟩ => ?_) fun c0 => .need' fun ⟨g2, g3⟩ => ?_
      · have c0 : _ = 0 := c0
        rw [q10] at c0
        have h0 : b (z + 16 * j + 7) ≠ 2 ^ 31 := fun h => g3 (A.hd.trans h)
        have fin : ∀ {l'}, Shows P m (x + 11) (.ite (.shr 58 (L .nd (&(x + 10))) ≐ #50) (noTypeP (x + 11) (idxE (L .nd (&(x + 10))))) .skip) l'
            (G.term (b (z + 16 * j + 7)) = some (Tree.app f a).head → ∀ c us, (Tree.app f a).head = .const c us → find c = none) → Shows P m (x + 11)
            (.ite (.shr 58 (L .nd (&(x + 10))) ≐ #50) (noTypeP (x + 11) (idxE (L .nd (&(x + 10))))) .skip) l' (EntBefore find κ G.term b z j →
            (b (z + 16 * j + 7) ≠ 2 ^ 31 → G.term (b (z + 16 * j + 7)) = some (Tree.app f a).head) →
            RawBlock.Scans find κ (b (z + 16 * j + 1)) (.app f a) (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) ∧
              RawBlock.Flagged κ (b (z + 16 * j + 1)) (.app f a) (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) (b (z + 16 * j + 10))) := fun h => h.weaken fun h H H' =>
          have no : RawBlock.NotHead κ (b (z + 16 * j + 1)) (.app f a) := (fst H).2.1 c0
          ⟨.app (RawBlock.free_of_head no (h (H' h0))) (fst H).1 (A.sub hb q1 (A.part hb 4 3) q3 g2 (ea ▸ h2) H).1, fun _ => no, fun h => absurd c0 h⟩
        refine fin (.ite (fun c => ?_) fun c => .skip fun h => ?_)
        · have eh : Is m l (x + 11) (idxE (L .nd (&(x + 10)))) (idxOf (rd m .nd (b (z + 16 * j + 7)))) :=
            ⟨fun l' L' => by simp only [idxE, Exp.eval, L' (x + 10) (by omega), A.hd]; rfl⟩
          refine (hf eh).weaken fun h1 h c' us e => ?_
          rw [e] at h
          cases (hI.terms _ _ h).node with
          | const _ h2 _ => exact h1 _ h2
        · refine fun c' us e => absurd ?_ c
          rw [e] at h
          show rd m .nd (l (x + 10)) / 2 ^ 58 = 50
          rw [A.hd]
          cases (hI.terms _ _ h).node with
          | const h _ _ => exact h
      · have c0 : b (z + 16 * j + 10) ≠ 0 := fun h => c0 (q10.trans h)
        have g2 : _ = _ := g2
        have g3 : _ < 2 ^ 32 := g3
        rw [q3, A.part hb 4 3] at g2
        have ed : (&(x + 2) ⊞ at_ (&(x + 7)) 1).eval m l = np + nF + b (z + 16 * j + 1) := by
          show (l (x + 2) + _) % 2 ^ 64 = _
          rw [E.h2, q1]; have := E.small; omega
        rw [ed] at g3
        have keep : ∀ {v y : Nat}, y < x + 11 → set l (x + 11) v y = l y := fun {v y} h => by simp [set, show y ≠ x + 11 by omega]
        have o1 := b32 (o + 1)
        refine fun n => wp_onlyE N hI h2 (c := 2 ^ 16 + b (o + 1)) (d := np + nF + b (z + 16 * j + 1)) (k := np + nF) (r := r) ?_ ?_ ?_ ?_ (Nat.le_add_right _ _) g3
          (by have := E.r32; have := E.small; omega) ?_ fun v h => ⟨rfl, .set (Nat.le_refl _), fun H _ => ?_⟩
        · intro v
          have := (A.on (l' := set l (x + 11) v) (.set (Nat.le_refl _))).nd
          simp only [argE, Exp.eval, this]; rfl
        · intro v
          have := (A.on (l' := set l (x + 11) v) (.set (Nat.le_refl _))).cell hb 1
          show (set l (x + 11) v (x + 2) + _) % 2 ^ 64 = _
          rw [this, keep (by omega), E.h2]; have := E.small; omega
        · intro v; exact (keep (by omega)).trans E.h2
        · intro v; exact (keep (by omega)).trans E.h1
        · intro v
          have h4 := (keep (v := v) (show x + 4 < x + 11 by omega)).trans E.h4
          show (2 ^ 16 + rd m .bs ((set l (x + 11) v (x + 4) + 1) % 2 ^ 64)) % 2 ^ 64 = _
          rw [h4, rd_mod, hb]; omega
        · have hd : RawBlock.Heads κ (b (z + 16 * j + 1)) (.app f a) (b (z + 16 * j + 2)) (b (z + 16 * j + 3)) := by
            rw [g2]
            refine .arg ((fst H).2.2 c0) fun i g s hr hk => ?_
            obtain ⟨k1, k2⟩ := E.conts i g s hk
            have h1 := h (np + (nF - 1 - i)) (by omega) (by rw [hb, E.codes _ (by omega)]; omega)
            exact h1 (by rwa [show np + nF + b (z + 16 * j + 1) - 1 - (np + (nF - 1 - i)) = b (z + 16 * j + 1) + i by omega])
          exact ⟨.nest hd, fun h => absurd h c0, fun _ => hd⟩
    | _ => omega
  · have c1 : ¬ rd m .nd t < 2 ^ 62 := A.nd ▸ c1
    have c2 : rd m .nd t < 3 * 2 ^ 62 := A.nd ▸ c2
    have g10 : _ = 0 := g10
    rw [q10] at g10
    rw [g10]
    intro H _
    cases node with
    | lam _ h2 => exact ⟨.lam (A.sub hb q1 q2 (A.part hb 4 3) g1 (ef ▸ CmpHost.dom N hI.tabs (.inl hu)) H).1 (A.sub hb q1' (A.part hb 4 3) q3 g2 (ea ▸ h2) H).1, nofun, fun h => absurd rfl h⟩
    | pi _ h2 => exact ⟨.pi (A.sub hb q1 q2 (A.part hb 4 3) g1 (ef ▸ CmpHost.dom N hI.tabs (.inr hu)) H).1 (A.sub hb q1' (A.part hb 4 3) q3 g2 (ea ▸ h2) H).1, nofun, fun h => absurd rfl h⟩
    | _ => omega
  · have c3 : rd m .nd t / 2 ^ 58 = 48 := A.nd ▸ c3
    cases node with
    | bvar _ =>
      unfold entVarP
      refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .need' fun ⟨g1, g2⟩ => .let_ (Nat.le_refl _) fun l2 L2 e2 => .need fun ⟨g10, g3, g4, g5, g6⟩ _ _ => ?_
      have A1 := A.on L1
      have A2 := A1.on (L2.mono (by omega))
      have ei1 : (idxE (&(x + 9))).eval m l1 = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, A1.nd]; rfl
      have c1 := A1.cell hb 1
      have i32 : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
      have g1 : ¬ _ < _ := g1
      have g2 : l1 (x + 11) < l1 (x + 3) := g2
      have h3 := (L1 (x + 3) (by omega)).trans E.h3
      rw [ei1, c1] at g1
      have e1 : l1 (x + 11) = idxOf (rd m .nd t) - b (z + 16 * j + 1) := by
        rw [e1]; show (_ + 2 ^ 64 - _) % 2 ^ 64 = _
        rw [ei, q1]; omega
      rw [e1, h3] at g2
      have n32 := E.small
      have e2 : l2 (x + 12) = nF - 1 - (idxOf (rd m .nd t) - b (z + 16 * j + 1)) := by
        rw [e2]; show ((l1 (x + 3) + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - l1 (x + 11)) % 2 ^ 64 = _
        rw [e1, h3]; omega
      have k4 := A2.cell hb 4; have k2 := A2.cell hb 2; have k3 := A2.cell hb 3
      have h4 : l2 (x + 4) = o := (L2 _ (by omega)).trans ((L1 _ (by omega)).trans E.h4)
      have h5 : l2 (x + 5) = ni := (L2 _ (by omega)).trans ((L1 _ (by omega)).trans E.h5)
      have g3 : ¬ l2 (x + 5) < _ := g3
      rw [k4, h5] at g3
      have g4 : ¬ l2 (x + 12) < rd m .bs ((l2 (x + 4) + _) % 2 ^ 64) := g4
      have g5 : l2 (x + 12) < rd m .bs (((l2 (x + 4) + _) % 2 ^ 64 + 1) % 2 ^ 64) := g5
      rw [k4, h4, e2, rd_mod, hb] at g4
      rw [k4, h4, e2, rd_mod, hb, bmod_add hb] at g5
      obtain ⟨i, hi⟩ : ∃ i, idxOf (rd m .nd t) = b (z + 16 * j + 1) + i := ⟨_, (Nat.add_sub_of_le (Nat.not_lt.mp g1)).symm⟩
      rw [hi, Nat.add_sub_cancel_left] at g2 g4 g5
      obtain ⟨s, hs⟩ := E.class_ i g2 _ (Nat.not_lt.mp g3) (Nat.not_lt.mp g4) g5
      rw [hi]
      have g32 := b32 (z + 16 * j + 2)
      have g10 : _ = _ := g10
      rw [A2.cell hb 10, k4] at g10
      rw [g10]
      have own : ∀ {n}, b (z + 16 * j + 4) = 0 → RawBlock.Scans find κ (b (z + 16 * j + 1)) (.bvar (b (z + 16 * j + 1) + i)) n n ∧
          RawBlock.Flagged κ (b (z + 16 * j + 1)) (.bvar (b (z + 16 * j + 1) + i)) n n (b (z + 16 * j + 4)) := fun hg => by
        rw [hg] at hs ⊢
        refine ⟨.own hs, fun _ i' g' s' e hk => ?_, fun h => absurd rfl h⟩
        injection e with e
        rw [show i' = i by omega, hs] at hk
        cases hk
      rcases g6 with ⟨g6, g7⟩ | ⟨g6, g7⟩
      · have g6 : ¬ _ < _ := g6
        have g7 : _ = _ := g7
        rw [k2, k4] at g6
        rw [k3, k2] at g7
        rw [g7]
        cases hg : b (z + 16 * j + 4) with
        | zero => rw [← hg]; exact own hg
        | succ g => rw [hg] at hs g6; exact ⟨.nest (.old hs (by omega)), nofun, fun _ => .old hs (by omega)⟩
      · have g6 : _ = (_ + 1) % 2 ^ 64 := g6
        have g7 : _ = _ := g7
        rw [k2, k4] at g6
        rw [k3, k4] at g7
        have g6 : b (z + 16 * j + 4) = b (z + 16 * j + 2) + 1 := by omega
        rw [g7, g6]
        exact ⟨.nest (.new (g6 ▸ hs)), nofun, fun _ => .new (g6 ▸ hs)⟩
    | _ => omega
  · have c4 : rd m .nd t / 2 ^ 58 = 51 := A.nd ▸ c4
    cases node with
    | letE _ hv hb' =>
      have hA := CmpHost.letE N hI.tabs hu
      refine .need' fun g10 => .cellOf (Nat.le_refl _) (by decide) A.tm A.nd fun l5 L5 e5 => .cellOf (Nat.le_refl _) (by decide) (A.on L5).tm (A.on L5).nd fun l6 L6 e6 => ?_
      have A6 := (A.on L5).on (L6.mono (by omega))
      refine .cellOf (Nat.le_refl _) (by decide) A6.tm A6.nd fun l7 L7 e7 => .need fun ⟨p1, p2, p3⟩ H _ => ?_
      have A7 := A6.on (L7.mono (by omega))
      have f1 : l7 (x + 11) = part m t 0 := (L7 _ (by omega)).trans ((L6 _ (by omega)).trans e5)
      have f2 : l7 (x + 12) = part m t 1 := (L7 _ (by omega)).trans e6
      have f3 : l7 (x + 13) = part m t 2 := e7
      have q1'' : (at_ (&(x + 7)) 1 ⊞ #1).eval m l7 = b (z + 16 * j + 1) + 1 := by
        show (_ + 1) % 2 ^ 64 = _
        rw [A7.cell hb]; omega
      have g10 : _ = 0 := g10
      rw [q10] at g10
      rw [g10]
      exact ⟨.letE (A7.sub hb (A7.cell hb 1) (A7.cell hb 2) (A7.part hb 4 3) p1 (show G.term (l7 (x + 11)) = _ from f1 ▸ hA) H).1
        (A7.sub hb (A7.cell hb 1) (A7.part hb 4 3) (A7.part hb 5 3) p2 (show G.term (l7 (x + 12)) = _ from f2 ▸ hv) H).1
        (A7.sub hb q1'' (A7.part hb 5 3) (A7.cell hb 3) p3 (show G.term (l7 (x + 13)) = _ from f3 ▸ hb') H).1, nofun, fun h => absurd rfl h⟩
    | _ => omega
  · have c5 : rd m .nd t / 2 ^ 58 = 52 := A.nd ▸ c5
    cases node with
    | proj _ _ _ hd' =>
      refine .cellOf (Nat.le_refl _) (by decide) A.tm A.nd fun l5 L5 e5 => .need fun p1 H _ => ?_
      have A5 := A.on L5
      have g10 : _ = 0 := g10
      rw [q10] at g10
      rw [g10]
      exact ⟨.proj (A5.sub hb (A5.cell hb 1) (A5.cell hb 2) (A5.cell hb 3) p1 (show G.term (l5 (x + 11)) = _ from (show l5 (x + 11) = pcell m t 2 from e5) ▸ hd') H).1,
        nofun, fun h => absurd rfl h⟩
    | _ => omega

include N hI hb in
theorem scanP_ok {r np nF o ni n : Nat} (E : ScanEnv m b κ l x z r np nF o ni) {e : Exp} (he : Val m (x + 6) l e n) (hn : n < 2 ^ 32)
    (ha : ∀ {t tt}, G.term t = some tt → tt.atoms = ∅)
    (hf : ∀ {l' : Loc} {y a : Nat} {e : Exp}, Is m l' y e a → Shows P m y (noTypeP y e) l' (∀ c, G.name a = some c → find c = none)) :
    Shows P m (x + 6) (scanP x e) l (EntBefore find κ G.term b z n) := by
  refine Shows.weaken (F := ∀ j < n, EntStep find κ G.term b z j) ?_ before_of_ents
  refine .all (Nat.le_refl _) he (by omega) fun j hj l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 =>
    .let_ (Nat.le_refl _) fun l3 L3 e3 => .need' fun ⟨g1, g2, g3⟩ => .let_ (Nat.le_refl _) fun l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => ?_
  have L : Below (x + 6) l l5 := L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans ((L4.mono (by omega)).trans (L5.mono (by omega)))))
  have z32 := E.z32
  have e2 : l2 (x + 7) = z + 16 * j := by
    rw [e2]; show (l1 x + l1 (x + 6) * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 = _
    rw [e1, L1 x (by omega), E.h0]; omega
  have e3 : l3 (x + 8) = b (z + 16 * j) := by rw [e3]; show rd m .bs (l2 (x + 7)) = _; rw [e2, hb]
  have e3' : l3 (x + 7) = z + 16 * j := (L3 _ (by omega)).trans e2
  have e4 : l4 (x + 9) = rd m .nd (b (z + 16 * j)) := by rw [e4]; show rd m .nd (l3 (x + 8)) = _; rw [e3]
  have e4' : l4 (x + 7) = z + 16 * j := (L4 _ (by omega)).trans e3'
  have e5 : l5 (x + 10) = b (z + 16 * j + 7) := by rw [e5]; ev [at_, e4']; rw [hb]
  obtain ⟨tt, hu⟩ := CmpHost.used N hI.tabs g1 (keptE_ok g2) g3
  replace hu : G.term (b (z + 16 * j)) = some tt := e3 ▸ hu
  have A : AtEnt m b l5 x z j (b (z + 16 * j)) := ⟨(L _ (by omega)).trans E.h0,
    (L5 _ (by omega)).trans ((L4 _ (by omega)).trans ((L3 _ (by omega)).trans ((L2 _ (by omega)).trans e1))), (L5 _ (by omega)).trans e4',
    (L5 _ (by omega)).trans ((L4 _ (by omega)).trans e3), (L5 _ (by omega)).trans e4, e5⟩
  have E5 : ∀ {l'}, Below (x + 6) l5 l' → ScanEnv m b κ l' x z r np nF o ni := fun L' => { E with
    h0 := ((L.trans L') _ (by omega)).trans E.h0, h1 := ((L.trans L') _ (by omega)).trans E.h1, h2 := ((L.trans L') _ (by omega)).trans E.h2
    h3 := ((L.trans L') _ (by omega)).trans E.h3, h4 := ((L.trans L') _ (by omega)).trans E.h4, h5 := ((L.trans L') _ (by omega)).trans E.h5 }
  refine .lower (k := x + 11) (.seq (entHeadP_ok (find := find) (κ := κ) hI hb A hu) fun l6 L6 h1 => ?_) (by omega)
  exact (entP_ok N hI hb (E5 (L6.mono (by omega))) (A.on L6) hu (ha hu) hf).weaken fun h2 => ⟨tt, hu, fun H => ⟨(h2 H (h1 H)).1, h1 H, (h2 H (h1 H)).2⟩⟩

end

end R.Blk

end Soulgem
