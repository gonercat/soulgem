module

public import Soulgem.Checker.Blocks.FlatScan
public import Soulgem.Checker.Blocks.FlatLev
public import Soulgem.Checker.File.CellNode

@[expose] public section

namespace Soulgem

namespace RawLevel

theorem hasParam_moves {l : RawLevel} (h : l.hasParam = true) : ∃ a, l.subst ([a]) ([.zero]) ≠ l := by
  induction l with
  | zero => cases h
  | param a => exact ⟨a, by simp [subst]⟩
  | succ a ih =>
    obtain ⟨c, h⟩ := ih h
    exact ⟨c, fun e => h (by injection e)⟩
  | max a c h1 h2 | imax a c h1 h2 =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨c, h⟩ := h1 h
      exact ⟨c, fun e => h (by injection e)⟩
    · obtain ⟨c, h⟩ := h2 h
      exact ⟨c, fun e => h (by injection e)⟩

theorem put_plain {ps : List Name} {ls : List RawLevel} {l : RawLevel} (h : ∀ a, l.subst ([a]) ([.zero]) = l) : l.put ps ls = l := by
  unfold put
  rw [ite_eq_right fun h' => ?_]
  obtain ⟨a, h'⟩ := hasParam_moves h'.1
  exact h' (h a)

end RawLevel

theorem Tree.putL_plain {ps : List Name} {ls : List RawLevel} {t : Tree} (h : ∀ a, t.instL ([a]) ([.zero]) = t) : t.putL ps ls = t := by
  induction t with
  | sort l => exact congrArg Tree.sort (RawLevel.put_plain fun a => by have := h a; injection this)
  | const c us =>
    refine congrArg (Tree.const c) ((List.map_congr_left fun l hl => RawLevel.put_plain fun a => ?_).trans (List.map_id _))
    have h : us.map (·.subst ([a]) ([.zero])) = us := by have := h a; injection this
    exact List.map_inj_left.mp (h.trans (List.map_id _).symm) l hl
  | app f a h1 h2 | lam f a h1 h2 | pi f a h1 h2 =>
    simp only [putL, h1 fun a => by have := h a; injection this, h2 fun a => by have := h a; injection this]
  | letE A v t h1 h2 h3 =>
    simp only [putL, h1 fun a => by have := h a; injection this, h2 fun a => by have := h a; injection this, h3 fun a => by have := h a; injection this]
  | proj S i e h1 => simp only [putL, h1 fun a => by have := h a; injection this]
  | _ => rfl

def Tree.move (r : Option Name) (ps : List Name) (ls : List RawLevel) (t : Tree) : Tree := ((r.map fun r => t.unmark r).getD t).putL ps ls

namespace R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {x : Nat} {b : Nat → Nat} {z j : Nat}
  {r : Option Name} {ps : List Name} {ls : List RawLevel} {nm : Nat → Name}

class LevHost (nm : Nat → Name) (B : Judge Φ) [Tabs B] : Prop where
  inj : Function.Injective nm
  name : ∀ {m G a c}, Tabs.holds B m G → G.name a = some c → c = nm a
  sort : ∀ {m G t u}, Tabs.holds B m G → G.term t = some u → rd m .nd t / 2 ^ 58 = 49 → u = .sort ((Levels.flev m (idxOf (rd m .nd t))).raw nm)
  text : ∀ {m G a n}, Tabs.holds B m G → G.leaf 3 a n = some (textTree m a n)
  list : ∀ {m G p us}, Tabs.holds B m G → G.list p = some us → us = (List.range (rd m .dw p)).map fun j => (Levels.flev m (rd m .dw (p + (j + 1)))).raw nm

abbrev rowAt (z j : Nat) : Nat := z + 8 * j

def Moves (r : Option Name) (ps : List Name) (ls : List RawLevel) (t u : Tree) : Prop := u = t.move r ps ls ∧ ∀ s, r = some s → t.FreeFns s

def MapStep (T : Nat → Option Tree) (b : Nat → Nat) (z : Nat) (R : Tree → Tree → Prop) (j : Nat) : Prop :=
  ∃ t t', T (b (rowAt z j)) = some t ∧ T (b (rowAt z j + 1)) = some t' ∧ ((∀ i < j, ∀ t t', T (b (rowAt z i)) = some t → T (b (rowAt z i + 1)) = some t' → R t t') → R t t')

def MapOk (T : Nat → Option Tree) (b : Nat → Nat) (z : Nat) (R : Tree → Tree → Prop) (n : Nat) : Prop :=
  ∀ i < n, ∀ t t', T (b (rowAt z i)) = some t → T (b (rowAt z i + 1)) = some t' → R t t'

theorem map_of_steps {T : Nat → Option Tree} {R : Tree → Tree → Prop} {n : Nat} (H : ∀ j < n, MapStep T b z R j) : MapOk T b z R n := by
  intro j hj
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro t t' h h'
    obtain ⟨u, u', h1, h2, h3⟩ := H j hj
    cases h.symm.trans h1; cases h'.symm.trans h2
    exact h3 fun i hi => ih i hi (by omega)

def usedC (e : Exp) : Cnd := e ≺ #(2 ^ 31) ⋏ keptE e ⋏ .not (L .nd e ≐ #0)

theorem usedC_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {e : Exp} {t : Nat} (he : e.eval m l = t) (h : (usedC e).holds m l) : ∃ u, G.term t = some u := by
  subst he
  obtain ⟨g1, g2, g3⟩ := h
  exact CmpHost.used N hI.tabs g1 (keptE_ok g2) g3

/-! Locals from `x`: 0 table, 1 image of each entry, 2 table of level numbers, 3 its length, 4 name number of the marks
or 0, 5 row, 6 its cells, 7 8 its terms, 9 10 their nodes. -/

def pairC (x i : Nat) (t t' : Exp) : Cnd :=
  let p := &x ⊞ .shl 3 (at_ (&(x + 6)) i)
  (at_ (&(x + 6)) i ≺ &(x + 5) ⋏ L .bs p ≐ t ⋏ at_ p 1 ≐ t') ⋎ (&(x + 4) ≐ #0 ⋏ t ≐ t' ⋏ L .mk t ≺ #(2 ^ 31))

def levC (x : Nat) (j j' v v' : Exp) : Cnd :=
  let p := &(x + 2) ⊞ .shl 2 j; let p' := &(x + 2) ⊞ .shl 2 j'
  j ≺ &(x + 3) ⋏ j' ≺ &(x + 3) ⋏ L .bs p ≐ v ⋏ L .bs p' ≐ v' ⋏ L .bs (&(x + 1) ⊞ at_ p 1) ≐ at_ p' 1

def headP (x : Nat) : Stmt := when (.not (&(x + 4) ≐ #0) ⋏ &(x + 9) ≺ #(2 ^ 62)) (x + 11 ≔ fnE (&(x + 9)) ;; x + 12 ≔ L .nd (&(x + 11)) ;;
  when (.shr 58 (&(x + 12)) ≐ #52) (cellOf .jt .jw (&(x + 11)) (&(x + 12)) 0 (x + 13) ;; need (.not (&(x + 13) ≐ &(x + 4)))))

def mapP (x : Nat) (n : Exp) : Stmt :=
  let w := &(x + 9); let w' := &(x + 10); let e := &(x + 6)
  let o : Exp := .low 27 w; let o' : Exp := .low 27 w'
  forP (x + 5) n (x + 6 ≔ &x ⊞ .shl 3 (&(x + 5)) ;; x + 7 ≔ L .bs e ;; x + 8 ≔ at_ e 1 ;; need (usedC (&(x + 7)) ⋏ usedC (&(x + 8))) ;;
    x + 9 ≔ L .nd (&(x + 7)) ;; x + 10 ≔ L .nd (&(x + 8)) ;;
    .ite (w ≺ #(3 * 2 ^ 62)) (need (.shr 62 w ≐ .shr 62 w' ⋏ pairC x 2 (fnE w) (fnE w') ⋏ pairC x 3 (argE w) (argE w')) ;; headP x) (
    .ite (.shr 58 w ≐ #49) (need (.shr 58 w' ≐ #49 ⋏ levC x (at_ e 2) (at_ e 3) (idxE w) (idxE w'))) (
    .ite (.shr 58 w ≐ #50) (need (.shr 58 w' ≐ #50 ⋏ idxE w ≐ idxE w' ⋏ L .dw o ≐ L .dw o') ;;
      forP (x + 11) (L .dw o) (x + 12 ≔ at_ e 2 ⊞ .shl 1 (&(x + 11)) ;;
        need (levC x (L .bs (&(x + 12))) (at_ (&(x + 12)) 1) (L .dw (o ⊞ (&(x + 11) ⊞ #1))) (L .dw (o' ⊞ (&(x + 11) ⊞ #1)))))) (
    .ite (.shr 58 w ≐ #51) (need (.shr 58 w' ≐ #51) ;;
      cellOf .lt .wt (&(x + 7)) w 0 (x + 11) ;; cellOf .lt .wt (&(x + 7)) w 1 (x + 12) ;; cellOf .lt .wt (&(x + 7)) w 2 (x + 13) ;;
      cellOf .lt .wt (&(x + 8)) w' 0 (x + 14) ;; cellOf .lt .wt (&(x + 8)) w' 1 (x + 15) ;; cellOf .lt .wt (&(x + 8)) w' 2 (x + 16) ;;
      need (pairC x 2 (&(x + 11)) (&(x + 14)) ⋏ pairC x 3 (&(x + 12)) (&(x + 15)) ⋏ pairC x 4 (&(x + 13)) (&(x + 16)))) (
    .ite (.shr 58 w ≐ #52) (cellOf .jt .jw (&(x + 7)) w 0 (x + 11) ;; cellOf .jt .jw (&(x + 7)) w 2 (x + 12) ;;
      .ite (.not (&(x + 4) ≐ #0) ⋏ &(x + 11) ≐ &(x + 4)) (need (pairC x 2 (&(x + 12)) (&(x + 8))))
        (cellOf .jt .jw (&(x + 7)) w 1 (x + 13) ;; need (.shr 58 w' ≐ #52) ;; cellOf .jt .jw (&(x + 8)) w' 0 (x + 14) ;; cellOf .jt .jw (&(x + 8)) w' 1 (x + 15) ;;
          cellOf .jt .jw (&(x + 8)) w' 2 (x + 16) ;; need (&(x + 11) ≐ &(x + 14) ⋏ &(x + 13) ≐ &(x + 15) ⋏ pairC x 2 (&(x + 12)) (&(x + 16)))))
      (need (w ≐ w')))))))

theorem move_app (f a : Tree) : (Tree.app f a).move r ps ls = .app (f.move r ps ls) (a.move r ps ls) := by cases r <;> rfl
theorem move_lam (f a : Tree) : (Tree.lam f a).move r ps ls = .lam (f.move r ps ls) (a.move r ps ls) := by cases r <;> rfl
theorem move_pi (f a : Tree) : (Tree.pi f a).move r ps ls = .pi (f.move r ps ls) (a.move r ps ls) := by cases r <;> rfl
theorem move_letE (f a t : Tree) : (Tree.letE f a t).move r ps ls = .letE (f.move r ps ls) (a.move r ps ls) (t.move r ps ls) := by cases r <;> rfl
theorem move_sort (u : RawLevel) : (Tree.sort u).move r ps ls = .sort (u.put ps ls) := by cases r <;> rfl
theorem move_const (c : Name) (us : List RawLevel) : (Tree.const c us).move r ps ls = .const c (us.map (·.put ps ls)) := by cases r <;> rfl
theorem move_mark (r : Name) (i : Nat) (e : Tree) : (Tree.proj r i e).move (some r) ps ls = e.move (some r) ps ls := by simp [Tree.move, Tree.unmark]
theorem move_proj {S : Name} (i : Nat) (e : Tree) (h : r ≠ some S) : (Tree.proj S i e).move r ps ls = .proj S i (e.move r ps ls) := by
  cases r with
  | none => rfl
  | some r => simp only [Tree.move, Option.map_some, Option.getD_some, Tree.unmark]; rw [ite_eq_right fun e => h (congrArg some e.symm)]; rfl

theorem leaf_same {t t' : Nat} {u u' : Tree} (h : NodeOk m G t u) (h' : NodeOk m G t' u') (e : rd m .nd t = rd m .nd t')
    (h1 : ¬ rd m .nd t < 3 * 2 ^ 62) (h2 : rd m .nd t / 2 ^ 58 ≠ 49) (h3 : rd m .nd t / 2 ^ 58 ≠ 50) (h4 : rd m .nd t / 2 ^ 58 ≠ 51) (h5 : rd m .nd t / 2 ^ 58 ≠ 52) :
    u' = u ∧ u.move r ps ls = u ∧ ∀ s, u.FreeFns s := by
  have mv : ∀ {i}, (Tree.bvar i).move r ps ls = .bvar i := by cases r <;> intro <;> rfl
  have ml : ∀ {i}, (Tree.lit i).move r ps ls = .lit i := by cases r <;> intro <;> rfl
  cases h <;> cases h' <;> first | (exfalso; omega) | skip
  · exact ⟨by rw [e], mv, fun _ => trivial⟩
  · exact ⟨by rw [e], ml, fun _ => trivial⟩
  · next _ a _ _ c => rw [e] at a; exact ⟨(Option.some.inj (a.symm.trans c)).symm, ml, fun _ => trivial⟩
  · next _ a _ _ c => rw [e] at a; exact ⟨(Option.some.inj (a.symm.trans c)).symm, ml, fun _ => trivial⟩

def LevMap (nm : Nat → Name) (m : Mem) (b : Nat → Nat) (p q n : Nat) (ps : List Name) (ls : List RawLevel) : Prop :=
  ∀ i < n, ∀ j < n, b (p + b (q + 4 * i + 1)) = b (q + 4 * j + 1) → (Levels.flev m (b (q + 4 * j))).raw nm = ((Levels.flev m (b (q + 4 * i))).raw nm).put ps ls

structure MapEnv (nm : Nat → Name) (m : Mem) (b : Nat → Nat) (r : Option Name) (l : Loc) (x z p q n : Nat) : Prop where
  h0 : l x = z
  h1 : l (x + 1) = p
  h2 : l (x + 2) = q
  h3 : l (x + 3) = n
  mark : l (x + 4) = 0 ∧ r = none ∨ l (x + 4) ≠ 0 ∧ r = some (nm (l (x + 4)))
  z32 : z < 2 ^ 32
  p32 : p < 2 ^ 32
  q32 : q < 2 ^ 32
  n32 : n < 2 ^ 32

structure AtRow (m : Mem) (l : Loc) (x z j t t' : Nat) : Prop where
  ix : l (x + 5) = j
  ad : l (x + 6) = z + 8 * j
  tm : l (x + 7) = t
  tm' : l (x + 8) = t'
  nd : l (x + 9) = rd m .nd t
  nd' : l (x + 10) = rd m .nd t'

section
variable {t t' p q n : Nat} {tt tt' : Tree} (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)

omit [Tabs B] in
theorem AtRow.on (A : AtRow m l x z j t t') (L : Below (x + 11) l l') : AtRow m l' x z j t t' :=
  ⟨(L _ (by omega)).trans A.ix, (L _ (by omega)).trans A.ad, (L _ (by omega)).trans A.tm, (L _ (by omega)).trans A.tm', (L _ (by omega)).trans A.nd, (L _ (by omega)).trans A.nd'⟩

omit [Tabs B] in
theorem MapEnv.on (E : MapEnv nm m b r l x z p q n) (L : Below (x + 5) l l') : MapEnv nm m b r l' x z p q n := { E with
  h0 := (L _ (by omega)).trans E.h0, h1 := (L _ (by omega)).trans E.h1, h2 := (L _ (by omega)).trans E.h2, h3 := (L _ (by omega)).trans E.h3
  mark := by rw [L _ (by omega)]; exact E.mark }

include hb in
omit [Tabs B] in
theorem AtRow.cell (A : AtRow m l x z j t t') (i : Nat) : (at_ (&(x + 6)) i).eval m l = b (z + 8 * j + i) := by
  ev [Blk.at_, A.ad]; rw [hb]

include hI hb in
theorem pairC_ok (E : MapEnv nm m b r l x z p q n) (A : AtRow m l x z j t t') {i a a' : Nat} {ea ea' : Exp} {u u' : Tree} (h1 : ea.eval m l = a) (h2 : ea'.eval m l = a')
    (hu : G.term a = some u) (hu' : G.term a' = some u') (h : (pairC x i ea ea').holds m l) (H : MapOk G.term b z (Moves r ps ls) j) : Moves r ps ls u u' := by
  rcases h with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · have hc := A.cell hb i
    have g1 : _ < _ := g1
    rw [hc, show (&(x + 5) : Exp).eval m l = j from A.ix] at g1
    simp only [Cnd.holds, h1, h2] at g2 g3
    have b32 : b (z + 8 * j + i) < 2 ^ 32 := hb (z + 8 * j + i) ▸ rd_lt m .bs _
    have z32 := E.z32
    simp only [Blk.at_, Exp.eval] at hc g2 g3
    simp only [hc, E.h0, hb] at g2 g3
    rw [show b (z + 8 * j + i) * 2 ^ 3 % 2 ^ 64 = 8 * b (z + 8 * j + i) by omega, Nat.mod_eq_of_lt (by omega)] at g2 g3
    rw [Nat.mod_eq_of_lt (by omega)] at g3
    exact H _ g1 u u' (by rw [← hu, ← g2]) (by rw [← hu', ← g3])
  · have g1 : l (x + 4) = 0 := g1
    have hr : r = none := E.mark.elim (·.2) fun h => absurd g1 h.1
    simp only [Cnd.holds, h1, h2] at g2
    subst g2
    cases hu.symm.trans hu'
    have g3 : rd m .mk (ea.eval m l) < 2 ^ 31 := g3
    rw [h1] at g3
    subst hr
    exact ⟨(Tree.putL_plain fun _ => (hI.terms _ _ hu).plain g3 _ _).symm, fun _ h => by cases h⟩

include hb in
omit [Tabs B] in
theorem levC_ok (E : MapEnv nm m b r l x z p q n) (V : LevMap nm m b p q n ps ls) {i i' v v' : Nat} {ei ei' ev ev' : Exp} (h1 : ei.eval m l = i) (h2 : ei'.eval m l = i') (h3 : ev.eval m l = v)
    (h4 : ev'.eval m l = v') (h : (levC x ei ei' ev ev').holds m l) : (Levels.flev m v').raw nm = ((Levels.flev m v).raw nm).put ps ls := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  have g1 : _ < _ := g1
  have g2 : _ < _ := g2
  rw [h1, show (&(x + 3) : Exp).eval m l = n from E.h3] at g1
  rw [h2, show (&(x + 3) : Exp).eval m l = n from E.h3] at g2
  have n32 := E.n32; have q32 := E.q32; have p32 := E.p32
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  simp only [Cnd.holds, Blk.at_, Exp.eval, h1, h2, h3, h4, E.h1, E.h2, hb] at g3 g4 g5
  rw [show (q + i * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = q + 4 * i by omega] at g3 g5
  rw [show (q + i' * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = q + 4 * i' by omega] at g4 g5
  rw [Nat.mod_eq_of_lt (show q + 4 * i + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show q + 4 * i' + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show p + b (q + 4 * i + 1) < 2 ^ 64 by have := b32 (q + 4 * i + 1); omega)] at g5
  have := V i g1 i' g2 g5
  rwa [g3, g4] at this

include hI in
theorem headP_ok (N : Naming) [CmpHost N B] [LH : LevHost nm B] (E : MapEnv nm m b r l x z p q n) (A : AtRow m l x z j t t') : Shows P m (x + 11) (headP x) l
    (∀ s f, r = some s → rd m .nd t < 2 ^ 62 → G.term (fnOf (rd m .nd t)) = some f → f.isMark s = false) := by
  refine (Shows.when (F := ∀ s f, r = some s → rd m .nd t < 2 ^ 62 → G.term (fnOf (rd m .nd t)) = some f → f.isMark s = false) fun _ => ?_).weaken
    fun h s f hr ht hf => h ⟨fun e => ?_, show l (x + 9) < _ from A.nd ▸ ht⟩ s f hr ht hf
  rotate_left
  · rcases E.mark with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [hr] at h'; cases h'
    · exact h' e
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => ?_
  have e1 : l1 (x + 11) = fnOf (rd m .nd t) := e1.trans (by simp only [fnE, Exp.eval, A.nd]; rfl)
  have e2 : l2 (x + 12) = rd m .nd (fnOf (rd m .nd t)) := by rw [e2]; show rd m .nd (l1 (x + 11)) = _; rw [e1]
  have e1 := (L2 (x + 11) (by omega)).trans e1
  have K : Below (x + 11) l l2 := L1.trans (L2.mono (by omega))
  refine .lower (k := x + 13) ((Shows.when (F := ∀ s f, r = some s → rd m .nd t < 2 ^ 62 → G.term (fnOf (rd m .nd t)) = some f → f.isMark s = false) fun c =>
    .cellOf (Nat.le_refl _) (by decide) (show (&(x + 11) : Exp).eval m l2 = _ from e1) (show (&(x + 12) : Exp).eval m l2 = _ from e2) fun l3 L3 e3 => .need fun g s f hr _ hf => ?_).weaken fun h s f hr ht hf => ?_) (by omega)
  · have c : l2 (x + 12) / 2 ^ 58 = 52 := c
    rw [e2] at c
    cases f with
    | proj S i e =>
      cases (hI.terms _ _ hf).node with
      | proj _ hS _ _ =>
        refine decide_eq_false fun h => g ?_
        rw [LH.name hI.tabs hS] at h
        have hs := (E.mark.resolve_left fun h => by rw [hr] at h; cases h.2).2
        have := LH.inj (h.trans (Option.some.inj (hr.symm.trans hs)))
        show l3 (x + 13) = l3 (x + 4)
        rw [L3 (x + 4) (by omega), K (x + 4) (by omega), ← this]
        exact e3
    | _ => rfl
  · by_cases c : rd m .nd (fnOf (rd m .nd t)) / 2 ^ 58 = 52
    · exact h (show l2 (x + 12) / 2 ^ 58 = 52 from e2 ▸ c) s f hr ht hf
    · cases f with
      | proj S i e =>
        cases (hI.terms _ _ hf).node with
        | proj h1 _ _ _ => exact absurd h1 (by omega)
      | _ => rfl

theorem mapP_ok (N : Naming) [CmpHost N B] [LH : LevHost nm B] {k : Nat} (E : MapEnv nm m b r l x z p q n) {e : Exp} (he : Val m (x + 5) l e k) (hk : k < 2 ^ 32)
    (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) : Shows P m (x + 5) (mapP x e) l (LevMap nm m b p q n ps ls → MapOk G.term b z (Moves r ps ls) k) := by
  refine Shows.weaken (F := ∀ j < k, LevMap nm m b p q n ps ls → MapStep G.term b z (Moves r ps ls) j) ?_ fun h V => map_of_steps fun j hj => h j hj V
  refine .all (Nat.le_refl _) he (by omega) fun j hj l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 =>
    .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => .need' fun ⟨g1, g2⟩ => .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => ?_
  have L : Below (x + 5) l l6 := L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans ((L4.mono (by omega)).trans ((L5.mono (by omega)).trans (L6.mono (by omega))))))
  have z32 := E.z32
  have e2 : l2 (x + 6) = z + 8 * j := by
    rw [e2]; show (l1 x + l1 (x + 5) * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 = _
    rw [e1, L1 x (by omega), E.h0]; omega
  have e3 : l3 (x + 7) = b (z + 8 * j) := by rw [e3]; show rd m .bs (l2 (x + 6)) = _; rw [e2, hb]
  have e3' : l3 (x + 6) = z + 8 * j := (L3 _ (by omega)).trans e2
  have e4 : l4 (x + 8) = b (z + 8 * j + 1) := by rw [e4]; ev [Blk.at_, e3']; rw [hb]
  have e4' : l4 (x + 7) = b (z + 8 * j) := (L4 _ (by omega)).trans e3
  obtain ⟨u, hu⟩ := usedC_ok N hI (show (&(x + 7) : Exp).eval m l4 = _ from e4') g1
  obtain ⟨u', hu'⟩ := usedC_ok N hI (show (&(x + 8) : Exp).eval m l4 = _ from e4) g2
  have e5 : l5 (x + 9) = rd m .nd (b (z + 8 * j)) := by rw [e5]; show rd m .nd (l4 (x + 7)) = _; rw [e4']
  have e6 : l6 (x + 10) = rd m .nd (b (z + 8 * j + 1)) := by rw [e6]; show rd m .nd (l5 (x + 8)) = _; rw [L5 _ (by omega), e4]
  have A : AtRow m l6 x z j (b (z + 8 * j)) (b (z + 8 * j + 1)) := ⟨(L6 _ (by omega)).trans ((L5 _ (by omega)).trans ((L4 _ (by omega)).trans ((L3 _ (by omega)).trans ((L2 _ (by omega)).trans e1)))),
    (L6 _ (by omega)).trans ((L5 _ (by omega)).trans ((L4 _ (by omega)).trans e3')), (L6 _ (by omega)).trans ((L5 _ (by omega)).trans e4'),
    (L6 _ (by omega)).trans ((L5 _ (by omega)).trans e4), (L6 _ (by omega)).trans e5, e6⟩
  refine .lower (k := x + 11) (Shows.weaken (F := LevMap nm m b p q n ps ls → MapOk G.term b z (Moves r ps ls) j → Moves r ps ls u u') ?_ fun h V => ⟨u, u', hu, hu', h V⟩) (by omega)
  replace E := E.on L
  clear L1 L2 L3 L4 L5 L6 e1 e2 e3 e3' e4 e4' e5 e6 g1 g2 L
  generalize b (z + 8 * j) = t at *
  generalize b (z + 8 * j + 1) = t' at *
  have node := (hI.terms _ _ hu).node
  have node' := (hI.terms _ _ hu').node
  have ew : (&(x + 9) : Exp).eval m l6 = rd m .nd t := A.nd
  have ew' : (&(x + 10) : Exp).eval m l6 = rd m .nd t' := A.nd'
  have ef : (fnE (&(x + 9))).eval m l6 = fnOf (rd m .nd t) := by simp only [fnE, Exp.eval, A.nd]; rfl
  have ea : (argE (&(x + 9))).eval m l6 = argOf (rd m .nd t) := by simp only [argE, Exp.eval, A.nd]; rfl
  have ei : (idxE (&(x + 9))).eval m l6 = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, A.nd]; rfl
  have ef' : (fnE (&(x + 10))).eval m l6 = fnOf (rd m .nd t') := by simp only [fnE, Exp.eval, A.nd']; rfl
  have ea' : (argE (&(x + 10))).eval m l6 = argOf (rd m .nd t') := by simp only [argE, Exp.eval, A.nd']; rfl
  have ei' : (idxE (&(x + 10))).eval m l6 = idxOf (rd m .nd t') := by simp only [idxE, Exp.eval, A.nd']; rfl
  refine .ite (fun c1 => .need' fun ⟨g1, g2, g3⟩ => (headP_ok hI N E A).weaken fun hm V H => ?_) fun c1 => .ite (fun c2 => .need fun ⟨g1, g2⟩ V _ => ?_) fun c2 => .ite (fun c3 => .need' fun ⟨g1, g2, g3⟩ => ?_) fun c3 =>
    .ite (fun c4 => .need' fun g1 => ?_) fun c4 => .ite (fun c5 => ?_) fun c5 => .need fun g1 _ _ => ?_
  · have c1 : rd m .nd t < 3 * 2 ^ 62 := A.nd ▸ c1
    have g1 : rd m .nd t / 2 ^ 62 = rd m .nd t' / 2 ^ 62 := by have g1 : l6 (x + 9) / 2 ^ 62 = l6 (x + 10) / 2 ^ 62 := g1; rwa [A.nd, A.nd'] at g1
    cases node with
    | app _ h1 h2 => cases node' with
      | app _ h1' h2' =>
        have p1 := pairC_ok hI hb E A ef ef' h1 h1' g2 H; have p2 := pairC_ok hI hb E A ea ea' h2 h2' g3 H
        exact ⟨by rw [move_app, p1.1, p2.1], fun s hs => ⟨hm s _ hs (by omega) h1, p1.2 s hs, p2.2 s hs⟩⟩
      | _ => omega
    | lam _ h2 => cases node' with
      | lam _ h2' =>
        have p1 := pairC_ok hI hb E A ef ef' (CmpHost.dom N hI.tabs (.inl hu)) (CmpHost.dom N hI.tabs (.inl hu')) g2 H; have p2 := pairC_ok hI hb E A ea ea' h2 h2' g3 H
        exact ⟨by rw [move_lam, p1.1, p2.1], fun s hs => ⟨p1.2 s hs, p2.2 s hs⟩⟩
      | _ => omega
    | pi _ h2 => cases node' with
      | pi _ h2' =>
        have p1 := pairC_ok hI hb E A ef ef' (CmpHost.dom N hI.tabs (.inr hu)) (CmpHost.dom N hI.tabs (.inr hu')) g2 H; have p2 := pairC_ok hI hb E A ea ea' h2 h2' g3 H
        exact ⟨by rw [move_pi, p1.1, p2.1], fun s hs => ⟨p1.2 s hs, p2.2 s hs⟩⟩
      | _ => omega
    | _ => omega
  · have c2 : rd m .nd t / 2 ^ 58 = 49 := A.nd ▸ c2
    have g1 : rd m .nd t' / 2 ^ 58 = 49 := A.nd' ▸ g1
    exact ⟨by rw [LH.sort hI.tabs hu c2, LH.sort hI.tabs hu' g1, move_sort, levC_ok hb E V rfl rfl ei ei' g2], fun _ _ => by rw [LH.sort hI.tabs hu c2]; trivial⟩
  · have c3 : rd m .nd t / 2 ^ 58 = 50 := A.nd ▸ c3
    have g1 : rd m .nd t' / 2 ^ 58 = 50 := A.nd' ▸ g1
    have g2 : idxOf (rd m .nd t) = idxOf (rd m .nd t') := ei.symm.trans (g2.trans ei')
    have g3 : rd m .dw (rd m .nd t % 2 ^ 27) = rd m .dw (rd m .nd t' % 2 ^ 27) := by
      have g3 : rd m .dw (l6 (x + 9) % 2 ^ 27) = rd m .dw (l6 (x + 10) % 2 ^ 27) := g3
      rwa [A.nd, A.nd'] at g3
    cases node with
    | const _ h1 h2 => cases node' with
      | const _ h1' h2' =>
        have o32 : rd m .dw (rd m .nd t % 2 ^ 27) < 2 ^ 32 := rd_lt m .dw _
        refine Shows.weaken (F := ∀ i < rd m .dw (rd m .nd t % 2 ^ 27), LevMap nm m b p q n ps ls → (Levels.flev m (rd m .dw (rd m .nd t' % 2 ^ 27 + (i + 1)))).raw nm =
          ((Levels.flev m (rd m .dw (rd m .nd t % 2 ^ 27 + (i + 1)))).raw nm).put ps ls) ?_ fun F V _ => ?_
        · refine .all (Nat.le_refl _) (fun l' L' => ?_) (by omega) fun i hi l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 => .need fun g V => ?_
          · show rd m .dw (l' (x + 9) % 2 ^ 27) = _
            rw [L' _ (by omega), A.nd]
          · have L9 := L7.trans (L8.mono (by omega))
            have A' := A.on L9
            have i1 : l8 (x + 11) = i := (L8 _ (by omega)).trans e7
            refine levC_ok hb (E.on (L9.mono (by omega))) V rfl rfl ?_ ?_ g
            · show rd m .dw ((l8 (x + 9) % 2 ^ 27 + (l8 (x + 11) + 1) % 2 ^ 64) % 2 ^ 64) = _
              rw [A'.nd, i1]; congr 1; omega
            · show rd m .dw ((l8 (x + 10) % 2 ^ 27 + (l8 (x + 11) + 1) % 2 ^ 64) % 2 ^ 64) = _
              rw [A'.nd', i1]; congr 1; omega
        · refine ⟨?_, fun _ _ => trivial⟩
          rw [move_const, LH.list hI.tabs h2, LH.list hI.tabs h2', ← g3, List.map_map]
          rw [g2] at h1
          rw [Option.some.inj (h1.symm.trans h1')]
          exact congrArg _ (List.map_congr_left fun i hi => F i (List.mem_range.mp hi) V)
      | _ => omega
    | _ => omega
  · have c4 : rd m .nd t / 2 ^ 58 = 51 := A.nd ▸ c4
    have g1 : rd m .nd t' / 2 ^ 58 = 51 := A.nd' ▸ g1
    cases node with
    | letE _ hv hd => cases node' with
      | letE _ hv' hd' =>
        refine .cellOf (Nat.le_refl _) (by decide) A.tm A.nd fun l1 L1 e1 => .cellOf (Nat.le_refl _) (by decide) (A.on L1).tm (A.on L1).nd fun l2 L2 e2 => ?_
        have M2 := L1.trans (L2.mono (by omega))
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M2).tm (A.on M2).nd fun l3 L3 e3 => ?_
        have M3 := M2.trans (L3.mono (by omega))
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M3).tm' (A.on M3).nd' fun l4 L4 e4 => ?_
        have M4 := M3.trans (L4.mono (by omega))
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M4).tm' (A.on M4).nd' fun l5 L5 e5 => ?_
        have M5 := M4.trans (L5.mono (by omega))
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M5).tm' (A.on M5).nd' fun l7 L7 e7 => .need fun ⟨p1, p2, p3⟩ _ H => ?_
        have M7 := M5.trans (L7.mono (by omega))
        have f1 : l7 (x + 11) = part m t 0 := by rw [L7 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega)]; exact e1
        have f2 : l7 (x + 12) = part m t 1 := by rw [L7 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega)]; exact e2
        have f3 : l7 (x + 13) = part m t 2 := by rw [L7 _ (by omega), L5 _ (by omega), L4 _ (by omega)]; exact e3
        have f4 : l7 (x + 14) = part m t' 0 := by rw [L7 _ (by omega), L5 _ (by omega)]; exact e4
        have f5 : l7 (x + 15) = part m t' 1 := by rw [L7 _ (by omega)]; exact e5
        have E7 := E.on (M7.mono (by omega))
        have q1 := pairC_ok hI hb E7 (A.on M7) (show (&(x + 11) : Exp).eval m l7 = _ from f1) (show (&(x + 14) : Exp).eval m l7 = _ from f4) (CmpHost.letE N hI.tabs hu) (CmpHost.letE N hI.tabs hu') p1 H
        have q2 := pairC_ok hI hb E7 (A.on M7) (show (&(x + 12) : Exp).eval m l7 = _ from f2) (show (&(x + 15) : Exp).eval m l7 = _ from f5) hv hv' p2 H
        have q3 := pairC_ok hI hb E7 (A.on M7) (show (&(x + 13) : Exp).eval m l7 = _ from f3) (show (&(x + 16) : Exp).eval m l7 = _ from e7) hd hd' p3 H
        exact ⟨by rw [move_letE, q1.1, q2.1, q3.1], fun s hs => ⟨q1.2 s hs, q2.2 s hs, q3.2 s hs⟩⟩
      | _ => omega
    | _ => omega
  · have c5 : rd m .nd t / 2 ^ 58 = 52 := A.nd ▸ c5
    cases node with
    | proj _ hS hi hd =>
      refine .cellOf (Nat.le_refl _) (by decide) A.tm A.nd fun l1 L1 e1 => .cellOf (Nat.le_refl _) (by decide) (A.on L1).tm (A.on L1).nd fun l2 L2 e2 => ?_
      have M2 := L1.trans (L2.mono (by omega))
      have E2 := E.on (M2.mono (by omega))
      have f1 : l2 (x + 11) = pcell m t 0 := (L2 _ (by omega)).trans e1
      have f2 : l2 (x + 12) = pcell m t 2 := e2
      refine .lower (k := x + 13) (.ite (fun ⟨c, c'⟩ => .need fun p1 _ H => ?_) fun c => ?_) (by omega)
      · have c : l2 (x + 4) ≠ 0 := c
        have c' : l2 (x + 11) = l2 (x + 4) := c'
        have hr := (E2.mark.resolve_left fun h => c h.1).2
        rw [← c', f1, ← LH.name hI.tabs hS] at hr
        have := pairC_ok hI hb E2 (A.on M2) (show (&(x + 12) : Exp).eval m l2 = _ from f2) (show (&(x + 8) : Exp).eval m l2 = _ from (A.on M2).tm') hd hu' p1 H
        exact ⟨by rw [this.1, hr, move_mark], this.2⟩
      · refine .cellOf (Nat.le_refl _) (by decide) (A.on M2).tm (A.on M2).nd fun l3 L3 e3 => .need' fun g1 => ?_
        have M3 := M2.trans (L3.mono (by omega))
        have g1 : rd m .nd t' / 2 ^ 58 = 52 := (A.on M3).nd' ▸ g1
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M3).tm' (A.on M3).nd' fun l4 L4 e4 => ?_
        have M4 := M3.trans (L4.mono (by omega))
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M4).tm' (A.on M4).nd' fun l5 L5 e5 => ?_
        have M5 := M4.trans (L5.mono (by omega))
        refine .cellOf (Nat.le_refl _) (by decide) (A.on M5).tm' (A.on M5).nd' fun l7 L7 e7 => .need fun ⟨p1, p2, p3⟩ _ H => ?_
        have M7 := M5.trans (L7.mono (by omega))
        have h1 : l7 (x + 11) = pcell m t 0 := by rw [L7 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega)]; exact f1
        have h2 : l7 (x + 12) = pcell m t 2 := by rw [L7 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega)]; exact f2
        have h3 : l7 (x + 13) = pcell m t 1 := by rw [L7 _ (by omega), L5 _ (by omega), L4 _ (by omega)]; exact e3
        have h4 : l7 (x + 14) = pcell m t' 0 := by rw [L7 _ (by omega), L5 _ (by omega)]; exact e4
        have h5 : l7 (x + 15) = pcell m t' 1 := by rw [L7 _ (by omega)]; exact e5
        have p1 : pcell m t 0 = pcell m t' 0 := h1.symm.trans (Eq.trans p1 h4)
        have p2 : pcell m t 1 = pcell m t' 1 := h3.symm.trans (Eq.trans p2 h5)
        cases node' with
        | proj _ hS' hi' hd' =>
          have q3 := pairC_ok hI hb (E.on (M7.mono (by omega))) (A.on M7) (show (&(x + 12) : Exp).eval m l7 = _ from h2) (show (&(x + 16) : Exp).eval m l7 = _ from e7) hd hd' p3 H
          refine ⟨?_, q3.2⟩
          rw [move_proj _ _ fun hr => ?_, q3.1]
          · rw [p1] at hS
            rw [Option.some.inj (hS.symm.trans hS'), ← hi, ← hi', p2]
          · rcases E2.mark with ⟨-, h⟩ | ⟨h, h'⟩
            · rw [h] at hr; cases hr
            · refine c ⟨h, ?_⟩
              rw [h', LH.name hI.tabs hS] at hr
              exact f1.trans (LH.inj (Option.some.inj hr)).symm
        | _ => omega
    | _ => omega
  · have g1 : rd m .nd t = rd m .nd t' := A.nd ▸ A.nd' ▸ g1
    have k {i : Nat} (c : ¬ (Cnd.eq (.shr 58 (&(x + 9))) #i).holds m l6) : rd m .nd t / 2 ^ 58 ≠ i := A.nd ▸ c
    obtain ⟨h1, h2, h3⟩ := leaf_same (r := r) (ps := ps) (ls := ls) node node' g1 (A.nd ▸ c1) (k c2) (k c3) (k c4) (k c5)
    exact ⟨h1.trans h2.symm, fun s _ => h3 s⟩

end

end R.Blk

end Soulgem
