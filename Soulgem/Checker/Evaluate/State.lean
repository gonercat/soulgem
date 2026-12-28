module

public import Soulgem.Checker.Evaluate.Val
public import Soulgem.Checker.Evaluate.Evaluator

/-! A scope number stands for the values of the variables from one on, so a memo found under it is about the present
frame. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

def idxOf (w : Nat) : Nat := w / 2 ^ 27 % 2 ^ 31
def fnOf (w : Nat) : Nat := w / 2 ^ 31 % 2 ^ 31
def argOf (w : Nat) : Nat := w % 2 ^ 31

def pushN (v : Nat) (E : Nat → Nat) : Nat → Nat
  | 0 => v
  | j + 1 => E j

def opv (op x y : Nat) : Nat :=
  if op = 0 then x + y else if op = 1 then x - y else if op = 2 then x &&& y else if op = 3 then x ||| y else x ^^^ y

def opval (op x y w : Nat) : Nat := if op = 5 then x * y + w else if op = 10 then x >>> y else opv op x y

/-- From here on the argument cells are places for digits, 2^17 cells each, which are overwritten. -/
scoped notation "TOP" => (15 * 2 ^ 28 : Nat)
def placeOf (s : Nat) : Nat := TOP + s * 2 ^ 17
def ownerOf (s : Nat) : Nat := TOP + 2 ^ 27 + s

section
variable (m : Mem) (G : Ghost)

def part (t i : Nat) : Nat := rd m (if t < 2 ^ 30 then .lt else .wt) (idxOf (rd m .nd t) * 3 + i)

def pcell (t i : Nat) : Nat := rd m (if t < 2 ^ 30 then .jt else .jw) (idxOf (rd m .nd t) * 3 + i)

structure IsNum (v k : Nat) : Prop where
  is : Is m v
  kind : kind m v = 2
  leaf : G.leaf 2 (rd m .va v) (rd m .vb v) = some (.lit (.nat k))

inductive NodeOk (t : Nat) : Tree → Prop
  | app {f a} : rd m .nd t < 2 ^ 62 → G.term (fnOf (rd m .nd t)) = some f →
      G.term (argOf (rd m .nd t)) = some a → NodeOk t (.app f a)
  | lam {A b} : rd m .nd t / 2 ^ 62 = 1 → G.term (argOf (rd m .nd t)) = some b →
      G.term (fnOf (rd m .nd t)) = some A → NodeOk t (.lam A b)
  | pi {A b} : rd m .nd t / 2 ^ 62 = 2 → G.term (argOf (rd m .nd t)) = some b →
      G.term (fnOf (rd m .nd t)) = some A → NodeOk t (.pi A b)
  | bvar : rd m .nd t / 2 ^ 58 = 48 → NodeOk t (.bvar (idxOf (rd m .nd t)))
  | const {c us} : rd m .nd t / 2 ^ 58 = 50 → G.name (idxOf (rd m .nd t)) = some c →
      G.list (rd m .nd t % 2 ^ 27) = some us → NodeOk t (.const c us)
  | letE {A v b} : rd m .nd t / 2 ^ 58 = 51 → G.term (part m t 1) = some v →
      G.term (part m t 2) = some b → G.term (part m t 0) = some A → NodeOk t (.letE A v b)
  | sort {l} : rd m .nd t / 2 ^ 58 = 49 → NodeOk t (.sort l)
  | proj {S i e} : rd m .nd t / 2 ^ 58 = 52 → G.name (pcell m t 0) = some S → pcell m t 1 = i →
      G.term (pcell m t 2) = some e → NodeOk t (.proj S i e)
  | nat : rd m .nd t / 2 ^ 58 = 53 → NodeOk t (.lit (.nat (if rd m .nd t % 2 ^ 27 = 0 then idxOf (rd m .nd t) else
      digits (fun i => rd m .ld (idxOf (rd m .nd t) + i)) (rd m .nd t % 2 ^ 27))))
  | str {s} : rd m .nd t / 2 ^ 58 = 54 → G.leaf 3 (idxOf (rd m .nd t)) (rd m .nd t % 2 ^ 27) = some (.lit (.str s)) →
      NodeOk t (.lit (.str s))
  | bytes {b} : rd m .nd t / 2 ^ 58 = 55 →
      G.leaf 4 (idxOf (rd m .nd t)) (rd m .nd t % 2 ^ 27) = some (.lit (.bytes b)) → NodeOk t (.lit (.bytes b))

structure TermOk (t : Nat) (tt : Tree) : Prop where
  id : t < 2 ^ 31
  node : NodeOk m G t tt
  mask : (rd m .mk t).testBit 30 = false → ∀ i, tt.reads i ↔ i < 30 ∧ (rd m .mk t).testBit i
  /-- a wide mask only bounds the variables from above -/
  wide : (rd m .mk t).testBit 30 = true → ∀ i, tt.reads i → i < rng m t ∧ (i < 14 → (rd m .mk t).testBit i)
  plain : rd m .mk t < 2 ^ 31 → ∀ ps us, tt.instL ps us = tt

def MemoOk (B : Judge Φ) (t : Nat) (tt : Tree) (E : Nat → Nat) (I v : Nat) : Prop :=
  (∀ i, tt.reads i → Is m (E (i - lowest tt))) ∧
    Ok (B := B) m G (Cl m G tt (fun i => E (i - lowest tt)) I) v

def setLen (t : Nat) : Nat := rng m t / 64 + 1

def SetWord (p : Nat → Prop) (j r : Nat) : Prop := r < 2 ^ 64 ∧ ∀ i < 64, r.testBit i ↔ p (64 * j + i)

def chunks (t : Nat) : Nat := rng m t / 512 + 1

/-- Chunk `c` of the numbers with `p` is the 8 words at `q`, all in cells with `S`; `0` is the place of an empty chunk. -/
def ChunkAt (S p : Nat → Prop) (c q : Nat) : Prop :=
  q = 0 ∧ (∀ i, i / 512 = c → ¬ p i) ∨ q ≠ 0 ∧ ∀ k < 8, S (q + k) ∧ SetWord p (8 * c + k) (rd m .xw (q + k))

def SetAt (t : Nat) (tt : Tree) (a e : Nat) : Prop :=
  a + chunks m t ≤ e ∧ ∀ c < chunks m t, ChunkAt m (· < e) tt.reads c (rd m .xw (a + c))

def SetsOk : Prop := (∀ i, rd m .xk i ≤ ser m) ∧ ∀ i < setRows, rd m .xk i = epoch m → rd m .xk setRows = epoch m ∧
  ∀ tt, G.term (rd m .xt i) = some tt → SetAt m (rd m .xt i) tt (rd m .xs i) (rd m .xs setRows)

def span (t : Nat) : Nat := if (rd m .mk t).testBit 30 then 32 + rng m t else 32

def CoreOk (v : Nat) : Prop := kind m v = 6 ∨ kind m v = 7 → epoch m < rd m .vm v →
  ∀ i < span m (rd m .va v), ∃ E, G.hist (rd m .vm v + i) = some (E, rd m .vb v) ∧
    ∀ t, G.term (rd m .va v) = some t → ∀ j, t.reads (i + j) → E j = cap m t v (i + j)

def ScopeOk (i : Nat) : Prop := rd m .sp i ≤ ser m ∧ ∀ E I, G.hist (rd m .sp i) = some (E, I) →
  G.hist (rd m .ss i) = some (pushN (rd m .sv i) E, I)

def KeptOk (B : Judge Φ) (i : Nat) : Prop := ∀ tt E I, G.term (rd m .ft i) = some tt →
  G.hist (rd m .fk i) = some (E, I) → MemoOk m G B (rd m .ft i) tt E I (rd m .fv i)

def num (a n : Nat) : Nat := if n = 0 then a else digits (fun i => rd m .av (a + i)) n

def Recipe (a k : Nat) : Prop := a + 5 ≤ nav m ∧ ∃ x y w, IsNum m G (rd m .av (a + 1)) x ∧ IsNum m G (rd m .av (a + 2)) y ∧
  IsNum m G (rd m .av (a + 3)) w ∧ k = opval (rd m .av a) x y w

inductive NumLeaf (a n : Nat) (t : Tree) : Prop
  | own : n < 2 ^ 31 → t = .lit (.nat (num m a n)) → (n ≠ 0 → a + n ≤ nav m) → NumLeaf a n t
  | made {k} : 2 ^ 31 ≤ n → t = .lit (.nat k) → Recipe m G a k → NumLeaf a n t

def DigsAt (v : Nat) : Prop := kind m v = 2 → ∀ n k, rd m .vb v = 2 ^ 31 + n →
  G.leaf 2 (rd m .va v) (rd m .vb v) = some (.lit (.nat k)) →
  rd m .vm v = 0 ∨ rd m .vm v + n ≤ nav m ∧ digits (fun i => rd m .av (rd m .vm v + i)) n = k ∨
  ∃ s < 1024, rd m .vm v = placeOf s ∧ n ≤ 2 ^ 17 ∧
    (rd m .av (ownerOf s) = v → digits (fun i => rd m .av (rd m .vm v + i)) n = k)

structure Core (B : Judge Φ) : Prop where
  lits : (∀ c, G.name (rd m .gl 6) = some c → c = `Nat.zero) ∧
    (∀ c, G.name (rd m .gl 7) = some c → c = `Nat.succ) ∧ ∀ a c us, G.con a 0 = some (c, us) → us = []
  nums : ∀ a n t, G.leaf 2 a n = some t → NumLeaf m G a n t
  digs : ∀ v, Is m v → DigsAt m G v
  vals : Vals m G
  zero : kind m 0 = 0
  blank : 1 < nv m ∧ kind m 1 = 12 ∧ cnt m 1 = 0
  terms : ∀ t tt, G.term t = some tt → TermOk m G t tt
  hist : ∀ k x, G.hist k = some x → 0 < k ∧ k ≤ ser m ∧ (G.inst x.2).isSome
  ser : ser m < 2 ^ 32
  epoch : ∃ E, G.hist (epoch m) = some (E, 1)
  scopes : ∀ i, ScopeOk m G i
  cores : ∀ v, Is m v → CoreOk m G v
  kept : ∀ i, rd m .fk i ≤ R.ser m ∧ KeptOk m G B i
  sets : SetsOk m G
  con : ∀ a l c us, G.con a l = some (c, us) → G.name a = some c
  cons : ∀ a l c us b d, G.con a l = some (c, us) → G.name b = some d → G.con b l = some (d, us)
  proofs : ∀ a c, G.name a = some c → rd m .pr (rd m .ci a) ≠ 0 → ∀ j, marked m a j →
    ∀ (w : World B) vs us, w.Good ((Tree.const c vs).apps us) → ∀ h : j < us.length, w.IsProof us[j]
  nav : nav m ≤ TOP
  nv : nv m ≤ rd m .gl 5 * 7 / 8 ∧ rd m .gl 5 < 2 ^ 31
  vsp : vsp m ≤ 2 ^ 31

def Ghost.fresh (G : Ghost) (k : Nat) : Ghost := { G with
  hist := fun j => if j = k then some (fun _ => 0, 1) else none
  leaf := fun c i j => if c = 2 ∧ j ≠ 0 then none else G.leaf c i j }

structure Drop (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop where
  ghost : G' = G.fresh (ser m')
  next : ser m < ser m'
  start : epoch m' = ser m'
  two : nv m' = 2
  empty : vsp m' = 0
  same : ∀ c, c ≠ .sl → c ≠ .gl → ∀ i, rd m' c i = rd m c i
  owed : rd m' .gl 8 = 0
  slots : rd m' .gl 5 = rd m .gl 5 ∨ rd m' .gl 5 = 2 ^ 16 - 1
  gl : ∀ i, 6 ≤ i → i < 2 ^ 32 → i ≠ 8 → rd m' .gl i = rd m .gl i

def mine : List Col := [.vh, .va, .vb, .vc, .vm, .m2, .m3, .m4, .av, .sl, .sp, .sv, .ss, .ft, .fk, .fv,
  .xt, .xk, .xs, .xw, .cx, .st, .gl, .dg, .pr] ++ scratch

def Quiet (m m' : Mem) : Prop := (∀ c, c ∉ mine → ∀ i, rd m' c i = rd m c i) ∧
  (∀ i, 8 ≤ i → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) ∧
  ∀ c ∈ [Col.m2, .m3, .m4], ∀ v, Is m' v → Is m v ∧ rd m' c v = rd m c v ∨ rd m' c v = 0

def Ghost.Same (G G' : Ghost) : Prop :=
  G'.name = G.name ∧ G'.con = G.con ∧ G'.inst = G.inst ∧ G'.list = G.list ∧ G'.leaf 1 = G.leaf 1

def Later (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop :=
  R.ser m ≤ R.ser m' ∧ ∀ k x, G'.hist k = some x → G.hist k = some x ∨ R.ser m < k

class Tabs (B : Judge Φ) where
  holds : Mem → Ghost → Prop
  keep : ∀ {m m' G G'}, Core m G B → Core m' G' B → Grow m G m' G' → epoch m' = epoch m → G.Same G' →
    Quiet m m' → Later m G m' G' → holds m G → holds m' G'
  drop : ∀ {m m' G G'}, Core m G B → Core m' G' B → Drop m G m' G' → holds m G → holds m' G'

variable [Tabs B]

structure Inv (B : Judge Φ) [Tabs B] : Prop extends Core m G B where
  tabs : Tabs.holds B m G

def Kept (m m' : Mem) (F sp : Nat) : Prop :=
  F < border → border ≤ sp → ∀ i, border ≤ i → i < sp → rd m' .cx i = rd m .cx i

def Tops (m m' : Mem) : Prop := ∀ i, TOP ≤ i → i < 2 ^ 32 → rd m' .av i = rd m .av i

structure Step (B : Judge Φ) [Tabs B] (m' : Mem) (G' : Ghost) (F : Nat) : Prop where
  inv : Inv m' G' B
  grow : Grow m G m' G'
  cx : ∀ i < F, rd m' .cx i = rd m .cx i
  st : ∀ i < vsp m, rd m' .st i = rd m .st i
  vsp : vsp m' = vsp m
  epoch : epoch m' = epoch m

end

variable {m m' m'' : Mem} {G G' G'' : Ghost} {F F' : Nat} [Tabs B]

theorem Step.refl (h : Inv m G B) (F : Nat) : Step m G B m G F :=
  ⟨h, .refl m G, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem Step.trans (h : Step m G B m' G' F) (h' : Step m' G' B m'' G'' F') (hF : F ≤ F') :
    Step m G B m'' G'' F where
  inv := h'.inv
  grow := h.grow.trans h'.grow
  cx i hi := (h'.cx i (Nat.lt_of_lt_of_le hi hF)).trans (h.cx i hi)
  st i hi := (h'.st i (by rwa [h.vsp])).trans (h.st i hi)
  vsp := h'.vsp.trans h.vsp
  epoch := h'.epoch.trans h.epoch

theorem Step.mono (h : Step m G B m' G' F) (hF : F' ≤ F) : Step m G B m' G' F' :=
  { h with cx := fun i hi => h.cx i (Nat.lt_of_lt_of_le hi hF) }

theorem Core.is_lt (h : Core m G B) {v : Nat} (hv : Is m v) : v < 2 ^ 31 := by
  have := h.nv; have := hv.2; omega

theorem Cl.fwd (K : Grow m G m' G') (W : Vals m G) {t : Tree} {E : Nat → Nat} {I : Nat}
    (h : ∀ i, t.reads i → Is m (E i)) {w : Named B} {s} (hs : Cl m G t E I w s) :
    Cl m' G' t E I w s := by
  obtain ⟨ps, us, ρ, h1, h2, h3, h4⟩ := hs
  exact ⟨ps, us, ρ, K.ghost.inst h1, h2, fun i hi => (h3 i hi).fwd K W (h i hi), h4⟩

theorem Grow.span (K : Grow m G m' G') (t : Nat) : span m' t = span m t := by
  unfold R.span rng; rw [K.fixed .mk (by simp)]

theorem MemoOk.grow (K : Grow m G m' G') (W : Vals m G) {t tt E I v} (hI : (G.inst I).isSome)
    (h : MemoOk m G B t tt E I v) : MemoOk m' G' B t tt E I v := by
  exact ⟨fun i hi => K.is (h.1 i hi), h.2.fwd K W fun w s hs => hs.back K W hI h.1⟩

theorem TermOk.grow (K : Grow m G m' G') {t tt} (h : TermOk m G t tt) : TermOk m' G' t tt where
  id := h.id
  mask := by rw [K.fixed .mk (by simp)]; exact h.mask
  wide := by unfold rng; rw [K.fixed .mk (by simp)]; exact h.wide
  plain := by rw [K.fixed .mk (by simp)]; exact h.plain
  node := by
    have e := K.fixed .nd (by simp) t
    have p : ∀ i, part m' t i = part m t i := fun i => by
      unfold part; rw [e]; split <;> exact K.fixed _ (by simp) _
    cases h.node with
    | app h1 h2 h3 => exact .app (e ▸ h1) (by rw [e, K.ghost.term]; exact h2) (by rw [e, K.ghost.term]; exact h3)
    | lam h1 h2 h3 =>
      exact .lam (e ▸ h1) (by rw [e, K.ghost.term]; exact h2) (by rw [e, K.ghost.term]; exact h3)
    | pi h1 h2 h3 =>
      exact .pi (e ▸ h1) (by rw [e, K.ghost.term]; exact h2) (by rw [e, K.ghost.term]; exact h3)
    | bvar h1 => exact e ▸ .bvar (e ▸ h1)
    | const h1 h2 h3 => exact .const (e ▸ h1) (e ▸ K.ghost.name h2) (e ▸ K.ghost.list h3)
    | letE h1 h2 h3 h4 =>
      exact .letE (e ▸ h1) (by rw [p, K.ghost.term]; exact h2) (by rw [p, K.ghost.term]; exact h3)
        (by rw [p, K.ghost.term]; exact h4)
    | sort h1 => exact .sort (e ▸ h1)
    | proj h1 h2 h3 h4 =>
      have p : ∀ i, pcell m' t i = pcell m t i := fun i => by
        unfold pcell; rw [e]; split <;> exact K.fixed _ (by simp) _
      exact .proj (e ▸ h1) (by rw [p]; exact K.ghost.name h2) ((p 1).trans h3) (by rw [p, K.ghost.term]; exact h4)
    | nat h1 =>
      have := NodeOk.nat (G := G') (e ▸ h1)
      simpa only [e, K.fixed .ld (by simp)] using this
    | str h1 h2 => exact .str (e ▸ h1) (by rw [e]; exact K.ghost.leaf h2)
    | bytes h1 h2 => exact .bytes (e ▸ h1) (by rw [e]; exact K.ghost.leaf h2)

theorem num_congr {a n : Nat} (h : n ≠ 0 → ∀ i < n, rd m' .av (a + i) = rd m .av (a + i)) :
    num m' a n = num m a n := by
  unfold num; split
  · rfl
  · next h0 => exact digits_congr (h h0)

theorem IsNum.grow (K : Grow m G m' G') {v k : Nat} (h : IsNum m G v k) : IsNum m' G' v k :=
  ⟨K.is h.is, (K.kind h.is).trans h.kind, by rw [K.va h.is, K.vb h.is]; exact K.ghost.leaf h.leaf⟩

theorem NumLeaf.grow (K : Grow m G m' G') {a n : Nat} {t : Tree} (h : NumLeaf m G a n t) : NumLeaf m' G' a n t := by
  cases h with
  | own h1 h2 h3 =>
    exact .own h1 (by rw [h2, num_congr fun h0 i hi => K.arg (by have := h3 h0; omega)]) fun h0 => Nat.le_trans (h3 h0) K.nav
  | made h1 h2 h3 =>
    obtain ⟨h4, x, y, w, hx, hy, hw, e⟩ := h3
    refine .made h1 h2 ⟨Nat.le_trans h4 K.nav, x, y, w, ?_, ?_, ?_, ?_⟩ <;> rw [K.arg (by omega)]
    · exact hx.grow K
    · exact hy.grow K
    · exact hw.grow K
    · exact e

theorem DigsAt.keep {v : Nat} (h : DigsAt m G v) (hv : Is m v) (K : Grow m G m' G')
    (hl : ∀ k, G'.leaf 2 (rd m .va v) (rd m .vb v) = some (.lit (.nat k)) →
      G.leaf 2 (rd m .va v) (rd m .vb v) = some (.lit (.nat k)))
    (e : rd m' .vm v = rd m .vm v) (hp : ∀ i, TOP ≤ i → i < 2 ^ 32 → rd m' .av i = rd m .av i) : DigsAt m' G' v := by
  intro h2 n k hn hk
  rw [K.kind hv] at h2; rw [K.vb hv] at hn hk; rw [K.va hv] at hk
  rw [e]
  refine (h h2 n k hn (hl k hk)).imp id fun h => h.imp (fun ⟨a, b⟩ => ⟨Nat.le_trans a K.nav, ?_⟩)
    fun ⟨s, a, b, c, d⟩ => ⟨s, a, b, c, fun o => ?_⟩
  · rw [← b]; exact digits_congr fun i hi => K.arg (by omega)
  · unfold ownerOf at o d; unfold placeOf at b
    rw [hp _ (by omega) (by omega)] at o
    rw [← d o]; exact digits_congr fun i hi => hp _ (by omega) (by omega)

theorem SetsOk.keep (h : SetsOk m G) (hq : ∀ c ∈ [Col.xt, .xk, .xs, .xw, .mk], ∀ i, rd m' c i = rd m c i)
    (ht : G'.term = G.term) (hs : R.ser m ≤ R.ser m') (he : R.epoch m' = R.epoch m) : SetsOk m' G' := by
  have l : ∀ t, chunks m' t = chunks m t := fun t => by unfold chunks rng; rw [hq .mk (by simp)]
  obtain ⟨h1, h2⟩ := h
  unfold SetsOk SetAt ChunkAt
  simp only [hq .xt (by simp), hq .xk (by simp), hq .xs (by simp), hq .xw (by simp), l, ht, he]
  exact ⟨fun i => Nat.le_trans (h1 i) hs, h2⟩

theorem Core.step' (h : Core m G B) (K : Grow m G m' G') (hG : G.Same G')
    (hl : ∀ a n t, G'.leaf 2 a n = some t →
      G.leaf 2 a n = some t ∨ NumLeaf m' G' a n t) (hd : ∀ v, Is m' v → DigsAt m' G' v)
    (hpr : ∀ a c, G'.name a = some c → rd m' .pr (rd m' .ci a) ≠ 0 → ∀ j, marked m' a j → ∀ (w : World B) vs us,
      w.Good ((Tree.const c vs).apps us) → ∀ h : j < us.length, w.IsProof us[j]) (h0 : rd m' .vh 0 = rd m .vh 0)
    (hv : ∀ v, Is m' v → Is m v ∨ ValOk m' G' v)
    (hh : ∀ k x, G'.hist k = some x →
      G.hist k = some x ∨ R.ser m < k ∧ k ≤ R.ser m' ∧ (G'.inst x.2).isSome)
    (hs : R.ser m ≤ R.ser m' ∧ R.ser m' < 2 ^ 32) (he : R.epoch m' = R.epoch m)
    (hg : ∀ i, 6 ≤ i → i < 8 → rd m' .gl i = rd m .gl i)
    (hsc : ∀ i, (∀ c ∈ [Col.sp, .sv, .ss], rd m' c i = rd m c i) ∨ ScopeOk m' G' i)
    (hco : ∀ v, Is m' v → Is m v ∧ rd m' .vm v = rd m .vm v ∨ CoreOk m' G' v)
    (hf : ∀ i, (∀ c ∈ [Col.ft, .fk, .fv], rd m' c i = rd m c i) ∨
      rd m' .fk i ≤ R.ser m' ∧ KeptOk m' G' B i)
    (hx : (∀ c ∈ [Col.xt, .xk, .xs, .xw], ∀ i, rd m' c i = rd m c i) ∨ SetsOk m' G')
    (hn : R.nav m' ≤ TOP) (hz : R.nv m' ≤ rd m' .gl 5 * 7 / 8 ∧ rd m' .gl 5 < 2 ^ 31)
    (hp : R.vsp m' ≤ 2 ^ 31) : Core m' G' B where
  lits := by rw [hG.1, hG.2.1, hg 6 (by decide) (by decide), hg 7 (by decide) (by decide)]; exact h.lits
  nums a n t ht := (hl a n t ht).elim (fun h1 => (h.nums a n t h1).grow K) id
  digs := hd
  vals v hv' := (hv v hv').elim (fun hv => (h.vals v hv).grow K hv) id
  zero := by have := h.zero; rwa [R.kind, h0]
  blank := ⟨Nat.lt_of_lt_of_le h.blank.1 K.nv,
    (K.kind ⟨by decide, h.blank.1⟩).trans h.blank.2.1, (K.cnt ⟨by decide, h.blank.1⟩).trans h.blank.2.2⟩
  terms t tt ht := (h.terms t tt (by rwa [K.ghost.term] at ht)).grow K
  hist k x hx := (hh k x hx).elim (fun h1 => by
    obtain ⟨a, b, c⟩ := h.hist k x h1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp c
    exact ⟨a, Nat.le_trans b hs.1, by rw [K.ghost.inst hy]; rfl⟩) fun h1 => ⟨by omega, h1.2⟩
  ser := hs.2
  epoch := by obtain ⟨E, h1⟩ := h.epoch; exact ⟨E, by rw [he]; exact K.ghost.hist h1⟩
  scopes i := (hsc i).elim (fun e => by
    unfold ScopeOk
    rw [e .sp (by simp), e .sv (by simp), e .ss (by simp)]
    obtain ⟨h1, h2⟩ := h.scopes i
    exact ⟨Nat.le_trans h1 hs.1, fun E I hx => K.ghost.hist (h2 E I ((hh _ _ hx).resolve_right (by omega)))⟩) id
  cores v hv' := (hco v hv').elim (fun ⟨hv, e⟩ hk hl i hi => by
    rw [K.kind hv] at hk; rw [he, e] at hl; rw [K.va hv, K.span] at hi
    obtain ⟨E, h1, h2⟩ := h.cores v hv hk hl i hi
    refine ⟨E, by rw [e, K.vb hv]; exact K.ghost.hist h1, fun t ht j hj => ?_⟩
    rw [K.va hv, K.ghost.term] at ht
    rw [h2 t ht j hj, R.cap, R.cap,
      K.argOf hv (h.vals v hv) ((h.vals v hv).cap hk ht hj)]) id
  kept i := (hf i).elim (fun e => by
    obtain ⟨h1, h2⟩ := h.kept i
    unfold KeptOk
    rw [e .ft (by simp), e .fk (by simp), e .fv (by simp), K.ghost.term]
    refine ⟨Nat.le_trans h1 hs.1, fun tt E I ht hk => ?_⟩
    have hk := (hh _ _ hk).resolve_right (by omega)
    exact (h2 tt E I ht hk).grow K h.vals (h.hist _ _ hk).2.2) id
  sets := hx.elim (fun e => h.sets.keep (fun c hc => by
    by_cases hk : c = .mk
    · subst hk; exact K.fixed _ (by simp)
    · exact e c (by revert hk hc; revert c; decide))
    K.ghost.term hs.1 he) id
  con a l c us := by rw [hG.1, hG.2.1]; exact h.con a l c us
  cons a l c us b d := by rw [hG.1, hG.2.1]; exact h.cons a l c us b d
  proofs := hpr
  nav := hn
  nv := hz
  vsp := hp

theorem Core.step (h : Core m G B) (K : Grow m G m' G') (hG : G.Same G')
    (hl : ∀ a n t, G'.leaf 2 a n = some t →
      G.leaf 2 a n = some t ∨ NumLeaf m' G' a n t) (hd : ∀ v, Is m' v → DigsAt m' G' v)
    (hpr : ∀ i, rd m' .pr i = rd m .pr i) (h0 : rd m' .vh 0 = rd m .vh 0)
    (hv : ∀ v, Is m' v → Is m v ∨ ValOk m' G' v)
    (hh : ∀ k x, G'.hist k = some x →
      G.hist k = some x ∨ R.ser m < k ∧ k ≤ R.ser m' ∧ (G'.inst x.2).isSome)
    (hs : R.ser m ≤ R.ser m' ∧ R.ser m' < 2 ^ 32) (he : R.epoch m' = R.epoch m)
    (hg : ∀ i, 6 ≤ i → i < 8 → rd m' .gl i = rd m .gl i)
    (hsc : ∀ i, (∀ c ∈ [Col.sp, .sv, .ss], rd m' c i = rd m c i) ∨ ScopeOk m' G' i)
    (hco : ∀ v, Is m' v → Is m v ∧ rd m' .vm v = rd m .vm v ∨ CoreOk m' G' v)
    (hf : ∀ i, (∀ c ∈ [Col.ft, .fk, .fv], rd m' c i = rd m c i) ∨
      rd m' .fk i ≤ R.ser m' ∧ KeptOk m' G' B i)
    (hx : (∀ c ∈ [Col.xt, .xk, .xs, .xw], ∀ i, rd m' c i = rd m c i) ∨ SetsOk m' G')
    (hn : R.nav m' ≤ TOP) (hz : R.nv m' ≤ rd m' .gl 5 * 7 / 8 ∧ rd m' .gl 5 < 2 ^ 31)
    (hp : R.vsp m' ≤ 2 ^ 31) : Core m' G' B :=
  h.step' K hG hl hd (fun a c => by simp only [marked, hG.1, hpr, K.fixed .ci (by simp)]; exact h.proofs a c)
    h0 hv hh hs he hg hsc hco hf hx hn hz hp

def seen : List Col := [.nd, .mk, .lt, .wt, .ci, .ck, .cl, .ct, .cp, .rr, .ru, .jt, .jw, .ld, .vh, .va, .vb, .vc, .vm, .av,
  .sp, .sv, .ss, .ft, .fk, .fv, .xt, .xk, .xs, .xw, .pr]

theorem Grow.of_seen (q : ∀ c ∈ seen, ∀ i, rd m' c i = rd m c i) (g : ∀ i < 2, rd m' .gl i = rd m .gl i) : Grow m G m' G :=
  ⟨.refl G, Nat.le_of_eq (g 0 (by decide)).symm, Nat.le_of_eq (g 1 (by decide)).symm, fun _ c hc => q c (by revert c; decide) _,
    fun _ => q _ (by decide) _, fun c hc => q c (by revert c; decide), fun _ => q _ (by decide) _⟩

theorem Core.of_seen (h : Core m G B) (q : ∀ c ∈ seen, ∀ i, rd m' c i = rd m c i)
    (g : ∀ i < 8, i ≠ 3 → rd m' .gl i = rd m .gl i) (hp : R.vsp m' ≤ 2 ^ 31) : Core m' G B := by
  have e0 : R.nv m' = R.nv m := g 0 (by decide) (by decide)
  have e2 : R.ser m' = R.ser m := g 2 (by decide) (by decide)
  have is : ∀ {v}, Is m' v → Is m v := fun hv => ⟨hv.1, e0 ▸ hv.2⟩
  have q' {L : List Col} (s : ∀ c ∈ L, c ∈ seen) (i : Nat) : ∀ c ∈ L, rd m' c i = rd m c i := fun c hc => q c (s c hc) i
  exact h.step (.of_seen q fun i hi => g i (by omega) (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => .inl)
    (fun v hv => (h.digs v (is hv)).keep (is hv) (.of_seen q fun i hi => g i (by omega) (by omega)) (fun _ => id)
      (q _ (by decide) v) fun i _ _ => q _ (by decide) i) (q _ (by decide))
    (q _ (by decide) 0) (fun v hv => .inl (is hv)) (fun _ _ => .inl) ⟨Nat.le_of_eq e2.symm, e2 ▸ h.ser⟩ (g 4 (by decide) (by decide))
    (fun i h1 h2 => g i h2 (by omega)) (fun i => .inl (q' (by decide) i)) (fun v hv => .inl ⟨is hv, q _ (by decide) v⟩)
    (fun i => .inl (q' (by decide) i)) (.inl fun c hc => q c (by revert c; decide))
    (Nat.le_trans (Nat.le_of_eq (g 1 (by decide) (by decide))) h.nav) (by rw [e0, g 5 (by decide) (by decide)]; exact h.nv) hp

theorem Inv.of_seen (h : Inv m G B) (q : ∀ c ∈ .cx :: .st :: seen, ∀ i, rd m' c i = rd m c i)
    (g : ∀ i < 8, rd m' .gl i = rd m .gl i) (t : Tabs.holds B m' G) (F : Nat) : Step m G B m' G F :=
  have q' : ∀ c ∈ seen, ∀ i, rd m' c i = rd m c i := fun c hc => q c (.tail _ (.tail _ hc))
  ⟨⟨h.toCore.of_seen q' (fun i hi _ => g i hi) (Nat.le_trans (Nat.le_of_eq (g 3 (by decide))) h.vsp), t⟩, .of_seen q' fun i hi => g i (by omega),
    fun _ _ => q _ (by decide) _, fun _ _ => q _ (by decide) _, g 3 (by decide), g 4 (by decide)⟩

theorem Inv.next (h : Inv m G B) (K : Grow m G m' G') (hG : G.Same G') (he : R.epoch m' = R.epoch m)
    (hq : Quiet m m') (hs : Later m G m' G') (c : Core m' G' B) : Inv m' G' B :=
  ⟨c, Tabs.keep h.toCore c K he hG hq hs h.tabs⟩

theorem Inv.room (h : Inv m G B) (hq : ∀ c, c ∉ [Col.cx, .st, .gl, .dg] → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 3 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) (hp : R.vsp m' ≤ 2 ^ 31) :
    Inv m' G B ∧ Grow m G m' G := by
  have q : ∀ c ∈ seen, ∀ i, rd m' c i = rd m c i := fun c hc => hq c (by revert c; decide)
  have K : Grow m G m' G := .of_seen q fun i _ => hg i (by omega) (by omega)
  exact ⟨h.next K ⟨rfl, rfl, rfl, rfl, rfl⟩ (hg 4 (by decide) (by decide)) ⟨fun c hc => hq c fun h => hc (by clear hc; revert c; decide),
    fun i h1 h2 => hg i (by omega) h2, fun c hc v hv => .inl ⟨⟨hv.1, Nat.lt_of_lt_of_eq hv.2 (hg 0 (by decide) (by decide))⟩,
      hq c (by revert c; decide) v⟩⟩ ⟨Nat.le_of_eq (hg 2 (by decide) (by decide)).symm, fun _ _ => .inl⟩
    (h.toCore.of_seen q (fun i _ h1 => hg i h1 (by omega)) hp), K⟩

theorem Inv.other (h : Inv m G B) (hq : ∀ c, c ∉ scratch → ∀ i, rd m' c i = rd m c i) : Inv m' G B := by
  have q : ∀ c ∈ seen, ∀ i, rd m' c i = rd m c i := fun c hc => hq c (by revert c; decide)
  have g := hq .gl (by decide)
  have K : Grow m G m' G := .of_seen q fun i _ => g i
  exact h.next K ⟨rfl, rfl, rfl, rfl, rfl⟩ (g 4) ⟨fun c hc => hq c fun h => hc (by clear hc; revert c; decide), fun i _ _ => g i,
    fun c hc v hv => .inl ⟨⟨hv.1, Nat.lt_of_lt_of_eq hv.2 (g 0)⟩, hq c (by revert c; decide) v⟩⟩ ⟨Nat.le_of_eq (g 2).symm, fun _ _ => .inl⟩
    (h.toCore.of_seen q (fun i _ _ => g i) (Nat.le_trans (Nat.le_of_eq (g 3)) h.toCore.vsp))

theorem Inv.quiet (h : Inv m G B) (hq : ∀ c, c ≠ .cx → c ≠ .st → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 3 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) (hp : R.vsp m' ≤ 2 ^ 31) : Inv m' G B ∧ Grow m G m' G :=
  h.room (fun c hc => by simp only [List.mem_cons, not_or] at hc; exact hq c hc.1 hc.2.1 hc.2.2.1) hg hp

structure Frame (m : Mem) (G : Ghost) (F : Nat) (M : Nat → Prop) (E : Nat → Nat) (I : Nat) : Prop where
  pos : 0 < F
  var : ∀ i, M i → i < F ∧ rd m .cx (F - 1 - i) % 2 ^ 32 = E i ∧ Is m (E i) ∧
    ∃ E', G.hist (rd m .cx (F - 1 - i) / 2 ^ 32) = some (E', I) ∧ ∀ j, M (i + j) → E' j = E (i + j)
  top : ∃ E', G.hist (rd m .cx (F - 1) / 2 ^ 32) = some (E', I) ∧ ∀ j, M j → E' j = E j

variable {M M' : Nat → Prop} {E : Nat → Nat} {I : Nat}

theorem Frame.mono (h : Frame m G F M E I) (hM : ∀ i, M' i → M i) : Frame m G F M' E I where
  pos := h.pos
  var i hi := by
    obtain ⟨h1, h2, h3, E', h4, h5⟩ := h.var i (hM i hi)
    exact ⟨h1, h2, h3, E', h4, fun j hj => h5 j (hM _ hj)⟩
  top := by obtain ⟨E', h4, h5⟩ := h.top; exact ⟨E', h4, fun j hj => h5 j (hM _ hj)⟩

theorem Frame.step (h : Frame m G F M E I) (S : Step m G B m' G' F) : Frame m' G' F M E I where
  pos := h.pos
  var i hi := by
    obtain ⟨h1, h2, h3, E', h4, h5⟩ := h.var i hi
    rw [S.cx _ (by omega)]
    exact ⟨h1, h2, S.grow.is h3, E', S.grow.ghost.hist h4, h5⟩
  top := by
    obtain ⟨E', h4, h5⟩ := h.top
    rw [S.cx _ (by have := h.pos; omega)]; exact ⟨E', S.grow.ghost.hist h4, h5⟩

theorem Frame.inst (h : Frame m G F M E I) (hi : Inv m G B) : (G.inst I).isSome := by
  obtain ⟨E', h4, -⟩ := h.top; exact (hi.hist _ _ h4).2.2

theorem Frame.is (h : Frame m G F M E I) : ∀ i, M i → Is m (E i) := fun i hi => (h.var i hi).2.2.1

end Soulgem.R
