module

public import Soulgem.Checker.Evaluate.State
public import Soulgem.Checker.Evaluate.Evaluator

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table}

section
variable (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat)

def Runs (f : Fn) (as : List Nat) (m : Mem) (Q : Mem → Nat → Prop) : Prop :=
  wp P (fun _ => True) n (P f) (fun m l => Q m (l 0)) m (args as)

def vec (m : Mem) (p n : Nat) : List Nat := (List.range n).map fun j => rd m .st (p + j)

/-- The values that `v` keeps in `m2` and `m3` are equal to it. -/
def FormOk (B : Judge Φ) (m : Mem) (G : Ghost) (v : Nat) : Prop :=
  ∀ c, c = .m2 ∨ c = .m3 → rd m c v ≠ 0 → Ok (B := B) m G (fun w s => Fill m G w v s) (rd m c v)

def EvalSpec (f : Fn) : Prop := ∀ m G t tt F I sp E, Inv m G B → G.term t = some tt →
  Frame m G F tt.reads E I → F ≤ sp → sp ≤ 2 ^ 31 → I < 2 ^ 32 →
  Runs P n f [t, F, I, sp] m fun m' r => ∃ G', Step m G B m' G' F ∧
    Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r

def KeyOk (G : Ghost) (tt : Tree) (k : Nat) (E : Nat → Nat) (I : Nat) : Prop :=
  ∃ E' I', G.hist k = some (E', I') ∧ (∀ i, tt.reads i → E' (i - lowest tt) = E i) ∧
    (I' = I ∨ ∀ ps us, tt.instL ps us = tt)

def MissSpec (f : Fn) (app : Prop) : Prop := ∀ m G t tt k F I sp i E, Inv m G B → G.term t = some tt →
  (app → rd m .nd t < 2 ^ 62) → rd m .nd t / 2 ^ 58 ≠ 48 → KeyOk G tt k E I →
  Frame m G F tt.reads E I → F ≤ sp → sp ≤ 2 ^ 31 → I < 2 ^ 32 → k < 2 ^ 32 →
  Runs P n f [t, k, F, I, sp, i] m fun m' r => ∃ G', Step m G B m' G' F ∧
    Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r

def ClosureSpec : Prop := ∀ m G k t tt F I E, Inv m G B → G.term t = some tt →
  (k = 6 ∨ k = 7) → Frame m G F tt.reads E I → F ≤ 2 ^ 31 → I < 2 ^ 32 →
  Runs P n .closure [k, t, F, I] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
    Ok (B := B) m' G' (Cl m' G' tt E I) r ∧ kind m' r = k ∧ ∀ (w : Named B) s, Fill m' G' w r s → Cl m' G' tt E I w s

def EnterSpec : Prop := ∀ m G v tt sp, Inv m G B → Is m v → (kind m v = 6 ∨ kind m v = 7) →
  G.term (rd m .va v) = some tt → sp ≤ 2 ^ 31 →
  Runs P n .enter [v, sp] m fun m' F => ∃ G', Step m G B m' G' sp ∧ sp < F ∧ F < 2 ^ 30 ∧
    Frame m' G' F tt.reads (cap m tt v) (rd m .vb v) ∧ ∀ i, tt.reads i → sp + i < F

def ScopeSpec : Prop := ∀ m G k v E I, Inv m G B → G.hist k = some (E, I) → v < 2 ^ 32 →
  Runs P n .scope [k, v] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
    G'.hist r = some (pushN v E, I)

def InternSpec : Prop := ∀ m G h a b p c, Inv m G B → 0 < h / 2 ^ 28 → h < 2 ^ 32 →
  h / 2 ^ 16 % 4096 = c → a < 2 ^ 32 → b < 2 ^ 32 → p ≤ 2 ^ 31 →
  (∀ j < c, Is m (rd m .st (p + j))) →
  (∀ m' v, Grow m G m' G → kind m' v = h / 2 ^ 28 → cnt m' v = c → rd m' .va v = a →
    rd m' .vb v = b → h % 2 ^ 16 ≤ bnd m' v →
    (∀ j < c, arg m' v j = rd m .st (p + j)) → Shape m' G v) →
  Runs P n .intern [h, a, b, p, c] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ Is m' r ∧
    kind m' r = h / 2 ^ 28 ∧ cnt m' r = c ∧ rd m' .va r = a ∧ rd m' .vb r = b ∧
    (∀ j < c, arg m' r j = rd m .st (p + j)) ∧ Tops m m'

structure StepBut (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (p c : Nat) (m' : Mem) (G' : Ghost) (F : Nat) : Prop where
  inv : Inv m' G' B
  grow : Grow m G m' G'
  cx : ∀ i < F, rd m' .cx i = rd m .cx i
  st : ∀ i < vsp m, i < p ∨ p + c ≤ i → rd m' .st i = rd m .st i
  vsp : vsp m' = vsp m
  epoch : epoch m' = epoch m

def ConSpec (f : Fn) (none : Prop) : Prop := ∀ m G a l p c nm us, Inv m G B →
  G.con a l = some (nm, us) → a < 2 ^ 32 → l < 2 ^ 32 → p ≤ 2 ^ 31 →
  (p + c ≤ vsp m ∨ rd m .pr (rd m .ci a) ≠ 0) →
  (∀ j < c, Is m (rd m .st (p + j)) ∨
    rd m .st (p + j) = 0 ∧ rd m .pr (rd m .ci a) ≠ 0 ∧ marked m a j) →
  Runs P n f [a, l, p, c] m fun m' r => ∃ G', (∀ F, StepBut B m G p c m' G' F) ∧
    (r = 0 ∧ none ∧ (∀ i, rd m' .st i = rd m .st i) ∨
      r ≠ 0 ∧ Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m p c)) r)

def ApplySpec : Prop := ∀ m G f p c sp S, Inv m G B → Ok (B := B) m G S f → p + c ≤ vsp m →
  (∀ j < c, Is m (rd m .st (p + j))) → sp ≤ 2 ^ 31 →
  Runs P n .apply [f, p, c, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧
    Ok (B := B) m' G' (Ap m' G' S (vec m p c)) r

def LevelsSpec : Prop := ∀ m G l I us ps ls, Inv m G B → G.list l = some us → G.inst I = some (ps, ls) →
  Runs P n .levels [l, I] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    ∃ vs, List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs ∧
      ∀ a c, G.name a = some c → G'.con a r = some (c, vs)

def MarksSpec : Prop := ∀ m G a, Inv m G B → (G.name a).isSome →
  Runs P n .marks [a] m fun m' _ => ∃ G', (∀ F, Step m G B m' G' F) ∧ rd m' .pr (rd m' .ci a) ≠ 0

def InstSpec : Prop := ∀ m G I, Inv m G B → (G.inst I).isSome →
  Runs P n .instkey [I] m fun m' r => ∃ G' E, (∀ F, Step m G B m' G' F) ∧ G'.hist r = some (E, I)

def ResizeSpec : Prop := ∀ m G, (∀ m₁, (∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ≠ 5 → rd m₁ c i = rd m c i) →
    R.nv m ≤ rd m₁ .gl 5 * 7 / 8 ∧ rd m₁ .gl 5 < 2 ^ 31 → Inv m₁ G B) →
  Runs P n .resize [] m fun m' _ => (∀ F, Step m G B m' G F) ∧ Tops m m'

structure Outside : Prop where
  other : EvalSpec B P n .other
  conlit : ConSpec B P n .conlit True
  levels : LevelsSpec B P n
  marks : MarksSpec B P n
  instkey : InstSpec B P n

structure Inside : Prop where
  eval : EvalSpec B P n .eval
  evalapp : MissSpec B P n .evalapp True
  miss : MissSpec B P n .miss False
  scope : ScopeSpec B P n
  closure : ClosureSpec B P n
  enter : EnterSpec B P n
  intern : InternSpec B P n
  mkcapp : ConSpec B P n .mkcapp False
  apply : ApplySpec B P n

end

section
variable {B : Judge Φ} [Tabs B] {m m' m'' : Mem} {G G' G'' : Ghost} {p c F : Nat}

theorem StepBut.step (S : StepBut B m G p c m' G' F) (h : c = 0 ∨ R.vsp m ≤ p) : Step m G B m' G' F :=
  ⟨S.inv, S.grow, S.cx, fun i hi => S.st i hi (by omega), S.vsp, S.epoch⟩

theorem Step.but (S : Step m G B m' G' F) : StepBut B m G p c m' G' F :=
  ⟨S.inv, S.grow, S.cx, fun i hi _ => S.st i hi, S.vsp, S.epoch⟩

theorem StepBut.trans (S : StepBut B m G p c m' G' F) (S' : StepBut B m' G' p c m'' G'' F) : StepBut B m G p c m'' G'' F :=
  ⟨S'.inv, S.grow.trans S'.grow, fun i hi => (S'.cx i hi).trans (S.cx i hi),
    fun i hi h => (S'.st i (by rw [S.vsp]; exact hi) h).trans (S.st i hi h), S'.vsp.trans S.vsp, S'.epoch.trans S.epoch⟩

end

variable {P : Fn → Stmt} {n k : Nat} {m : Mem} {l : Loc} {Q : Mem → Loc → Prop}

theorem call_of {x : Nat} {f : Fn} {as : List Exp} {R : Mem → Nat → Prop}
    (h : ∀ k < n, Runs P k f (as.map (·.eval m l)) m R) (hQ : ∀ m' r, R m' r → Q m' (set l x r)) :
    wp P (fun _ => True) n (.call x f as) Q m l :=
  wp_call fun k hk => wp_mono (h k hk) fun m' _ h' => hQ m' _ h'

theorem call_eq {x : Nat} {f : Fn} {as : List Exp} {vals : List Nat} {R : Mem → Nat → Prop}
    (h : ∀ j < n, Runs P j f vals m R) (e : as.map (·.eval m l) = vals) (hQ : ∀ m' r, R m' r → Q m' (set l x r)) :
    wp P (fun _ => True) n (.call x f as) Q m l := call_of (e ▸ h) hQ

class Memos (B : Judge Φ) [Tabs B] : Prop where
  form : ∀ {m G}, Tabs.holds B m G → ∀ v, 1 < v → Is m v → FormOk B m G v
  put : ∀ {m G c v r}, c = .m2 ∨ c = .m3 → Core m G B → (r ≠ 0 → 1 < v ∧ Is m v ∧ Ok (B := B) m G (fun w s => Fill m G w v s) r) →
    Tabs.holds B m G → Tabs.holds B (wr m c v r) G

macro "step" : tactic => `(tactic| first | refine wp_seq ?_ | refine wp_set ?_ | refine wp_store ?_ |
  refine wp_skip ?_)

macro "locals" : tactic => `(tactic| evloc at *)

theorem sub_eval {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) : (a + 2 ^ 64 - b) % 2 ^ 64 = a - b := by
  omega

theorem cell_eval {s v : Nat} (hs : s < 2 ^ 32) (hv : v < 2 ^ 32) :
    (s * 2 ^ 32 % 2 ^ 64 + v) % 2 ^ 64 = s * 2 ^ 32 + v ∧ (s * 2 ^ 32 + v) / 2 ^ 32 = s ∧
      (s * 2 ^ 32 + v) % 2 ^ 32 = v ∧ s * 2 ^ 32 + v < 2 ^ 64 := by omega

theorem not_mem_of {L K : List Col} {c : Col} (h : c ∉ K) (s : ∀ c ∈ L, c ∈ K := by decide) : c ∉ L :=
  fun h' => h (s c h')

theorem not_mem_mem {L K : List Col} {c : Col} (h : c ∈ K) (s : ∀ c ∈ K, c ∉ L := by decide) : c ∉ L :=
  s c h

macro "cols" : tactic => `(tactic| first | exact not_mem_of ‹_› | exact not_mem_mem ‹_›)

theorem table_step {m' : Mem} {G : Ghost} {B : Judge Φ} [B.Lawful] [Tabs B] {H : Nat → Option ((Nat → Nat) × Nat)}
    (h : Inv m G B) (hH : ∀ {k x}, G.hist k = some x → H k = some x)
    (hq : ∀ c, c ∉ [Col.sl, .gl, .cx, .st, .sp, .sv, .ss, .vm, .ft, .fk, .fv] →
      ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i < 2 ^ 32, i ≠ 2 → rd m' .gl i = rd m .gl i)
    (hh : ∀ k x, H k = some x → G.hist k = some x ∨ ser m < k ∧ k ≤ ser m' ∧ (G.inst x.2).isSome)
    (hs : ser m ≤ ser m' ∧ ser m' < 2 ^ 32)
    (hsc : ∀ i, (∀ c ∈ [Col.sp, .sv, .ss], rd m' c i = rd m c i) ∨ ScopeOk m' { G with hist := H } i)
    (hco : ∀ v, Is m v → rd m' .vm v = rd m .vm v ∨ CoreOk m' { G with hist := H } v)
    (hf : ∀ i, (∀ c ∈ [Col.ft, .fk, .fv], rd m' c i = rd m c i) ∨
      rd m' .fk i ≤ ser m' ∧ KeptOk m' { G with hist := H } B i)
    (hvm : ∀ v, Is m v → kind m v = 2 → rd m' .vm v = rd m .vm v) :
    Inv m' { G with hist := H } B ∧ Grow m G m' { G with hist := H } := by
  have e0 : nv m' = nv m := hg 0 (by decide) (by decide)
  have e1 : nav m' = nav m := hg 1 (by decide) (by decide)
  have K : Grow m G m' { G with hist := H } := by
    refine ⟨⟨hH, rfl, id, id, id, id, id⟩, Nat.le_of_eq e0.symm, Nat.le_of_eq e1.symm,
      fun _ c hc => hq c ?_ _, fun _ => hq _ (by decide) _, fun c hc => hq c ?_, fun _ => hq _ (by decide) _⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    · rcases hc with rfl | rfl | rfl | rfl <;> decide
    · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have is : ∀ {v}, Is m' v → Is m v := fun hv => ⟨hv.1, e0 ▸ hv.2⟩
  refine ⟨h.next K ⟨rfl, rfl, rfl, rfl, rfl⟩ (hg 4 (by decide) (by decide)) ⟨fun c hc => hq c fun h1 => hc ?_,
    fun i h1 h2 => hg i h2 (by omega), fun c hc v hv => .inl ⟨is hv, hq c (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide) v⟩⟩ ⟨hs.1, fun k x hx => (hh k x hx).imp id And.left⟩ <| h.step K ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => .inl)
    (fun v hv k2 => (h.digs v (is hv)).keep (is hv) K (fun _ => id) (hvm v (is hv) ((K.kind (is hv)).symm.trans k2))
      (fun i _ _ => hq _ (by decide) i) k2) (hq _ (by decide)) (hq _ (by decide) 0) (fun v hv => .inl (is hv)) hh hs (hg 4 (by decide) (by decide))
    (fun i h1 h2 => hg i (by omega) (by omega)) hsc
    (fun v hv => (hco v (is hv)).imp (⟨is hv, ·⟩) id) hf (.inl fun c hc => hq c (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide)) (e1 ▸ h.nav) ?_ ?_, K⟩
  · exact (by decide : ∀ c ∈ [Col.sl, .gl, .cx, .st, .sp, .sv, .ss, .vm, .ft, .fk, .fv], c ∈ mine) c h1
  · rw [e0, hg 5 (by decide) (by decide)]; exact h.nv
  · rw [show vsp m' = vsp m from hg 3 (by decide) (by decide)]; exact h.vsp

def Ghost.add (G : Ghost) (k r : Nat) (E : Nat → Nat → Nat) (I : Nat) : Nat → Option ((Nat → Nat) × Nat) :=
  fun j => if k ≤ j ∧ j < k + r then some (E (j - k), I) else G.hist j

theorem Ghost.add_old {G : Ghost} {k r E I j x} (h : G.hist j = some x) (hk : j < k) :
    G.add k r E I j = some x := by rw [Ghost.add, ite_eq_right (by omega)]; exact h

theorem Ghost.add_new {G : Ghost} {k r E I i} (h : i < r) : G.add k r E I (k + i) = some (E i, I) := by
  rw [Ghost.add, ite_eq_left (by omega), Nat.add_sub_cancel_left]

end Soulgem.R
