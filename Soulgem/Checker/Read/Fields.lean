module

public import Soulgem.Checker.Read.Loop

@[expose] public section

namespace Soulgem.Reader

open R Json

inductive Val
  | reg (r : Nat)
  | cell (col : Col) (s r k : Nat)

structure Test where
  v : Val
  s : Nat
  k : Nat
  n : Nat

mutual

inductive Fd
  | num (v : Val)
  | name (v : Val)
  | names (v : Val)
  | term (v : Val)
  | plain (v : Val)
  | proof (v : Val)                 -- the number of a node, not its id
  | bit (v : Val) (k : Nat)
  | hints (v : Val)
  | safety (v : Val)
  | kind (v : Val)
  | rows (base count : Val) (tests : List Test) (ms : Fds)

/-- The members of an object, in the exporter's order. -/
inductive Fds
  | last (key : String) (f : Fd)
  | more (key : String) (f : Fd) (ms : Fds)

end

def strs (l : List String) : Tm := .one (l.map (.str ·.toList))
def hintT : Tm := .either (.eq (.load .tx P) (c 123)) (.obj (.last "regular".toList .num)) (strs ["opaque", "abbrev"])
def safetyT : Tm := strs ["safe", "unsafe", "partial"]
def kindT : Tm := strs ["type", "ctor", "lift", "ind"]

mutual

def Fd.tm : Fd → Tm
  | .num _ | .name _ | .term _ | .plain _ | .proof _ => .num
  | .names _ => .list .num
  | .bit .. => flag
  | .hints _ => hintT
  | .safety _ => safetyT
  | .kind _ => kindT
  | .rows _ _ _ ms => .list (.obj ms.tm)

def Fds.tm : Fds → Ms
  | .last k f => .last k.toList f.tm
  | .more k f ms => .more k.toList f.tm ms.tm

end

def Val.exp : Val → Exp
  | .reg r => x r
  | .cell col s r k => .load col (.add (.shl s (x r)) (c k))

def Test.exp (t : Test) : Cnd := .eq (.low t.k (.shr t.s t.v.exp)) (c t.n)

/-- Local 43 is the place of the next word. -/
def cur : Exp := .load .dg (x 43)
def step : Stmt := .set 43 (.add (x 43) (c 1))
def is (v : Val) : Cnd := .eq cur v.exp

def tests : List Test → Stmt
  | [] => .skip
  | t :: ts => need t.exp ;; tests ts

def namesRound : Stmt :=
  step ;; .set 44 (.add (x 44) (c 1)) ;; need (.and (named cur) (.eq (.load .dw (x 44)) (nameRow cur)))

mutual

def Fd.chk (d : Nat) : Fd → Stmt
  | .num v | .kind v => need (is v) ;; step
  | .name v => need (.and (.eq (nameRow cur) v.exp) (named cur)) ;; step
  | .proof v => need (.and (is v) (.lt cur (.add (x 30) (x 31)))) ;; step
  | .term v => child 38 cur ;; need (.and (.eq (x 38) v.exp) (.lt (x 38) (c (2 ^ 30)))) ;; step
  | .plain v => .ite (.lt v.exp (c (2 ^ 31))) (child 38 cur ;; need (.and (.eq (x 38) v.exp) (.lt (x 38) (c (2 ^ 30)))) ;; step)
      (need (.and (.eq (.add cur (c (2 ^ 31))) v.exp) (.lt cur (.add (x 30) (x 31)))) ;; step)
  | .bit v k => need (.eq (.add cur (.low 1 (.shr k v.exp))) (c 1)) ;; step
  | .safety v => need (.eq (.low 2 v.exp) (.add cur (.shr 1 cur))) ;; step
  | .hints v => .ite (.eq cur (c 1)) (step ;; need (.eq v.exp (.add cur (c 2)))) (step ;; need (is v)) ;; step
  | .names v => .set 44 v.exp ;; need (.eq (.load .dw (x 44)) cur) ;; .set 45 (.add (x 43) cur) ;;
      .loop (.lt (x 43) (x 45)) namesRound ;; step
  | .rows b n ts ms => need (is n) ;; .set d b.exp ;; .set (d + 1) (.add (x d) cur) ;; step ;;
      .loop (.lt (x d) (x (d + 1))) (tests ts ;; ms.chk (d + 2) ;; .set d (.add (x d) (c 1)))

def Fds.chk (d : Nat) : Fds → Stmt
  | .last _ f => f.chk d
  | .more _ f ms => f.chk d ;; ms.chk d

end

def Val.get (M : Mem) (l : Loc) : Val → Nat
  | .reg r => l r
  | .cell col s r k => rd M col (2 ^ s * l r + k)

def Test.holds (M : Mem) (l : Loc) (t : Test) : Prop := t.v.get M l / 2 ^ t.s % 2 ^ t.k = t.n

def safetyOfBits (n : Nat) : Safety := if n.testBit 1 then .partial else if n.testBit 0 then .unsafe else .safe

mutual

def Fd.Says (M : Mem) (τ : State) (d : Nat) (l : Loc) : Fd → Json → Prop
  | .num v, j => j = .num (v.get M l)
  | .name v, j => τ.name j = some (nameOf M (v.get M l)) ∧ v.get M l ≤ lastName M
  | .names v, j => j.list? τ.name = some (namesOf M (v.get M l)) ∧ NamesWf M (v.get M l)
  | .term v, j => τ.term j = some (treeOf M (v.get M l)) ∧ SharedTerm M (v.get M l)
  | .plain v, j => (v.get M l < 2 ^ 31 → τ.term j = some (treeOf M (v.get M l)) ∧ SharedTerm M (v.get M l)) ∧
      (2 ^ 31 ≤ v.get M l → ∃ t, τ.term j = some t ∧ τ.terms[v.get M l - 2 ^ 31]? = some t)
  | .proof v, j => ∃ t, τ.term j = some t ∧ τ.terms[v.get M l]? = some t
  | .bit v k, j => j = .bool ((v.get M l).testBit k)
  | .hints v, j => State.readHints j = some (hintsOf (v.get M l))
  | .safety v, j => State.readSafety j = some (safetyOfBits (v.get M l)) ∧ ((v.get M l).testBit 1 → (v.get M l).testBit 0)
  | .kind v, j => State.readKind j = some (quotKindOf (v.get M l)) ∧ v.get M l < 4
  | .rows b n ts ms, j => ∃ js, j = .arr js ∧ js.length = n.get M l ∧ ∀ i (h : i < js.length),
      (∀ t ∈ ts, t.holds M (set l d (b.get M l + i))) ∧ ∃ kvs, js[i] = .obj kvs ∧
        ms.Says M τ (d + 2) (set l d (b.get M l + i)) kvs

def Fds.Says (M : Mem) (τ : State) (d : Nat) (l : Loc) : Fds → List (String × Json) → Prop
  | .last k f, kvs => ∃ j, kvs = [(k, j)] ∧ f.Says M τ d l j
  | .more k f ms, kvs => ∃ j js, kvs = (k, j) :: js ∧ f.Says M τ d l j ∧ ms.Says M τ d l js

end

def Val.ok (rs : List Nat) : Val → Bool
  | .reg r => r ∈ rs
  | .cell col s r k => r ∈ rs && s ≤ 4 && k < 16 && (col = .gc || col = .gd || col = .gr)

mutual

def Fd.ok (d : Nat) (rs : List Nat) : Fd → Bool
  | .num v | .name v | .names v | .term v | .plain v | .proof v | .bit v _ | .hints v | .safety v | .kind v => v.ok rs
  | .rows b n ts ms => d < 100 && b.ok rs && n.ok rs && ts.all (·.v.ok (d :: rs)) && ms.ok (d + 2) (d :: rs)

def Fds.ok (d : Nat) (rs : List Nat) : Fds → Bool
  | .last _ f => f.ok d rs
  | .more _ f ms => f.ok d rs && ms.ok d rs

end

variable {Pr : Fn → Stmt} {k : Nat} {m m0 M : Mem} {l l' : Loc} {F n0 p d : Nat} {τ : State} {rs ws : List Nat}
  {Q : Mem → Loc → Prop}

theorem Val.get_congr {v : Val} (h : v.ok rs) (hl : ∀ r ∈ rs, l' r = l r) : v.get M l' = v.get M l := by
  cases v <;> simp only [Val.ok, Bool.and_eq_true, decide_eq_true_eq] at h <;> simp only [Val.get]
  · exact hl _ h
  · rw [hl _ h.1.1.1]

abbrev Small (d : Nat) (rs : List Nat) (l : Loc) : Prop := d < 200 ∧ 50 ≤ d ∧ ∀ r ∈ rs, l r < d * 2 ^ 32

theorem Val.exp_eval {v : Val} (h : v.ok rs) (L : Like M m) (hl : Small d rs l) : v.exp.eval m l = v.get M l := by
  cases v with
  | reg r => rfl
  | cell col s r k =>
    simp only [Val.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have := hl.2.2 _ h1
    have := hl.1
    have b : l r * 2 ^ s ≤ 2 ^ 40 * 2 ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) h2)
    show rd m col ((l r * 2 ^ s % 2 ^ 64 + k) % 2 ^ 64) = rd M col (2 ^ s * l r + k)
    rw [Nat.mod_eq_of_lt (a := l r * 2 ^ s) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    exact L.kept col (by rcases h4 with (rfl | rfl) | rfl <;> decide) _

theorem Val.get_lt {v : Val} (h : v.ok rs) (hl : Small d rs l) : v.get M l < d * 2 ^ 32 := by
  cases v with
  | reg r => simp only [Val.ok, decide_eq_true_eq] at h; exact hl.2.2 _ h
  | cell col s r k =>
    simp only [Val.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    have := hl.2.1
    have := rd_lt M col (2 ^ s * l r + k)
    show rd M col _ < _
    rcases h.2 with (rfl | rfl) | rfl <;> simp only [Col.size] at this <;> omega

mutual

theorem Fd.says_congr (f : Fd) {d : Nat} {rs : List Nat} {l l' : Loc} {j : Json} (h : f.ok d rs)
    (hl : ∀ r ∈ rs, l' r = l r) (s : f.Says M τ d l j) : f.Says M τ d l' j := by
  match f with
  | .num v | .name v | .names v | .term v | .plain v | .proof v | .bit v _ | .hints v | .safety v | .kind v =>
    simp only [Fd.ok] at h; simp only [Fd.Says, Val.get_congr h hl] at s ⊢; exact s
  | .rows b n ts ms =>
    simp only [Fd.ok, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Fd.Says] at s ⊢
    obtain ⟨js, h1, h2, h3⟩ := s
    refine ⟨js, h1, by rw [h2, Val.get_congr h.1.1.2 hl], fun i hi => ?_⟩
    obtain ⟨h4, kvs, h5, h6⟩ := h3 i hi
    have e : ∀ r ∈ d :: rs, set l' d (b.get M l' + i) r = set l d (b.get M l + i) r := fun r hr => by
      rw [Val.get_congr h.1.1.1.2 hl]; simp only [R.set]
      split
      · rfl
      · exact hl r ((List.mem_cons.mp hr).resolve_left ‹_›)
    exact ⟨fun t ht => by have := h4 t ht; rwa [Test.holds, Val.get_congr (h.1.2 t ht) e], kvs, h5, ms.says_congr h.2 e h6⟩

theorem Fds.says_congr (ms : Fds) {d : Nat} {rs : List Nat} {l l' : Loc} {kvs : List (String × Json)} (h : ms.ok d rs)
    (hl : ∀ r ∈ rs, l' r = l r) (s : ms.Says M τ d l kvs) : ms.Says M τ d l' kvs := by
  match ms with
  | .last _ f =>
    simp only [Fds.ok] at h; simp only [Fds.Says] at s ⊢
    obtain ⟨j, h1, h2⟩ := s; exact ⟨j, h1, f.says_congr h hl h2⟩
  | .more _ f ms =>
    simp only [Fds.ok, Bool.and_eq_true] at h; simp only [Fds.Says] at s ⊢
    obtain ⟨j, js, h1, h2, h3⟩ := s; exact ⟨j, js, h1, f.says_congr h.1 hl h2, ms.says_congr h.2 hl h3⟩

end

theorem strs_iff {l : List String} {f j} (h : Enc f (strs l) ws j) : ∃ w, ws = [w] ∧ ∃ h : w < l.length, j = .str l[w] := by
  cases h with
  | @one cs i c h =>
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨i, rfl, by simpa using hi, ?_⟩
    rw [← h]; simp [Fixed.json]

theorem flag_word {f j} (h : Enc f flag ws j) : ∃ w, ws = [w] ∧ (w = 0 ∧ j = .bool true ∨ w = 1 ∧ j = .bool false) := by
  cases h with
  | @one cs i c h =>
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp h
    have hi : i < 2 := hi
    match i, hi with
    | 0, _ => exact ⟨_, rfl, .inl ⟨rfl, by rw [← h]; rfl⟩⟩
    | 1, _ => exact ⟨_, rfl, .inr ⟨rfl, by rw [← h]; rfl⟩⟩

theorem hint_iff {f j} (h : Enc f hintT ws j) : (∃ n : Nat, ws = [1, n] ∧ j = .obj [("regular", .num n)] ∧ n < 10 ^ 9) ∨
    ws = [0, 0] ∧ j = .str "opaque" ∨ ws = [0, 1] ∧ j = .str "abbrev" := by
  cases h with
  | left h =>
    obtain ⟨_, rfl, h1⟩ := h.obj_iff
    obtain ⟨_, h2, rfl⟩ := h1.last_iff
    obtain ⟨n, rfl, rfl, h3⟩ := h2.num_iff
    exact .inl ⟨n, rfl, by simp only [String.ofList_toList], h3⟩
  | right h =>
    obtain ⟨w, rfl, hw, rfl⟩ := strs_iff h
    have hw : w < 2 := hw
    match w, hw with
    | 0, _ => exact .inr (.inl ⟨rfl, rfl⟩)
    | 1, _ => exact .inr (.inr ⟨rfl, rfl⟩)

theorem Encs.split {f : Nat → Nat} : ∀ {t ws js}, Encs f t ws js →
    ∃ wss : List (List Nat), ws = wss.flatten ∧ wss.length = js.length ∧
      ∀ i (h1 : i < wss.length) (h2 : i < js.length), Enc f t wss[i] js[i]
  | _, _, _, .nil => ⟨[], rfl, rfl, fun i h1 => absurd h1 (Nat.not_lt_zero i)⟩
  | _, _, _, .snoc (us := us) (j := j) h h' => by
    obtain ⟨wss, rfl, h1, h2⟩ := Encs.split h
    refine ⟨wss ++ [us], by simp, by simp [h1], fun i h3 h4 => ?_⟩
    by_cases hi : i < wss.length
    · rw [List.getElem_append_left hi, List.getElem_append_left (h1 ▸ hi)]; exact h2 i hi _
    · have : i = wss.length := by simp at h3; omega
      subst this
      simpa [List.getElem_append_right, h1] using h'

theorem flatten_take {wss : List (List Nat)} {i : Nat} (h : i < wss.length) :
    (wss.take (i + 1)).flatten.length = (wss.take i).flatten.length + wss[i].length := by
  rw [← List.take_append_getElem h, List.flatten_append, List.length_append, List.flatten_singleton]

theorem flatten_le (wss : List (List Nat)) (i : Nat) : (wss.take i).flatten.length ≤ wss.flatten.length := by
  conv => rhs; rw [← List.take_append_drop i wss, List.flatten_append, List.length_append]
  exact Nat.le_add_right ..

theorem at_flatten {f : Nat → Nat} {wss : List (List Nat)} {p i : Nat} (h : At f p wss.flatten) (hi : i < wss.length) :
    At f (p + (wss.take i).flatten.length) wss[i] := by
  rw [← List.take_append_drop i wss, List.flatten_append, at_append, List.drop_eq_getElem_cons hi, List.flatten_cons,
    at_append] at h
  exact h.2.1

theorem tests_ok (L : Like M m) (hl : Small d rs l) : ∀ {ts : List Test}, ts.all (·.v.ok rs) →
    ((∀ t ∈ ts, t.holds M l) → Q m l) → Ends Pr k (tests ts) Q m l
  | [], _, h => wp_skip (h (by simp))
  | t :: ts, h0, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h0
    refine wp_seq (wp_need fun g => tests_ok L hl h0.2 fun h1 => h fun t' ht => ?_)
    rcases List.mem_cons.mp ht with rfl | ht
    · have g : t'.v.exp.eval m l / 2 ^ t'.s % 2 ^ t'.k = t'.n := g
      rwa [Val.exp_eval h0.1 L hl] at g
    · exact h1 t' ht

structure Past (d p : Nat) (m : Mem) (l : Loc) (ws : List Nat) (S : Prop) (m' : Mem) (l' : Loc) : Prop where
  mem : m = m'
  pos : l' 43 = p + ws.length
  fact : S
  loc : ∀ y, y < 36 ∨ y = 40 ∨ 50 ≤ y ∧ y < d → l' y = l y

theorem step_ok {S : Prop} (h43 : l' 43 + 1 = p + ws.length) (hp : p + ws.length < 2 ^ 32) (hS : S)
    (ho : ∀ y, y < 36 ∨ y = 40 ∨ 50 ≤ y ∧ y < d → l' y = l y) : Ends Pr k step (Past d p m l ws S) m l' := by
  refine wp_set ⟨rfl, ?_, hS, fun y hy => (set_ne (by omega)).trans (ho y hy)⟩
  rw [set_same]; simp only [x, c, Exp.eval]; omega

variable {v : Val} {j : Json} {f : Nat → Nat}

theorem word_ok {g : Cnd} {S : Prop} {w : Nat} (h43 : l 43 = p) (hp : p + [w].length < 2 ^ 32)
    (h : g.holds m l → S) : Ends Pr k (need g ;; step) (Past d p m l [w] S) m l :=
  wp_seq (wp_need fun g => step_ok (by simpa using h43) hp (h g) fun _ _ => rfl)

theorem cur_eval (h43 : l 43 = p) : cur.eval m l = rd m .dg p := by simp only [cur, x, Exp.eval, h43]

theorem name_of (G : Good M m0 F n0 τ m l) (L : Like M m) {w : Nat} (h : w < l 33) (hr : HasRow m w) :
    τ.name (.num w) = some (nameOf M (nameAt m w)) ∧ nameAt m w ≤ lastName M := by
  have := (G.name_le h hr).1
  rw [show lastName m = lastName M from L.gl 144 (by decide)] at this
  refine ⟨?_, this⟩
  show τ.names[w]? = _
  rw [G.name h hr, L.toKept.name]

theorem names_ok (h : v.ok rs) (hrs : ∀ r ∈ rs, 50 ≤ r ∧ r < d) (E : Enc f (.list .num) ws j) (h43 : l 43 = p)
    (A : At (rd m .dg) p ws) (hp : p + ws.length < 2 ^ 32) (G : Good M m0 F n0 τ m l) (L : Like M m) (hl : Small d rs l) :
    Ends Pr k ((Fd.names v).chk d) (Past d p m l ws ((Fd.names v).Says M τ d l j)) m l := by
  obtain ⟨us, js, rfl, rfl, E1⟩ := E.list_iff
  obtain ⟨rfl, hu⟩ := E1.num_iff
  simp only [List.length_map, List.length_cons] at A hp ⊢
  obtain ⟨a0, A⟩ := A
  have A := fun q h => (at_get A q h).symm
  have ev := Val.exp_eval h L hl
  have vb : v.get M l < 2 ^ 40 := by have := Val.get_lt (M := M) h hl; have := hl.1; omega
  simp only [Fd.chk, Fd.Says]
  generalize v.get M l = o at ev vb ⊢
  refine wp_seq (wp_set (wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq ?_)))))
  rw [ev] at g ⊢
  have g : rd m .dw o = us.length := by simpa [Cnd.holds, cur, x, Exp.eval, R.set, h43, a0] using g
  have e45 : (Exp.add (x 43) cur).eval m (R.set l 44 o) = p + us.length := by
    simp only [Exp.eval, cur, x, set_ne (show 43 ≠ 44 by decide), h43, a0]; omega
  rw [e45]
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y, y ∉ [43, 44, 45] → l' y = l y) ∧ l' 45 = p + us.length ∧
    ∃ i ≤ us.length, l' 43 = p + i ∧ l' 44 = o + i ∧ ∀ q (h : q < us.length), q < i → (us[q] < l 33 ∧ HasRow m us[q]) ∧ rd m .dw (o + 1 + q) = nameAt m us[q])
    ⟨rfl, fun y hy => by simp at hy; simp [R.set, hy], by simp [R.set], 0, by omega, by simp [R.set, h43], by simp [R.set],
      fun q _ h => by omega⟩ ?_ ?_
  · rintro k _ m' l1 ⟨rfl, o1, b1, i, b2, b3, b4, b5⟩ hc
    have hc : l1 43 < l1 45 := hc
    have hi : i < us.length := by omega
    have e1 : (Exp.add (x 43) (c 1)).eval m' l1 = p + 1 + i := by simp only [Exp.eval, x, c, b3]; omega
    refine wp_seq (wp_set (wp_seq (wp_set (wp_need ?_))))
    rw [e1]
    have e2 : (Exp.add (x 44) (c 1)).eval m' (R.set l1 43 (p + 1 + i)) = o + 1 + i := by
      simp only [Exp.eval, x, c, set_ne (show 44 ≠ 43 by decide), b4]; omega
    rw [e2]
    rintro ⟨⟨g1, gr⟩, g2⟩
    have ec : cur.eval m' (R.set (R.set l1 43 (p + 1 + i)) 44 (o + 1 + i)) = us[i] := by simp [cur, x, Exp.eval, R.set, A i hi]
    have ev := nameNo_eval ec (by have := hu _ (List.getElem_mem hi); omega)
    have g1 : cur.eval m' (R.set (R.set l1 43 (p + 1 + i)) 44 (o + 1 + i)) < R.set (R.set l1 43 (p + 1 + i)) 44 (o + 1 + i) 33 := g1
    rw [ec, set_ne (by decide), set_ne (by decide), o1 33 (by decide)] at g1
    have g1 := And.intro g1 (ev.1.mp gr)
    simp only [Cnd.holds, ev.2] at g2
    simp only [x, Exp.eval, set_same] at g2
    refine ⟨rfl, fun y hy => ?_, by simp [R.set, b1], i + 1, hi, by simp [R.set]; omega, by simp [R.set]; omega, fun q h1 h2 => ?_⟩
    · have := o1 y hy; simp at hy; simp [R.set, hy, this]
    · by_cases hq : q = i
      · subst hq; exact ⟨g1, g2⟩
      · exact b5 q h1 (by omega)
  · rintro m' l1 ⟨rfl, o1, b1, i, b2, b3, b4, b5⟩ hc
    have hc : ¬ l1 43 < l1 45 := hc
    obtain rfl : i = us.length := by omega
    have it : items M o = us.map (nameAt m') := by
      have e : ∀ q, rd M .dw q = rd m' .dw q := fun q => (L.kept .dw (by decide) q).symm
      rw [items, e, g]
      refine List.ext_getElem (by simp) fun q h1 h2 => ?_
      have h2 := List.length_map (nameAt m') ▸ h2
      simpa [e] using (b5 q h2 h2).2
    have all : ∀ u ∈ us, u < l 33 ∧ HasRow m' u := fun u hu => by
      obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hu; exact (b5 q h1 h1).1
    refine step_ok (by rw [b3]; simp; omega) (by simpa using hp) ⟨?_, fun u hu => by
      rw [it] at hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact (name_of G L (all v hv).1 (all v hv).2).2⟩ fun y hy => o1 y (by simp; omega)
    simp only [Json.list?, namesOf, it, mapM_some_iff, List.map_map]
    exact List.map_congr_left fun u hu => (name_of G L (all u hu).1 (all u hu).2).1

theorem hints_ok (h : v.ok rs) (hrs : ∀ r ∈ rs, 50 ≤ r ∧ r < d) (E : Enc f hintT ws j) (h43 : l 43 = p)
    (A : At (rd m .dg) p ws) (hp : p + ws.length < 2 ^ 32) (L : Like M m) (hl : Small d rs l) :
    Ends Pr k ((Fd.hints v).chk d) (Past d p m l ws ((Fd.hints v).Says M τ d l j)) m l := by
  have e1 : (Exp.add (x 43) (c 1)).eval m l = p + 1 := by
    have : p < 2 ^ 32 := by omega
    simp only [Exp.eval, x, c, h43]; omega
  have ev : v.exp.eval m (R.set l 43 (p + 1)) = v.get M l := by
    have q : ∀ r ∈ rs, R.set l 43 (p + 1) r = l r := fun r hr => set_ne (by have := hrs r hr; omega)
    rw [Val.exp_eval (d := d) h L ⟨hl.1, hl.2.1, fun r hr => q r hr ▸ hl.2.2 r hr⟩, Val.get_congr h q]
  have fin : ws.length = 2 → (Fd.hints v).Says M τ d l j →
      Ends Pr k step (Past d p m l ws ((Fd.hints v).Says M τ d l j)) m (R.set l 43 (p + 1)) := fun h2 hS =>
    step_ok (by rw [set_same, h2]) hp hS fun y hy => set_ne (by omega)
  simp only [Fd.chk]
  refine wp_seq (wp_ite (fun g => wp_seq (wp_set (wp_need fun g1 => ?_))) fun g => wp_seq (wp_set (wp_need fun g1 => ?_)))
  all_goals
    rw [e1] at g1 ⊢
    simp only [Cnd.holds, is, cur, x, c, Exp.eval, h43, set_same, ev] at g g1
  · rcases hint_iff E with ⟨n, rfl, rfl, hn⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · refine fin rfl ?_
      rw [A.2.1, Nat.mod_eq_of_lt (by omega)] at g1
      simp [Fd.Says, g1, State.readHints, hintsOf, Json.nat?]
    · exact absurd (A.1.symm.trans g) (by decide)
    · exact absurd (A.1.symm.trans g) (by decide)
  · rcases hint_iff E with ⟨n, rfl, rfl, hn⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd A.1 g
    · refine fin rfl ?_
      rw [A.2.1] at g1; simp [Fd.Says, ← g1, State.readHints, hintsOf]
    · refine fin rfl ?_
      rw [A.2.1] at g1; simp [Fd.Says, ← g1, State.readHints, hintsOf]

theorem Val.word (h : v.ok rs) (h43 : l 43 = p) (L : Like M m) (hl : Small d rs l) {w : Nat} (A : At (rd m .dg) p [w]) :
    ((is v).holds m l ↔ w = v.get M l) ∧ v.exp.eval m l = v.get M l ∧ cur.eval m l = w := by
  have e := Val.exp_eval h L hl
  have e' : cur.eval m l = w := (cur_eval h43).trans A.1
  exact ⟨by simp only [is, Cnd.holds, e, e'], e, e'⟩

theorem term_ok (h : v.ok rs) (hrs : ∀ r ∈ rs, 50 ≤ r ∧ r < d) (E : Enc f .num ws j) (h43 : l 43 = p)
    (A : At (rd m .dg) p ws) (hp : p + ws.length < 2 ^ 32) (G : Good M m0 F n0 τ m l) (L : Like M m) (hl : Small d rs l) :
    Ends Pr k ((Fd.term v).chk d) (Past d p m l ws ((Fd.term v).Says M τ d l j)) m l := by
  obtain ⟨w, rfl, rfl, hw⟩ := E.num_iff
  have W := Val.word h h43 L hl A
  refine wp_seq (child_ok G.nodes (v := cur) (by rw [W.2.2]; omega) (by decide) fun l1 o1 _ T hT H => wp_seq (wp_need ?_))
  have q : ∀ r ∈ rs, l1 r = l r := fun r hr => o1 r (by have := hrs r hr; omega) (by have := hrs r hr; omega)
  rintro ⟨g1, g2⟩
  have g1 : l1 38 = v.exp.eval m l1 := g1
  have g2 : l1 38 < 2 ^ 30 := g2
  rw [Val.exp_eval (d := d) h L ⟨hl.1, hl.2.1, fun r hr => q r hr ▸ hl.2.2 r hr⟩, Val.get_congr h q] at g1
  rw [W.2.2] at hT
  have R := (L.symm.held g2 H).reps
  rw [g1] at R
  exact step_ok (by rw [o1 43 (by decide) (by decide), h43]; rfl) hp ⟨by rw [R.tree]; exact hT, g1 ▸ g2, R.wf⟩
    fun y hy => o1 y (by omega) (by omega)

mutual

theorem Fd.chk_ok (fd : Fd) {k d p : Nat} {rs ws : List Nat} {j : Json} {l : Loc} (h : fd.ok d rs) (hd : 50 ≤ d)
    (hrs : ∀ r ∈ rs, 50 ≤ r ∧ r < d) (E : Enc f fd.tm ws j) (h43 : l 43 = p) (A : At (rd m .dg) p ws)
    (hp : p + ws.length < 2 ^ 32) (G : Good M m0 F n0 τ m l) (L : Like M m) (hl : Small d rs l) :
    Ends Pr k (fd.chk d) (Past d p m l ws (fd.Says M τ d l j)) m l := by
  match fd with
  | .num v =>
    obtain ⟨w, rfl, rfl, hw⟩ := E.num_iff
    have W := Val.word h h43 L hl A
    exact word_ok h43 hp fun g => by rw [Fd.Says, W.1.mp g]
  | .name v =>
    obtain ⟨w, rfl, rfl, hw⟩ := E.num_iff
    have W := Val.word h h43 L hl A
    refine word_ok h43 hp fun g => ?_
    have ev := nameNo_eval W.2.2 (by omega)
    have g1 : (nameRow cur).eval m l = v.exp.eval m l := g.1
    have g2 : cur.eval m l < l 33 := g.2.1
    rw [ev.2, W.2.1] at g1
    rw [Fd.Says, ← g1]
    exact name_of G L (W.2.2 ▸ g2) (ev.1.mp g.2.2)
  | .proof v =>
    obtain ⟨w, rfl, rfl, hw⟩ := E.num_iff
    have W := Val.word h h43 L hl A
    refine word_ok h43 hp fun g => ?_
    have g2 : cur.eval m l < (l 30 + l 31) % 2 ^ 64 := g.2
    have few := G.nodes.few; have first := G.nodes.first
    rw [W.2.2] at g2
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((G.nodes.dense w).mpr (by omega))
    rw [Fd.Says, ← W.1.mp g.1]
    exact ⟨t, ht, ht⟩
  | .term v => exact term_ok h hrs E h43 A hp G L hl
  | .plain v =>
    refine wp_ite (fun g => ?_) fun g => ?_
    all_goals
      have ev := Val.exp_eval h L hl
      have g := g
      simp only [Cnd.holds, Exp.eval, c, ev] at g
    · refine wp_mono (term_ok h hrs E h43 A hp G L hl) fun _ _ q => ⟨q.mem, q.pos, ⟨fun _ => q.fact, fun a => absurd g (by omega)⟩, q.loc⟩
    · obtain ⟨w, rfl, rfl, hw⟩ := E.num_iff
      have W := Val.word h h43 L hl A
      refine word_ok h43 hp fun g1 => ?_
      have g2 : cur.eval m l < (l 30 + l 31) % 2 ^ 64 := g1.2
      have g3 : (cur.eval m l + 2 ^ 31) % 2 ^ 64 = v.exp.eval m l := g1.1
      have few := G.nodes.few; have first := G.nodes.first
      rw [W.2.2] at g2 g3
      rw [ev] at g3
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((G.nodes.dense w).mpr (by omega))
      exact ⟨fun a => absurd a g, fun _ => ⟨t, ht, by rw [show v.get M l - 2 ^ 31 = w by omega]; exact ht⟩⟩
  | .bit v b =>
    obtain ⟨w, rfl, hw⟩ := flag_word E
    have W := Val.word h h43 L hl A
    refine word_ok h43 hp fun g => ?_
    have g : (cur.eval m l + v.exp.eval m l / 2 ^ b % 2 ^ 1) % 2 ^ 64 = 1 := g
    rw [W.2.1, W.2.2] at g
    rw [Fd.Says, Nat.testBit_eq_decide_div_mod_eq]
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [decide_eq_true (by omega)]
    · rw [decide_eq_false (by omega)]
  | .safety v =>
    obtain ⟨w, rfl, hw, rfl⟩ := strs_iff E
    have W := Val.word h h43 L hl A
    refine word_ok h43 hp fun g => ?_
    have g : v.exp.eval m l % 2 ^ 2 = (cur.eval m l + cur.eval m l / 2 ^ 1) % 2 ^ 64 := g
    rw [W.2.1, W.2.2] at g
    rw [Fd.Says, safetyOfBits, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hw : w < 3 := hw
    match w, hw with
    | 0, _ => rw [decide_eq_false (p := _ / 2 ^ 1 % 2 = 1) (by omega), decide_eq_false (p := _ / 2 ^ 0 % 2 = 1) (by omega)]; exact ⟨rfl, id⟩
    | 1, _ => rw [decide_eq_false (p := _ / 2 ^ 1 % 2 = 1) (by omega), decide_eq_true (p := _ / 2 ^ 0 % 2 = 1) (by omega)]; exact ⟨rfl, fun _ => rfl⟩
    | 2, _ => rw [decide_eq_true (p := _ / 2 ^ 1 % 2 = 1) (by omega), decide_eq_true (p := _ / 2 ^ 0 % 2 = 1) (by omega)]; exact ⟨rfl, id⟩
  | .kind v =>
    obtain ⟨w, rfl, hw, rfl⟩ := strs_iff E
    have W := Val.word h h43 L hl A
    refine word_ok h43 hp fun g => ?_
    rw [Fd.Says, ← W.1.mp g]
    have hw : w < 4 := hw
    match w, hw with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, by decide⟩
  | .hints v => exact hints_ok h hrs E h43 A hp L hl
  | .names v => exact names_ok h hrs E h43 A hp G L hl
  | .rows b n ts ms =>
    simp only [Fd.ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hd2, hb⟩, hn⟩, ht⟩, hms⟩ := h
    have hd2 : d < 100 := of_decide_eq_true hd2
    obtain ⟨us, js, rfl, rfl, E1⟩ := Enc.list_iff E
    obtain ⟨wss, rfl, wl, E2⟩ := E1.split
    have nb := Val.get_lt (M := M) hb hl
    have W := Val.word hn h43 L hl (w := js.length) ⟨A.1, trivial⟩
    have eb := Val.exp_eval hb L hl
    have A' := fun i => at_flatten (i := i) A.2
    simp only [List.length_cons] at hp ⊢
    have jl : js.length < 2 ^ 32 := A.1 ▸ rd_lt m .dg p
    simp only [Fd.chk]
    refine wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_))))))
    have g0 := W.1.mp g
    rw [eb]
    generalize hB : b.get M l = B at nb ⊢
    have e1 : (Exp.add (x d) cur).eval m (R.set l d B) = B + js.length := by
      simp only [Exp.eval, cur, x, set_same, set_ne (show 43 ≠ d by omega), h43, A.1]; omega
    rw [e1]
    have e2 : (Exp.add (x 43) (c 1)).eval m (R.set (R.set l d B) (d + 1) (B + js.length)) = p + 1 := by
      simp only [Exp.eval, x, c, set_ne (show 43 ≠ d by omega), set_ne (show 43 ≠ d + 1 by omega), h43]; omega
    rw [e2]
    refine wp_loop (fun m' l' => m = m' ∧ (∀ y, y < 36 ∨ y = 40 ∨ 50 ≤ y ∧ y < d → l' y = l y) ∧ l' (d + 1) = B + js.length ∧
      ∃ i ≤ js.length, l' d = B + i ∧ l' 43 = p + 1 + (wss.take i).flatten.length ∧ ∀ q (h : q < js.length), q < i →
        (∀ t ∈ ts, t.holds M (R.set l d (B + q))) ∧ ∃ kvs, js[q] = .obj kvs ∧ ms.Says M τ (d + 2) (R.set l d (B + q)) kvs)
      ⟨rfl, fun y hy => by rw [set_ne (by omega), set_ne (by omega), set_ne (by omega)],
        by rw [set_ne (by omega), set_same], 0, by omega, by rw [set_ne (by omega), set_ne (by omega), set_same]; rfl,
        by rw [set_same]; simp, fun q _ h => by omega⟩ ?_ ?_
    · rintro k _ _ l1 ⟨rfl, o1, b1, i, b2, b3, b4, b5⟩ hc
      have hc : l1 d < l1 (d + 1) := hc
      have hi : i < js.length := by omega
      have sr : ∀ r ∈ d :: rs, l1 r = R.set l d (B + i) r := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [b3, set_same]
        · have := hrs r hr; rw [o1 r (by omega), set_ne (by omega)]
      have hl1 : Small (d + 2) (d :: rs) l1 := ⟨by omega, by omega, fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · have := hrs r hr; rw [o1 r (by omega)]; exact Nat.lt_of_lt_of_le (hl.2.2 r hr) (Nat.mul_le_mul_right _ (Nat.le_add_right d 2))⟩
      obtain ⟨kvs, hk, E3⟩ := (E2 i (wl ▸ hi) hi).obj_iff
      have sz := flatten_take (wl ▸ hi)
      have sz' := flatten_le wss (i + 1)
      refine wp_seq (tests_ok L hl1 ht fun T => wp_seq (wp_mono (Fds.chk_ok ms hms (by omega) (fun r hr => ?_) E3 b4 (A' i (wl ▸ hi))
        (by omega) (G.locals fun y hy => o1 y (by omega)) L hl1) ?_))
      · rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · have := hrs r hr; omega
      · rintro _ l2 ⟨rfl, p2, s2, o2⟩
        have e3 : (Exp.add (x d) (c 1)).eval m l2 = B + (i + 1) := by
          simp only [Exp.eval, x, c, o2 d (by omega), b3]; omega
        refine wp_set ?_
        rw [e3]
        refine ⟨rfl, fun y hy => by rw [set_ne (by omega), o2 y (by omega), o1 y hy],
          by rw [set_ne (by omega), o2 (d + 1) (by omega), b1], i + 1, hi, set_same, by rw [set_ne (by omega), p2]; omega,
          fun q h1 h2 => ?_⟩
        by_cases hq : q = i
        · subst hq
          exact ⟨fun t h => by have := T t h; rwa [Test.holds, Val.get_congr (List.all_eq_true.mp ht t h) sr] at this,
            kvs, hk, ms.says_congr hms (fun r hr => (sr r hr).symm) s2⟩
        · exact b5 q h1 (by omega)
    · rintro _ l1 ⟨rfl, o1, b1, i, b2, b3, b4, b5⟩ hc
      have hc : ¬ l1 d < l1 (d + 1) := hc
      obtain rfl : i = js.length := by omega
      refine ⟨rfl, by rw [b4, ← wl, List.take_length, List.length_cons]; omega, ?_, o1⟩
      rw [Fd.Says, hB]
      exact ⟨js, rfl, g0, fun q h => b5 q h h⟩

theorem Fds.chk_ok (ms : Fds) {k d p : Nat} {rs ws : List Nat} {kvs : List (String × Json)} {l : Loc} (h : ms.ok d rs)
    (hd : 50 ≤ d) (hrs : ∀ r ∈ rs, 50 ≤ r ∧ r < d) (E : EncM f ms.tm ws kvs) (h43 : l 43 = p) (A : At (rd m .dg) p ws)
    (hp : p + ws.length < 2 ^ 32) (G : Good M m0 F n0 τ m l) (L : Like M m) (hl : Small d rs l) :
    Ends Pr k (ms.chk d) (Past d p m l ws (ms.Says M τ d l kvs)) m l := by
  match ms with
  | .last key fd =>
    obtain ⟨j, E1, rfl⟩ := EncM.last_iff E
    refine wp_mono (Fd.chk_ok fd h hd hrs E1 h43 A hp G L hl) ?_
    rintro m' l' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, ⟨j, by simp only [String.ofList_toList], h3⟩, h4⟩
  | .more key fd ms =>
    simp only [Fds.ok, Bool.and_eq_true] at h
    obtain ⟨ws1, ws2, j, js, rfl, E1, E2, rfl⟩ := EncM.more_iff E
    rw [at_append] at A
    rw [List.length_append] at hp
    refine wp_seq (wp_mono (Fd.chk_ok fd h.1 hd hrs E1 h43 A.1 (by omega) G L hl) ?_)
    rintro _ l' ⟨rfl, h2, h3, h4⟩
    have q : ∀ r ∈ rs, l' r = l r := fun r hr => h4 r (.inr (.inr (hrs r hr)))
    refine wp_mono (Fds.chk_ok ms h.2 hd hrs E2 h2 A.2 (by omega) (G.locals fun y hy => h4 y (.inl hy)) L
      ⟨hl.1, hl.2.1, fun r hr => q r hr ▸ hl.2.2 r hr⟩) ?_
    rintro _ l2 ⟨rfl, h5, h6, h7⟩
    exact ⟨rfl, by rw [h5, List.length_append]; omega, ⟨j, js, by simp only [String.ofList_toList], h3,
      ms.says_congr h.2 (fun r hr => (q r hr).symm) h6⟩, fun y hy => (h7 y hy).trans (h4 y hy)⟩

end

end Soulgem.Reader
