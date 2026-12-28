module

public import Soulgem.Checker.Read.Lits
public import Soulgem.Checker.Read.Same

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' : Mem} {l l' : Loc} {F n0 p0 : Nat} {σ τ : State} {M : Mem} {q : Tm → Option Fn}
  {cs : List Char} {t : Tm} {s s' : Stmt}

structure Upto (M m0 : Mem) (p0 F n0 : Nat) (σ : State) (cs : List Char) (τ : State) (m : Mem) (l : Loc) :
    Prop where
  text : Has m0 p0 cs
  pos : l 40 = p0 + (bytes cs).length
  cut : ∀ t, lines (cs ++ t) = lines cs ++ lines t
  read : ReadsBy (cells M) σ (lines cs) τ
  good : Good M m0 F n0 τ m l

/-- Locals 20 to 22 are guesses, 25 to 33 count. -/
def Stays (l l' : Loc) : Prop := ∀ y, y < 20 ∨ y = 23 ∨ y = 24 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 → l' y = l y

structure Line (M m0 : Mem) (s : Stmt) : Prop where
  run : ∀ {Pr} [Procs Pr] {k p0 F n0 σ cs τ m l}, Upto M m0 p0 F n0 σ cs τ m l →
    l 40 < high → Ends Pr k s (fun m' l' => (∃ cs τ, Upto M m0 p0 F n0 σ cs τ m' l') ∧ Stays l l') m l

def lineWith (g : Stmt) (q : Tm → Option Fn) (t : Tm) (b : Stmt) : Stmt := .set 41 (c 0) ;; g ;; t.gen q 50 ;; g ;; lit ['\n'] ;; b
def lineOf (q : Tm → Option Fn) (t : Tm) (b : Stmt) : Stmt := lineWith .skip q t b

theorem Good.scratch (G : Good M m0 F n0 τ m l) (hm : ∀ c i, c ≠ .dg → rd m' c i = rd m c i) (h : ∀ y, y < 36 → l' y = l y) :
    Good M m0 F n0 τ m' l' :=
  { G.locals h with nodes := G.nodes.frame hm ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩ }

def LongBy (R : State → Json → State → Prop) (M : Mem) (t : Tm) (s : Stmt) : Prop := ∀ {Pr k m0 F n0 τ m l ws j}, Enc (src m) t ws j → At (rd m .dg) 0 ws →
  ws.length < 2 ^ 32 → Good M m0 F n0 τ m l → Like M m → Ends Pr k s (fun m' l' => ∃ τ', R τ j τ' ∧
    Good M m0 F n0 τ' m' l' ∧ ∀ y, y < 20 ∨ y = 23 ∨ y = 24 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 ∨ y = 40 → l' y = l y) m l

abbrev Long (M : Mem) : Tm → Stmt → Prop := LongBy (fun τ j τ' => Short.readLine τ j = some τ') M

theorem Long.with {g : Stmt} [Chosen q] (hg : ∀ {Pr} [Procs Pr], Skips Pr g) (hb : LongBy (Follows (cells M)) M t s) (hok : t.ok) (hs : t.size + 1 < high) : Line M m0 (lineWith g q t s) := by
  refine ⟨fun {Pr} _ {k p0 F n0 σ cs τ m l} U hp => ?_⟩
  have hh : high = 2 ^ 31 := rfl
  have b1 : (bytes ['\n']).length = 1 := bytes_one (by decide)
  refine wp_seq (wp_set ?_)
  generalize hl0 : R.set l 41 _ = l0
  have l41 : l0 41 = 0 := by subst hl0; exact set_same
  have lne : ∀ y, y ≠ 41 → l0 y = l y := fun y hy => by subst hl0; exact set_ne hy
  have l40 := lne 40 (by decide)
  have room : Room (t.size + 1) l0 := by constructor <;> omega
  refine wp_seq (hg (Step.refl 50 m l0) fun l1 w1 g1 _ S0 => ?_)
  refine wp_seq ((gen_ok hok).part S0 (Nat.le_refl _) (room.mono (by omega)) ?_)
  intro m1 l1 cs2 ws ⟨j, ⟨T, nl⟩, E⟩ S _
  refine wp_seq (hg S fun l1 w2 g2 _ S => ?_)
  refine wp_seq (wp_lit S (room.mono (by omega)) fun l2 _ S2 => ?_)
  simp only [List.nil_append] at S2
  obtain ⟨cs1, hc1⟩ : ∃ cs1, cs1 = w1 ++ cs2 ++ w2 := ⟨_, rfl⟩
  rw [← hc1] at S2
  have nl : '\n' ∉ cs1 := by simp [hc1, nl, g1.2, g2.2]
  have tx : rd m1 .tx = rd m .tx := S2.text_eq
  have tx0 : rd m .tx = rd m0 .tx := funext fun i => U.good.nodes.kept .tx (by decide) i
  have G1 := U.good.scratch (m' := m1) (l' := l2) (fun c i h => S2.mem c i (.inl h))
    fun y hy => (S2.loc y (.inl (by omega))).trans (lne y (by omega))
  refine wp_mono (hb (S2.src_eq ▸ E) (l41 ▸ S2.out) (by have := S2.size.2; have := S2.top; omega) G1 (G1.nodes.like.trans U.good.like)) ?_
  rintro m' l' ⟨τ', hj, G', o⟩
  have hl : ∀ t, lines ((cs ++ (cs1 ++ ['\n'])) ++ t) = lines cs ++ cs1 :: lines t := fun t => by
    rw [show (cs ++ (cs1 ++ ['\n'])) ++ t = cs ++ (cs1 ++ '\n' :: t) by simp, U.cut, lines_line nl]
  have hl0' : lines (cs ++ (cs1 ++ ['\n'])) = lines cs ++ [cs1] := by simpa [lines] using hl []
  refine ⟨⟨cs ++ (cs1 ++ ['\n']), τ', has_append.mpr ⟨U.text, ?_⟩, ?_, fun t => by rw [hl t, hl0']; simp, ?_, G'⟩,
    fun y hy => ?_⟩
  · have := S2.text
    rwa [l40, U.pos, Has, tx0] at this
  · rw [o 40 (by omega), S2.pos, l40, U.pos, bytes_append cs, List.length_append]; omega
  · rw [hl0']; exact .append (fun σ₀ R => let ⟨τ₀, h, R'⟩ := hj σ₀ R; ⟨τ₀, ⟨j, τ₀, hc1 ▸ .pad g1.1 T g2.1, h, rfl⟩, R'⟩) U.read
  · rw [o y (by omega), S2.loc y (.inl (by omega)), lne y (by omega)]

theorem Long.line [Chosen q] (hM : cells M 0 ≠ 2) (hb : Long M t s) (hok : t.ok) (hs : t.size + 1 < high) : Line M m0 (lineOf q t s) :=
  Long.with skips_skip (fun E A hw G L => wp_mono (hb E A hw G L) fun _ _ ⟨τ', h, r⟩ => ⟨τ', (Alike.refl (κ := .plain) _ hM).follows h, r⟩) hok hs

theorem Body.long (hb : Body t s) : Long M t s :=
  fun E A _ G _ => wp_mono (hb E A G) fun _ _ ⟨τ', h1, h2, h3⟩ => ⟨τ', h1, h2, fun y hy => h3 y (by omega)⟩

theorem Body.line [Chosen q] (hM : cells M 0 ≠ 2) (hb : Body t s) (hok : t.ok) (hs : t.size + 1 < high) : Line M m0 (lineOf q t s) :=
  Long.line hM (Body.long hb) hok hs

theorem Long.free (hb : Long M t s) (hd : t.distinct) (hok : t.free.ok) (hs : t.free.size + 1 < high) : Line M m0 (lineWith gap Tm.fn? t.free s) := by
  refine Long.with skips_gap (fun E A hw G L => ?_) hok hs
  obtain ⟨j, E', S⟩ := Tm.free_enc t hd .plain E
  exact wp_mono (hb E' A hw G L) fun _ _ ⟨τ', h, r⟩ => ⟨τ', L.cells ▸ S.follows h, r⟩

theorem Line.ite {c : Cnd} (h : Line M m0 s) (h' : Line M m0 s') : Line M m0 (.ite c s s') :=
  ⟨fun U hp => wp_ite (fun _ => h.run U hp) fun _ => h'.run U hp⟩

theorem Line.refuse : Line M m0 .refuse := ⟨fun _ _ => wp_refuse trivial⟩

def leave : Stmt := .set 36 (c 1) ;; .skip

/-- Tests on the first bytes need no proof: a wrong choice is refused. -/
def starts (s : String) : Cnd := same 0 (bytes s.toList)

def after (g : Nat) (s : String) : Cnd :=
  .eq (.text s.length (.add P (.add (x g) (c 6)))) (c (lanes (bytes s.toList)))

def digits (g : Nat) : Stmt :=
  .loop (.lt (.sub (.load .tx (.add P (.add (x g) (c 6)))) (c 48)) (c 10)) (.set g (.add (x g) (c 1)))

theorem Body.free (hb : Body t s) (hd : t.distinct) (hok : t.free.ok) (hs : t.free.size + 1 < high) : Line M m0 (lineWith gap Tm.fn? t.free s) :=
  Long.free (Body.long hb) hd hok hs

theorem Line.guess {g : Stmt} {a b : Nat} (hg : g.sets a b) (hab : 20 ≤ a ∧ b ≤ 23 ∨ 36 ≤ a ∧ b ≤ 40 ∨ 50 ≤ a) (h : Line M m0 s) : Line M m0 (g ;; s) := by
  refine ⟨fun {Pr} _ {k p0 F n0 σ cs τ m l} U hp => wp_seq (wp_mono (sets_ok hg) ?_)⟩
  rintro m l' ⟨rfl, o⟩
  have U' : Upto M m0 p0 F n0 σ cs τ m l' := { U with
    pos := by rw [o 40 (by omega)]; exact U.pos
    good := by
      have G := U.good
      exact ⟨G.nodes.frame (fun _ _ _ => rfl) ⟨o _ (by omega), o _ (by omega), o _ (by omega)⟩,
        by rw [o 33 (by omega)]; exact G.names, by rw [o 26 (by omega)]; exact G.levels,
        by rw [o 26 (by omega)]; exact G.bounds,
        by rw [o 26 (by omega)]; exact G.levelsOk, by rw [o 25 (by omega)]; exact G.decls, G.like⟩ }
  refine wp_mono (h.run U' (by rw [o 40 (by omega)]; exact hp)) ?_
  rintro m2 l2 ⟨e, o'⟩
  exact ⟨e, fun y hy => (o' y hy).trans (o y (by omega))⟩

theorem Line.leave : Line M m0 leave :=
  .guess (a := 36) (b := 37) (by decide) (.inr (by decide)) ⟨fun U _ => wp_skip ⟨⟨_, _, U⟩, fun _ _ => rfl⟩⟩

def oneLine (rest : Stmt) : Stmt :=
  .ite (starts "{\"app") (lineOf inline appT (pair 0 2 1 0 (.eq P P)))
  (.ite (starts "{\"for") (lineOf inline piT (pair 2 4 3 1 (known 2)))
  (.ite (starts "{\"ie\"") (digits 22 ;;
    .ite (after 22 ",\"lam") (lineOf inline lamT (pair 1 0 4 2 (known 3)))
    (.ite (after 22 ",\"let") (lineOf inline letT letB)
    (.ite (after 22 ",\"pro") (lineOf inline projT projB)
    (.ite (after 22 ",\"sor") (lineOf inline sortT sortB)
    (.ite (after 22 ",\"str") (lineOf inline strT (strB .tx (out 1) (out 2)))
    (.ite (after 22 ",\"nat") (lineOf inline natT natB) .refuse))))))
  (.ite (starts "{\"in\"") (digits 21 ;;
    .ite (after 21 ",\"str") (lineOf inline strNameT (strNameB .tx (out 2) (out 3))) (lineOf inline numNameT numNameB))
  (.ite (starts "{\"con") (lineOf inline constT constB)
  (.ite (starts "{\"bva") (lineOf inline bvarT bvarB)
  (.ite (starts "{\"il\"") (digits 20 ;;
    .ite (after 20 ",\"suc") (lineOf inline succT succB)
    (.ite (after 20 ",\"par") (lineOf inline paramT paramB)
    (.ite (after 20 ",\"max") (lineOf inline (twoT "max") (twoB 2)) (lineOf inline (twoT "imax") (twoB 3)))))
  (.ite (starts "{\"byt") (lineOf inline bytesT (bytesB .tx 2 (out 0) (out 1))) rest)))))))

theorem oneLine_ok (hM : cells M 0 ≠ 2) (h : Line M m0 s) : Line M m0 (oneLine s) := by
  have i (g) (hg : (digits g).sets 20 23) {s} := Line.guess (M := M) (m0 := m0) (s := s) hg (.inl (by decide))
  refine .ite (app_body.line hM ?_ ?_) (.ite (pi_body.line hM ?_ ?_) (.ite (i 22 (by decide) (.ite (lam_body.line hM ?_ ?_)
    (.ite (let_body.line hM ?_ ?_) (.ite (proj_body.line hM ?_ ?_) (.ite (sort_body.line hM ?_ ?_) (.ite (str_body.line hM ?_ ?_)
    (.ite (nat_body.line hM ?_ ?_) .refuse)))))))
    (.ite (i 21 (by decide) (.ite (strName_body.line hM ?_ ?_) (numName_body.line hM ?_ ?_)))
    (.ite (const_body.line hM ?_ ?_) (.ite (bvar_body.line hM ?_ ?_) (.ite (i 20 (by decide) (.ite (succ_body.line hM ?_ ?_)
    (.ite (param_body.line hM ?_ ?_) (.ite (Body.line hM (two_body (.inl ⟨rfl, rfl⟩)) ?_ ?_) (Body.line hM (two_body (.inr ⟨rfl, rfl⟩)) ?_ ?_)))))
    (.ite (bytes_body.line hM ?_ ?_) h))))))) <;> decide

def choose (e : Stmt) : Nat → List (String × Tm × Stmt) → Stmt
  | _, [] => e
  | i, (_, t, s) :: ts => .ite (.eq (x (at1 60 i)) (c 0)) (choose e (i + 1) ts) (lineWith gap Tm.fn? t.free s)

def anyLine (e : Stmt) (ts : List (String × Tm × Stmt)) : Stmt :=
  .set 61 P ;; blanks 60 ;; .set 60 (x 61) ;; scan 60 (ts.map (·.1.toList)) ;; choose e 0 ts

theorem anyLine_ok {ts : List (String × Tm × Stmt)} {e : Stmt} (he : Line M m0 e)
    (h : ∀ x ∈ ts, Line M m0 (lineWith gap Tm.fn? x.2.1.free x.2.2)) : Line M m0 (anyLine e ts) := by
  refine .guess (a := 60) (b := 62) (by decide) (.inr (by decide)) (.guess (a := 60) (b := 62) (by decide) (.inr (by decide))
    (.guess (a := 60) (b := 62) (by decide) (.inr (by decide)) (.guess (scan_only 60 _) (.inr (.inr (by decide))) ?_)))
  generalize 0 = i
  induction ts generalizing i with
  | nil => exact he
  | cons x ts ih => exact .ite (ih (fun x hx => h x (by simp [hx])) _) (h x (by simp))

def freeForm : Exp := .load .rc (c (2 ^ 31))

def runLines (s s' : Stmt) : Stmt :=
  .loop (.lt P (x 34)) (.set 36 freeForm ;; .loop (.and (.lt P (x 34)) (.eq (x 36) (c 0))) s ;; .ite (.lt P (x 34)) s' .skip) ;;
  need (.eq P (x 34))

theorem runLines_ok [Procs Pr] (h : cells M 0 ≠ 2 → Line M m0 s) (h' : Line M m0 s') (U : Upto M m0 p0 F n0 σ cs τ m l) (he : l 34 ≤ high) :
    Ends Pr k (runLines s s') (fun m' l' => (∃ cs τ, Upto M m0 p0 F n0 σ cs τ m' l') ∧ l' 40 = l 34 ∧ Stays l l') m l := by
  let J : Mem → Loc → Prop := fun m' l' => (∃ cs τ, Upto M m0 p0 F n0 σ cs τ m' l') ∧ Stays l l'
  have step : ∀ {k s m1 l1}, Line M m0 s → J m1 l1 → l1 40 < l1 34 → Ends Pr k s J m1 l1 := by
    rintro k s m1 l1 h ⟨⟨cs, τ, U⟩, o⟩ hc
    refine wp_mono (h.run U (by rw [o 34 (by omega)] at hc; omega)) ?_
    rintro m2 l2 ⟨U, o'⟩
    exact ⟨U, fun y hy => (o' y hy).trans (o y hy)⟩
  refine wp_seq (wp_mono (wp_loop J ⟨⟨_, _, U⟩, fun _ _ => rfl⟩ ?_ fun _ _ h _ => h) ?_)
  · rintro k _ m1 l1 ⟨⟨cs, τ, U⟩, o⟩ _
    have o' : ∀ {v} y, y ≠ 36 → R.set l1 36 v y = l1 y := fun y hy => set_ne hy
    refine wp_seq (wp_set (wp_seq (wp_mono (wp_loop (fun m' l' => J m' l' ∧ (cells M 0 = 2 → l' 36 = 2)) ⟨⟨⟨cs, τ, { U with
      pos := by rw [o' 40 (by decide)]; exact U.pos
      good := U.good.scratch (fun _ _ _ => rfl) fun y hy => o' y (by omega) }⟩, fun y hy => (o' y (by omega)).trans (o y hy)⟩, fun h2 => ?_⟩
      (fun k _ m2 l2 j hc => ?_) fun _ _ j _ => j.1) ?_)))
    · rw [set_same]; exact (congrFun (U.good.nodes.like.trans U.good.like).cells 0).trans h2
    · have h2 : cells M 0 ≠ 2 := fun e => by have h1 : l2 36 = 0 := hc.2; rw [j.2 e] at h1; exact absurd h1 (by decide)
      exact wp_mono (step (h h2) j.1 hc.1) fun _ _ j => ⟨j, fun e => absurd e h2⟩
    exact fun m2 l2 j => wp_ite (fun hc => step h' j hc) fun _ => wp_skip j
  rintro m' l' ⟨⟨cs, τ, U⟩, o⟩
  refine wp_need fun h1 => ?_
  have h1 : l' 40 = l' 34 := h1
  exact ⟨⟨cs, τ, U⟩, h1.trans (o 34 (by omega)), o⟩

end Soulgem.Reader
