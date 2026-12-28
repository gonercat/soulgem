module

public import Soulgem.Rules.LeanRules

/-! Sets of tokens. A function is a set of finite pieces of its graph; its arguments are a value and a label, the set of
closing terms equal to the argument. `R a x c` retracts the value `x` of an element with label `c` onto the type `a`. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules
open Lean (Name)

abbrev Lab := Term → Prop
abbrev PairLab := Term → Term → Prop
abbrev ArgLab := List Level → List Term → Prop

inductive Kind | prop | data | struct
  deriving DecidableEq

inductive Tok
  | srt (n : Nat)
  | lvl (n : Nat)
  | pi (L : PairLab)
  | dom (t : Tok)
  | cod (bs : List Tok) (d : Lab) (t : Tok)
  | ind (k : Kind) (c : Name) (M : ArgLab)
  | scod (i : Nat) (bs : List Tok) (d : Lab) (t : Tok)
  | fn (bs : List Tok) (d : Lab) (t : Tok)
  | tag (c : Name)
  | fld (i : Nat) (t : Tok)
  | fldLab (i : Nat) (l : Lab)

abbrev D := Tok → Prop

theorem D.ext {x y : D} (h : ∀ t, x t ↔ y t) : x = y := funext fun t => propext (h t)

def bot : D := fun _ => False
def fin (bs : List Tok) : D := fun t => t ∈ bs
def Sub (x y : D) : Prop := ∀ t, x t → y t

/-- Finitary: a token of the result uses finitely many tokens of the argument. -/
def Cont (f : D → D) : Prop := ∀ X t, f X t ↔ ∃ bs, Sub (fin bs) X ∧ f (fin bs) t

theorem Cont.mono {f : D → D} (h : Cont f) {X Y : D} (hs : Sub X Y) : Sub (f X) (f Y) := fun t ht =>
  let ⟨bs, h1, h2⟩ := (h X t).1 ht; (h Y t).2 ⟨bs, fun t h => hs t (h1 t h), h2⟩

theorem cont_of {f : D → D} (hm : ∀ {X Y : D}, Sub X Y → Sub (f X) (f Y)) (h : ∀ X t, f X t → ∃ bs, Sub (fin bs) X ∧ f (fin bs) t) : Cont f :=
  fun X t => ⟨h X t, fun ⟨_, h1, h2⟩ => hm h1 t h2⟩

theorem cont_const {x : D} : Cont fun _ => x := fun _ _ => ⟨fun h => ⟨[], nofun, h⟩, fun ⟨_, _, h⟩ => h⟩
theorem cont_id : Cont fun X => X := fun _ t => ⟨fun h => ⟨[t], fun _ h' => List.mem_singleton.1 h' ▸ h, .head _⟩, fun ⟨_, h, h'⟩ => h t h'⟩

/-- Finitely many tokens of a finitary result use finitely many tokens of the argument. -/
theorem Cont.fin {f : D → D} (h : Cont f) {X : D} {ts : List Tok} (hs : Sub (Inj.fin ts) (f X)) : ∃ bs, Sub (Inj.fin bs) X ∧ Sub (Inj.fin ts) (f (Inj.fin bs)) := by
  induction ts with
  | nil => exact ⟨[], nofun, nofun⟩
  | cons t ts ih =>
    obtain ⟨b1, h1, h2⟩ := ih fun u hu => hs u (.tail _ hu)
    obtain ⟨b2, h3, h4⟩ := (h X t).1 (hs t (.head _))
    refine ⟨b1 ++ b2, fun u hu => (List.mem_append.1 hu).elim (h1 u) (h3 u), fun u hu => ?_⟩
    cases hu with
    | head => exact h.mono (fun u hu => List.mem_append_right _ hu) _ h4
    | tail _ hu => exact h.mono (fun u hu => List.mem_append_left _ hu) _ (h2 u hu)

/-- A finitary function of two finitary arguments. -/
theorem Cont.comp₂ {g : D → D → D} (h1 : ∀ Y, Cont fun X => g X Y) (h2 : ∀ X, Cont fun Y => g X Y) {f f' : D → D} (hf : Cont f) (hf' : Cont f') :
    Cont fun X => g (f X) (f' X) := by
  refine cont_of (fun hs t ht => (h2 _).mono (hf'.mono hs) _ ((h1 _).mono (hf.mono hs) _ ht)) fun X t ht => ?_
  obtain ⟨b1, h3, h4⟩ := (h1 _ _ _).1 ht
  obtain ⟨b2, h5, h6⟩ := (h2 _ _ _).1 h4
  obtain ⟨c1, h7, h8⟩ := hf.fin h3
  obtain ⟨c2, h9, h10⟩ := hf'.fin h5
  refine ⟨c1 ++ c2, fun u hu => (List.mem_append.1 hu).elim (h7 u) (h9 u), ?_⟩
  refine (h2 _).mono (fun u hu => hf'.mono (fun u hu => List.mem_append_right _ hu) _ (h10 u hu)) _ ?_
  exact (h1 _).mono (fun u hu => hf.mono (fun u hu => List.mem_append_left _ hu) _ (h8 u hu)) _ h6

theorem Cont.comp {g f : D → D} (h : Cont g) (hf : Cont f) : Cont fun X => g (f X) :=
  Cont.comp₂ (g := fun X _ => g X) (fun _ => h) (fun _ => cont_const) hf hf

theorem cont_and {p : D → Prop} {f : D → D} (hp : Cont fun X _ => p X) (hf : Cont f) : Cont fun X t => p X ∧ f X t :=
  Cont.comp₂ (g := fun P Y t => P (.srt 0) ∧ Y t) (f := fun X _ => p X)
    (fun Y => cont_of (fun hs _ h => ⟨hs _ h.1, h.2⟩) fun X t h => ⟨[.srt 0], fun _ h' => List.mem_singleton.1 h' ▸ h.1, .head _, h.2⟩)
    (fun P => cont_of (fun hs _ h => ⟨h.1, hs _ h.2⟩) fun X t h => ⟨[t], fun _ h' => List.mem_singleton.1 h' ▸ h.2, h.1, .head _⟩) hp hf

theorem cont_or {f g : D → D} (hf : Cont f) (hg : Cont g) : Cont fun X t => f X t ∨ g X t :=
  Cont.comp₂ (g := fun X Y t => X t ∨ Y t)
    (fun Y => cont_of (fun hs _ h => h.imp_left (hs _)) fun X t h => h.elim (fun h => ⟨[t], fun _ h' => List.mem_singleton.1 h' ▸ h, .inl (.head _)⟩) fun h => ⟨[], nofun, .inr h⟩)
    (fun P => cont_of (fun hs _ h => h.imp_right (hs _)) fun X t h => h.elim (fun h => ⟨[], nofun, .inl h⟩) fun h => ⟨[t], fun _ h' => List.mem_singleton.1 h' ▸ h, .inr (.head _)⟩) hf hg

theorem cont_exists {ι : Sort _} {f : ι → D → D} (hf : ∀ i, Cont (f i)) : Cont fun X t => ∃ i, f i X t :=
  cont_of (fun hs _ ⟨i, h⟩ => ⟨i, (hf i).mono hs _ h⟩) fun X t ⟨i, h⟩ => let ⟨bs, h1, h2⟩ := (hf i X t).1 h; ⟨bs, h1, i, h2⟩

/-- The tokens of `X` that `g` sends to a token of the result. -/
theorem cont_read {g : Tok → Tok} : Cont fun X t => X (g t) :=
  cont_of (fun hs _ h => hs _ h) fun _ t h => ⟨[g t], fun _ h' => List.mem_singleton.1 h' ▸ h, .head _⟩

theorem cont_has {u : Tok} : Cont fun X _ => X u := cont_read (g := fun _ => u)

/-! ### Coherence -/

/-- The shapes of types exclude each other. -/
def head : Tok → Nat
  | .srt _ => 1
  | .pi _ | .dom _ | .cod .. => 2
  | .ind .. | .scod .. => 3
  | _ => 0

/-- Two tokens can be parts of one value. -/
def Co : Tok → Tok → Prop
  | .srt n, .srt m => n = m
  | .lvl n, .lvl m => n = m
  | .pi L, .pi L' => L = L'
  | .dom t, .dom t' => Co t t'
  | .cod bs d t, .cod bs' d' t' => d = d' → (∀ x ∈ bs ++ bs', ∀ y ∈ bs ++ bs', Co x y) → Co t t'
  | .ind k c M, .ind k' c' M' => k = k' ∧ c = c' ∧ M = M'
  | .scod i bs d t, .scod i' bs' d' t' => i = i' → d = d' → (∀ x ∈ bs ++ bs', ∀ y ∈ bs ++ bs', Co x y) → Co t t'
  | .fn bs d t, .fn bs' d' t' => d = d' → (∀ x ∈ bs ++ bs', ∀ y ∈ bs ++ bs', Co x y) → Co t t'
  | .tag c, .tag c' => c = c'
  | .fld i t, .fld i' t' => i = i' → Co t t'
  | .fldLab i l, .fldLab i' l' => i = i' → l = l'
  | t, t' => head t = head t' ∨ head t = 0 ∨ head t' = 0
termination_by t t' => max (sizeOf t) (sizeOf t')
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    rename_i hx hy
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy <;>
      have h1 := List.sizeOf_lt_of_mem hx <;> have h2 := List.sizeOf_lt_of_mem hy <;> omega

def Coh (x : D) : Prop := ∀ ⦃t t'⦄, x t → x t' → Co t t'

theorem Coh.sub {x y : D} (h : Coh y) (hs : Sub x y) : Coh x := fun _ _ h1 h2 => h (hs _ h1) (hs _ h2)
theorem coh_bot : Coh bot := fun _ _ h => h.elim

theorem fin_append {bs bs' : List Tok} {X : D} (h : Sub (fin bs) X) (h' : Sub (fin bs') X) : Sub (fin (bs ++ bs')) X :=
  fun t ht => (List.mem_append.1 ht).elim (h t) (h' t)
theorem fin_left {bs bs' : List Tok} : Sub (fin bs) (fin (bs ++ bs')) := fun _ h => List.mem_append_left _ h
theorem fin_right {bs bs' : List Tok} : Sub (fin bs') (fin (bs ++ bs')) := fun _ h => List.mem_append_right _ h

/-- Coherence passes to the union of a chain. -/
theorem coh_union {f : Nat → D} (hm : ∀ {i j}, i ≤ j → Sub (f i) (f j)) (h : ∀ i, Coh (f i)) : Coh fun t => ∃ i, f i t :=
  fun _ _ ⟨i, h1⟩ ⟨j, h2⟩ => h (max i j) (hm (Nat.le_max_left _ _) _ h1) (hm (Nat.le_max_right _ _) _ h2)

/-! ### Functions -/

def app (F X : D) (d : Lab) : D := fun t => ∃ bs, Sub (fin bs) X ∧ F (.fn bs d t)

/-- The graph of a function on coherent arguments. -/
def Lam (g : D → Lab → D) : D
  | .fn bs d t => Coh (fin bs) ∧ g (fin bs) d t
  | _ => False

theorem app_Lam {g : D → Lab → D} {X : D} {d : Lab} (hX : Coh X) (h : Cont fun X => g X d) : app (Lam g) X d = g X d :=
  D.ext fun t => ⟨fun ⟨bs, h1, h2⟩ => (h X t).2 ⟨bs, h1, h2.2⟩, fun h1 => let ⟨bs, h2, h3⟩ := (h X t).1 h1; ⟨bs, h2, hX.sub h2, h3⟩⟩

theorem Lam_congr {g g' : D → Lab → D} (h : ∀ X d, Coh X → g X d = g' X d) : Lam g = Lam g' := D.ext fun t => by
  cases t <;> first | exact .rfl | exact and_congr_right fun h1 => by rw [h _ _ h1]

theorem Lam_bot {g : D → Lab → D} (h : ∀ X d, g X d = bot) : Lam g = bot := D.ext fun t => by
  cases t <;> simp only [Lam, h, bot, and_false]

theorem coh_app {F X : D} {d : Lab} (hF : Coh F) (hX : Coh X) : Coh (app F X d) := by
  rintro t t' ⟨bs, h1, h2⟩ ⟨bs', h3, h4⟩
  have h := hF h2 h4
  simp only [Co] at h
  exact h trivial fun x hx y hy => hX.sub (fin_append h1 h3) hx hy

theorem coh_Lam {g : D → Lab → D} (hm : ∀ {X Y d}, Sub X Y → Sub (g X d) (g Y d)) (h : ∀ X d, Coh X → Coh (g X d)) : Coh (Lam g) := by
  intro t t' h1 h2
  cases t <;> try exact h1.elim
  cases t' <;> try exact h2.elim
  simp only [Co]
  rintro rfl hc
  exact h _ _ (fun _ _ hx hy => hc _ hx _ hy) (hm fin_left _ h1.2) (hm fin_right _ h2.2)

theorem cont_app {f f' : D → D} {d : Lab} (hf : Cont f) (hf' : Cont f') : Cont fun X => app (f X) (f' X) d :=
  Cont.comp₂ (g := fun F X => app F X d)
    (fun _ => cont_of (fun hs _ ⟨bs, h, h'⟩ => ⟨bs, h, hs _ h'⟩) fun F t ⟨bs, h, h'⟩ => ⟨[.fn bs d t], fun _ h2 => List.mem_singleton.1 h2 ▸ h', bs, h, .head _⟩)
    (fun _ => cont_of (fun hs _ ⟨bs, h, h'⟩ => ⟨bs, fun t h2 => hs t (h t h2), h'⟩) fun F t ⟨bs, h, h'⟩ => ⟨bs, h, bs, fun _ h => h, h'⟩) hf hf'

theorem cont_Lam {g : D → D → Lab → D} (h : ∀ Y d, Cont fun X => g X Y d) : Cont fun X => Lam (g X) := by
  intro X t
  cases t with
  | fn bs d t => exact cont_and cont_const (h (fin bs) d) X t
  | _ => exact ⟨False.elim, fun ⟨_, _, h⟩ => h⟩

/-! ### Function types and structures -/

def piC (L : PairLab) (m : Nat → Prop) (a : D) (g : D → Lab → D) : D
  | .pi L' => L' = L
  | .lvl n => m n
  | .dom t => a t
  | .cod bs d t => Coh (fin bs) ∧ g (fin bs) d t
  | _ => False

def domC (a : D) : D := fun t => a (.dom t)
def fldC (i : Nat) (x : D) : D := fun t => x (.fld i t)
def codC (a X : D) (d : Lab) : D := fun t => ∃ bs, Sub (fin bs) X ∧ a (.cod bs d t)
def scodC (a : D) (i : Nat) (X : D) (d : Lab) : D := fun t => ∃ bs, Sub (fin bs) X ∧ a (.scod i bs d t)

theorem cont_domC {f : D → D} (hf : Cont f) : Cont fun X => domC (f X) := Cont.comp (g := domC) (cont_read (g := .dom)) hf
theorem cont_fldC {i : Nat} {f : D → D} (hf : Cont f) : Cont fun X => fldC i (f X) := Cont.comp (g := fldC i) (cont_read (g := .fld i)) hf

theorem codC_piC {L : PairLab} {m : Nat → Prop} {a : D} {g : D → Lab → D} {X : D} {d : Lab} (hX : Coh X) (h : Cont fun X => g X d) :
    codC (piC L m a g) X d = g X d :=
  D.ext fun t => ⟨fun ⟨bs, h1, h2⟩ => (h X t).2 ⟨bs, h1, h2.2⟩, fun h1 => let ⟨bs, h2, h3⟩ := (h X t).1 h1; ⟨bs, h2, hX.sub h2, h3⟩⟩

theorem cont_codC {f f' : D → D} {d : Lab} (hf : Cont f) (hf' : Cont f') : Cont fun X => codC (f X) (f' X) d :=
  Cont.comp₂ (g := fun F X => codC F X d)
    (fun _ => cont_of (fun hs _ ⟨bs, h, h'⟩ => ⟨bs, h, hs _ h'⟩) fun F t ⟨bs, h, h'⟩ => ⟨[.cod bs d t], fun _ h2 => List.mem_singleton.1 h2 ▸ h', bs, h, .head _⟩)
    (fun _ => cont_of (fun hs _ ⟨bs, h, h'⟩ => ⟨bs, fun t h2 => hs t (h t h2), h'⟩) fun F t ⟨bs, h, h'⟩ => ⟨bs, h, bs, fun _ h => h, h'⟩) hf hf'

theorem cont_scodC {i : Nat} {f f' : D → D} {d : Lab} (hf : Cont f) (hf' : Cont f') : Cont fun X => scodC (f X) i (f' X) d :=
  Cont.comp₂ (g := fun F X => scodC F i X d)
    (fun _ => cont_of (fun hs _ ⟨bs, h, h'⟩ => ⟨bs, h, hs _ h'⟩) fun F t ⟨bs, h, h'⟩ => ⟨[.scod i bs d t], fun _ h2 => List.mem_singleton.1 h2 ▸ h', bs, h, .head _⟩)
    (fun _ => cont_of (fun hs _ ⟨bs, h, h'⟩ => ⟨bs, fun t h2 => hs t (h t h2), h'⟩) fun F t ⟨bs, h, h'⟩ => ⟨bs, h, bs, fun _ h => h, h'⟩) hf hf'

theorem cont_piC {L : PairLab} {m : D → Nat → Prop} {a : D → D} {g : D → D → Lab → D} (hm : ∀ n, Cont fun X _ => m X n) (ha : Cont a)
    (h : ∀ Y d, Cont fun X => g X Y d) : Cont fun X => piC L (m X) (a X) (g X) := by
  intro X t
  cases t with
  | dom t => exact ha X t
  | cod bs d t => exact cont_and cont_const (h (fin bs) d) X t
  | pi L' => exact cont_const (x := fun _ => L' = L) X (.srt 0)
  | lvl n => exact hm n X (.srt 0)
  | _ => exact ⟨False.elim, fun ⟨_, _, h⟩ => h⟩

theorem coh_domC {a : D} (h : Coh a) : Coh (domC a) := fun _ _ h1 h2 => by have := h h1 h2; simpa only [Co] using this
theorem coh_fldC {i : Nat} {x : D} (h : Coh x) : Coh (fldC i x) := fun _ _ h1 h2 => by have := h h1 h2; simp only [Co] at this; exact this trivial
theorem coh_codC {a X : D} {d : Lab} (ha : Coh a) (hX : Coh X) : Coh (codC a X d) := by
  rintro t t' ⟨bs, h1, h2⟩ ⟨bs', h3, h4⟩
  have h := ha h2 h4
  simp only [Co] at h
  exact h trivial fun x hx y hy => hX.sub (fin_append h1 h3) hx hy
theorem coh_scodC {a X : D} {i : Nat} {d : Lab} (ha : Coh a) (hX : Coh X) : Coh (scodC a i X d) := by
  rintro t t' ⟨bs, h1, h2⟩ ⟨bs', h3, h4⟩
  have h := ha h2 h4
  simp only [Co] at h
  exact h trivial trivial fun x hx y hy => hX.sub (fin_append h1 h3) hx hy

theorem coh_piC {L : PairLab} {m : Nat → Prop} {a : D} {g : D → Lab → D} (hm : ∀ {i j}, m i → m j → i = j) (ha : Coh a)
    (hg : ∀ {X Y d}, Sub X Y → Sub (g X d) (g Y d)) (h : ∀ X d, Coh X → Coh (g X d)) : Coh (piC L m a g) := by
  intro t t' h1 h2
  cases t <;> first | exact h1.elim | (cases t' <;> first | exact h2.elim | simp only [Co, head] <;> try simp)
  · exact hm h1 h2
  · exact h1.trans h2.symm
  · exact ha h1 h2
  · rintro rfl hc
    exact h _ _ (fun _ _ hx hy => hc _ (List.mem_append.1 hx) _ (List.mem_append.1 hy)) (hg fin_left _ h1.2) (hg fin_right _ h2.2)

/-! ### The retraction onto a type -/

/-- Tokens of propositions. -/
def ok : Tok → Prop
  | .pi _ | .lvl _ | .dom _ | .ind .prop _ _ => True
  | .cod _ _ t => ok t
  | _ => False

/-- The level recorded for a type of level `n`, the label of an application, the label of a projection. -/
structure Ops where
  θ : Nat → Nat
  ap : PairLab → Lab → Lab → Lab
  pj : Name → ArgLab → Nat → Lab → Lab

variable (O : Ops)

/-- What a type keeps in the universe `n`: its tokens, and the level `θ n` alone. -/
def lev (θ : Nat → Nat) (n : Nat) (x : D) : D
  | .lvl m => m = θ n
  | t => x t ∧ head t ≠ 0 ∧ (n = 0 → ok t)

/-- The first `i` fields of `x`, each retracted onto its type over the earlier ones. -/
def flds (r : D → D → Lab → D) (a x : D) (p : Nat → Lab) (c : Lab) : Nat → D
  | 0 => bot
  | i + 1 => fun t => flds r a x p c i t ∨ ∃ u, t = .fld i u ∧ r (scodC a i (flds r a x p c i) c) (fldC i x) (p i) u

/-- The retraction onto a function type with labels `L`, by the retractions `r` onto its parts. -/
def piR (r : D → D → Lab → D) (L : PairLab) (a x : D) (c : Lab) : D :=
  Lam fun z d => r (codC a (r (domC a) z d) d) (app x (r (domC a) z d) d) (O.ap L c d)

/-- One step of the retraction, by the shape of the type. -/
def step (r : D → D → Lab → D) (a x : D) (c : Lab) : D := fun t =>
  (∃ n, a (.srt n) ∧ lev O.θ n x t) ∨ (∃ nm M, a (.ind .data nm M) ∧ x t) ∨
  (∃ nm M, a (.ind .struct nm M) ∧ ∃ i, flds r a x (O.pj nm M · c) c i t) ∨ ∃ L, a (.pi L) ∧ piR O r L a x c t

def Rk : Nat → D → D → Lab → D
  | 0 => fun _ _ _ => bot
  | k + 1 => step O (Rk k)

theorem cont_lev {θ : Nat → Nat} {n : Nat} : Cont (lev θ n) := fun X t => by
  cases t with
  | lvl m => exact ⟨fun h => ⟨[], nofun, h⟩, fun ⟨_, _, h⟩ => h⟩
  | _ => exact ⟨fun h => ⟨[_], fun _ h' => List.mem_singleton.1 h' ▸ h.1, .head _, h.2⟩, fun ⟨_, h1, h⟩ => ⟨h1 _ h.1, h.2⟩⟩

/-- `r` is finitary in both arguments. -/
def Cont₂ (r : D → D → Lab → D) : Prop := ∀ ⦃f f' : D → D⦄ ⦃c⦄, Cont f → Cont f' → Cont fun X => r (f X) (f' X) c

variable {O} {r : D → D → Lab → D}

theorem cont_put {i : Nat} {f : D → D} (hf : Cont f) : Cont fun X t => ∃ u, t = .fld i u ∧ f X u := by
  intro X t
  constructor
  · rintro ⟨u, rfl, h⟩
    obtain ⟨bs, h1, h2⟩ := (hf X u).1 h
    exact ⟨bs, h1, u, rfl, h2⟩
  · rintro ⟨bs, h1, u, rfl, h2⟩
    exact ⟨u, rfl, (hf X u).2 ⟨bs, h1, h2⟩⟩

theorem cont_flds (hr : Cont₂ r) {f f' : D → D} {p : Nat → Lab} {c : Lab} (hf : Cont f) (hf' : Cont f') : ∀ i, Cont fun X => flds r (f X) (f' X) p c i
  | 0 => cont_const
  | i + 1 => cont_or (cont_flds hr hf hf' i) (cont_put (hr (cont_scodC hf (cont_flds hr hf hf' i)) (cont_fldC hf')))

theorem cont_piR (hr : Cont₂ r) {L : PairLab} {f f' : D → D} {c : Lab} (hf : Cont f) (hf' : Cont f') : Cont fun X => piR O r L (f X) (f' X) c :=
  cont_Lam fun Y d =>
    have h1 : Cont fun X => r (domC (f X)) Y d := hr (cont_domC hf) cont_const
    hr (cont_codC hf h1) (cont_app hf' h1)

theorem cont_step (hr : Cont₂ r) : Cont₂ (step O r) := fun f f' c hf hf' => by
  have hh (u : Tok) : Cont fun X _ => f X u := cont_has.comp hf
  exact cont_or (cont_exists fun n => cont_and (hh _) (cont_lev.comp hf')) <| cont_or (cont_exists fun nm => cont_exists fun M => cont_and (hh _) hf') <|
    cont_or (cont_exists fun nm => cont_exists fun M => cont_and (hh _) (cont_exists fun i => cont_flds hr hf hf' i))
      (cont_exists fun L => cont_and (hh _) (cont_piR hr hf hf'))

theorem cont_Rk : ∀ {k : Nat}, Cont₂ (Rk O k)
  | 0 => fun _ _ _ _ _ => cont_const
  | _ + 1 => cont_step cont_Rk

theorem Cont₂.mono (hr : Cont₂ r) {a a' x x' : D} {c : Lab} (h : Sub a a') (h' : Sub x x') : Sub (r a x c) (r a' x' c) := fun t ht =>
  (hr (f := fun _ => a') cont_const cont_id).mono h' _ ((hr (f' := fun _ => x) cont_id cont_const).mono h _ ht)

/-! ### Coherence of the retraction -/

/-- `r` keeps coherence. -/
def CohR (r : D → D → Lab → D) : Prop := ∀ ⦃a x c⦄, Coh a → Coh x → Coh (r a x c)

theorem flds_le {a x : D} {p : Nat → Lab} {c : Lab} {i j : Nat} (h : i ≤ j) : Sub (flds r a x p c i) (flds r a x p c j) := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun t h => .inl (ih t h)

theorem flds_iff {a x : D} {p : Nat → Lab} {c : Lab} {i : Nat} {t : Tok} : flds r a x p c i t ↔
    ∃ j u, j < i ∧ t = .fld j u ∧ r (scodC a j (flds r a x p c j) c) (fldC j x) (p j) u := by
  induction i with
  | zero => exact ⟨False.elim, fun ⟨_, _, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ i ih =>
    refine (or_congr_left ih).trans ⟨?_, ?_⟩
    · rintro (⟨j, u, h, h1⟩ | ⟨u, h1⟩)
      · exact ⟨j, u, Nat.lt_succ_of_lt h, h1⟩
      · exact ⟨i, u, Nat.lt_succ_self _, h1⟩
    · rintro ⟨j, u, h, h1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact .inl ⟨j, u, h, h1⟩
      · exact .inr ⟨u, h1⟩

theorem fldC_flds {a x : D} {p : Nat → Lab} {c : Lab} {i j : Nat} (h : j < i) :
    fldC j (flds r a x p c i) = r (scodC a j (flds r a x p c j) c) (fldC j x) (p j) := D.ext fun t => by
  refine flds_iff.trans ⟨?_, fun h1 => ⟨j, t, h, rfl, h1⟩⟩
  rintro ⟨_, _, _, h1, h2⟩
  cases h1; exact h2

theorem coh_flds (hr : CohR r) {a x : D} {p : Nat → Lab} {c : Lab} (ha : Coh a) (hx : Coh x) : ∀ i, Coh (flds r a x p c i)
  | 0 => coh_bot
  | i + 1 => by
    have key : ∀ j, j ≤ i → Coh (r (scodC a j (flds r a x p c j) c) (fldC j x) (p j)) := fun j hj =>
      hr (coh_scodC ha ((coh_flds hr ha hx i).sub (flds_le hj))) (coh_fldC hx)
    intro t t' h1 h2
    obtain ⟨j, u, h3, rfl, h4⟩ := flds_iff.1 h1
    obtain ⟨j', u', h5, rfl, h6⟩ := flds_iff.1 h2
    simp only [Co]
    rintro rfl
    exact key j (Nat.le_of_lt_succ h3) h4 h6

theorem coh_lev {θ : Nat → Nat} {n : Nat} {x : D} (hx : Coh x) : Coh (lev θ n x) := by
  intro t t' h1 h2
  cases t <;> cases t' <;> first | exact hx h1.1 h2.1 | (simp only [Co]; exact Eq.trans h1 (Eq.symm h2)) | simp [Co, head]

theorem coh_piR (hc : Cont₂ r) (hr : CohR r) {L : PairLab} {a x : D} {c : Lab} (ha : Coh a) (hx : Coh x) : Coh (piR O r L a x c) :=
  coh_Lam (fun h =>
      have h1 := hc.mono (fun _ h => h) h
      hc.mono (fun t ⟨bs, h2, h3⟩ => ⟨bs, fun u hu => h1 _ (h2 u hu), h3⟩) fun t ⟨bs, h2, h3⟩ => ⟨bs, fun u hu => h1 _ (h2 u hu), h3⟩)
    fun z d hz => have h1 := hr (coh_domC ha) hz; hr (coh_codC ha h1) (coh_app hx h1)

/-- The shape of a coherent type decides which piece of the retraction applies. -/
theorem step_cases (a : D) (ha : Coh a) : (∀ r x c, step O r a x c = bot) ∨ (∃ n, a (.srt n) ∧ ∀ r x c, step O r a x c = lev O.θ n x) ∨
    (∃ nm M, a (.ind .data nm M) ∧ ∀ r x c, step O r a x c = x) ∨
    (∃ nm M, a (.ind .struct nm M) ∧ ∀ r x c, step O r a x c = fun t => ∃ i, flds r a x (O.pj nm M · c) c i t) ∨
    ∃ L, a (.pi L) ∧ ∀ r x c, step O r a x c = piR O r L a x c := by
  have ss {n m} (h : a (.srt n)) (h' : a (.srt m)) : n = m := by simpa only [Co] using ha h h'
  have sp {n L} (h : a (.srt n)) (h' : a (.pi L)) : False := by simpa [Co, head] using ha h h'
  have si {n k nm M} (h : a (.srt n)) (h' : a (.ind k nm M)) : False := by simpa [Co, head] using ha h h'
  have pp {L L'} (h : a (.pi L)) (h' : a (.pi L')) : L = L' := by simpa only [Co] using ha h h'
  have pi {L k nm M} (h : a (.pi L)) (h' : a (.ind k nm M)) : False := by simpa [Co, head] using ha h h'
  have ii {k nm M k' nm' M'} (h : a (.ind k nm M)) (h' : a (.ind k' nm' M')) : k = k' ∧ nm = nm' ∧ M = M' := by simpa only [Co] using ha h h'
  by_cases h1 : ∃ n, a (.srt n)
  · obtain ⟨n, h1⟩ := h1
    refine .inr (.inl ⟨n, h1, fun r x c => D.ext fun t => ⟨?_, fun h => .inl ⟨n, h1, h⟩⟩⟩)
    rintro (⟨m, h2, h3⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, h2, _⟩)
    · exact ss h1 h2 ▸ h3
    · exact (si h1 h2).elim
    · exact (si h1 h2).elim
    · exact (sp h1 h2).elim
  by_cases h2 : ∃ L, a (.pi L)
  · obtain ⟨L, h2⟩ := h2
    refine .inr (.inr (.inr (.inr ⟨L, h2, fun r x c => D.ext fun t => ⟨?_, fun h => .inr (.inr (.inr ⟨L, h2, h⟩))⟩⟩)))
    rintro (⟨m, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, h3, h4⟩)
    · exact (h1 ⟨_, h3⟩).elim
    · exact (pi h2 h3).elim
    · exact (pi h2 h3).elim
    · exact pp h2 h3 ▸ h4
  by_cases h3 : ∃ nm M, a (.ind .data nm M)
  · obtain ⟨nm, M, h3⟩ := h3
    refine .inr (.inr (.inl ⟨nm, M, h3, fun r x c => D.ext fun t => ⟨?_, fun h => .inr (.inl ⟨nm, M, h3, h⟩)⟩⟩))
    rintro (⟨m, h4, _⟩ | ⟨_, _, _, h4⟩ | ⟨_, _, h4, _⟩ | ⟨_, h4, _⟩)
    · exact (h1 ⟨_, h4⟩).elim
    · exact h4
    · cases (ii h3 h4).1
    · exact (h2 ⟨_, h4⟩).elim
  by_cases h4 : ∃ nm M, a (.ind .struct nm M)
  · obtain ⟨nm, M, h4⟩ := h4
    refine .inr (.inr (.inr (.inl ⟨nm, M, h4, fun r x c => D.ext fun t => ⟨?_, fun h => .inr (.inr (.inl ⟨nm, M, h4, h⟩))⟩⟩)))
    rintro (⟨m, h5, _⟩ | ⟨_, _, h5, _⟩ | ⟨_, _, h5, h6⟩ | ⟨_, h5, _⟩)
    · exact (h1 ⟨_, h5⟩).elim
    · exact (h3 ⟨_, _, h5⟩).elim
    · obtain ⟨_, rfl, rfl⟩ := ii h4 h5; exact h6
    · exact (h2 ⟨_, h5⟩).elim
  · refine .inl fun r x c => D.ext fun t => ⟨?_, False.elim⟩
    rintro (⟨m, h5, _⟩ | ⟨_, _, h5, _⟩ | ⟨_, _, h5, _⟩ | ⟨_, h5, _⟩)
    · exact h1 ⟨_, h5⟩
    · exact h3 ⟨_, _, h5⟩
    · exact h4 ⟨_, _, h5⟩
    · exact h2 ⟨_, h5⟩

theorem coh_step (hc : Cont₂ r) (hr : CohR r) : CohR (step O r) := by
  intro a x c ha hx
  rcases step_cases (O := O) a ha with h | ⟨n, _, h⟩ | ⟨nm, M, _, h⟩ | ⟨nm, M, _, h⟩ | ⟨L, _, h⟩ <;> rw [h]
  · exact coh_bot
  · exact coh_lev hx
  · exact hx
  · exact coh_union flds_le (coh_flds hr ha hx)
  · exact coh_piR hc hr ha hx

theorem coh_Rk : ∀ {k : Nat}, CohR (Rk O k)
  | 0 => fun _ _ _ _ _ => coh_bot
  | _ + 1 => coh_step cont_Rk coh_Rk

/-! ### The retraction is idempotent -/

theorem lev_idem {θ : Nat → Nat} {n : Nat} {x : D} : lev θ n (lev θ n x) = lev θ n x := D.ext fun t => by
  cases t <;> simp only [lev] <;> grind

theorem flds_congr {a x x' : D} {p : Nat → Lab} {c : Lab} {i : Nat}
    (h : ∀ j, j < i → r (scodC a j (flds r a x p c j) c) (fldC j x') (p j) = r (scodC a j (flds r a x p c j) c) (fldC j x) (p j)) :
    flds r a x' p c i = flds r a x p c i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [flds, ih fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self _)]

theorem fldC_pieces {a x : D} {p : Nat → Lab} {c : Lab} {j : Nat} :
    fldC j (fun t => ∃ i, flds r a x p c i t) = r (scodC a j (flds r a x p c j) c) (fldC j x) (p j) := D.ext fun t => by
  refine ⟨fun ⟨i, h⟩ => ?_, fun h => ⟨j + 1, .inr ⟨t, rfl, h⟩⟩⟩
  obtain ⟨_, _, _, h1, h2⟩ := flds_iff.1 h
  cases h1; exact h2

theorem step_idem (hc : Cont₂ r) (hr : CohR r) (hi : ∀ {a x c}, Coh a → Coh x → r a (r a x c) c = r a x c) {a x : D} {c : Lab} (ha : Coh a) (hx : Coh x) :
    step O r a (step O r a x c) c = step O r a x c := by
  rcases step_cases (O := O) a ha with h | ⟨n, _, h⟩ | ⟨nm, M, _, h⟩ | ⟨nm, M, _, h⟩ | ⟨L, _, h⟩ <;> simp only [h]
  · exact lev_idem
  · refine D.ext fun t => exists_congr fun i => ?_
    rw [flds_congr fun j _ => ?_]
    rw [fldC_pieces, hi (coh_scodC ha (coh_flds hr ha hx j)) (coh_fldC hx)]
  · refine Lam_congr fun z d hz => ?_
    have h1 := hr (c := d) (coh_domC ha) hz
    have h2 : Cont fun X => r (domC a) X d := hc cont_const cont_id
    rw [piR, app_Lam (g := fun z d => r (codC a (r (domC a) z d) d) (app x (r (domC a) z d) d) (O.ap L c d)) h1 (hc (cont_codC cont_const h2) (cont_app cont_const h2)), hi (coh_domC ha) hz, hi (coh_codC ha h1) (coh_app hx h1)]

theorem Rk_idem : ∀ {k : Nat} {a x : D} {c : Lab}, Coh a → Coh x → Rk O k a (Rk O k a x c) c = Rk O k a x c
  | 0 => fun _ _ => rfl
  | _ + 1 => step_idem cont_Rk coh_Rk Rk_idem

/-! ### The limit -/

theorem step_mono {r' : D → D → Lab → D} (hc : Cont₂ r) (h : ∀ {a x c}, Sub (r a x c) (r' a x c)) (hc' : Cont₂ r') {a x : D} {c : Lab} : Sub (step O r a x c) (step O r' a x c) := by
  have hf {p : Nat → Lab} {i : Nat} : Sub (flds r a x p c i) (flds r' a x p c i) := by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih => exact fun t ht => ht.imp (ih t) fun ⟨u, h1, h2⟩ => ⟨u, h1, hc'.mono (fun t ⟨bs, h3, h4⟩ => ⟨bs, fun u hu => ih _ (h3 u hu), h4⟩) (fun _ h => h) _ (h _ h2)⟩
  rintro t (h1 | h1 | ⟨nm, M, h1, i, h2⟩ | ⟨L, h1, h2⟩)
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl ⟨nm, M, h1, i, hf t h2⟩))
  · refine .inr (.inr (.inr ⟨L, h1, ?_⟩))
    cases t with
    | fn bs d t =>
      have h3 := h (a := domC a) (x := fin bs) (c := d)
      exact ⟨h2.1, hc'.mono (fun t ⟨bs, h4, h5⟩ => ⟨bs, fun u hu => h3 _ (h4 u hu), h5⟩) (fun t ⟨bs, h4, h5⟩ => ⟨bs, fun u hu => h3 _ (h4 u hu), h5⟩) _ (h _ h2.2)⟩
    | _ => exact h2.elim

theorem Rk_succ : ∀ {k : Nat} {a x : D} {c : Lab}, Sub (Rk O k a x c) (Rk O (k + 1) a x c)
  | 0 => fun _ h => h.elim
  | _ + 1 => step_mono cont_Rk Rk_succ cont_Rk

theorem Rk_le {k m : Nat} (h : k ≤ m) {a x : D} {c : Lab} : Sub (Rk O k a x c) (Rk O m a x c) := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun t h => Rk_succ t (ih t h)

variable (O) in
/-- The retraction onto `a`. -/
def R (a x : D) (c : Lab) : D := fun t => ∃ k, Rk O k a x c t

theorem cont_R : Cont₂ (R O) := fun _ _ _ hf hf' => cont_exists fun _ => cont_Rk hf hf'
theorem coh_R : CohR (R O) := fun _ _ _ ha hx => coh_union (fun h => Rk_le h) fun _ => coh_Rk ha hx

theorem R_fin {a x : D} {c : Lab} {bs : List Tok} (h : Sub (fin bs) (R O a x c)) : ∃ k, Sub (fin bs) (Rk O k a x c) := by
  induction bs with
  | nil => exact ⟨0, nofun⟩
  | cons t bs ih =>
    obtain ⟨k, h1⟩ := ih fun u hu => h u (.tail _ hu)
    obtain ⟨m, h2⟩ := h t (.head _)
    refine ⟨max k m, fun u hu => ?_⟩
    cases hu with
    | head => exact Rk_le (Nat.le_max_right _ _) _ h2
    | tail _ hu => exact Rk_le (Nat.le_max_left _ _) _ (h1 u hu)

theorem R_idem {a x : D} {c : Lab} (ha : Coh a) (hx : Coh x) : R O a (R O a x c) c = R O a x c := D.ext fun t => by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨bs, h1, h2⟩ := (cont_Rk (f := fun _ => a) cont_const cont_id _ _).1 h
    obtain ⟨m, h3⟩ := R_fin h1
    refine ⟨max k m, ?_⟩
    rw [← Rk_idem ha hx]
    exact cont_Rk.mono (fun _ h => h) (fun u hu => Rk_le (Nat.le_max_right _ _) _ (h3 u hu)) _ (Rk_le (Nat.le_max_left _ _) _ h2)
  · rintro ⟨k, h⟩
    rw [← Rk_idem ha hx] at h
    exact ⟨k, cont_Rk.mono (fun _ h => h) (fun u hu => ⟨k, hu⟩) _ h⟩

/-- Finitely many tokens lie in one member of a chain. -/
theorem fin_chain {f : Nat → D} (hm : ∀ {i j}, i ≤ j → Sub (f i) (f j)) {bs : List Tok} (h : ∀ t ∈ bs, ∃ k, f k t) : ∃ k, Sub (fin bs) (f k) := by
  induction bs with
  | nil => exact ⟨0, nofun⟩
  | cons t bs ih =>
    obtain ⟨k, h1⟩ := ih fun u hu => h u (.tail _ hu)
    obtain ⟨m, h2⟩ := h t (.head _)
    refine ⟨max k m, fun u hu => ?_⟩
    cases hu with
    | head => exact hm (Nat.le_max_right _ _) _ h2
    | tail _ hu => exact hm (Nat.le_max_left _ _) _ (h1 u hu)

theorem flds_mono {r' : D → D → Lab → D} (h : ∀ {a x c}, Sub (r a x c) (r' a x c)) (hc' : Cont₂ r') {a x : D} {p : Nat → Lab} {c : Lab} {i : Nat} :
    Sub (flds r a x p c i) (flds r' a x p c i) := by
  induction i with
  | zero => exact fun _ h => h
  | succ i ih => exact fun t ht => ht.imp (ih t) fun ⟨u, h1, h2⟩ => ⟨u, h1, hc'.mono (fun t ⟨bs, h3, h4⟩ => ⟨bs, fun u hu => ih _ (h3 u hu), h4⟩) (fun _ h => h) _ (h _ h2)⟩

theorem flds_R {a x : D} {p : Nat → Lab} {c : Lab} {i : Nat} : ∀ {t}, flds (R O) a x p c i t → ∃ k, flds (Rk O k) a x p c i t := by
  induction i with
  | zero => exact fun h => h.elim
  | succ i ih =>
    rintro t (h | ⟨u, rfl, k, h⟩)
    · obtain ⟨k, h⟩ := ih h; exact ⟨k, .inl h⟩
    · obtain ⟨bs, h1, h2⟩ := (cont_Rk (f := fun Z => scodC a i Z c) (f' := fun _ => fldC i x) (cont_scodC cont_const cont_id) cont_const _ _).1 h
      obtain ⟨m, h3⟩ := fin_chain (f := fun m => flds (Rk O m) a x p c i) (fun h => flds_mono (Rk_le h) cont_Rk) fun t ht => ih (h1 t ht)
      refine ⟨max k m, .inr ⟨u, rfl, Rk_le (Nat.le_max_left _ _) _ (cont_Rk.mono (fun t ⟨bs, h4, h5⟩ => ⟨bs, fun u hu => ?_, h5⟩) (fun _ h => h) _ h2)⟩⟩
      exact flds_mono (Rk_le (Nat.le_max_right _ _)) cont_Rk _ (h3 _ (h4 u hu))

theorem R_unfold {a x : D} {c : Lab} : R O a x c = step O (R O) a x c := D.ext fun t => by
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero => exact h.elim
    | succ k => exact step_mono cont_Rk (fun t h => ⟨k, h⟩) cont_R _ h
  · rintro (h | h | ⟨nm, M, h1, i, h2⟩ | ⟨L, h1, h2⟩)
    · exact ⟨1, .inl h⟩
    · exact ⟨1, .inr (.inl h)⟩
    · obtain ⟨k, h3⟩ := flds_R h2
      exact ⟨k + 1, .inr (.inr (.inl ⟨nm, M, h1, i, h3⟩))⟩
    · cases t with
      | fn bs d t =>
        obtain ⟨hb, k, h3⟩ := h2
        obtain ⟨cs, h4, h5⟩ := (cont_Rk (cont_codC cont_const cont_id) (cont_app cont_const cont_id) _ _).1 h3
        obtain ⟨m, h6⟩ := R_fin h4
        have h7 : Sub (fin cs) (Rk O (max k m) (domC a) (fin bs) d) := fun u hu => Rk_le (Nat.le_max_right _ _) _ (h6 u hu)
        exact ⟨max k m + 1, .inr (.inr (.inr ⟨L, h1, hb, Rk_le (Nat.le_max_left _ _) _
          ((cont_Rk (cont_codC cont_const cont_id) (cont_app cont_const cont_id)).mono h7 _ h5)⟩))⟩
      | _ => exact h2.elim

theorem R_piC {L : PairLab} {m : Nat → Prop} {a x : D} {g : D → Lab → D} {c : Lab} (hg : ∀ d, Cont fun X => g X d) (ha : Coh a) :
    R O (piC L m a g) x c = Lam fun z d => R O (g (R O a z d) d) (app x (R O a z d) d) (O.ap L c d) := by
  have h : domC (piC L m a g) = a := rfl
  have h1 : R O (piC L m a g) x c = piR O (R O) L (piC L m a g) x c := by
    rw [R_unfold]; refine D.ext fun t => ?_
    simp [step, piC]
  rw [h1]
  exact Lam_congr fun z d hz => by rw [h, codC_piC (coh_R ha hz) (hg _)]

/-- A proposition has no elements but the empty set. -/
theorem R_prop {a x : D} {c : Lab} (h : Sub a ok) : R O a x c = bot := by
  suffices ∀ k a x c, Sub a ok → Rk O k a x c = bot from D.ext fun t => ⟨fun ⟨k, h1⟩ => by rwa [this k a x c h] at h1, False.elim⟩
  intro k
  induction k with
  | zero => exact fun _ _ _ _ => rfl
  | succ k ih =>
    intro a x c h
    refine D.ext fun t => ⟨?_, False.elim⟩
    rintro (⟨n, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1⟩)
    · exact h _ h1
    · exact h _ h1
    · exact h _ h1
    · rwa [piR, Lam_bot fun z d => ih _ _ _ fun u ⟨bs, _, h2⟩ => h (.cod bs d u) h2] at h1

def srtC (n m : Nat) : D := fun t => t = .srt n ∨ t = .lvl m

theorem coh_srtC {n m : Nat} : Coh (srtC n m) := by
  rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [Co, head]

theorem R_srtC {n m : Nat} {x : D} {c : Lab} : R O (srtC n m) x c = lev O.θ n x := by
  rw [R_unfold]; refine D.ext fun t => ?_; simp [step, srtC]

/-- The code of an inductive type. -/
def indC (k : Kind) (nm : Name) (M : ArgLab) (m : Nat) (g : Nat → D → Lab → D) : D
  | .ind k' nm' M' => k' = k ∧ nm' = nm ∧ M' = M
  | .lvl n => n = m
  | .scod i bs d t => k = .struct ∧ Coh (fin bs) ∧ g i (fin bs) d t
  | _ => False

section
variable {k : Kind} {nm : Name} {M : ArgLab} {m : Nat} {g : Nat → D → Lab → D} {x : D} {c : Lab}

theorem coh_indC (hg : ∀ {i X Y d}, Sub X Y → Sub (g i X d) (g i Y d)) (h : ∀ i X d, Coh X → Coh (g i X d)) : Coh (indC k nm M m g) := by
  intro t t' h1 h2
  cases t <;> first | exact h1.elim | (cases t' <;> first | exact h2.elim | simp only [Co, head] <;> try simp)
  · exact h1.trans h2.symm
  · exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩
  · rintro rfl rfl hc
    exact h _ _ _ (fun _ _ hx hy => hc _ (List.mem_append.1 hx) _ (List.mem_append.1 hy)) (hg fin_left _ h1.2.2) (hg fin_right _ h2.2.2)

theorem R_dataC : R O (indC .data nm M m g) x c = x := by
  rw [R_unfold]; refine D.ext fun t => ?_; simp [step, indC]

theorem R_propC : R O (indC .prop nm M m g) x c = bot := R_prop fun t h => by
  cases t <;> first | trivial | exact h.elim | exact h.1 ▸ trivial | cases h.1

/-- An element of a structure type is given by its fields, each kept by the retraction onto its type over the earlier ones. -/
theorem R_structC (hx : Coh x) (hg : ∀ i d, Cont fun X => g i X d) (hl : ∀ i X Y d, (∀ j, j < i → fldC j X = fldC j Y) → g i X d = g i Y d)
    (hgc : ∀ i X d, Coh X → Coh (g i X d)) :
    R O (indC .struct nm M m g) x c = x ↔ (∀ t, x t → ∃ i u, t = .fld i u) ∧ ∀ i, R O (g i x c) (fldC i x) (O.pj nm M i c) = fldC i x := by
  have ha : Coh (indC .struct nm M m g) := coh_indC (fun h => (hg _ _).mono h) hgc
  generalize hp : (O.pj nm M · c) = p
  have hp' (i : Nat) : O.pj nm M i c = p i := by rw [← hp]
  have h1 : R O (indC .struct nm M m g) x c = fun t => ∃ i, flds (R O) (indC .struct nm M m g) x p c i t := by
    rw [R_unfold, ← hp]; refine D.ext fun t => ?_; simp only [step, indC]; simp
    exact ⟨fun ⟨_, _, ⟨h, h'⟩, h2⟩ => by subst h h'; exact h2, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
  have h2 (i : Nat) {X : D} (hX : Coh X) : scodC (indC .struct nm M m g) i X c = g i X c :=
    D.ext fun t => ⟨fun ⟨bs, h1, h2⟩ => (hg i c X t).2 ⟨bs, h1, h2.2.2⟩, fun h1 => let ⟨bs, h2, h3⟩ := (hg i c X t).1 h1; ⟨bs, h2, rfl, hX.sub h2, h3⟩⟩
  have h3 (i : Nat) : Coh (flds (R O) (indC .struct nm M m g) x p c i) := coh_flds coh_R ha hx i
  constructor
  · intro h
    have h4 (i : Nat) : fldC i x = R O (g i (flds (R O) (indC .struct nm M m g) x p c i) c) (fldC i x) (p i) := by
      have h5 := fldC_pieces (r := R O) (a := indC .struct nm M m g) (x := x) (p := p) (c := c) (j := i)
      rw [← h1, h, h2 i (h3 i)] at h5
      exact h5
    constructor
    · intro t ht
      rw [← h, h1] at ht
      obtain ⟨i, ht⟩ := ht
      obtain ⟨j, u, _, h5, _⟩ := flds_iff.1 ht
      exact ⟨j, u, h5⟩
    · intro i
      rw [hp', hl i x (flds (R O) (indC .struct nm M m g) x p c i) c fun j hj => ?_, ← h4]
      rw [fldC_flds hj, h2 j (h3 j), ← h4]
  · rintro ⟨h4, h5⟩
    have h6 : ∀ i j, j < i → fldC j (flds (R O) (indC .struct nm M m g) x p c i) = fldC j x := by
      intro i
      induction i with
      | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
      | succ i ih =>
        have key : R O (scodC (indC .struct nm M m g) i (flds (R O) (indC .struct nm M m g) x p c i) c) (fldC i x) (p i) = fldC i x := by
          rw [h2 i (h3 i), hl i _ x c ih, ← hp', h5]
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · rw [← ih j h, fldC_flds hj, fldC_flds h]
        · rw [fldC_flds hj, key]
    rw [h1]
    refine D.ext fun t => ⟨fun ⟨i, h⟩ => ?_, fun h => ?_⟩
    · obtain ⟨j, u, hj, rfl, _⟩ := flds_iff.1 h
      exact (congrFun (h6 i j hj) u).mp h
    · obtain ⟨i, u, rfl⟩ := h4 t h
      exact ⟨i + 1, (congrFun (h6 (i + 1) i (Nat.lt_succ_self _)) u).mpr h⟩
end
end Inj
