module

public import Soulgem.Theory.Typing.Close

/-! What the program takes from a theory of types: worlds, the terms of a world, and the laws of typing and equality.
A tree that means nothing in a world stands there for a term without a type. A world has a budget of universes: everything
said in it has a derivation within the budget. -/

@[expose] public section

namespace Soulgem

structure Judge (Φ : Table) where
  W : Type
  Tm : W → Type
  tm : (w : W) → Tree → Tm w
  Has : (w : W) → Tm w → Tm w → Prop
  Eqv : (w : W) → Tm w → Tm w → Prop
  Ty : (w : W) → Tm w → Prop
  Declared : W → Name → Prop
  push : (w : W) → Nat → (P : Tree) → Ty w (tm w P) → W
  wk : {w : W} → {k : Nat} → {P : Tree} → {h : Ty w (tm w P)} → Tm w → Tm (push w k P h)
  fn : {w : W} → {k : Nat} → {P : Tree} → {h : Ty w (tm w P)} → Tm (push w k P h) → Tm w
  Room : W → RawLevel → Prop
  up : W → W
  lift : {w : W} → Tm w → Tm (up w)
  base : W → W
  emb : {w : W} → Tm (base w) → Tm w

variable {Φ : Table}

structure World (B : Judge Φ) where
  at_ : B.W

namespace World

variable {B : Judge Φ} (w : World B)

abbrev Tm : Type := B.Tm w.at_
abbrev tm (t : Tree) : w.Tm := B.tm w.at_ t
abbrev Has (x T : w.Tm) : Prop := B.Has w.at_ x T
abbrev Eqv (x y : w.Tm) : Prop := B.Eqv w.at_ x y
abbrev Ty (x : w.Tm) : Prop := B.Ty w.at_ x
def Elem (x : w.Tm) : Prop := ∃ T, w.Has x T
def Typed (x : w.Tm) : Prop := w.Elem x ∨ w.Ty x
def Prf (x : w.Tm) : Prop := ∃ P, w.Has P (w.tm (.sort .zero)) ∧ w.Has x P

abbrev HasType (t A : Tree) : Prop := w.Has (w.tm t) (w.tm A)
abbrev DefEq (a b : Tree) : Prop := w.Eqv (w.tm a) (w.tm b)
abbrev IsType (A : Tree) : Prop := w.Ty (w.tm A)
abbrev IsTyped (t : Tree) : Prop := w.Typed (w.tm t)
abbrev IsElem (t : Tree) : Prop := w.Elem (w.tm t)
abbrev IsProof (t : Tree) : Prop := w.Prf (w.tm t)

def push (k : Nat) (P : Tree) (h : w.IsType P) : World B := ⟨B.push w.at_ k P h⟩

variable {w} in
abbrev wk {k P} {h : w.IsType P} (x : w.Tm) : (w.push k P h).Tm := B.wk x

variable {w} in
abbrev fn {k P} {h : w.IsType P} (C : (w.push k P h).Tm) : w.Tm := B.fn C

abbrev Room (l : RawLevel) : Prop := B.Room w.at_ l

def up : World B := ⟨B.up w.at_⟩

variable {w} in
abbrev lift (x : w.Tm) : w.up.Tm := B.lift x

def base : World B := ⟨B.base w.at_⟩

variable {w} in
abbrev emb (x : w.base.Tm) : w.Tm := B.emb x

def SameE (x y : w.Tm) : Prop := (w.Prf x ∧ w.Prf y) ∨ (w.Typed x → w.Typed y → w.Eqv x y)

def Struct (S : Name) (n : Nat) (T : w.Tm) : Prop := B.Declared w.at_ (Φ.home S) ∧ (∀ x, w.Has x T → ¬ w.Ty x) ∧ ∀ t s : Tree, w.Has (w.tm t) T → w.Has (w.tm s) T →
  (∀ i < n, w.IsTyped (.proj S i t) → w.IsTyped (.proj S i s) → w.SameE (w.tm (.proj S i t)) (w.tm (.proj S i s))) → w.DefEq t s

end World

class Judge.Lawful (B : Judge Φ) : Prop where
  refl {w : World B} {x} : w.Typed x → w.Eqv x x
  symm {w : World B} {x y} : w.Eqv x y → w.Eqv y x
  trans {w : World B} {x y z} : w.Eqv x y → w.Eqv y z → w.Eqv x z
  left {w : World B} {x y} : w.Eqv x y → w.Typed x
  term {w : World B} {x y T} : w.Eqv x y → w.Has x T → w.Has y T
  conv {w : World B} {x T U} : w.Has x T → w.Eqv T U → w.Has x U
  uniq {w : World B} {x T U} : w.Has x T → w.Has x U → w.Eqv T U
  regular {w : World B} {x T} : w.Has x T → w.Ty T
  ty_eq {w : World B} {T U} : w.Eqv T U → w.Ty T → w.Ty U
  ty_sort {w : World B} {T l} : w.Has T (w.tm (.sort l)) → w.Ty T
  ty_not_proof {w : World B} {T} : w.Ty T → ¬ w.Prf T
  ty_not_fn {w : World B} {k P} {h : w.IsType P} {T} {C : (w.push k P h).Tm} : w.Ty T → ¬ w.Has T (World.fn C)
  irrel {w : World B} {P x y} : w.Has P (w.tm (.sort .zero)) → w.Has x P → w.Has y P → w.Eqv x y
  room_zero {w : World B} : w.Room .zero
  sort {w : World B} {l} : w.Room l → w.HasType (.sort l) (.sort l.succ)
  sort_eq {w : World B} {l l'} : LevelEq l l' → w.IsTyped (.sort l) → w.DefEq (.sort l) (.sort l')
  const_eq {w : World B} {c ls ls'} : List.Forall₂ LevelEq ls ls' → w.IsTyped (.const c ls) → w.DefEq (.const c ls) (.const c ls')
  declared_push {w : World B} {k P} (h : w.IsType P) {c} : B.Declared (w.push k P h).at_ c ↔ B.Declared w.at_ c
  tm_push {w : World B} {k P} (h : w.IsType P) {t : Tree} : (k, P) ∉ t.atoms → (w.push k P h).tm t = World.wk (w.tm t)
  wk_has {w : World B} {k P} (h : w.IsType P) {x T} : w.Has x T → (w.push k P h).Has (World.wk x) (World.wk T)
  wk_eq {w : World B} {k P} (h : w.IsType P) {x y} : w.Eqv x y → (w.push k P h).Eqv (World.wk x) (World.wk y)
  atom {w : World B} {k P} (h : w.IsType P) : (w.push k P h).HasType (.atom k P) P
  room_push {w : World B} {k P} (h : w.IsType P) {l} : (w.push k P h).Room l ↔ w.Room l
  declared_up {w : World B} {c} : B.Declared w.at_ c → B.Declared w.up.at_ c
  tm_up {w : World B} (t : Tree) : w.up.tm t = World.lift (w.tm t)
  up_has {w : World B} {x T} : w.Has x T → w.up.Has (World.lift x) (World.lift T)
  up_eq {w : World B} {x y} : w.Eqv x y → w.up.Eqv (World.lift x) (World.lift y)
  up_push {w : World B} {k P} (h : w.IsType P) (h' : w.up.IsType P) : (w.push k P h).up = w.up.push k P h'
  up_ty {w : World B} {T} : w.Ty T → w.up.Elem (World.lift T) ∧ w.up.Ty (World.lift T)
  prop_down {w : World B} {T} : w.Ty T → w.up.Has (World.lift T) (w.up.tm (.sort .zero)) → w.Has T (w.tm (.sort .zero))
  sort_down {w : World B} {T l} : w.Ty T → w.Elem T → w.up.Has (World.lift T) (w.up.tm (.sort l)) → w.Has T (w.tm (.sort l))
  sort_room {w : World B} {l} : w.IsElem (.sort l) → w.Room l
  base_declared {w : World B} {c} : B.Declared w.base.at_ c ↔ B.Declared w.at_ c
  base_typed {w : World B} {t : Tree} : w.base.IsTyped t → t.atoms = ∅
  tm_base {w : World B} {t : Tree} : t.atoms = ∅ → World.emb (w.base.tm t) = w.tm t
  base_has {w : World B} {x T : w.base.Tm} : w.base.Has x T → w.Has (World.emb x) (World.emb T)
  base_room {w : World B} {l} : w.Room l → w.base.Room l
  base_base {w : World B} : w.base.base = w.base
  base_push {w : World B} {k P} (h : w.IsType P) : (w.push k P h).base = w.base
  lam_dom {w : World B} {A b} : w.IsTyped (.lam A b) → w.IsType A
  lam_body {w : World B} {k P A b} (h : w.IsType P) : w.IsTyped (.lam A b) → w.DefEq P A → (k, P) ∉ b.atoms →
    (w.push k P h).IsElem (b.inst (.atom k P))
  lam {w : World B} {k P A b} (h : w.IsType P) {C : (w.push k P h).Tm} : w.DefEq P A → (k, P) ∉ b.atoms →
    (w.push k P h).Has ((w.push k P h).tm (b.inst (.atom k P))) C → w.Has (w.tm (.lam A b)) (World.fn C)
  xi {w : World B} {k P A A' b b'} (h : w.IsType P) : w.DefEq P A → w.DefEq P A' → (k, P) ∉ b.atoms → (k, P) ∉ b'.atoms →
    (w.push k P h).IsElem (b.inst (.atom k P)) → (w.push k P h).DefEq (b.inst (.atom k P)) (b'.inst (.atom k P)) → w.DefEq (.lam A b) (.lam A' b')
  pi_dom {w : World B} {A b} : w.IsTyped (.pi A b) → w.IsType A
  pi_type {w : World B} {A b} : w.IsTyped (.pi A b) → w.IsType (.pi A b)
  pi_body {w : World B} {k P A b} (h : w.IsType P) : w.IsTyped (.pi A b) → w.DefEq P A → (k, P) ∉ b.atoms →
    (w.push k P h).IsType (b.inst (.atom k P))
  pi {w : World B} {k P A b} (h : w.IsType P) : w.DefEq P A → (k, P) ∉ b.atoms → (w.push k P h).IsType (b.inst (.atom k P)) →
    w.Eqv (w.tm (.pi A b)) (World.fn ((w.push k P h).tm (b.inst (.atom k P))))
  fn_eq {w : World B} {k P} {h : w.IsType P} {C D : (w.push k P h).Tm} : (w.push k P h).Ty C → (w.push k P h).Eqv C D → w.Eqv (World.fn C) (World.fn D)
  fn_prop {w : World B} {k P} {h : w.IsType P} {C : (w.push k P h).Tm} : (w.push k P h).Has C ((w.push k P h).tm (.sort .zero)) →
    w.Has (World.fn C) (w.tm (.sort .zero))
  fn_sort {w : World B} {k P} {h : w.IsType P} {C : (w.push k P h).Tm} {l l'} : w.HasType P (.sort l) → (w.push k P h).Has C ((w.push k P h).tm (.sort l')) →
    w.Has (World.fn C) (w.tm (.sort (.imax l l')))
  fn_small {w : World B} {k P} {h : w.IsType P} {l} {T S : w.Tm} : LevelEq (.imax l (.succ .zero)) (.succ .zero) → w.HasType P (.sort l) →
    w.Ty T → w.Has T S → w.Has (World.fn (World.wk (k := k) (h := h) T)) S
  fn_app {w : World B} {k P} {h : w.IsType P} {C : (w.push k P h).Tm} {t : Tree} : w.Has (w.tm t) (World.fn C) → (k, P) ∉ t.atoms →
    (w.push k P h).Has ((w.push k P h).tm (.app t (.atom k P))) C
  ext {w : World B} {k P} {h : w.IsType P} {C : (w.push k P h).Tm} {t s : Tree} : w.Has (w.tm t) (World.fn C) → w.Has (w.tm s) (World.fn C) →
    (k, P) ∉ t.atoms → (k, P) ∉ s.atoms → (w.push k P h).DefEq (.app t (.atom k P)) (.app s (.atom k P)) → w.DefEq t s
  app_dom {w : World B} {k P} {h : w.IsType P} {C : (w.push k P h).Tm} {f a : Tree} : w.Has (w.tm f) (World.fn C) → w.IsTyped (.app f a) → w.HasType a P
  app_type {w : World B} {k P} {h : w.IsType P} (C : (w.push k P h).Tm) {a : Tree} : w.HasType a P →
    ∃ T, (∀ f : Tree, w.Has (w.tm f) (World.fn C) → w.Has (w.tm (.app f a)) T) ∧
      ∀ c : Tree, (k, P) ∉ c.atoms → C = (w.push k P h).tm (c.inst (.atom k P)) → T = w.tm (c.inst a)
  app_parts {w : World B} {f a} : w.IsTyped (.app f a) → w.IsElem f ∧ w.IsElem a
  closed {w : World B} {t : Tree} : w.IsTyped t → t.Closed
  app_eq {w : World B} {f g a b} : w.IsTyped (.app f a) → w.DefEq f g → w.DefEq a b → w.DefEq (.app f a) (.app g b)
  app_proof {w : World B} {f a} : w.IsTyped (.app f a) → w.IsProof f → w.IsProof (.app f a)
  app_proof_arg {w : World B} {f g a b} : w.IsTyped (.app f a) → w.IsTyped (.app g b) → w.DefEq f g → w.IsProof a → w.IsProof b →
    w.DefEq (.app f a) (.app g b)
  beta {w : World B} {A b a} : w.IsTyped (.app (.lam A b) a) → w.DefEq (.app (.lam A b) a) (b.inst a)
  zeta {w : World B} {A v b} : w.IsTyped (.letE A v b) → w.DefEq (.letE A v b) (b.inst v)
  letE_parts {w : World B} {A v b} : w.IsTyped (.letE A v b) → w.IsType A ∧ w.HasType v A
  letE {w : World B} {A v b} : w.IsType A → w.HasType v A → w.IsTyped (b.inst v) → w.IsTyped (.letE A v b)
  proj_major {w : World B} {S i a} : w.IsTyped (.proj S i a) → w.IsElem a
  proj_eq {w : World B} {S i a b} : w.IsTyped (.proj S i a) → w.DefEq a b → w.DefEq (.proj S i a) (.proj S i b)
  proj_proof {w : World B} {S i a} : w.IsTyped (.proj S i a) → w.IsProof a → w.IsProof (.proj S i a)
  /-- Typed terms can take the place of the open variables. -/
  revalue {w : World B} (s : Nat × Tree → Tree) : ∃ w' : World B, (∀ c, B.Declared w'.at_ c ↔ B.Declared w.at_ c) ∧
    ∀ t A : Tree, (∀ x ∈ t.atoms ∪ A.atoms, w.IsTyped (s x)) →
      (w'.HasType t A ↔ w.HasType (t.sub s) (A.sub s)) ∧ (w'.DefEq t A ↔ w.DefEq (t.sub s) (A.sub s))

variable {B : Judge Φ}

theorem Judge.Lawful.ty_typed {w : World B} {T} (h : w.Ty T) : w.Typed T := .inr h

theorem World.Elem.typed {w : World B} {x} (h : w.Elem x) : w.Typed x := .inl h

theorem World.Has.typed {w : World B} {x T} (h : w.Has x T) : w.Typed x := .inl ⟨T, h⟩

namespace World

variable (w : World B)

def Declares (S : Set Name) : Prop := ∀ c ∈ S, B.Declared w.at_ c

def Sat (t : Tree) : Prop := w.Declares (t.consts Φ) ∧ ∀ x ∈ t.atoms, w.HasType (.atom x.1 x.2) x.2

def Good (t : Tree) : Prop := w.Sat t ∧ w.IsTyped t

def Fits : Tree → Prop
  | .sort l => w.Room l
  | .const c ls => ∀ ps A, Φ.typeOf c = some (ps, A) → ls.length = ps.length → w.base.IsElem (.const c ls)
  | .app f a => Fits f ∧ Fits a
  | .lam A b | .pi A b => Fits A ∧ Fits b
  | .letE A v b => Fits A ∧ Fits v ∧ Fits b
  | .proj _ _ e => Fits e
  | .lit l => w.base.IsElem (.lit l)
  | .atom _ _ | .bvar _ => True

def GoodE (t : Tree) : Prop := w.Sat t ∧ w.IsElem t

theorem GoodE.good {w : World B} {t : Tree} (h : w.GoodE t) : w.Good t := ⟨h.1, .inl h.2⟩

def Same (a b : Tree) : Prop := w.SameE (w.tm a) (w.tm b)

end World

structure Supp (B : Judge Φ) (t r : Tree) : Prop where
  atoms : r.atoms ⊆ t.atoms
  consts : ∀ w : World B, w.Declares (t.consts Φ) → w.Declares (r.consts Φ)

def World.To (w : World B) (a r : Tree) : Prop := w.Sat a → w.IsTyped a → w.DefEq a r

def Red (B : Judge Φ) (a r : Tree) : Prop := Supp B a r ∧ ∀ w : World B, w.To a r

/-- The term `t` has no other type than `A`. -/
def TyOnly (B : Judge Φ) (t A : Tree) : Prop := Supp B t A ∧ ∀ w : World B, w.Sat t → w.IsElem t → w.HasType t A

def ConstLaw (B : Judge Φ) : Prop := ∀ c ps A ls, Φ.typeOf c = some (ps, A) → TyOnly B (.const c ls) (A.instL ps ls)

def LitTyped (B : Judge Φ) (l : Literal) : Prop := ∀ w : World B, w.Sat (.lit l) → w.IsElem (.lit l)

/-- A literal and its expansion are equal as soon as one of them is typed. -/
def LitExpand (B : Judge Φ) : Prop := ∀ (w : World B) (l : Literal), w.IsTyped (.lit l) ∨ w.IsTyped (Φ.expand l) →
  w.DefEq (.lit l) (Φ.expand l)

/-- What a record says of a type `A` and of a value `p`, at the levels `us`. -/
def TypeFact (B : Judge Φ) (ps : List Name) (us : List RawLevel) (Z : RawLevel → Prop) (A : Tree) : Prop :=
  ∀ w : World B, w.Fits (A.instL ps us) → w.Sat (A.instL ps us) → ∃ l, Z l ∧ w.HasType (A.instL ps us) (.sort l)

def ValueFact (B : Judge Φ) (ps : List Name) (us : List RawLevel) (A p : Tree) : Prop :=
  ∀ w : World B, w.Fits (p.instL ps us) → w.Sat (p.instL ps us) → w.Sat (A.instL ps us) → w.IsType (A.instL ps us) →
    w.HasType (p.instL ps us) (A.instL ps us)

theorem Supp.refl (t : Tree) : Supp B t t := ⟨fun _ h => h, fun _ h => h⟩

theorem Supp.trans {t r s : Tree} (h1 : Supp B t r) (h2 : Supp B r s) : Supp B t s :=
  ⟨fun _ h => h1.atoms (h2.atoms h), fun w h => h2.consts w (h1.consts w h)⟩

theorem Supp.sat {t r : Tree} (h : Supp B t r) {w : World B} (hs : w.Sat t) : w.Sat r :=
  ⟨h.consts w hs.1, fun x hx => hs.2 x (h.atoms hx)⟩

theorem Supp.of_sub {t r : Tree} (hc : r.consts Φ ⊆ t.consts Φ) (ha : r.atoms ⊆ t.atoms) : Supp B t r :=
  ⟨ha, fun _ h c hr => h c (hc hr)⟩

theorem supp_left {A b t : Tree} (hc : t.consts Φ = A.consts Φ ∪ b.consts Φ) (ha : t.atoms = A.atoms ∪ b.atoms) :
    Supp B t A ∧ Supp B t b :=
  ⟨.of_sub (hc ▸ Set.subset_union_left) (ha ▸ Set.subset_union_left),
    .of_sub (hc ▸ Set.subset_union_right) (ha ▸ Set.subset_union_right)⟩

theorem sat_parts {w : World B} {A b t : Tree} (hc : t.consts Φ = A.consts Φ ∪ b.consts Φ) (ha : t.atoms = A.atoms ∪ b.atoms)
    (h : w.Sat t) : w.Sat A ∧ w.Sat b := ⟨(supp_left hc ha).1.sat h, (supp_left hc ha).2.sat h⟩

namespace World

variable [B.Lawful] {w : World B} {x y z T U : w.Tm} {a b f g t s A : Tree} {k : Nat}

open Judge.Lawful

theorem right (h : w.Eqv x y) : w.Typed y := left (symm h)

theorem Eqv.has (h : w.Eqv x y) (h' : w.Elem x) : ∃ T, w.Has x T ∧ w.Has y T := have ⟨T, h1⟩ := h'; ⟨T, h1, term h h1⟩

theorem SameE.at (h : w.SameE x y) (h1 : w.Has x T) (h2 : w.Has y T) : w.Eqv x y := by
  rcases h with ⟨⟨P, hP, hp⟩, -⟩ | h
  · exact irrel (term (uniq hp h1) hP) h1 h2
  · exact h (.inl ⟨_, h1⟩) (.inl ⟨_, h2⟩)

theorem SameE.types (h : w.SameE x y) (h1 : w.Ty x) (h2 : w.Ty y) : w.Eqv x y :=
  h.elim (fun h => absurd h.1 (ty_not_proof h1)) fun h => h (ty_typed h1) (ty_typed h2)

theorem SameE.symm (h : w.SameE x y) : w.SameE y x := h.imp And.symm fun h a b => Judge.Lawful.symm (h b a)

theorem Prf.eq (h : w.Prf y) (e : w.Eqv x y) : w.Prf x := have ⟨P, h1, h2⟩ := h; ⟨P, h1, term (Judge.Lawful.symm e) h2⟩

theorem SameE.unred (h : w.SameE z y) (e : w.Eqv x z) : w.SameE x y :=
  h.imp (fun h => ⟨h.1.eq e, h.2⟩) fun h _ b => Judge.Lawful.trans e (h (right e) b)

omit [B.Lawful] in
theorem SameE.of_eq (h : w.Eqv x y) : w.SameE x y := .inr fun _ _ => h

/-! ### One more variable -/

theorem push_has (h : w.IsType A) (h1 : (k, A) ∉ t.atoms) (h2 : (k, A) ∉ s.atoms) (ht : w.HasType t s) :
    (w.push k A h).HasType t s := by
  have := wk_has (k := k) h ht
  rwa [← tm_push h h1, ← tm_push h h2] at this

theorem push_elem (h : w.IsType A) (h1 : (k, A) ∉ t.atoms) (ht : w.IsElem t) : (w.push k A h).IsElem t := by
  obtain ⟨T, ht⟩ := ht
  have := wk_has (k := k) h ht
  rw [← tm_push h h1] at this; exact ⟨_, this⟩

theorem push_isProof (h : w.IsType A) (h1 : (k, A) ∉ t.atoms) (ht : w.IsProof t) : (w.push k A h).IsProof t := by
  obtain ⟨P, hP, ht⟩ := ht
  have := wk_has (k := k) h ht
  have hP := wk_has (k := k) h hP
  rw [← tm_push h h1] at this; rw [← tm_push h (t := .sort .zero) (fun h => h)] at hP
  exact ⟨_, hP, this⟩

theorem push_eq (h : w.IsType A) (h1 : (k, A) ∉ t.atoms) (h2 : (k, A) ∉ s.atoms) (ht : w.DefEq t s) :
    (w.push k A h).DefEq t s := by
  have := wk_eq (k := k) h ht
  rwa [← tm_push h h1, ← tm_push h h2] at this

theorem push_declares (h : w.IsType A) {S : Set Name} : (w.push k A h).Declares S ↔ w.Declares S :=
  forall_congr' fun _ => imp_congr_right fun _ => declared_push h

theorem push_sat_old (h : w.IsType A) (f : (k, A) ∉ t.atoms) (hs : w.Sat t) : (w.push k A h).Sat t :=
  ⟨(push_declares h).mpr hs.1, fun x hx => push_has h
    (fun h' => h'.elim (fun h' => f ((Set.eq_of_mem h').symm ▸ hx)) fun h' => f (Tree.atoms_trans hx h'))
    (fun h' => f (Tree.atoms_trans hx h')) (hs.2 x hx)⟩

theorem push_atom_sat (h : w.IsType A) (hs : w.Sat A) : (w.push k A h).Sat (.atom k A) :=
  have hA := push_sat_old h (Tree.not_mem_own k A) hs
  ⟨hA.1, fun x hx => hx.elim (fun h' => (Set.eq_of_mem h') ▸ atom h) (hA.2 x)⟩

theorem push_sat (h : w.IsType A) (sA : w.Sat A) (sb : w.Sat b) (f : (k, A) ∉ b.atoms) :
    (w.push k A h).Sat (b.inst (.atom k A)) :=
  have h1 := push_sat_old h f sb
  have h2 := push_atom_sat (k := k) h sA
  ⟨fun c hc => (Tree.consts_instAt Φ _ _ 0 hc).elim (h1.1 c) (h2.1 c), fun x hx => (Tree.atoms_instAt _ _ 0 hx).elim (h1.2 x) (h2.2 x)⟩

theorem Fits.imp {w w' : World B} (hr : ∀ l, w.Room l → w'.Room l) (hc : ∀ t, w.base.IsElem t → w'.base.IsElem t) :
    ∀ {t : Tree}, w.Fits t → w'.Fits t
  | .sort _, h => hr _ h
  | .const _ _, h => fun ps A h1 h2 => hc _ (h ps A h1 h2)
  | .lit _, h => hc _ h
  | .app _ _, h | .lam _ _, h | .pi _ _, h => ⟨h.1.imp hr hc, h.2.imp hr hc⟩
  | .letE _ _ _, h => ⟨h.1.imp hr hc, h.2.1.imp hr hc, h.2.2.imp hr hc⟩
  | .proj _ _ e, h => Fits.imp (t := e) hr hc h
  | .atom _ _, _ | .bvar _, _ => trivial

theorem Fits.push (h : w.IsType A) (ht : w.Fits t) : (w.push k A h).Fits t :=
  ht.imp (fun _ => (room_push h).mpr) fun _ => by rw [base_push h]; exact id

/-! ### No variable -/

theorem Fits.base (ht : w.Fits t) : w.base.Fits t := ht.imp (fun _ => base_room) fun _ => by rw [base_base]; exact id

theorem base_hasType (ht : t.atoms = ∅) (hs : s.atoms = ∅) (h : w.base.HasType t s) : w.HasType t s := by
  have := base_has h
  rwa [tm_base ht, tm_base hs] at this

theorem base_elem (ht : t.atoms = ∅) (h : w.base.IsElem t) : w.IsElem t := by
  obtain ⟨T, h⟩ := h
  have := base_has h
  rw [tm_base ht] at this
  exact ⟨_, this⟩

theorem base_isProof (ht : t.atoms = ∅) (h : w.base.IsProof t) : w.IsProof t := by
  obtain ⟨P, hP, h⟩ := h
  have hP := base_has hP; have h := base_has h
  rw [tm_base rfl] at hP; rw [tm_base ht] at h
  exact ⟨_, hP, h⟩

theorem base_atoms (h : w.base.Sat t) : t.atoms = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => by
    have h1 : x ∈ (Tree.atom x.1 x.2).atoms := .inl rfl
    rw [base_typed (.inl ⟨_, h.2 x hx⟩)] at h1; exact h1.elim

theorem base_sat (h : w.base.Sat t) : w.Sat t := ⟨fun c hc => base_declared.mp (h.1 c hc), by simp [base_atoms h]⟩

theorem sat_base (h : w.Sat t) (ht : t.atoms = ∅) : w.base.Sat t := ⟨fun c hc => base_declared.mpr (h.1 c hc), by simp [ht]⟩

/-! ### One universe more -/

theorem up_hasType (h : w.HasType t s) : w.up.HasType t s := by
  have := up_has h
  rwa [← tm_up, ← tm_up] at this

theorem HasType.down {l : RawLevel} (h : w.up.HasType t (.sort l)) (ht : w.IsType t) (he : w.IsElem t) : w.HasType t (.sort l) := by
  rw [HasType, tm_up] at h
  exact sort_down ht he h

theorem HasType.up_push (h : w.IsType A) (h' : w.up.IsType A) (ht : (w.push k A h).up.HasType t s) : (w.up.push k A h').HasType t s := by
  have e := Judge.Lawful.up_push (k := k) h h'
  exact e ▸ ht

theorem HasType.prop_down (h : w.up.HasType t (.sort .zero)) (ht : w.IsType t) : w.HasType t (.sort .zero) := by
  rw [HasType, tm_up] at h
  exact Judge.Lawful.prop_down ht h

theorem up_defEq (h : w.DefEq t s) : w.up.DefEq t s := by
  have := up_eq h
  rwa [← tm_up, ← tm_up] at this

theorem up_isProof (h : w.IsProof t) : w.up.IsProof t := by
  obtain ⟨P, hP, h⟩ := h
  have hP := up_has hP; have h := up_has h
  rw [← tm_up] at hP h
  exact ⟨_, hP, h⟩

theorem up_declares {S : Set Name} (h : w.Declares S) : w.up.Declares S := fun c hc => declared_up (h c hc)

theorem up_sat (h : w.Sat t) : w.up.Sat t := ⟨up_declares h.1, fun x hx => up_hasType (h.2 x hx)⟩

theorem IsTyped.up (h : w.IsTyped t) : w.up.IsElem t := by
  rcases h with ⟨T, h⟩ | h
  · have := up_has h
    rw [← tm_up] at this; exact ⟨_, this⟩
  · have := (up_ty h).1
    rwa [← tm_up] at this

theorem Good.up (h : w.Good t) : w.up.GoodE t := ⟨up_sat h.1, IsTyped.up h.2⟩

theorem up_isType (h : w.IsType t) : w.up.IsType t := by
  have := (up_ty h).2
  rwa [← tm_up] at this

end World

/-! ### Reduction -/

variable [B.Lawful]
open Judge.Lawful

theorem Red.refl (t : Tree) : Red B t t := ⟨.refl t, fun _ _ h => Judge.Lawful.refl h⟩

theorem beta_red (A b a : Tree) : Red B (.app (.lam A b) a) (b.inst a) :=
  ⟨⟨fun _ hx => (Tree.atoms_instAt a b 0 hx).elim (fun h => .inl (.inr h)) .inr, fun _ hw c hc =>
    hw c ((Tree.consts_instAt Φ a b 0 hc).elim (fun h => .inl (.inr h)) .inr)⟩, fun _ _ => beta⟩

theorem zeta_red (A v b : Tree) : Red B (.letE A v b) (b.inst v) :=
  ⟨⟨fun _ hx => (Tree.atoms_instAt v b 0 hx).elim .inr fun h => .inl (.inr h), fun _ hw c hc =>
    hw c ((Tree.consts_instAt Φ v b 0 hc).elim .inr fun h => .inl (.inr h))⟩, fun _ _ => zeta⟩

theorem Red.trans {a b c : Tree} (h1 : Red B a b) (h2 : Red B b c) : Red B a c :=
  ⟨h1.1.trans h2.1, fun w hs ht => have e := h1.2 w hs ht; Judge.Lawful.trans e (h2.2 w (h1.1.sat hs) (World.right e))⟩

end Soulgem
