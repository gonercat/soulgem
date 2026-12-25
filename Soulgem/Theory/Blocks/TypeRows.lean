/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/NormalForm/Syntax.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
module

public import Soulgem.Checker.Recursors.RecLaws
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Checker.Infer.ValTy
public import Soulgem.Theory.Blocks.TrClosed
public import Soulgem.Theory.Blocks.Proper
public import Soulgem.Theory.Blocks.BlockProj

/-! What inference reads of the file: the type of a projection, and the types of literals. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {S : Name} {b : RawBlock} {t : IndType} {k : Ctor}

theorem World.placed_const {B : Blocks Φ} (w : World B) {us : List RawLevel} {e} (h : w.tr (.const S us) = some e) :
    (w.place (Φ.home S)).isSome := by
  rw [World.tr, go_congr _ _ w.val noVal ([]) (by simp [Tree.atoms])] at h
  exact consts_declared w.env w.place w.lv _ ([]) e h _ rfl

theorem World.proj_go {B : Blocks Φ} (w : World B) (i : Nat) {e : Tree} {a} (hj : canProj Φ w.place S) (he : w.tr e = some a) :
    w.tr (.proj S i e) = some (.proj i a) := by
  simp only [World.tr] at he ⊢
  rw [go, ite_eq_left (show (interp B w.env w.place w.lv).proj S = true from hj), he]; rfl

def IndType.Big (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun _ p _ => p) ∨ ∃ f l, t.type.cut b.nparams = some (f, .sort l) ∧ ¬ LevelEq l .zero

structure OneCtor (Φ : Table) (S : Name) (b : RawBlock) (t : IndType) (k : Ctor) : Prop extends IsCtor Φ S b t k where
  one : (b.ctorsOf S).length = 1

section
variable (hC : OneCtor Φ S b t k) (w : World (theBlocks Φ)) {us : List RawLevel} {ps : List Tree}
include hC

theorem World.at_params (hj : t.flags.projects) (hp : ps.length = b.nparams) {A} (hA : w.tr ((Tree.const S us).apps ps) = some A)
    (ht : w.env[w.Γ] ⊢ A typ) : ∃ (ι : IndSig) (η : Head w.ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level w.ℓ) (ps' : Subst w.ζ w.ℓ ι.nparams w.n) (h : Projectible ι s c) (T : Expr w.ζ ι.nlevels 0)
      (l : Level w.ℓ), w.tr ((Tree.const k.name us).apps ps) = some ((η.ctorTerm w.env s c){ls}.wkClosed.apps ps') ∧
      w.env[.nil] ⊢ η.ctorTerm w.env s c : T ∧ (∀ p, w.env[w.Γ] ⊢ ps' p : (w.env.get η).block.paramType ls ps' p) ∧
      w.env[w.Γ] ⊢ A ≡ .ind η s ls ps' h.indices : .sort l ∧
      (t.Big b → ∀ f, (w.env.get η).block.ProjAllowed s c f ls) := by
  obtain ⟨_, _, hS, -, -⟩ := go_apps _ _ _ _ _ _ hA
  have hS := w.placed_const hS
  obtain ⟨ζ₀, E₀, pl₀, pre, ι, I, η, hP, hI, hX, -, -⟩ := w.builds.placed hC.decl hS
  obtain ⟨s, c, t', h1, h2, h3⟩ := hP.ctor hC.ctor
  have hn := hP.nodup
  obtain rfl : t' = t := by
    unfold RawBlock.names at hn
    refine List.inj_on_of_nodup_map (List.nodup_append.mp (List.nodup_append.mp hn).1).1 (List.mem_of_getElem? h1) hC.type ?_
    rw [hC.name, ← h3, hC.induct]
  have hk := (hP.terms k.name (by
    simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hC.ctor, rfl⟩))).trans
    (blockTerm_of hn (p := .ctor s c) (by simp [Part.name, h1, h2]) w.env η)
  have hF := hP.type h1
  rw [hC.name] at hF
  obtain ⟨hl, ps₁, is, h4, h5, h6, h7, h8⟩ := w.at_former hF hA ht
  have hsh := hP.reads.shape
  obtain rfl : is = [] := by
    have := h6.length_eq
    rw [List.length_append, h4, hp, hsh.nparams] at this
    exact List.length_eq_zero_iff.mp (by omega)
  rw [List.append_nil] at h6
  have hi : ι.nindices s = 0 := h5.symm
  have hc : ι.nctors s = 1 := by rw [← (hsh.ctors s _ h1).2.1, hC.name]; exact hC.one
  have h : Projectible ι s c := ⟨fun d => Fin.ext (by have := d.isLt; have := c.isLt; omega), fun i => by have := i.isLt; omega,
    (hP.reads.flags s _ h1).proj hj ⟨hc, hi⟩⟩
  have hT := η.ctorTerm_typed w.builds.envWF s c
  refine ⟨ι, η, s, c, _, _, h, _, (w.env.get η).block.level{rawLevels w.lv us hl}, (w.ctor_params hk ⟨_, hT⟩ hl h4 h6 h8).1, hT, h8, ?_, fun hb f => ?_⟩
  · rw [h.indices_eq (toFn [] h5)]; exact h7
  rcases hb with hb | ⟨g, l, h9, h11⟩
  · exact ((hP.reads.flags s _ h1).small hb).projAllowed _ c f
  · intro hz
    have h12 : ((t'.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (.sort .zero, .sort l) := by
      rw [← hsh.nparams, h9, hi]; rfl
    obtain ⟨h13, h14⟩ := hX.spelled s _ _ _ h1 h12
    have h10 : l.levelsIn t'.params := by
      obtain ⟨_, r, _, r1, r2, -⟩ := hX.types s _ h1
      rw [← hsh.nparams, h9] at r1
      cases r1
      unfold readAt at r2
      split at r2
      · next h15 => exact h15.1
      · cases r2
    unfold readAt at h13
    split at h13
    · next h15 =>
      refine absurd (fun {ℓ} lv => ?_) h11
      rw [RawLevel.eval_own h15.2.2 lv h10, h14, show I.level = (I.map pre.sigs).level from rfl, ← hI, hz]
      simp [RawLevel.eval]
    · cases h13

omit hC in
theorem projs_go {e : Tree} {f : Tree} {F a : Expr w.ζ w.ℓ w.n} (hj : canProj Φ w.place S) (hf : w.tr f = some F)
    (he : w.tr e = some a) (i : Nat) : w.tr (f.apps (R.projs S e i)) = some (F.chain a i) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    have e1 : f.apps (R.projs S e (i + 1)) = .app (f.apps (R.projs S e i)) (.proj S i e) := by
      simp [R.projs, List.range_succ, Tree.apps]
    have h2 := w.proj_go i hj he
    simp only [World.tr] at ih h2 ⊢
    rw [e1, go, ih, Option.bind_some, h2]; rfl

theorem projLaw_block (hj : t.flags.projects) : R.ProjLaw (theBlocks Φ) S k.name b.nparams (t.Big b) where
  ctor w us ps e hp _ h := by
    obtain ⟨e', A, -, hA, h3⟩ := h
    obtain ⟨ι, η, s, c, ls, ps', h, T, l, h4, h5, h6, -, -⟩ := w.at_params hC hj hp hA h3.regular
    exact ⟨_, _, h4, (Head.ctor_params w.builds.envWF w.ctxWF h6 h5).choose_spec⟩
  field w us ps e i D C hp _ h hi hw := by
    have hE := w.builds.envWF
    have hΓ := w.ctxWF
    obtain ⟨e', A, he, hA, h3⟩ := h
    obtain ⟨ι, η, s, c, ls, ps', h, T, l, h4, h5, h6, h7, h8⟩ := w.at_params hC hj hp hA h3.regular
    obtain ⟨_, _, hS, -, -⟩ := go_apps _ _ _ _ _ _ hA
    have hS := w.placed_const hS
    have cp : canProj Φ w.place S := by
      simp only [canProj, hS, Table.projects, hC.decl, Bool.true_and, List.any_eq_true]
      exact ⟨t, hC.type, by simp [hC.name, hj]⟩
    obtain ⟨M, P, e1, e2, h9⟩ := hi
    rw [Tree.apps, List.foldl_append] at e1
    cases (projs_go w cp h4 he i).symm.trans e1
    obtain ⟨D', C', e3, rfl, -⟩ := World.tr_pi e2
    have hpr : w.tr (.proj S i e) = some (.proj i e') := w.proj_go i cp he
    refine ⟨_, _, hpr, e3, (Head.chain_next hE hΓ h6 h5 h (.defeqDF h7 h3) h9 ?_).2⟩
    rcases hw with hw | ⟨x, X, e4, h10⟩ | ⟨x, X, e4, e5, h10⟩
    · exact .inl (h8 hw)
    · cases hpr.symm.trans e4; exact .inr (.inl ⟨X, h10⟩)
    · cases e3.symm.trans e4
      simp only [World.tr, go, RawLevel.eval, Option.some.injEq] at e5
      subst e5; exact .inr (.inr h10)
  supp us := .of_const (.of_sub (fun _ h => h) fun _ h => h) (ctor_home hC.toIsCtor)

end

variable {B : Blocks Φ}

def litCtor : Literal → Name × Nat
  | .nat 0 => (`Nat.zero, 0)
  | .nat (_ + 1) => (`Nat.succ, 1)
  | .bytes _ => (`ByteArray.mk, 1)
  | .str _ => (`String.ofByteArray, 2)

theorem expand_ctor (Φ : Table) (l : Literal) :
    ∃ ts, Φ.expand l = (Tree.const (litCtor l).1 ([])).apps ts ∧ ts.length = (litCtor l).2 := by
  rcases l with (_ | n) | s | bs
  · exact ⟨[], rfl, rfl⟩
  · exact ⟨[_], rfl, rfl⟩
  · exact ⟨[_, _], rfl, rfl⟩
  · exact ⟨[_], rfl, rfl⟩

theorem lit_tyOnly (hB : B.Lawful) (l : Literal) {A : Tree} {T : Name}
    (hc : Typed B (.const (litCtor l).1 ([])) A) (hA : A.strip (litCtor l).2 = some (.const T ([]))) : TyOnly B (.lit l) (.const T ([])) := by
  obtain ⟨p1, p2, p3⟩ := Φ.plain_expand l
  obtain ⟨ts, h1, h2⟩ := expand_ctor Φ l
  have hT : ∀ (n : Nat) (A : Tree), A.strip n = some (.const T ([])) → Φ.home T ∈ A.consts Φ := by
    intro n
    induction n with
    | zero => intro A h; cases h; rfl
    | succ n ih =>
      intro A h
      cases A with
      | pi A b => exact .inr (ih b h)
      | _ => cases h
  have hs : Supp B (.lit l) (.const (litCtor l).1 ([])) := (lit_red hB l p1 p2 p3).1.trans
    (.of_sub (fun c hc => by rw [h1, Tree.consts_apps]; exact .inl hc) fun _ h => h.elim)
  refine ⟨⟨fun _ h => h.elim, fun w hw c h => (show c = _ from h) ▸ (hs.trans hc.1).consts w hw _ (hT _ _ hA)⟩, fun w hw hty => ?_⟩
  obtain ⟨e, X, h3, h4⟩ := hty
  have he : w.tr ((Tree.const (litCtor l).1 ([])).apps ts) = some e := by rw [← h1, ← w.tr_lit hB l p1 p2 p3]; exact h3
  have hg : w.Good ((Tree.const (litCtor l).1 ([])).apps ts) := ⟨h1 ▸ (lit_red hB l p1 p2 p3).1.sat hw, e, X, he, h4⟩
  obtain ⟨f', A', h5, h6, h7⟩ := hc.2 w (hs.sat hw)
  have cA : A.Closed := World.closed_of_tr h6
  have := World.HasType.spine (P := A) (ρ := Tree.none) (ts := ts)
    (by rw [Tree.close_closed _ A 0 fun j hj => absurd hj (cA j)]; exact ⟨f', A', h5, h6, h7⟩) hg (h2 ▸ hA) Tree.none_closed
    fun x hx => let ⟨_, _, h, _⟩ := (hg.args x hx).2; World.closed_of_tr h
  obtain ⟨e₁, T', h8, h9, h10⟩ := this
  exact ⟨e₁, T', h3.trans (he.symm.trans h8), h9, h10⟩

def StructRow (Φ : Table) (S k : Name) (np : Nat) (big : Prop) : Prop :=
  ∃ b t c, OneCtor Φ S b t c ∧ t.flags.projects ∧ c.name = k ∧ b.nparams = np ∧ (big → t.Big b)

theorem StructRow.law {S k : Name} {np : Nat} {big : Prop} (h : StructRow Φ S k np big) :
    R.ProjLaw (theBlocks Φ) S k np big := by
  obtain ⟨b, t, c, h1, h2, rfl, rfl, h3⟩ := h
  have := projLaw_block h1 h2
  exact ⟨this.ctor, fun w us ps e i D C a b c d f => this.field w us ps e i D C a b c d (f.imp_left h3), this.supp⟩

def LitRow (Φ : Table) (p : Literal → Prop) (T : Name) : Prop :=
  ∀ l, p l → ∃ A, Φ.typeOf (litCtor l).1 = some (([]), A) ∧ A.strip (litCtor l).2 = some (.const T ([]))

theorem LitRow.law {p : Literal → Prop} {T : Name} (hP : Φ.Proper) (h : LitRow Φ p T) (l : Literal) (hl : p l) :
    TyOnly (theBlocks Φ) (.lit l) (.const T ([])) := by
  obtain ⟨A, h1, h2⟩ := h l hl
  exact lit_tyOnly hP.laws.lawful l (Tree.instL_nil A ▸ hP.typed _ _ _ ([]) h1 rfl) h2

end Soulgem
