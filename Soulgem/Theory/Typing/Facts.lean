/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* mathlib, Mathlib/Logic/Relation.lean
  Copyright (c) 2018 Johannes Hölzl. Authors: Johannes Hölzl. Apache 2.0.
-/
module

public import Soulgem.Theory.Typing.Translate
public import Metalean.Typing.TypeEq
public import Metalean.Injectivity.Inversion
public import Metalean.SubjectReduction

@[expose] public section

section

universe u

theorem List.ofFn_fin_append {α : Type u} {m n : Nat} (xs : Fin m → α) (ys : Fin n → α) :
    List.ofFn (Metalean.Fin.append xs ys) = List.ofFn xs ++ List.ofFn ys := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_ofFn, List.getElem_append]
  split
  · rename_i h
    rw [List.length_ofFn] at h
    exact (Metalean.Fin.append_left xs ys ⟨i, h⟩).trans (List.getElem_ofFn ..).symm
  · rename_i h
    rw [List.length_ofFn] at h
    simp only [List.getElem_ofFn, List.length_ofFn]
    rw [← Metalean.Fin.append_right xs ys ⟨i - m, by omega⟩]
    exact congrArg _ (Fin.ext (by simp; omega))

namespace Metalean.ReflTransGen

variable {α : Type u} {r : α → α → Prop} {a b c : α}

theorem trans (h : ReflTransGen r a b) (k : ReflTransGen r b c) : ReflTransGen r a c := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact ih.tail e

theorem single (h : r a b) : ReflTransGen r a b := .tail .refl h

theorem head (h : r a b) (k : ReflTransGen r b c) : ReflTransGen r a c := (single h).trans k

@[elab_as_elim]
theorem head_induction_on {P : ∀ a, ReflTransGen r a b → Prop} {a : α} (h : ReflTransGen r a b) (refl : P b .refl)
    (head : ∀ {a c} (h' : r a c) (h : ReflTransGen r c b), P c h → P a (.head h' h)) : P a h := by
  induction h with
  | refl => exact refl
  | tail h k ih => exact ih (P := fun _ h => P _ (h.tail k)) (head k .refl refl) fun h h' => head h (h'.tail k)

theorem cases_head (h : ReflTransGen r a b) : a = b ∨ ∃ c, r a c ∧ ReflTransGen r c b := by
  induction h using head_induction_on with
  | refl => exact .inl rfl
  | head h k _ => exact .inr ⟨_, h, k⟩

end Metalean.ReflTransGen

end

namespace Soulgem

open Metalean

theorem proj_major {ζ : Sigs} {E : Env ζ} {ℓ n i : Nat} {Γ : Ctx ζ ℓ 0 n} {e T : Expr ζ ℓ n}
    (hE : EnvWF E) (h : E[Γ] ⊢ .proj i e : T) : ∃ A, E[Γ] ⊢ e : A :=
  have ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := h.proj_typed hE
  ⟨_, hm⟩

variable {Φ : Table} (B : Blocks Φ)

/-- The environments of the file: each entry is the translation of one record, no record twice. -/
inductive Builds : {ζ : Sigs} → Env ζ → Place → Prop
  | nil : Builds .nil (fun _ => none)
  | snoc {ζ : Sigs} {E : Env ζ} {pl : Place} {c : Name} {d : RawDecl} {sig : Sig}
      {e : Entry ζ sig} :
      Builds E pl → pl c = none → Φ.decl c = some d → trEntry B E pl c d = some ⟨sig, e⟩ →
      EntryWF E e → Builds (E.snoc e) (Function.update pl c (some E.size))

variable {B} in
theorem Builds.envWF {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) : EnvWF E := by
  induction h with
  | nil => exact .nil
  | snoc _ _ _ _ he ih => exact .snoc ih he

structure World where
  {ζ : Sigs}
  {ℓ : Nat}
  {n : Nat}
  env : Env ζ
  place : Place
  builds : Builds B env place
  Γ : Ctx ζ ℓ 0 n
  ctxWF : CtxWF env Γ
  lv : Name → Level ℓ
  val : Nat × Tree → Option (Expr ζ ℓ n)

namespace World

variable {B} (w : World B)

def tr (t : Tree) : Option (Expr w.ζ w.ℓ w.n) := go (interp B w.env w.place w.lv) w.val [] t

def Declares (S : Set Name) : Prop := ∀ c ∈ S, (w.place c).isSome

def HasType (t A : Tree) : Prop :=
  ∃ t' A', w.tr t = some t' ∧ w.tr A = some A' ∧ w.env[w.Γ] ⊢ t' : A'

def IsType (A : Tree) : Prop := ∃ A', w.tr A = some A' ∧ w.env[w.Γ] ⊢ A' typ

def IsTyped (t : Tree) : Prop := ∃ t' A', w.tr t = some t' ∧ w.env[w.Γ] ⊢ t' : A'

def Sat (t : Tree) : Prop :=
  w.Declares (t.consts Φ) ∧ ∀ x ∈ t.atoms, w.HasType (.atom x.1 x.2) x.2

end World

structure Supp (t r : Tree) : Prop where
  atoms : r.atoms ⊆ t.atoms
  consts : ∀ w : World B, w.Declares (t.consts Φ) → w.Declares (r.consts Φ)

def EqF (a b : Tree) : Prop :=
  ∀ w : World B, w.Sat a → w.Sat b → ∀ a' b' A B, w.tr a = some a' → w.tr b = some b' →
    w.env[w.Γ] ⊢ a' : A → w.env[w.Γ] ⊢ b' : B → w.env[w.Γ] ⊢ a' ≡ b' : A

def Red (a r : Tree) : Prop :=
  Supp B a r ∧ ∀ w : World B, w.Sat a → ∀ a' A, w.tr a = some a' → w.env[w.Γ] ⊢ a' : A →
    ∃ r', w.tr r = some r' ∧ w.env[w.Γ] ⊢ a' ≡ r' : A

def TyOnly (t A : Tree) : Prop :=
  Supp B t A ∧ ∀ w : World B, w.Sat t → w.IsTyped t → w.HasType t A

def Typed (t A : Tree) : Prop :=
  Supp B t A ∧ ∀ w : World B, w.Sat t → w.HasType t A

def Check (t A : Tree) : Prop :=
  ∀ w : World B, w.Sat t → w.Sat A → w.IsType A → w.HasType t A

def ext (Φ : Table) (c : Name) (p : Option Tree) : Set Name :=
  match Φ.decl c with
  | none => ∅
  | some (.block b) => (RawDecl.block b).consts Φ \ {c}
  | some d => d.consts Φ ∪ (match p with | none => ∅ | some t => t.consts Φ)

def ClosedHasType {ζ : Sigs} (E : Env ζ) (pl : Place) (ps : List Name) (p A : Tree)
    (S : Option (Level ps.length)) : Prop :=
  ∃ p' A' : Expr ζ ps.length 0,
    trClosed B E pl ps p = some p' ∧ trClosed B E pl ps A = some A' ∧
    E[.nil] ⊢ p' : A' ∧ ∀ l ∈ S, E[.nil] ⊢ A' : .sort l

def ValueOK {ζ : Sigs} (E : Env ζ) (pl : Place) : RawDecl → Option Tree → Prop
  | .thm ps A, some p => ClosedHasType B E pl ps p A (some .zero)
  | .opaque ps A, some p => ClosedHasType B E pl ps p A none
  | .thm _ _, none | .opaque _ _, none => False
  | _, some _ => False
  | _, none => True

def AdmitsOver {ζ : Sigs} (E : Env ζ) (pl : Place) (c : Name) (p : Option Tree) : Prop :=
  ∃ d sig e, Φ.decl c = some d ∧ trEntry B E pl c d = some ⟨sig, e⟩ ∧ EntryWF E e ∧ ValueOK B E pl d p

def Checked (c : Name) (p : Option Tree) : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ) (pl : Place), Builds B E pl → pl c = none →
    (∀ a ∈ ext Φ c p, (pl a).isSome) → AdmitsOver B E pl c p

def StandardAxioms : Set Name := {`propext, `Classical.choice, `Quot.sound}

def StatementReaches (Φ : Table) : Name → Name → Prop :=
  ReflTransGen fun x y => ∃ d, Φ.decl x = some d ∧ y ∈ d.consts Φ

/-- A standard axiom is one of the three names with its whole closure equal to our copies. -/
def IsStandard (Φ : Table) (c : Name) : Prop :=
  c ∈ StandardAxioms ∧ ∀ a, StatementReaches Φ c a → Φ.decl a = Φ.fixed a

def ExtraAxiom (Φ : Table) (c : Name) : Prop :=
  (∃ ps A, Φ.decl c = some (.axiom ps A)) ∧ ¬ IsStandard Φ c

structure Mark (rank : Name → Nat) (out : Name → Bool) (c : Name) (p : Option Tree) : Prop where
  checked : Checked B c p
  down : ∀ a ∈ ext Φ c p, a ∈ Φ.safe ∧ rank a < rank c
  outside : out c = true ↔ ExtraAxiom Φ c ∨ ∃ a ∈ ext Φ c p, out a = true

inductive Derives (pf : Name → Option Tree) : {ζ : Sigs} → Env ζ → Place → Prop
  | nil : Derives pf .nil (fun _ => none)
  | snoc {ζ : Sigs} {E : Env ζ} {pl : Place} {c : Name} {d : RawDecl} {sig : Sig}
      {e : Entry ζ sig} :
      Derives pf E pl → pl c = none → Φ.decl c = some d → trEntry B E pl c d = some ⟨sig, e⟩ →
      EntryWF E e → ValueOK B E pl d (pf c) → (∀ a ∈ ext Φ c (pf c), (pl a).isSome) →
      Derives pf (E.snoc e) (Function.update pl c (some E.size))

def Reaches (Φ : Table) (pf : Name → Option Tree) : Name → Name → Prop :=
  ReflTransGen fun x y => y ∈ ext Φ x (pf x)

def ClosedSet (Φ : Table) (pf : Name → Option Tree) (S : List Name) : Prop :=
  ∀ c ∈ S, ∀ a ∈ ext Φ c (pf c), a ∈ S

def AllChecked (pf : Name → Option Tree) : Prop :=
  ∃ rank : Name → Nat, ∀ c ∈ Φ.safe,
    Checked B c (pf c) ∧ ∀ a ∈ ext Φ c (pf c), a ∈ Φ.safe ∧ rank a < rank c

def Derivable (pf : Name → Option Tree) : Prop :=
  ClosedSet Φ pf Φ.safe ∧ ∀ S ⊆ Φ.safe, ClosedSet Φ pf S →
    ∃ (ζ : Sigs) (E : Env ζ) (pl : Place), Derives B pf E pl ∧ ∀ c, (pl c).isSome ↔ c ∈ S

variable {B}

theorem Derives.builds {pf : Name → Option Tree} {ζ : Sigs} {E : Env ζ} {pl : Place}
    (h : Derives B pf E pl) : Builds B E pl := by
  induction h with
  | nil => exact .nil
  | snoc _ hn hd he hwf _ _ ih => exact .snoc ih hn hd he hwf

theorem world_of_marks {rank : Name → Nat} {out : Name → Bool} {pf : Name → Option Tree}
    (S : List Name) (hm : ∀ c ∈ S, Mark B rank out c (pf c))
    (hc : ClosedSet Φ pf S) :
    ∃ (ζ : Sigs) (E : Env ζ) (pl : Place), Derives B pf E pl ∧ ∀ c, (pl c).isSome ↔ c ∈ S := by
  classical
  induction S using List.induction_on_max rank with
  | nil => exact ⟨_, _, _, .nil, by simp⟩
  | insert c S T hcS hmax hT ih =>
    have lower : ∀ b ∈ T, ∀ a ∈ ext Φ b (pf b), a ∈ S := by
      intro b hb a ha
      rcases (hT a).mp (hc b hb a ha) with rfl | h
      · have h1 := ((hm b hb).down a ha).2
        rcases (hT b).mp hb with rfl | hbS
        · exact absurd h1 (Nat.lt_irrefl _)
        · exact absurd (hmax b hbS) (Nat.not_le.mpr h1)
      · exact h
    obtain ⟨ζ, E, pl, hD, hpl⟩ := ih (fun b hb => hm b ((hT b).mpr (.inr hb)))
      (fun b hb => lower b ((hT b).mpr (.inr hb)))
    have hself := (hT c).mpr (.inl rfl)
    have hdecl : ∀ a ∈ ext Φ c (pf c), (pl a).isSome :=
      fun a ha => (hpl a).mpr (lower c hself a ha)
    have hnone : pl c = none := by
      have := mt (hpl c).mp hcS
      simpa using this
    obtain ⟨d, sig, e, hd, he, hwf, hv⟩ := (hm c hself).checked E pl hD.builds hnone hdecl
    refine ⟨_, _, _, .snoc hD hnone hd he hwf hv hdecl, fun a => ?_⟩
    by_cases hac : a = c
    · subst hac; simp [hself]
    · simp [hpl a, hT a, hac]

theorem marks_sound {rank : Name → Nat} {out : Name → Bool} {pf : Name → Option Tree}
    (hm : ∀ c ∈ Φ.safe, Mark B rank out c (pf c)) :
    Derivable B pf ∧
      ∀ c ∈ Φ.safe, (out c = true ↔ ∃ a, Reaches Φ pf c a ∧ ExtraAxiom Φ a) := by
  refine ⟨⟨fun c hc a ha => ((hm c hc).down a ha).1, fun S hS hc =>
    world_of_marks S (fun c h => hm c (hS h)) hc⟩, ?_⟩
  have fwd : ∀ n c, rank c = n → c ∈ Φ.safe → out c = true →
      ∃ a, Reaches Φ pf c a ∧ ExtraAxiom Φ a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hn hc ho
      rcases (hm c hc).outside.mp ho with h | ⟨a, ha, hao⟩
      · exact ⟨c, .refl, h⟩
      · obtain ⟨has, hlt⟩ := (hm c hc).down a ha
        obtain ⟨b, h1, h2⟩ := ih (rank a) (hn ▸ hlt) a rfl has hao
        exact ⟨b, .head ha h1, h2⟩
  refine fun c hc => ⟨fwd _ c rfl hc, ?_⟩
  rintro ⟨a, h, hx⟩
  induction h using ReflTransGen.head_induction_on with
  | refl => exact (hm _ hc).outside.mpr (.inl hx)
  | head ha _ ih => exact (hm _ hc).outside.mpr (.inr ⟨_, ha, ih ((hm _ hc).down _ ha).1⟩)

theorem AllChecked.of_marks {rank : Name → Nat} {out : Name → Bool} {pf : Name → Option Tree}
    (hm : ∀ c ∈ Φ.safe, Mark B rank out c (pf c)) : AllChecked B pf :=
  ⟨rank, fun c hc => ⟨(hm c hc).checked, (hm c hc).down⟩⟩

theorem AllChecked.marks {pf : Name → Option Tree} (h : AllChecked B pf) :
    ∃ (rank : Name → Nat) (out : Name → Bool), ∀ c ∈ Φ.safe, Mark B rank out c (pf c) := by
  classical
  obtain ⟨rank, h⟩ := h
  refine ⟨rank, fun c => decide (∃ a, Reaches Φ pf c a ∧ ExtraAxiom Φ a), fun c hc =>
    ⟨(h c hc).1, (h c hc).2, ?_⟩⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, h, hx⟩
    rcases ReflTransGen.cases_head h with rfl | ⟨b, h1, h2⟩
    · exact .inl hx
    · exact .inr ⟨b, h1, a, h2, hx⟩
  · rintro (h | ⟨b, h1, a, h2, hx⟩)
    · exact ⟨c, .refl, h⟩
    · exact ⟨a, .head h1 h2, hx⟩

theorem AllChecked.derivable {pf : Name → Option Tree} (h : AllChecked B pf) : Derivable B pf :=
  have ⟨_, _, hm⟩ := h.marks
  (marks_sound hm).1

theorem Supp.refl (t : Tree) : Supp B t t := ⟨fun _ h => h, fun _ h => h⟩

theorem Supp.trans {t r s : Tree} (h1 : Supp B t r) (h2 : Supp B r s) : Supp B t s :=
  ⟨fun _ h => h1.atoms (h2.atoms h), fun w h => h2.consts w (h1.consts w h)⟩

theorem Supp.sat {t r : Tree} (h : Supp B t r) {w : World B} (hs : w.Sat t) : w.Sat r :=
  ⟨h.consts w hs.1, fun x hx => hs.2 x (h.atoms hx)⟩

theorem Supp.of_sub {t r : Tree} (hc : r.consts Φ ⊆ t.consts Φ) (ha : r.atoms ⊆ t.atoms) :
    Supp B t r := ⟨ha, fun _ h c hr => h c (hc hr)⟩

theorem check_conv {t U A : Tree} (h1 : Typed B t U) (h2 : EqF B U A) : Check B t A := by
  intro w hst hsA hA
  obtain ⟨t', U', ht, hU, htU⟩ := h1.2 w hst
  obtain ⟨A', hA', l, hl⟩ := hA
  obtain ⟨k, hk⟩ := htU.regular
  exact ⟨t', A', ht, hA', .defeqDF (h2 w (h1.1.sat hst) hsA U' A' _ _ hU hA' hk hl) htU⟩

theorem Builds.closed (hB : B.Lawful) {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) :
    ∀ c d, (pl c).isSome → Φ.decl c = some d → ∀ a ∈ d.consts Φ, (pl a).isSome := by
  induction h with
  | nil => intro c d h; simp at h
  | @snoc ζ E pl c₀ d₀ sig e _ hn hd he _ ih =>
    have up : ∀ a, (pl a).isSome → (Function.update pl c₀ (some E.size) a).isSome := by
      intro a ha
      by_cases hac : a = c₀
      · subst hac; simp
      · simpa [Function.update_of_ne hac] using ha
    intro c d hc hdc a ha
    by_cases hac : a = c₀
    · subst hac; simp
    · by_cases hcc : c = c₀
      · subst hcc
        rw [hd] at hdc; cases hdc
        exact up a (trEntry_consts hB E pl c _ _ he a ha hac)
      · rw [Function.update_of_ne hcc] at hc
        exact up a (ih c d hc hdc a ha)

theorem World.tr_pi {w : World B} {A B' : Tree} {P} (h : w.tr (.pi A B') = some P) :
    ∃ A₁ B₁, w.tr A = some A₁ ∧ P = .forallE A₁ B₁ ∧
      go (interp B w.env w.place w.lv) (Val.up w.val) (upBv []) B' = some B₁ := by
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨A₁, h1, B₁, h2, rfl⟩ := h
  exact ⟨A₁, B₁, h1, rfl, h2⟩

theorem app_supp {f A C a : Tree} (h : Supp B f (.pi A C)) : Supp B (.app f a) (C.inst a) := by
  refine ⟨fun x hx => ?_, fun w hw c hc => ?_⟩
  · rcases Tree.atoms_instAt a C 0 hx with hx | hx
    · exact .inl (h.atoms (.inr hx))
    · exact .inr hx
  · rcases Tree.consts_instAt Φ a C 0 hc with hc | hc
    · exact h.consts w (fun d hd => hw d (.inl hd)) c (.inr hc)
    · exact hw c (.inr hc)

theorem app_check {f F A C a : Tree} (h1 : Typed B f F) (h2 : Red B F (.pi A C))
    (h3 : Check B a A) : Typed B (.app f a) (C.inst a) := by
  have hpi : Supp B f (.pi A C) := h1.1.trans h2.1
  refine ⟨app_supp hpi, fun w h => ?_⟩
  have hf : w.Sat f := (Supp.of_sub Set.subset_union_left Set.subset_union_left).sat h
  have ha : w.Sat a := (Supp.of_sub Set.subset_union_right Set.subset_union_right).sat h
  obtain ⟨f', F', hf', hF', hfF⟩ := h1.2 w hf
  obtain ⟨k, hk⟩ := hfF.regular
  obtain ⟨P, hP, hFP⟩ := h2.2 w (h1.1.sat hf) F' _ hF' hk
  obtain ⟨A', C', hA', rfl, hC'⟩ := World.tr_pi hP
  have hsA : w.Sat A :=
    (hpi.trans (.of_sub Set.subset_union_left Set.subset_union_left)).sat hf
  obtain ⟨a', A'', ha', hA'', haA⟩ := h3 w ha hsA ⟨A', hA', hFP.right.forallE_inv.1⟩
  rw [hA'] at hA''; cases hA''
  refine ⟨.app f' a', C'.inst a', ?_, go_inst _ a C w.val a' C' ha' hC',
    (Defeq.defeqDF hFP hfF).app haA⟩
  simp only [World.tr] at hf' ha'
  simp [World.tr, go, hf', ha']

def World.closed {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds B E pl) (ps : List Name) :
    World B := ⟨E, pl, hE, .nil, .nil, ownLevel ps, noVal⟩

theorem closed_type {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds B E pl) {ps : List Name}
    {A : Tree} {l : RawLevel} (hA : A.atoms = ∅) (hlA : A.levelsIn ps) (hps : ps.Nodup)
    (h1 : Typed B A (.sort l)) (hn : ∀ a ∈ A.consts Φ, (pl a).isSome) :
    ∃ A', trClosed B E pl ps A = some A' ∧ E[.nil] ⊢ A' : .sort (l.eval (ownLevel ps)) := by
  obtain ⟨A', S, hA', hS, hAS⟩ := h1.2 (.closed hE ps) ⟨hn, by simp [hA]⟩
  simp only [World.tr, go, Option.some.injEq] at hS
  subst hS
  exact ⟨A', by rw [trClosed, ite_eq_left ⟨hlA, hps⟩]; exact hA', hAS⟩

theorem closed_value {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds B E pl) {ps : List Name}
    {A p : Tree} {A'} (hA : A.atoms = ∅) (hp : p.atoms = ∅) (hlp : p.levelsIn ps)
    (h2 : Check B p A) (hn : ∀ a ∈ A.consts Φ, (pl a).isSome)
    (hm : ∀ a ∈ p.consts Φ, (pl a).isSome) (hA' : trClosed B E pl ps A = some A')
    (hT : E[.nil] ⊢ A' typ) : ∃ p', trClosed B E pl ps p = some p' ∧ E[.nil] ⊢ p' : A' := by
  unfold trClosed at hA'
  split at hA'
  · next h =>
    obtain ⟨p', A'', hp', hA'', hpA⟩ :=
      h2 (.closed hE ps) ⟨hm, by simp [hp]⟩ ⟨hn, by simp [hA]⟩ ⟨A', hA', hT⟩
    cases hA'.symm.trans hA''
    exact ⟨p', by rw [trClosed, ite_eq_left ⟨hlp, h.2⟩]; exact hp', hpA⟩
  · cases hA'

section
variable {c : Name} {ps : List Name} {A p : Tree} {l : RawLevel} (hA : A.atoms = ∅)
  (hlA : A.levelsIn ps) (hps : ps.Nodup) (h1 : Typed B A (.sort l))
include hA hlA hps h1

theorem axiom_law (hd : Φ.decl c = some (.axiom ps A)) : Checked B c none := by
  intro ζ E pl hE _ hn
  obtain ⟨A', e1, hT⟩ := closed_type hE hA hlA hps h1
    fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, Option.map_some], .axiom ⟨_, hT⟩, trivial⟩

variable (hp : p.atoms = ∅) (hlp : p.levelsIn ps) (h2 : Check B p A)
include hp hlp h2

theorem def_law (hd : Φ.decl c = some (.def ps A p)) : Checked B c none := by
  intro ζ E pl hE _ hn
  have nA : ∀ a ∈ A.consts Φ, (pl a).isSome :=
    fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  obtain ⟨A', e1, hT⟩ := closed_type hE hA hlA hps h1 nA
  obtain ⟨p', e2, hv⟩ := closed_value hE hA hp hlp h2 nA
    (fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])) e1 ⟨_, hT⟩
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, e2, Option.bind_some, Option.map_some],
    .def ⟨_, hT⟩ hv, trivial⟩

theorem value_law (hd : Φ.decl c = some (.thm ps A))
    (h3 : ∀ {ℓ : Nat} (lv : Name → Level ℓ), l.eval lv = .zero) : Checked B c (some p) := by
  intro ζ E pl hE _ hn
  have nA : ∀ a ∈ A.consts Φ, (pl a).isSome :=
    fun a ha => hn a (by simp [ext, hd, RawDecl.consts, ha])
  obtain ⟨A', e1, hT⟩ := closed_type hE hA hlA hps h1 nA
  obtain ⟨p', e2, hv⟩ := closed_value hE hA hp hlp h2 nA
    (fun a ha => hn a (by simp [ext, hd, ha])) e1 ⟨_, hT⟩
  rw [h3] at hT
  exact ⟨_, _, _, hd, by simp only [trEntry, e1, Option.map_some], .opaque hv ⟨_, hT⟩,
    p', A', e2, e1, hv, by simpa using hT⟩

end

variable (B)

def ConstTypeLaw (own : RawDecl → Prop) : Prop :=
  ∀ c d ps A ls, Φ.decl (Φ.home c) = some d → own d → Φ.typeOf c = some (ps, A) →
    ls.length = ps.length → Typed B (.const c ls) (A.instL ps ls)

def ProjLaw : Prop :=
  ∀ S b k i us ps fs (h : i < fs.length), Φ.decl (Φ.home S) = some (.block b) →
    (∃ c ∈ b.ctors, c.name = k ∧ c.induct = S) → ps.length = b.nparams →
    Red B (.proj S i (.apps (.const k us) (ps ++ fs))) fs[i]

def IotaLaw : Prop :=
  ∀ r k R u ls us before is ps fs, Φ.rule r k = some (R, u) → ls.length = R.params.length →
    before.length = R.nparams + R.nmotives + R.nminors → is.length = R.nindices →
    fs.length = u.nfields →
    Red B (.apps (.const r ls) (before ++ is ++ [.apps (.const k us) (ps ++ fs)]))
      ((u.rhs.instL R.params ls).apps (before ++ fs))

variable {B}

theorem foo_refused {rank : Name → Nat} {out : Name → Bool} {foo : Name} {ps : List Name}
    {A : Tree} {ls : List RawLevel} (hd : Φ.decl foo = some (.thm ps A)) :
    ¬ Mark B rank out foo (some (.const foo ls)) := by
  intro h
  have : foo ∈ ext Φ foo (some (.const foo ls)) := by
    simp [ext, hd, Tree.consts, Φ.home_eq hd rfl]
  exact Nat.lt_irrefl _ (h.down foo this).2

theorem fake_propext_extra {ps : List Name} {A : Tree}
    (hd : Φ.decl `propext = some (.axiom ps A)) (hf : Φ.fixed `propext ≠ some (.axiom ps A)) :
    ExtraAxiom Φ `propext :=
  ⟨⟨ps, A, hd⟩, fun h => hf ((h.2 _ .refl).symm.trans hd)⟩

theorem fake_iff_extra {ps : List Name} {A : Tree} (hd : Φ.decl `propext = some (.axiom ps A))
    (hi : `Iff ∈ A.consts Φ) (hf : Φ.decl `Iff ≠ Φ.fixed `Iff) : ExtraAxiom Φ `propext :=
  ⟨⟨ps, A, hd⟩, fun h => hf (h.2 _ (.single ⟨_, hd, hi⟩))⟩

theorem mutual_refused {rank : Name → Nat} {out : Name → Bool} {a b : Name} {p q : Option Tree}
    (hab : b ∈ ext Φ a p) (hba : a ∈ ext Φ b q) :
    ¬ (Mark B rank out a p ∧ Mark B rank out b q) := by
  rintro ⟨ha, hb⟩
  exact Nat.lt_asymm (ha.down b hab).2 (hb.down a hba).2

theorem bad_refused {bad : Name} {d : RawDecl} (hd : Φ.decl bad = some d)
    {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds B E pl) (h0 : pl bad = none)
    (hn : ∀ a ∈ ext Φ bad none, (pl a).isSome) (ht : trEntry B E pl bad d = none) :
    ¬ Checked B bad none := by
  intro h
  obtain ⟨d', sig, e, hd', he, _⟩ := h E pl hE h0 hn
  rw [hd] at hd'
  cases hd'
  rw [ht] at he
  cases he

theorem checked_self_empty {c : Name} {p : Option Tree} (hc : c ∈ ext Φ c p) : Checked B c p := by
  intro ζ E pl hE h0 hn
  have := hn c hc
  simp [h0] at this

variable (B) in
def SplitMark (rank : Name → Nat) (c : Name) : Prop :=
  (∃ p, Checked B c p) ∧ ∃ p, ∀ a ∈ ext Φ c p, a ∈ Φ.safe ∧ rank a < rank c

theorem split_accepts_foo {rank : Name → Nat} {foo : Name} {ls : List RawLevel} {q : Tree}
    (h1 : Checked B foo (some (.const foo ls)))
    (h2 : ∀ a ∈ ext Φ foo (some q), a ∈ Φ.safe ∧ rank a < rank foo) :
    SplitMark B rank foo :=
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

end Soulgem
