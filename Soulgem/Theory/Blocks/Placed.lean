module

public import Soulgem.Theory.Blocks.BlockLaws
public import Soulgem.Theory.Blocks.ClosedStruct
public import Metalean.SetSemantics.Denotation
public import Metalean.Injectivity.Identity

/-! A block of the file at its place in an environment. -/

@[expose] public noncomputable section

universe u

namespace Metalean

section
variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)

theorem Head.ctorCtx_instL (E : Env ζ) {c} :
    (η.ctorCtx E s c){ls} = (E.get η).block.params{ls} ++ (η.own ls).fieldTele E s c := by
  rw [ctorCtx, Ctx.instL_append]
  erw [IndArgs.fieldTele_instL]
  rfl

end

section
open ZFSet
variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {Γ : Ctx ζ ℓ 0 n}

theorem pi_ne_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} {b l} : ¬E[Γ] ⊢ .forallE A b ≡ .sort l typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_pi, pi, eval_eq E Γ (.sort _), evaluate] at e

end

end Metalean

namespace Soulgem

open Metalean

def Tree.head : Tree → Tree
  | .app f _ => f.head
  | t => t

def Tree.args : Tree → List Tree
  | .app f a => f.args ++ [a]
  | _ => .nil

section
variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {m : Nat}

structure IsPlaced (Φ : Table) (E : Env ζ) (pl : Place) (b : RawBlock) (η : Head ζ (.inductive ι)) : Prop where
  reads : ReadsAt Φ E pl b η
  nodup : b.names.Nodup
  terms : ∀ m ∈ b.names, constTerm (theBlocks Φ) E pl m = blockTerm E η b m

theorem Part.ctor_get {b : RawBlock} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {k : Name}
    (h : (Part.ctor s c).name b = some k) : ∃ t k', b.types[s.val]? = some t ∧
      (b.ctorsOf t.name)[c.val]? = some k' ∧ k'.name = k ∧ k' ∈ b.ctors ∧ k'.induct = t.name := by
  obtain ⟨t, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k', h2, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.mem_filter.mp (List.mem_of_getElem? h2)
  exact ⟨t, k', h1, h2, rfl, this.1, by simpa using this.2⟩

theorem Tree.args_apps (as : List Tree) (t : Tree) : (t.apps as).args = t.args ++ as := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons a as ih =>
    rw [show t.apps (a :: as) = (Tree.app t a).apps as from rfl, ih]
    simp [Tree.args]

theorem Tree.head_apps (as : List Tree) (t : Tree) : (t.apps as).head = t.head := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => exact ih (.app t a)

theorem IsPlaced.type {b : RawBlock} {η : Head ζ (.inductive ι)} (h : IsPlaced Φ E pl b η) {s : Fin ι.nsorts} {t}
    (ht : b.types[s.val]? = some t) : constTerm (theBlocks Φ) E pl t.name = some ⟨_, η.formerTerm E s⟩ :=
  (h.terms _ (by
    simp only [RawBlock.names, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨t, List.mem_of_getElem? ht, rfl⟩))).trans
    (blockTerm_of h.nodup (p := Part.type s) (by simp [Part.name, ht]) E η)

theorem IsPlaced.ctor {b : RawBlock} {η : Head ζ (.inductive ι)} (h : IsPlaced Φ E pl b η) {k : Ctor}
    (hk : k ∈ b.ctors) : ∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (t : IndType), b.types[s.val]? = some t ∧
      (b.ctorsOf t.name)[c.val]? = some k ∧ k.induct = t.name := by
  have hkm : k.toConst ∈ b.members := by
    simp only [RawBlock.members, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, hk, rfl⟩)
  obtain ⟨_, _, h1, _⟩ := h.reads.typed _ hkm
  obtain ⟨p, h2, -⟩ := blockTerm_part h1
  obtain ⟨s, c, rfl⟩ := Part.ctor_of h.nodup hk h2
  obtain ⟨t, k', h3, h4, h5, h6, h7⟩ := Part.ctor_get h2
  have hn := h.nodup
  unfold RawBlock.names at hn
  have hn := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  obtain rfl := List.inj_on_of_nodup_map hn h6 hk h5
  exact ⟨s, c, t, h3, h4, h7⟩

end

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place}

theorem Builds.exact {c : Name} {b : RawBlock} (hE : Builds (theBlocks Φ) E pl) (hd : Φ.decl c = some (.block b))
    {i : Nat} (hc : pl c = some i) : ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pl₀ : Place) (pre : E₀.Prefix E) (ι : IndSig)
      (I : Inductive ζ₀ ι) (η : Head ζ (.inductive ι)), ζ.lookup i = some ⟨_, η⟩ ∧ (E.get η).block = I.map pre.sigs ∧
      Exact Φ E₀ pl₀ b I ∧ pl₀ c = none ∧ ∀ a j, pl₀ a = some j → pl a = some j := by
  induction hE with
  | nil => cases hc
  | @snoc ζ E pl c₀ d₀ sig₀ e₀ _ hn hd₀ he _ ih =>
    have mono : ∀ a j, pl a = some j → Function.update pl c₀ (some E.size) a = some j := by
      intro a j h
      rwa [Function.update_of_ne]
      rintro rfl
      rw [hn] at h; cases h
    by_cases h : c = c₀
    · subst h
      rw [Function.update_self] at hc
      cases hc
      rw [hd] at hd₀; cases hd₀
      simp only [trEntry] at he
      split at he
      · obtain ⟨⟨ι, I⟩, h1, h2⟩ := Option.map_eq_some_iff.mp he
        cases h2
        exact ⟨ζ, E, pl, .step .refl, ι, I, .here, by simp [Sigs.lookup, E.size_eq],
          by rw [Env.get_here]; rfl, (theBlocks_entry h1).1.exact, hn, mono⟩
      · cases he
    · rw [Function.update_of_ne h] at hc
      obtain ⟨ζ₀, E₀, pl₀, pre, ι, I, η, h3, h4, h5, h6, h7⟩ := ih hc
      refine ⟨ζ₀, E₀, pl₀, .step pre, ι, I, .there η, Sigs.lookup_map (Sigs.Prefix.step .refl) h3, ?_, h5, h6,
        fun a j h => mono a j (h7 a j h)⟩
      rw [Env.get_there, Entry.block_map, h4, Inductive.map_map]; rfl

theorem Builds.placed {c : Name} {b : RawBlock} (hE : Builds (theBlocks Φ) E pl) (hd : Φ.decl c = some (.block b))
    (hc : (pl c).isSome) : ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pl₀ : Place) (pre : E₀.Prefix E) (ι : IndSig)
      (I : Inductive ζ₀ ι) (η : Head ζ (.inductive ι)), IsPlaced Φ E pl b η ∧ (E.get η).block = I.map pre.sigs ∧
      Exact Φ E₀ pl₀ b I ∧ pl₀ c = none ∧ ∀ a j, pl₀ a = some j → pl a = some j := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨ζ₀, E₀, pl₀, pre, ι, I, η, h1, h2⟩ := hE.exact hd hi
  obtain ⟨ι', η', h3, h4, -⟩ := hE.reads hi hd
  cases h3.symm.trans h1
  exact ⟨ζ₀, E₀, pl₀, pre, ι, I, η, ⟨h4, Φ.names_nodup hd, fun m hm => by
    simp [constTerm, Φ.home_of_declares hd hm, hi, h1, headTerm, hd, theBlocks]⟩, h2⟩

end Soulgem
