module

public import Soulgem.Theory.Blocks.Consts
public import Soulgem.Theory.Blocks.Placed

/-! The blocks of an environment, seen from the environment that also has a new block. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place}

structure Entered (Φ : Table) (E : Env ζ) (pl : Place) (c : Name) (b : RawBlock) {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop where
  placed : Placed Φ E pl b η
  at_ : pl c = some η.position
  ntypes : b.types.length = ι.nsorts
  closed : ∀ t ∈ b.types, ∀ k ∈ b.ctorsOf t.name, k.type.atoms = ∅
  read : ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pl₀ : Place) (pre : E₀.Prefix E) (I : Inductive ζ₀ ι), EnvWF E₀ ∧ InductiveWF E₀ I ∧
    (E.get η).block = I.map pre.sigs ∧ Exact Φ E₀ pl₀ b I ∧ ∀ a j, pl₀ a = some j → pl a = some j

theorem update_mono {c : Name} {i : Nat} (hn : pl c = none) : ∀ a j, pl a = some j → Function.update pl c (some i) a = some j := by
  intro a j h
  rwa [Function.update_of_ne]
  rintro rfl
  rw [hn] at h; cases h

theorem Entered.snoc {c c₀ : Name} {b : RawBlock} {ι : IndSig} {η : Head ζ (.inductive ι)} (h : Entered Φ E pl c b η)
    {sig : Sig} (e : Entry ζ sig) (hn : pl c₀ = none) :
    Entered Φ (E.snoc e) (Function.update pl c₀ (some E.size)) c b η.there := by
  obtain ⟨ζ₀, E₀, pl₀, pre, I, h1, h2, h3, h4, h5⟩ := h.read
  refine ⟨⟨h.placed.names, fun m hm => ⟨?_, (h.placed.at_ m hm).2⟩⟩, update_mono hn _ _ h.at_, h.ntypes, h.closed,
    ζ₀, E₀, pl₀, .step pre, I, h1, h2, ?_, h4, fun a j h' => update_mono hn a j (h5 a j h')⟩
  · exact update_mono hn _ _ (h.placed.at_ m hm).1
  · rw [Env.get_there, Entry.block_map, h3, Inductive.map_map]; rfl

theorem Entered.here {c₀ : Name} {b : RawBlock} {ι : IndSig} {I : Inductive ζ ι} (hE : EnvWF E) (hI : InductiveWF E I)
    (hd : Φ.decl c₀ = some (.block b)) (hx : Exact Φ E pl b I) (hn : pl c₀ = none)
    (ht : b.types.length = ι.nsorts) (hc : ∀ t ∈ b.types, ∀ k ∈ b.ctorsOf t.name, k.type.atoms = ∅) :
    Entered Φ (E.snoc (.inductive I)) (Function.update pl c₀ (some E.size)) c₀ b .here := by
  have h1 : Function.update pl c₀ (some E.size) c₀ = some (Head.here (ζ := ζ) (sig := .inductive ι)).position := by
    rw [Function.update_self, E.size_eq]; rfl
  exact ⟨⟨Φ.names_nodup hd, fun m hm => by rw [Φ.home_of_declares hd hm]; exact ⟨h1, hd⟩⟩, h1, ht, hc,
    ζ, E, pl, .step .refl, I, hE, hI, by rw [Env.get_here, Entry.block_map]; rfl, hx, update_mono hn⟩

theorem Builds.entered {c : Name} {b : RawBlock} (hE : Builds (theBlocks Φ) E pl) (hd : Φ.decl c = some (.block b))
    (hc : (pl c).isSome) : ∃ (ι : IndSig) (η : Head ζ (.inductive ι)), Entered Φ E pl c b η := by
  induction hE with
  | nil => cases hc
  | @snoc ζ E pl c₀ d₀ sig₀ e₀ hE' hn hd₀ he _ ih =>
    by_cases h : c = c₀
    · subst h
      rw [hd] at hd₀; cases hd₀
      simp only [trEntry] at he
      split at he
      · obtain ⟨⟨ι, I⟩, h1, h2⟩ := Option.map_eq_some_iff.mp he
        cases h2
        have h3 := theBlocks_entry h1
        exact ⟨ι, .here, .here hE'.envWF h3.2 hd h3.1.exact hn h3.1.at_.shape.types fun t _ k hk => by
          have hm : k.toConst ∈ b.members := List.mem_append_left _ (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_of_mem_filter (show k ∈ b.ctors.filter _ from hk))))
          obtain ⟨_, A, -, h4, -⟩ := h3.1.at_.typed _ hm
          unfold trClosed at h4
          split at h4
          · exact atoms_of_go _ _ _ _ h4
          · cases h4⟩
      · cases he
    · rw [Function.update_of_ne h] at hc
      obtain ⟨ι, η, h1⟩ := ih hc
      exact ⟨ι, η.there, h1.snoc _ hn⟩

variable {ℓ n : Nat}

theorem Entered.reads {c : Name} {b : RawBlock} {ι : IndSig} {η : Head ζ (.inductive ι)} (h : Entered Φ E pl c b η) (hE : EnvWF E)
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {us : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    (ha : IndArgsEq E Γ (⟨η, us, ps⟩ : IndArgs ζ ℓ n ι) ⟨η, us, ps⟩) {lv : Name → Level ℓ} {ls : List RawLevel}
    (hl : ls.map (·.eval lv) = List.ofFn us) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn ps)) :
    (∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t →
      InstRead E (interp (blockTerms Φ) E pl lv) Γ v ⟨η, us, ps⟩ s t.name ls Ds (restAt ι.nparams t.params ls Ds t.type)) ∧
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) t k, b.types[s.val]? = some t → (b.ctorsOf t.name)[c.val]? = some k →
      CtorRead E (interp (blockTerms Φ) E pl lv) Γ v ⟨η, us, ps⟩ s c k.name ls (restAt ι.nparams k.params ls Ds k.type) := by
  obtain ⟨ζ₀, E₀, pl₀, pre, I, h1, h2, h3, h4, h5⟩ := h.read
  have hp := h.placed
  exact ⟨fun s t ht => h4.inst_read hE pre h5 hΓ ha h3 hl hD h1 h2 ht (hp.type_const ht hl),
    fun s c t k ht hk => h4.ctor_read hE pre h5 hΓ ha h3 hl hD h.ntypes ht hk
      (h.closed t (List.mem_of_getElem? ht) k (List.mem_of_getElem? hk)) (fun s' t' h' => hp.type_const h' hl) (hp.ctor_const ht hk hl)⟩

end Soulgem
