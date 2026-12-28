module

public import Soulgem.Rules.Connect.AlikeEnv
public import Soulgem.Rules.OwnTypedDef

/-! Blocks that agree in the types of their families and fields agree in all levels, and so in the rights that the rules allow. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

theorem _root_.LeanRules.Pts.flip {α : Type} {P : α → α → Prop} {l l' : List α} (h : Pts P l l') : Pts (fun b a => P a b) l' l := ⟨h.1.symm, fun i b a hb ha => h.2 i a b ha hb⟩

theorem _root_.LeanRules.Pts.at_ {α : Type} {P : α → α → Prop} {l l' : List α} (h : Pts P l l') {i : Nat} {b : α} (hb : l'[i]? = some b) : ∃ a, l[i]? = some a ∧ P a b := by
  have ha := List.getElem?_eq_getElem (l := l) (i := i) (h.1 ▸ (List.getElem?_eq_some_iff.1 hb).1)
  exact ⟨_, ha, h.2 i _ _ ha hb⟩

theorem alwaysProp_iff {l l' : Level} (h : LevelsEquiv [l] [l']) : l.AlwaysProp ↔ l'.AlwaysProp := ⟨Conn.always_equiv fun v => (h v).symm, Conn.always_equiv h⟩

/-- Each field has its type in its sort. -/
def Sorted (E : LeanRules.Env) (B : Block) : Prop := ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, ∀ (p : Nat) a, c.fields[p]? = some a →
  HasType E B.univs (B.ctorCtx c p) a.type (.sort a.level)

theorem sorted_of {E : LeanRules.Env} {B : Block} (h : Block.OK o E B) : Sorted E B := fun j f hf c hc p a ha => ((h.ctors j f hf c hc).fields p a ha).typed

theorem Sorted.swap {S E : LeanRules.Env} (K : ClosedEnv E) (hE : ScopedEnv E) (s : Swaps S E) {B : Block} (h : Sorted S B) : Sorted E B := fun j f hf c hc p a ha =>
  hasType_swap K hE s (h j f hf c hc p a ha)

/-- The blocks have equal levels and as many indices. -/
structure SameLevels (B B' : Block) : Prop where
  level : LevelsEquiv [B.level] [B'.level]
  fams : Pts (fun f f' => f.indices.length = f'.indices.length ∧ Pts (fun c c' => Pts (fun a a' => LevelsEquiv [a.level] [a'.level]) c.fields c'.fields) f.ctors f'.ctors) B.fams B'.fams

theorem AlikeFams.sameLevels {E : LeanRules.Env} {B B' : Block} (A : AlikeFams E B B') (hE : Env.WF o E) (hB : Block.OK o E B) (s : Sorted E B') : SameLevels B B' := by
  obtain ⟨K, R, I⟩ := whole _ hE
  have base : CtxOK E B.univs B.params.reverse := by have := isTele_ctx .nil hB.params; rwa [List.append_nil] at this
  have sorts {j : Nat} {f f' : Family} (hf : B.fams[j]? = some f) (hf' : B'.fams[j]? = some f') :=
    sorts_alike hE base (A.fams.2 j f f' hf hf').type (isType_pis (hB.indices f (List.mem_of_getElem? hf)) ⟨_, .sort hB.level⟩)
  have h0 : 0 < B.fams.length := by have := List.length_pos_iff.2 hB.nonempty; simp only [Block.fams, List.length_append]; omega
  refine ⟨(sorts (List.getElem?_eq_getElem h0) (List.getElem?_eq_getElem (A.fams.1 ▸ h0))).2, A.fams.1, fun j f f' hj hj' => ⟨(sorts hj hj').1, ?_⟩⟩
  have F := A.fams.2 j f f' hj hj'
  refine ⟨F.ctors.1, fun x c c' hx hx' => ?_⟩
  have C := F.ctors.2 x c c' hx hx'
  have hc := List.mem_of_getElem? hx
  refine ⟨C.length.symm, fun q a a' hq hq' => ?_⟩
  have et : a'.type = a.type := by
    have := congrArg (·[q]?) C.types
    simpa [hq, hq'] using this
  have y₁ := sorted_of hB j f hj c hc q a hq
  have y₂ := s j f' hj' c' (List.mem_of_getElem? hx') q a' hq'
  rw [A.univs, et] at y₂
  have y₂ := hasType_subst K.closed.sig (ctx_alike A hE hB hj hj' hc C q) y₂
  rw [subst_var] at y₂
  have hΓ : CtxOK E B.univs (B.ctorCtx c q) := ctorCtx_ok K.closed hB.level hB.params hB.indices (sorted_of hB j f hj c hc) q
  exact I.sort hΓ (K.uniq hΓ y₁ y₂)

section
variable {B B' : Block} (S : SameLevels B B')
include S

theorem SameLevels.symm : SameLevels B' B := by
  have eq {l l' : Level} (h : LevelsEquiv [l] [l']) : LevelsEquiv [l'] [l] := fun v => (h v).symm
  refine ⟨eq S.level, S.fams.1.symm, fun j f f' h h' => ?_⟩
  obtain ⟨h1, h2⟩ := S.fams.2 j f' f h' h
  exact ⟨h1.symm, h2.1.symm, fun x c c' g g' => ⟨(h2.2 x c' c g' g).1.symm, fun q a a' k k' => eq ((h2.2 x c' c g' g).2 q a' a k' k)⟩⟩

theorem SameLevels.fields (h : B'.AllFields (·.level.AlwaysProp)) : B.AllFields (·.level.AlwaysProp) := fun f hf c hc a ha => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
  obtain ⟨f', hj', -, F⟩ := Pts.at_ S.symm.fams hj
  obtain ⟨x, hx⟩ := List.getElem?_of_mem hc
  obtain ⟨c', hx', C⟩ := Pts.at_ F hx
  obtain ⟨q, hq⟩ := List.getElem?_of_mem ha
  obtain ⟨a', hq', h1⟩ := Pts.at_ C hq
  exact (alwaysProp_iff h1).1 (h f' (List.mem_of_getElem? hj') c' (List.mem_of_getElem? hx') a' (List.mem_of_getElem? hq'))

theorem SameLevels.impredicative : B.Impredicative ↔ B'.Impredicative := by
  have key {B : Block} : B.Impredicative ↔ B.level.AlwaysProp ∧ ¬ B.AllFields (·.level.AlwaysProp) := by
    simp only [Block.Impredicative, Block.HasField, Block.AllFields, Classical.not_forall, exists_prop]
  rw [key, key, alwaysProp_iff S.level]
  exact and_congr_right fun _ => not_congr ⟨S.symm.fields, S.fields⟩

theorem SameLevels.canProj {j : Nat} {f f' : Family} (hf : B.fams[j]? = some f) (hf' : B'.fams[j]? = some f') : B.CanProj f ↔ B'.CanProj f' := by
  obtain ⟨h1, h2⟩ := S.fams.2 j f f' hf hf'
  unfold Block.CanProj
  rw [h2.1, ← List.length_eq_zero_iff, h1, List.length_eq_zero_iff, S.impredicative]

end

theorem proofLevels_alike {c c' : LeanRules.Ctor} (C : AlikeCtor c c') (h : Pts (fun a a' : Field => LevelsEquiv [a.level] [a'.level]) c.fields c'.fields) {i : Nat} {l : Level}
    (hl : l ∈ proofLevels c i) : ∃ l' ∈ proofLevels c' i, LevelsEquiv [l] [l'] := by
  obtain ⟨⟨a, p⟩, ha, e⟩ := List.mem_filterMap.1 hl
  rw [List.mem_zipIdx_iff_getElem?] at ha
  dsimp only at ha e
  split at e
  · next hc =>
    cases e
    obtain ⟨a', ha', h1⟩ := Pts.at_ (Pts.flip h) ha
    refine ⟨a'.level, List.mem_filterMap.2 ⟨(a', p), List.mem_zipIdx_iff_getElem?.2 ha', ?_⟩, h1⟩
    refine if_pos (hc.imp id (.imp id fun hu => ?_))
    obtain ⟨⟨b, q⟩, hb, hv⟩ := List.any_eq_true.1 hu
    rw [List.mem_zipIdx_iff_getElem?] at hb
    obtain ⟨b', hb', -⟩ := Pts.at_ (Pts.flip h) hb
    have et : b'.type = b.type := by
      have := congrArg (·[q]?) C.types
      dsimp only at hb hb'
      simpa [hb, hb'] using this
    exact List.any_eq_true.2 ⟨(b', q), List.mem_zipIdx_iff_getElem?.2 hb', by dsimp only at hv ⊢; rw [et]; exact hv⟩
  · cases e

theorem proofs_alike {E : LeanRules.Env} {B B' : Block} (A : Alike E B B') (S : SameLevels B B') : ∀ p ∈ B'.proofProjections, ∃ p' ∈ B.proofProjections, SameProjection p p' := fun p hp => by
  obtain ⟨f', hf', hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj'⟩ := List.getElem?_of_mem hf'
  obtain ⟨f, hj, F, h1, -⟩ := Pts.at_ (Alike.owns A) hj'
  have up {B : Block} {f : Family} (h : B.own[j]? = some f) : B.fams[j]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  obtain ⟨hi, hc⟩ := S.fams.2 j f f' (up hj) (up hj')
  split at hp
  · cases hp
  · next hn =>
    obtain ⟨c', hc', hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨x, hx'⟩ := List.getElem?_of_mem hc'
    obtain ⟨c, hx, C⟩ := Pts.at_ F.ctors hx'
    obtain ⟨i, hi', rfl⟩ := List.mem_mapIdx.1 hp
    have ht := A.types C
    have e : (f'.indices != []) = (f.indices != []) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← List.length_eq_zero_iff, ← hi, List.length_eq_zero_iff]
    rw [h1, e, ← F.ctors.1] at hn
    refine ⟨⟨f.name, i, B.univs, lams (B.params ++ [f.at B f.name]) (((B.types c)[i]'(ht ▸ hi')).subst fun v => if v < i then proj f.name (i - 1 - v) (var 0) else var (v - i + 1)),
      pis (B.params ++ [f.at B f.name]) (sort .zero), proofLevels c i⟩, List.mem_flatMap.2 ⟨f, List.mem_of_getElem? hj, ?_⟩, ?_⟩
    · rw [if_neg hn]
      exact List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hx, List.mem_mapIdx.2 ⟨i, ht ▸ hi', rfl⟩⟩
    refine ⟨by simp only [ht, F.name, A.univs, A.params, A.at_ F], fun ls h l hl => ?_⟩
    obtain ⟨l', hl', e⟩ := proofLevels_alike C (hc.2 x c c' hx hx') hl
    have := LevelsEquiv.map_inst (us := ls) e
    exact Conn.always_equiv this (h l' hl')

/-- Of two alike blocks that are always propositions, the projections to proofs are the same. -/
theorem swaps_proofs {E V V' : LeanRules.Env} {B B' : Block} (A : Alike E B B') (S : SameLevels B B') (s : Swaps V' V) : Swaps (.proofProjs B' :: V') (.proofProjs B :: V) := by
  have t : Sub V (.proofProjs B :: V) := Sub.of fun d hd => .tail _ hd
  refine ⟨fun c hc => ?_, fun q hq => defEq_mono t (s.eqns q hq), s.projections, fun p hp => ?_⟩
  · obtain ⟨c', h1, h2, h3, h4⟩ := s.consts c hc
    exact ⟨c', t.consts _ h1, h2, h3, defEq_mono t h4⟩
  · rw [Env.proofProjections, List.flatMap_cons] at hp ⊢
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨p', h1, h2⟩ := proofs_alike A S p h
      exact ⟨p', List.mem_append_left _ h1, h2⟩
    · obtain ⟨p', h1, h2⟩ := s.proofProjections p h
      exact ⟨p', List.mem_append_right _ h1, h2⟩

end Soulgem.Conn
