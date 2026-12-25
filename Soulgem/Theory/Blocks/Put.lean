module

public import Soulgem.Theory.Blocks.Instances
public import Soulgem.Theory.Blocks.Groups

/-! The skeleton's terms at levels and parameters, in the environment with the block. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n m : Nat}

theorem Pushed.mem_or {v₀ : Val ζ ℓ n} {xs : List (Nat × Tree)} {v' : Val ζ ℓ m} (h : Pushed v₀ xs v') {x a} (hx : v' x = some a) :
    x ∈ xs ∨ (v₀ x).isSome := by
  induction h with
  | nil => exact .inr (by simp [hx])
  | cons y _ ih =>
    by_cases e : x = y
    · exact .inl (by simp [e])
    · have h1 : pushVal y.1 y.2 _ x = _ := hx
      rw [pushVal] at h1
      split at h1
      · next h2 => exact absurd h2 e
      · obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.mp h1
        exact (ih hb).imp (List.mem_cons_of_mem _) id

theorem Pushed.inv_closed {xs : List (Nat × Tree)} (hn : xs.Nodup) {v' : Val ζ ℓ n} (h : Pushed (noVal : Val ζ ℓ 0) xs.reverse v') {x a}
    (hx : v' x = some a) : ∃ i : Fin n, xs[i.val]? = some x ∧ a = .var i := by
  have hl : xs.length = n := by have := h.length; simpa using this.symm
  have h1 : x ∈ xs := by simpa using (h.mem_or hx).resolve_right (by simp [noVal])
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨y, h2, h3⟩ := h.get_at (List.nodup_reverse.mpr hn) ⟨i, by omega⟩ (Nat.zero_le _)
  rw [List.getElem?_reverse (by omega)] at h2
  have e : xs.length - 1 - (n - 1 - i) = i := by omega
  dsimp only at h2 h3
  rw [e, List.getElem?_eq_getElem hi] at h2
  cases h2
  exact ⟨⟨i, by omega⟩, List.getElem?_eq_getElem hi, by rw [hx] at h3; cases h3; rfl⟩

namespace Skel

variable (S : Skel)

def put (Ts : List Name) (ls : List RawLevel) (Ds : List Tree) (x : Nat × Tree) : Option Tree :=
  if x ∈ S.params.map Prod.fst then Ds[(S.params.map Prod.fst).idxOf x]?
  else if x ∈ S.own then some ((Tree.const (Ts.getD (S.own.idxOf x) .anonymous) ls).apps Ds) else none

def at_ (Ts : List Name) (ls : List RawLevel) (Ds : List Tree) (t : Tree) : Tree := t.fill S.lps ls (S.put Ts ls Ds) ([]) 0

variable {S} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {vP : Val ζ₀ ι.nlevels ι.nparams}
  {vT : Val ζ₀ ι.nlevels (ι.nparams + ι.nsorts)}

theorem Parts.vars (h : S.Parts Φ E₀ pl₀ I vP vT) (hn : (S.params.map Prod.fst ++ S.own).Nodup) {x a} (hx : vT x = some a) :
    (∃ i : Fin ι.nparams, (S.params.map Prod.fst)[i.val]? = some x ∧ a = .var (i.castAdd _)) ∨
      ∃ s : Fin ι.nsorts, S.own[s.val]? = some x ∧ a = .var (s.natAdd _) := by
  have hl : (S.params.map Prod.fst).length = ι.nparams := by simpa using h.params.length.symm
  have h1 : Pushed (noVal : Val ζ₀ ι.nlevels 0) (S.params.map Prod.fst ++ S.own).reverse vT := by
    rw [List.reverse_append]; exact h.params.pushed.append h.own.pushed
  obtain ⟨i, h2, rfl⟩ := h1.inv_closed hn hx
  cases i using Fin.addCases with
  | left i =>
    rw [List.getElem?_append_left (by rw [hl]; exact i.isLt)] at h2
    exact .inl ⟨i, h2, rfl⟩
  | right s =>
    rw [List.getElem?_append_right (by simp [hl])] at h2
    exact .inr ⟨s, by simpa [hl] using h2, rfl⟩

theorem Parts.go_at (h : S.Parts Φ E₀ pl₀ I vP vT) (hn : (S.params.map Prod.fst ++ S.own).Nodup) (hu : S.lps.Nodup)
    {E : Env ζ} {pl : Place} (pre : E₀.Prefix E) (hp : ∀ a j, pl₀ a = some j → pl a = some j) {lv : Name → Level ℓ}
    {v : Val ζ ℓ n} {Ts : List Name} {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us)
    {Ds : List Tree} {ps : Subst ζ ℓ ι.nparams n}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn ps)) {fs : Subst ζ ℓ ι.nsorts n}
    (hS : ∀ s : Fin ι.nsorts, go (interp (blockTerms Φ) E pl lv) v ([]) ((Tree.const (Ts.getD s.val .anonymous) ls).apps Ds) = some (fs s))
    {t : Tree} (ht : t.levelsIn S.lps) {e} (he : go (S.int Φ E₀ pl₀ ι.nlevels) vT ([]) t = some e) :
    go (interp (blockTerms Φ) E pl lv) v ([]) (S.at_ Ts ls Ds t) = some (carry pre.sigs us (Fin.append ps fs) e) := by
  have hll : ls.length = S.lps.length := by rw [h.lps]; simpa using congrArg List.length hl
  have T : Transport pre.sigs S.lps ls us (interp (blockTerms Φ) E₀ pl₀ (levelAt S.lps)) (interp (blockTerms Φ) E pl lv) :=
    interp_transport (blockTerms_lawful (Φ := Φ)) pre hp fun l hl' => by
      rw [eval_levelAt hll h.lps lv l hl', levelsOf_eq hl]
  refine go_fill T t ht (fun x _ a hx => ?_) (fun i hi => by omega) (fun i a _ h => by simp at h) he
  have hn' := List.nodup_append.mp hn
  rcases h.vars hn hx with ⟨i, h1, rfl⟩ | ⟨s, h1, rfl⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h1
    have h2 : i.val < Ds.length := by have := hD.length_eq; simp at this; omega
    have h3 := hD.get h2 (by simp)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h3
    rw [put, ite_eq_left (List.getElem_mem _), hn'.1.idxOf_getElem, List.getElem?_eq_getElem h2, Option.getD_some, h3]
    simp [carry, instL_var', Expr.subst]
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h1
    have h2 : S.own[s.val] ∉ S.params.map Prod.fst := fun h4 => hn'.2.2 _ h4 _ (List.getElem_mem _) rfl
    rw [put, ite_eq_right h2, ite_eq_left (List.getElem_mem _), hn'.2.1.idxOf_getElem, Option.getD_some, hS s]
    simp [carry, instL_var', Expr.subst]

theorem Parts.inst_params (h : S.Parts Φ E₀ pl₀ I vP vT) (hn : (S.params.map Prod.fst ++ S.own).Nodup) (hu : S.lps.Nodup)
    {E : Env ζ} {pl : Place} (pre : E₀.Prefix E) (hp : ∀ a j, pl₀ a = some j → pl a = some j) {lv : Name → Level ℓ}
    {v : Val ζ ℓ n} {Ts : List Name} {ls : List RawLevel} {a : IndArgs ζ ℓ n ι} (hη : (E.get a.head).block = I.map pre.sigs)
    (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params))
    (hS : ∀ s : Fin ι.nsorts, go (interp (blockTerms Φ) E pl lv) v ([]) ((Tree.const (Ts.getD s.val .anonymous) ls).apps Ds) = some (a.applied E s))
    {g : Fin ι.ninsts} {J : RInst} (hJ : S.insts[g.val]? = some J) (ht : ∀ t ∈ J.params, t.levelsIn S.lps) (hj : ∀ l ∈ J.levels, l.levelsIn S.lps) :
    pl J.head = some (a.written E g).head.position ∧ (J.levels.map (·.subst S.lps ls)).map (·.eval lv) = List.ofFn (a.written E g).levels ∧
      List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) (J.params.map (S.at_ Ts ls Ds)) (List.ofFn (a.written E g).params) := by
  obtain ⟨h1, h2, h3⟩ := h.insts g J hJ
  have hll : ls.length = S.lps.length := by rw [h.lps]; simpa using congrArg List.length hl
  have e : a.written E g = ((I.map pre.sigs).inst g){a.levels}.subst (Fin.append a.params (a.applied E)) := by
    rw [IndArgs.written, IndArgs.block, hη]
  rw [e]
  refine ⟨hp _ _ h1, ?_, ?_⟩
  · have h4 : (J.levels.map (·.subst S.lps ls)).map (·.eval lv) = (J.levels.map (·.eval (levelAt S.lps : Name → Level ι.nlevels))).map fun u => u{a.levels} := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun l hl' => by
        simp only [Function.comp_apply]
        rw [eval_levelAt hll h.lps lv l (hj l hl'), levelsOf_eq hl]
    rw [h4, h2, List.map_ofFn]
    rfl
  · have h5 := h3.length_eq
    refine List.forall₂_iff_get.mpr ⟨by simpa using h5, fun i h6 h7 => ?_⟩
    have h8 : i < J.params.length := by simpa using h6
    unfold ReadsArgs at h3
    have h9 := h3.get h8 (by simpa using h7)
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map] at h9 ⊢
    exact h.go_at hn hu pre hp hl hD hS (ht _ (List.getElem_mem h8)) h9

end Skel

end Soulgem
