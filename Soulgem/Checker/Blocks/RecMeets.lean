module

public import Soulgem.Checker.Blocks.RecRow
public import Soulgem.Checker.Blocks.RecWalk
public import Soulgem.Theory.Blocks.HypOpen

@[expose] public section

namespace Soulgem

open Metalean

variable {A : Name → Nat → Prop} {ps qs : List Name} {vs : List RawLevel} {W : Nat → Tree} {n : Nat}

def Written (A : Name → Nat → Prop) (ps : List Name) (g t : Tree) : Prop := Sim A g t ∧ t.levelsIn ps

namespace Written

variable {g t g' t' : Tree}

theorem refl (h : t.levelsIn ps) : Written A ps t t := ⟨.refl t, h⟩
theorem app (h : Written A ps g t) (h' : Written A ps g' t') : Written A ps (.app g g') (.app t t') := ⟨.app h.1 h'.1, Bool.and_eq_true_iff.mpr ⟨h.2, h'.2⟩⟩

theorem bnd {c : Tree → Tree → Tree} (hc : IsBinder c) (h : Written A ps g t) (h' : Written A ps g' t') : Written A ps (c g g') (c t t') := by
  rcases hc with rfl | rfl
  · exact ⟨.pi h.1 h'.1, Bool.and_eq_true_iff.mpr ⟨h.2, h'.2⟩⟩
  · exact ⟨.lam h.1 h'.1, Bool.and_eq_true_iff.mpr ⟨h.2, h'.2⟩⟩

theorem foldr {c : Tree → Tree → Tree} (hc : IsBinder c) (h : Written A ps g t) : ∀ {ds ds' : List Tree}, ds.length = ds'.length →
    (∀ (j : Nat) a a', ds[j]? = some a → ds'[j]? = some a' → Written A ps a a') → Written A ps (ds.foldr c g) (ds'.foldr c t)
  | [], [], _, _ => h
  | a :: ds, a' :: ds', hl, H => bnd hc (H 0 a a' rfl rfl) (foldr hc h (by simpa using hl) fun j => H (j + 1))

theorem apps : ∀ {as as' : List Tree} {g t : Tree}, Written A ps g t → as.length = as'.length →
    (∀ (j : Nat) a a', as[j]? = some a → as'[j]? = some a' → Written A ps a a') → Written A ps (g.apps as) (t.apps as')
  | [], [], _, _, h, _, _ => h
  | a :: as, a' :: as', _, _, h, hl, H => apps (as := as) (as' := as') (h.app (H 0 a a' rfl rfl)) (by simpa using hl) fun j => H (j + 1)

theorem apps_same {as : List Tree} (h : Written A ps g t) (ha : ∀ a ∈ as, a.levelsIn ps) : Written A ps (g.apps as) (t.apps as) :=
  h.apps rfl fun j a a' h1 h2 => by cases h1.symm.trans h2; exact refl (ha a (List.mem_of_getElem? h1))

end Written

theorem Tree.levelsIn_mono (hs : qs ⊆ ps) {t : Tree} (h : t.levelsIn qs) : t.levelsIn ps := by
  have h1 := levelsIn_instL (qs := ps) (us := selfLevels qs) (fun u hu => ?_) (by simp [selfLevels]) h
  · rwa [instL_self] at h1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact decide_eq_true (hs hp)

theorem Tree.levelsIn_chain {c : Tree → Tree → Tree} (hc : IsBinder c) {e : Tree} : ∀ {ds : List Tree}, (ds.foldr c e).levelsIn ps →
    (∀ a ∈ ds, a.levelsIn ps) ∧ e.levelsIn ps
  | [], h => ⟨nofun, h⟩
  | a :: ds, h => by
    have h : a.levelsIn ps && (ds.foldr c e).levelsIn ps := by rcases hc with rfl | rfl <;> exact h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h3, h4⟩ := levelsIn_chain hc h2
    exact ⟨List.forall_mem_cons.mpr ⟨h1, h3⟩, h4⟩

theorem Tree.reads_chain {c : Tree → Tree → Tree} (hc : IsBinder c) {e : Tree} : ∀ {ds : List Tree} {n : Nat}, (∀ i, (ds.foldr c e).reads i → i < n) →
    (∀ (j : Nat) a, ds[j]? = some a → ∀ i, a.reads i → i < n + j) ∧ ∀ i, e.reads i → i < n + ds.length
  | [], _, h => ⟨nofun, h⟩
  | a :: ds, n, h => by
    have h : ∀ i, a.reads i ∨ (ds.foldr c e).reads (i + 1) → i < n := by rcases hc with rfl | rfl <;> exact h
    have h1 := reads_chain hc (e := e) (ds := ds) (n := n + 1) (low_body h)
    refine ⟨fun j x hx i hi => ?_, fun i hi => by have := h1.2 i hi; simp only [List.length_cons]; omega⟩
    cases j with
    | zero => cases hx; exact h i (.inl hi)
    | succ j => have := h1.1 j x hx i hi; omega

def Frm.Turns (A : Name → Nat → Prop) (f : Frm) (ps qs : List Name) (vs : List RawLevel) (n : Nat) (W : Nat → Tree) : Prop :=
  ∀ {d : Nat} {g t : Tree}, f.Row A 0 0 d g t → g.levelsIn qs → (∀ i, g.reads i → i < n + d) → Written A ps ((g.instL qs vs).put W d) t

namespace Frm

variable {f : Frm}

theorem turns (hW : Whole f.ps₀ f.us₀) (hu : List.Forall₂ LevelEq (vs.map (·.subst f.ps₀ f.us₀)) f.us) (hl : vs.length = f.ps.length)
    (hv : ∀ v ∈ vs, v.levelsIn f.ps₀) (hw : f.w.levelsIn f.ps₀) (hr : ∀ i < n, f.raw i = W i) : f.Turns A f.ps₀ f.ps vs n W := by
  intro d g t h hg hi
  have ht := h.2 hw hg
  refine ⟨?_, ht⟩
  rw [← Tree.put_congr (W := f.raw) fun i h' => hr i (by have := hi _ (Tree.reads_instL'.mp h'); omega)]
  exact h.1.sim hW hu hl hv hw hg ht

theorem turns_own (hW : Whole f.ps₀ f.us₀) (h1 : f.ps = f.ps₀) (h2 : f.us = f.us₀) (hs : qs ⊆ f.ps₀) (hw : f.w.levelsIn f.ps₀)
    (hr : ∀ i < n, f.raw i = W i) : f.Turns A f.ps₀ qs (selfLevels qs) n W := by
  intro d g t h hg hi
  have hg' := Tree.levelsIn_mono hs hg
  have ht := h.2 hw (show g.levelsIn f.ps from h1.symm ▸ hg')
  refine ⟨?_, ht⟩
  rw [show (g.instL qs (selfLevels qs)) = g from Tree.instL_self qs g, ← Tree.put_congr (W := f.raw) fun i h' => hr i (by have := hi _ h'; omega)]
  have e : f.gen 0 d g = (g.instL f.ps₀ f.us₀).put f.at_ d := by rw [gen, ite_eq_left rfl, h1, h2]
  refine hW.sim (e ▸ h.1.rel) (Tree.levelsIn_put (levelsIn_raw hw) hg' d) ht ?_ rfl
  rw [Tree.put_instL, funext raw_instL]

end Frm

namespace R.Blk

variable {Φ : Table} {m : Mem} {G : Ghost} {e : Nat} {f : Frm} {ds ds' : List Tree}

theorem Rows2.meets (h : Rows2 Φ m G e ds ds') (F : FrmAt m G e f) (T : f.Turns (Ann Φ) ps qs vs n W) (hl : ∀ a ∈ ds, a.levelsIn qs)
    (hi : ∀ (j : Nat) a, ds[j]? = some a → ∀ i, a.reads i → i < n + j) (j : Nat) (a a' : Tree) (h1 : ds[j]? = some a) (h2 : ds'[j]? = some a') :
    Written (Ann Φ) ps ((a.instL qs vs).put W j) a' := by
  obtain ⟨f', F', r⟩ := h j a a' h1 h2
  cases F'.inj F
  exact T r (hl a (List.mem_of_getElem? h1)) (hi j a h1)

theorem Rows2.tele {c : Tree → Tree → Tree} (hc : IsBinder c) {g : Tree → Tree} {r e' : Tree} (h : Rows2 Φ m G e ds ds') (F : FrmAt m G e f)
    (T : f.Turns (Ann Φ) ps qs vs n W) (hl : (chain .pi ds r).levelsIn qs) (hi : ∀ i, (chain .pi ds r).reads i → i < n) (hn : ds.length = ds'.length)
    (he : Written (Ann Φ) ps (g ((r.instL qs vs).put W ds.length)) e') :
    Written (Ann Φ) ps ((((chain .pi ds r).instL qs vs).put W 0).atEnd c ds.length g) (chain c ds' e') := by
  have H := h.meets F T (Tree.levelsIn_chain (.inl rfl) hl).1 (Tree.reads_chain (.inl rfl) hi).1
  have e1 : (chain .pi ds r).instL qs vs = (ds.map (·.instL qs vs)).foldr .pi (r.instL qs vs) := Tree.foldr_instL (.inl rfl) ..
  have e2 := Tree.foldr_put (.inl rfl) W (ds.map (·.instL qs vs)) (r.instL qs vs) 0
  have e3 := Tree.atEnd_foldr c g ((r.instL qs vs).put W (0 + (ds.map (·.instL qs vs)).length))
    ((ds.map (·.instL qs vs)).mapIdx fun i a => a.put W (0 + i))
  rw [List.length_mapIdx, List.length_map] at e3
  rw [e1, e2, List.length_map, e3]
  refine Written.foldr hc (by simpa using he) (by simpa using hn) fun j a a' h1 h2 => ?_
  rw [List.getElem?_mapIdx, List.getElem?_map] at h1
  obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
  rw [Nat.zero_add]; exact H j y a' h4 h2

end R.Blk

end Soulgem
