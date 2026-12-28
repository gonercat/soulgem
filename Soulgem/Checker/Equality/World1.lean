module

public import Soulgem.Checker.Evaluate.Val

@[expose] public section

namespace Soulgem

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

namespace World

variable {w : World B} {s t T T' A D P C f a v b R : Tree} {k : Nat}

def TyEq (w : World B) (A D : Tree) : Prop := w.IsType A → w.IsType D → w.DefEq A D

theorem IsType.refl (h : w.IsType A) : w.DefEq A A := Judge.Lawful.refl (ty_typed h)

theorem IsType.good (h : w.IsType A) (s : w.Sat A) : w.Good A := ⟨s, ty_typed h⟩

theorem IsType.red (hT : w.IsType T) (hs : w.Sat T) (hr : w.Red T T') : w.IsType T' := ty_eq (hr.eq (hT.good hs)) hT

theorem HasType.red (h : w.HasType s T) (hs : w.Sat T) (hr : w.Red T T') : w.HasType s T' :=
  Judge.Lawful.conv h (hr.eq (IsType.good (regular h) hs))

theorem HasType.conv (h : w.HasType s A) (hD : w.IsType D) (he : w.TyEq A D) : w.HasType s D :=
  Judge.Lawful.conv h (he (regular h) hD)

theorem HasType.app (h1 : w.HasType f (.pi A C)) (h2 : w.HasType a A) : w.HasType (.app f a) (C.inst a) := by
  have hT : w.IsTyped (.pi A C) := ty_typed (regular h1)
  have hA : w.IsType A := pi_dom hT
  obtain ⟨k, -, h⟩ := Tree.exists_fresh A A C
  have hC := pi_body hA hT hA.refl h
  obtain ⟨T, h3, h4⟩ := app_type ((w.push k A hA).tm (C.inst (.atom k A))) h2
  have h5 := h3 f (Judge.Lawful.conv h1 (Judge.Lawful.pi hA hA.refl h hC))
  rwa [h4 C h _root_.rfl] at h5

theorem HasType.arg (h : w.HasType f (.pi D C)) (g : w.IsTyped (.app f a)) :
    w.HasType a D := by
  have hT : w.IsTyped (.pi D C) := ty_typed (regular h)
  have hD : w.IsType D := pi_dom hT
  obtain ⟨k, -, fr⟩ := Tree.exists_fresh D D C
  exact app_dom (Judge.Lawful.conv h (Judge.Lawful.pi hD hD.refl fr (pi_body hD hT hD.refl fr))) g

theorem HasType.app_of (h : w.HasType f (.pi D C)) (g : w.IsTyped (.app f a)) : w.HasType (.app f a) (C.inst a) := h.app (h.arg g)

theorem IsTyped.head : ∀ {us : List Tree} {f : Tree}, w.IsTyped (f.apps us) → w.IsTyped f
  | [], _, h => h
  | _ :: us, _, h => .inl (app_parts (IsTyped.head (us := us) h)).1

theorem IsTyped.arg : ∀ {us : List Tree} {f : Tree}, w.IsTyped (f.apps us) → ∀ u ∈ us, w.IsElem u
  | v :: us, f, h, u, hu => by
    cases hu with
    | head => exact (app_parts (IsTyped.head (us := us) h)).2
    | tail _ hu => exact IsTyped.arg (f := .app f v) h u hu

theorem IsElem.of_apps {us : List Tree} {f : Tree} (h : w.IsTyped (f.apps us)) (hu : us ≠ []) : w.IsElem f :=
  match us, hu with | _ :: us, _ => (app_parts (IsTyped.head (us := us) h)).1

theorem HasType.lam (hA : w.IsType A) (hb : (k, A) ∉ b.atoms) (hC : (k, A) ∉ C.atoms)
    (h : (w.push k A hA).HasType (b.inst (.atom k A)) (C.inst (.atom k A))) : w.HasType (.lam A b) (.pi A C) :=
  Judge.Lawful.conv (Judge.Lawful.lam hA hA.refl hb h) (symm (Judge.Lawful.pi hA hA.refl hC (regular h)))

theorem HasType.pi {l₁ l₂ : RawLevel} (h1 : w.HasType A (.sort l₁)) (hA : w.IsType A) (hC : (k, A) ∉ C.atoms)
    (h2 : (w.push k A hA).HasType (C.inst (.atom k A)) (.sort l₂)) : w.HasType (.pi A C) (.sort (.imax l₁ l₂)) :=
  term (symm (Judge.Lawful.pi hA hA.refl hC (ty_sort h2))) (fn_sort h1 h2)

theorem HasType.letE (h1 : w.IsType A) (h2 : w.HasType v A) (h3 : w.HasType (b.inst v) R) : w.HasType (.letE A v b) R :=
  term (symm (zeta (Judge.Lawful.letE h1 h2 (.inl ⟨_, h3⟩)))) h3

theorem HasType.lam_check (hA : w.IsType A) (hb : (k, A) ∉ b.atoms) (hC : (k, A) ∉ C.atoms)
    (h : (w.push k A hA).HasType (b.inst (.atom k A)) (C.inst (.atom k A))) (hT : w.IsType (.pi D C)) (he : w.TyEq A D) :
    w.HasType (.lam A b) (.pi D C) :=
  Judge.Lawful.conv (Judge.Lawful.lam hA hA.refl hb h)
    (symm (Judge.Lawful.pi hA (he hA (pi_dom (ty_typed hT))) hC (regular h)))

theorem ty_not_pi (h : w.IsType s) (h' : w.HasType s (.pi A C)) : False := by
  have hT := ty_typed (regular h')
  have hA : w.IsType A := pi_dom hT
  obtain ⟨k, -, f⟩ := Tree.exists_fresh A A C
  exact ty_not_fn h (Judge.Lawful.conv h' (Judge.Lawful.pi hA hA.refl f (pi_body hA hT hA.refl f)))

end World

namespace Tree

theorem Below.mono {N M : Nat} {t : Tree} (h : t.Below N) (hN : N ≤ M) : t.Below M :=
  fun k A hk => Nat.lt_of_lt_of_le (h k A hk) hN

theorem Below.fresh {N : Nat} {t A : Tree} (h : t.Below N) : (N, A) ∉ t.atoms :=
  fun hk => Nat.lt_irrefl _ (h N A hk)

theorem Below.supp {B : Judge Φ} {N : Nat} {s t : Tree} (h : s.Below N) (hs : Supp B s t) : t.Below N :=
  fun k A hk => h k A (hs.atoms hk)

end Tree

theorem Tree.mem_apps {x} (as : List Tree) (h : Tree) (hx : x ∈ h.atoms ∨ ∃ a ∈ as, x ∈ a.atoms) :
    x ∈ (h.apps as).atoms := by
  induction as generalizing h with
  | nil => exact hx.resolve_right (by simp)
  | cons a as ih =>
    refine ih (.app h a) ?_
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact .inl (.inl hx)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl (.inr hx)
      · exact .inr ⟨b, hb, hx⟩

namespace World

variable {w : World B} {k : Nat} {A t : Tree} (hA : w.IsType A)

theorem push_sat_below (ht : t.Below k) (h : w.Sat t) : (w.push k A hA).Sat t := push_sat_old hA ht.fresh h

theorem push_atom (hs : w.Sat A) : (w.push k A hA).Sat (.atom k A) ∧ (w.push k A hA).HasType (.atom k A) A :=
  ⟨push_atom_sat hA hs, (push_atom_sat hA hs).2 (k, A) (.inl rfl)⟩

end World

namespace R

noncomputable def Named.push (w : Named B) (k : Nat) (A : Tree) (hA : w.IsType A) : Named B :=
  { w.toWorld.push k A hA with nm := fun j => if j = k then some A else w.nm j }

variable {m : Mem} {G : Ghost} {w : Named B} {k v : Nat} {A t : Tree}

theorem Fill.push (hA : w.IsType A) (h : Fill m G w v t) (ht : t.Below k) : Fill m G (w.push k A hA) v t := by
  induction h with
  | blank h1 h2 h3 => exact .blank h1 (World.push_isProof hA ht.fresh h2) h3
  | leaf h1 h2 h3 h4 => exact .leaf h1 h2 h3 h4
  | @var v C u h1 h2 h3 _ ih =>
    have hk : rd m .vb v < k := ht _ C (.inl rfl)
    refine .var h1 ((if_neg (Nat.ne_of_lt hk)).trans h2)
      (h3.above (.push hA (fun h' => Nat.lt_irrefl _ (ht _ _ (.inr h'))) .refl)) (ih ?_)
    exact fun j D hj => ht j D (.inr (h3.1.atoms hj))
  | @clo v t ps us ρ h1 h2 h3 h4 _ ih =>
    refine .clo ρ h1 h2 h3 h4 fun i hi => ih i hi fun j C hj => ht j C ?_
    exact Tree.close_sub (t.instL ps us) 0 i (by simpa [Tree.reads_instL] using hi) hj
  | @capp v c us as h1 h2 h3 _ ih =>
    refine .capp as h1 h2 h3 fun j hj => ih j hj fun i C hi => ht i C ?_
    exact Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hi⟩)
  | @happ v h as h1 _ h3 _ ih1 ih2 =>
    refine .happ as h1 (ih1 fun i C hi => ht i C (Tree.mem_apps _ _ (.inl hi))) h3 fun j hj =>
      ih2 j hj fun i C hi => ht i C (Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hi⟩))
  | proj h1 h2 _ ih => exact .proj h1 h2 (ih ht)

def Named.up (w : Named B) : Named B := { w.toWorld.up with nm := w.nm }

theorem Fill.up (h : Fill m G w v t) : Fill m G w.up v t := by
  induction h with
  | blank h1 h2 h3 => exact .blank h1 (World.up_isProof h2) h3
  | leaf h1 h2 h3 h4 => exact .leaf h1 h2 h3 h4
  | var h1 h2 h3 _ ih => exact .var h1 h2 (h3.above (.up .refl)) ih
  | clo ρ h1 h2 h3 h4 _ ih => exact .clo ρ h1 h2 h3 h4 ih
  | capp as h1 h2 h3 _ ih => exact .capp as h1 h2 h3 ih
  | happ as h1 _ h3 _ ih1 ih2 => exact .happ as h1 ih1 h3 ih2
  | proj h1 h2 _ ih => exact .proj h1 h2 ih

end R

end Soulgem
