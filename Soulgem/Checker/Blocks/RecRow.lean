module

public import Soulgem.Checker.Blocks.RecGen
public import Soulgem.Checker.Blocks.BlkSpine

@[expose] public section

namespace Soulgem

open Metalean

variable {A : Name → Nat → Prop} {ps qs : List Name}

theorem RawLevel.subst_subst {us : List RawLevel} {vs : List RawLevel} (hl : us.length = ps.length) : ∀ {l : RawLevel}, l.levelsIn ps →
    (l.subst ps us).subst qs vs = l.subst ps (us.map (·.subst qs vs)) := by
  intro l
  induction l with
  | zero => exact fun _ => rfl
  | succ a ih => intro h; simp only [subst, ih h]
  | max a b h1 h2 | imax a b h1 h2 =>
    intro h
    simp only [levelsIn, Bool.and_eq_true] at h
    simp only [subst, h1 h.1, h2 h.2]
  | param p =>
    intro h
    have h1 : ps.idxOf p < us.length := hl ▸ List.idxOf_lt_length_iff.mpr (by simpa [levelsIn] using h)
    simp [subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

namespace Tree

theorem instL_instL {us vs : List RawLevel} (hl : us.length = ps.length) {t : Tree} (h : t.levelsIn ps) :
    (t.instL ps us).instL qs vs = t.instL ps (us.map (·.subst qs vs)) := by
  induction t with
  | sort l => simp only [instL, RawLevel.subst_subst hl h]
  | const c ls =>
    simp only [levelsIn, List.all_eq_true] at h
    simp only [instL, List.map_map, const.injEq, true_and]
    exact List.map_congr_left fun l hm => RawLevel.subst_subst hl (h l hm)
  | _ => simp_all [instL, levelsIn]

theorem levelsIn_instL {us : List RawLevel} (hu : ∀ u ∈ us, u.levelsIn qs) (hl : us.length = ps.length) {t : Tree} (h : t.levelsIn ps) :
    (t.instL ps us).levelsIn qs := by
  induction t with
  | sort l => exact RawLevel.levelsIn_subst hu hl h
  | const c ls =>
    simp only [levelsIn, instL, List.all_eq_true, List.mem_map] at h ⊢
    rintro _ ⟨l, hm, rfl⟩
    exact RawLevel.levelsIn_subst hu hl (h l hm)
  | _ => simp_all [instL, levelsIn]

theorem levelsIn_lift (s : Nat) {t : Tree} (h : t.levelsIn ps) (d : Nat) : (t.lift s d).levelsIn ps := by
  induction t generalizing d with
  | bvar => simp only [lift]; split <;> rfl
  | _ => simp_all [lift, levelsIn]

theorem levelsIn_put {W : Nat → Tree} (hW : ∀ i, (W i).levelsIn ps) {t : Tree} (h : t.levelsIn ps) (d : Nat) : (t.put W d).levelsIn ps := by
  induction t generalizing d with
  | bvar => simp only [put]; split; · rfl
            exact levelsIn_lift _ (hW _) _
  | _ => simp_all [put, levelsIn]

theorem levelsIn_argR {t : Tree} (h : t.levelsIn ps) : ∀ i, (t.argR i).levelsIn ps := by
  induction t with
  | app f a h1 h2 =>
    simp only [levelsIn, Bool.and_eq_true] at h
    intro i
    cases i with
    | zero => exact h.2
    | succ i => exact h1 h.1 i
  | _ => intro i; cases i <;> rfl

end Tree

theorem Spelt.trans_sim {b c : Tree} (h : Sim A b c) : ∀ {a : Tree}, Spelt a b → Sim A a c := by
  induction h with
  | refl => exact fun h => h.sim
  | app h1 h2 i1 i2 => intro a h; cases h with | refl => exact .app h1 h2 | app h3 h4 => exact .app (i1 h3) (i2 h4)
  | lam h1 h2 i1 i2 => intro a h; cases h with | refl => exact .lam h1 h2 | lam h3 h4 => exact .lam (i1 h3) (i2 h4)
  | pi h1 h2 i1 i2 => intro a h; cases h with | refl => exact .pi h1 h2 | pi h3 h4 => exact .pi (i1 h3) (i2 h4)
  | sort h1 => intro a h; exact (h.trans (.sort h1)).sim
  | const h1 => intro a h; exact (h.trans (.const h1)).sim
  | proj h1 i1 => intro a h; cases h with | refl => exact .proj h1 | proj h2 => exact .proj (i1 h2)
  | letE h1 h2 h3 i1 i3 => intro a h; cases h with | refl => exact .letE h1 h2 h3 | letE h4 h5 h6 => exact .letE (i1 h4) (h5.trans h2) (i3 h6)
  | ann1 h1 h2 i2 =>
    intro a h
    cases h with
    | refl => exact .ann1 h1 h2
    | app h3 h4 => cases h3 with | refl => exact .ann1 h1 (i2 h4) | const _ => exact .ann1 h1 (i2 h4)
  | ann2 h1 h2 i2 =>
    intro a h
    cases h with
    | refl => exact .ann2 h1 h2
    | app h3 h4 =>
      cases h3 with
      | refl => exact .ann2 h1 h2
      | app h5 h6 => cases h5 with | refl => exact .ann2 h1 (i2 h6) | const _ => exact .ann2 h1 (i2 h6)

namespace Frm

variable {f : Frm}

theorem levelsIn_raw (h : f.w.levelsIn ps) (i : Nat) : (f.raw i).levelsIn ps := by
  simp only [raw, place]
  split
  · rfl
  split
  · exact Tree.levelsIn_lift _ (Tree.levelsIn_argR h _) _
  · rfl

theorem raw_instL (i : Nat) : (f.raw i).instL f.ps₀ f.us₀ = f.at_ i := by
  simp only [raw, at_, place]
  split
  · rfl
  split
  · exact Tree.lift_instL ..
  · rfl

theorem Says.sim {vs : List RawLevel} {d : Nat} {g t : Tree} (h : Says A f 0 0 d g t) (hW : Whole f.ps₀ f.us₀)
    (hu : List.Forall₂ LevelEq (vs.map (·.subst f.ps₀ f.us₀)) f.us) (hl : vs.length = f.ps.length) (hv : ∀ v ∈ vs, v.levelsIn f.ps₀) (hw : f.w.levelsIn f.ps₀)
    (hg : g.levelsIn f.ps) (ht : t.levelsIn f.ps₀) : Sim A ((g.instL f.ps vs).put f.raw d) t := by
  refine hW.sim (Spelt.trans_sim h.rel ((Tree.instL_spelt hu g).put f.at_ d)) (Tree.levelsIn_put (levelsIn_raw hw) (Tree.levelsIn_instL hv hl hg) d) ht ?_ rfl
  rw [Tree.put_instL, Tree.instL_instL hl hg, funext raw_instL]

end Frm

end Soulgem
