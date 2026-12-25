module

public import Soulgem.Theory.Blocks.FieldOpen

/-! A generated minor premise, opened. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ls : List RawLevel} {ι : IndSig}

theorem filterMap_eq {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]

theorem recFields_eq {α : Type} (T : DForm → Nat → α) (φs : List DForm) {n : Nat} (hn : φs.length = n) :
    (List.finRange n).filterMap (fun f => (φs[f.val]?).bind fun φ => φ.ifRec (T φ f.val)) =
      (φs.zipIdx.filter fun x => match x.1 with | .const => false | _ => true).map fun x => T x.1 x.2 := by
  subst hn
  have h1 : (List.finRange φs.length).filterMap (fun f => (φs[f.val]?).bind fun φ => φ.ifRec (T φ f.val)) =
      (List.range φs.length).filterMap fun f => (φs[f]?).bind fun φ => φ.ifRec (T φ f) := by
    rw [← map_val_finRange, List.filterMap_map]; rfl
  rw [h1]
  induction φs using List.reverseRecOn with
  | nil => rfl
  | append_singleton φs φ ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append, List.zipIdx_append, List.filter_append, List.map_append]
    congr 1
    · rw [← ih (by rw [← map_val_finRange, List.filterMap_map]; rfl)]
      refine filterMap_eq fun i hi => ?_
      rw [List.getElem?_append_left (List.mem_range.mp hi)]
    · cases φ <;> simp [DForm.ifRec]

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem baseAt_lift {D i : Nat} (hD : S.np ≤ D) (hi : i < S.np + b.types.length) (n : Nat) : S.baseAt b ls (D + n) i = (S.baseAt b ls D i).lift n 0 := by
  unfold baseAt
  split
  · rw [Tree.lift_apps, varsAt_lift (by omega)]; rfl
  · rw [argsAt_varsAt (by omega), argsAt_varsAt (by omega)]
    simp only [Tree.lift, Nat.not_lt_zero, ite_false]
    congr 1; omega

theorem groupAt_lift (h : S.InstsOK Φ b) {D : Nat} (hD : S.np ≤ D) (n g : Nat) :
    (S.groupAt Φ b ls (D + n) g).params = (S.groupAt Φ b ls D g).params.map (·.lift n 0) := by
  have h0 : varsAt (D + n) 0 S.np = (varsAt D 0 S.np).map (·.lift n 0) := varsAt_lift (by omega)
  cases g with
  | zero => exact h0
  | succ g =>
    simp only [groupAt]
    cases hJ : S.insts[g]? with
    | none => exact h0
    | some J =>
      simp only [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      refine Tree.lift_put n _ 0 fun i hi => S.baseAt_lift hD ?_ n
      rw [← h.own]
      exact (h.params J (List.mem_of_getElem? hJ) t ht).2 i (by simpa using Tree.reads_instL'.mp hi)

theorem atomsOf_left {σ τ : List (Nat × Tree)} {i : Nat} (h : i < σ.length) (d : Tree) : (atomsOf (τ ++ σ)).getD i d = (atomsOf σ).getD i d := by
  rw [atomsOf_append, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h), ← List.getD_eq_getElem?_getD]

theorem recFields_mem {k : Nat × Nat} {c : Nat} {x : DForm × Nat} (h : x ∈ S.recFields k c) : (S.formsAt k c)[x.2]? = some x.1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_filter.mp h).1
  simp only [List.length_zipIdx] at hi
  simp [List.getElem?_eq_getElem hi]

theorem motiveVar_atoms (D : Nat) (k) : (S.motiveVar Φ b D k).atoms = ∅ := rfl

theorem minorAt_opn (h : RecordsOK S Φ b) (hf : FormsOK S Φ b) (hs : Sizes S Φ b ι) (hl : ls.length = b.params.length) {σ : List (Nat × Tree)}
    (hσ : Tree.Low σ) {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds) {m : Nat} (hm : σ.length = S.np + (S.classes Φ b).length + m)
    {C : Nat × Nat → Tree} (hC : ∀ k ∈ S.classes Φ b, (atomsOf σ).getD (S.np + (S.classes Φ b).idxOf k) (.sort .zero) = C k)
    {S' : Set (Nat × Tree)} (hS : ∀ y ∈ S', y.1 < σ.length) (k : ι.Cls) (c : Fin ((ι.sigOf k.1).nctors k.2)) {t : IndType} {q : Ctor}
    (ht : (S.record Φ b (grpNo k.1)).types[k.2.val]? = some t) (hq : ((S.record Φ b (grpNo k.1)).ctorsOf t.name)[c.val]? = some q) :
    (S.minorAt Φ b ls m (clsNo k) c.val).atoms = ∅ ∧
    SameCut q.nfields ((S.minorAt Φ b ls m (clsNo k) c.val).opn σ) (((S.open_ (b := b)).group Φ b ls Ds (grpNo k.1)).ctorAt q) ∧
    MinorSyn (S.open_ (b := b)) ls Ds C S' k c t.name q.name ((S.open_ (b := b)).group Φ b ls Ds (grpNo k.1)).levels
      ((S.open_ (b := b)).group Φ b ls Ds (grpNo k.1)).params (((S.open_ (b := b)).group Φ b ls Ds (grpNo k.1)).ctorAt q)
      ((S.minorAt Φ b ls m (clsNo k) c.val).opn σ) := by
  have hkn : clsNo k = (grpNo k.1, k.2.val) := clsNo_eq k.1 k.2
  have hkm : clsNo k ∈ S.classes Φ b := by rw [← hs.classes]; exact List.mem_map_of_mem (ι.mem_classes k)
  have hidx := List.idxOf_lt_length_of_mem hkm
  have ht0 : (S.record Φ b (clsNo k).1).types[(clsNo k).2]? = some t := by rw [hkn]; exact ht
  have hty := S.typeAt_eq ht0
  have hq0 : (S.ctorsAt Φ b (clsNo k))[c.val]? = some q := by rw [ctorsAt, hty, hkn]; exact hq
  have hqd : (S.ctorsAt Φ b (clsNo k)).getD c.val default = q := by rw [List.getD_eq_getElem?_getD, hq0]; rfl
  have hni : ι.ar k = t.nindices := by rw [hs.nindices, hty]
  have hnf : (ι.sigOf k.1).nfields k.2 c = q.nfields := by rw [hs.nfields, hqd]
  have hD : S.np ≤ σ.length := by omega
  have hg : (clsNo k).1 = grpNo k.1 := by rw [hkn]
  have ht' := List.mem_of_getElem? ht
  have hq' := List.mem_of_getElem? hq
  obtain ⟨f, r, h1, h2, h3, h4, h5⟩ := S.result_open h hl hDl hDs hD (grpNo k.1) ht' hq'
  obtain ⟨K, Tys, k1, k2, k3, k4, k5⟩ := S.canon_open h hf hkm hq0
  let τ := nv σ.length q.nfields ++ σ
  have hτ : Tree.Low τ := nv_low hσ q.nfields
  have hτl : τ.length = σ.length + q.nfields := by simp [τ]; omega
  let g := grpNo k.1
  let kk := clsNo k
  let E := σ.length + q.nfields
  have hE : E = σ.length + q.nfields := rfl
  have hidx : (S.classes Φ b).idxOf kk < (S.classes Φ b).length := hidx
  let H : Nat → Nat × Nat → List Tree → Tree → Tree := fun D k is x => .app ((S.motiveVar Φ b D k).apps is) x
  let L := S.recFields kk c.val
  let F : DForm × Nat → Nat → Tree := fun x j => S.hypAt Φ b ls .pi H (E + j) σ.length g x.2 0 x.1
  let R₀ : Tree := .app ((S.motiveVar Φ b E kk).apps (r.lastArgs t.nindices))
    ((Tree.const q.name (S.groupAt Φ b ls σ.length g).levels).apps ((S.groupAt Φ b ls E g).params ++ varsAt E σ.length q.nfields))
  let g0 : Tree → Tree := fun r => (L.zipIdx.map fun x => F x.1 x.2).foldr .pi
    (.app ((S.motiveVar Φ b (E + L.length) kk).apps ((r.lastArgs t.nindices).map (·.lift L.length 0)))
      ((Tree.const q.name (S.groupAt Φ b ls σ.length g).levels).apps
        ((S.groupAt Φ b ls (E + L.length) g).params ++ varsAt (E + L.length) σ.length q.nfields)))
  have hM : S.minorAt Φ b ls m kk c.val = (restIn (S.groupAt Φ b ls σ.length g) q.params q.type).atEnd .pi q.nfields g0 := by
    simp only [minorAt, kk, hqd, hty, hg, ← hm]; rfl
  have hB : g0 r = (L.zipIdx.map fun x => F x.1 x.2).foldr .pi (R₀.lift L.length 0) := by
    have e1 : S.motiveVar Φ b (E + L.length) kk = (S.motiveVar Φ b E kk).lift L.length 0 := by
      simp only [motiveVar, Tree.lift, Nat.not_lt_zero, ite_false]
      congr 1; omega
    simp only [g0, R₀]
    congr 1
    rw [Tree.lift, Tree.lift_apps, Tree.lift_apps, List.map_append, ← S.groupAt_lift h.toInstsOK (by omega), ← varsAt_lift (by omega), e1]
    rfl
  have hLm {x} (hx : x ∈ L) : x.2 < q.nfields ∧ (S.formsAt kk c.val)[x.2]? = some x.1 := by
    have := S.recFields_mem hx
    exact ⟨by rw [← k3]; exact (List.getElem?_eq_some_iff.mp this).1, this⟩
  have hHa : ∀ e k is x, (∀ t ∈ is, t.atoms = ∅) → x.atoms = ∅ → (H e k is x).atoms = ∅ := fun e k is x h1 h2 => by
    simp only [H, Tree.atoms, Tree.atoms_apps_nil (S.motiveVar_atoms (Φ := Φ) (b := b) e k) h1, h2, Set.union_empty]
  have hFa {x} (hx : x ∈ L) (j : Nat) : (F x j).atoms = ∅ := S.hypAt_atoms (.inl rfl) hHa x.1 (k5 _ _ (hLm hx).2).2.1
  have hR₀ : R₀.atoms = ∅ := by
    simp only [R₀, Tree.atoms, Tree.atoms_apps_nil (S.motiveVar_atoms (Φ := Φ) (b := b) E kk) h4, Set.empty_union]
    exact Tree.atoms_apps_nil rfl fun t ht => (List.mem_append.mp ht).elim (S.groupAt_atoms h.toInstsOK g t) (varsAt_atoms t)
  have hga : (g0 r).atoms = ∅ := by
    rw [hB, (show IsBinder .pi from .inl rfl).foldr_atoms, Tree.lift_atoms]
    refine ⟨fun A hA => ?_, hR₀⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact hFa (List.fst_mem_of_mem_zipIdx hx) _
  obtain ⟨m1, ds, m2, m3, m4⟩ := Tree.tele_open (c := .pi) (.inl rfl) h1 (S.restIn_atoms h.toInstsOK g ((h.record g).ctor t ht' q hq').1) hga hσ
  have hF : ∀ x ∈ L, ∀ j, F x j = (F x 0).lift j 0 := fun x hx j => by
    have h7 := (hLm hx).1
    refine S.hypAt_lift (.inl rfl) (T := S.ntypes Φ b g) rfl (D := E) (by omega) (by omega) j (fun e k is y => ?_) x.1 ?_
    · have h8 := List.idxOf_le_length (a := k) (l := S.classes Φ b)
      simp only [H, Tree.lift, Tree.lift_apps, motiveVar]
      rw [ite_eq_right (by omega)]
      congr 4; omega
    · have := (k5 _ _ (hLm hx).2).2.1
      rwa [hg] at this
  have hopn : (g0 r).opn τ = (L.map fun x => (F x 0).opn τ).foldr .pi (R₀.opn τ) := by
    rw [hB]; exact close_arrows (Tree.closed_atomAt τ) F R₀ L hF
  have hnew : (varsAt E σ.length q.nfields).map (·.opn τ) = atomsOf (nv σ.length q.nfields) := by
    have := opn_new (σ := σ) (τ := nv σ.length q.nfields)
    rwa [nv_length, show (nv σ.length q.nfields ++ σ).length = E from hτl] at this
  have hCτ : ∀ k ∈ S.classes Φ b, ∀ ys : List (Nat × Tree), (S.motiveVar Φ b (E + ys.length) k).opn (ys ++ τ) = C k := fun k hk ys => by
    have h8 := List.idxOf_lt_length_of_mem hk
    have e2 : E + ys.length = (ys ++ τ).length := by simp [hτl, E]; omega
    rw [motiveVar, e2, opn_bvar (by rw [← e2]; omega), atomsOf_left (by rw [hτl]; omega), atomsOf_left (by omega), hC k hk]
  have hRo : R₀.opn τ = .app ((C kk).apps ((r.lastArgs t.nindices).map (·.opn τ)))
      ((Tree.const q.name ((S.open_ (b := b)).group Φ b ls Ds g).levels).apps
        (((S.open_ (b := b)).group Φ b ls Ds g).params ++ atomsOf (nv σ.length q.nfields))) := by
    have e3 := S.groupAt_opn h.toInstsOK (ls := ls) hDl (hDs.append (nv σ.length q.nfields)) (by simp; omega) g
    rw [show (nv σ.length q.nfields ++ σ).length = E from hτl] at e3
    have e4 := S.groupAt_opn h.toInstsOK (ls := ls) hDl hDs hD g
    have e5 := hCτ kk hkm ([])
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at e5
    simp only [R₀]
    rw [show ∀ a b : Tree, (Tree.app a b).opn τ = .app (a.opn τ) (b.opn τ) from fun _ _ => rfl, Tree.opn_apps, Tree.opn_apps, List.map_append, hnew, e5]
    rw [← e4]
    congr 3
    exact (congrArg GroupAt.params e3).trans (congrArg GroupAt.params e4).symm
  have hlow {u : Tree} (hu : u.atoms = ∅) : (u.opn τ).Closed ∧ ∀ y ∈ (u.opn τ).atoms, y.1 < E :=
    ⟨Tree.closed_close (Tree.closed_atomAt τ) u, fun y hy => by have := hτ.close hu hy; rwa [hτl] at this⟩
  have harr : Arrows (L.map fun x => (F x 0).opn τ) (R₀.opn τ) ((g0 r).opn τ) := by
    rw [hopn]
    refine Arrows.foldr E fun u hu => ?_
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hlow hR₀
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact hlow (hFa hx 0)
  have hsp := hs.params k.1
  have hgs := (S.groupAt_size (ls := ls) h hl (D := σ.length) g).1
  have hxl (j : Nat) (hj : j < q.nfields) : (atomsOf (nv σ.length q.nfields))[j]? = some ((atomsOf τ).getD (σ.length + j) (.sort .zero)) := by
    rw [atomsOf_append, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), atomsOf_length, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simpa using hj)]
    rfl
  rw [hM, ← S.ctorAt_opn h hl hDl hDs hD g ht' hq']
  refine ⟨m1, m4, ⟨nv σ.length q.nfields, _, _, (r.lastArgs t.nindices).map (·.opn τ), _,
    fun f => ((S.formsAt kk c.val)[f.val]?).bind fun φ => φ.ifRec ((F (φ, f.val) 0).opn τ), _, by rw [← h5 _ (nv_length _ _)]; exact m3, m2,
    by rw [nv_length, hnf], nv_nodup _ _, fun x hx hx' => ?_, fun x hx D hD' hx' => ?_, ?_, by simp [h3, hni], ?_,
    by rw [show k.2.val = (clsNo k).2 by rw [hkn]]; exact k4, S.fields_nodup K Tys _, S.forms_levels fun f φ hφ => (k5 f φ hφ).2.2.1, ?_⟩⟩
  · have := (nv_mem hx).1; have := hS x hx'; omega
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hD'
    have := hσ.mem (List.mem_of_getElem? (hDs p D hp)) hx'
    have := (nv_mem hx).1; omega
  · rw [hsp, ← hgs, ← S.groupAt_opn h.toInstsOK (ls := ls) hDl hDs hD g]; simp [GroupAt.opn]
  · rw [recFields_eq (fun φ f => (F (φ, f) 0).opn τ) (S.formsAt kk c.val) (by rw [k3, hnf]), ← hRo]
    exact harr
  · intro f φ x hφ hx
    have hf1 : f.val < q.nfields := by rw [← hnf]; exact f.isLt
    have hψ : (S.formsAt kk c.val)[f.val]? = some ((S.formsAt kk c.val)[f.val]'(by rw [k3]; exact hf1)) := List.getElem?_eq_getElem _
    obtain ⟨c1, c2, -, c4⟩ := k5 _ _ hψ
    dsimp only
    rw [show (S.formsAt kk c.val)[f.val]? = _ from hψ, Option.bind_some]
    have hT : Tys.length = S.ntypes Φ b g := by rw [k1, hg]
    rw [hg] at c2
    have h9 := S.field_hyp (Φ := Φ) (ls := ls) (.inl rfl) (H := H) (G := fun k is x => .app ((C k).apps is) x) (S' := S') (g := g) (a := σ.length) hT
      (by rw [k3, k2]) hτ hDl (hDs.append (nv σ.length q.nfields)) (by omega) (by omega) (fun j hj => hxl j (by rwa [k2] at hj))
      (fun y hy => by have := hS y hy; omega) hHa (U := (· ∈ S.classes Φ b)) (fun ys k is x hk => by
        have := hCτ k hk ys
        rw [show τ.length = E from hτl]
        simp only [H]
        rw [show ∀ a b : Tree, (Tree.app a b).opn (ys ++ τ) = .app (a.opn (ys ++ τ)) (b.opn (ys ++ τ)) from fun _ _ => rfl, Tree.opn_apps, this])
      hψ c1 c2 c4 hφ hx
    rw [show τ.length = E from hτl] at h9
    exact h9

end DSkel

end Soulgem
