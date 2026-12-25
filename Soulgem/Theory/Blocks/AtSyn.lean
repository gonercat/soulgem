module

public import Soulgem.Theory.Blocks.RecEnd

/-! The conditions a program shows give those under which a record reads at the entry of its block. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ι : IndSig}

theorem Tree.cut_cut {a k : Nat} : ∀ {t f r f' r' : Tree}, t.cut a = some (f, r) → r.cut k = some (f', r') → ∃ g, t.cut (a + k) = some (g, r') := by
  induction a with
  | zero => intro t f r f' r' h1 h2; cases h1; exact ⟨f', by rw [Nat.zero_add]; exact h2⟩
  | succ a ih =>
    intro t f r f' r' h1 h2
    cases t with
    | pi A b =>
      simp only [Tree.cut, Option.map_eq_some_iff] at h1
      obtain ⟨x, h1, h3⟩ := h1
      cases h3
      obtain ⟨g, h4⟩ := ih (f := x.1) (r := x.2) h1 h2
      exact ⟨.pi A g, by rw [Nat.add_right_comm, Tree.cut, h4]; rfl⟩
    | _ => cases h1

theorem Tree.sort_ne_apps {l : RawLevel} {c : Name} {us : List RawLevel} {as : List Tree} : Tree.sort l ≠ (Tree.const c us).apps as := by
  induction as using List.reverseRecOn with
  | nil => exact nofun
  | append_singleton as a _ => rw [Tree.apps, List.foldl_append]; exact nofun

theorem recRaw_length {nl : Nat} {ps : List Name} {ls u} (h : recRaw nl ps = some (ls, u)) : ls.length = nl := by
  unfold recRaw at h
  split at h
  · cases h; simp; omega
  · split at h
    · cases h; simpa
    · cases h

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem class_cls (hs : Sizes S Φ b ι) {k} (hk : k ∈ S.classes Φ b) : ∃ k' : ι.Cls, clsNo k' = k := by
  rw [← hs.classes] at hk
  obtain ⟨k', -, h⟩ := List.mem_map.mp hk
  exact ⟨k', h⟩

theorem own_class {s : Nat} (h : s < b.types.length) : ((0, s) : Nat × Nat) ∈ S.classes Φ b := by
  simp only [classes, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨0, by omega, s, h, rfl⟩

theorem open_params : (S.open_ (b := b)).params.length = S.np := by
  have := congrArg List.length (S.params_open (b := b))
  simpa using this

theorem open_vars : ((S.open_ (b := b)).params.map Prod.fst ++ (S.open_ (b := b)).own).Nodup := by
  rw [params_open, own_skel, paramCxt_trees]
  refine List.nodup_append.mpr ⟨newVars_nodup double_inj _ _, newVars_nodup double_inj _ _, newVars_disjoint double_inj (by simp)⟩

theorem open_insts {J : RInst} (h : J ∈ (S.open_ (b := b)).insts) : ∃ J₀ ∈ S.insts, J.head = J₀.head ∧
    J.levels = J₀.levels.map (·.subst b.params (selfLevels b.params)) ∧
    J.params = J₀.params.map (·.inVars b.params (selfLevels b.params) (2 * ·) S.base.trees) := by
  simp only [open_, skel, List.mem_map] at h
  obtain ⟨⟨J₀, g⟩, h1, rfl⟩ := h
  exact ⟨J₀, List.fst_mem_of_mem_zipIdx h1, rfl, rfl, rfl⟩

theorem recName_get (hs : Sizes S Φ b ι) (hh : HeadOK S Φ b) (k : ι.Cls) : (Part.recr k).name b = some (S.recNameAt Φ b (clsNo k)) := by
  have h1 : (ι.classPos k).val < (recNames (b.types.map (·.name)) b.nnested).length := by
    have h2 := (ι.classPos k).isLt
    have h3 := hh.nested.trans hs.nmotives
    simp only [recNames, List.length_append, List.length_map, List.length_range]
    omega
  rw [Part.name, recNameAt, hs.classIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl

theorem atSyn {A : Name → Nat → Prop} (hs : Sizes S Φ b ι) (hh : HeadOK S Φ b)
    (hm : RecordsOK S Φ b) (hf : FormsOK S Φ b) (hr : RecsOK S Φ b A) : AtSyn (S.open_ (b := b)) Φ b A ι where
  vars := S.open_vars
  lps := hh.names
  insts := by
    intro J hJ
    obtain ⟨J₀, h1, -, h2, h3⟩ := S.open_insts hJ
    have h4 := hh.instLevels J₀ h1
    refine ⟨fun t ht => ?_, fun l hl => ?_⟩
    · rw [h3] at ht
      obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ht
      exact levelsIn_inVars _ (h4.1 t ht')
    · rw [h2] at hl
      obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      rw [RawLevel.subst_self]; exact h4.2 l hl'
  ownLevels := by
    intro x hx
    obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem hx
    have h1 : (S.open_ (b := b)).own.length = S.own.length := by rw [own_skel]; simp [Cxt.trees]
    have h2 : s < S.own.length := by omega
    obtain ⟨h3, h4⟩ := hm.ownReads _ (List.getElem_mem h2)
    obtain ⟨x, h5, h6, -⟩ := S.own_opn hm.toInstsOK (ls := []) (σ := nv 0 S.np) (Ds := atomsOf (nv 0 S.np)) (by simp) S.params_nv (by simp)
      (List.getElem?_eq_getElem h2) h3 h4
    rw [List.getElem?_eq_getElem hs'] at h5
    cases h5
    rw [h6]
    exact levelsIn_inVars _ (hh.ownLevels _ (List.getElem_mem h2))
  blocks := by
    intro J hJ
    obtain ⟨J₀, h1, h2, -⟩ := S.open_insts hJ
    rw [h2]; exact hh.blocks J₀ h1
  levels := hh.levels
  closed := hh.closed
  nlevels := rfl
  nparams := by rw [open_params, hm.nparams]
  ntypes := by simp [open_, skel, hh.ctors.1]
  nested := by rw [hh.nested, hs.nmotives]
  isRec := hh.isRec
  types := by
    intro s t T ht hT
    have hsl := (List.getElem?_eq_some_iff.mp ht).1
    have hT0 := hT
    simp only [open_, skel, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Nat.zero_add] at hT
    obtain ⟨Cs, hCs, rfl⟩ := hT
    obtain ⟨ix, h1, h2⟩ := hh.indices s t ht
    refine ⟨?_, ?_, ?_⟩
    · simp [withLevels, List.getD_eq_getElem?_getD, h1, h2]
    · simp [hh.ctors.2 s t Cs ht hCs]
    · intro c k C hk hC
      have hkm := S.own_class (Φ := Φ) hsl
      have ht0 : (S.record Φ b ((0, s) : Nat × Nat).1).types[((0, s) : Nat × Nat).2]? = some t := ht
      have hk0 : (S.ctorsAt Φ b (0, s))[c]? = some k := by rw [ctorsAt, S.typeAt_eq ht0]; exact hk
      obtain ⟨K, Tys, -, k2, -, k4, -⟩ := S.canon_open hm hf hkm hk0
      have h3 : (S.open_ (b := b)).canon 0 s c = some (Skel.raw C) := by rw [Skel.canon, hT0, Option.bind_some, hC]; rfl
      have h4 : C.fields.length = k.nfields := by
        have := congrArg (List.length ∘ RICtor.fields) (Option.some.inj (h3.symm.trans k4))
        simpa [Skel.raw, DCtor.inVars, k2] using this
      refine ⟨h4.symm, ?_⟩
      obtain ⟨-, -, -, -, f, as, -, h6⟩ := (hm.record 0).ctor t (List.mem_of_getElem? ht) k (List.mem_of_getElem? hk)
      have h6 : (b.rest k.type).cut k.nfields = some (f, _) := h6
      unfold RawBlock.rest at h6
      cases h7 : k.type.cut b.nparams with
      | none =>
        rw [h7] at h6
        cases h8 : k.nfields with
        | zero => rw [h8] at h6; exact absurd (congrArg Prod.snd (Option.some.inj h6)) Tree.sort_ne_apps
        | succ n => rw [h8] at h6; cases h6
      | some x =>
        rw [h7] at h6
        obtain ⟨g, h9⟩ := Tree.cut_cut (f := x.1) (r := x.2) h7 h6
        rw [open_params, h4, ← hm.nparams]
        exact ⟨g, _, h9⟩
  ctors := hh.induct
  flags := hh.flags
  large := hr.large
  recs := by
    intro R hR
    obtain ⟨k, ls, u, h1, h2, h3, h4, ⟨n1, n2, n3, n4⟩, h6, h7, hk, hct, h8⟩ := hr.conds R hR
    obtain ⟨k, rfl⟩ := S.class_cls hs h1
    have hl := recRaw_length h3
    obtain ⟨ds, hd⟩ := S.paramDoms (ls := ls) hh
    refine ⟨k, ls, u, _, _, _, _, _, _, _, _, S.recNameAt Φ b, h2.symm, ⟨fun R' hR' => hr.params R' hR' R hR, fun k' => ⟨S.recName_get hs hh k',
      hr.all _ (by rw [← hs.classes]; exact List.mem_map_of_mem (ι.mem_classes k'))⟩⟩, h3, h4,
      ⟨n1.trans hs.nparams.symm, n2.trans hs.nmotives, n3.trans hs.nminors, n4.trans (hs.nindices k).symm⟩,
      S.topSyn hm hf hs hl u hd A, S.recSyn hm hf hs hl u hd k h6, h7, fun hz => ?_, by rw [hs.nctors]; exact hct, fun c r hr' => ?_⟩
    · obtain ⟨k1, k2, q, k3, k4⟩ := hk hz
      have k5 : (ι.sigOf k.1).nctors k.2 = 1 := by rw [hs.nctors, k3]; rfl
      refine ⟨k1, hs.nmotives.symm.trans k2, k5, fun c => ?_⟩
      have k6 : c.val = 0 := by have := c.isLt; omega
      rw [hs.nfields, k3, k6]; exact k4
    obtain ⟨q, c1, c2, c3, c4, c5⟩ := h8 c r hr'
    have hc : c < (ι.sigOf k.1).nctors k.2 := by rw [hs.nctors]; exact (List.getElem?_eq_some_iff.mp c1).1
    refine ⟨hc, _, ?_, c5, c4, ?_⟩
    · rw [c2]; exact S.ruleSyn hm hf hs hl u hd k ⟨c, hc⟩ (S.recNameAt Φ b) (R.params.map .param) c1
    · rw [c3, hs.nfields, List.getD_eq_getElem?_getD, c1]; rfl

end DSkel

end Soulgem
