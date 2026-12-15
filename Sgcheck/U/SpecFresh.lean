import Sgcheck.U.SpecStep

/-! # A step's additions succeed when its names are absent and distinct

`AdmitsKT` asks `env.addConst`, `b.add env` and `addNested` to return `some`. They fail only on a present name, or
on a name the same addition already added. The sweep checks absence against the index (`namesAbsentB`) and
distinctness of the step's own names (`namesNodupB`). -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested

def namesNodupB (ns : List Name) : Bool := decide ns.Nodup

theorem addConst_exists {env : VEnv} {n : Name} (ci : VConstant) (h : env.constants n = none) :
    ∃ env', env.addConst n ci = some env' := ⟨_, by unfold VEnv.addConst; rw [h]⟩

theorem addFold_exists : ∀ (cs : List (Name × VConstant)) (env : VEnv), (cs.map (·.1)).Nodup →
    (∀ x ∈ cs, env.constants x.1 = none) → ∃ e, addFold env cs = some e
  | [], env, _, _ => ⟨env, rfl⟩
  | x :: cs, env, hnd, habs => by
    obtain ⟨e1, he1⟩ := addConst_exists x.2 (habs x (List.mem_cons_self ..))
    have hnd' : (cs.map (·.1)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hx : x.1 ∉ cs.map (·.1) := (List.nodup_cons.mp (by simpa using hnd)).1
    have := addFold_exists cs e1 hnd' (fun y hy => by
      rw [addConst_constants he1]
      have hne : x.1 ≠ y.1 := fun h => hx (h ▸ List.mem_map_of_mem hy)
      simp only [if_neg hne]
      exact habs y (List.mem_cons_of_mem _ hy))
    obtain ⟨e, he⟩ := this
    exact ⟨e, by rw [addFold_cons, he1]; exact he⟩

theorem addFold_absent {env e : VEnv} {cs : List (Name × VConstant)} (hf : addFold env cs = some e) {c : Name}
    (hc : c ∉ cs.map (·.1)) (h0 : env.constants c = none) : e.constants c = none := by
  obtain ⟨-, -, -, hm, -, -⟩ := addFold_spec hf
  cases hx : e.constants c with
  | none => rfl
  | some ci =>
    rcases hm c ci hx with ⟨y, hy, hyc, -⟩ | h
    · exact absurd (hyc ▸ List.mem_map_of_mem hy) hc
    · rw [h0] at h; cases h

/-- `b.add` succeeds when the block's type, constructor and recursor names are absent and distinct. -/
theorem plain_add_exists (b : SBlock) (env : VEnv)
    (hnd : ((typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1)).Nodup)
    (habs : ∀ c ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), env.constants c = none) :
    ∃ env', b.add env = some env' := by
  simp only [List.map_append, List.append_assoc] at hnd habs
  have hT := List.nodup_append.mp hnd
  obtain ⟨hndT, hnd2, hdisj⟩ := hT
  have hC := List.nodup_append.mp hnd2
  obtain ⟨hndC, hndR, hdisj2⟩ := hC
  obtain ⟨e1, h1⟩ := addFold_exists (typeConsts b) env hndT (fun x hx => habs _ (by
    simp only [List.mem_append, List.mem_map]; exact .inl ⟨x, hx, rfl⟩))
  obtain ⟨e2, h2⟩ := addFold_exists (ctorConsts b) e1 hndC (fun x hx => by
    refine addFold_absent h1 (fun hm => hdisj _ hm _ (List.mem_append_left _ (List.mem_map_of_mem hx)) rfl)
      (habs _ ?_)
    simp only [List.mem_append, List.mem_map]; exact .inr (.inl ⟨x, hx, rfl⟩))
  obtain ⟨e3, h3⟩ := addFold_exists (recConsts b) e2 hndR (fun x hx => by
    refine addFold_absent h2 (fun hm => hdisj2 _ hm _ (List.mem_map_of_mem hx) rfl)
      (addFold_absent h1 (fun hm => hdisj _ hm _ (List.mem_append_right _ (List.mem_map_of_mem hx)) rfl) (habs _ ?_))
    simp only [List.mem_append, List.mem_map]; exact .inr (.inr ⟨x, hx, rfl⟩))
  refine ⟨iotaFold b e3, ?_⟩
  unfold SBlock.add
  simp only [bind, Option.bind]
  rw [BlockModel.withTypes_eq, h1]
  simp only []
  have h2' : b.ctors.foldlM (fun e c => e.addConst c.name { uvars := b.uvars, type := c.type }) e1 = some e2 := by
    simpa [addFold, ctorConsts, List.foldlM_map] using h2
  rw [h2']
  simp only []
  have h3' : (List.range b.ntypes).foldlM
      (fun e d => e.addConst (b.recName d) { uvars := b.recUvars, type := b.recType d }) e2 = some e3 := by
    simpa [addFold, recConsts, List.foldlM_map] using h3
  rw [h3']
  rfl

/-- `addNested` succeeds when the user types', constructors' and recursors' names are absent and distinct. -/
theorem nested_add_exists (tr : Translated) (b : SBlock) (nuser : Nat) (env : VEnv)
    (hnd : ((nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser).map (·.1)).Nodup)
    (habs : ∀ c ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser).map (·.1),
      env.constants c = none) :
    ∃ env', addNested tr b nuser env = some env' := by
  simp only [List.map_append, List.append_assoc] at hnd habs
  obtain ⟨hndT, hnd2, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨hndC, hndR, hdisj2⟩ := List.nodup_append.mp hnd2
  obtain ⟨e1, h1⟩ := addFold_exists (nTypeConsts b nuser) env hndT (fun x hx => habs _ (by
    simp only [List.mem_append, List.mem_map]; exact .inl ⟨x, hx, rfl⟩))
  obtain ⟨e2, h2⟩ := addFold_exists (nCtorConsts tr b nuser) e1 hndC (fun x hx => by
    refine addFold_absent h1 (fun hm => hdisj _ hm _ (List.mem_append_left _ (List.mem_map_of_mem hx)) rfl)
      (habs _ ?_)
    simp only [List.mem_append, List.mem_map]; exact .inr (.inl ⟨x, hx, rfl⟩))
  obtain ⟨e3, h3⟩ := addFold_exists (nRecConsts tr b nuser) e2 hndR (fun x hx => by
    refine addFold_absent h2 (fun hm => hdisj2 _ hm _ (List.mem_map_of_mem hx) rfl)
      (addFold_absent h1 (fun hm => hdisj _ hm _ (List.mem_append_right _ (List.mem_map_of_mem hx)) rfl) (habs _ ?_))
    simp only [List.mem_append, List.mem_map]; exact .inr (.inr ⟨x, hx, rfl⟩))
  refine ⟨nIotaFold tr b nuser e3, ?_⟩
  unfold addNested
  simp only [bind, Option.bind]
  have h1' : (b.types.take nuser).foldlM
      (fun e t => e.addConst t.name ({ uvars := b.uvars, type := t.type } : VConstant)) env = some e1 := by
    simp only [addFold, nTypeConsts] at h1
    rw [List.foldlM_map] at h1
    exact h1
  rw [h1']
  simp only []
  have h2' : ((b.types.take nuser).flatMap (·.ctors)).foldlM
      (fun e c => e.addConst c.name ({ uvars := b.uvars, type := tr.restore [] b.nparams c.type } : VConstant)) e1 =
      some e2 := by
    simpa [addFold, nCtorConsts, List.foldlM_map] using h2
  rw [h2']
  simp only []
  have h3' : (nestedRecs tr b nuser).foldlM
      (fun e r => e.addConst r.name ({ uvars := b.recUvars, type := r.type } : VConstant)) e2 = some e3 := by
    simpa [addFold, nRecConsts, List.foldlM_map] using h3
  rw [h3']
  rfl

end Sgcheck.U
