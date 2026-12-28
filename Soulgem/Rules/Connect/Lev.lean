module

public import Soulgem.Rules.Connect.Built

@[expose] public section

set_option autoImplicit false
namespace Soulgem.Conn
open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

theorem levelsIn_of_scoped {ps : List Name} : ∀ {l : RawLevel}, (lv ps l).Scoped ps.length → l.levelsIn ps
  | .zero, _ => rfl
  | .succ a, h => levelsIn_of_scoped (l := a) h
  | .max a b, h | .imax a b, h => Bool.and_eq_true_iff.mpr ⟨levelsIn_of_scoped h.1, levelsIn_of_scoped h.2⟩
  | .param u, h => by
    have h : ps.idxOf u < ps.length := h
    simpa [RawLevel.levelsIn] using List.idxOf_lt_length_iff.1 h

theorem ctxCnt_append (hE : ScopedEnv E) {ps : List Name} : ∀ {As Γ : List Tree}, CtxCnt E ps.length (ctxOf ps Γ) →
    (∀ (i : Nat) A, As[i]? = some A → ∃ l, HasType E ps.length (ctxOf ps (Γ ++ As.take i)) (tm ps A) (.sort l)) → CtxCnt E ps.length (ctxOf ps (Γ ++ As))
  | [], Γ, h, _ => by simpa using h
  | A :: As, Γ, h, h1 => by
    have ⟨l, h2⟩ := h1 0 A rfl
    have h3 := (hasType_cnt hE h (by simpa using h2)).1
    have := ctxCnt_append hE (As := As) (Γ := Γ ++ [A]) (by rw [ctxOf_snoc]; exact h.cons h3) fun i B hB => by simpa using h1 (i + 1) B hB
    simpa using this

theorem cnt_pis {n : Nat} {Δ : Tele} {X : Term} (h : ∀ A ∈ Δ, Cnt E n A) (h' : Cnt E n X) : Cnt E n (pis Δ X) := by
  induction Δ with
  | nil => exact h'
  | cons A Δ ih => exact ⟨h A (.head _), ih fun B hB => h B (.tail _ hB)⟩

section
variable (K : Books E) (H : Delivered (rules Φ E) D c r S F Ms Gs)
include K H

theorem params_cnt : CtxCnt E r.params.length (ctxOf r.params (F.params.map Prod.fst)) := by
  have := ctxCnt_append K.levels (As := F.params.map Prod.fst) (Γ := []) ctxCnt_nil fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h1, rfl⟩ := hA
    exact ⟨_, H.flatTyping.params i B l h1⟩
  simpa using this

theorem level_in : S.level.levelsIn r.params = true := by
  obtain ⟨t, _, h, -⟩ := H.facts.record.first
  have h0 : 0 < F.own.length := by
    rw [H.flat.count]; exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h).1 (own_le H)
  obtain ⟨ix, -, h2⟩ := ix_get H h0
  have h3 := H.flatOwn _ (List.mem_of_getElem? h2)
  have key : ∀ {l : List Tree} {t : Tree}, Tree.levelsIn r.params (l.foldr .pi t) = true → t.levelsIn r.params = true := by
    intro l t h
    induction l with
    | nil => exact h
    | cons a l ih => exact ih (Bool.and_eq_true_iff.mp h).2
  exact key h3

theorem base_cnt : CtxCnt E r.params.length (ctxOf r.params F.base.trees) := by
  intro B hB
  rw [DSkel.base_trees, ctxOf, List.map_append, List.reverse_append, List.mem_append] at hB
  rcases hB with hB | hB
  · rw [List.mem_reverse, List.mem_map] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    simp only [Cxt.trees, Cxt.types, List.map_map, List.mem_map] at hA
    obtain ⟨⟨A, p⟩, hA, rfl⟩ := hA
    rw [List.mem_zipIdx_iff_getElem?] at hA
    obtain ⟨ix, h2, h3⟩ := ix_get H (List.getElem?_eq_some_iff.1 hA).1
    have hA : F.own[p]? = some A := by simpa using hA
    cases hA.symm.trans h3
    have h4 := ctxCnt_append K.levels (As := ix.map Prod.fst) (params_cnt K H) fun i A hA => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
      obtain ⟨⟨B, l⟩, h5, rfl⟩ := hA
      have h6 := (H.flatTyping.indices p ix i B l h2 h5).1
      exact ⟨_, h6⟩
    simp only [Function.comp, tm_lift]
    refine All.shift ?_
    rw [foldr_pis H]
    refine cnt_pis (fun A hA => ?_) (Port.lv_scoped (level_in K H))
    exact h4 A (by rw [ctxOf, List.map_append, List.reverse_append]; exact List.mem_append_left _ (List.mem_reverse.2 hA))
  · exact params_cnt K H B hB

theorem field_level {p i j : Nat} {G : DCtor} {t : Tree} {l : RawLevel} (h3 : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) (ht : G.fields[j]? = some t)
    (hl : HasType E r.params.length (ctxOf r.params (F.base.trees ++ G.fields.take j)) (tm r.params t) (.sort (lv r.params l))) : l.levelsIn r.params := by
  have h4 := ctxCnt_append K.levels (As := G.fields.take j) (base_cnt K H) fun i' A hA => by
    have h5 := List.getElem?_take ▸ hA
    split at h5
    · next h6 =>
      obtain ⟨l, -, -, h7⟩ := H.flatTyping.fields p i G i' A h3 h5
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt h6)]
      exact ⟨_, h7⟩
    · cases h5
  exact levelsIn_of_scoped (hasType_cnt K.levels h4 hl).2

end

theorem ctor_walk (T : Built Φ E D) (H : Delivered (rules Φ E) D c r S F Ms Gs) {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    {C : LeanRules.Ctor} (hC : C ∈ f.ctors) : Own.CtorWalk E (blockOf Φ r S F) p C := by
  have K := T.books
  obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get H hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get H h1 hC
  have h4 := H.flatGroups.own
  obtain ⟨φ, h5, h6, h7, h7'⟩ := h4 p i G h3
  have h5 : formsAt F.forms p i = some φ := h5
  have key : ∀ (j : Nat) (a : Field), (ctorOf r F p i q G).fields[j]? = some a → ∃ t ψ l, G.fields[j]? = some t ∧ φ[j]? = some ψ ∧ a.type = tm r.params t ∧ a.level = lv r.params l ∧
      a.recur = formOf r.params F.own.length j ψ ∧ LevelOk r.params (selfLevels r.params) l F.level ∧
      HasType E r.params.length (ctxOf r.params (F.base.trees ++ G.fields.take j)) (tm r.params t) (.sort (lv r.params l)) := by
    intro j a hj
    simp only [ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hφ := List.getElem?_eq_getElem (h6 ▸ (List.getElem?_eq_some_iff.1 ht).1)
    obtain ⟨l, l1, l2, l3⟩ := H.flatTyping.fields p i G j t h3 ht
    exact ⟨t, _, l, ht, hφ, rfl, by simp only [l1, Option.getD_some], by simp only [h5, Option.getD_some, hφ, Option.bind_some], l2, l3⟩
  have ctx : ∀ {j : Nat} {t : Tree}, G.fields[j]? = some t → Roles F.own.length j (F.base ++ Cxt.fields G φ j) ∧ (F.base ++ Cxt.fields G φ j).map Prod.fst = F.base.trees ++ G.fields.take j :=
    fun ht => ⟨base_roles (F := F) h6 (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ht).1), by rw [List.map_append]; exact congrArg _ (DCtor.fields_trees h6 _)⟩
  refine ⟨fun j a hj => ?_, fun a ha => ?_, fun j a hj => ?_, fun j a hj hn => ?_, fun j a γ j' is hj hs => ?_, ?_⟩
  · obtain ⟨t, ψ, l, ht, -, e1, e2, -, -, l3⟩ := key j a hj
    rw [ctorCtx_eq H, e1, e2]; exact l3
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨t, ψ, l, ht, -, -, e2, -, l2, l3⟩ := key j a hj
    rw [e2]
    exact levelOK (field_level K H h3 ht l3) (level_in K H) (H.flat.level ▸ l2)
  · obtain ⟨t, ψ, l, ht, -, e1, -⟩ := key j a hj
    rw [e1]; exact field_replaced T H h1 h3 ht
  · obtain ⟨t, ψ, l, ht, hψ, e1, -, e3, -⟩ := key j a hj
    obtain ⟨hR, e⟩ := ctx ht
    have := form_none K hR (h7 j t _ ht hψ).2 (e3.symm.trans hn)
    rwa [e1, fams_length H, ctorCtx_eq H, ← e]
  · obtain ⟨t, ψ, l, ht, hψ, e1, -, e3, -⟩ := key j a hj
    obtain ⟨hR, e⟩ := ctx ht
    obtain ⟨h10, h11⟩ := form_meets (fun g s => by simp [DSkel.former, H.flat.insts]) hR (h7 j t _ ht hψ).2 (e3.symm.trans hs)
    rw [e1, fams_length H, ctorCtx_eq H, ← e]
    exact ⟨h10, h11⟩
  · have ⟨ix, h8, _⟩ := ix_get H (p := p) (by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1)
    have h9 := (H.flatTyping.targets p i G ix h3 h8).2
    rw [ctorCtx_eq H, show (ctorOf r F p i q G).fields.length = G.fields.length by simp [ctorOf], List.take_length]
    have hp : p < F.own.length := by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1
    have hR := base_roles (F := F) (C := G) h6 (Nat.le_refl _)
    have h10 : ∀ t ∈ G.targets, (lower F.own.length G.fields.length (tm r.params t)).shift F.own.length G.fields.length = tm r.params t := fun t ht =>
      lower_shift (hR.free (fun _ h => h) (h7' t ht).2)
    have e : (blockOf Φ r S F).occurrence G.fields.length ([]) p (ctorOf r F p i q G).indices =
        tm r.params ((Tree.bvar (G.fields.length + (F.own.length - 1 - p))).apps G.targets) := by
      rw [Block.occurrence, fams_length H, tm_apps]
      simp only [Tele.shift, List.mapIdx_nil, pis, List.foldr_nil, List.length_nil, Nat.zero_add, Nat.add_zero, ctorOf, List.map_map, tm]
      exact congrArg _ (List.map_congr_left h10)
    rw [e]
    rw [H.flat.level] at h9
    exact h9

end Soulgem.Conn
