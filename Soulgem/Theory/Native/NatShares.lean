module

public import Soulgem.Theory.Native.NatGate

/-! What the gate's last step leaves alone, also when it refuses. -/

@[expose] public section

namespace Soulgem.R

variable {P : Fn → Stmt} {S : List Fn} {m m' : Mem}

def Stmt.allStores (may : Col → Exp → Bool) : Stmt → Bool := all fun
  | store c i _ => may c i
  | _ => true

theorem frame_exec {R : Mem → Mem → Prop} (hr : ∀ m, R m m) (ht : ∀ {m m' m''}, R m m' → R m' m'' → R m m'') {may : Col → Exp → Bool}
    (hw : ∀ {c i} (e : Exp) (m : Mem) (l : Loc), may c i = true → R m (wr m c (i.eval m l) (e.eval m l)))
    (hc : ∀ f ∈ S, ∀ n m l, ∀ m' ∈ ((P f).exec P n m l).mem, R m m') (n : Nat) (s : Stmt) (h1 : s.allStores may = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) :
    ∀ m' ∈ (s.exec P n m l).mem, R m m' :=
  wp_mem.1 (wp_all (J := fun m' _ => R m m') (fun _ j => j) (fun h j => ht j (hw _ _ _ h))
    (fun _ _ _ f _ _ _ hf _ j => wp_call fun i _ => wp_mem.2 fun m' h => ht j (hc f (h2 f hf) i _ _ m' h)) (fun _ j => j) h1 (hr m))

def laterStore : Col → Exp → Bool
  | .na, _ => true
  | .gl, .lit k => k < 2 ^ 32 && k != 35 && (claimGls.contains k || !sharedGl.contains k)
  | c, i => safeStore c i

theorem later_store {c : Col} {i : Exp} (e : Exp) (m : Mem) (l : Loc) (h : laterStore c i = true) :
    SharedBut m (wr m c (i.eval m l) (e.eval m l)) ∧ rd (wr m c (i.eval m l) (e.eval m l)) .gl 35 = rd m .gl 35 := by
  unfold laterStore at h
  split at h
  · exact ⟨⟨fun c _ hn _ i => rd_wr_col hn .., fun i _ => rd_wr_col (by decide) .., fun i _ _ => rd_wr_col (by decide) ..,
      fun c hc i _ => rd_wr_col (by rcases hc with rfl | rfl <;> decide) .., fun c hc i _ => rd_wr_col (by rcases hc with rfl | rfl <;> decide) ..⟩, rd_wr_col (by decide) ..⟩
  · next k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Exp.eval]
    exact ⟨{
      cols := fun c hc _ _ i => rd_wr_col (by rintro rfl; revert hc; decide) ..
      runs := fun i _ => rd_wr_col (by decide) ..
      gl := fun i hi hn => rd_wr_ne _ _ _ (by
        have := (by decide : ∀ i ∈ sharedGl, i < 2 ^ 32) i hi
        rintro e
        obtain rfl : i = k := by omega
        exact h3.elim hn fun h => h hi)
      low := fun c hc i _ => rd_wr_col (by rcases hc with rfl | rfl <;> decide) ..
      levels := fun c hc i _ => rd_wr_col (by rcases hc with rfl | rfl <;> decide) .. }, rd_wr_ne _ _ _ (by omega)⟩
  · next c i h1 h2 =>
    refine ⟨(safe_store h).but, rd_wr_col ?_ ..⟩
    rintro rfl
    unfold safeStore at h
    split at h
    · exact h2 _ rfl rfl
    · cases h
    all_goals simp_all

def topCalls : List Fn := [.native, .again]

set_option maxRecDepth 20000 in
theorem topP_stores : topP.allStores laterStore = true := by decide +kernel
theorem topP_calls : ∀ g ∈ topP.calls, g ∈ topCalls := by decide +kernel
theorem topP_sure : topP.sure givers = true := by decide +kernel

theorem top_shares (h : Shares P S) (h' : Spares P S fileCols fileGls) (hS : ∀ f ∈ topCalls, f ∈ S) {n : Nat} {l : Loc} :
    ∀ m' ∈ (topP.exec P n m l).mem, SharedBut m m' ∧ rd m' .gl 35 = rd m .gl 35 :=
  frame_exec (R := fun m m' => SharedBut m m' ∧ rd m' .gl 35 = rd m .gl 35) (fun m => ⟨.refl m, rfl⟩) (fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩)
    later_store (fun f hf n m l m' hm => ⟨(shared_fn h hf m' hm).but, (spares_fn h' hf m' hm).2 35 (by decide) (by decide)⟩) n topP topP_stores
    (fun g hg => hS g (topP_calls g hg)) m l

theorem top_sure (h : AllSure P S givers) (hS : ∀ f ∈ topCalls, f ∈ S) {n : Nat} {l : Loc} (hm : Sure m) : ∀ m' ∈ (topP.exec P n m l).mem, Sure m' :=
  sure_exec h givers_sure n topP topP_sure (fun g hg => hS g (topP_calls g hg)) m l hm

end Soulgem.R
