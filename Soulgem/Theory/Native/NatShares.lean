module

public import Soulgem.Theory.Native.NatGate

/-! What the gate's last step leaves alone, also when it refuses. -/

@[expose] public section

namespace Soulgem.R

variable {P : Fn → Stmt} {S : List Fn} {m m' : Mem}

def Stmt.allStores (may : Col → Exp → Bool) : Stmt → Bool
  | store c i _ => may c i
  | seq s t | ite _ s t => s.allStores may && t.allStores may
  | loop _ s => s.allStores may
  | _ => true

theorem frame_exec {R : Mem → Mem → Prop} (hr : ∀ m, R m m) (ht : ∀ {m m' m''}, R m m' → R m' m'' → R m m'') {may : Col → Exp → Bool}
    (hw : ∀ {c i} (e : Exp) (m : Mem) (l : Loc), may c i = true → R m (wr m c (i.eval m l) (e.eval m l)))
    (hc : ∀ f ∈ S, ∀ n m l, ∀ m' ∈ ((P f).exec P n m l).mem, R m m') (n : Nat) (s : Stmt) (h1 : s.allStores may = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) :
    ∀ m' ∈ (s.exec P n m l).mem, R m m' := by
  induction n generalizing s m l with
  | zero => simp [Stmt.exec, Out.mem]
  | succ n ih =>
    simp only [Stmt.exec]
    induction s generalizing m l with
    | skip | refuse | set => rintro _ ⟨⟩; exact hr m
    | store c i e => rintro _ ⟨⟩; exact hw _ _ _ h1
    | seq s t hs ht' =>
      simp only [Stmt.allStores, Bool.and_eq_true, Stmt.calls, List.mem_append] at h1 h2
      have hs := hs h1.1 (fun g hg => h2 g (.inl hg)) m l
      simp only [Stmt.step]
      cases e : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ =>
        rw [e] at hs
        exact fun m' h => ht (hs m₁ rfl) (ht' h1.2 (fun g hg => h2 g (.inr hg)) m₁ l₁ m' h)
      | stop m₁ => rwa [e] at hs
      | none => simp [Out.mem]
    | ite c s t hs ht' =>
      simp only [Stmt.allStores, Bool.and_eq_true, Stmt.calls, List.mem_append] at h1 h2
      simp only [Stmt.step]
      split
      · exact hs h1.1 (fun g hg => h2 g (.inl hg)) m l
      · exact ht' h1.2 (fun g hg => h2 g (.inr hg)) m l
    | loop c s hs =>
      have hs := hs h1 h2 m l
      simp only [Stmt.step]
      split
      · cases e : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ => rw [e] at hs; exact fun m' h => ht (hs m₁ rfl) (ih (.loop c s) h1 h2 m₁ l₁ m' h)
        | stop m₁ => rwa [e] at hs
        | none => simp [Out.mem]
      · rintro _ ⟨⟩; exact hr m
    | call x f as =>
      have := hc f (h2 f (by simp [Stmt.calls])) n m (args (as.map (·.eval m l)))
      simp only [Stmt.step]
      cases e : (P f).exec P n m (args (as.map (·.eval m l))) with
      | go m₁ l₁ => rw [e] at this; exact this
      | stop m₁ => rwa [e] at this
      | none => simp [Out.mem]

def laterStore : Col → Exp → Bool
  | .na, _ => true
  | .gl, .lit k => k < 2 ^ 32 && k != 35 && (claimGls.contains k || !sharedGl.contains k)
  | c, i => safeStore c i

theorem later_store {c : Col} {i : Exp} (e : Exp) (m : Mem) (l : Loc) (h : laterStore c i = true) :
    SharedBut m (wr m c (i.eval m l) (e.eval m l)) ∧ rd (wr m c (i.eval m l) (e.eval m l)) .gl 35 = rd m .gl 35 := by
  unfold laterStore at h
  split at h
  · exact ⟨⟨fun c _ hn _ i => rd_wr_col hn .., fun i _ => rd_wr_col (by decide) .., fun i _ _ => rd_wr_col (by decide) ..,
      fun c hc i _ => rd_wr_col (by rcases hc with rfl | rfl <;> decide) .., fun i _ => rd_wr_col (by decide) ..⟩, rd_wr_col (by decide) ..⟩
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
      levels := fun i _ => rd_wr_col (by decide) .. }, rd_wr_ne _ _ _ (by omega)⟩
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
