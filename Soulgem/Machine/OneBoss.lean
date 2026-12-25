import Soulgem.Machine.OneCrew

/-! `Soulgem/Machine/Wp.lean`'s rules for the first process between crew calls, if it reads and prints nothing. -/

set_option autoImplicit false

namespace Soulgem.X86.One

variable {img : Bytes} {e : Elf} {S : Int64 → Prop} {R : Run → Prop} {D : Nat → List ReadEv → Prop}

theorem inner_of {n : Nat} {l : List ReadEv} {H : Proc → Prop} {q : Proc} (hH : ∀ q, H q → q.reads = l ∧ q.reported = []) (h1 : q.reads = l) (h2 : q.reported = [])
    (hs : ∀ c, Step img e q c → c.All (Still l H).run (Safe img e S (Still l H) (n + 1))) (hf : fetch img e q.pc = some .syscall) : Inner q := by
  have still : ∀ q', Step img e q (.live q') → q'.reads = l ∧ q'.reported = [] := fun q' h => by
    rcases hs _ h with h | ⟨_, h, _⟩
    · exact hH _ h
    · exact ⟨h.1, h.2.1⟩
  have hn : ¬ Answers e q .wild := fun h => hs _ (.call hf h)
  have go : ∀ c, Answers e q c → Step img e q c := fun c h => .call hf h
  unfold Inner
  unfold Answers at hn go
  dsimp only at hn go
  split at hn
  · next hx =>
    exfalso
    simp only [hx] at go
    by_cases hc : q.data.regs.rdi = 1 ∧ 0 < q.data.regs.rdx.toNat ∧ X86.Known q.data.dmem q.data.regs.rsi.toBitVec q.data.regs.rdx.toNat
    · obtain ⟨bs, l1, l2, _⟩ := bytes_known hc.2.2
      obtain ⟨q', hq'⟩ := Resumes.exists { q with reported := q.reported ++ bs } (.ofNat 64 q.data.regs.rdx.toNat) q.data.dmem
      have := (still q' (go _ (by
        unfold Write; dsimp only; rw [ite_eq_left hc]
        exact ⟨_, q', rfl, .inl ⟨_, bs, Nat.le_refl _, l1, rfl, hq'⟩⟩))).2
      obtain ⟨_, _, _, _, rfl⟩ := hq'
      have := congrArg List.length this
      have hp := hc.2.1
      simp only [h2, List.nil_append, List.length_nil, l2] at this
      omega
    · exact hn (by unfold Write; dsimp only; rw [ite_eq_right hc])
  · next hx => exact .inl hx
  · next hx =>
    exfalso
    simp only [hx] at go
    by_cases hc : q.data.regs.rdi = 0 ∧ Writable e q.data.dmem q.data.regs.rsi.toBitVec q.data.regs.rdx.toNat
    · obtain ⟨q', hq'⟩ := Resumes.exists { q with reads := q.reads ++ [⟨q.data.regs.r10.toNat, q.data.regs.rdx.toNat, []⟩] } (.ofNat 64 0)
        (q.data.dmem.storeBytes q.data.regs.rsi.toBitVec ([] ++ []))
      have := (still q' (go _ (by
        unfold Pread; dsimp only; rw [ite_eq_left hc]
        exact ⟨[], [], _, q', Nat.zero_le _, rfl, .inl ⟨rfl, hq'⟩⟩))).1
      obtain ⟨_, _, _, _, rfl⟩ := hq'
      rw [← h1] at this
      simp at this
    · exact hn (by unfold Pread; dsimp only; rw [ite_eq_right hc])
  · next hx => exact .inr hx
  · exact absurd rfl hn

theorem Boss.of_safe {n kids : Nat} {g : Heard} {l : List ReadEv} {H : Proc → Prop} {q : Proc} (hH : ∀ q, H q → q.reads = l ∧ q.reported = [])
    (h1 : q.reads = l) (h2 : q.reported = []) (hs : Safe img e S (Still l H) (n + 1) q) (h : ∀ m ≤ n, ∀ q, H q → Boss img e S R D m kids g q) :
    Boss img e S R D n kids g q := by
  induction n generalizing q with
  | zero => exact .zero
  | succ n ih =>
    rcases hs with hs | ⟨hS, _, hs⟩
    · exact h _ (Nat.le_refl _) q hs
    · have hi := inner_of hH h1 h2 hs
      refine .op hi hS (fun h => hs _ h) (fun x hx => (hs _ hx).2.2) fun q' hq => ?_
      obtain ⟨b1, b2⟩ := inner_keeps hi hq
      exact ih (b1.trans h1) (b2.1.trans h2) (hs _ hq) fun m hm => h m (by omega)

end Soulgem.X86.One
