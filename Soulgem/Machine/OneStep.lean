import Soulgem.Machine.OneLinux
import Soulgem.Machine.CpuSteps
import Soulgem.Machine.Wp

/-! A step of one `Soulgem/Machine/OneLinux.lean` process over Kraken's state is a step of `Soulgem/Machine/Linux.lean`. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After)

open scoped Classical in
noncomputable def bare (g : List Range) : List Range := g.filter (· ≠ torn)

section
open scoped Classical
theorem bare_has {g : List Range} {a : Addr} : (∃ r ∈ bare g, r.Has a) ↔ ∃ r ∈ g, r.Has a :=
  ⟨fun ⟨r, h1, h2⟩ => ⟨r, (List.mem_filter.1 h1).1, h2⟩, fun ⟨r, h1, h2⟩ => ⟨r, List.mem_filter.2 ⟨h1, decide_eq_true fun h => torn_has a (h ▸ h2)⟩, h2⟩⟩

theorem bare_torn (g : List Range) : bare (torn :: g) = bare g := by simp [bare]

theorem bare_guard {a : Addr} {n : Nat} (hn : 0 < n) (g : List Range) : bare (⟨a, n⟩ :: g) = ⟨a, n⟩ :: bare g := by
  have hn : (⟨a, n⟩ : Range) ≠ torn := fun h => absurd (congrArg Range.len h) (Nat.ne_of_gt hn)
  simp [bare, hn]

end

structure As (p : Cpu.Proc) (q : Proc) : Prop where
  cpu : p.cpu = own ⟨q.data, q.pc⟩
  guards : p.guards = bare q.guards

/-- Only the first process may mark a failed `write`. -/
def Same (k : Cpu.Kernel) (i : Nat) (p : Cpu.Proc) (q : Proc) (a : Cpu.After) : State → Prop
  | .live q' => ∃ p' new out f, a = .on p' { k with reads := k.reads ++ new, reported := k.reported ++ out, failed := f } ∧ As p' q' ∧ p'.ended = p.ended ∧
      q'.reads = q.reads ++ new ∧ q'.reported = q.reported ++ out ∧ (f = k.failed ∨ i = 0 ∧ torn ∈ q'.guards) ∧ (torn ∈ q.guards → torn ∈ q'.guards)
  | .ended x => x.reads = q.reads ∧ ((a = .stop x.exit k ∧ x.reported = q.reported) ∨ (i = 0 ∧ x.exit = .code 0 ∧ a = .stop x.exit { k with reported := x.reported }))
  | .wild => True

section
variable {img : Bytes} {e : Elf} {k : Cpu.Kernel} {i : Nat} {p : Cpu.Proc} {q : Proc} {a : Cpu.After}

theorem same_kernel : ({ k with reads := k.reads ++ [], reported := k.reported ++ [], failed := k.failed } : Cpu.Kernel) = k := by simp

theorem Same.quiet {s : MachineState} {g : List Range} (hp : p.guards = bare g) (hq : q.guards = g) :
    Same k i p q (.on { p with cpu := own s } k) (.live { q with data := s.data, pc := s.pc }) :=
  ⟨_, [], [], _, congrArg _ same_kernel.symm, ⟨rfl, hq ▸ hp⟩, rfl, (List.append_nil _).symm, (List.append_nil _).symm, .inl rfl, id⟩

theorem instr_step (hq : As p q) (hf : fetch img e q.pc ≠ some .syscall) (h : Cpu.Acts img e k i p a) :
    ∃ c, Step img e q c ∧ Same k i p q a c := by
  obtain ⟨data, pc, g, rs, o⟩ := q
  obtain ⟨hc, hg⟩ := hq
  dsimp only at hc hg hf
  have lost : fetch img e pc = none → ∃ c, Step img e ⟨data, pc, g, rs, o⟩ c ∧ Same k i p ⟨data, pc, g, rs, o⟩ a c := fun h => ⟨_, .lost h, trivial⟩
  have fits : ∀ {W}, Cpu.Allows e p W → Fits e g W := fun hW w x => (hW w x).trans (or_congr_left (by rw [hg]; exact bare_has))
  cases h with
  | lost h => rw [hc] at h; exact lost (by rw [fetch_eq (s := ⟨data, pc⟩), h])
  | call h => rw [hc] at h; exact absurd ((fetch_syscall ⟨data, pc⟩).2 h) hf
  | @next x n W s' h hW hx =>
    rw [hc] at h hx
    cases hb : back x n with
    | none => exact lost (by rw [fetch_eq (s := ⟨data, pc⟩), h]; simp only [hb]; rfl)
    | some d =>
      have hf : fetch img e pc = some (.op d) := by rw [fetch_eq (s := ⟨data, pc⟩), h]; simp only [hb]; rfl
      have k1 := back_ok (fits hW) hb data pc
      unfold Follows at k1
      rw [show Cpu.Instr.run x W (abs data (pc + .ofNat n).toBitVec) = some ((), s') from hx] at k1
      obtain ⟨m', pc', rfl, hm⟩ := k1
      exact ⟨_, .next hf hm, Same.quiet (s := ⟨m', pc'⟩) hg rfl⟩
  | @fault x n W h hW hx =>
    rw [hc] at h hx
    cases hb : back x n with
    | none => exact lost (by rw [fetch_eq (s := ⟨data, pc⟩), h]; simp only [hb]; rfl)
    | some d =>
      have hf : fetch img e pc = some (.op d) := by rw [fetch_eq (s := ⟨data, pc⟩), h]; simp only [hb]; rfl
      have k1 := back_ok (fits hW) hb data pc
      unfold Follows at k1
      rw [show Cpu.Instr.run x W (abs data (pc + .ofNat n).toBitVec) = none from hx] at k1
      exact ⟨_, .fault hf k1, rfl, .inl ⟨rfl, rfl⟩⟩

def Own (k : Cpu.Kernel) (n : Nat) : Prop := (n = 1 ∨ n = 9 ∨ n = 17 ∨ n = 231) ∧ (n = 1 → (k.ends 1).isNone) ∧ (n = 17 → (k.ends 0).isNone)

open scoped Classical in
theorem call_step (hq : As p q) (hf : fetch img e q.pc = some .syscall) (ho : Own k q.data.regs.rax.toNat) (h1 : q.data.regs.rax.toNat = 1 → q.data.regs.rdi = 1)
    (ht : i = 0 → k.failed = true → torn ∈ q.guards) (h : Cpu.Acts img e k i p a) :
    ∃ c, Step img e q c ∧ (Same k i p q a c ∨ i ≠ 0 ∧ ∃ q', c = .live q' ∧ q'.reported ≠ []) := by
  obtain ⟨data, pc, g, rs, o⟩ := q
  obtain ⟨hc, hg⟩ := hq
  dsimp only at hc hg hf ho h1 ht
  have hf' := (fetch_syscall (img := img) (e := e) ⟨data, pc⟩).1 hf
  have wild : ∀ {P : State → Prop}, Answers e ⟨data, pc, g, rs, o⟩ .wild → ∃ c, Step img e ⟨data, pc, g, rs, o⟩ c ∧ (Same k i p ⟨data, pc, g, rs, o⟩ a c ∨ P c) :=
    fun h => ⟨_, .call hf h, .inl trivial⟩
  cases h with
  | lost h => rw [hc, hf'] at h; cases h
  | next h => rw [hc, hf'] at h; cases h
  | fault h => rw [hc, hf'] at h; cases h
  | call _ h =>
  unfold Cpu.Calls at h
  dsimp only at h
  rw [hc] at h
  rw [show (own ⟨data, pc⟩).rax.toNat = data.regs.rax.toNat from rfl] at h
  have ans : ∀ {n c}, data.regs.rax.toNat = n → (match n with
      | 1 => Write ⟨data, pc, g, rs, o⟩ c | 9 => Mmap ⟨data, pc, g, rs, o⟩ c | 17 => Pread e ⟨data, pc, g, rs, o⟩ c
      | 231 => c = .ended ⟨rs, o, .code (data.regs.rdi.toNat % 256)⟩ ∨ (torn ∈ g ∧ data.regs.rdi.toNat % 256 = 0 ∧ ∃ out, c = .ended ⟨rs, out, .code 0⟩) ∨ ∃ a p', isError a ∧ c = .live p' ∧ Resumes ⟨data, pc, g, rs, o⟩ p' a data.dmem
      | _ => c = .wild) → Answers e ⟨data, pc, g, rs, o⟩ c := fun hn h => by unfold Answers; dsimp only; split at h <;> simp only [hn] <;> first | exact h | (split <;> first | exact absurd rfl (by assumption) | exact h)
  obtain ⟨hn | hn | hn | hn, o1, o2⟩ := ho <;> simp only [hn] at h o1 o2
  · rw [ite_eq_left (show (own ⟨data, pc⟩).rdi = 1 from congrArg UInt64.toBitVec (h1 hn)), ite_eq_left (o1 trivial)] at h
    unfold Cpu.Write at h
    rw [hc] at h
    dsimp only at h
    split at h
    · next hk =>
      obtain ⟨bs, a', s', hb, hl, hs, ha⟩ := h
      have hw : ∀ {c}, (∃ a p', c = .live p' ∧ ((∃ k bs, k ≤ data.regs.rdx.toNat ∧ data.dmem.loadBytes data.regs.rsi.toBitVec k = some bs ∧ a = .ofNat 64 k ∧
          Resumes ⟨data, pc, g, rs, o ++ bs⟩ p' a data.dmem) ∨ (isError a ∧ Resumes ⟨data, pc, torn :: g, rs, o⟩ p' a data.dmem))) → Answers e ⟨data, pc, g, rs, o⟩ c := fun h => ans hn (by
        show Write _ _
        unfold Write
        dsimp only
        rw [ite_eq_left ⟨h1 hn, hk.2⟩]
        exact h)
      rcases ha with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
      · obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) (m := data.dmem) hs g rs (o ++ bs)
        exact ⟨.live ⟨t'.data, t'.pc, g, rs, o ++ bs⟩, .call hf (hw ⟨a', _, rfl, .inl ⟨bs.length, bs, hl, has_load hk.2.2 hb hl, ha, ht⟩⟩),
          .inl ⟨{ p with cpu := own t' }, [], bs, _, by simp only [List.append_nil], ⟨rfl, hg⟩, rfl, (List.append_nil _).symm, rfl, .inl rfl, id⟩⟩
      · obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) (m := data.dmem) hs (torn :: g) rs o
        exact ⟨.live ⟨t'.data, t'.pc, torn :: g, rs, o⟩, .call hf (hw ⟨a', _, rfl, .inr ⟨ha, ht⟩⟩),
          .inl ⟨{ p with cpu := own t' }, [], [], true, by simp only [List.append_nil], ⟨rfl, hg.trans (bare_torn g).symm⟩, rfl, (List.append_nil _).symm, (List.append_nil _).symm,
            .inr ⟨hk.1, List.mem_cons_self ..⟩, List.mem_cons_of_mem _⟩⟩
    · next hi =>
      by_cases hk : 0 < data.regs.rdx.toNat ∧ Known data.dmem data.regs.rsi.toBitVec data.regs.rdx.toNat
      · obtain ⟨l, l1, l2, l3⟩ := bytes_known hk.2
        obtain ⟨q', hq'⟩ := Resumes.exists ⟨data, pc, g, rs, o ++ l⟩ (.ofNat 64 data.regs.rdx.toNat) data.dmem
        refine ⟨.live q', .call hf (ans hn ?_), .inr ⟨fun h => hi ⟨h, hk⟩, q', rfl, ?_⟩⟩
        · show Write _ _
          unfold Write
          dsimp only
          rw [ite_eq_left ⟨h1 hn, hk⟩]
          exact ⟨_, q', rfl, .inl ⟨_, l, Nat.le_refl _, l1, rfl, hq'⟩⟩
        · obtain ⟨_, _, _, _, rfl⟩ := hq'
          intro h0
          have h0 := congrArg List.length h0
          simp only [List.length_append, List.length_nil, l2] at h0
          omega
      · exact wild (ans hn (by show Write _ _; unfold Write; dsimp only; rw [ite_eq_right fun x => hk x.2]))
  · unfold Cpu.Mmap at h
    rw [hc] at h
    dsimp only at h
    have hp : ((own ⟨data, pc⟩).r10 = 0x124022 ∧ (own ⟨data, pc⟩).r8 = 0xffffffffffffffff ∧ (own ⟨data, pc⟩).r9 = 0 ∧ 0 < (own ⟨data, pc⟩).rsi.toNat ∧ (own ⟨data, pc⟩).rsi.toNat % 4096 = 0 ∧
        (own ⟨data, pc⟩).rdi.toNat + (own ⟨data, pc⟩).rsi.toNat ≤ 2 ^ 47 ∧ ((own ⟨data, pc⟩).rdx = 0 ∨ (own ⟨data, pc⟩).rdx = 3)) = (data.regs.r10 = 0x124022 ∧
        data.regs.r8 = 0xffffffffffffffff ∧ data.regs.r9 = 0 ∧ 0 < data.regs.rsi.toNat ∧ data.regs.rsi.toNat % 4096 = 0 ∧
        data.regs.rdi.toNat + data.regs.rsi.toNat ≤ 2 ^ 47 ∧ (data.regs.rdx = 0 ∨ data.regs.rdx = 3)) := by
      show (data.regs.r10.toBitVec = _ ∧ data.regs.r8.toBitVec = _ ∧ data.regs.r9.toBitVec = _ ∧ _ ∧ _ ∧ _ ∧ (data.regs.rdx.toBitVec = _ ∨ data.regs.rdx.toBitVec = _)) = _
      simp only [word_eq]; rfl
    split at h
    · next hk =>
      have hk' := hp ▸ hk
      have unfolds : ∀ {c}, (∃ a p', c = .live p' ∧ ((isError a ∧ Resumes ⟨data, pc, g, rs, o⟩ p' a data.dmem) ∨ ((∀ i < data.regs.rsi.toNat, data.dmem[a.plus i]? = none) ∧
          if data.regs.rdx = 0 then Resumes ⟨data, pc, ⟨a, data.regs.rsi.toNat⟩ :: g, rs, o⟩ p' a data.dmem
          else Resumes ⟨data, pc, g, rs, o⟩ p' a (data.dmem.storeBytes a (List.replicate data.regs.rsi.toNat 0))))) → Answers e ⟨data, pc, g, rs, o⟩ c := fun h => by
        refine ans hn ?_
        show Mmap _ _
        unfold Mmap
        dsimp only
        rw [ite_eq_left hk']
        exact h
      obtain ⟨a', s', h⟩ := h
      rcases h with ⟨h2, hs, rfl⟩ | ⟨h2, h⟩
      · obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) (m := data.dmem) hs g rs o
        exact ⟨_, .call hf (unfolds ⟨a', _, rfl, .inl ⟨h2, ht⟩⟩), .inl (Same.quiet hg rfl)⟩
      · split at h
        · next h0 =>
          obtain ⟨hs, rfl⟩ := h
          obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) (m := data.dmem) hs (⟨a', data.regs.rsi.toNat⟩ :: g) rs o
          exact ⟨.live ⟨t'.data, t'.pc, ⟨a', data.regs.rsi.toNat⟩ :: g, rs, o⟩, .call hf (unfolds ⟨a', _, rfl, .inr ⟨h2, by rw [ite_eq_left (show data.regs.rdx = 0 from UInt64.toBitVec_inj.1 h0)]; exact ht⟩⟩),
            .inl ⟨_, [], [], _, congrArg _ same_kernel.symm, ⟨rfl, (congrArg (_ :: ·) hg).trans (bare_guard hk.2.2.2.1 g).symm⟩, rfl, (List.append_nil _).symm, (List.append_nil _).symm, .inl rfl, List.mem_cons_of_mem _⟩⟩
        · next h0 =>
          obtain ⟨hs, rfl⟩ := h
          obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) (hs.trans_mem (fill_eq _ _ _ (by
            rw [List.length_replicate]; exact Nat.le_of_lt (own ⟨data, pc⟩).rsi.isLt))) g rs o
          exact ⟨_, .call hf (unfolds ⟨a', _, rfl, .inr ⟨h2, by rw [ite_eq_right (show ¬ data.regs.rdx = 0 from fun x => h0 (congrArg UInt64.toBitVec x))]; exact ht⟩⟩),
            .inl (Same.quiet hg rfl)⟩
    · next hk => exact wild (ans hn (by show Mmap _ _; unfold Mmap; dsimp only; rw [ite_eq_right (hp ▸ hk)]))
  · rw [ite_eq_left (o2 trivial)] at h
    unfold Cpu.ReadInput at h
    rw [hc] at h
    dsimp only at h
    split at h
    · next hk =>
      obtain ⟨got, rest, a', s', hl, hs, h⟩ := h
      have hs := hs.trans_mem (fill_eq _ _ _ (fits_64 hl))
      have unfolds : ∀ {c}, (∃ got rest a p', got.length + rest.length ≤ data.regs.rdx.toNat ∧ c = .live p' ∧
          ((a = .ofNat 64 got.length ∧ Resumes ⟨data, pc, g, rs ++ [⟨data.regs.r10.toNat, data.regs.rdx.toNat, got⟩], o⟩ p' a (data.dmem.storeBytes data.regs.rsi.toBitVec (got ++ rest)))
            ∨ (isError a ∧ Resumes ⟨data, pc, g, rs, o⟩ p' a (data.dmem.storeBytes data.regs.rsi.toBitVec (got ++ rest))))) → Answers e ⟨data, pc, g, rs, o⟩ c := fun h => by
        refine ans hn ?_
        show Pread _ _ _
        unfold Pread
        dsimp only
        rw [ite_eq_left ⟨UInt64.toBitVec_inj.1 hk.1, hk.2⟩]
        exact h
      rcases h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
      · obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) hs g (rs ++ [⟨data.regs.r10.toNat, data.regs.rdx.toNat, got⟩]) o
        exact ⟨.live ⟨t'.data, t'.pc, g, rs ++ [⟨data.regs.r10.toNat, data.regs.rdx.toNat, got⟩], o⟩, .call hf (unfolds ⟨got, rest, a', _, hl, rfl, .inl ⟨ha, ht⟩⟩),
          .inl ⟨{ p with cpu := own t' }, [⟨data.regs.r10.toNat, data.regs.rdx.toNat, got⟩], [], _, by rw [List.append_nil]; rfl, ⟨rfl, hg⟩, rfl, rfl, (List.append_nil _).symm, .inl rfl, id⟩⟩
      · obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) hs g rs o
        exact ⟨_, .call hf (unfolds ⟨got, rest, a', _, hl, rfl, .inr ⟨ha, ht⟩⟩), .inl (Same.quiet hg rfl)⟩
    · next hk => exact wild (ans hn (by show Pread _ _ _; unfold Pread; dsimp only; rw [ite_eq_right fun x => hk ⟨congrArg UInt64.toBitVec x.1, x.2⟩]))
  · unfold Cpu.Leave at h
    rw [hc] at h
    rcases h with rfl | ⟨h0, h2, h3, out, rfl⟩ | ⟨a', s', h2, hs, rfl⟩
    · exact ⟨_, .call hf (ans hn (.inl rfl)), .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨_, .call hf (ans hn (.inr (.inl ⟨ht h0 h2, Exit.code.inj h3, out, rfl⟩))), .inl ⟨rfl, .inr ⟨h0, rfl, by rw [h3]⟩⟩⟩
    · obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨data, pc⟩) (m := data.dmem) hs g rs o
      exact ⟨_, .call hf (ans hn (.inr (.inr ⟨a', _, h2, rfl, ht⟩))), .inl (Same.quiet hg rfl)⟩

theorem plain_step (hq : As p q) (h0 : (k.ends 0).isNone) (h1 : (k.ends 1).isNone) (hw : ¬ Step img e q .wild) (ht : i = 0 → k.failed = true → torn ∈ q.guards)
    (h : Cpu.Acts img e k i p a) :
    ∃ c, Step img e q c ∧ (Same k i p q a c ∨ i ≠ 0 ∧ ∃ q', c = .live q' ∧ q'.reported ≠ []) := by
  by_cases hf : fetch img e q.pc = some .syscall
  · have hn : ¬ Answers e q .wild := fun h => hw (.call hf h)
    unfold Answers at hn
    dsimp only at hn
    have ho : (q.data.regs.rax.toNat = 1 ∧ q.data.regs.rdi = 1) ∨ q.data.regs.rax.toNat = 9 ∨ q.data.regs.rax.toNat = 17 ∨ q.data.regs.rax.toNat = 231 := by
      split at hn
      · next hx =>
        refine .inl ⟨hx, Classical.byContradiction fun hd => hn ?_⟩
        unfold Write; dsimp only; rw [ite_eq_right fun x => hd x.1]
      · next hx => exact .inr (.inl hx)
      · next hx => exact .inr (.inr (.inl hx))
      · next hx => exact .inr (.inr (.inr hx))
      · exact absurd rfl hn
    exact call_step hq hf ⟨by omega, fun _ => h1, fun _ => h0⟩ (fun hx => ho.elim (·.2) fun x => by omega) ht h
  · obtain ⟨c, h1, h2⟩ := instr_step hq hf h
    exact ⟨c, h1, .inl h2⟩

end
end Soulgem.X86.One
