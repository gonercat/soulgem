import Soulgem.Image.Steps

namespace Soulgem.C

open X86 X86.Ops
open R (Mem Loc Col rd)

structure Part (o : Nat) (s : Bytes) (l : List ReadEv) : Prop where
  agree : ∀ r ∈ l, ∀ i x, r.at i = some x → o ≤ i ∧ s[i - o]? = some x
  cover : ∀ i < s.length, ∃ r ∈ l, (r.at (o + i)).isSome
  open' : ∀ r ∈ l, r.isEnd = false

theorem Part.nil {o : Nat} : Part o [] [] := ⟨nofun, nofun, nofun⟩

theorem Part.app {o w : Nat} {s got : Bytes} {l : List ReadEv} (h : Part o s l) (hg : got ≠ []) :
    Part o (s ++ got) (l ++ [⟨o + s.length, w, got⟩]) := by
  constructor
  · intro r hr i x hx
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h1, h2⟩ := h.agree r hr i x hx
      exact ⟨h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2⟩
    · obtain rfl := List.mem_singleton.mp hr
      simp only [ReadEv.at] at hx
      split at hx
      · next hi => exact ⟨by omega, by rw [List.getElem?_append_right (by omega), Nat.sub_sub]; exact hx⟩
      · cases hx
  · intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i < s.length
    · obtain ⟨r, hr, h2⟩ := h.cover i h1
      exact ⟨r, List.mem_append_left _ hr, h2⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
      simp only [ReadEv.at]
      rw [ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.open' r hr
    · obtain rfl := List.mem_singleton.mp hr
      cases got with
      | nil => exact absurd rfl hg
      | cons a l => simp [ReadEv.isEnd]

theorem Part.join {o : Nat} {s t : Bytes} {l l' : List ReadEv} (h : Part o s l) (h' : Part (o + s.length) t l') : Part o (s ++ t) (l ++ l') := by
  constructor
  · intro r hr i x hx
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h1, h2⟩ := h.agree r hr i x hx
      exact ⟨h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2⟩
    · obtain ⟨h1, h2⟩ := h'.agree r hr i x hx
      exact ⟨by omega, by rw [List.getElem?_append_right (by omega), Nat.sub_sub]; exact h2⟩
  · intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i < s.length
    · obtain ⟨r, hr, h2⟩ := h.cover i h1; exact ⟨r, List.mem_append_left _ hr, h2⟩
    · obtain ⟨r, hr, h2⟩ := h'.cover (i - s.length) (by omega)
      exact ⟨r, List.mem_append_right _ hr, by rwa [show o + i = o + s.length + (i - s.length) by omega]⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (h.open' r) (h'.open' r)

structure Text (m : Mem) (s : Bytes) (m' : Mem) : Prop where
  other : ∀ c, c ≠ .tx → m' c = m c
  text : ∀ i < s.length, m' .tx i = (s[i]?.getD 0).toNat

theorem Text.nil {m : Mem} : Text m [] m := ⟨fun _ _ => rfl, nofun⟩

theorem Text.fill {m m' : Mem} {s got rest : Bytes} (h : Text m s m') : Text m (s ++ got) (fill m' s.length (got ++ rest)) := by
  constructor
  · intro c hc; funext i; rw [fill_other hc]; exact congrFun (h.other c hc) i
  · intro i hi
    rw [List.length_append] at hi
    simp only [C.fill, List.length_append]
    by_cases h1 : i < s.length
    · rw [ite_eq_right (by omega), h.text i h1, List.getElem?_append_left h1]
    · have e1 : (got ++ rest)[i - s.length]? = got[i - s.length]? := List.getElem?_append_left (by omega)
      have e2 : (s ++ got)[i]? = got[i - s.length]? := List.getElem?_append_right (by omega)
      rw [ite_eq_left ⟨trivial, by omega, by omega⟩, e1, e2]

/-- `pread64(0, text + r15, r13 - r15, r12 + r15)` until `r15 = r13`; goes to `done`. `b` is the place of the first instruction. -/
def pullItems (stop text b done : Nat) : List Item :=
  [some (.mov .W32 .r15 (.i 0)),
   some (.cmp .W64 (.r .r15) (.r .r13)), some (.jcc .e done),
   some (.big .rsi text), some (.bin .add .rsi (.r .r15)), some (.mov .W64 .rdx (.r .r13)), some (.bin .sub .rdx (.r .r15)),
   some (.mov .W64 .r10 (.r .r12)), some (.bin .add .r10 (.r .r15)), some (.mov .W32 .rdi (.i 0)), some (.mov .W32 .rax (.i 17)), none,
   some (.cmp .W64 (.r .rax) (.i 1)), some (.jcc .b stop), some (.cmp .W64 (.r .rax) (.r .rdx)), some (.jcc .a stop),
   some (.bin .add .r15 (.r .rax)), some (.jmp (b + 1))]

variable {M : Im} {E : Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m : Mem} {s : MachineData} {A : DataMem → Prop}

theorem reg_val (s : MachineData) (r : Reg64) : Opd.val .W64 s (V s r) (.r r) := Nat.mod_eq_of_lt (s.regs.get64 r).isLt

theorem reg_nat (s : MachineData) (r : Reg64) : BitVec.ofNat 64 (V s r) = s.regs.get64 r := by
  show BitVec.ofNat 64 (s.regs.get64 r).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem V_nat {s : MachineData} {d r : Reg64} {v : Nat} {st : StatusFlags} : V (put s d (.ofNat 64 v) st) r = if r = d then v % 2 ^ 64 else V s r := by
  rw [V_put, BitVec.toNat_ofNat]

theorem V_add {s : MachineData} {d r : Reg64} {v : Nat} {st : StatusFlags} :
    V (put s d (Bin.f .add (s.regs.get64 d) (.ofNat 64 v)) st) r = if r = d then (V s d + v) % 2 ^ 64 else V s r := by
  rw [V_put]; congr 1
  show (s.regs.get64 d + .ofNat 64 v).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]; rfl

theorem V_sub {s : MachineData} {d r : Reg64} {v : Nat} {st : StatusFlags} :
    V (put s d (Bin.f .sub (s.regs.get64 d) (.ofNat 64 v)) st) r = if r = d then (2 ^ 64 - v % 2 ^ 64 + V s d) % 2 ^ 64 else V s r := by
  rw [V_put]; congr 1

theorem V_flags {s : MachineData} {r : Reg64} {st : StatusFlags} : V { s with status := st } r = V s r := rfl

def Calm (r : Reg64) : Prop := r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .r11 ∧ r ≠ .r15 ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .r10 ∧ r ≠ .rdi

theorem pull_loop (hM : M.Ok) (h1 : M.L.step .tx = 1) (hA : M.Clear A) {b done o w : Nat} (hc : M.Items b (pullItems M.quit (M.L.pl .tx 0) b done))
    (hw : w ≤ 2 ^ 32) (ho : o + w < 2 ^ 64) (quit : ∀ rs x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩)
    (k : ∀ n' ≤ n, ∀ rs' l t m' s', rs' = rs ++ l → t.length = w → Part o t l → Text m t m' → Stand M A m' s' → V s' .r12 = o → V s' .r13 = w → (∀ r, Calm r → V s' r = V s r) →
      (M.X E gs rs' out (quit _ _ (.inl rfl))).Sf n' done s') :
    ∀ (n' : Nat), n' ≤ n → ∀ (rs' l : List ReadEv) (t : Bytes) (m' : Mem) (s' : MachineData), rs' = rs ++ l → t.length ≤ w → Part o t l → Text m t m' → Stand M A m' s' →
      V s' .r12 = o → V s' .r13 = w → V s' .r15 = t.length → (∀ r, Calm r → V s' r = V s r) → (M.X E gs rs' out (quit _ _ (.inl rfl))).Sf n' (b + 1) s' := by
  intro n'
  induction n' with
  | zero => intros; trivial
  | succ n' ih =>
  intro hn rs' l t m' s' hl ht hp hx hs r12 r13 r15 hr
  have hh := hM.high
  have htx := hM.L.bound .tx 0 (by decide)
  refine Ctx.Sf.mono (n := n' + 2) ?_ (by omega)
  refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .r15) nofun (reg_val _ .r13) (s'.regs.get64 .r15).isLt (s'.regs.get64 .r13).isLt fun st hz _ => ?_
  refine s_jcc (hc.to 2 rfl) (fun hj => ?_) fun hj => ?_
  · have hj : st.zf = true := hj
    rw [hz, r15, r13] at hj
    exact (k n' (by omega) rs' l t m' _ hl (by simpa using hj) hp hx hs.flags r12 r13 hr)
  have hlt : t.length < w := by
    have hj : st.zf = false := hj
    rw [hz, r15, r13] at hj
    have : t.length ≠ w := by simpa using hj
    omega
  refine Ctx.Sf.mono (n := n' + 1 + 5 + 8) ?_ (by omega)
  refine s_big (hc.to 3 rfl) fun st3 => ?_
  refine s_bin (hc.to 4 rfl) (reg_val _ .r15) fun st4 => ?_
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .r13) (fun st5 => ?_) (BitVec.isLt _)
  refine s_bin (hc.to 6 rfl) (reg_val _ .r15) fun st6 => ?_
  refine s_mov (.inr rfl) (hc.to 7 rfl) (reg_val _ .r12) (fun st7 => ?_) (BitVec.isLt _)
  refine s_bin (hc.to 8 rfl) (reg_val _ .r15) fun st8 => ?_
  refine s_mov (.inl rfl) (hc.to 9 rfl) (v := 0) ⟨by decide, rfl⟩ (fun st9 => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 10 rfl) (v := 17) ⟨by decide, rfl⟩ (fun st10 => ?_) (by decide)
  generalize hs1 : put _ Reg64.rax _ st10 = s1
  have f1 : ∀ r, Calm r → V s1 r = V s' r := by
    rintro r ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    rw [← hs1]; simp only [V_put, a1, a5, a6, a7, a8, ↓reduceIte]; rfl
  have m1 : s1.dmem = s'.dmem := by rw [← hs1]; rfl
  have g15 : V s1 .r15 = t.length := by rw [← hs1]; simp only [V_put, reduceCtorEq, ↓reduceIte]; exact r15
  have a1 : V s1 .rax = 17 := by rw [← hs1]; simp only [V_put, ↓reduceIte]; exact ofNat_nat (by decide)
  have a2 : V s1 .rdi = 0 := by rw [← hs1]; simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  have a3 : V s1 .r10 = o + t.length := by
    rw [← hs1]; simp only [V_nat, V_add, V_sub, V_flags, reduceCtorEq, ↓reduceIte, r12, r13, r15]
    omega
  have a4 : V s1 .rdx = w - t.length := by
    rw [← hs1]; simp only [V_nat, V_add, V_sub, V_flags, reduceCtorEq, ↓reduceIte, r12, r13, r15]
    omega
  have e0 : M.L.pl .tx t.length = M.L.pl .tx 0 + t.length := by simp only [Lay.pl, h1]; omega
  have a5 : V s1 .rsi = M.L.pl .tx t.length := by
    rw [← hs1]; simp only [V_nat, V_add, V_sub, V_flags, reduceCtorEq, ↓reduceIte, r12, r13, r15]
    rw [e0]; omega
  clear hs1
  have c12 : Calm .r12 := by unfold Calm; decide
  have c13 : Calm .r13 := by unfold Calm; decide
  have csp : Calm .rsp := by unfold Calm; decide
  have st1 : Stand M A m' s1 := ⟨(f1 _ csp).trans hs.sp, m1 ▸ hs.mem, m1 ▸ hs.kn, m1 ▸ hs.far⟩
  refine read_ok (i := b + 11) (p := t.length) (w := w - t.length) (o := o + t.length) (m := m') hM h1 st1.mem (fun k it hk => ?_) quit (by omega) a1 a2 a3 a4 a5
    (fun got rest s2 hlen hm2 hb2 r2 hreg => ?_) (fun bs s2 hlen hm2 hb2 r2 hreg => ?_)
  · cases k with
    | zero => exact hc 11 it hk
    | succ k => cases hk
  · refine s_cmp (.inr rfl) (hc.to 12 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (s2.regs.get64 .rax).isLt (by decide) fun st12 _ hcf => ?_
    refine s_jcc (hc.to 13 rfl) (fun _ => quit_ok (quit _) hM.quit _ _) fun hj => ?_
    have hj : st12.cf = false := hj
    rw [hcf, r2] at hj
    have hne : got ≠ [] := by rintro rfl; simp at hj
    refine s_cmp (.inr rfl) (hc.to 14 rfl) (reg_val _ .rax) nofun (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st14 _ _ => ?_
    refine s_jcc (hc.to 15 rfl) (fun _ => quit_ok (quit _) hM.quit _ _) fun _ => ?_
    refine s_bin (hc.to 16 rfl) (reg_val _ .rax) fun st16 => ?_
    refine s_jmp (hc.to 17 rfl) ?_
    have k15 : V s2 .r15 = t.length := (hreg .r15 nofun nofun nofun).trans g15
    have hk : ∀ r, Calm r → V s2 r = V s' r := fun r c => (hreg r c.1 c.2.1 c.2.2.1).trans (f1 r c)
    exact ih (by omega) _ (l ++ [⟨o + t.length, w - t.length, got⟩]) (t ++ got) _ (put { s2 with status := st14 } .r15 (Bin.f .add (s2.regs.get64 .r15) (.ofNat 64 (V s2 .rax))) st16) (by rw [hl, List.append_assoc]) (by rw [List.length_append]; omega) (hp.app hne) (hx.fill (rest := rest))
      ((st1.beside hM hA hm2 hb2 (hreg .rsp nofun nofun nofun)).put (by decide))
      (by rw [V_put, ite_eq_right (by decide)]; exact (hk _ c12).trans r12) (by rw [V_put, ite_eq_right (by decide)]; exact (hk _ c13).trans r13)
      (by simp only [V_add, V_flags, ↓reduceIte, k15, r2, List.length_append]; omega) (fun r c => by rw [V_put, ite_eq_right c.2.2.2.1]; exact (hk r c).trans (hr r c))
  · refine s_cmp (.inr rfl) (hc.to 12 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (s2.regs.get64 .rax).isLt (by decide) fun st12 _ _ => ?_
    refine s_jcc (hc.to 13 rfl) (fun _ => quit_ok (quit _) hM.quit _ _) fun _ => ?_
    have k4 : V s2 .rdx = w - t.length := (hreg .rdx nofun nofun nofun).trans a4
    refine s_cmp (.inr rfl) (hc.to 14 rfl) (reg_val _ .rax) nofun (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st14 hz hcf => ?_
    refine s_jcc (hc.to 15 rfl) (fun _ => quit_ok (quit _) hM.quit _ _) fun hj => ?_
    exfalso
    have hz : st14.zf = decide (V s2 .rax = V s2 .rdx) := hz
    have hcf : st14.cf = decide (V s2 .rax < V s2 .rdx) := hcf
    have hj : (!st14.cf && !st14.zf) = false := hj
    rw [hz, hcf] at hj
    simp at hj
    omega

theorem pull_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hA : M.Clear A) (hs : Stand M A m s) {b done o w : Nat} (hc : M.Items b (pullItems M.quit (M.L.pl .tx 0) b done))
    (hw : w ≤ 2 ^ 32) (ho : o + w < 2 ^ 64) (r12 : V s .r12 = o) (r13 : V s .r13 = w) (quit : ∀ rs x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩)
    (k : ∀ n' ≤ n, ∀ rs' l t m' s', rs' = rs ++ l → t.length = w → Part o t l → Text m t m' → Stand M A m' s' → V s' .r12 = o → V s' .r13 = w → (∀ r, Calm r → V s' r = V s r) →
      (M.X E gs rs' out (quit _ _ (.inl rfl))).Sf n' done s') : (M.X E gs rs out d).Sf n b s := by
  refine Ctx.Sf.mono (n := n + 1) ?_ (by omega)
  refine s_mov (.inl rfl) (hc.to 0 rfl) (v := 0) ⟨by decide, rfl⟩ (fun st => ?_) (by decide)
  refine pull_loop (s := s) hM h1 hA hc hw ho quit k n (Nat.le_refl n) rs [] [] m _ (List.append_nil rs).symm (Nat.zero_le w) .nil .nil (hs.put (by decide)) ?_ ?_ ?_ fun r c => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact r12
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact r13
  · simp only [V_nat, ↓reduceIte]; rfl
  · rw [V_nat, ite_eq_right c.2.2.2.1]

end Soulgem.C
