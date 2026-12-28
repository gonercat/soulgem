import Soulgem.Image.Part
import Soulgem.Machine.OneCrew

/-! A worker process does the runs of its group and reports with one byte. -/

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA area_nat)

/-- The process that no other one waits for. -/
def SELF : Nat := 255
/-- The byte of a worker that found a fault. -/
def GAVE : Nat := 254

structure ShellAt where
  span : SpanAt
  runs : FnI
  kid : Nat
  head : Nat
  after : Nat
  one : Nat
  two : Nat
  no : Nat

def ShellAt.kidItems (S : ShellAt) : List Item :=
  [some (.mov 64 .rax (.r .r12)), some (.bin .sub .r12 (pageAt 40)), some (.mov 64 .r15 (.r .r12)), some (.bin .add .r15 (.i 1)), some (.jmp S.head)]

def ShellAt.headItems (S : ShellAt) : List Item :=
  [some (.st 64 (pageAt 32) (.r .rax)), some (.mov 64 .rdi (.r .r12)), some (.call S.runs.entry), some (.big .rbx (2 ^ 46)), some (.st 64 (pageAt 16) (.r .rax)),
   some (.mov 64 .rdi (.r .r15)), some (.call S.runs.entry), some (.big .rbx (2 ^ 46)), some (.st 64 (pageAt 24) (.r .rax))]

/-- The search gives 1 for a fault and another number for want of room. -/
def ShellAt.noItems (S : ShellAt) : List Item :=
  [some (.mov 64 .rdi (.r .rax)), some (.big .rbx (2 ^ 46)), some (.mov 64 .rax (pageAt 32)), some (.cmp 64 (.r .rdi) (.i 1)), some (.jcc .ne (S.no + 9)),
   some (.cmp 64 (.r .rax) (.i SELF)), some (.jcc .e S.one), some (.mov 32 .rax (.i GAVE)), some (.jmp (S.span.fin + 3)),
   some (.cmp 64 (.r .rax) (.i SELF)), some (.jcc .e S.two), some (.bin .add .rax (.i 128)), some (.jmp (S.span.fin + 3))]

def ShellAt.finItems (S : ShellAt) : List Item :=
  [some (.mov 64 .rax (pageAt 32)), some (.cmp 64 (.r .rax) (.i SELF)), some (.jcc .e S.after)]

def sayItems : List Item :=
  [some (.st 64 (pageAt 8) (.r .rax)), some (.mov 32 .rdi (pageAt 4)), some (.mov 64 .rsi (.r .rbx)), some (.bin .add .rsi (.i 8)),
   some (.mov 32 .rdx (.i 1)), some (.mov 32 .rax (.i 1)), none]

structure Im.Shell (M : Im) (S : ShellAt) (W : WorkAt) : Prop where
  kid : M.Items S.kid S.kidItems
  head : M.Items S.head S.headItems
  span : M.Items (S.head + 9) (S.span.items W.b)
  spanj : S.span.j = S.head + 9
  take : W.take = S.head + 9
  no : M.Items S.no S.noItems
  noj : S.no = W.no
  fin : M.Items S.span.fin S.finItems
  say : M.Items (S.span.fin + 3) sayItems
  leave : M.Items (S.span.fin + 10) (exits 0)
  one : M.Items S.one (exits 1)
  two : M.Items S.two (exits 2)
  runs : M.Conv .runs 1 S.runs
  pruns : M.D.P .runs = Glue.runs

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {i j : Nat} {m m₀ : Mem} {s : Cpu.State} {u u' : Cpu.Mem} {S : ShellAt} {W : WorkAt} {ops : List Fn}

theorem Im.Ok.away_call (hM : M.Ok) {R : Run → Prop} [r : May R] {J : Proc → Prop} (h : ∀ p, J p → Cpu.fetch M.img M.e p.pc = some .syscall) : M.Away ⟨R, J⟩ := ⟨fun p hp e => by
  obtain ⟨_, _, f, -⟩ := hM.code (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) rfl rfl rfl _ _ hM.ret
  have f : Cpu.fetch M.img M.e (M.pc M.D.back) = _ := f
  rw [← e, h p hp] at f
  simp at f, r⟩

instance {l : List ReadEv} : May (One.Told l).run := ⟨fun _ _ h => h⟩
instance {img : Bytes} {e : Elf} {D : Nat → List ReadEv → Prop} {w i : Nat} : May (One.Working img e D w i).run := ⟨fun _ _ h => h⟩

theorem has_first {a : Addr} {v : Nat} (h : Has u a 8 v) (hv : v < 256) : Cpu.Has u a [UInt8.ofNat v] := fun i hi => by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rw [h.2 0 (by decide), byteOf, Nat.pow_zero, Nat.div_one]; rfl

omit [M.Away E] in
theorem say_ok (hM : M.Ok) {A : Cpu.Mem → Prop} (hP : M.Paged A) (hs : Stand M A m s) (hc : M.Items i sayItems) (rb : V s .rbx = 2 ^ 46) {v w : Nat} (ra : V s .rax = v) (hv : v < 256)
    (hw : Has s.mem (AREA.plus 4) 4 w)
    (k : ∀ s', Stand M A m s' → V s' .rax = 1 → V s' .rdi = w → V s' .rdx = 1 → Cpu.Has s'.mem (s'.get .rsi) [UInt8.ofNat v] →
      (∀ r ∈ [Gpr.rbx, .r12, .r13, .r14, .r15], V s' r = V s r) →
      (∀ c w v : Nat, c + w ≤ 4096 → c + w ≤ 8 ∨ 16 ≤ c → Has s.mem (AREA.plus c) w v → Has s'.mem (AREA.plus c) w v) →
      (M.X E gs rs out d).Sf (i + 6) s') : (M.X E gs rs out d).Sf i s := by
  have w4 := hw.1
  refine poke_ok hM hP hs (hc.to 0 rfl) (by decide) (page_ad rb) fun s₁ q₁ hs₁ v₁ o₁ => ?_
  refine s_mov (.inl rfl) (hc.to 1 rfl) (v := w) (page_val ((q₁ _).trans rb) (o₁ 4 4 w (by decide) (by decide) hw) rfl) (fun _ => ?_) (by show w < 2 ^ 32; omega)
  refine s_mov (.inr rfl) (hc.to 2 rfl) (reg_val _ .rbx) (fun _ => ?_) (BitVec.isLt _)
  refine s_bin (hc.to 3 rfl) (o := .i 8) (v := 8) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 4 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 5 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine k _ (((((hs₁.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ (fun r hr => ?_) o₁
  · simp only [V_nat, ↓reduceIte]
  · simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte]; omega
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]
  · rw [ra] at v₁
    refine Eq.mpr (congrArg (Cpu.Has s₁.mem · _) ?_) (has_first v₁ hv)
    apply BitVec.eq_of_toNat_eq
    rw [area_nat (by decide)]
    show V (put _ _ _ _) .rsi = _
    simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte, q₁, rb]
  · rw [← q₁]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte]

theorem head_ok (hM : M.Ok) (hg : M.Guards gs) (hS : M.Shell S W) (hs : Stand M M.Idle m s) (rb : V s .rbx = 2 ^ 46) {v g g' : Nat} (ra : V s .rax = v)
    (r12 : V s .r12 = g) (r15 : V s .r15 = g') (h1 : g ≤ Glue.GROUPS) (h2 : g' ≤ Glue.GROUPS) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (k : ∀ s', Stand M M.Idle m s' → Has s'.mem (AREA.plus 16) 8 (rd m .cu (16384 + g)) → Has s'.mem (AREA.plus 24) 8 (rd m .cu (16384 + g')) → Has s'.mem (AREA.plus 32) 8 v →
      (∀ c w v : Nat, c + w ≤ 8 → Has s.mem (AREA.plus c) w v → Has s'.mem (AREA.plus c) w v) →
      (M.X E gs rs out d).Sf (S.head + 9) s') : (M.X E gs rs out d).Sf S.head s := by
  have hc := hS.head
  have e : Glue.GROUPS = 118 := rfl
  refine poke_ok hM (idle_paged hM) hs (hc.to 0 rfl) (by decide) (page_ad rb) fun s₁ q₁ hs₁ v₁ o₁ => ?_
  refine s_mov (.inr rfl) (hc.to 1 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM (side_clear hM) hg (hs₁.put (r := .rdi) (by decide)).side hS.runs (hc.to 2 rfl) [g] rfl (fun _ => ?_) (fun h => absurd h (by decide)) quit fun m₂ l₂ s₂ e₂ hs₂ x₂ k₂ => ?_
  · simp only [V_nat, ↓reduceIte, q₁, r12]; exact Nat.mod_eq_of_lt (by omega)
  rw [hS.pruns] at e₂
  obtain ⟨rfl, e₂⟩ := Glue.runs_ok h1 e₂
  refine s_big (hc.to 3 rfl) fun _ => ?_
  refine poke_ok hM (idle_paged hM) ((hs₂.plain hs₁.far.1.2).put (by decide)) (hc.to 4 rfl) (by decide) (page_ad (by simp only [V_nat, ↓reduceIte])) fun s₃ q₃ hs₃ v₃ o₃ => ?_
  have f15 : V s₃ .r15 = g' := by rw [q₃]; simp only [V_nat, reduceCtorEq, ↓reduceIte]; rw [k₂.2.2.2]; simp only [V_nat, reduceCtorEq, ↓reduceIte, q₁]; exact r15
  simp only [V_nat, reduceCtorEq, ↓reduceIte, x₂, e₂] at v₃
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .r15) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM (side_clear hM) hg (hs₃.put (r := .rdi) (by decide)).side hS.runs (hc.to 6 rfl) [g'] rfl (fun _ => ?_) (fun h => absurd h (by decide)) quit fun m₄ l₄ s₄ e₄ hs₄ x₄ k₄ => ?_
  · simp only [V_nat, ↓reduceIte, f15]; exact Nat.mod_eq_of_lt (by omega)
  rw [hS.pruns] at e₄
  obtain ⟨rfl, e₄⟩ := Glue.runs_ok h2 e₄
  refine s_big (hc.to 7 rfl) fun _ => ?_
  refine poke_ok hM (idle_paged hM) ((hs₄.plain hs₃.far.1.2).put (by decide)) (hc.to 8 rfl) (by decide) (page_ad (by simp only [V_nat, ↓reduceIte])) fun s₅ q₅ hs₅ v₅ o₅ => ?_
  simp only [V_nat, reduceCtorEq, ↓reduceIte, x₄, e₄] at v₅
  rw [ra] at v₁
  refine k s₅ hs₅ (o₅ _ _ _ (by decide) (by decide) (v₃.page (by decide) hs₄.far.1.2)) v₅ ?_ fun c w v h h' => ?_
  · exact o₅ _ _ _ (by decide) (by decide) ((o₃ _ _ _ (by decide) (by decide) (v₁.page (by decide) hs₂.far.1.2)).page (by decide) hs₄.far.1.2)
  · exact o₅ _ _ _ (by omega) (by omega) ((o₃ _ _ _ (by omega) (by omega) ((o₁ _ _ _ (by omega) (by omega) h').page (by omega) hs₂.far.1.2)).page (by omega) hs₄.far.1.2)

def group (m₀ : Mem) (g : Nat) : List Nat := upTo (rd m₀ .cu (16384 + g)) (rd m₀ .cu (16384 + (g + 1)) - rd m₀ .cu (16384 + g))

def Share (P : Fn → Stmt) (ops : List Fn) (m₀ : Mem) (g : Nat) (l : List ReadEv) : Prop := ∃ m, Did P ops m₀ (group m₀ g) l m

/-- Worker `n` says its byte and ends. -/
theorem tell_ok (hM : M.Ok) (hg : M.Guards gs) (hS : M.Shell S W) {D : Nat → List ReadEv → Prop} {w n v : Nat} [M.Away (One.Working M.img M.e D w n)] {d : (One.Working M.img M.e D w n).run ⟨rs, [], .killed⟩}
    (hs : Stand M M.Plain m s) (rb : V s .rbx = 2 ^ 46) (ra : V s .rax = v) (hn : n < 126) (hv : v = 254 ∨ v = n + 128 ∨ v = n ∧ D n rs) (hw : Has s.mem (AREA.plus 4) 4 w) :
    (M.X (One.Working M.img M.e D w n) gs rs [] d).Sf (S.span.fin + 3) s := by
  refine say_ok hM (plain_paged hM) hs hS.say rb ra (by omega) hw fun s' _ a1 a2 a3 a4 _ _ => ?_
  refine hand_ok (E := One.Working M.img M.e D w n) d ⟨(hS.say 6 none rfl).1, a1, a2, a3, ⟨_, a4, ?_⟩, fun a q' hq => ?_⟩
  · rcases hv with rfl | rfl | ⟨rfl, hv⟩
    · exact .inl rfl
    · exact .inr (.inl (by rw [UInt8.toNat_ofNat']; omega))
    · exact .inr (.inr ⟨by rw [UInt8.toNat_ofNat']; omega, hv⟩)
  · obtain ⟨_, rfl, -⟩ := res_ok (hS.say.call 6 rfl) hq
    haveI : M.Away (One.Told rs) := ⟨fun _ h => h.elim, inferInstance⟩
    exact exit_ok (E := One.Told rs) (d := ⟨rfl, rfl⟩) hS.leave (by decide) (fun _ => hg.whole) ⟨rfl, rfl⟩ _

/-- Worker `n` does group `n - h`; the `h` workers before belong to another crew. -/
theorem kid_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hg : M.Guards gs) (hW : M.Works W ops) (hS : M.Shell S W) (hs : Stand M M.Idle m₀ s) (rb : V s .rbx = 2 ^ 46)
    {w n h g : Nat} (hw : Has s.mem (AREA.plus 4) 4 w) (hh : Has s.mem (AREA.plus 40) 8 h) (r12 : V s .r12 = n) (hn : n < 126) (e : n = h + g) (hG : g < Glue.GROUPS)
    (up : rd m₀ .cu (16384 + g) ≤ rd m₀ .cu (16384 + (g + 1))) (hz : rd m₀ .cu (16384 + (g + 1)) ≤ Glue.ROW) :
    Safe M.img M.e (One.Working M.img M.e (fun i => Share M.D.P ops m₀ (i - h)) w n) ⟨{ s with pc := M.pc S.kid }, gs, [], []⟩ := by
  have eS : SELF = 255 := rfl
  have eV : GAVE = 254 := rfl
  let E : X86.Ends := One.Working M.img M.e (fun i => Share M.D.P ops m₀ (i - h)) w n
  haveI : M.Away E := hM.away_call (R := E.run) fun _ h => h.at_
  have quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, [], x⟩ := fun _ _ _ => rfl
  have eg : g = n - h := by omega
  have eG : Glue.GROUPS = 118 := rfl
  show (M.X E gs [] [] rfl).Sf S.kid s
  refine s_mov (.inr rfl) (hS.kid.to 0 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine s_bin (hS.kid.to 1 rfl) (v := h) (page_val (by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact rb) hh rfl) fun _ => ?_
  refine s_mov (.inr rfl) (hS.kid.to 2 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine s_bin (hS.kid.to 3 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_jmp (hS.kid.to 4 rfl) ?_
  refine head_ok (g := g) (g' := g + 1) (v := n) hM hg hS ((((hs.put (by decide)).put (by decide)).put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ (by omega) (by omega) (quit _) fun s₁ hs₁ c16 c24 c32 o₁ => ?_
  · simp only [V_sub, V_add, V_nat, reduceCtorEq, ↓reduceIte]; exact rb
  · simp only [V_sub, V_add, V_nat, reduceCtorEq, ↓reduceIte, r12]; omega
  · simp only [V_sub, V_add, V_nat, reduceCtorEq, ↓reduceIte, r12]; omega
  · simp only [V_sub, V_add, V_nat, reduceCtorEq, ↓reduceIte, r12]; omega
  have c4 := o₁ 4 4 w (by decide) hw
  have self : ∀ {s : Cpu.State} {st : Cpu.Flags}, V s .rax = n → st.zf = decide (V s .rax = SELF) → Cpu.holds (CC.code .e) st = true → False := fun {s st} h1 h2 h3 => by
    have h3 : st.zf = true := h3
    rw [h2, h1] at h3
    simp only [decide_eq_true_eq] at h3; omega
  rw [← hS.spanj]
  refine span_ok (base := []) hM h1 hg hW (hS.spanj ▸ hS.span) (hS.take.trans hS.spanj.symm) quit hz (pg := s₁.mem) (fun rs s m hs hf => ?_) (fun l s m _ hd hs hf rb => ?_) up _ 0 [] m₀ s₁ rfl (by omega) .nil hs₁
    (fun _ _ _ _ _ h => h) c16 c24
  · have hc := hS.no
    rw [← hS.noj]
    refine s_mov (.inr rfl) (hc.to 0 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
    refine s_big (hc.to 1 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 2 rfl) (v := n) (page_val (by simp only [V_nat, ↓reduceIte]) (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by show n < 2 ^ 64; omega)
    refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rdi) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st _ _ => ?_
    refine s_jcc (hc.to 4 rfl) (fun _ => ?_) fun _ => ?_
    · refine s_cmp (.inr rfl) (hc.to 9 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 10 rfl) (fun hj => (self (by simp only [V_flags, V_nat, ↓reduceIte]; omega) hz hj).elim) fun _ => ?_
      refine s_bin (hc.to 11 rfl) (o := .i 128) (v := 128) ⟨by decide, rfl⟩ fun _ => ?_
      refine s_jmp (hc.to 12 rfl) (tell_ok (v := n + 128) hM hg hS (((((hs.put (by decide)).put (by decide)).put (by decide)).flags).flags.put (by decide)) ?_ ?_ hn (.inr (.inl rfl)) (hf _ _ _ (by decide) (by decide) c4))
      · simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
      · simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]; omega
    · refine s_cmp (.inr rfl) (hc.to 5 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
      refine s_jcc (hc.to 6 rfl) (fun hj => (self (by simp only [V_flags, V_nat, ↓reduceIte]; omega) hz hj).elim) fun _ => ?_
      refine s_mov (.inl rfl) (hc.to 7 rfl) (v := GAVE) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      refine s_jmp (hc.to 8 rfl) (tell_ok (v := 254) hM hg hS (((((hs.put (by decide)).put (by decide)).put (by decide)).flags).flags.put (by decide)) ?_ ?_ hn (.inl rfl) (hf _ _ _ (by decide) (by decide) c4))
      · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
      · simp only [V_nat, ↓reduceIte]; rfl
  · have hc := hS.fin
    refine s_mov (.inr rfl) (hc.to 0 rfl) (v := n) (page_val rb (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by show n < 2 ^ 64; omega)
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun hj => (self (by simp only [V_nat, ↓reduceIte]; omega) hz hj).elim) fun _ => ?_
    refine tell_ok (v := n) hM hg hS ((hs.less.put (by decide)).flags) ?_ ?_ hn (.inr (.inr ⟨rfl, m, eg ▸ hd⟩)) (hf _ _ _ (by decide) (by decide) c4)
    · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact rb
    · simp only [V_flags, V_nat, ↓reduceIte]; omega

end Soulgem.C
