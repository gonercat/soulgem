import Soulgem.Image.Part
import Soulgem.Machine.OneBoss

/-! A worker process does the runs of its group and reports with one byte. -/

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA)

/-- The process that no other one waits for. -/
def SELF : Nat := 255
/-- The byte of a worker that gave up. -/
def GAVE : Nat := 254

structure ShellAt where
  span : SpanAt
  runs : FnI
  kid : Nat
  head : Nat
  after : Nat
  one : Nat

def ShellAt.kidItems (S : ShellAt) : List Item :=
  [some (.mov .W64 .r15 (.r .r12)), some (.bin .add .r15 (.i 1)), some (.mov .W64 .rax (.r .r12)), some (.jmp S.head)]

def ShellAt.headItems (S : ShellAt) : List Item :=
  [some (.st .W64 (pageAt 32) (.r .rax)), some (.mov .W64 .rdi (.r .r12)), some (.call S.runs.entry), some (.big .rbx (2 ^ 46)), some (.st .W64 (pageAt 16) (.r .rax)),
   some (.mov .W64 .rdi (.r .r15)), some (.call S.runs.entry), some (.big .rbx (2 ^ 46)), some (.st .W64 (pageAt 24) (.r .rax))]

def ShellAt.noItems (S : ShellAt) : List Item :=
  [some (.big .rbx (2 ^ 46)), some (.mov .W64 .rax (pageAt 32)), some (.cmp .W64 (.r .rax) (.i SELF)), some (.jcc .e S.one), some (.mov .W32 .rax (.i GAVE)), some (.jmp (S.span.fin + 3))]

def ShellAt.finItems (S : ShellAt) : List Item :=
  [some (.mov .W64 .rax (pageAt 32)), some (.cmp .W64 (.r .rax) (.i SELF)), some (.jcc .e S.after)]

def sayItems : List Item :=
  [some (.st .W64 (pageAt 8) (.r .rax)), some (.mov .W32 .rdi (pageAt 4)), some (.mov .W64 .rsi (.r .rbx)), some (.bin .add .rsi (.i 8)),
   some (.mov .W32 .rdx (.i 1)), some (.mov .W32 .rax (.i 1)), none]

structure Im.Shell (M : Im) (S : ShellAt) (W : WorkAt) : Prop where
  kid : M.Items S.kid S.kidItems
  head : M.Items S.head S.headItems
  span : M.Items (S.head + 9) (S.span.items W.b)
  spanj : S.span.j = S.head + 9
  take : W.take = S.head + 9
  no : M.Items (W.no + 1) S.noItems
  fin : M.Items S.span.fin S.finItems
  say : M.Items (S.span.fin + 3) sayItems
  leave : M.Items (S.span.fin + 10) (exitAt (S.span.fin + 10) 0)
  one : M.Items S.one (exitAt S.one 1)
  runs : M.Conv .runs 1 S.runs
  pruns : M.D.P .runs = Glue.runs

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m m₀ : Mem} {s : MachineData} {u u' : DataMem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {T : Region}

theorem Im.Ok.away_call (hM : M.Ok) {R : Run → Prop} [r : May R] {J : Proc → Prop} (h : ∀ p, J p → fetch M.img M.e p.pc = some .syscall) : M.Away ⟨R, J⟩ := ⟨fun p hp e => by
  obtain ⟨_, _, f, -⟩ := hM.code (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) rfl rfl rfl _ _ hM.ret
  have f : fetch M.img M.e (M.pc M.D.back) = _ := f
  rw [← e, h p hp] at f
  simp at f, r⟩

instance {l : List ReadEv} : May (One.Told l).run := ⟨fun _ _ h => h⟩
instance {img : Bytes} {e : Elf} {S : Int64 → Prop} {D : Nat → List ReadEv → Prop} {w i : Nat} : May (One.Working img e S D w i).run := ⟨fun _ _ h => h⟩

theorem has_load1 {a : Addr} {v : Nat} (h : Has u a 8 v) (hv : v < 256) : u.loadBytes a 1 = some [UInt8.ofNat v] := by
  have h1 := (Has.split (k := 1) (j := 7) h).1
  rw [show v % 256 ^ 1 = (UInt8.ofNat v).toNat by rw [UInt8.toNat_ofNat']] at h1
  have h2 := has_byte.mp h1
  exact loadBytes_eq (m := u) (a := a) (bs := [UInt8.ofNat v]) fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact (congrArg (u[·]?) (Crew.plus_zero a)).trans h2

omit [M.Away E] in
theorem say_ok (hM : M.Ok) {A : DataMem → Prop} (hP : M.Paged A) (hs : Stand M A m s) (hc : M.Items i sayItems) (rb : V s .rbx = 2 ^ 46) {v w : Nat} (ra : V s .rax = v) (hv : v < 256)
    (hw : Has s.dmem (AREA.plus 4) 4 w)
    (k : ∀ s', Stand M A m s' → V s' .rax = 1 → V s' .rdi = w → V s' .rdx = 1 → s'.dmem.loadBytes s'.regs.rsi.toBitVec 1 = some [UInt8.ofNat v] →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], V s' r = V s r) →
      (∀ c w v : Nat, c + w ≤ 8 → Has s.dmem (AREA.plus c) w v → Has s'.dmem (AREA.plus c) w v) →
      (M.X E gs rs out d).Sf n (i + 6) s') : (M.X E gs rs out d).Sf n i s := by
  have w4 := hw.lt
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine poke_ok hM hP hs (hc.to 0 rfl) (by decide) rb fun s₁ q₁ hs₁ v₁ o₁ => ?_
  refine s_mov (.inl rfl) (hc.to 1 rfl) (v := w) (page_val ((q₁ _).trans rb) (o₁ 4 4 w (by decide) (by decide) hw) rfl) (fun _ => ?_) (by show w < 2 ^ 32; omega)
  refine s_mov (.inr rfl) (hc.to 2 rfl) (reg_val _ .rbx) (fun _ => ?_) (BitVec.isLt _)
  refine s_bin (hc.to 3 rfl) (o := .i 8) (v := 8) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 4 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 5 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine k _ (((((hs₁.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ (fun r hr => ?_) fun c w v h1 h => o₁ c w v (by omega) (.inl h1) h
  · simp only [V_nat, ↓reduceIte]
  · simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte]; omega
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]
  · rw [ra] at v₁
    refine (congrArg (fun a => Mem.loadBytes s₁.dmem a 1) ?_).trans (has_load1 v₁ hv)
    apply BitVec.eq_of_toNat_eq
    rw [page_nat (by decide)]
    show V (put _ _ _ _) .rsi = _
    simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte, q₁, rb]
  · rw [← q₁]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte]

theorem head_ok (hM : M.Ok) (hg : M.Guards gs) (hS : M.Shell S W) (hs : Stand M M.Idle m s) (rb : V s .rbx = 2 ^ 46) {v g g' : Nat} (ra : V s .rax = v)
    (r12 : V s .r12 = g) (r15 : V s .r15 = g') (h1 : g ≤ Glue.GROUPS) (h2 : g' ≤ Glue.GROUPS) (quit : ∀ x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩)
    (k : ∀ s', Stand M M.Idle m s' → Has s'.dmem (AREA.plus 16) 8 (rd m .cu (1024 + g)) → Has s'.dmem (AREA.plus 24) 8 (rd m .cu (1024 + g')) → Has s'.dmem (AREA.plus 32) 8 v →
      (∀ c w v : Nat, c + w ≤ 8 → Has s.dmem (AREA.plus c) w v → Has s'.dmem (AREA.plus c) w v) →
      (M.X E gs rs out d).Sf n (S.head + 9) s') : (M.X E gs rs out d).Sf n S.head s := by
  have hc := hS.head
  have e : Glue.GROUPS = 254 := rfl
  refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
  refine poke_ok hM (idle_paged hM) hs (hc.to 0 rfl) (by decide) rb fun s₁ q₁ hs₁ v₁ o₁ => ?_
  refine s_mov (.inr rfl) (hc.to 1 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM (side_clear hM) hg (hs₁.put (r := .rdi) (by decide)).side hS.runs (hc.to 2 rfl) [g] rfl (fun _ => ?_) (fun h => absurd h (by decide)) quit fun m₂ l₂ s₂ e₂ hs₂ x₂ k₂ => ?_
  · simp only [V_nat, ↓reduceIte, q₁, r12]; exact Nat.mod_eq_of_lt (by omega)
  rw [hS.pruns] at e₂
  obtain ⟨rfl, e₂⟩ := Glue.runs_ok h1 e₂
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1) ?_ (by omega)
  refine s_big (hc.to 3 rfl) fun _ => ?_
  refine poke_ok hM (idle_paged hM) ((hs₂.plain hs₁.far.1.2).put (by decide)) (hc.to 4 rfl) (by decide) (by simp only [V_nat, ↓reduceIte]) fun s₃ q₃ hs₃ v₃ o₃ => ?_
  have f15 : V s₃ .r15 = g' := by rw [q₃]; simp only [V_nat, reduceCtorEq, ↓reduceIte]; rw [k₂.2.2.2]; simp only [V_nat, reduceCtorEq, ↓reduceIte, q₁]; exact r15
  simp only [V_nat, reduceCtorEq, ↓reduceIte, x₂, e₂] at v₃
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .r15) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM (side_clear hM) hg (hs₃.put (r := .rdi) (by decide)).side hS.runs (hc.to 6 rfl) [g'] rfl (fun _ => ?_) (fun h => absurd h (by decide)) quit fun m₄ l₄ s₄ e₄ hs₄ x₄ k₄ => ?_
  · simp only [V_nat, ↓reduceIte, f15]; exact Nat.mod_eq_of_lt (by omega)
  rw [hS.pruns] at e₄
  obtain ⟨rfl, e₄⟩ := Glue.runs_ok h2 e₄
  refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
  refine s_big (hc.to 7 rfl) fun _ => ?_
  refine poke_ok hM (idle_paged hM) ((hs₄.plain hs₃.far.1.2).put (by decide)) (hc.to 8 rfl) (by decide) (by simp only [V_nat, ↓reduceIte]) fun s₅ q₅ hs₅ v₅ o₅ => ?_
  simp only [V_nat, reduceCtorEq, ↓reduceIte, x₄, e₄] at v₅
  rw [ra] at v₁
  refine k s₅ hs₅ (o₅ _ _ _ (by decide) (by decide) (v₃.page (by decide) hs₄.far.1.2)) v₅ ?_ fun c w v h h' => ?_
  · exact o₅ _ _ _ (by decide) (by decide) ((o₃ _ _ _ (by decide) (by decide) (v₁.page (by decide) hs₂.far.1.2)).page (by decide) hs₄.far.1.2)
  · exact o₅ _ _ _ (by omega) (by omega) ((o₃ _ _ _ (by omega) (by omega) ((o₁ _ _ _ (by omega) (by omega) h').page (by omega) hs₂.far.1.2)).page (by omega) hs₄.far.1.2)

def group (m₀ : Mem) (g : Nat) : List Nat := upTo (rd m₀ .cu (1024 + g)) (rd m₀ .cu (1024 + (g + 1)) - rd m₀ .cu (1024 + g))

def Share (P : Fn → Stmt) (ops : List Fn) (m₀ : Mem) (g : Nat) (l : List ReadEv) : Prop := ∃ m, Did P ops m₀ (group m₀ g) l m

theorem kid_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hg : M.Guards gs) (hW : M.Works W ops T) (hS : M.Shell S W) (hs : Stand M M.Idle m₀ s) (rb : V s .rbx = 2 ^ 46)
    {w g : Nat} (hw : Has s.dmem (AREA.plus 4) 4 w) (r12 : V s .r12 = g) (hG : g < Glue.GROUPS) (up : rd m₀ .cu (1024 + g) ≤ rd m₀ .cu (1024 + (g + 1))) (hz : rd m₀ .cu (1024 + (g + 1)) ≤ Glue.ROW) :
    Safe M.img M.e (fun _ => True) (One.Working M.img M.e (fun _ => True) (Share M.D.P ops m₀) w g) n ⟨s, M.pc S.kid, gs, [], []⟩ := by
  have e : Glue.GROUPS = 254 := rfl
  have eS : SELF = 255 := rfl
  have eV : GAVE = 254 := rfl
  let E : X86.Ends := One.Working M.img M.e (fun _ => True) (Share M.D.P ops m₀) w g
  haveI : M.Away E := hM.away_call (R := (One.Working M.img M.e (fun _ => True) (Share M.D.P ops m₀) w g).run) fun _ h => h.at_
  have quit : ∀ rs x, x = .killed ∨ x = .code 2 → E.run ⟨rs, [], x⟩ := fun _ _ _ => rfl
  have say : ∀ n rs s m v, Stand M M.Plain m s → V s .rbx = 2 ^ 46 → V s .rax = v → (v = 254 ∨ v = g ∧ Share M.D.P ops m₀ g rs) → Has s.dmem (AREA.plus 4) 4 w →
      (M.X E gs rs [] rfl).Sf n (S.span.fin + 3) s := fun n rs s m v hs rb ra hv hw => by
    refine say_ok hM (plain_paged hM) hs hS.say rb ra (by omega) hw fun s' _ a1 a2 a3 a4 _ _ => ?_
    refine hand_ok (E := E) ⟨(hS.say 6 none rfl).1, trivial, rfl, a1, a2, a3, ⟨_, a4, ?_⟩, fun n a q' hq => ?_⟩
    · rcases hv with rfl | ⟨rfl, hv⟩
      · exact .inl rfl
      · exact .inr ⟨by rw [UInt8.toNat_ofNat']; omega, hv⟩
    · obtain ⟨rcx, r11, st, z, rfl⟩ := hq
      show Safe _ _ _ _ _ ⟨_, M.pc (S.span.fin + 3 + 6) + 2, gs, rs, []⟩
      rw [(hS.say 6 none rfl).2]
      haveI : M.Away (One.Told rs) := ⟨fun _ h => h.elim, inferInstance⟩
      exact exit_ok (E := One.Told rs) (d := ⟨rfl, rfl⟩) hS.leave (by decide) (fun _ => hg.whole) ⟨rfl, rfl⟩ n _
  show (M.X E gs [] [] rfl).Sf n S.kid s
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1) ?_ (by omega)
  refine s_mov (.inr rfl) (hS.kid.to 0 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine s_bin (hS.kid.to 1 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_mov (.inr rfl) (hS.kid.to 2 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine s_jmp (hS.kid.to 3 rfl) ?_
  refine head_ok (g := g) (g' := g + 1) (v := g) hM hg hS (((hs.put (by decide)).put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ (by omega) (by omega) (quit _) fun s₁ hs₁ c16 c24 c32 o₁ => ?_
  · simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte]; exact rb
  · simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte, r12]; omega
  · simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte, r12]
  · simp only [V_add, V_nat, reduceCtorEq, ↓reduceIte, r12]; omega
  have c4 := o₁ 4 4 w (by decide) hw
  have self : ∀ {s : MachineData} {st : StatusFlags}, V s .rax = g → st.zf = decide (V s .rax = SELF) → (CC.code .e).interp st = true → False := fun {s st} h1 h2 h3 => by
    have h3 : st.zf = true := h3
    rw [h2, h1] at h3
    simp only [decide_eq_true_eq] at h3; omega
  rw [← hS.spanj]
  refine span_ok (base := []) hM h1 hg hW (hS.spanj ▸ hS.span) (hS.take.trans hS.spanj.symm) quit hz (pg := s₁.dmem) (fun n rs s m hs hf => ?_) (fun n l s m _ hd hs hf rb => ?_) up n 0 [] m₀ s₁ (by omega) .nil hs₁
    (fun _ _ _ _ _ h => h) c16 c24
  · have hc := hS.no
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_big (hc.to 0 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 1 rfl) (v := g) (page_val (by simp only [V_nat, ↓reduceIte]) (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by show g < 2 ^ 64; omega)
    refine s_cmp (.inr rfl) (hc.to 2 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 3 rfl) (fun hj => (self (by simp only [V_nat, ↓reduceIte]; omega) hz hj).elim) fun _ => ?_
    refine s_mov (.inl rfl) (hc.to 4 rfl) (v := GAVE) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_jmp (hc.to 5 rfl) (say n rs _ m 254 ((((hs.put (by decide)).put (by decide)).flags).put (by decide)) ?_ ?_ (.inl rfl) (hf _ _ _ (by decide) (by decide) c4))
    · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
    · simp only [V_nat, ↓reduceIte]; rfl
  · have hc := hS.fin
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1) ?_ (by omega)
    refine s_mov (.inr rfl) (hc.to 0 rfl) (v := g) (page_val rb (hf _ _ _ (by decide) (by decide) c32) rfl) (fun _ => ?_) (by show g < 2 ^ 64; omega)
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .rax) nofun (b := .i SELF) (v := SELF) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun hj => (self (by simp only [V_nat, ↓reduceIte]; omega) hz hj).elim) fun _ => ?_
    refine say n _ _ m g ((hs.less.put (by decide)).flags) ?_ ?_ (.inr ⟨rfl, m, hd⟩) (hf _ _ _ (by decide) (by decide) c4)
    · simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]; exact rb
    · simp only [V_flags, V_nat, ↓reduceIte]; omega

end Soulgem.C
