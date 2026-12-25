import Soulgem.Image.Kid

/-! The first process starts a worker per group, reads its byte, and does the groups left. -/

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA)

def LIVE : Nat := 8

def ShellAt.crewItems (S : ShellAt) (c stop text : Nat) (cover : FnI) : List Item :=
  [some (.mov .W64 .r15 (.r .rax)), some (.mov .W64 .r14 (.r .rax)), some (.mov .W32 .r12 (.i 0)), some (.mov .W32 .r13 (.i 0)),
   some (.big .rbx (2 ^ 46)), some (.mov .W64 .rdi (.r .rbx)), some (.mov .W32 .rax (.i 22)), none,
   some (.cmp .W64 (.r .rax) (.i 0)), some (.jcc .ne (c + 69)),
   some (.mov .W32 .rax (pageAt 0)), some (.cmp .W64 (.r .rax) (.i 2)), some (.jcc .b stop),
   some (.mov .W32 .rax (pageAt 4)), some (.cmp .W64 (.r .rax) (.i 2)), some (.jcc .b stop),
   some (.cmp .W64 (.r .r12) (.r .r14)), some (.jcc .ae (c + 30)), some (.cmp .W64 (.r .r13) (.i LIVE)), some (.jcc .ae (c + 30)),
   some (.mov .W32 .rax (.i 57)), none, some (.cmp .W64 (.r .rax) (.i 0)), some (.jcc .e S.kid),
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp .W64 (.r .rax) (.r .rdx)), some (.jcc .ae (c + 45)),
   some (.bin .add .r12 (.i 1)), some (.bin .add .r13 (.i 1)), some (.jmp (c + 16)),
   some (.cmp .W64 (.r .r13) (.i 0)), some (.jcc .e (c + 47)), some (.big .rdi (2 ^ 64 - 1)), some (.mov .W32 .rsi (.i 0)), some (.mov .W32 .rdx (.i 0)),
   some (.mov .W32 .r10 (.i 0)), some (.mov .W32 .rax (.i 61)), none,
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp .W64 (.r .rax) (.r .rdx)), some (.jcc .ae (c + 43)), some (.bin .sub .r13 (.i 1)), some (.jmp (c + 16)),
   some (.mov .W32 .r13 (.i 0)), some (.jmp (c + 16)),
   some (.mov .W64 .r14 (.r .r12)), some (.jmp (c + 16)),
   some (.mov .W32 .rax (.i SELF))] ++ sayItems ++
  [some (.cmp .W64 (.r .rax) (.i 1)), some (.jcc .ne stop),
   some (.mov .W32 .rdi (pageAt 0)), some (.big .rsi text), some (.mov .W32 .rdx (.i 256)), some (.mov .W32 .rax (.i 0)), none,
   some (.cmp .W64 (.r .rax) (.i 257)), some (.jcc .ae stop), some (.mov .W64 .rdi (.r .r12)), some (.mov .W64 .rsi (.r .rax)), some (.call cover.entry),
   some (.cmp .W64 (.r .rax) (.i 0)), some (.jcc .e S.one),
   some (.big .rbx (2 ^ 46)), some (.mov .W32 .rax (.i SELF)), some (.jmp S.head)]

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j c : Nat} {m m₀ m₁ : Mem} {s : MachineData} {u u' : DataMem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {T : Region} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn]

structure Im.Crews (M : Im) (S : ShellAt) (c : Nat) (cover : FnI) : Prop where
  items : M.Items c (S.crewItems c M.quit (M.L.pl .tx 0) cover)
  cover : M.Conv .cover 2 cover
  pcover : M.D.P .cover = Glue.cover

theorem res_ok (hM : M.Items j [none]) {q' : Proc} {a : BitVec 64} (h : Resumes ⟨s, M.pc j, gs, rs, out⟩ q' a u) :
    ∃ s', q' = ⟨s', M.pc (j + 1), gs, rs, out⟩ ∧ s'.dmem = u ∧ V s' .rax = a.toNat ∧ ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r := by
  obtain ⟨rcx, r11, st, z, rfl⟩ := h
  have := (hM 0 none rfl).2
  refine ⟨⟨{ s.regs with rax := .ofBitVec a, rcx, r11 }, z, st, u⟩, ?_, rfl, rfl, fun r h1 h2 h3 => by cases r <;> first | rfl | contradiction⟩
  exact congrArg (fun p => (⟨_, p, gs, rs, out⟩ : Proc)) this

def Pt (M : Im) (gs : List Range) (rs : List ReadEv) (Q : Nat → MachineData → Prop) (p : Proc) : Prop :=
  M.pc M.D.back ≠ p.pc ∧ ∃ j s, p = ⟨s, M.pc j, gs, rs, []⟩ ∧ Q j s

instance {R : Run → Prop} [r : May R] {Q : Nat → MachineData → Prop} : M.Away ⟨R, Pt M gs rs Q⟩ := ⟨fun _ h => h.1.symm, r⟩

instance {Q : Nat → MachineData → Prop} : M.Away (Still rs (Pt M gs rs Q)) := ⟨fun _ h => h.1.symm, ⟨fun _ _ h => ⟨h.1, h.2.1, nofun⟩⟩⟩

theorem pt_ok {R : Run → Prop} {Q : Nat → MachineData → Prop} {d : R ⟨rs, [], .killed⟩} (hj : M.pc M.D.back ≠ M.pc j) (h : Q j s) :
    (M.X ⟨R, Pt M gs rs Q⟩ gs rs [] d).Sf n j s := hand_ok ⟨hj, _, _, rfl, h⟩

theorem Im.Ok.call_pc (hM : M.Ok) (h : M.Items j [none]) : M.pc M.D.back ≠ M.pc j := fun e => by
  obtain ⟨_, _, f, -⟩ := hM.code (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) rfl rfl rfl _ _ hM.ret
  have f : fetch M.img M.e (M.pc M.D.back) = _ := f
  rw [e, show fetch M.img M.e (M.pc j) = _ from (h 0 none rfl).1] at f
  simp at f

theorem Im.Ok.pc_ne (hM : M.Ok) {x : I} (h : At (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) j x) (hx : ∀ len rel len' rel', x.dec len rel ≠ I.ret.dec len' rel') :
    M.pc M.D.back ≠ M.pc j := fun e => by
  obtain ⟨_, _, f, -⟩ := hM.code (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) rfl rfl rfl _ _ hM.ret
  obtain ⟨_, _, f', -⟩ := h
  have f : fetch M.img M.e (M.pc M.D.back) = _ := f
  have f' : fetch M.img M.e (M.pc j) = _ := f'
  rw [e, f'] at f
  exact hx _ _ _ _ (by simpa using f)

theorem seg {D : Nat → List ReadEv → Prop} {kids : Nat} {g : Heard} (Q : Nat → MachineData → Prop)
    (run : ∀ n, (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf n j s)
    (next : ∀ m ≤ n, ∀ j s, Q j s → Boss M.img M.e (fun _ => True) Rn D m kids g ⟨s, M.pc j, gs, rs, []⟩) :
    Boss M.img M.e (fun _ => True) Rn D n kids g ⟨s, M.pc j, gs, rs, []⟩ :=
  .of_safe (fun _ ⟨_, _, _, h, _⟩ => h ▸ ⟨rfl, rfl⟩) rfl rfl (run _) fun m hm _ ⟨_, j, s, h, hq⟩ => h ▸ next m hm j s hq

theorem Stand.page_write (hM : M.Ok) (hs : Stand M M.Idle m s) {bs : Bytes} (hb : bs.length = 8) {s' : MachineData} (hm : s'.dmem = s.dmem.storeBytes AREA bs) (hp : V s' .rsp = V s .rsp) :
    Stand M M.Idle m s' ∧ Has s'.dmem (AREA.plus 0) 4 (Cpu.le (bs.take 4)) ∧ Has s'.dmem (AREA.plus 4) 4 (Cpu.le (bs.drop 4)) := by
  have a0 : AREA.plus 0 = AREA := Crew.plus_zero _
  have so : Crew.SameOut s.dmem (s.dmem.storeBytes AREA bs) := by
    have := Crew.SameOut.store (m := s.dmem) (d := 0) (bs := bs) (by omega)
    rwa [a0] at this
  have q1 := hM.room; have q2 := hM.high; have q3 := hM.sp_nat
  have q4 : M.sp = M.K.top + 8 := rfl
  have get : ∀ i < 8, (s.dmem.storeBytes AREA bs)[AREA.plus i]? = bs[i]? := fun i hi => by rw [Crew.get_same (by omega) (by omega), ite_eq_left (by omega)]
  have part : ∀ (k : Nat) (l : Bytes), l.length = 4 → (∀ i < 4, bs[k + i]? = l[i]?) → k + 4 ≤ 8 → Has (s.dmem.storeBytes AREA bs) (AREA.plus k) 4 (Cpu.le l) := fun k l hl h hk => by
    have := loadBytes_eq (m := s.dmem.storeBytes AREA bs) (a := AREA.plus k) (bs := l) fun i hi => by rw [Crew.plus_plus, get _ (by omega), h i (by omega)]
    rw [hl] at this
    unfold Has Mem.loadInt
    rw [this, Option.map_some, ofBytes_eq]
  refine hm ▸ ⟨⟨hp.trans hs.sp, hm ▸ hs.mem.page hM so, fun a x y => ?_, hm ▸ (idle_paged hM).keep so (hs.far.1.2.store _ _) hs.far⟩, part 0 _ (by simp [hb]) (fun i hi => by rw [Nat.zero_add, List.getElem?_take, ite_eq_left hi]) (by decide),
    part 4 _ (by simp [hb]) (fun i hi => by rw [List.getElem?_drop]) (by decide)⟩
  · rw [hm, so a (out_low hM (by omega))]; exact hs.kn a x y

theorem text_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hs : Stand M M.Idle m s) {w : Nat} (hw : w ≤ 2 ^ 32) (r1 : V s .rsi = M.L.pl .tx 0) (r2 : V s .rdx = w) :
    Writable M.e s.dmem s.regs.rsi.toBitVec s.regs.rdx.toNat ∧ ∀ (bs : Bytes) (s' : MachineData), bs.length ≤ w → s'.dmem = s.dmem.storeBytes s.regs.rsi.toBitVec bs → V s' .rsp = V s .rsp →
      Stand M M.Idle (fill m 0 bs) s' := by
  have ct := cells_tx
  have hh := hM.high; have hro := hM.room; have hsz := hM.size; have htx := hM.text
  have pt : ∀ q, M.L.pl .tx q = M.L.pl .tx 0 + q := fun q => by simp only [Lay.pl, h1]; omega
  have hb : ∀ q < w, M.L.lo ≤ M.L.pl .tx q ∧ M.L.pl .tx q + 1 ≤ M.L.hi := fun q hq => hM.L.bound .tx q (by omega)
  have ea : s.regs.rsi.toBitVec = .ofNat 64 (M.L.pl .tx 0) := by
    rw [← r1]; show _ = BitVec.ofNat 64 s.regs.rsi.toBitVec.toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have byt : ∀ q < w, ((BitVec.ofNat 64 (M.L.pl .tx 0)).plus q).toNat = M.L.pl .tx 0 + q := fun q hq => by
    have := hb q hq
    rw [pt] at this
    have hn : (BitVec.ofNat 64 (M.L.pl .tx 0)).toNat = M.L.pl .tx 0 := num (by omega)
    rw [toNat_plus (by omega), hn]
  have r2 : s.regs.rdx.toNat = w := r2
  rw [ea, r2]
  refine ⟨⟨fun q hq => ?_, fun q hq ⟨j, hj, h⟩ => ?_⟩, fun bs s' hl hm hp => ?_⟩
  · have := has_known (hs.mem.rd (c := .tx) (i := q) (by omega)) 0 (by decide)
    rwa [pt, Crew.plus_zero, show BitVec.ofNat 64 (M.L.pl .tx 0 + q) = (BitVec.ofNat 64 (M.L.pl .tx 0)).plus q from BitVec.ofNat_add ..] at this
  · have h := congrArg BitVec.toNat h
    obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
    have hj : j < M.e.size := hj
    have h3 := hb q hq
    have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
    rw [byt q hq, h2] at h
    rw [pt] at h3
    omega
  · refine hs.beside hM (idle_clear hM) (hm ▸ fill_ok hM h1 hs.mem (by omega)) (fun a ha => ?_) hp
    rw [hm, getElem?_storeBytes _ _ _ _ (by omega), ite_eq_right]
    intro h
    have h2 := byt _ (Nat.lt_of_lt_of_le h hl)
    have h3 := hb _ (Nat.lt_of_lt_of_le h hl)
    rw [pt] at h3
    rw [show (BitVec.ofNat 64 (M.L.pl .tx 0)).plus (a - BitVec.ofNat 64 (M.L.pl .tx 0)).toNat = a by
      rw [BitVec.plus, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at h2
    omega

end Soulgem.C
