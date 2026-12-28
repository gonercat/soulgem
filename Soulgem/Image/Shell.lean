import Soulgem.Image.Kid

/-! The first process starts a worker per group, reads its byte, and does the groups left. -/

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Call Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA SameOut low_out)

def LIVE : Nat := 8

def ShellAt.crewItems (S : ShellAt) (c stop text : Nat) (cover : FnI) : List Item :=
  [some (.mov 64 .r15 (.r .rax)), some (.mov 64 .r14 (.r .rax)), some (.mov 32 .r12 (.i 0)), some (.mov 32 .r13 (.i 0)),
   some (.big .rbx (2 ^ 46)), some (.mov 64 .rdi (.r .rbx)), some (.mov 32 .rax (.i 22)), none,
   some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .ne (c + 69)),
   some (.mov 32 .rax (pageAt 0)), some (.cmp 64 (.r .rax) (.i 2)), some (.jcc .b stop),
   some (.mov 32 .rax (pageAt 4)), some (.cmp 64 (.r .rax) (.i 2)), some (.jcc .b stop),
   some (.cmp 64 (.r .r12) (.r .r14)), some (.jcc .ae (c + 30)), some (.cmp 64 (.r .r13) (.i LIVE)), some (.jcc .ae (c + 30)),
   some (.mov 32 .rax (.i 57)), none, some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e S.kid),
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .ae (c + 45)),
   some (.bin .add .r12 (.i 1)), some (.bin .add .r13 (.i 1)), some (.jmp (c + 16)),
   some (.cmp 64 (.r .r13) (.i 0)), some (.jcc .e (c + 47)), some (.big .rdi (2 ^ 64 - 1)), some (.mov 32 .rsi (.i 0)), some (.mov 32 .rdx (.i 0)),
   some (.mov 32 .r10 (.i 0)), some (.mov 32 .rax (.i 61)), none,
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .ae (c + 43)), some (.bin .sub .r13 (.i 1)), some (.jmp (c + 16)),
   some (.mov 32 .r13 (.i 0)), some (.jmp (c + 16)),
   some (.mov 64 .r14 (.r .r12)), some (.jmp (c + 16)),
   some (.mov 32 .rax (.i SELF))] ++ sayItems ++
  [some (.cmp 64 (.r .rax) (.i 1)), some (.jcc .ne stop),
   some (.mov 32 .rdi (pageAt 0)), some (.big .rsi text), some (.mov 32 .rdx (.i 256)), some (.mov 32 .rax (.i 0)), none,
   some (.cmp 64 (.r .rax) (.i 257)), some (.jcc .ae stop), some (.mov 64 .rdi (.r .r12)), some (.mov 64 .rsi (.r .rax)), some (.call cover.entry),
   some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e S.one),
   some (.big .rbx (2 ^ 46)), some (.mov 32 .rax (.i SELF)), some (.jmp S.head)]

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j c : Nat} {m m₀ m₁ : Mem} {s : Cpu.State} {u u' : Cpu.Mem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {T : Region} {cover : FnI} {G : Nat}
variable {Rn : Run → Prop} [May Rn]

structure Im.Crews (M : Im) (S : ShellAt) (c : Nat) (cover : FnI) : Prop where
  items : M.Items c (S.crewItems c M.quit (M.L.pl .tx 0) cover)
  cover : M.Conv .cover 2 cover
  pcover : M.D.P .cover = Glue.cover

def Pt (M : Im) (gs : List Range) (rs : List ReadEv) (Q : Nat → Cpu.State → Prop) (p : Proc) : Prop :=
  M.pc M.D.back ≠ p.pc ∧ ∃ j s, p = ⟨{ s with pc := M.pc j }, gs, rs, []⟩ ∧ Q j s

instance {Q : Nat → Cpu.State → Prop} : M.Away (Still rs (Pt M gs rs Q)) := ⟨fun _ h => h.1.symm, ⟨fun _ _ h => ⟨h.1, h.2.1, nofun⟩⟩⟩

theorem pt_ok {R : Run → Prop} {Q : Nat → Cpu.State → Prop} {d : R ⟨rs, [], .killed⟩} (hj : M.pc M.D.back ≠ M.pc j) (h : Q j s) :
    (M.X ⟨R, Pt M gs rs Q⟩ gs rs [] d).Sf n j s := hand_ok d ⟨hj, _, _, rfl, h⟩

theorem Im.Ok.call_pc (hM : M.Ok) (h : M.Items j [none]) : M.pc M.D.back ≠ M.pc j := fun e => by
  obtain ⟨_, _, f, -⟩ := hM.code (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) rfl rfl rfl _ _ hM.ret
  have f : Cpu.fetch M.img M.e (M.pc M.D.back) = _ := f
  rw [e, show Cpu.fetch M.img M.e (M.pc j) = _ from (h 0 none rfl).1] at f
  simp at f

theorem Im.Ok.pc_ne (hM : M.Ok) {x : I} (h : At (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) j x) (hx : ∀ rel rel', x.ins rel ≠ I.ret.ins rel') :
    M.pc M.D.back ≠ M.pc j := fun e => by
  obtain ⟨_, _, f, -⟩ := hM.code (M.X ⟨fun _ => True, fun _ => False⟩ [] [] [] trivial) rfl rfl rfl _ _ hM.ret
  obtain ⟨_, _, f', -⟩ := h
  have f : Cpu.fetch M.img M.e (M.pc M.D.back) = _ := f
  have f' : Cpu.fetch M.img M.e (M.pc j) = _ := f'
  rw [e, f'] at f
  exact hx _ _ (Cpu.Fetched.op.inj (Option.some.inj f)).1

theorem seg {D : Nat → List ReadEv → Prop} {kids : Nat} {g : Heard} (Q : Nat → Cpu.State → Prop)
    (run : ∀ n, (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf n j s)
    (next : ∀ m ≤ n, ∀ j s, Q j s → Boss M.img M.e Rn D rs m kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩) :
    Boss M.img M.e Rn D rs n kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩ :=
  .of_safe (H := Pt M gs rs Q) (run n) fun m hm _ ⟨_, j, s, h, hq⟩ => h ▸ next m hm j s hq

theorem call_boss {D : Nat → List ReadEv → Prop} {kids : Nat} {g : Heard} (sys : M.Items j [none])
    (h : ∀ m, n = m + 1 → Call M.img M.e D (Boss M.img M.e Rn D rs m) kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩) :
    Boss M.img M.e Rn D rs n kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩ := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨⟨rfl, rfl, nofun⟩, .inr (.inl ⟨(sys 0 none rfl).1, h n rfl⟩)⟩

theorem has_le {u : Cpu.Mem} : ∀ {l : Bytes} {a : Addr}, Cpu.Has u a l → Has u a l.length (Cpu.le l)
  | [], _, _ => ⟨Nat.one_pos, nofun⟩
  | b :: l, a, h => by
    have h0 := has_byte.mpr ((congrArg u (plus_zero a)).symm.trans (h 0 (Nat.succ_pos _)))
    have := h0.join (has_le (l := l) (a := a.plus 1) fun i hi => by rw [plus_plus, Nat.add_comm]; exact h (i + 1) (Nat.succ_lt_succ hi))
    rwa [Nat.pow_one, Nat.mul_comm, Nat.add_comm 1] at this

theorem Stand.page_write (hM : M.Ok) (hs : Stand M M.Idle m s) {bs : Bytes} (hb : bs.length = 8) {s' : Cpu.State} (hm : s'.mem = Cpu.fill s.mem AREA bs) (hp : V s' .rsp = V s .rsp) :
    Stand M M.Idle m s' ∧ Has s'.mem (AREA.plus 0) 4 (Cpu.le (bs.take 4)) ∧ Has s'.mem (AREA.plus 4) 4 (Cpu.le (bs.drop 4)) := by
  have so : SameOut s.mem s'.mem := hm ▸ .fill (by omega)
  have q1 := hM.room; have q2 := hM.high; have q3 := hM.sp_nat
  have q4 : M.sp = M.K.top + 8 := rfl
  have part : ∀ (k : Nat) (l : Bytes), l.length = 4 → (∀ i < 4, bs[k + i]? = l[i]?) → k + 4 ≤ 8 → Has s'.mem (AREA.plus k) 4 (Cpu.le l) := fun k l hl h hk =>
    hl ▸ has_le fun i hi => by
      rw [plus_plus, hm, Cpu.fill, sub_plus _ (by omega), if_pos (by omega)]; exact h i (by omega)
  exact ⟨⟨hp.trans hs.sp, hs.mem.page hM so, fun a x y => by rw [so a (low_out (by omega))]; exact hs.kn a x y,
    (idle_paged hM).keep so (fun x hx => hm ▸ fill_known (hs.far.1.2 x hx)) hs.far⟩,
    part 0 _ (by simp [hb]) (fun i hi => by rw [Nat.zero_add, List.getElem?_take, if_pos hi]) (by decide), part 4 _ (by simp [hb]) (fun i hi => by rw [List.getElem?_drop]) (by decide)⟩

end Soulgem.C
