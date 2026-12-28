import Soulgem.Image.Kid
import Soulgem.Image.Loader

/-! The first process starts a worker per group, reads its byte, and does the groups left. -/

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Call Heard Still Parts Working)
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA SameOut low_out)

def LIVE : Nat := 8

/-- The place in the page of the process numbers of the workers, 8 bytes each. `wait4` also gives children from before the start. -/
def KIDS : Nat := 1024

/-- `rbx` is the page. Makes the pipe, goes to `no` if that fails. -/
def pipeItems (stop no : Nat) : List Item :=
  [some (.big .rbx (2 ^ 46)), some (.mov 64 .rdi (.r .rbx)), some (.mov 32 .rax (.i 22)), none, some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .ne no),
   some (.mov 32 .rax (pageAt 0)), some (.cmp 64 (.r .rax) (.i 2)), some (.jcc .b stop), some (.mov 32 .rax (pageAt 4)), some (.cmp 64 (.r .rax) (.i 2)), some (.jcc .b stop)]

/-- `h` workers of the first crew are done. The numbers of the present one go on from there: its first number stands in the page, and `r12` counts from it.
`back`: where the first process goes on behind the helpers. -/
def ShellAt.crewItems (S : ShellAt) (c stop text back : Nat) (cover : FnI) : List Item :=
  [some (.mov 32 .r13 (.i 0)), some (.mov 32 .rbp (.i (2 ^ 30))), some (.cmp 64 (.r .rcx) (.i 3)), some (.jcc .e (c + 16))] ++ pipeItems stop (c + 65) ++
  [some (.cmp 64 (.r .r12) (.r .r14)), some (.jcc .ae (c + 30)), some (.cmp 64 (.r .r13) (.i LIVE)), some (.jcc .ae (c + 30)),
   some (.mov 32 .rax (.i 57)), none, some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e S.kid),
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .ae (c + 45)),
   some (.bin .add .r12 (.i 1)), some (.bin .add .r13 (.i 1)), some (.jmp (c + 79)),
   some (.cmp 64 (.r .r13) (.i 0)), some (.jcc .e (c + 47)), some (.big .rdi (2 ^ 64 - 1)), some (.mov 32 .rsi (.i 0)), some (.mov 32 .rdx (.i 0)),
   some (.mov 32 .r10 (.i 0)), some (.mov 32 .rax (.i 61)), none,
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .ae (c + 43)), some (.mov 32 .rcx (.i 0)), some (.jmp (c + 81)),
   some (.mov 32 .r13 (.i 0)), some (.jmp (c + 16)),
   some (.mov 64 .r14 (.r .r12)), some (.jmp (c + 16)),
   some (.mov 32 .rax (.i SELF))] ++ sayItems ++
  [some (.cmp 64 (.r .rax) (.i 1)), some (.jcc .ne stop),
   some (.mov 32 .rdi (pageAt 0)), some (.big .rsi text), some (.mov 32 .rdx (.i 256)), some (.mov 32 .rax (.i 0)), none,
   some (.cmp 64 (.r .rax) (.i 257)), some (.jcc .ae stop), some (.mov 64 .r13 (.r .rax)),
   some (.mov 64 .rdi (pageAt 40)), some (.shi true .rdi 8), some (.bin .add .rdi (.r .r12)), some (.mov 64 .rsi (.r .r13)), some (.call cover.entry),
   some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e S.one), some (.cmp 64 (.r .r15) (.i GATHER)), some (.jcc .e back), some (.bin .sub .rax (.i 1)), some (.mov 64 .r12 (.r .rax)),
   some (.big .rbx (2 ^ 46)), some (.mov 32 .rax (.i SELF)), some (.jmp S.head),
   some (.st 64 (.m ⟨.rbx, some (.r12, 64), KIDS - 8⟩) (.r .rax)), some (.jmp (c + 16)),
   some (.cmp 64 (.r .rcx) (.r .r12)), some (.jcc .ae (c + 90)), some (.mov 64 .rdx (.m ⟨.rbx, some (.rcx, 64), KIDS⟩)),
   some (.cmp 64 (.r .rdx) (.r .rax)), some (.jcc .e (c + 88)), some (.bin .add .rcx (.i 1)), some (.jmp (c + 81)),
   some (.bin .sub .r13 (.i 1)), some (.jmp (c + 16)),
   some (.cmp 64 (.r .rbp) (.i 0)), some (.jcc .e (c + 43)), some (.bin .sub .rbp (.i 1)), some (.jmp (c + 16))]

/-- Before `crewItems` at `c`: `rax` is the number of groups, the page has the number of helpers and the stage. One group needs no worker. -/
def startItems (c : Nat) : List Item :=
  [some (.big .rbx (2 ^ 46)), some (.mov 64 .rcx (pageAt 48)), some (.mov 64 .r15 (.r .rax)), some (.mov 64 .r14 (.r .rax)), some (.mov 64 .r12 (pageAt 40)), some (.bin .add .r14 (.r .r12)),
   some (.cmp 64 (.r .r15) (.i 1)), some (.jcc .ne c), some (.mov 32 .r13 (.i 0)), some (.jmp (c + 65))]

/-- Makes the pipe and the file and starts the helpers, then goes back to the loader at `load`. -/
def helpItems (h load stop : Nat) : List Item :=
  pipeItems stop (h + 45) ++
  [some (.mov 32 .r15 (.i 3)), some (.mov 64 .rdi (.r .rbx)), some (.bin .add .rdi (.i 56)), some (.mov 32 .rsi (.i 0)), some (.mov 32 .rax (.i 319)), none,
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .ae (h + 46)), some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e (h + 46)), some (.mov 64 .r14 (.r .rax)),
   some (.cmp 64 (.r .r13) (.i HELPERS)), some (.jcc .ae (h + 36)), some (.mov 32 .rax (.i 57)), none, some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e (h + 39)),
   some (.big .rdx (2 ^ 64 - 4095)), some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .ae (h + 36)), some (.bin .add .r13 (.i 1)), some (.st 64 (.m ⟨.rbx, some (.r13, 64), KIDS - 8⟩) (.r .rax)), some (.jmp (h + 24)),
   some (.mov 32 .r15 (.i 2)), some (.mov 64 .rdi (.r .r13)), some (.jmp load),
   some (.st 64 (pageAt 32) (.r .r13)), some (.st 64 (.sl 0) (.i HELPING)), some (.mov 32 .r15 (.i 1)), some (.mov 64 .rdi (.r .r13)), some (.bin .add .rdi (.i 32)), some (.jmp load),
   some (.mov 32 .r15 (.i 4)), some (.mov 32 .rdi (.i ALONE)), some (.jmp load)]

/-- The loader has nothing to ask. A helper says its number, as it does after a stop, at `z + 2`. While helpers work, the first process closes the file, waits for them in the crew at `c`,
and goes back to the loader. Else the program goes on behind these items. -/
def doneItems (z c say load : Nat) : List Item :=
  [some (.cmp 64 (.r .r15) (.i 1)), some (.jcc .ne (z + 5)), some (.big .rbx (2 ^ 46)), some (.mov 64 .rax (pageAt 32)), some (.jmp say),
   some (.cmp 64 (.r .r15) (.i 2)), some (.jcc .ne (z + 23)), some (.mov 64 .rdi (.r .r14)), some (.mov 32 .rax (.i 3)), none,
   some (.big .rbx (2 ^ 46)), some (.mov 64 .r12 (.r .r13)), some (.mov 64 .r14 (.r .r13)), some (.mov 32 .r15 (.i GATHER)), some (.mov 32 .rbp (.i (2 ^ 30))),
   some (.mov 32 .rax (.i 0)), some (.st 64 (pageAt 40) (.r .rax)), some (.jmp (c + 16)),
   some (.mov 64 .r13 (.r .r12)), some (.mov 32 .r15 (.i 3)), some (.mov 32 .r14 (.i 0)), some (.mov 32 .rdi (.i 1)), some (.jmp load)]

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {i j c : Nat} {m m₀ m₁ : Mem} {s : Cpu.State} {u u' : Cpu.Mem} {S : ShellAt} {W : WorkAt} {ops : List Fn} {cover : FnI} {G : Nat}
variable {D : Nat → List ReadEv → Prop} {K : Nat → Heard → Proc → Prop}

structure Im.Crews (M : Im) (S : ShellAt) (c back : Nat) (cover : FnI) : Prop where
  items : M.Items c (S.crewItems c M.quit (M.L.pl .tx 0) back cover)
  cover : M.Conv .cover 2 cover
  pcover : M.D.P .cover = Glue.cover

def Pt (M : Im) (gs : List Range) (rs : List ReadEv) (Q : Nat → Cpu.State → Prop) (p : Proc) : Prop :=
  M.pc M.D.back ≠ p.pc ∧ ∃ j s, p = ⟨{ s with pc := M.pc j }, gs, rs, []⟩ ∧ Q j s

instance {Q : Nat → Cpu.State → Prop} : M.Away (Still rs (Pt M gs rs Q)) := ⟨fun _ h => h.1.symm, ⟨fun _ _ h => ⟨h.1, h.2.1, nofun⟩⟩⟩

theorem pt_ok {R : Run → Prop} {Q : Nat → Cpu.State → Prop} {d : R ⟨rs, [], .killed⟩} (hj : M.pc M.D.back ≠ M.pc j) (h : Q j s) :
    (M.X ⟨R, Pt M gs rs Q⟩ gs rs [] d).Sf j s := hand_ok d ⟨hj, _, _, rfl, h⟩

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

theorem seg {kids : Nat} {g : Heard} (Q : Nat → Cpu.State → Prop)
    (run : (M.X (Still rs (Pt M gs rs Q)) gs rs [] ⟨rfl, rfl, nofun⟩).Sf j s)
    (next : ∀ j s, Q j s → Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩) :
    Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩ :=
  .of_safe (H := Pt M gs rs Q) run fun _ ⟨_, j, s, h, hq⟩ => h ▸ next j s hq

theorem call_boss {kids : Nat} {g : Heard} (sys : M.Items j [none])
    (h : Call M.img M.e D (Boss M.img M.e D K rs) kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩) :
    Boss M.img M.e D K rs kids g ⟨{ s with pc := M.pc j }, gs, rs, []⟩ :=
  .mk ⟨rfl, rfl, nofun⟩ (.inr (.inl ⟨(sys 0 none rfl).1, h⟩))

theorem has_le {u : Cpu.Mem} : ∀ {l : Bytes} {a : Addr}, Cpu.Has u a l → Has u a l.length (Cpu.le l)
  | [], _, _ => ⟨Nat.one_pos, nofun⟩
  | b :: l, a, h => by
    have h0 := has_byte.mpr ((congrArg u (plus_zero a)).symm.trans (h 0 (Nat.succ_pos _)))
    have := h0.join (has_le (l := l) (a := a.plus 1) fun i hi => by rw [plus_plus, Nat.add_comm]; exact h (i + 1) (Nat.succ_lt_succ hi))
    rwa [Nat.pow_one, Nat.mul_comm, Nat.add_comm 1] at this

theorem Stand.page_write (hM : M.Ok) (hs : Stand M M.Idle m s) {bs : Bytes} (hb : bs.length = 8) {s' : Cpu.State} (hm : s'.mem = Cpu.fill s.mem AREA bs) (hp : V s' .rsp = V s .rsp) :
    Stand M M.Idle m s' ∧ Has s'.mem (AREA.plus 0) 4 (Cpu.le (bs.take 4)) ∧ Has s'.mem (AREA.plus 4) 4 (Cpu.le (bs.drop 4)) ∧
      ∀ c w v : Nat, 8 ≤ c → c + w ≤ 4096 → Has s.mem (AREA.plus c) w v → Has s'.mem (AREA.plus c) w v := by
  have so : SameOut s.mem s'.mem := hm ▸ .fill (by omega)
  have q1 := hM.room; have q2 := hM.high; have q3 := hM.sp_nat
  have q4 : M.sp = M.K.top + 8 := rfl
  have part : ∀ (k : Nat) (l : Bytes), l.length = 4 → (∀ i < 4, bs[k + i]? = l[i]?) → k + 4 ≤ 8 → Has s'.mem (AREA.plus k) 4 (Cpu.le l) := fun k l hl h hk =>
    hl ▸ has_le fun i hi => by
      rw [plus_plus, hm, Cpu.fill, sub_plus _ (by omega), if_pos (by omega)]; exact h i (by omega)
  exact ⟨⟨hp.trans hs.sp, hs.mem.page hM so, fun a x y => by rw [so a (low_out (by omega))]; exact hs.kn a x y,
    (idle_paged hM).keep so (fun x hx => hm ▸ fill_known (hs.far.1.2 x hx)) hs.far⟩,
    part 0 _ (by simp [hb]) (fun i hi => by rw [Nat.zero_add, List.getElem?_take, if_pos hi]) (by decide), part 4 _ (by simp [hb]) (fun i hi => by rw [List.getElem?_drop]) (by decide),
    fun c w v h1 h2 h => h.congr fun k hk => by rw [plus_plus, hm, Cpu.fill, sub_plus _ (by omega), if_neg (by omega)]⟩

end Soulgem.C
