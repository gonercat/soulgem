import Soulgem.Image.CodeLink
import Soulgem.Machine.CrewMem

/-! Steps of the start code: one instruction, a call of a checked function, unproved code, a read of the input. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)

abbrev Item := Option I

structure Im where
  img : Bytes
  e : Elf
  off : Nat → Nat
  K : Stack
  D : Prg

def Im.quit (M : Im) : Nat := M.D.quit
def Im.L (M : Im) : Lay := M.D.L

def Im.sp (M : Im) : Nat := M.K.top + 8

def Im.pc (M : Im) (i : Nat) : Cpu.Word := M.e.addr (M.off i)

def Im.guard (M : Im) : Range := ⟨.ofNat 64 (M.K.bot - guardLen), guardLen⟩

structure Im.Guards (M : Im) (gs : List Range) : Prop where
  mem : M.guard ∈ gs
  whole : torn ∉ gs

abbrev Im.X (M : Im) (R : Ends) (gs : List Range) (rs : List ReadEv) (out : Bytes) (d : R.run ⟨rs, out, .killed⟩) : Ctx :=
  ⟨M.img, M.e, R, M.off, gs, rs, out, d⟩

def Im.Items (M : Im) (j : Nat) (l : List Item) : Prop := ∀ k it, l[k]? = some it →
  match it with
  | none => Cpu.fetch M.img M.e (M.pc (j + k)) = some Cpu.Fetched.syscall ∧ M.pc (j + k) + 2 = M.pc (j + k + 1)
  | some c => ∀ R gs rs out d, At (M.X R gs rs out d) (j + k) c

/-- Ends the program with `c`; a failed call is made again. `j`: the first instruction. -/
def exitAt (j c : Nat) : List Item := [some (.mov 32 .rdi (.i c)), some (.mov 32 .rax (.i 231)), none, some (.jmp j)]

/-- The cell in which the loader says that the file has a fault. -/
def FLAWED : Nat := 261

/-- A refusal in a checked function lands here. The cell at the first `rsp` is 0 if none is left; then the program ends, with 1 if the file has a fault. -/
def Im.halt (M : Im) : List Item := [some (.big .rsp M.sp), some (.mov 64 .rdi (.sl 0)), some (.cmp 64 (.r .rdi) (.i 0)),
  some (.jcc .ne (M.D.stop + 9)), some (.big .rbx (M.L.pl .gl FLAWED)), some (.mov 64 .rax (.m ⟨.rbx, none, 0⟩)), some (.cmp 64 (.r .rax) (.i 1)),
  some (.jcc .e (M.quit + 4)), some (.jmp M.quit)]

structure Im.Ok (M : Im) : Prop where
  elf : elf? M.img = some M.e
  text : M.e.base.toNat + M.img.length ≤ M.K.bot
  L : M.L.Ok
  K : M.K.Ok
  size : M.K.bot ≤ M.K.top
  room : M.K.top + 24 ≤ M.L.lo
  high : M.L.hi ≤ 2 ^ 46
  code : ∀ X : Ctx, X.img = M.img → X.e = M.e → X.off = M.off → ∀ i c, M.D.code i = some c → At X i c
  checked : Checked M.D
  stop : M.Items M.D.stop M.halt
  quit : M.Items M.quit (exitAt M.quit 2)
  bad : M.Items (M.quit + 4) (exitAt (M.quit + 4) 1)
  ret : M.D.code M.D.back = some .ret

variable {M : Im} {E : Ends} {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m : Mem} {s : Cpu.State}

theorem Im.Items.app {a b : List Item} (h : M.Items j (a ++ b)) : M.Items j a ∧ M.Items (j + a.length) b := by
  refine ⟨fun k it hk => h k it ?_, fun k it hk => ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk
  · have := h (a.length + k) it (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk)
    rwa [← Nat.add_assoc] at this

theorem Im.Items.to {l : List Item} (h : M.Items j l) (k : Nat) {c : I} (hk : l[k]? = some (some c)) : At (M.X E gs rs out d) (j + k) c :=
  h k _ hk _ _ _ _ _

def Im.G (M : Im) (X : Ctx) : Glob := ⟨X, M.L, M.K⟩

theorem Im.Ok.G (h : M.Ok) {X : Ctx} (hg : M.Guards X.gs) : (M.G X).Ok :=
  ⟨h.L, h.K, by have := h.room; show M.K.top + 8 ≤ M.L.lo; omega, hg.mem⟩

/-- Where the program may be killed, it may end with 2. -/
class May (R : Run → Prop) : Prop where
  two : ∀ rs out, R ⟨rs, out, .killed⟩ → R ⟨rs, out, .code 2⟩

class Im.Away (M : Im) (E : Ends) : Prop where
  out : ∀ p, E.hand p → p.pc ≠ M.pc M.D.back
  may : May E.run

instance {R : Run → Prop} [r : May R] : M.Away ⟨R, fun _ => False⟩ := ⟨fun _ h => h.elim, r⟩

theorem res_ok (hM : M.Items j [none]) {u : Cpu.Mem} {q' : Proc} {a : Cpu.Word} (h : Resumes ⟨{ s with pc := M.pc j }, gs, rs, out⟩ q' a u) :
    ∃ s', q' = ⟨{ s' with pc := M.pc (j + 1) }, gs, rs, out⟩ ∧ s'.mem = u ∧ V s' .rax = a.toNat ∧ ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r := by
  obtain ⟨_, ⟨rcx, r11, st, rfl⟩, rfl⟩ := h
  refine ⟨⟨fun r => if r = 0 then a else if r = 1 then rcx else if r = 11 then r11 else s.reg r, st, u, 0⟩, ?_, rfl, rfl, fun r h1 h2 h3 => by cases r <;> first | rfl | contradiction⟩
  rw [← show _ = M.pc (j + 1) from (hM 0 none rfl).2]; rfl

theorem Im.Items.call {l : List Item} (h : M.Items j l) (k : Nat) (hk : l[k]? = some none) : M.Items (j + k) [none] := fun i it hi => by
  cases i with
  | zero => exact h k it (hk.trans hi)
  | succ i => cases hi

theorem exit_ok {j c : Nat} (hc : M.Items j (exitAt j c)) (h8 : c < 256) (hg : c = 0 → torn ∉ gs) (h : E.run ⟨rs, out, .code c⟩) : ∀ (n : Nat) (s : Cpu.State), (M.X E gs rs out d).Sf n j s
  | 0, _ => trivial
  | n + 1, s => by
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_mov (.inl rfl) (hc.to 0 rfl) (v := c) ⟨by omega, rfl⟩ (fun _ => ?_) (by show c < 2 ^ 32; omega)
    refine s_mov (.inl rfl) (hc.to 1 rfl) (v := 231) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    have e : c = (BitVec.ofNat 64 c).toNat % 256 := by rw [BitVec.toNat_ofNat]; omega
    refine Safe.exit (hc 2 none rfl).1 d rfl (cast (congrArg (fun k => E.run ⟨rs, out, .code k⟩) e) h) (fun h => hg (e.trans h)) fun v p' _ ha => ?_
    obtain ⟨_, rfl, -⟩ := res_ok (hc.call 2 rfl) ha
    exact s_jmp (hc.to 3 rfl) (exit_ok hc h8 hg h n _)

theorem Im.Ok.D (h : M.Ok) (E gs rs out d) [w : M.Away E] : M.D.Ok (M.G (M.X E gs rs out d)) :=
  ⟨rfl, h.code _ rfl rfl rfl, fun _ hh => w.out _ hh rfl, exit_ok h.quit (by decide) nofun (w.may.two _ _ d)⟩

theorem Im.Ok.away (h : M.Ok) {R : Run → Prop} [r : May R] {J : Proc → Prop} (hc : At (M.X E gs rs out d) i (.big .rsp M.sp)) :
    M.Away ⟨R, fun p => p.pc = M.pc i ∧ J p⟩ := ⟨fun p hp e => by
  obtain ⟨l1, r1, f1, -⟩ := hc
  obtain ⟨l2, r2, f2, -⟩ := h.code (M.X E gs rs out d) rfl rfl rfl _ _ h.ret
  have e : M.pc i = M.pc M.D.back := hp.1.symm.trans e
  have f1 : Cpu.fetch M.img M.e (M.pc i) = _ := f1
  have f2 : Cpu.fetch M.img M.e (M.pc M.D.back) = _ := f2
  rw [e, f2] at f1
  simp [I.ins] at f1, r⟩

variable [M.Away E]

theorem ofNat_nat {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := num h

structure Stand (M : Im) (A : Cpu.Mem → Prop) (m : Mem) (s : Cpu.State) : Prop where
  sp : V s .rsp = M.sp
  mem : Holds M.L m s.mem
  kn : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → (s.mem a).isSome
  far : A s.mem

def Im.Clear (M : Im) (A : Cpu.Mem → Prop) : Prop :=
  ∀ d d', (∀ a : Addr, M.K.top + 8 ≤ a.toNat → ¬ (M.L.lo ≤ a.toNat ∧ a.toNat < M.L.hi) → d' a = d a) → A d → A d'

theorem Im.Clear.far {A : Cpu.Mem → Prop} (h : M.Clear A) (X : Ctx) : Far (M.G X) A :=
  fun _ _ e => h _ _ fun a x y => e a (by show M.K.top ≤ a.toNat; omega) y

variable {A : Cpu.Mem → Prop}

theorem Stand.put (h : Stand M A m s) {r : Gpr} {v : BitVec 64} {st : Cpu.Flags} (hr : r ≠ .rsp) : Stand M A m (put s r v st) := by
  refine ⟨?_, h.mem, h.kn, h.far⟩
  unfold V; rw [get_put, if_neg (Ne.symm hr)]; exact h.sp

theorem Stand.flags (h : Stand M A m s) {st : Cpu.Flags} : Stand M A m { s with flags := st } := ⟨h.sp, h.mem, h.kn, h.far⟩

theorem V_put {r r' : Gpr} {v : BitVec 64} {st : Cpu.Flags} : V (Ops.put s r v st) r' = if r' = r then v.toNat else V s r' := by
  unfold V; rw [get_put]; split <;> rfl

theorem reg_val (s : Cpu.State) (r : Gpr) : Opd.val 64 s (V s r) (.r r) := Nat.mod_eq_of_lt (s.get r).isLt

theorem reg_nat (s : Cpu.State) (r : Gpr) : BitVec.ofNat 64 (V s r) = s.get r := by rw [V, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem push_ok (hM : M.Ok) {ra : Cpu.Word} (hs : V s .rsp = M.sp) (hm : Holds M.L m s.mem)
    (hk : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → (s.mem a).isSome) :
    let s' := poke s.mem (s.get .rsp - 8) 8 ra.toNat
    (s.get .rsp - 8).toNat = M.K.top ∧
      Holds M.L m s' ∧ (∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → (s' a).isSome) ∧
      (∀ a : Addr, M.K.top + 8 ≤ a.toNat → s' a = s.mem a) ∧ Has s' (.ofNat 64 M.K.top) 8 ra.toNat := by
  have hs : (s.get .rsp).toNat = M.K.top + 8 := hs
  have h1 := hM.room; have h2 := hM.high; have h4 := hM.size
  have h3 := (hM.L.bound .nd 0 (by decide))
  have hq : (s.get .rsp - 8).toNat = M.K.top := by
    rw [BitVec.toNat_sub, hs]; show (2 ^ 64 - 8 + (M.K.top + 8)) % 2 ^ 64 = _; omega
  have hq' : s.get .rsp - 8 = BitVec.ofNat 64 M.K.top := by rw [← hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨hq, fun c i hi => ?_, fun a x y => isSome_poke.trans (hk a x y), fun a x => poke_other (by omega) (by omega), ?_⟩
  · obtain ⟨b1, b2⟩ := hM.L.bound c i hi
    have : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
    exact Has.other (hm c i hi) (by omega) (by omega) (by omega)
  · rw [← hq']
    exact .poke (fun i hi => hk _ (by rw [toNat_plus] <;> omega) (by rw [toNat_plus] <;> omega)) (by decide) ra.isLt

theorem quit_ok (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) {j : Nat} (hc : M.Items j (exitAt j 2)) (n : Nat) (s : Cpu.State) :
    (M.X E gs rs out d).Sf n j s := exit_ok hc (by decide) nofun (quit _ nofun) n s

def Im.Over (M : Im) (A : Cpu.Mem → Prop) : Cpu.Mem → Prop := fun u => A u ∧ ∀ a : Addr, M.K.top ≤ a.toNat → a.toNat < M.K.top + 8 → (u a).isSome

theorem call_fn (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) {f : Fn} {F : FnI} (hF : M.D.fn f = some F)
    (hc : At (M.X E gs rs out d) i (.call F.entry)) (as : List Nat) (hl : as.length = F.n) (ha : ∀ p ∈ F.par, p.1 ≠ .rsp ∧ V s p.1 = as.getD p.2 0)
    (stop : ∀ n m' s, Ev M.D.P (M.D.P f) m (R.args as) (.stop m') → Holds M.L m' s.mem → M.Over A s.mem → Kn (M.G (M.X E gs rs out d)) s.mem → (M.X E gs rs out d).Sf n M.D.stop s)
    (k : ∀ m' l' s', Ev M.D.P (M.D.P f) m (R.args as) (.go m' l') → Stand M A m' s' → V s' F.res = l' 0 →
      (∀ r ∈ F.keep, r ≠ .rsp → V s' r = V s r) → (M.X E gs rs out d).Sf n (i + 1) s') : (M.X E gs rs out d).Sf n i s := by
  let X := M.X E gs rs out d
  refine (Ctx.Sf.mono (n := n + 2) ?_ (by omega))
  obtain ⟨p2, p3, p4, p5, p6⟩ := push_ok hM (ra := X.pc (i + 1)) hs.sp hs.mem hs.kn
  refine s_call hc fun _ st => ?_
  have hsp : V (put { s with mem := poke s.mem (s.get .rsp - 8) 8 (X.pc (i + 1)).toNat } .rsp (s.get .rsp - 8) st) .rsp = M.K.top := by
    rw [V_put, ite_eq_left rfl]; exact p2
  refine contract_ok (hM.G hg) (hM.D ..) hM.checked n f F hF ⟨M.K.top, _, _, X.pc (i + 1)⟩ m as _ ⟨hM.size, Nat.le_refl _, p6⟩ hsp rfl rfl p3
    (fun a x y => p4 a x (show _ < M.K.top + 8 by have : a.toNat < M.K.top := y; omega)) hl (fun q hq => ?_) (fun m' l' s' hev he hres hsp' hkeep _ => ?_) fun m' s' hv he => stop _ m' s' hv he.mem ⟨hA _ _ (fun a x y => (he.out a (by show M.K.top ≤ a.toNat; omega) y).trans (p5 a x)) hs.far, fun a x y => by have := hM.room; rw [he.out a x (by show ¬ (M.L.lo ≤ _ ∧ _); omega)]; exact p4 a (Nat.le_trans hM.size x) y⟩ he.kn
  · rw [V_put, ite_eq_right (ha q hq).1]; exact (ha q hq).2
  · refine k m' l' s' hev ⟨hsp', he.mem, fun a x y => ?_, ?_⟩ hres fun r hr hr' => ?_
    · by_cases h : a.toNat < M.K.top
      · exact he.kn a x h
      · have := hM.room
        rw [he.out a (Nat.not_lt.mp h) (by show ¬ (M.L.lo ≤ _ ∧ _); omega)]; exact p4 a x y
    · exact hA _ _ (fun a x y => (he.out a (by show M.K.top ≤ a.toNat; omega) y).trans (p5 a x)) hs.far
    · unfold V; rw [hkeep r hr]
      show V (put _ _ _ _) r = _
      rw [V_put, ite_eq_right hr']; rfl

/-- Memories that calls of `ops` lead to. After a call that refused, `again` puts the tables in order. -/
inductive Reach (P : Fn → Stmt) (ops : List Fn) (m : Mem) : Mem → Prop
  | refl : Reach P ops m m
  | call {m₁ m₂ l} (f : Fn) (as : List Nat) (n : Nat) : Reach P ops m m₁ → f ∈ ops →
      (P f).exec P n m₁ (R.args as) = .go m₂ l → Reach P ops m m₂
  | again {m₁ m₂ m₃ l} (f : Fn) (as : List Nat) : Reach P ops m m₁ → f ∈ ops → Ev P (P f) m₁ (R.args as) (.stop m₂) →
      Ev P (P .again) m₂ (R.args []) (.go m₃ l) → Reach P ops m m₃

def Halts (P : Fn → Stmt) (ops : List Fn) (m m₂ : Mem) : Prop := ∃ m₁, ∃ f ∈ ops, ∃ as, Reach P ops m m₁ ∧ Ev P (P f) m₁ (R.args as) (.stop m₂)

structure Im.Search (M : Im) (ops : List Fn) (t no : Nat) (stop : Cpu.Word) (T : Region) : Prop where
  stop : T.stop = stop
  start : T.V (M.pc t) 0
  code : ∀ a d, T.V a d → ∃ i len fall goto, X86.Checked M.img M.e T a d i len fall goto
  ops : ∀ a, T.E a → a = M.pc no ∨ a = M.pc M.quit ∨ ∃ f ∈ ops, ∃ F, M.D.fn f = some F ∧ F.own = true ∧ a = M.pc F.entry
  no : M.Items no [some (.big .rsp M.sp)]

theorem safe_then {img : Bytes} {e : Elf} {E' : Ends} (hr : ∀ x, E'.run x → E.run x) : ∀ {n : Nat} {p : Proc}, Safe img e E' n p →
    (∀ m ≤ n, ∀ q, E'.run q.killed → E'.hand q → Safe img e E m q) → Safe img e E n p
  | 0, _, _, _ => trivial
  | n + 1, p, h, k => h.2.elim (k _ (Nat.le_refl _) p h.1) fun h' => ⟨hr _ h.1, .inr fun _ _ _ hs =>
      have hs := h' _ _ _ ⟨hs.as, fun h x hx => hs.place h x (hr x hx), hs.low.imp (fun h x y hx hy => h x y (hr x hx) (hr y hy)) id, hs.failed⟩
      ⟨hs.1, fun a ha => (hs.2 a ha).mono hr fun _ h => safe_then hr h fun m hm => k m (Nat.le_succ_of_le hm)⟩⟩

theorem Im.Clear.over (hM : M.Ok) (hA : M.Clear A) (X : Ctx) : Far (M.G X) (M.Over A) := fun u v e h =>
  ⟨hA.far X u v e h.1, fun a x y => by
    have := hM.room
    rw [e a x (by show ¬ (M.L.lo ≤ _ ∧ _); omega)]; exact h.2 a x y⟩

theorem enter_ok (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) {t : Nat} {T : Region} {J : Proc → Prop}
    (hc : At (M.X E gs rs out d) i (.call t)) (h1 : T.stop = M.pc (i + 1)) (h2 : T.V (M.pc t) 0)
    (hJ : ∀ p, Held (M.G (M.X E gs rs out d)) (· = m) (M.Over A) p → J p)
    (run : ∀ n p, X86.Out M.K T J p → Safe M.img M.e E n p) : (M.X E gs rs out d).Sf n i s := by
  let X := M.X E gs rs out d
  refine (Ctx.Sf.mono (n := n + 1) ?_ (by omega))
  obtain ⟨p2, p3, p4, p5, p6⟩ := push_ok hM (ra := X.pc (i + 1)) hs.sp hs.mem hs.kn
  refine s_call hc fun _ st => ?_
  have hsp : V (put { s with mem := poke s.mem (s.get .rsp - 8) 8 (X.pc (i + 1)).toNat } .rsp (s.get .rsp - 8) st) .rsp = M.K.top := by
    rw [V_put, ite_eq_left rfl]; exact p2
  refine run n _ (.at 0 (.inl h2) ⟨?_, ?_, by decide, hg.mem, fun a x y => p4 a x (Nat.lt_add_right 8 y), hJ _ ⟨⟨m, rfl, p3⟩,
    ⟨hA _ _ (fun a x _ => p5 a x) hs.far, fun a x y => p4 a (Nat.le_trans hM.size x) y⟩, fun a x y => p4 a x (Nat.lt_add_right 8 y), rfl, rfl, rfl⟩⟩)
  · exact Eq.mpr (congrArg (Rets M.K T _) hsp) (.last (h1 ▸ p6))
  · exact Nat.le_trans hM.size (Nat.le_of_eq hsp.symm)

theorem leave_ok (hM : M.Ok) (hc : At (M.X E gs rs out d) i (.big .rsp M.sp)) {m' : Mem} (hm : Holds M.L m' s.mem)
    (far : M.Over A s.mem) (kn : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top → (s.mem a).isSome)
    (k : ∀ s', Stand M A m' s' → (M.X E gs rs out d).Sf n (i + 1) s') : (M.X E gs rs out d).Sf n i s := by
  refine (s_big (n := n) hc fun st => ?_).mono (Nat.le_succ n)
  refine k _ ⟨?_, hm, fun a x y => ?_, far.1⟩
  · rw [V_put, ite_eq_left rfl]
    have := hM.high; have := hM.room
    have := hM.L.bound .nd 0 (by decide)
    exact ofNat_nat (by show M.K.top + 8 < _; omega)
  · by_cases h : a.toNat < M.K.top
    · exact kn a x h
    · exact far.2 a (Nat.not_lt.mp h) y

/-- A call of unproved code; `rsp` is set again behind it, where it gives up, and where a call refused. -/
theorem search_ok (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) {ops : List Fn} {t no : Nat} {T : Region}
    (hc : M.Items i [some (.call t), some (.big .rsp M.sp)]) (hT : M.Search ops t no (M.pc (i + 1)) T)
    (fail : ∀ m' s', Reach M.D.P ops m m' → Stand M A m' s' → (M.X E gs rs out d).Sf n (no + 1) s')
    (halt : ∀ m' s', Halts M.D.P ops m m' → Stand M A m' s' → (M.X E gs rs out d).Sf n (M.D.stop + 1) s')
    (k : ∀ m' s', Reach M.D.P ops m m' → Stand M A m' s' → (M.X E gs rs out d).Sf n (i + 2) s') : (M.X E gs rs out d).Sf n i s := by
  let J (I : Mem → Prop) : Proc → Prop := Held (M.G (M.X E gs rs out d)) I (M.Over A)
  let H (p : Proc) : Prop := ∃ j I, p.pc = M.pc j ∧ J I p ∧ M.Items j [some (.big .rsp M.sp)] ∧ ∀ m' s', I m' → Stand M A m' s' → (M.X E gs rs out d).Sf n (j + 1) s'
  let E' : Ends := ⟨E.run, H⟩
  have i0 : M.Items (i + 1) [some (.big .rsp M.sp)] := fun k it hk => match k, hk with
    | 0, hk => hc 1 it hk
    | k + 1, hk => by simp at hk
  have s0 : M.Items M.D.stop [some (.big .rsp M.sp)] := (Im.Items.app (a := [_]) (b := _) hM.stop).1
  haveI := (inferInstance : M.Away E).may
  haveI : M.Away E' := ⟨fun p ⟨j, I, h1, h2, h3, _⟩ => (hM.away (E := E) (gs := gs) (d := d) (R := E.run) (J := J I) (h3.to 0 rfl)).out p ⟨h1, h2⟩, this⟩
  suffices h : (M.X E' gs rs out d).Sf n i s from safe_then (E' := E') (E := E) (fun _ h => h) h fun l hl q _ ⟨j, I, h, ⟨⟨m', hr, hm⟩, far, kn, h1, h2, h3⟩, hj, k⟩ => by
    obtain ⟨u, gs', rs', out'⟩ := q
    cases h1; cases h2; cases h3
    refine Ctx.Sf.here (X := M.X E gs rs out d) ?_ h
    exact leave_ok (E := E) (i := j) (d := d) hM (hj.to 0 rfl) hm far kn fun s' h => (k m' s' hr h).mono hl
  have away : ∀ {n p}, H p → Safe M.img M.e E' n p := fun {n p} h => by
    cases n with
    | zero => trivial
    | succ n => exact ⟨let ⟨_, _, _, h', _⟩ := h; by unfold Proc.killed; rw [h'.rs, h'.out]; exact d, .inl h⟩
  refine enter_ok hM hA hg hs (hc.to 0 rfl) hT.stop hT.start (J := Held (M.G (M.X E' gs rs out d)) (Reach M.D.P ops m) (M.Over A))
    (fun p h => ⟨let ⟨_, e, h⟩ := h.mem; ⟨m, .refl, e ▸ h⟩, h.far, h.kn, h.gs, h.rs, h.out⟩) ?_
  exact engine_safe (G := M.G (M.X E' gs rs out d)) (hM.G hg) hM.size (hM.D ..) hM.checked (hA.over hM _) hT.code hT.ops
    (fun f hf m₁ as j m' l' hr he => .call f as j hr hf he)
    (fun n f m₁ as m' s hf hr hv hm far kn => away ⟨_, Halts M.D.P ops m, rfl, ⟨⟨m', ⟨m₁, f, hf, as, hr, hv⟩, hm⟩, far, kn, rfl, rfl, rfl⟩, s0, halt⟩)
    (fun n p hp h => away ⟨_, _, hp, ⟨h.mem, h.far, h.kn, h.gs, h.rs, h.out⟩, hT.no, fail⟩)
    (fun n p hp h => away ⟨_, _, hp.trans hT.stop, ⟨h.mem, h.far, h.kn, h.gs, h.rs, h.out⟩, i0, k⟩)

def fill (m : Mem) (p : Nat) (bs : Bytes) : Mem := fun c j => if c = .tx ∧ p ≤ j ∧ j < p + bs.length then (bs[j - p]?.getD 0).toNat else m c j

theorem fill_other {c : Col} {p : Nat} {bs : Bytes} (h : c ≠ .tx) (i : Nat) : fill m p bs c i = m c i := by simp [fill, h]

theorem cells_tx : cells .tx = 2 ^ 32 + 8 := rfl

theorem Holds.rd {L : Lay} {u : Cpu.Mem} (h : Holds L m u) {c : Col} {i : Nat} (hi : i < 2 ^ 32) : Has u (.ofNat 64 (L.pl c i)) (wd c / 8) (R.rd m c i) := by
  have := h c i (Nat.lt_of_lt_of_le hi (cells_ge c).1)
  rwa [R.rd, Nat.mod_eq_of_lt hi]

theorem has_byte {u : Cpu.Mem} {a : Addr} {b : UInt8} : Has u a 1 b.toNat ↔ u a = some b := by
  have e : byteOf b.toNat 0 = b := UInt8.toNat_inj.mp (by simp [byteOf])
  refine ⟨fun h => ?_, fun h => ⟨b.toNat_lt, fun i hi => ?_⟩⟩
  · have := h.2 0 (by decide); rwa [plus_zero, e] at this
  · obtain rfl : i = 0 := by omega
    rw [plus_zero, h, e]

theorem fill_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) {u : Cpu.Mem} (h : Holds M.L m u) {p : Nat} {bs : Bytes} (hp : p + bs.length ≤ 2 ^ 32) :
    Holds M.L (fill m p bs) (Cpu.fill u (.ofNat 64 (M.L.pl .tx p)) bs) := by
  have hh := hM.high
  have ct := cells_tx
  intro c i hi
  have hb := hM.L.bound c i hi
  have na : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
  have pt : ∀ q, M.L.pl .tx q = M.L.base .tx + q := fun q => by rw [Lay.pl, h1, Nat.one_mul]
  by_cases h0 : bs = []
  · subst h0
    have : fill m p [] = m := by funext c j; simp only [fill, List.length_nil]; rw [ite_eq_right (by omega)]
    rw [this]
    exact (h c i hi).congr fun k hk => if_neg (Nat.not_lt_zero _)
  have hpos := List.length_pos_iff.mpr h0
  have hbp := hM.L.bound .tx p (by omega)
  have np : (BitVec.ofNat 64 (M.L.pl .tx p)).toNat = M.L.pl .tx p := num (by omega)
  by_cases hin : c = .tx ∧ p ≤ i ∧ i < p + bs.length
  · obtain ⟨rfl, h2, h3⟩ := hin
    have e : fill m p bs .tx i % Col.size .tx = (bs[i - p]?.getD 0).toNat := by
      simp only [fill]
      rw [ite_eq_left ⟨trivial, h2, h3⟩]
      exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
    rw [e]
    refine has_byte.mpr ?_
    have : (BitVec.ofNat 64 (M.L.pl .tx i) - BitVec.ofNat 64 (M.L.pl .tx p)).toNat = i - p := by
      rw [BitVec.toNat_sub, na, np]; rw [pt, pt] at *; omega
    unfold Cpu.fill; rw [this, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  · have e : fill m p bs c i % c.size = m c i % c.size := by
      simp only [fill]; rw [ite_eq_right hin]
    rw [e]
    refine (h c i hi).congr fun k hk => ?_
    have nk := toNat_plus (a := BitVec.ofNat 64 (M.L.pl c i)) (i := k) (by omega)
    refine if_neg fun hl => ?_
    rw [BitVec.toNat_sub, nk, na, np] at hl
    have hq : M.L.pl .tx p ≤ M.L.pl c i + k ∧ M.L.pl c i + k < M.L.pl .tx p + bs.length := by omega
    have hw : wd .tx / 8 = 1 := rfl
    obtain ⟨q, hq1, hq2⟩ : ∃ q, q < bs.length ∧ M.L.pl c i + k = M.L.pl .tx (p + q) :=
      ⟨M.L.pl c i + k - M.L.pl .tx p, by omega, by rw [pt (p + _), ← Nat.add_assoc, ← pt p]; omega⟩
    obtain ⟨rfl, e2⟩ := hM.L.apart c i .tx _ hi (show p + q < cells .tx by omega) (by omega) (by omega)
    exact hin ⟨rfl, by omega, by omega⟩

def Beside (L : Lay) (s s' : Cpu.State) : Prop := ∀ a : Addr, ¬ (L.lo ≤ a.toNat ∧ a.toNat < L.hi) → s'.mem a = s.mem a

theorem Stand.beside (hM : M.Ok) (hA : M.Clear A) (h : Stand M A m s) {m' : Mem} {s' : Cpu.State} (hm : Holds M.L m' s'.mem)
    (hb : Beside M.L s s') (hs : V s' .rsp = V s .rsp) : Stand M A m' s' :=
  ⟨hs.trans h.sp, hm, fun a x y => by rw [hb a (by have := hM.room; omega)]; exact h.kn a x y, hA _ _ (fun a _ y => hb a y) h.far⟩

/-- The bytes that a call may write behind `rsi` are cells of `tx`. -/
theorem text_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hs : Holds M.L m s.mem) {p w : Nat} (hp : p + w ≤ 2 ^ 32) (r4 : V s .rdx = w) (r5 : V s .rsi = M.L.pl .tx p) :
    Cpu.Writable M.e s.mem (s.get .rsi) (s.get .rdx).toNat ∧ ∀ bs : Bytes, bs.length ≤ w →
      Holds M.L (fill m p bs) (Cpu.fill s.mem (s.get .rsi) bs) ∧ Beside M.L s { s with mem := Cpu.fill s.mem (s.get .rsi) bs } := by
  have ct := cells_tx
  have hh := hM.high; have hro := hM.room; have hsz := hM.size; have htx := hM.text
  have hb : ∀ q < w, M.L.lo ≤ M.L.pl .tx p + q ∧ M.L.pl .tx p + q + 1 ≤ M.L.hi := fun q hq => by
    have := hM.L.bound .tx (p + q) (by omega)
    rwa [show M.L.pl .tx (p + q) = M.L.pl .tx p + q by simp only [Lay.pl, h1, Nat.one_mul, Nat.add_assoc]] at this
  have ea : s.get .rsi = .ofNat 64 (M.L.pl .tx p) := by rw [← r5, reg_nat]
  have byt : ∀ q < w, ((s.get .rsi).plus q).toNat = M.L.pl .tx p + q := fun q hq => by
    have := hb q hq
    have r5 : (s.get .rsi).toNat = _ := r5
    rw [toNat_plus (by omega), r5]
  rw [show (s.get .rdx).toNat = w from r4]
  refine ⟨⟨fun q hq => ?_, fun q hq ⟨j, hj, h⟩ => ?_⟩, fun bs hl => ⟨by rw [ea]; exact fill_ok hM h1 hs (by omega), fun a ha => if_neg fun h => ?_⟩⟩
  · have h := (hs.rd (c := .tx) (i := p + q) (by omega)).known 0 (by decide)
    rwa [plus_zero, show M.L.pl .tx (p + q) = M.L.pl .tx p + q by simp only [Lay.pl, h1, Nat.one_mul, Nat.add_assoc], BitVec.ofNat_add, ← ea] at h
  · have h := congrArg BitVec.toNat h
    obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
    have hj : j < M.e.size := hj
    have h3 := hb q hq
    have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
    rw [byt q hq, h2] at h
    omega
  · have h2 := byt _ (Nat.lt_of_lt_of_le h hl)
    have h3 := hb _ (Nat.lt_of_lt_of_le h hl)
    rw [plus_sub] at h2
    omega

theorem read_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hs : Holds M.L m s.mem) (hc : M.Items i [none])
    (quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) {o p w : Nat} (hp : p + w ≤ 2 ^ 32)
    (r1 : V s .rax = 17) (r2 : V s .rdi = 0) (r3 : V s .r10 = o) (r4 : V s .rdx = w) (r5 : V s .rsi = M.L.pl .tx p)
    (good : ∀ got rest s', got.length + rest.length ≤ w → Holds M.L (fill m p (got ++ rest)) s'.mem → Beside M.L s s' → V s' .rax = got.length →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E gs (rs ++ [⟨o, w, got⟩]) out (quit _ _ nofun)).Sf n (i + 1) s')
    (bad : ∀ bs s', bs.length ≤ w → Holds M.L (fill m p bs) s'.mem → Beside M.L s s' → 2 ^ 64 - 4095 ≤ V s' .rax → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E gs rs out d).Sf n (i + 1) s') : (M.X E gs rs out d).Sf n i s := by
  obtain ⟨wr, wh⟩ := text_ok hM h1 hs hp r4 r5
  have e4 : (s.get .rdx).toNat = w := r4
  refine Safe.pread (hc 0 none rfl).1 d r1 (BitVec.eq_of_toNat_eq r2) wr
    (fun h => nomatch (h _ _ (quit [] .killed nofun) (quit [⟨0, 0, []⟩] .killed nofun)).1) (fun got rest _ hl h => Safe.mono (Nat.sub_le n 1) ?_) fun bs a _ hl he h => Safe.mono (Nat.sub_le n 1) ?_
  · have hl : got.length + rest.length ≤ w := hl.trans (Nat.le_of_eq r4)
    obtain ⟨w1, w2⟩ := wh (got ++ rest) (by rw [List.length_append]; exact hl)
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok hc h
    have e : ReadEv.mk (s.get .r10).toNat (s.get .rdx).toNat got = ⟨o, w, got⟩ := by rw [show (s.get .r10).toNat = o from r3, e4]
    show Safe _ _ _ _ ⟨_, _, rs ++ [ReadEv.mk (s.get .r10).toNat (s.get .rdx).toNat got], _⟩
    rw [e]
    exact good got rest _ hl (b1 ▸ w1) (fun a ha => (congrFun b1 a).trans (w2 a ha)) (b2.trans (ofNat_nat (by omega))) b3
  · have hl : bs.length ≤ w := hl.trans (Nat.le_of_eq r4)
    obtain ⟨w1, w2⟩ := wh bs hl
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok hc h
    exact bad bs _ hl (b1 ▸ w1) (fun a ha => (congrFun b1 a).trans (w2 a ha)) (b2 ▸ he) b3

def mapCall (stop : Nat) : List Item := [none, some (.cmp 64 (.r .rax) (.r .rdi)), some (.jcc .ne stop)]

def mapped (gs : List Range) (u : Cpu.Mem) (a w : Nat) : (guard : Bool) → List Range × Cpu.Mem
  | true => (⟨.ofNat 64 a, w⟩ :: gs, u)
  | false => (gs, Cpu.fill u (.ofNat 64 a) (List.replicate w 0))

theorem map_ok (hM : M.Ok) (hc : M.Items i (mapCall M.quit)) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    {a w : Nat} {guard : Bool} (hw : 0 < w) (hw' : w % 4096 = 0) (ha : a + w ≤ 2 ^ 47)
    (r1 : V s .rax = 9) (r2 : V s .rdi = a) (r3 : V s .rsi = w) (r4 : V s .rdx = if guard then 0 else 3)
    (r5 : V s .r10 = 0x124022) (r6 : V s .r8 = 0xffffffffffffffff) (r7 : V s .r9 = 0)
    (k : ∀ s', (∀ j < w, s.mem ((BitVec.ofNat 64 a).plus j) = none) →
      s'.mem = (mapped gs s.mem a w guard).2 → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E (mapped gs s.mem a w guard).1 rs out d).Sf n (i + 3) s') : (M.X E gs rs out d).Sf n i s := by
  have test : ∀ (gs' : List Range) (v : BitVec 64) (s' : Cpu.State), V s' .rax = v.toNat → V s' .rdi = a →
      (v.toNat = a → ∀ st, (M.X E gs' rs out d).Sf n (i + 3) { s' with flags := st }) → (M.X E gs' rs out d).Sf n (i + 1) s' := by
    intro gs' v s' h1 h2 h3
    refine Ctx.Sf.mono (n := n + 2) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (a := .r .rax) (u := V s' .rax) (Nat.mod_eq_of_lt (s'.get .rax).isLt) nofun
      (b := .r .rdi) (v := V s' .rdi) (Nat.mod_eq_of_lt (s'.get .rdi).isLt) (s'.get .rax).isLt (s'.get .rdi).isLt fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun _ => quit_ok quit hM.quit n _) fun h => h3 ?_ st
    have h : (!st.zf) = false := h
    rw [hz, h1, h2] at h
    simpa using h
  have e3 : (s.get .rsi).toNat = w := r3
  have e4 : (s.get .rdx).toNat = if guard then 0 else 3 := r4
  have len : (Cpu.State.rsi { s with pc := (M.X E gs rs out d).pc i }).toNat = w := r3
  refine Safe.mmap (hc 0 none rfl).1 d r1 ⟨BitVec.eq_of_toNat_eq r5, BitVec.eq_of_toNat_eq r6, BitVec.eq_of_toNat_eq r7, e3.symm ▸ hw, e3.symm ▸ hw', by
      show (s.get .rdi).toNat + (s.get .rsi).toNat ≤ _; rw [show (s.get .rdi).toNat = a from r2, e3]; exact ha, by
    cases guard
    · exact .inr (BitVec.eq_of_toNat_eq e4)
    · exact .inl (BitVec.eq_of_toNat_eq e4)⟩ (fun v _ he h => Safe.mono (Nat.sub_le n 1) ?_) fun v _ free h => Safe.mono (Nat.sub_le n 1) ?_
  · obtain ⟨s', rfl, -, b2, b3⟩ := res_ok (hc.call 0 rfl) h
    refine test _ v _ b2 ((b3 .rdi nofun nofun nofun).trans r2) fun hv => ?_
    unfold isError at he; omega
  · dsimp only at h free
    rw [len] at h free
    cases guard with
    | true =>
      rw [if_pos (BitVec.eq_of_toNat_eq e4)] at h
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok (hc.call 0 rfl) h
      refine (?_ : (M.X E (⟨v, w⟩ :: gs) rs out d).Sf n (i + 1) s')
      refine test _ v _ b2 ((b3 .rdi nofun nofun nofun).trans r2) fun hv st' => ?_
      obtain rfl : v = .ofNat 64 a := by rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact k _ free b1 b3
    | false =>
      rw [if_neg (show ¬ Cpu.State.rdx { s with pc := (M.X E gs rs out d).pc i } = 0 from fun h => by rw [show s.get .rdx = 0 from h] at e4; exact absurd e4 (by decide))] at h
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok (hc.call 0 rfl) h
      refine test _ v _ b2 ((b3 .rdi nofun nofun nofun).trans r2) fun hv st' => ?_
      obtain rfl : v = .ofNat 64 a := by rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact k _ free b1 b3

end Soulgem.C
