import Soulgem.Image.CodeLink
import Soulgem.Machine.CrewPrint
import Soulgem.Machine.IsoCheck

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

def Im.pc (M : Im) (i : Nat) : Int64 := M.e.addr (M.off i)

def Im.guard (M : Im) : Range := ⟨.ofNat 64 (M.K.bot - guardLen), guardLen⟩

structure Im.Guards (M : Im) (gs : List Range) : Prop where
  mem : M.guard ∈ gs
  whole : torn ∉ gs

abbrev Im.X (M : Im) (R : Ends) (gs : List Range) (rs : List ReadEv) (out : Bytes) (d : R.run ⟨rs, out, .killed⟩) : Ctx :=
  ⟨M.img, M.e, R, M.off, gs, rs, out, d⟩

def Im.Items (M : Im) (j : Nat) (l : List Item) : Prop := ∀ k it, l[k]? = some it →
  match it with
  | none => fetch M.img M.e (M.pc (j + k)) = some Fetched.syscall ∧ M.pc (j + k) + 2 = M.pc (j + k + 1)
  | some c => ∀ R gs rs out d, At (M.X R gs rs out d) (j + k) c

/-- Ends the program with `c`; a failed call is made again. `j`: the first instruction. -/
def exitAt (j c : Nat) : List Item := [some (.mov .W32 .rdi (.i c)), some (.mov .W32 .rax (.i 231)), none, some (.jmp j)]

/-- A refusal in a checked function lands here. The cell at the first `rsp` is 0 if none is left. -/
def Im.halt (M : Im) : List Item := [some (.big .rsp M.sp), some (.mov .W64 .rdi (.sl 0)), some (.cmp .W64 (.r .rdi) (.i 0)), some (.jcc .e M.quit)]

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
  ret : M.D.code M.D.back = some .ret

variable {M : Im} {E : Ends} {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m : Mem} {s : MachineData}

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

theorem exit_ok {j c : Nat} (hc : M.Items j (exitAt j c)) (h8 : c < 256) (hg : c = 0 → torn ∉ gs) (h : E.run ⟨rs, out, .code c⟩) : ∀ (n : Nat) (s : MachineData), (M.X E gs rs out d).Sf n j s
  | 0, _ => trivial
  | n + 1, s => by
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_mov (.inl rfl) (hc.to 0 rfl) (v := c) ⟨by omega, rfl⟩ (fun _ => ?_) (by show c < 2 ^ 32; omega)
    refine s_mov (.inl rfl) (hc.to 1 rfl) (v := 231) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine Safe.syscall (hc 2 none rfl).1 trivial d fun a ha => ?_
    have e : c = (BitVec.ofNat 64 c).toNat % 256 := by rw [BitVec.toNat_ofNat]; omega
    rcases ha with rfl | ⟨h1, h2, -⟩ | ⟨v, p', -, rfl, rcx, r11, st, z, rfl⟩
    · exact cast (congrArg (fun k => E.run ⟨rs, out, .code k⟩) e) h
    · exact absurd h1 (hg (e.trans h2))
    · show Safe _ _ _ _ _ ⟨_, M.pc (j + 2) + 2, gs, rs, out⟩
      rw [(hc 2 none rfl).2]
      exact s_jmp (hc.to 3 rfl) (exit_ok hc h8 hg h n _)

theorem Im.Ok.D (h : M.Ok) (E gs rs out d) [w : M.Away E] : M.D.Ok (M.G (M.X E gs rs out d)) :=
  ⟨rfl, h.code _ rfl rfl rfl, fun _ hh => w.out _ hh rfl, exit_ok h.quit (by decide) nofun (w.may.two _ _ d)⟩

theorem Im.Ok.away (h : M.Ok) {R : Run → Prop} [r : May R] {J : Proc → Prop} (hc : At (M.X E gs rs out d) i (.big .rsp M.sp)) :
    M.Away ⟨R, fun p => p.pc = M.pc i ∧ J p⟩ := ⟨fun p hp e => by
  obtain ⟨l1, r1, f1, -⟩ := hc
  obtain ⟨l2, r2, f2, -⟩ := h.code (M.X E gs rs out d) rfl rfl rfl _ _ h.ret
  have e : M.pc i = M.pc M.D.back := hp.1.symm.trans e
  have f1 : fetch M.img M.e (M.pc i) = _ := f1
  have f2 : fetch M.img M.e (M.pc M.D.back) = _ := f2
  rw [e, f2] at f1
  simp [I.dec, ins] at f1, r⟩

variable [M.Away E]

theorem ofNat_nat {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := num h

structure Stand (M : Im) (A : DataMem → Prop) (m : Mem) (s : MachineData) : Prop where
  sp : V s .rsp = M.sp
  mem : Holds M.L m s.dmem
  kn : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → s.dmem[a]?.isSome
  far : A s.dmem

def Im.Clear (M : Im) (A : DataMem → Prop) : Prop :=
  ∀ d d', (∀ a : Addr, M.K.top + 8 ≤ a.toNat → ¬ (M.L.lo ≤ a.toNat ∧ a.toNat < M.L.hi) → d'[a]? = d[a]?) → A d → A d'

theorem Im.Clear.far {A : DataMem → Prop} (h : M.Clear A) (X : Ctx) : Far (M.G X) A :=
  fun _ _ e => h _ _ fun a x y => e a (by show M.K.top ≤ a.toNat; omega) y

variable {A : DataMem → Prop}

theorem Stand.put (h : Stand M A m s) {r : Reg64} {v : BitVec 64} {st : StatusFlags} (hr : r ≠ .rsp) : Stand M A m (put s r v st) := by
  refine ⟨?_, h.mem, h.kn, h.far⟩
  show ((s.regs.set64 r v).get64 .rsp).toNat = _
  rw [get_set, ite_eq_right (Ne.symm hr)]; exact h.sp

theorem Stand.flags (h : Stand M A m s) {st : StatusFlags} : Stand M A m { s with status := st } := ⟨h.sp, h.mem, h.kn, h.far⟩

theorem V_put {r r' : Reg64} {v : BitVec 64} {st : StatusFlags} : V (Ops.put s r v st) r' = if r' = r then v.toNat else V s r' := by
  show ((s.regs.set64 r v).get64 r').toNat = _
  rw [get_set]; split <;> rfl

theorem push_ok (hM : M.Ok) {ra : Int64} (hs : V s .rsp = M.sp) (hm : Holds M.L m s.dmem)
    (hk : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → s.dmem[a]?.isSome) :
    let s' := s.dmem.storeInt (s.regs.get64 .rsp - 8) 8 ra.toBitVec.toInt
    (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8) 8).isSome ∧ (s.regs.get64 .rsp - 8 : BitVec 64).toNat = M.K.top ∧
      Holds M.L m s' ∧ (∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top + 8 → s'[a]?.isSome) ∧
      (∀ a : Addr, M.K.top + 8 ≤ a.toNat → s'[a]? = s.dmem[a]?) ∧ Has s' (.ofNat 64 M.K.top) 8 ra.toBitVec.toNat := by
  have hs : (s.regs.get64 .rsp).toNat = M.K.top + 8 := hs
  have h1 := hM.room; have h2 := hM.high; have h4 := hM.size
  have h3 := (hM.L.bound .nd 0 (by decide))
  have hq : (s.regs.get64 .rsp - 8 : BitVec 64).toNat = M.K.top := by
    rw [BitVec.toNat_sub, hs]; show (2 ^ 64 - 8 + (M.K.top + 8)) % 2 ^ 64 = _; omega
  have hq' : s.regs.get64 .rsp - 8 = BitVec.ofNat 64 M.K.top := by rw [← hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨loadInt_isSome fun i hi => hk _ ?_ ?_, hq, fun c i hi => ?_, fun a x y => isSome_storeBytes _ _ (hk a x y), fun a x => ?_, ?_⟩
  · rw [toNat_plus (by omega)]; omega
  · rw [toNat_plus (by omega)]; omega
  · obtain ⟨b1, b2⟩ := hM.L.bound c i hi
    have : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
    exact Has.other (hm c i hi) (by omega) (by omega) (by omega)
  · exact stored_other (by omega) (by omega)
  · rw [hq']; exact Has.stored (w := .W64) _ _ _

theorem quit_ok (quit : ∀ x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩) {j : Nat} (hc : M.Items j (exitAt j 2)) (n : Nat) (s : MachineData) :
    (M.X E gs rs out d).Sf n j s := exit_ok hc (by decide) nofun (quit _ (.inr rfl)) n s

def Im.Over (M : Im) (A : DataMem → Prop) : DataMem → Prop := fun u => A u ∧ ∀ a : Addr, M.K.top ≤ a.toNat → a.toNat < M.K.top + 8 → u[a]?.isSome

theorem call_fn (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) {f : Fn} {F : FnI} (hF : M.D.fn f = some F)
    (hc : At (M.X E gs rs out d) i (.call F.entry)) (as : List Nat) (hl : as.length = F.n) (ha : ∀ p ∈ F.par, p.1 ≠ .rsp ∧ V s p.1 = as.getD p.2 0)
    (stop : ∀ n m' s, Ev M.D.P (M.D.P f) m (R.args as) (.stop m') → Holds M.L m' s.dmem → M.Over A s.dmem → Kn (M.G (M.X E gs rs out d)) s.dmem → (M.X E gs rs out d).Sf n M.D.stop s)
    (k : ∀ m' l' s', Ev M.D.P (M.D.P f) m (R.args as) (.go m' l') → Stand M A m' s' → V s' F.res = l' 0 →
      (∀ r ∈ F.keep, r ≠ .rsp → V s' r = V s r) → (M.X E gs rs out d).Sf n (i + 1) s') : (M.X E gs rs out d).Sf n i s := by
  let X := M.X E gs rs out d
  refine (Ctx.Sf.mono (n := n + 2) ?_ (by omega))
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := push_ok hM (ra := X.pc (i + 1)) hs.sp hs.mem hs.kn
  refine s_call hc (fun h => absurd p1 h) fun _ st => ?_
  have hsp : V (put { s with dmem := s.dmem.storeInt (s.regs.get64 .rsp - 8) 8 (X.pc (i + 1)).toBitVec.toInt } .rsp (s.regs.get64 .rsp - 8) st) .rsp = M.K.top := by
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
    · show (s'.regs.get64 r).toNat = _
      rw [hkeep r hr]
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

structure Im.Search (M : Im) (ops : List Fn) (t no : Nat) (stop : Int64) (T : Region) : Prop where
  stop : T.stop = stop
  start : T.V (M.pc t) 0
  code : ∀ a d, T.V a d → ∃ c fall goto, X86.Checked M.img M.e T a d c fall goto
  ops : ∀ a, T.E a → a = M.pc no ∨ a = M.pc M.quit ∨ ∃ f ∈ ops, ∃ F, M.D.fn f = some F ∧ F.own = true ∧ a = M.pc F.entry
  no : M.Items no [some (.big .rsp M.sp)]

theorem word_has {d : DataMem} {r : Nat} {a : Int64} (h : Has d (.ofNat 64 r) 8 a.toBitVec.toNat) : X86.word d r = some a := by
  unfold X86.word
  rw [show d.loadInt (BitVec.ofNat 64 r) 8 = _ from h, Option.map_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem safe_then {img : Bytes} {e : Elf} {E' : Ends} (hr : ∀ x, E'.run x → E.run x) : ∀ {n : Nat} {p : Proc}, Safe img e (fun _ => True) E' n p →
    (∀ m ≤ n, ∀ q, E'.hand q → Safe img e (fun _ => True) E m q) → Safe img e (fun _ => True) E n p
  | 0, _, _, _ => trivial
  | n + 1, p, h, k => by
    rcases h with h | ⟨h1, h2, h3⟩
    · exact k _ (Nat.le_refl _) p h
    · refine .inr ⟨h1, hr _ h2, fun c hc => ?_⟩
      have := h3 c hc
      cases c with
      | live q => exact safe_then hr this fun m hm => k m (Nat.le_succ_of_le hm)
      | ended x => exact hr _ this
      | wild => exact this

theorem Im.Clear.over (hM : M.Ok) (hA : M.Clear A) (X : Ctx) : Far (M.G X) (M.Over A) := fun u v e h =>
  ⟨hA.far X u v e h.1, fun a x y => by
    have := hM.room
    rw [e a x (by show ¬ (M.L.lo ≤ _ ∧ _); omega)]; exact h.2 a x y⟩

theorem enter_ok (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) {t : Nat} {T : Region} {J : Proc → Prop}
    (hc : At (M.X E gs rs out d) i (.call t)) (h1 : T.stop = M.pc (i + 1)) (h2 : T.V (M.pc t) 0)
    (hJ : ∀ p, Held (M.G (M.X E gs rs out d)) (· = m) (M.Over A) p → J p)
    (run : ∀ n p, X86.Out M.K T J p → Safe M.img M.e (fun _ => True) E n p) : (M.X E gs rs out d).Sf n i s := by
  let X := M.X E gs rs out d
  refine (Ctx.Sf.mono (n := n + 1) ?_ (by omega))
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := push_ok hM (ra := X.pc (i + 1)) hs.sp hs.mem hs.kn
  refine s_call hc (fun h => absurd p1 h) fun _ st => ?_
  have hsp : V (put { s with dmem := s.dmem.storeInt (s.regs.get64 .rsp - 8) 8 (X.pc (i + 1)).toBitVec.toInt } .rsp (s.regs.get64 .rsp - 8) st) .rsp = M.K.top := by
    rw [V_put, ite_eq_left rfl]; exact p2
  refine run n _ (.at 0 (.inl h2) ⟨?_, ?_, by decide, hg.mem, fun a x y => p4 a x (Nat.lt_add_right 8 y), hJ _ ⟨⟨m, rfl, p3⟩,
    ⟨hA _ _ (fun a x _ => p5 a x) hs.far, fun a x y => p4 a (Nat.le_trans hM.size x) y⟩, fun a x y => p4 a x (Nat.lt_add_right 8 y), rfl, rfl, rfl⟩⟩)
  · show Rets M.K T _ (V _ .rsp + 0)
    rw [hsp]
    exact .last (word_has (h1 ▸ p6))
  · show _ ≤ V _ .rsp + 0
    rw [hsp]; exact hM.size

theorem leave_ok (hM : M.Ok) (hc : At (M.X E gs rs out d) i (.big .rsp M.sp)) {m' : Mem} (hm : Holds M.L m' s.dmem)
    (far : M.Over A s.dmem) (kn : ∀ a : Addr, M.K.bot ≤ a.toNat → a.toNat < M.K.top → s.dmem[a]?.isSome)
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
  suffices h : (M.X E' gs rs out d).Sf n i s from safe_then (E' := E') (E := E) (fun _ h => h) h fun l hl q ⟨j, I, h, ⟨⟨m', hr, hm⟩, far, kn, h1, h2, h3⟩, hj, k⟩ => by
    obtain ⟨u, pc, gs', rs', out'⟩ := q
    cases h1; cases h2; cases h3
    obtain rfl : pc = _ := h
    exact leave_ok (E := E) (i := j) (d := d) hM (hj.to 0 rfl) hm far kn fun s' h => (k m' s' hr h).mono hl
  have away : ∀ {n p}, H p → Safe M.img M.e (fun _ => True) E' n p := fun {n p} h => by
    cases n with
    | zero => trivial
    | succ n => exact .inl h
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

theorem Holds.rd {L : Lay} {u : DataMem} (h : Holds L m u) {c : Col} {i : Nat} (hi : i < 2 ^ 32) : Has u (.ofNat 64 (L.pl c i)) (wd c).bytes (R.rd m c i) := by
  have := h c i (Nat.lt_of_lt_of_le hi (cells_ge c).1)
  rwa [R.rd, Nat.mod_eq_of_lt hi]

theorem has_byte {u : DataMem} {a : Addr} {b : UInt8} : Has u a 1 b.toNat ↔ u[a]? = some b := by
  unfold Has
  have : a.plus 0 = a := by simp [BitVec.plus]
  have back : ∀ x : UInt8, u[a]? = some x → Mem.loadInt u a 1 = some (x.toNat : Int) := by
    intro x h
    have := loadBytes_eq (m := u) (a := a) (bs := [x]) fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simp [BitVec.plus, h]
    unfold Mem.loadInt
    rw [show Mem.loadBytes u a 1 = _ from this]
    simp [Int.ofBytes]
  constructor
  · intro h
    cases hx : u[a]? with
    | none =>
      have hx' : u.get? (a.plus 0) = none := by rw [this]; exact hx
      simp [Mem.loadInt, Mem.loadBytes] at h
      simp [hx, List.everySome] at h
    | some x =>
      have := (back x hx).symm.trans h
      congr 1
      apply UInt8.toNat_inj.mp
      have := Option.some.inj this
      omega
  · exact back b

theorem fill_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) {u : DataMem} (h : Holds M.L m u) {p : Nat} {bs : Bytes} (hp : p + bs.length ≤ 2 ^ 32) :
    Holds M.L (fill m p bs) (u.storeBytes (.ofNat 64 (M.L.pl .tx p)) bs) := by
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
    exact (h c i hi).congr fun k hk => by rw [getElem?_storeBytes _ _ _ _ (by simp)]; simp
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
    rw [getElem?_storeBytes _ _ _ _ (by omega), this, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  · have e : fill m p bs c i % c.size = m c i % c.size := by
      simp only [fill]; rw [ite_eq_right hin]
    rw [e]
    refine (h c i hi).congr fun k hk => ?_
    have nk := toNat_plus (a := BitVec.ofNat 64 (M.L.pl c i)) (i := k) (by omega)
    rw [getElem?_storeBytes _ _ _ _ (by omega), ite_eq_right]
    intro hl
    rw [BitVec.toNat_sub, nk, na, np] at hl
    have hq : M.L.pl .tx p ≤ M.L.pl c i + k ∧ M.L.pl c i + k < M.L.pl .tx p + bs.length := by omega
    have hw : (wd .tx).bytes = 1 := rfl
    obtain ⟨q, hq1, hq2⟩ : ∃ q, q < bs.length ∧ M.L.pl c i + k = M.L.pl .tx (p + q) :=
      ⟨M.L.pl c i + k - M.L.pl .tx p, by omega, by rw [pt (p + _), ← Nat.add_assoc, ← pt p]; omega⟩
    obtain ⟨rfl, e2⟩ := hM.L.apart c i .tx _ hi (show p + q < cells .tx by omega) (by omega) (by omega)
    exact hin ⟨rfl, by omega, by omega⟩

def Beside (L : Lay) (s s' : MachineData) : Prop := ∀ a : Addr, ¬ (L.lo ≤ a.toNat ∧ a.toNat < L.hi) → s'.dmem[a]? = s.dmem[a]?

theorem Stand.beside (hM : M.Ok) (hA : M.Clear A) (h : Stand M A m s) {m' : Mem} {s' : MachineData} (hm : Holds M.L m' s'.dmem)
    (hb : Beside M.L s s') (hs : V s' .rsp = V s .rsp) : Stand M A m' s' :=
  ⟨hs.trans h.sp, hm, fun a x y => by rw [hb a (by have := hM.room; omega)]; exact h.kn a x y, hA _ _ (fun a _ y => hb a y) h.far⟩

theorem read_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hs : Holds M.L m s.dmem) (hc : M.Items i [none])
    (quit : ∀ rs x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩) {o p w : Nat} (hp : p + w ≤ 2 ^ 32)
    (r1 : V s .rax = 17) (r2 : V s .rdi = 0) (r3 : V s .r10 = o) (r4 : V s .rdx = w) (r5 : V s .rsi = M.L.pl .tx p)
    (good : ∀ got rest s', got.length + rest.length ≤ w → Holds M.L (fill m p (got ++ rest)) s'.dmem → Beside M.L s s' → V s' .rax = got.length →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E gs (rs ++ [⟨o, w, got⟩]) out (quit _ _ (.inl rfl))).Sf n (i + 1) s')
    (bad : ∀ bs s', bs.length ≤ w → Holds M.L (fill m p bs) s'.dmem → Beside M.L s s' → 2 ^ 64 - 4095 ≤ V s' .rax → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E gs rs out d).Sf n (i + 1) s') : (M.X E gs rs out d).Sf n i s := by
  have ct := cells_tx
  have hh := hM.high; have hro := hM.room; have hsz := hM.size; have htx := hM.text
  have hb : ∀ q < p + w, M.L.lo ≤ M.L.pl .tx q ∧ M.L.pl .tx q + 1 ≤ M.L.hi := fun q hq => hM.L.bound .tx q (by omega)
  have pt : ∀ q, M.L.pl .tx (p + q) = M.L.pl .tx p + q := fun q => by simp only [Lay.pl, h1, Nat.one_mul, Nat.add_assoc]
  have ea : s.regs.rsi.toBitVec = .ofNat 64 (M.L.pl .tx p) := by
    rw [← r5]; show _ = BitVec.ofNat 64 s.regs.rsi.toBitVec.toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have byt : ∀ q < w, ((BitVec.ofNat 64 (M.L.pl .tx p)).plus q).toNat = M.L.pl .tx p + q := fun q hq => by
    have := hb (p + q) (by omega)
    rw [pt] at this
    have hn : (BitVec.ofNat 64 (M.L.pl .tx p)).toNat = M.L.pl .tx p := num (by omega)
    rw [toNat_plus (by omega), hn]
  have wr : Writable M.e s.dmem s.regs.rsi.toBitVec s.regs.rdx.toNat := by
    have r4 : s.regs.rdx.toNat = w := r4
    rw [ea, r4]
    refine ⟨fun q hq => ?_, fun q hq ⟨j, hj, h⟩ => ?_⟩
    · have := has_byte.mp (?_ : Has s.dmem ((BitVec.ofNat 64 (M.L.pl .tx p)).plus q) 1 (UInt8.ofNat (rd m .tx (p + q))).toNat)
      · rw [this]; rfl
      · have hh := hs.rd (c := .tx) (i := p + q) (by omega)
        rw [pt, show BitVec.ofNat 64 (M.L.pl .tx p + q) = (BitVec.ofNat 64 (M.L.pl .tx p)).plus q from BitVec.ofNat_add ..] at hh
        have : (UInt8.ofNat (rd m .tx (p + q))).toNat = rd m .tx (p + q) := by
          rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (R.rd_lt m .tx _)
        rw [this]; exact hh
    · have h := congrArg BitVec.toNat h
      obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
      have hj : j < M.e.size := hj
      have h3 := hb (p + q) (by omega)
      have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
      rw [byt q hq, h2] at h
      rw [pt] at h3
      omega
  have same : ∀ {rcx r11 : UInt64} {v : BitVec 64} {st zm m'} {r : Reg64}, r ≠ .rax → r ≠ .rcx → r ≠ .r11 →
      V (⟨{ s.regs with rax := .ofBitVec v, rcx, r11 }, zm, st, m'⟩ : MachineData) r = V s r := by
    intro _ _ _ _ _ _ r a b c; cases r <;> first | rfl | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c
  have off : ∀ bs : Bytes, bs.length ≤ w → ∀ a : Addr, ¬ (M.L.lo ≤ a.toNat ∧ a.toNat < M.L.hi) →
      (s.dmem.storeBytes s.regs.rsi.toBitVec bs)[a]? = s.dmem[a]? := fun bs hl a ha => by
    rw [getElem?_storeBytes _ _ _ _ (by omega), ite_eq_right]
    intro h
    rw [ea] at h
    have h2 := byt _ (Nat.lt_of_lt_of_le h hl)
    have h3 := hb (p + _) (Nat.add_lt_add_left (Nat.lt_of_lt_of_le h hl) p)
    rw [pt] at h3
    rw [show (BitVec.ofNat 64 (M.L.pl .tx p)).plus (a - BitVec.ofNat 64 (M.L.pl .tx p)).toNat = a by
      rw [BitVec.plus, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at h2
    omega
  have hold : ∀ bs : Bytes, bs.length ≤ w → Holds M.L (fill m p bs) (s.dmem.storeBytes s.regs.rsi.toBitVec bs) := fun bs hl => by
    rw [ea]; exact fill_ok hM h1 hs (by omega)
  refine Safe.syscall (hc 0 none rfl).1 trivial d fun c h => ?_
  have nx : M.pc (i + 0) + 2 = M.pc (i + 0 + 1) := (hc 0 none rfl).2
  replace h : Pread M.e ⟨s, M.pc i, gs, rs, out⟩ c := by
    have r1 : s.regs.rax.toNat = 17 := r1
    unfold Answers at h
    simp only [r1] at h
    exact h
  simp only [Pread] at h
  rw [ite_eq_left ⟨UInt64.toNat_inj.mp r2, wr⟩] at h
  obtain ⟨got, rest, a, p', hl, rfl, h⟩ := h
  have hl : got.length + rest.length ≤ w := hl.trans (Nat.le_of_eq r4)
  have hll : (got ++ rest).length ≤ w := by rw [List.length_append]; exact hl
  rcases h with ⟨rfl, rcx, r11, st, zm, rfl⟩ | ⟨he, rcx, r11, st, zm, rfl⟩
  · refine Safe.mono (Nat.sub_le n 1) ?_
    show Safe _ _ _ _ _ ⟨_, M.pc i + 2, _, rs ++ [⟨s.regs.r10.toNat, s.regs.rdx.toNat, got⟩], _⟩
    rw [show M.pc i + 2 = M.pc (i + 1) from nx, show s.regs.r10.toNat = o from r3, show s.regs.rdx.toNat = w from r4]
    exact good got rest _ hl (hold _ hll) (off _ hll) (ofNat_nat (by omega)) fun r => same
  · refine Safe.mono (Nat.sub_le n 1) ?_
    show Safe _ _ _ _ _ ⟨_, M.pc i + 2, _, _, _⟩
    rw [show M.pc i + 2 = M.pc (i + 1) from nx]
    exact bad _ _ hll (hold _ hll) (off _ hll) he fun r => same

def mapCall (stop : Nat) : List Item := [none, some (.cmp .W64 (.r .rax) (.r .rdi)), some (.jcc .ne stop)]

def mapped (gs : List Range) (u : DataMem) (a w : Nat) : (guard : Bool) → List Range × DataMem
  | true => (⟨.ofNat 64 a, w⟩ :: gs, u)
  | false => (gs, u.storeBytes (.ofNat 64 a) (List.replicate w 0))

theorem map_ok (hM : M.Ok) (hc : M.Items i (mapCall M.quit)) (quit : ∀ x, x = .killed ∨ x = .code 2 → E.run ⟨rs, out, x⟩)
    {a w : Nat} {guard : Bool} (hw : 0 < w) (hw' : w % 4096 = 0) (ha : a + w ≤ 2 ^ 47)
    (r1 : V s .rax = 9) (r2 : V s .rdi = a) (r3 : V s .rsi = w) (r4 : V s .rdx = if guard then 0 else 3)
    (r5 : V s .r10 = 0x124022) (r6 : V s .r8 = 0xffffffffffffffff) (r7 : V s .r9 = 0)
    (k : ∀ s', (∀ j < w, s.dmem[(BitVec.ofNat 64 a).plus j]? = none) →
      s'.dmem = (mapped gs s.dmem a w guard).2 → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E (mapped gs s.dmem a w guard).1 rs out d).Sf n (i + 3) s') : (M.X E gs rs out d).Sf n i s := by
  have same : ∀ {rcx r11 : UInt64} {v : BitVec 64} {st zm m'} {r : Reg64}, r ≠ .rax → r ≠ .rcx → r ≠ .r11 →
      V (⟨{ s.regs with rax := .ofBitVec v, rcx, r11 }, zm, st, m'⟩ : MachineData) r = V s r := by
    intro _ _ _ _ _ _ r a b c; cases r <;> first | rfl | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c
  have test : ∀ (gs' : List Range) (v : BitVec 64) (s' : MachineData), V s' .rax = v.toNat → V s' .rdi = a →
      (v.toNat = a → ∀ st, (M.X E gs' rs out d).Sf n (i + 3) { s' with status := st }) → (M.X E gs' rs out d).Sf n (i + 1) s' := by
    intro gs' v s' h1 h2 h3
    refine Ctx.Sf.mono (n := n + 2) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (a := .r .rax) (u := V s' .rax) (Nat.mod_eq_of_lt (s'.regs.get64 .rax).isLt) nofun
      (b := .r .rdi) (v := V s' .rdi) (Nat.mod_eq_of_lt (s'.regs.get64 .rdi).isLt) (s'.regs.get64 .rax).isLt (s'.regs.get64 .rdi).isLt fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun _ => quit_ok quit hM.quit n _) fun h => h3 ?_ st
    have h : (!st.zf) = false := h
    rw [hz, h1, h2] at h
    simpa using h
  refine Safe.syscall (hc 0 none rfl).1 trivial d fun c h => ?_
  have nx : M.pc (i + 0) + 2 = M.pc (i + 0 + 1) := (hc 0 none rfl).2
  replace h : Mmap ⟨s, M.pc i, gs, rs, out⟩ c := by
    have r1 : s.regs.rax.toNat = 9 := r1
    unfold Answers at h
    simp only [r1] at h
    exact h
  have e2 : s.regs.rdi.toNat = a := r2
  have e3 : s.regs.rsi.toNat = w := r3
  have e4 : s.regs.rdx.toNat = if guard then 0 else 3 := r4
  have ea : ∀ v : BitVec 64, v.toNat = a → v = .ofNat 64 a := fun v h => by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [Mmap] at h
  rw [ite_eq_left ⟨UInt64.toNat_inj.mp r5, UInt64.toNat_inj.mp r6, UInt64.toNat_inj.mp r7, e3 ▸ hw, e3 ▸ hw', by rw [e2, e3]; exact ha, by
    cases guard
    · exact .inr (UInt64.toNat_inj.mp e4)
    · exact .inl (UInt64.toNat_inj.mp e4)⟩, e3] at h
  obtain ⟨v, p', rfl, h⟩ := h
  refine Safe.mono (Nat.sub_le n 1) ?_
  rcases h with ⟨he, rcx, r11, st, zm, rfl⟩ | ⟨free, h⟩
  · show Safe _ _ _ _ _ ⟨_, M.pc i + 2, _, _, _⟩
    rw [show M.pc i + 2 = M.pc (i + 1) from nx]
    refine (?_ : (M.X E gs rs out d).Sf n (i + 1) _)
    refine test _ v _ rfl ((same (r := .rdi) nofun nofun nofun).trans r2) fun hv => ?_
    unfold isError at he; omega
  · cases guard with
    | true =>
      rw [ite_eq_left (UInt64.toNat_inj.mp e4)] at h
      obtain ⟨rcx, r11, st, zm, rfl⟩ := h
      show Safe _ _ _ _ _ ⟨_, M.pc i + 2, _, _, _⟩
      rw [show M.pc i + 2 = M.pc (i + 1) from nx]
      refine (?_ : (M.X E (⟨v, w⟩ :: gs) rs out d).Sf n (i + 1) _)
      refine test _ v _ rfl ((same (r := .rdi) nofun nofun nofun).trans r2) fun hv st' => ?_
      obtain rfl := ea v hv
      exact k _ free rfl fun r => same
    | false =>
      rw [ite_eq_right (fun h : s.regs.rdx = 0 => by rw [h] at e4; exact absurd e4 (by decide))] at h
      obtain ⟨rcx, r11, st, zm, rfl⟩ := h
      show Safe _ _ _ _ _ ⟨_, M.pc i + 2, _, _, _⟩
      rw [show M.pc i + 2 = M.pc (i + 1) from nx]
      refine (?_ : (M.X E gs rs out d).Sf n (i + 1) _)
      refine test _ v _ rfl ((same (r := .rdi) nofun nofun nofun).trans r2) fun hv st' => ?_
      obtain rfl := ea v hv
      exact k _ free rfl fun r => same

end Soulgem.C
