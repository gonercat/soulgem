import Soulgem.Machine.OneStep

/-! One pipe and workers. Between the first `fork` and the last byte the parent reads no input. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After)

section
variable (img : Bytes) (e : Elf) (S : Int64 → Prop) (R : Run → Prop) (D : Nat → List ReadEv → Prop)

def Told (l : List ReadEv) : Ends := ⟨fun x => x.reads = l ∧ x.reported = [], fun _ => False⟩

/-- Worker `i` is about to write its byte into the pipe: 254, or `i` if it has done its part. -/
structure Tells (w i : Nat) (q : Proc) : Prop where
  at_ : fetch img e q.pc = some .syscall
  pc : S q.pc
  out : q.reported = []
  rax : q.data.regs.rax.toNat = 1
  rdi : q.data.regs.rdi.toNat = w
  rdx : q.data.regs.rdx.toNat = 1
  byte : ∃ b : UInt8, q.data.dmem.loadBytes q.data.regs.rsi.toBitVec 1 = some [b] ∧ (b = 254 ∨ b.toNat = i ∧ D i q.reads)
  after : ∀ n a q', Resumes q q' a q.data.dmem → Safe img e S (Told q.reads) n q'

def Working (w i : Nat) : Ends := ⟨fun x => x.reported = [], Tells img e S D w i⟩

structure Heard where
  pipe : Option (Nat × Nat) := none
  /-- 0: may write its byte, 1: has written it, 2: has read. -/
  said : Nat := 0
  heard : Bytes := []

def Heard.High (g : Heard) : Prop := ∃ r w, g.pipe = some (r, w) ∧ 2 ≤ r ∧ 2 ≤ w

def Inner (q : Proc) : Prop := q.data.regs.rax.toNat = 9 ∨ q.data.regs.rax.toNat = 231

def Parts (n : Nat) (l : List ReadEv) : Prop := ∃ L : Nat → List ReadEv, (∀ r, r ∈ l ↔ ∃ i < n, r ∈ L i) ∧ ∀ i < n, D i (L i)

inductive Boss (img : Bytes) (e : Elf) (S : Int64 → Prop) (R : Run → Prop) (D : Nat → List ReadEv → Prop) : Nat → Nat → Heard → Proc → Prop
  | zero {kids g q} : Boss img e S R D 0 kids g q
  | go {n kids g q} : (∀ i < kids, UInt8.ofNat i ∈ g.heard) → (g.pipe = none ∨ g.High) → S q.pc →
      (∀ l, Parts D kids l → Safe img e S R (n + 1) { q with reads := q.reads ++ l }) → Boss img e S R D (n + 1) kids g q
  | op {n kids g q} : (fetch img e q.pc = some .syscall → Inner q) → S q.pc → ¬ Step img e q .wild →
      (∀ x, Step img e q (.ended x) → x.exit ≠ .code 0) → (∀ q', Step img e q (.live q') → Boss img e S R D n kids g q') → Boss img e S R D (n + 1) kids g q
  | pipe {n g q} : fetch img e q.pc = some .syscall → S q.pc → q.data.regs.rax.toNat = 22 → g.pipe = none →
      Writable e q.data.dmem q.data.regs.rdi.toBitVec 8 →
      (∀ bs q', bs.length = 8 → Resumes q q' 0 (q.data.dmem.storeBytes q.data.regs.rdi.toBitVec bs) →
        Boss img e S R D n 0 { g with pipe := some (Cpu.le (bs.take 4), Cpu.le (bs.drop 4)) } q') →
      (∀ a bs q', bs.length = 8 → Resumes q q' a (q.data.dmem.storeBytes q.data.regs.rdi.toBitVec bs) → isError a → Boss img e S R D n 0 g q') → Boss img e S R D (n + 1) 0 g q
  | fork {n kids g q r w} : fetch img e q.pc = some .syscall → S q.pc → q.data.regs.rax.toNat = 57 → g.pipe = some (r, w) → 2 ≤ r → 2 ≤ w →
      kids < 254 →
      (∀ q', Resumes q q' 0 q.data.dmem → ∀ m, Safe img e S (Working img e S D w kids) m { q' with reads := [] }) →
      (∀ a q', Resumes q q' a q.data.dmem → a ≠ 0 → ¬ isError a → Boss img e S R D n (kids + 1) g q') →
      (∀ a q', Resumes q q' a q.data.dmem → isError a → Boss img e S R D n kids g q') →
      Boss img e S R D (n + 1) kids g q
  | wait {n kids g q} : fetch img e q.pc = some .syscall → S q.pc → q.data.regs.rax.toNat = 61 → q.data.regs.rdi = 0xffffffffffffffff →
      q.data.regs.rsi = 0 → q.data.regs.rdx = 0 → q.data.regs.r10 = 0 → (∀ a q', Resumes q q' a q.data.dmem → Boss img e S R D n kids g q') →
      Boss img e S R D (n + 1) kids g q
  | say {n kids g q r w b} : fetch img e q.pc = some .syscall → S q.pc → q.data.regs.rax.toNat = 1 → g.pipe = some (r, w) → 2 ≤ w → q.data.regs.rdi.toNat = w →
      q.data.regs.rdx.toNat = 1 → g.said = 0 → q.data.dmem.loadBytes q.data.regs.rsi.toBitVec 1 = some [b] → b.toNat = 255 →
      (∀ q', Resumes q q' 1 q.data.dmem → Boss img e S R D n kids { g with said := 1 } q') →
      (∀ a q', Resumes q q' a q.data.dmem → a = 0 ∨ isError a → Boss img e S R D n kids { g with said := 2 } q') → Boss img e S R D (n + 1) kids g q
  | hear {n kids g q r w} : fetch img e q.pc = some .syscall → S q.pc → q.data.regs.rax.toNat = 0 → g.pipe = some (r, w) → q.data.regs.rdi.toNat = r →
      g.said = 1 → Writable e q.data.dmem q.data.regs.rsi.toBitVec q.data.regs.rdx.toNat →
      (∀ got rest q', got.length + rest.length ≤ q.data.regs.rdx.toNat →
        Resumes q q' (.ofNat 64 got.length) (q.data.dmem.storeBytes q.data.regs.rsi.toBitVec (got ++ rest)) →
        Boss img e S R D n kids { g with said := 2, heard := got } q') →
      (∀ m a q', Resumes q q' a m → isError a → Boss img e S R D n kids { g with said := 2 } q') → Boss img e S R D (n + 1) kids g q

def Before : Ends := ⟨R, fun q => q.reported = [] ∧ torn ∉ q.guards ∧ ∃ D, ∀ n, Boss img e S R D n 0 {} q⟩

end

section
variable {img : Bytes} {e : Elf} {S : Int64 → Prop} {R : Run → Prop} {D : Nat → List ReadEv → Prop}

theorem Boss.mono {m n kids : Nat} {g : Heard} {q : Proc} (hmn : m ≤ n) (h : Boss img e S R D n kids g q) : Boss img e S R D m kids g q := by
  induction h generalizing m with
  | zero => obtain rfl : m = 0 := by omega
            exact .zero
  | go h1 h2 h3 h4 =>
    cases m with
    | zero => exact .zero
    | succ m => exact .go h1 h2 h3 fun l hl => (h4 l hl).mono hmn
  | op h1 h2 h3 h4 _ ih =>
    cases m with
    | zero => exact .zero
    | succ m => exact .op h1 h2 h3 h4 fun q' hq => ih q' hq (by omega)
  | pipe h1 h2 h3 h4 h5 _ _ i1 i2 =>
    cases m with
    | zero => exact .zero
    | succ m => exact .pipe h1 h2 h3 h4 h5 (fun bs q' hb hq => i1 bs q' hb hq (by omega)) fun a bs q' hb hq ha => i2 a bs q' hb hq ha (by omega)
  | fork h1 h2 h3 h4 h5 h6 h7 h8 _ _ i1 i2 =>
    cases m with
    | zero => exact .zero
    | succ m => exact .fork h1 h2 h3 h4 h5 h6 h7 h8 (fun a q' hq x y => i1 a q' hq x y (by omega)) fun a q' hq x => i2 a q' hq x (by omega)
  | wait h1 h2 h3 h4 h5 h6 h7 _ ih =>
    cases m with
    | zero => exact .zero
    | succ m => exact .wait h1 h2 h3 h4 h5 h6 h7 fun a q' hq => ih a q' hq (by omega)
  | say h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ i1 i2 =>
    cases m with
    | zero => exact .zero
    | succ m => exact .say h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun q' hq => i1 q' hq (by omega)) fun a q' hq x => i2 a q' hq x (by omega)
  | hear h1 h2 h3 h4 h5 h6 h7 _ _ i1 i2 =>
    cases m with
    | zero => exact .zero
    | succ m => exact .hear h1 h2 h3 h4 h5 h6 h7 (fun got rest q' hl hq => i1 got rest q' hl hq (by omega)) fun m' a q' hq x => i2 m' a q' hq x (by omega)

theorem inner_keeps {q q' : Proc} (h1 : fetch img e q.pc = some .syscall → Inner q) (h : Step img e q (.live q')) :
    q'.reads = q.reads ∧ q'.reported = q.reported ∧ (torn ∈ q'.guards → torn ∈ q.guards) := by
  cases h with
  | next => exact ⟨rfl, rfl, id⟩
  | call hf h =>
    unfold Answers at h
    dsimp only at h
    rcases h1 hf with h0 | h0 <;> simp only [h0] at h
    · unfold Mmap at h
      dsimp only at h
      split at h
      · next hc =>
        obtain ⟨a, p', h, h2⟩ := h
        cases h
        rcases h2 with ⟨-, _, _, _, _, rfl⟩ | ⟨-, h2⟩
        · exact ⟨rfl, rfl, id⟩
        · split at h2 <;> obtain ⟨_, _, _, _, rfl⟩ := h2
          · exact ⟨rfl, rfl, fun h => (List.mem_cons.1 h).resolve_left fun h => absurd (congrArg Range.len h) (Nat.ne_of_lt hc.2.2.2.1)⟩
          · exact ⟨rfl, rfl, id⟩
      · cases h
    · rcases h with h | ⟨-, -, _, h⟩ | ⟨a, p', -, h, _, _, _, _, rfl⟩ <;> cases h
      exact ⟨rfl, rfl, id⟩

def Still (l : List ReadEv) (H : Proc → Prop) : Ends := ⟨fun x => x.reads = l ∧ x.reported = [] ∧ x.exit ≠ .code 0, H⟩

structure Kid where
  q : Proc
  told : Bool

def Kid.Ok (img : Bytes) (e : Elf) (S : Int64 → Prop) (D : Nat → List ReadEv → Prop) (w n i : Nat) (t : Kid) : Prop :=
  if t.told then Safe img e S (Told t.q.reads) n t.q else Safe img e S (Working img e S D w i) n t.q

/-- `s` is 1 once the first process has put its byte in. -/
structure Kids (img : Bytes) (e : Elf) (S : Int64 → Prop) (D : Nat → List ReadEv → Prop) (w s n : Nat) (k : Cpu.Kernel) (ts : List Kid) : Prop where
  len : k.procs.length = ts.length + 1
  few : ts.length ≤ 254
  pipe : ts = [] ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other ∧ P.other = w
  ok : ∀ j t p, ts[j]? = some t → k.Runs (j + 1) p → As p t.q ∧ t.Ok img e S D w n j
  given : ∀ P, k.pipe = some P → P.given.length ≤ ts.countP Kid.told + s ∧
    ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ ∃ t, ts[b.toNat]? = some t ∧ t.told = true ∧ D b.toNat t.q.reads

theorem Kid.Ok.mono {w m n i : Nat} {t : Kid} (hmn : m ≤ n) (h : t.Ok img e S D w n i) : t.Ok img e S D w m i := by
  unfold Kid.Ok at *; split <;> rename_i hc
  · rw [ite_eq_left hc] at h; exact h.mono hmn
  · rw [ite_eq_right hc] at h; exact h.mono hmn

theorem Kids.mono {w s m n : Nat} {k : Cpu.Kernel} {ts : List Kid} (hmn : m ≤ n) (h : Kids img e S D w s n k ts) : Kids img e S D w s m k ts :=
  { h with ok := fun j t p h1 h2 => ⟨(h.ok j t p h1 h2).1, (h.ok j t p h1 h2).2.mono hmn⟩ }

theorem runs_set {k : Cpu.Kernel} {ps : List Cpu.Proc} {i j : Nat} {p p' : Cpu.Proc} (hp : ps = k.procs.set i p') (h : ps[j]? = some p ∧ p.ended = none) :
    (j = i ∧ p = p') ∨ (j ≠ i ∧ k.Runs j p) := by
  subst hp
  rw [List.getElem?_set] at h
  split at h
  · next hj =>
    split at h
    · exact .inl ⟨hj.symm, (Option.some.inj h.1).symm⟩
    · exact nomatch h.1
  · next hj => exact .inr ⟨fun x => hj x.symm, h⟩

structure Moved (k k' : Cpu.Kernel) (ts ts' : List Kid) (j : Nat) (t t' : Kid) : Prop where
  procs : ∃ p, k'.procs = k.procs.set (j + 1) p
  reported : k'.reported = k.reported ∧ k'.failed = k.failed
  reads : ∃ new, k'.reads = k.reads ++ new ∧ t'.q.reads = t.q.reads ++ new ∧ (t.told = true → new = [])
  told : t.told = true → t'.told = true
  kids : ts' = ts.set j t'
  pipe : ∀ P, k.pipe = some P → ∃ P', k'.pipe = some P' ∧ P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left ∧ P.given ⊆ P'.given
  none : k.pipe = none → k'.pipe = none

theorem ends_low {k : Cpu.Kernel} {fd : Nat} (h : k.pipe = none ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other) (hf : fd < 2) : (k.ends fd).isNone := by
  unfold Cpu.Kernel.ends
  rcases h with h | ⟨P, h, h1, h2⟩
  · rw [h]; rfl
  · rw [h, Option.filter_some, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]; rfl

theorem counted {ts : List Kid} {j : Nat} {t t' : Kid} (h : ts[j]? = some t) (hm : t.told = true → t'.told = true) :
    ts.countP Kid.told ≤ (ts.set j t').countP Kid.told ∧ (t.told = false → t'.told = true → ts.countP Kid.told + 1 ≤ (ts.set j t').countP Kid.told) := by
  induction ts generalizing j with
  | nil => simp at h
  | cons x ts ih =>
    cases j with
    | zero =>
      obtain rfl : x = t := by simpa using h
      rw [List.set_cons_zero, List.countP_cons, List.countP_cons]
      cases hx : x.told <;> cases hy : t'.told <;> simp_all
    | succ j =>
      have := ih (j := j) (by simpa using h)
      rw [List.set_cons_succ, List.countP_cons, List.countP_cons]
      exact ⟨by omega, fun a b => by have := this.2 a b; omega⟩

theorem Kids.moved {w s n j : Nat} {k k' : Cpu.Kernel} {ts ts' : List Kid} {t t' : Kid} (h : Kids img e S D w s (n + 1) k ts) (ht : ts[j]? = some t)
    (hm : Moved k k' ts ts' j t t') (hok : ∀ p, k'.Runs (j + 1) p → As p t'.q ∧ t'.Ok img e S D w n j)
    (hg : ∀ P P', k.pipe = some P → k'.pipe = some P' → P'.given = P.given ∨
      t.told = false ∧ t'.told = true ∧ ∃ b : UInt8, P'.given = P.given ++ [b] ∧ (b.toNat = 254 ∨ b.toNat = j ∧ D j t'.q.reads)) :
    Kids img e S D w s n k' ts' := by
  obtain ⟨⟨p', hp⟩, h1, ⟨new, h2, h3, h4⟩, h5, rfl, h6, h7⟩ := hm
  have hj : j < ts.length := (List.getElem?_eq_some_iff.1 ht).1
  have hc := counted ht h5
  refine ⟨by rw [hp, List.length_set, List.length_set]; exact h.len, by rw [List.length_set]; exact h.few, ?_, fun i u p hu hr => ?_, fun P' hP' => ?_⟩
  · rcases h.pipe with rfl | ⟨P, a, b, c, d⟩
    · simp at hj
    · obtain ⟨P', a', b', c', _⟩ := h6 P a
      exact .inr ⟨P', a', by omega, by omega, by omega⟩
  · rw [List.getElem?_set] at hu
    rcases runs_set hp hr with ⟨hi, rfl⟩ | ⟨hi, hr'⟩
    · obtain rfl : i = j := by omega
      rw [ite_eq_left rfl, ite_eq_left hj] at hu
      cases hu
      exact hok _ hr
    · rw [ite_eq_right (by omega)] at hu
      have := h.ok i u p hu hr'
      exact ⟨this.1, this.2.mono (Nat.le_succ n)⟩
  · cases hP : k.pipe with
    | none => rw [h7 hP] at hP'; cases hP'
    | some P =>
      obtain ⟨g1, g2⟩ := h.given P hP
      have old : ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ ∃ u, (ts.set j t')[b.toNat]? = some u ∧ u.told = true ∧ D b.toNat u.q.reads := fun b hb => by
        rcases g2 b hb with x | x | ⟨u, x1, x2, x3⟩
        · exact .inl x
        · exact .inr (.inl x)
        · refine .inr (.inr ?_)
          rw [List.getElem?_set]
          by_cases hbj : j = b.toNat
          · rw [ite_eq_left hbj, ite_eq_left (by omega)]
            obtain rfl : u = t := Option.some.inj (x1.symm.trans (hbj ▸ ht))
            exact ⟨t', rfl, h5 x2, by rw [h3, h4 x2, List.append_nil]; exact x3⟩
          · rw [ite_eq_right hbj]; exact ⟨u, x1, x2, x3⟩
      rcases hg P P' hP hP' with x | ⟨x1, x2, b, x3, x4⟩
      · rw [x]; exact ⟨by omega, old⟩
      · rw [x3]
        refine ⟨by have := hc.2 x1 x2; rw [List.length_append, List.length_singleton]; omega, fun c hb => ?_⟩
        rcases List.mem_append.1 hb with hb | hb
        · exact old c hb
        · obtain rfl := List.mem_singleton.1 hb
          rcases x4 with x4 | ⟨x4, x5⟩
          · exact .inr (.inl x4)
          · refine .inr (.inr ⟨t', ?_, x2, by rw [x4]; exact x5⟩)
            rw [x4, List.getElem?_set, ite_eq_left rfl, ite_eq_left hj]

variable {k : Cpu.Kernel} {ts : List Kid} {w s n i j : Nat} {p : Cpu.Proc} {q : Proc} {a : Cpu.After}

theorem Same.live {c : State} {E : Ends} (hi : i ≠ 0) (hs : Same k i p q a c) (hc : c.All E.run (Safe img e S E n)) (h0 : q.reported = [])
    (hE : ∀ q, Safe img e S E n q → q.reported = []) :
    (∃ x, a = .stop x k) ∨ ∃ p' new q', a = .on p' { k with reads := k.reads ++ new } ∧ As p' q' ∧ p'.ended = p.ended ∧ q'.reads = q.reads ++ new ∧
      Safe img e S E n q' := by
  cases c with
  | wild => exact hc.elim
  | ended x => exact .inl ⟨_, (hs.2.resolve_right fun h => hi h.1).1⟩
  | live q' =>
    obtain ⟨p', new, out, f, rfl, h1, h2, h3, h4, h5, -⟩ := hs
    obtain rfl := h5.resolve_right fun h => hi h.1
    rw [hE q' hc, h0, List.nil_append] at h4
    subst h4
    exact .inr ⟨p', new, q', by rw [List.append_nil], h1, h2, h3, hc⟩

theorem plain_kid {E : Ends} (hi : i ≠ 0) (hq : As p q) (hp : k.pipe = none ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other) (h0 : q.reported = [])
    (hs : ∀ c, Step img e q c → c.All E.run (Safe img e S E n)) (hE : ∀ q, Safe img e S E n q → q.reported = []) (h : Cpu.Acts img e k i p a) :
    (∃ x, a = .stop x k) ∨ ∃ p' new q', a = .on p' { k with reads := k.reads ++ new } ∧ As p' q' ∧ p'.ended = p.ended ∧ q'.reads = q.reads ++ new ∧
      Safe img e S E n q' := by
  obtain ⟨c, h1, h2⟩ := plain_step hq (ends_low hp (by decide)) (ends_low hp (by decide)) (fun h => hs _ h) (fun h => absurd h hi) h
  rcases h2 with h2 | ⟨_, q', rfl, h2⟩
  · exact h2.live hi (hs c h1) h0 hE
  · exact absurd (hE q' (hs _ h1)) h2

theorem told_out {l : List ReadEv} (q : Proc) (h : Safe img e S (Told l) (n + 1) q) : q.reads = l ∧ q.reported = [] := (h.resolve_left id).2.1

theorem working_out (q : Proc) (h : Safe img e S (Working img e S D w i) (n + 1) q) : q.reported = [] := h.elim (·.out) (·.2.1)

theorem resumes_as (hq : As p q) {s' : Cpu.State} {x : Cpu.Word} {m : DataMem} (h : Cpu.Returns (own ⟨q.data, q.pc⟩) s' x fun b => m[b]?) :
    ∃ q', Resumes q q' x m ∧ As { p with cpu := s' } q' ∧ q'.reads = q.reads ∧ q'.reported = q.reported ∧ (torn ∈ q'.guards → torn ∈ q.guards) := by
  obtain ⟨t', rfl, ht⟩ := resumes_ok (s := ⟨q.data, q.pc⟩) h q.guards q.reads q.reported
  exact ⟨_, ht, ⟨rfl, hq.guards⟩, rfl, rfl, id⟩

theorem known_of_load {m : DataMem} {a : Addr} {l : Nat} {bs : Bytes} (h : m.loadBytes a l = some bs) : Known m a l := fun i hi => by
  refine Option.isSome_iff_ne_none.2 fun hn => ?_
  rw [Mem.loadBytes, everySome_none (List.mem_map.2 ⟨i, List.mem_range.2 hi, hn⟩)] at h
  cases h

theorem tell_step (hq : As p q) (ht : Tells img e S D w i q) {P : Cpu.Pipe} (hP : k.pipe = some P) (hw : P.other = w) (h2 : 2 ≤ w) (h : Cpu.Acts img e k j p a) :
    ∃ p' P' q', a = .on p' { k with pipe := some P' } ∧ As p' q' ∧ p'.ended = p.ended ∧ q'.reads = q.reads ∧ (∀ n, Safe img e S (Told q'.reads) n q') ∧
      P'.one = P.one ∧ P'.other = P.other ∧ P.left ≤ P'.left ∧
      (P'.given = P.given ∨ ∃ b : UInt8, P'.given = P.given ++ [b] ∧ (b.toNat = 254 ∨ b.toNat = i ∧ D i q'.reads)) := by
  have hf := (fetch_syscall (img := img) (e := e) ⟨q.data, q.pc⟩).1 ht.at_
  rw [← hq.cpu] at hf
  cases h with
  | lost h => rw [hf] at h; cases h
  | next h => rw [hf] at h; cases h
  | fault h => rw [hf] at h; cases h
  | call _ h =>
  unfold Cpu.Calls at h
  dsimp only at h
  rw [hq.cpu, show (own ⟨q.data, q.pc⟩).rax.toNat = q.data.regs.rax.toNat from rfl, show (own ⟨q.data, q.pc⟩).rdi.toNat = q.data.regs.rdi.toNat from rfl] at h
  simp only [ht.rax, ht.rdi] at h
  rw [ite_eq_right fun hx => by have := congrArg BitVec.toNat hx; rw [show (own ⟨q.data, q.pc⟩).rdi.toNat = q.data.regs.rdi.toNat from rfl, ht.rdi] at this; change w = 1 at this; omega,
    show k.ends w = some P by unfold Cpu.Kernel.ends; rw [hP, Option.filter_some, ite_eq_left (by simp [hw])]] at h
  dsimp only at h
  obtain ⟨b, hb, hd⟩ := ht.byte
  have hx := ht.rdx
  unfold Cpu.WritePipe at h
  rw [hq.cpu] at h
  dsimp only at h
  have hk : Known q.data.dmem q.data.regs.rsi.toBitVec 1 := known_of_load hb
  split at h
  · obtain ⟨bs, x, s', h1, h2, h3, h⟩ := h
    obtain ⟨q', r1, r2, r3, r4⟩ := resumes_as (m := q.data.dmem) hq h3
    have hbs : bs = [] ∨ bs = [b] := by
      have h2 : bs.length ≤ 1 := hx ▸ h2
      have hl := has_load hk h1 h2
      match bs, h2 with
      | [], _ => exact .inl rfl
      | [c], _ => exact .inr (Option.some.inj (hl.symm.trans hb))
    have hg : ∀ g, g = P.given ++ bs → g = P.given ∨ ∃ b : UInt8, g = P.given ++ [b] ∧ (b.toNat = 254 ∨ b.toNat = i ∧ D i q'.reads) := by
      rintro _ rfl
      rcases hbs with rfl | rfl
      · exact .inl (List.append_nil _)
      · exact .inr ⟨b, rfl, hd.imp (fun h => by rw [h]; rfl) (by rw [r3]; exact id)⟩
    have hs : ∀ n, Safe img e S (Told q'.reads) n q' := fun n => by rw [r3]; exact ht.after n x q' r1
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, _, q', rfl, r2, rfl, r3, hs, rfl, rfl, Nat.le_add_right _ _, hg _ rfl⟩
    · exact ⟨_, _, q', rfl, r2, rfl, r3, hs, rfl, rfl, Nat.le_refl _, hg _ rfl⟩
  · next hc => exact absurd ⟨by show 0 < q.data.regs.rdx.toNat; omega, by show q.data.regs.rdx.toNat ≤ 4096; omega, fun i hi => hk i (hx ▸ hi)⟩ hc

theorem kid_step (h : Kids img e S D w s (n + 2) k ts) (hr : k.Runs (j + 1) p) (ha : Cpu.Acts img e k (j + 1) p a ∨ a = .stop .killed k) :
    ∃ k' ts' t t', a.moment k (j + 1) p = .live k' ∧ ts[j]? = some t ∧ Moved k k' ts ts' j t t' ∧ Kids img e S D w s n k' ts' := by
  have hl : j < ts.length := by have := (List.getElem?_eq_some_iff.1 hr.1).1; have := h.len; omega
  obtain ⟨t, ht⟩ : ∃ t, ts[j]? = some t := ⟨_, List.getElem?_eq_getElem hl⟩
  obtain ⟨hq, hok⟩ := h.ok j t p ht hr
  have hp : ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other ∧ P.other = w := h.pipe.resolve_left (by rintro rfl; simp at hl)
  have low : k.pipe = none ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other := .inr (hp.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have here : ∀ (p' : Cpu.Proc) (k' : Cpu.Kernel) (p'' : Cpu.Proc), k'.procs = k.procs.set (j + 1) p' → k'.Runs (j + 1) p'' → p'' = p' := fun p' k' p'' h1 h2 => by
    rcases runs_set h1 h2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd rfl h
  have h := h.mono (Nat.le_refl (n + 2))
  have stop : ∀ x, ∃ k' ts' t₁ t', Cpu.After.moment k (j + 1) p (.stop x k) = .live k' ∧ ts[j]? = some t₁ ∧ Moved k k' ts ts' j t₁ t' ∧ Kids img e S D w s n k' ts' := fun x => by
    have hm : Moved k (k.stop (j + 1) p x) ts (ts.set j t) j t t :=
      ⟨⟨_, rfl⟩, ⟨rfl, rfl⟩, ⟨[], (List.append_nil _).symm, (List.append_nil _).symm, fun _ => rfl⟩, id, rfl, fun P hP => ⟨P, hP, rfl, rfl, Nat.le_refl _, List.Subset.refl _⟩, id⟩
    refine ⟨_, _, t, t, rfl, ht, hm, (h.mono (Nat.le_succ _)).moved ht hm (fun p' hp' => ?_) fun P P' h1 h2 => .inl (by cases h1.symm.trans h2; rfl)⟩
    obtain rfl := here _ _ _ rfl hp'
    exact absurd hp'.2 nofun
  rcases ha with ha | rfl
  case inr => exact stop _
  have plain : ∀ {E : Ends}, (∀ q, Safe img e S E (n + 1) q → q.reported = []) → t.q.reported = [] → (∀ c, Step img e t.q c → c.All E.run (Safe img e S E (n + 1))) →
      (∀ q', Safe img e S E (n + 1) q' → t.told = true → q'.reads = t.q.reads) →
      (∀ q', Safe img e S E (n + 1) q' → (t.told = true → q'.reads = t.q.reads) → Kid.Ok img e S D w n j ⟨q', t.told⟩) →
      ∃ k' ts' t₁ t', a.moment k (j + 1) p = .live k' ∧ ts[j]? = some t₁ ∧ Moved k k' ts ts' j t₁ t' ∧ Kids img e S D w s n k' ts' := fun hE h0 hs h1 h2 => by
    rcases plain_kid (Nat.succ_ne_zero j) hq low h0 hs hE ha with ⟨x, rfl⟩ | ⟨p', new, q', rfl, a1, a2, a3, a4⟩
    · exact stop x
    · have hm : Moved k { k with reads := k.reads ++ new, procs := k.procs.set (j + 1) p' } ts (ts.set j ⟨q', t.told⟩) j t ⟨q', t.told⟩ :=
        ⟨⟨_, rfl⟩, ⟨rfl, rfl⟩, ⟨new, rfl, a3, fun hd => by have := h1 q' a4 hd; rw [a3] at this; simpa using this⟩, id, rfl,
          fun P hP => ⟨P, hP, rfl, rfl, Nat.le_refl _, List.Subset.refl _⟩, id⟩
      refine ⟨_, _, t, _, rfl, ht, hm, (h.mono (Nat.le_succ _)).moved ht hm (fun p'' hp' => ?_) fun P P' b1 b2 => .inl (by cases b1.symm.trans b2; rfl)⟩
      obtain rfl := here _ _ _ rfl hp'
      exact ⟨a1, h2 q' a4 (h1 q' a4)⟩
  unfold Kid.Ok at hok
  split at hok
  · next hd =>
    have hs := hok.resolve_left id
    refine plain (fun q h => (told_out q h).2) hs.2.1.2 hs.2.2 (fun q' h _ => (told_out q' h).1) fun q' h hx => ?_
    unfold Kid.Ok
    dsimp only
    rw [ite_eq_left hd, hx hd]
    exact h.mono (Nat.le_succ n)
  · next hd =>
    rcases hok with hx | hs
    · obtain ⟨P, hP, _, h2, hw⟩ := hp
      obtain ⟨p', P', q', rfl, a1, a2, a3, a4, a5, a6, a7, a8⟩ := tell_step hq hx hP hw (hw ▸ h2) ha
      have hm : Moved k { k with pipe := some P', procs := k.procs.set (j + 1) p' } ts (ts.set j ⟨q', true⟩) j t ⟨q', true⟩ :=
        ⟨⟨_, rfl⟩, ⟨rfl, rfl⟩, ⟨[], (List.append_nil _).symm, by rw [List.append_nil]; exact a3, fun _ => rfl⟩, fun _ => rfl, rfl,
          fun Q hQ => by
            cases hP.symm.trans hQ
            refine ⟨P', rfl, a5, a6, a7, fun b hb => ?_⟩
            rcases a8 with a8 | ⟨_, a8, _⟩ <;> rw [a8]
            · exact hb
            · exact List.mem_append_left _ hb,
          fun hQ => by rw [hP] at hQ; cases hQ⟩
      refine ⟨_, _, t, _, rfl, ht, hm, (h.mono (Nat.le_succ _)).moved ht hm (fun p'' hp' => ?_) fun Q Q' b1 b2 => ?_⟩
      · obtain rfl := here _ _ _ rfl hp'
        exact ⟨a1, a4 n⟩
      · cases hP.symm.trans b1
        cases b2
        rcases a8 with a8 | a8
        · exact .inl a8
        · exact .inr ⟨by simpa using hd, rfl, a8⟩
    · refine plain (fun q h => working_out q h) hs.2.1 hs.2.2 (fun q' _ hx => absurd hx hd) fun q' h _ => ?_
      unfold Kid.Ok
      dsimp only
      rw [ite_eq_right hd]
      exact h.mono (Nat.le_succ n)

end
end Soulgem.X86.One
