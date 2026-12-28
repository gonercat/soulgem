import Soulgem.Image.Goes
import Soulgem.Image.Boot
import Soulgem.Image.Loader
import Soulgem.Checker.Infer.Frame
import Soulgem.Machine.OneSound

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Alone Before Boss Heard Still Working)
open R (Stmt Fn Mem Loc Col rd Spares)
open Crew (AREA)

section
variable {P : Fn → Stmt} {ops fs : List Fn} {m m' m₀ : Mem}

theorem spares_ev {cs : List Col} {gs : List Nat} (h : Spares P fs cs gs) {f : Fn} (hf : f ∈ fs) {l l' : Loc} (he : Ev P (P f) m l (.go m' l')) : R.Apart cs gs m m' :=
  let ⟨_, n, hn⟩ := he; R.spares_fn h hf (n := n) (l := l) m' (by rw [hn]; rfl)

theorem spares_stop {cs : List Col} {gs : List Nat} (h : Spares P fs cs gs) {f : Fn} (hf : f ∈ fs) {l : Loc} (he : Ev P (P f) m l (.stop m')) : R.Apart cs gs m m' :=
  let ⟨_, n, hn⟩ := he; R.spares_fn h hf (n := n) (l := l) m' (by rw [hn]; rfl)

structure Apart (P : Fn → Stmt) (ops fs : List Fn) : Prop where
  spare : Spares P fs [.cu] []
  ops : ∀ f ∈ ops, f ∈ fs
  ofRun : ∀ f ∈ ofRun, f ∈ fs
  again : Fn.again ∈ fs

theorem Went.cuts (h : Apart P ops fs) (hw : Went P ops m₀ m) : ∀ i, rd m .cu i = rd m₀ .cu i := by
  induction hw with
  | refl => exact fun _ => rfl
  | call f as hf _ he ih => exact fun i => ((spares_ev h.spare (by rcases hf with hf | hf; exacts [h.ofRun f hf, h.ops f hf]) he).1 .cu (by simp) nofun i).trans (ih i)
  | again f as hf _ hv he ih => exact fun i => ((spares_ev h.spare h.again he).1 .cu (by simp) nofun i).trans (((spares_stop h.spare (h.ops f hf) hv).1 .cu (by simp) nofun i).trans (ih i))
  | own _ e ih => exact fun i => (by simp only [rd, e .cu (by decide)] : _ = _).trans (ih i)

theorem Did.runs (h : Apart P ops fs) {ks : List Nat} {l : List ReadEv} (hd : Did P ops m₀ ks l m) : ∀ k ∈ ks, k < rd m₀ .cu 0 := by
  induction hd with
  | nil => nofun
  | run hd hr ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Went.cuts h (Went.refl.did hd) 0 ▸ hr.lt
    · exact ih k hk
end

def pageArea : Area := ⟨2 ^ 46, 4096, false⟩

/-- With a second word on the command line, closes descriptor 0 and opens the file of that name in its place; with more words, or if that fails, ends with 2.
Then ends with 2 on a processor without BMI1, which runs `tzcnt` as `bsf`: of 0, `bsf` sets ZF. Without BMI2, `shlx` kills the process. -/
def enterItems (i start stop : Nat) : List Item :=
  [some (.mov 64 .rcx (.sl 0)), some (.cmp 64 (.r .rcx) (.i 1)), some (.jcc .e (i + 14)), some (.cmp 64 (.r .rcx) (.i 2)), some (.jcc .ne stop),
   some (.mov 32 .rax (.i 3)), some (.mov 32 .rdi (.i 0)), none,
   some (.mov 64 .rdi (.sl 16)), some (.mov 32 .rsi (.i 0x800)), some (.mov 32 .rax (.i 2)), none, some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .ne stop),
   some (.mov 32 .rax (.i 0)), some (.tz .rax .rax), some (.jcc .e stop), some (.shx true .rax .rax .rax), some (.jmp start)]

structure StartAt where
  entry : Nat
  b : Nat
  low : Nat
  lowLen : Nat
  stackLen : Nat
  loader : FnI
  lim : Nat
  gate : FnI
  top : FnI
  again : FnI
  crew : FnI

/-- The page gets the number of helpers and the stage: a stop in `top` loses the registers. -/
def StartAt.tail (S : StartAt) : List Item :=
  [some (.big .rbx (2 ^ 46)), some (.st 64 (pageAt 40) (.r .r13)), some (.st 64 (pageAt 48) (.r .r15)),
   some (.call S.gate.entry), some (.st 64 (.sl 0) (.i MARK)), some (.call S.top.entry), some (.st 64 (.sl 0) (.i 0)), some (.call S.crew.entry)]

def Blank (es : List Col) (m : Mem) : Prop := ∀ c ∈ es, ∀ i, rd m c i = 0

structure Im.Starts (M : Im) (S : StartAt) (es : List Col) : Prop where
  enter : M.Items S.entry (enterItems S.entry S.b M.quit)
  areas : M.Items S.b ((M.areas S.low S.lowLen S.stackLen [pageArea]).flatMap (Area.items M.quit) ++ [some (.big .rsp M.sp)])
  zero : M.Items (S.b + 54) [some (.st 64 (.sl 0) (.i 0))]
  ticks : M.Items (S.b + 51) (ticksItems M.L.tick)
  load : M.Items (S.b + 55) (loadItems (S.b + 55) (S.b + 158) M.quit (M.L.pl .tx 0) (M.L.pl .z8 0) (M.L.pl .gl ASKED) (M.L.pl .gl CELL) S.lim S.loader.entry)
  tail : M.Items (S.b + 181) S.tail
  ok : ∀ a ∈ M.areas S.low S.lowLen S.stackLen [pageArea], a.Ok
  stack : M.K.top + 16 ≤ M.K.bot + S.stackLen
  low : S.low ≤ M.L.tick ∧ M.L.tick + 8 ≤ S.low + S.lowLen
  loader : ∃ f, M.Conv f 1 S.loader ∧ ∀ m as m' l, Blank es m → Ev M.D.P (M.D.P f) m (R.args as) (.go m' l) → Blank es m'
  lim : S.lim < 2 ^ 31
  gate : M.Conv .gate 0 S.gate
  top : M.Conv .top 0 S.top
  again : M.Conv .again 0 S.again
  retry : M.Items (M.D.stop + 9) (retryHead S.again.entry (S.b + 188) (S.b + 160))
  crew : M.Conv .crew 0 S.crew
  pcrew : M.D.P .crew = Glue.crew
  entry : M.pc S.entry = M.e.entry

def Topped (P : Fn → Stmt) (m m' : Mem) : Prop :=
  (∃ l, Ev P (P .top) m (R.args []) (.go m' l)) ∨ ∃ m₁ l, Ev P (P .top) m (R.args []) (.stop m₁) ∧ Ev P (P .again) m₁ (R.args []) (.go m' l)

def Began (P : Fn → Stmt) (es : List Col) (m₀ : Mem) : Prop :=
  ∃ m m₁ m₂ l G, Blank es m ∧ Ev P (P .gate) m (R.args []) (.go m₁ l) ∧ Topped P m₁ m₂ ∧ Glue.Planned m₂ m₀ G

/-- A run prints nothing and does not end with 0, or all runs were done and the report printed. -/
def Good (P : Fn → Stmt) (ops : List Fn) (es : List Col) (x : Run) : Prop :=
  (x.reported = [] ∧ x.exit ≠ .code 0) ∨ ∃ m₀ before, Began P es m₀ ∧ Closes P ops m₀ before x

instance {P : Fn → Stmt} {ops : List Fn} {es : List Col} : May (Good P ops es) := ⟨fun _ _ h => h.elim (fun h => .inl ⟨h.1, nofun⟩)
  fun ⟨m, b, h, k⟩ => .inr ⟨m, b, h, k.crew, let ⟨m, m₂, r, a, b, c, _⟩ := k.text; ⟨m, m₂, r, a, b, c, nofun⟩⟩⟩

variable {M : Im} {P : Fn → Stmt} {ops fs : List Fn} {es : List Col} {n : Nat}

/-- The first process goes on alone, or starts a crew; `t` crews may follow that one. -/
def Goer (M : Im) (Rn : Run → Prop) (t kids : Nat) (g : Heard) : X86.Ends :=
  ⟨Rn, fun q => M.pc M.D.back ≠ q.pc ∧ ∃ D l, Boss M.img M.e D (Alone M.img M.e Rn t) l kids g q⟩

instance {Rn : Run → Prop} [r : May Rn] {t kids : Nat} {g : Heard} : M.Away (Goer M Rn t kids g) := ⟨fun _ h => h.1.symm, r⟩

theorem alone_of {Rn : Run → Prop} {t kids : Nat} {g : Heard} {q : Proc} (h : Safe M.img M.e (Goer M Rn t kids g) q) : Alone M.img M.e Rn (t + 1) kids g q :=
  safe_then h fun _ d h => hand_ok d h.2

/-- What the page has between two crews: the pipe, if there is one, and then `n` helpers were there. -/
structure Piped (g : Heard) (n st : Nat) (pg : Cpu.Mem) : Prop where
  base : g.base = n
  said : g.said = 0
  heard : g.heard = []
  few : n ≤ 8
  stage : st < 5
  low : g.pipe = none ∨ g.High
  one : st = 3 → ∃ r w, g.pipe = some (r, w) ∧ 2 ≤ r ∧ 2 ≤ w ∧ Has pg (AREA.plus 0) 4 r ∧ Has pg (AREA.plus 4) 4 w
  none : st ≠ 3 → g.pipe = none ∧ n = 0

theorem Piped.page {g : Heard} {n st : Nat} {u u' : Cpu.Mem} (h : Piped g n st u) (f : ∀ {w v c}, c + w ≤ 8 → Has u (AREA.plus c) w v → Has u' (AREA.plus c) w v) : Piped g n st u' :=
  { h with one := fun e => let ⟨r, w, a, b, c, d, e⟩ := h.one e; ⟨r, w, a, b, c, f (by decide) d, f (by decide) e⟩ }

structure Im.All (M : Im) (ops fs : List Fn) (es : List Col) (S : StartAt) (W : WorkAt) (U : ShellAt) (F : EndAt) (cover : FnI) : Prop where
  ok : M.Ok
  text : M.L.step .tx = 1
  out : M.L.step .ou = 1
  cells : M.L.step .z8 = 8
  apart : Apart M.D.P ops fs
  noText : .tx ∉ es
  noCells : .z8 ∉ es
  starts : M.Starts S es
  help : M.Items (S.b + 110) (helpItems (S.b + 110) (S.b + 60) M.quit)
  done : M.Items (S.b + 158) (doneItems (S.b + 158) (S.b + 199) (U.span.fin + 3) (S.b + 60))
  turn : M.Items (S.b + 189) (startItems (S.b + 199))
  works : M.Works W ops
  shell : M.Shell U W
  crews : M.Crews U (S.b + 199) (S.b + 176) cover
  ends : M.Ends F
  after : U.after = F.b

variable {S : StartAt} {W : WorkAt} {U : ShellAt} {F : EndAt} {cover : FnI} {gs : List Range} {rs : List ReadEv} {m : Mem} {s : Cpu.State} {pg : Cpu.Mem} {g : Heard} {st t : Nat}

theorem Im.All.crewed (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) : Crewed M U W ops (S.b + 199) (S.b + 176) cover gs := ⟨h.ok, h.text, hg, h.works, h.shell, h.crews⟩

theorem good_dead (rs : List ReadEv) (x : Exit) (hx : x ≠ .code 0) : Good P ops es ⟨rs, [], x⟩ := .inl ⟨rfl, hx⟩

/-- The file is loaded: the types of the built-in names, the groups, and the workers. -/
theorem behind_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) (hb : Blank es m) (hs : Stand M M.Idle m s) (hp : Piped g n st s.mem) (r13 : V s .r13 = n) (r15 : V s .r15 = st)
    {d : (Goer M (Good M.D.P ops es) t n g).run ⟨rs, [], .killed⟩} : (M.X (Goer M (Good M.D.P ops es) t n g) gs rs [] d).Sf (S.b + 181) s := by
  have hM := h.ok
  have hS := h.starts
  have quit : ∀ rs x, x ≠ .code 0 → (Goer M (Good M.D.P ops es) t n g).run ⟨rs, [], x⟩ := good_dead
  have ht := hS.tail
  refine s_big (ht.to 0 rfl) fun _ => ?_
  refine poke_ok hM (idle_paged hM) (hs.put (by decide)) (ht.to 1 rfl) (by decide) (page_ad (by simp only [V_nat, ↓reduceIte])) fun s₁ q₁ hs₁ v₁ o₁ => ?_
  refine poke_ok hM (idle_paged hM) hs₁ (ht.to 2 rfl) (by decide) (page_ad (by rw [q₁]; simp only [V_nat, ↓reduceIte])) fun s₂ q₂ hs₂ v₂ o₂ => ?_
  simp only [V_nat, reduceCtorEq, ↓reduceIte, r13] at v₁
  simp only [q₁, V_nat, reduceCtorEq, ↓reduceIte, r15] at v₂
  replace v₁ := o₂ _ _ _ (by decide) (by decide) v₁
  replace hp : Piped g n st s₂.mem := hp.page fun hc h => o₂ _ _ _ (by omega) (by omega) (o₁ _ _ _ (by omega) (by omega) h)
  have hA := side_clear (u := s₂.mem) hM
  have hA' := side_cell (u := s₂.mem) hM
  have pl := hs₂.far.1.2
  replace hs₂ := hs₂.side
  generalize s₂.mem = pg at *
  clear o₁ o₂ q₁ q₂ hs₁
  refine conv_ok hM hA hg hs₂ hS.gate (ht.to 3 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (quit _) fun m₁ l₁ s₁ e₁ hs₁ _ _ => ?_
  suffices crew : ∀ mg s₃, Topped M.D.P m₁ mg → Stand M (M.With (M.Side pg) 0) mg s₃ → (M.X (Goer M (Good M.D.P ops es) t n g) gs rs [] d).Sf (S.b + 188) s₃ by
    refine save_ok hM hA' hs₁.less (ht.to 4 rfl) (o := .i MARK) (a := MARK) ⟨by decide, rfl⟩ (by decide) fun s₂ hs₂ _ => ?_
    refine conv_try hM hA hg hs₂ hS.top (ht.to 5 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun m₂ s₃ e₂ hs₃ => ?_) fun m₂ l₂ s₃ e₂ hs₃ _ _ => ?_
    · exact retry_ok hM hA hA' hg hS.again hS.retry (by decide) (by decide) (quit _) hs₃ (fun m₃ l₃ s₄ _ e₃ hs₄ => crew m₃ s₄ (.inr ⟨m₂, l₃, e₂, e₃⟩) hs₄)
        (fun _ _ h => absurd h (by decide)) fun _ _ _ h => absurd rfl h
    · exact save_ok hM hA' hs₃.less (ht.to 6 rfl) (o := .i 0) (a := 0) ⟨by decide, rfl⟩ (by decide) fun s₄ hs₄ _ => crew m₂ s₄ (.inl ⟨l₂, e₂⟩) hs₄
  clear hs₁ hs₂
  intro mg s₃ e₀ hs₃
  refine conv_ok hM hA hg hs₃ hS.crew (ht.to 7 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (quit _) fun m₀ l₂ s₄ e₂ hs₄ x₂ _ => ?_
  rw [hS.pcrew] at e₂
  have hpl := Glue.crew_ok e₂
  have few := hpl.few
  have eG : Glue.GROUPS = 118 := rfl
  have n8 := hp.few
  have n5 := hp.stage
  have sm := hs₄.far.1.2
  replace hp := hp.page (u' := s₄.mem) fun hc h => h.page (by omega) sm
  replace v₁ := v₁.page (by decide) sm
  replace v₂ := v₂.page (by decide) sm
  replace hs₄ := hs₄.plain pl
  generalize l₂ 0 = G at *
  have hc := h.crews.items
  have hu := h.turn
  have ready := h.crewed hg
  have go := work_turns (t := t) ready hpl good_dead (goes_ok (before := rs) hM h.out hg hpl h.ends h.after good_dead fun b x hx => .inr ⟨m₀, b, ⟨m, m₁, mg, l₁, _, hb, e₁, e₀, hpl⟩, hx⟩) n8
  refine s_big (hu.to 0 rfl) fun _ => ?_
  refine s_mov (.inr rfl) (hu.to 1 rfl) (v := st) (page_val (by simp only [V_nat, ↓reduceIte]) v₂ rfl) (fun _ => ?_) (by show st < 2 ^ 64; omega)
  refine s_mov (.inr rfl) (hu.to 2 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hu.to 3 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hu.to 4 rfl) (v := n) (page_val (by simp only [V_nat, reduceCtorEq, ↓reduceIte]) v₁ rfl) (fun _ => ?_) (by show n < 2 ^ 64; omega)
  refine s_bin (hu.to 5 rfl) (reg_val _ .r12) fun _ => ?_
  refine s_cmp (.inr rfl) (hu.to 6 rfl) (reg_val _ .r15) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
  refine s_jcc (hu.to 7 rfl) (fun _ => ?_) fun _ => ?_
  rotate_left
  · refine s_mov (.inl rfl) (hu.to 8 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_jmp (hu.to 9 rfl) (hand_ok (E := Goer M _ t n g) d ⟨cover_pc ready, _, _, covered_ok ready go hp.base (hp.low.imp (fun h => ⟨h, by rw [show GATHER = 65536 from rfl]; omega⟩) id)
      (Nat.le_refl _) (Nat.le_add_right _ _) (by simp [hp.heard]) (fun _ _ => rfl) (by simp [hp.heard])
      (((((((hs₄.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).flags.put (by decide)) ?_ v₁ (fun r w e => ?_) ?_ ?_ ?_⟩)
    · simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
    · by_cases h3 : st = 3
      · obtain ⟨r', w', gp, -, -, h4, h5⟩ := hp.one h3
        cases e.symm.trans gp; exact ⟨h4, h5⟩
      · exact nomatch e.symm.trans (hp.none h3).1
    all_goals simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte, x₂, hp.heard, List.length_nil]
    all_goals omega
  refine s_mov (.inl rfl) (hc.to 0 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 1 rfl) (v := 2 ^ 30) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_cmp (.inr rfl) (hc.to 2 rfl) (reg_val _ .rcx) nofun (b := .i 3) (v := 3) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
  have hs₅ := (((((((hs₄.put (r := .rbx) (v := .ofNat 64 (2 ^ 46)) (st := ‹_›) (by decide)).put (r := .rcx) (v := .ofNat 64 st) (st := ‹_›) (by decide)).put (r := .r15) (v := .ofNat 64 G) (st := ‹_›) (by decide)).put (r := .r14) (v := .ofNat 64 G) (st := ‹_›) (by decide)).put (r := .r12) (v := .ofNat 64 n) (st := ‹_›) (by decide))))
  refine s_jcc (hc.to 3 rfl) (fun hj => ?_) fun hj => ?_
  · have hj : Cpu.Flags.zf _ = true := hj
    rw [hz] at hj
    have e3 : st = 3 := by simpa [V_flags, V_nat, V_add, Nat.mod_eq_of_lt (show st < 2 ^ 64 by omega)] using hj
    obtain ⟨r, w, gp, h2, h3, h4, h5⟩ := hp.one e3
    refine hand_ok (E := Goer M _ t n g) d ⟨again_pc ready, _, _, turns_ok ready go hp.base gp hp.said ⟨h2, h3⟩ _ n (n + G) _ rfl (Nat.le_refl _) (Nat.le_add_right _ _) (Nat.le_refl _)
      ⟨((((((((hs₄.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).flags.put (by decide)).put (by decide)).flags, ?_, ?_, ?_, ?_, h4, h5, v₁⟩⟩ <;>
      simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte, x₂]
    all_goals omega
  · have hj : Cpu.Flags.zf _ = false := hj
    rw [hz] at hj
    have e3 : st ≠ 3 := by simpa [V_flags, V_nat, V_add, Nat.mod_eq_of_lt (show st < 2 ^ 64 by omega)] using hj
    obtain ⟨gp, rfl⟩ := hp.none e3
    refine s_big (hc.to 4 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .rbx) (fun _ => ?_) (BitVec.isLt _)
    refine s_mov (.inl rfl) (hc.to 6 rfl) (v := 22) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine hand_ok (E := Goer M _ t 0 g) d ⟨hM.call_pc (hc.call 7 rfl), _, _, crew_boss ready go (by rw [show GATHER = 65536 from rfl]; omega) hp.base gp hp.said hp.heard
      ((((((((((((hs₄.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).flags.put (by decide)).put (by decide)).flags).put (by decide)).put (by decide)).put (by decide)) ?_ v₁ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte, x₂]
    all_goals omega

abbrev Any : Nat → List ReadEv → Prop := fun _ _ => True

theorem Stand.page (hp : Crew.Page pg) (h : Stand M (M.Side pg) m s) : Stand M M.Plain m s := ⟨h.sp, h.mem, h.kn, side_plain hp h.far⟩

/-- The loader at work, in any stage. -/
theorem ask_ok {E : X86.Ends} [M.Away E] (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) {n fd st a : Nat} (hfd : fd ≠ 0 → fileOf gs = some (.ofNat 64 fd)) {rs₀ : List ReadEv}
    (ends : ∀ rs, (st = 2 → rs = rs₀) → ∀ x, x ≠ .code 0 → E.run ⟨rs, [], x⟩)
    (stop : ∀ rs m' s' d, (st = 2 → rs = rs₀) → Stand M (M.With (M.Side pg) a) m' s' → (M.X E gs rs [] d).Sf (M.D.stop + 1) s')
    (help : ∀ rs m' s' d, st = 0 → Blank es m' → Stand M (M.With (M.Side pg) a) m' s' → AskRegs n fd st s' → (M.X E gs rs [] d).Sf (S.b + 110) s')
    (k : ∀ rs m' s' d, (st = 2 → rs = rs₀) → Blank es m' → Stand M (M.With (M.Side pg) a) m' s' → AskRegs n fd st s' → (M.X E gs rs [] d).Sf (S.b + 158) s') :
    ∀ rs m s d, (st = 2 → rs = rs₀) → Blank es m → Stand M (M.With (M.Side pg) a) m s → AskRegs n fd st s → (M.X E gs rs [] d).Sf (S.b + 60) s := by
  obtain ⟨f, hL, keeps⟩ := h.starts.loader
  exact load_ok (I := Blank es) h.ok h.text h.cells (side_clear h.ok) hg hL h.starts.lim h.starts.load hfd ends stop
    (fun m m' h0 hm c hc i => by rw [← h0 c hc i]; simp only [rd]; rw [hm c (fun e => h.noText (e ▸ hc)) fun e => h.noCells (e ▸ hc)]) (fun h0 he => keeps _ _ _ _ h0 he) help k

/-- The first process loads with no helper at work, and goes on. -/
theorem lone_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) {fd : Nat} (hfd : fd ≠ 0 → fileOf gs = some (.ofNat 64 fd)) (hb : Blank es m) (hs : Stand M M.Idle m s) (hp : Piped g n st s.mem) (hk : AskRegs n fd st s)
    (h1 : st ≠ 1 ∧ st ≠ 2) (help : ∀ rs m' s' d, st = 0 → Blank es m' → Stand M M.Idle m' s' → AskRegs n fd st s' → (M.X (Goer M (Good M.D.P ops es) t n g) gs rs [] d).Sf (S.b + 110) s')
    {d : (Goer M (Good M.D.P ops es) t n g).run ⟨rs, [], .killed⟩} : (M.X (Goer M (Good M.D.P ops es) t n g) gs rs [] d).Sf (S.b + 60) s := by
  have pl := hs.far.1.2
  refine ask_ok (rs₀ := []) h hg hfd (fun rs _ => good_dead rs) (fun rs _ _ _ _ hs' => halt_ok h.ok (good_dead rs) hs') (fun rs m' s' d e hb' hs' hk' => help rs m' s' d e hb' (hs'.plain pl) hk')
    (fun rs m' s' d _ hb' hs' hk' => ?_) rs m s d (fun e => absurd e h1.2) hb hs.side hk
  have sm := hs'.far.1.2
  replace hp := hp.page (u' := s'.mem) fun hc h => h.page (by omega) sm
  have hz := h.done
  have n5 := hp.stage
  obtain ⟨-, k13, -, k15⟩ := hk'
  refine s_cmp (.inr rfl) (hz.to 0 rfl) (reg_val _ .r15) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz1 _ => ?_
  refine s_jcc (hz.to 1 rfl) (fun _ => ?_) fun hj => ?_
  · refine s_cmp (.inr rfl) (hz.to 5 rfl) (reg_val _ .r15) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz2 _ => ?_
    refine s_jcc (hz.to 6 rfl) (fun _ => ?_) fun hj => ?_
    · refine behind_ok (st := st) h hg hb' ?_ ?_ ?_ ?_
      · exact (hs'.plain pl).flags.flags
      · exact hp
      · exact k13
      · exact k15
    · have hj : (!Cpu.Flags.zf _) = false := hj
      rw [hz2, V_flags, k15] at hj
      exact absurd (by simpa using hj) h1.2
  · have hj : (!Cpu.Flags.zf _) = false := hj
    rw [hz1, k15] at hj
    exact absurd (by simpa using hj) h1.1

/-- Helper `n`, from its start to its byte. It is asked nothing about its reads. -/
theorem helper_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) {fd w : Nat} (hfd : fd ≠ 0 → fileOf gs = some (.ofNat 64 fd)) (hb : Blank es m) (hs : Stand M M.Idle m s) (rb : V s .rbx = 2 ^ 46)
    (hw : Has s.mem (AREA.plus 4) 4 w) (r12 : V s .r12 ≤ READS) (r13 : V s .r13 = n) (r14 : V s .r14 = fd) (hn : n < 8) :
    Safe M.img M.e (Working M.img M.e Any w n) ⟨{ s with pc := M.pc (S.b + 149) }, gs, [], []⟩ := by
  have hM := h.ok
  have hS := h.starts
  let E := Working M.img M.e Any w n
  haveI : M.Away E := hM.away_call (R := E.run) fun _ h => h.at_
  have quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, [], x⟩ := fun _ _ _ => rfl
  have hh := h.help
  have hz := h.done
  show (M.X E gs [] [] rfl).Sf (S.b + 149) s
  refine poke_ok hM (idle_paged hM) hs (hh.to 39 rfl) (by decide) (page_ad rb) fun s₁ q₁ hs₁ v₁ o₁ => ?_
  rw [r13] at v₁
  replace hw := o₁ _ _ _ (by decide) (by decide) hw
  have pl := hs₁.far.1.2
  refine save_ok hM (side_cell hM) hs₁.side.less (hh.to 40 rfl) (o := .i HELPING) (a := HELPING) ⟨by decide, rfl⟩ (by decide) fun s₂ hs₂ q₂ => ?_
  generalize s₁.mem = pg at *
  refine s_mov (.inl rfl) (hh.to 41 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inr rfl) (hh.to 42 rfl) (reg_val _ .r13) (fun _ => ?_) (BitVec.isLt _)
  refine s_bin (hh.to 43 rfl) (o := .i 32) (v := 32) ⟨by decide, rfl⟩ fun _ => s_jmp (hh.to 44 rfl) ?_
  have say : ∀ rs m' s' d, Stand M (M.Side pg) m' s' → (M.X E gs rs [] d).Sf (S.b + 160) s' := fun rs m' s' d hs' => by
    have sm := hs'.far.2
    refine s_big (hz.to 2 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hz.to 3 rfl) (v := n) (page_val (by simp only [V_nat, ↓reduceIte]) (v₁.page (by decide) sm) rfl) (fun _ => ?_) (by show n < 2 ^ 64; omega)
    refine s_jmp (hz.to 4 rfl) (tell_ok (D := Any) hM hg h.shell (((hs'.page pl).put (by decide)).put (by decide)) ?_ ?_ (by omega) (.inr (.inr ⟨rfl, trivial⟩)) (hw.page (by decide) sm)) <;>
      simp only [V_nat, reduceCtorEq, ↓reduceIte]
    omega
  refine ask_ok (E := E) (rs₀ := []) (n := n) (fd := fd) (st := 1) (a := HELPING) h hg hfd (fun rs _ => quit rs) (fun rs m' s' d _ hs' => ?_) (fun _ _ _ _ e => absurd e (by decide))
    (fun rs m' s' d _ _ hs' hk' => ?_) [] m _ _ (fun _ => rfl) hb (((hs₂.put (by decide)).put (by decide)).put (by decide)) ?_
  · exact retry_ok hM (side_clear hM) (side_cell hM) hg hS.again hS.retry (by decide) (by decide) (quit _) hs' (fun _ _ _ h => absurd h (by decide)) (fun m₃ s₃ _ hs₃ => say _ m₃ s₃ _ hs₃.less)
      fun _ _ _ _ h => absurd rfl h
  · refine s_cmp (.inr rfl) (hz.to 0 rfl) (reg_val _ .r15) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz1 _ => ?_
    refine s_jcc (hz.to 1 rfl) (fun hj => ?_) fun _ => ?_
    · have hj : (!Cpu.Flags.zf _) = true := hj
      rw [hz1, hk'.2.2.2] at hj
      simp at hj
    · exact say rs m' _ d hs'.less.flags
  · simp only [AskRegs, V_nat, V_add, reduceCtorEq, ↓reduceIte, q₂, q₁]
    exact ⟨r12, r13, r14, trivial⟩

/-- `n` helpers are at work; `fd` is the file. -/
structure Manned (M : Im) (m : Mem) (n fd r w : Nat) (s : Cpu.State) : Prop where
  stand : Stand M M.Idle m s
  rbx : V s .rbx = 2 ^ 46
  r12 : V s .r12 ≤ READS
  r13 : V s .r13 = n
  r14 : V s .r14 = fd
  one : Has s.mem (AREA.plus 0) 4 r
  other : Has s.mem (AREA.plus 4) 4 w

theorem Manned.regs {fd r w : Nat} {s' : Cpu.State} (h : Manned M m n fd r w s) (hm : s'.mem = s.mem) (e : ∀ r ∈ [Gpr.rsp, .rbx, .r12, .r13, .r14], V s' r = V s r) : Manned M m n fd r w s' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  exact ⟨⟨e.1.trans h.stand.sp, hm ▸ h.stand.mem, hm ▸ h.stand.kn, hm ▸ h.stand.far⟩, e.2.1.trans h.rbx, e.2.2.1.symm ▸ h.r12, e.2.2.2.1.trans h.r13, e.2.2.2.2.trans h.r14, hm ▸ h.one, hm ▸ h.other⟩

/-- All helpers have said their byte: the first process takes their reads for its own and loads what is left. -/
theorem gather_turns (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) (hb : Blank es m) (hn : n ≤ 8) :
    Turns M U (S.b + 199) gs Any (Alone M.img M.e (Good M.D.P ops es) 2) rs m 0 n n GATHER := by
  refine ⟨Nat.zero_le _, by omega, fun k _ _ _ _ h1 h2 => by omega, fun kids g m' s v gb _ hk h2 h3 _ em hs r12 r15 _ hw => ?_⟩
  have h2 : g.High := h2.resolve_left fun h => h.2 rfl
  refine .mk ⟨rfl, rfl, nofun⟩ (.inl ⟨gb ▸ h3, .inr h2, fun l _ => alone_of ?_⟩)
  have hc := h.crews.items
  have hz := h.done
  have ha : V s .r12 < 2 ^ 64 := BitVec.isLt _
  have eG : GATHER = 65536 := rfl
  show (M.X (Goer M (Good M.D.P ops es) 1 kids (g.next kids)) gs (rs ++ l) [] (good_dead _ _ nofun)).Sf (S.b + 199 + 72) s
  refine s_cmp (.inr rfl) (hc.to 72 rfl) (reg_val _ .r15) nofun (b := .i GATHER) (v := GATHER) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz1 _ => ?_
  refine s_jcc (hc.to 73 rfl) (fun _ => ?_) fun hj => ?_
  · refine s_mov (.inr rfl) (hz.to 18 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
    refine s_mov (.inl rfl) (hz.to 19 rfl) (v := 3) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hz.to 20 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hz.to 21 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => s_jmp (hz.to 22 rfl) ?_) (by decide)
    refine lone_ok h hg (m := m') (n := kids) (st := 3) (fd := 0) (g := g.next kids) (fun h => absurd rfl h) (fun c hc i => ?_) ?_
      ⟨rfl, rfl, rfl, by omega, by decide, .inr h2, fun _ => ?_, fun h => absurd rfl h⟩ ?_ (by decide) fun _ _ _ _ h => absurd h (by decide)
    rotate_left
    · exact ((((hs.flags.put (by decide)).put (by decide)).put (by decide)).put (by decide))
    rotate_right
    · rw [← hb c hc i]; simp only [rd]; rw [em c fun e => h.noText (e ▸ hc)]
    · obtain ⟨r, w, e, h2, h3⟩ := h2
      exact ⟨r, w, e, h2, h3, hw r w e⟩
    · simp only [AskRegs, V_nat, V_flags, reduceCtorEq, ↓reduceIte]
      have eR : READS = 2 ^ 30 := rfl
      exact ⟨by omega, by omega, by decide, by decide⟩
  · have hj : Cpu.Flags.zf _ = false := hj
    rw [hz1, r15] at hj
    simp at hj

theorem wait_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) (hb : Blank es m) {fd r w : Nat} (h0 : fd ≠ 0) (hf : fileOf gs = some (.ofNat 64 fd)) {g : Heard} (gb : g.base = 0) (gp : g.pipe = some (r, w))
    (gd : g.said = 0) (h2 : 2 ≤ r ∧ 2 ≤ w) (hs : Manned M m n fd r w s) (hn : n ≤ 8) :
    Boss M.img M.e Any (Alone M.img M.e (Good M.D.P ops es) 2) rs n g ⟨{ s with pc := M.pc (S.b + 146) }, gs, rs, []⟩ := by
  have hM := h.ok
  have hh := h.help
  have hz := h.done
  refine seg (fun j s => j = S.b + 199 + 16 ∧ ∃ m', Blank es m' ∧ Mid M m' 0 n n GATHER r w s) ?_
    fun _ s ⟨e, m', hb', hs⟩ => e ▸ turns_ok (h.crewed hg) (gather_turns h hg hb' hn) gb gp gd h2 _ n n s rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hs
  refine s_mov (.inl rfl) (hh.to 36 rfl) (v := 2) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inr rfl) (hh.to 37 rfl) (reg_val _ .r13) (fun _ => s_jmp (hh.to 38 rfl) ?_) (BitVec.isLt _)
  have pl := hs.stand.far.1.2
  refine ask_ok (pg := s.mem) (rs₀ := rs) (n := n) (fd := fd) (st := 2) (a := 0) h hg (fun _ => hf) (fun rs' e x hx => e rfl ▸ still_quit x hx) (fun rs' m' s' d e hs' => by obtain rfl := e rfl; exact halt_ok hM still_quit hs')
    (fun _ _ _ _ e => absurd e (by decide)) (fun rs' m' s' d e hb' hs' hk' => ?_) rs m _ _ (fun _ => rfl) hb ((hs.stand.side.put (by decide)).put (by decide)) ?_
  · obtain rfl := e rfl
    have sm := hs'.far.1.2
    have c0 := hs.one.page (by decide) sm
    have c4 := hs.other.page (by decide) sm
    obtain ⟨-, k13, k14, k15⟩ := hk'
    refine s_cmp (.inr rfl) (hz.to 0 rfl) (reg_val _ .r15) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz1 _ => ?_
    refine s_jcc (hz.to 1 rfl) (fun _ => ?_) fun hj => ?_
    rotate_left
    · have hj : (!Cpu.Flags.zf _) = false := hj
      rw [hz1, k15] at hj
      simp at hj
    refine s_cmp (.inr rfl) (hz.to 5 rfl) (reg_val _ .r15) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz2 _ => ?_
    refine s_jcc (hz.to 6 rfl) (fun hj => ?_) fun _ => ?_
    · have hj : (!Cpu.Flags.zf _) = true := hj
      rw [hz2, V_flags, k15] at hj
      simp at hj
    refine s_mov (.inr rfl) (hz.to 7 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
    refine s_mov (.inl rfl) (hz.to 8 rfl) (v := 3) ⟨by decide, rfl⟩ (fun st' => ?_) (by decide)
    generalize hs4 : put _ Gpr.rax _ st' = s₄
    have hs₄ : Stand M M.Idle m' s₄ := by rw [← hs4]; exact (((hs'.plain pl).flags.flags.put (by decide)).put (by decide))
    have b1 : V s₄ .rax = 3 := by rw [← hs4]; simp only [V_nat, ↓reduceIte]
    have b2 : V s₄ .rdi = fd := by rw [← hs4]; simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte, k14]; exact Nat.mod_eq_of_lt (k14 ▸ BitVec.isLt _)
    have b3 : V s₄ .r13 = n := by rw [← hs4]; simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte, k13]
    have e4 : s₄.mem = s'.mem := by rw [← hs4]; rfl
    rw [← e4] at c0 c4
    have b6 : fileOf gs = some (s₄.get .rdi) := hf.trans (congrArg some (by rw [← reg_nat, b2]))
    have eG : GATHER = 65536 := rfl
    clear hs4
    refine Safe.file (hz.call 9 rfl 0 none rfl).1 d (.inl b1) b6 fun v q' hq => ?_
    obtain ⟨s₅, rfl, a1, _, a3⟩ := res_ok (hz.call 9 rfl) hq
    have hs₅ : Stand M M.Idle m' s₅ := ⟨(a3 .rsp nofun nofun nofun).trans hs₄.sp, a1 ▸ hs₄.mem, a1 ▸ hs₄.kn, a1 ▸ hs₄.far⟩
    replace b3 := (a3 .r13 nofun nofun nofun).trans b3
    rw [← a1] at c0 c4
    refine s_big (hz.to 10 rfl) fun _ => ?_
    refine s_mov (.inr rfl) (hz.to 11 rfl) (reg_val _ .r13) (fun _ => ?_) (BitVec.isLt _)
    refine s_mov (.inr rfl) (hz.to 12 rfl) (reg_val _ .r13) (fun _ => ?_) (BitVec.isLt _)
    refine s_mov (.inl rfl) (hz.to 13 rfl) (v := GATHER) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hz.to 14 rfl) (v := 2 ^ 30) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hz.to 15 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine poke_ok hM (idle_paged hM) ((((((hs₅.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)) (hz.to 16 rfl) (by decide)
      (page_ad (by simp only [V_nat, reduceCtorEq, ↓reduceIte])) fun s₆ q₆ hs₆ v₆ o₆ => ?_
    simp only [V_nat, ↓reduceIte] at v₆
    refine s_jmp (hz.to 17 rfl) (pt_ok (again_pc (h.crewed hg)) ⟨rfl, m', hb', hs₆, ?_, ?_, ?_, ?_, o₆ _ _ _ (by decide) (by decide) c0, o₆ _ _ _ (by decide) (by decide) c4, v₆⟩) <;>
      simp only [q₆, V_nat, reduceCtorEq, ↓reduceIte, b3] <;> omega
  · simp only [AskRegs, V_nat, reduceCtorEq, ↓reduceIte]
    exact ⟨hs.r12, hs.r13, hs.r14, trivial⟩

theorem forks_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) (hb : Blank es m) {fd r w : Nat} (h0 : fd ≠ 0) (hf : fileOf gs = some (.ofNat 64 fd)) {g : Heard} (gb : g.base = 0) (gp : g.pipe = some (r, w))
    (gd : g.said = 0) (h2 : 2 ≤ r ∧ 2 ≤ w) : ∀ k n s, HELPERS - n = k → n ≤ HELPERS → Manned M m n fd r w s →
    Boss M.img M.e Any (Alone M.img M.e (Good M.D.P ops es) 2) rs n g ⟨{ s with pc := M.pc (S.b + 134) }, gs, rs, []⟩ := by
  intro k
  have hM := h.ok
  have hh := h.help
  have eH : HELPERS ≤ 8 := by decide
  have pw : M.pc M.D.back ≠ M.pc (S.b + 146) := hM.pc_ne (hh.to 36 rfl) fun _ _ => by simp [I.ins]
  have pa : M.pc M.D.back ≠ M.pc (S.b + 134) := hM.pc_ne (hh.to 24 rfl) fun _ _ => by simp [I.ins]
  induction k with
  | zero =>
    intro n s e hn hs
    refine seg (fun j s => j = S.b + 146 ∧ Manned M m n fd r w s) ?_ fun _ s ⟨e, hs⟩ => e ▸ wait_ok h hg hb h0 hf gb gp gd h2 hs (by omega)
    refine s_cmp (.inr rfl) (hh.to 24 rfl) (reg_val _ .r13) nofun (b := .i HELPERS) (v := HELPERS) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ hcf => ?_
    refine s_jcc (hh.to 25 rfl) (fun _ => pt_ok pw ⟨rfl, hs.regs rfl fun _ _ => rfl⟩) fun hj => ?_
    have hj : (!Cpu.Flags.cf _) = false := hj
    rw [hcf, hs.r13] at hj
    have : n < HELPERS := by simp only [Bool.not_eq_false'] at hj; exact of_decide_eq_true hj
    omega
  | succ k ih =>
    intro n s e hn hs
    refine seg (fun j s => j = S.b + 137 ∧ Manned M m n fd r w s ∧ V s .rax = 57) ?_ fun _ t ⟨e1, ht, a1⟩ => e1 ▸ ?_
    · refine s_cmp (.inr rfl) (hh.to 24 rfl) (reg_val _ .r13) nofun (b := .i HELPERS) (v := HELPERS) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ hcf => ?_
      refine s_jcc (hh.to 25 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : (!Cpu.Flags.cf _) = true := hj
        rw [hcf, hs.r13] at hj
        have : ¬ n < HELPERS := by simp only [Bool.not_eq_true'] at hj; exact of_decide_eq_false hj
        omega
      refine s_mov (.inl rfl) (hh.to 26 rfl) (v := 57) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
      exact pt_ok (hM.call_pc (hh.call 27 rfl)) ⟨rfl, hs.regs rfl fun r hr => V_ne (by rintro rfl; simp at hr), by simp only [V_nat, ↓reduceIte]⟩
    clear hs
    have hs := ht
    have sys : M.Items (S.b + 137) [none] := hh.call 27 rfl
    refine call_boss sys (.fork a1 gp h2.1 h2.2 (by omega) (fun q' hq => ?_) (fun a q' hq h0 he => ?_) fun a q' hq he => ?_)
    all_goals obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
    all_goals have hs' : Manned M m n fd r w s' := hs.regs b1 fun q hq => b3 q (by rintro rfl; simp at hq) (by rintro rfl; simp at hq) (by rintro rfl; simp at hq)
    · haveI : M.Away (Working M.img M.e Any w n) := hM.away_call (R := (Working M.img M.e Any w n).run) fun _ h => h.at_
      show (M.X (Working M.img M.e Any w n) gs [] [] rfl).Sf (S.b + 138) s'
      refine s_cmp (.inr rfl) (hh.to 28 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
      refine s_jcc (hh.to 29 rfl) (fun _ => ?_) fun hj => ?_
      · exact helper_ok h hg (fun _ => hf) hb hs'.stand.flags hs'.rbx hs'.other hs'.r12 hs'.r13 hs'.r14 (by omega)
      · have hj : Cpu.Flags.zf _ = false := hj
        rw [hz, b2] at hj
        simp at hj
    · have he : ¬ 2 ^ 64 - 4095 ≤ a.toNat := he
      refine seg (fun j s => j = S.b + 134 ∧ Manned M m (n + 1) fd r w s) ?_ fun _ s ⟨e, hs⟩ => e ▸ ih (n + 1) s (by omega) (by omega) hs
      refine s_cmp (.inr rfl) (hh.to 28 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
      refine s_jcc (hh.to 29 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : Cpu.Flags.zf _ = true := hj
        rw [hz, b2] at hj
        exact absurd (BitVec.eq_of_toNat_eq (of_decide_eq_true hj)) h0
      refine s_big (hh.to 30 rfl) fun _ => ?_
      refine s_cmp (.inr rfl) (hh.to 31 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun _ _ hcf => ?_
      refine s_jcc (hh.to 32 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : (!Cpu.Flags.cf _) = true := hj
        rw [hcf] at hj
        simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_true', decide_eq_false_iff_not] at hj
        omega
      refine s_bin (hh.to 33 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
      have e13 := hs'.r13
      have rb := hs'.rbx
      refine poke_ok hM (idle_paged hM) (c := KIDS + 8 * n) (((hs'.stand.flags.put (by decide)).flags).put (by decide)) (hh.to 34 rfl) (by simp only [KIDS]; omega) ?_ fun s₁ q₁ hs₁ _ o₁ => ?_
      · refine BitVec.eq_of_toNat_eq ?_
        rw [Crew.area_nat (by simp only [KIDS]; omega)]
        show (_ + _ * BitVec.ofNat 64 (64 / 8) + BitVec.ofNat 64 (KIDS - 8)).toNat = _
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        have x1 : ∀ {r : Gpr} {s : Cpu.State}, (s.get r).toNat = V s r := rfl
        simp only [x1, V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte, KIDS, rb, e13]
        omega
      refine s_jmp (hh.to 35 rfl) (pt_ok pa ⟨rfl, hs₁, ?_, ?_, ?_, ?_, o₁ 0 4 r (by decide) (.inl (by simp only [KIDS]; omega)) hs'.one, o₁ 4 4 w (by decide) (.inl (by simp only [KIDS]; omega)) hs'.other⟩) <;>
        simp only [q₁, V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
      · exact rb
      · exact hs'.r12
      · omega
      · exact hs'.r14
    · have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      have ha := a.isLt
      refine seg (fun j s => j = S.b + 146 ∧ Manned M m n fd r w s) ?_ fun _ s ⟨e, hs⟩ => e ▸ wait_ok h hg hb h0 hf gb gp gd h2 hs (by omega)
      refine s_cmp (.inr rfl) (hh.to 28 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
      refine s_jcc (hh.to 29 rfl) (fun hj => ?_) fun _ => ?_
      · have hj : Cpu.Flags.zf _ = true := hj
        rw [hz, b2] at hj
        have := of_decide_eq_true hj
        omega
      refine s_big (hh.to 30 rfl) fun _ => ?_
      refine s_cmp (.inr rfl) (hh.to 31 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun _ _ hcf => ?_
      refine s_jcc (hh.to 32 rfl) (fun _ => pt_ok pw ⟨rfl, hs'.regs rfl fun r hr => V_ne (by rintro rfl; simp at hr)⟩) fun hj => ?_
      have hj : (!Cpu.Flags.cf _) = false := hj
      rw [hcf] at hj
      simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_false', decide_eq_true_eq] at hj
      omega

/-- No helper came to work. -/
theorem none_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) (hb : Blank es m) {g : Heard} (gb : g.base = 0) (gl : g.pipe = none ∨ g.High) {j : Nat} (hs : Stand M M.Idle m s) (r12 : V s .r12 ≤ READS) (r13 : V s .r13 = 0) (r14 : V s .r14 = 0)
    (hst : st = 3 ∨ st = 4) (hp : Piped (g.next 0) 0 st s.mem)
    (run : ∀ rs d, (∀ s', Stand M M.Idle m s' → s'.mem = s.mem → AskRegs 0 0 st s' → (M.X (Goer M (Good M.D.P ops es) 1 0 (g.next 0)) gs rs [] d).Sf (S.b + 156) s') → (M.X (Goer M (Good M.D.P ops es) 1 0 (g.next 0)) gs rs [] d).Sf j s) :
    Boss M.img M.e Any (Alone M.img M.e (Good M.D.P ops es) 2) rs 0 g ⟨{ s with pc := M.pc j }, gs, rs, []⟩ := by
  refine .mk ⟨rfl, rfl, nofun⟩ (.inl ⟨fun i _ hi => absurd hi (Nat.not_lt_zero i), gl, fun l _ => alone_of (run (rs ++ l) (good_dead _ _ nofun) fun s' hs' e hk => ?_)⟩)
  have hh := h.help
  refine s_mov (.inl rfl) (hh.to 46 rfl) (v := ALONE) ⟨by decide, rfl⟩ (fun _ => s_jmp (hh.to 47 rfl) ?_) (by decide)
  refine lone_ok h hg (m := m) (n := 0) (st := st) (fd := 0) (g := g.next 0) (fun h => absurd rfl h) hb (hs'.put (by decide)) (e ▸ hp) ?_ (by omega) fun _ _ _ _ h => by omega
  simpa only [AskRegs, V_nat, reduceCtorEq, ↓reduceIte] using hk

/-- The loader asks for helpers: the first process makes the pipe and the file and starts them. -/
theorem help_ok (h : M.All ops fs es S W U F cover) (hg : M.Guards gs) (hb : Blank es m) (hs : Stand M M.Idle m s) (hk : AskRegs 0 0 0 s) {d : (Goer M (Good M.D.P ops es) 2 0 {}).run ⟨rs, [], .killed⟩} :
    (M.X (Goer M (Good M.D.P ops es) 2 0 {}) gs rs [] d).Sf (S.b + 110) s := by
  have hM := h.ok
  have hh := h.help
  obtain ⟨k12, k13, k14, k15⟩ := hk
  refine s_big (hh.to 0 rfl) fun _ => ?_
  refine s_mov (.inr rfl) (hh.to 1 rfl) (reg_val _ .rbx) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inl rfl) (hh.to 2 rfl) (v := 22) ⟨by decide, rfl⟩ (fun st' => ?_) (by decide)
  generalize hs1 : put _ Gpr.rax _ st' = s₁
  have hs₁ : Stand M M.Idle m s₁ := by rw [← hs1]; exact (((hs.put (by decide)).put (by decide)).put (by decide))
  have a1 : V s₁ .rax = 22 := by rw [← hs1]; simp only [V_nat, ↓reduceIte]
  have a2 : V s₁ .rdi = 2 ^ 46 := by rw [← hs1]; simp only [V_nat, reduceCtorEq, ↓reduceIte]
  have a3 : V s₁ .rbx = 2 ^ 46 := by rw [← hs1]; simp only [V_nat, reduceCtorEq, ↓reduceIte]
  have a4 : ∀ q, q ≠ .rax → q ≠ .rdi → q ≠ .rbx → V s₁ q = V s q := fun q h1 h2 h3 => by rw [← hs1]; simp only [V_nat, h1, h2, h3, ↓reduceIte]
  clear hs1
  replace k12 := (a4 .r12 nofun nofun nofun).symm ▸ k12
  replace k13 := (a4 .r13 nofun nofun nofun).trans k13
  replace k14 := (a4 .r14 nofun nofun nofun).trans k14
  refine hand_ok d ⟨hM.call_pc (hh.call 3 rfl), Any, rs, ?_⟩
  refine pipe_ok (no := S.b + 155) hM (Im.Items.pipe (a := []) hh rfl) (hM.pc_ne (hh.to 12 rfl) fun _ _ => by simp [I.ins]) (hM.pc_ne (hh.to 45 rfl) fun _ _ => by simp [I.ins]) rfl hs₁ a3 a1 a2
    (fun r w s₂ h2 hs₂ c0 c4 _ k => ?_) fun s₂ hs₂ _ k => ?_
  rotate_left
  · refine none_ok (st := 4) h hg hb rfl (.inl rfl) hs₂ ((k .r12 nofun nofun nofun).symm ▸ k12) ((k .r13 nofun nofun nofun).trans k13) ((k .r14 nofun nofun nofun).trans k14) (.inr rfl)
      ⟨rfl, rfl, rfl, by decide, by decide, .inl rfl, nofun, fun _ => ⟨rfl, rfl⟩⟩ fun rs d go => ?_
    refine s_mov (.inl rfl) (hh.to 45 rfl) (v := 4) ⟨by decide, rfl⟩ (fun _ => go _ (hs₂.put (by decide)) rfl ?_) (by decide)
    simp only [AskRegs, V_nat, reduceCtorEq, ↓reduceIte]
    exact ⟨(k .r12 nofun nofun nofun).symm ▸ k12, (k .r13 nofun nofun nofun).trans k13, (k .r14 nofun nofun nofun).trans k14, trivial⟩
  replace k12 := (k .r12 nofun nofun nofun).symm ▸ k12
  replace k13 := (k .r13 nofun nofun nofun).trans k13
  replace k14 := (k .r14 nofun nofun nofun).trans k14
  replace a3 := (k .rbx nofun nofun nofun).trans a3
  clear k a1 a2 a4 hs₁
  refine seg (fun j s => j = S.b + 127 ∧ Manned M m 0 0 r w s ∧ V s .r15 = 3 ∧ V s .rax = 319) ?_ fun _ s₃ ⟨e, hs₃, a15, a1⟩ => e ▸ ?_
  · refine s_mov (.inl rfl) (hh.to 12 rfl) (v := 3) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inr rfl) (hh.to 13 rfl) (reg_val _ .rbx) (fun _ => ?_) (BitVec.isLt _)
    refine s_bin (hh.to 14 rfl) (o := .i 56) (v := 56) ⟨by decide, rfl⟩ fun _ => ?_
    refine s_mov (.inl rfl) (hh.to 15 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hh.to 16 rfl) (v := 319) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine pt_ok (hM.call_pc (hh.call 17 rfl)) ⟨rfl, ⟨(((((hs₂.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)), ?_, ?_, ?_, ?_, c0, c4⟩, ?_, ?_⟩ <;>
      simp only [V_nat, V_add, reduceCtorEq, ↓reduceIte]
    · exact a3
    · exact k12
    · exact k13
    · exact k14
  clear hs₂ c0 c4 a3 k12 k13 k14
  have sys : M.Items (S.b + 127) [none] := hh.call 17 rfl
  have keep : ∀ {s'}, s'.mem = s₃.mem → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s₃ r) → Manned M m 0 0 r w s' ∧ V s' .r15 = 3 := fun e k =>
    ⟨hs₃.regs e fun q hq => k q (by rintro rfl; simp at hq) (by rintro rfl; simp at hq) (by rintro rfl; simp at hq), (k .r15 nofun nofun nofun).trans a15⟩
  have lone : ∀ {g : Heard} {a : Cpu.Word} s', g.base = 0 → g.pipe = some (r, w) → a = 0 ∨ isError a → V s' .rax = a.toNat → Manned M m 0 0 r w s' ∧ V s' .r15 = 3 →
      Boss M.img M.e Any (Alone M.img M.e (Good M.D.P ops es) 2) rs 0 g ⟨{ s' with pc := M.pc (S.b + 128) }, gs, rs, []⟩ := fun {g a} s' gb gp he b2 ⟨hs, b15⟩ => by
    refine none_ok (st := 3) h hg hb gb (.inr ⟨r, w, gp, h2⟩) hs.stand hs.r12 hs.r13 hs.r14 (.inl rfl) ⟨rfl, rfl, rfl, by decide, by decide, .inr ⟨r, w, gp, h2⟩, fun _ => ⟨r, w, gp, h2.1, h2.2, hs.one, hs.other⟩, fun h => absurd rfl h⟩ fun rs d go => ?_
    have go : ∀ s'', s''.mem = s'.mem → (∀ q, q ≠ .rdx → V s'' q = V s' q) → (M.X (Goer M (Good M.D.P ops es) 1 0 (g.next 0)) gs rs [] d).Sf (S.b + 156) s'' := fun s'' e k =>
      go s'' ⟨(k .rsp nofun).trans hs.stand.sp, e ▸ hs.stand.mem, e ▸ hs.stand.kn, e ▸ hs.stand.far⟩ e ⟨(k .r12 nofun).symm ▸ hs.r12, (k .r13 nofun).trans hs.r13, (k .r14 nofun).trans hs.r14, (k .r15 nofun).trans b15⟩
    refine s_big (hh.to 18 rfl) fun _ => ?_
    refine s_cmp (.inr rfl) (hh.to 19 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun _ _ hcf => ?_
    refine s_jcc (hh.to 20 rfl) (fun _ => go _ rfl fun q h => V_ne h) fun hj => ?_
    refine s_cmp (.inr rfl) (hh.to 21 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
    refine s_jcc (hh.to 22 rfl) (fun _ => go _ rfl fun q h => V_ne h) fun hj' => ?_
    have hj : (!Cpu.Flags.cf _) = false := hj
    have hj' : Cpu.Flags.zf _ = false := hj'
    rw [hcf] at hj
    rw [hz] at hj'
    simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at hj hj'
    rcases he with rfl | he
    · exact absurd rfl hj'
    · have he : 2 ^ 64 - 4095 ≤ a.toNat := he
      omega
  refine call_boss sys (.file a1 rfl rfl (fun a q' hq he => ?_) (fun q' hq => ?_) fun a q' hq h0 he => ?_)
  all_goals obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok sys hq
  · exact lone s' rfl rfl (.inr he) b2 (keep b1 b3)
  · exact lone (a := 0) s' rfl rfl (.inl rfl) b2 (keep b1 b3)
  · obtain ⟨hs', -⟩ := keep b1 b3
    have he : ¬ 2 ^ 64 - 4095 ≤ a.toNat := he
    have a0 : a.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    have hg' : M.Guards (filed a :: gs) := ⟨.tail _ hg.mem, fun ht => by
      rcases List.mem_cons.mp ht with ht | ht
      · exact h0 (congrArg Range.start ht).symm
      · exact hg.whole ht⟩
    have hf : fileOf (filed a :: gs) = some (.ofNat 64 a.toNat) := (fileOf_filed h0 gs).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    refine seg (fun j s => j = S.b + 134 ∧ Manned M m 0 a.toNat r w s) ?_ fun _ s ⟨e, hs⟩ => e ▸ forks_ok h hg' hb a0 hf rfl rfl rfl h2 HELPERS 0 s rfl (Nat.zero_le _) hs
    refine s_big (hh.to 18 rfl) fun _ => ?_
    refine s_cmp (.inr rfl) (hh.to 19 rfl) (reg_val _ .rax) nofun (b := .r .rdx) (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun _ _ hcf => ?_
    refine s_jcc (hh.to 20 rfl) (fun hj => ?_) fun _ => ?_
    · have hj : (!Cpu.Flags.cf _) = true := hj
      rw [hcf] at hj
      simp only [V_nat, reduceCtorEq, ↓reduceIte, b2, Bool.not_eq_true', decide_eq_false_iff_not] at hj
      omega
    refine s_cmp (.inr rfl) (hh.to 21 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
    refine s_jcc (hh.to 22 rfl) (fun hj => ?_) fun _ => ?_
    · have hj : Cpu.Flags.zf _ = true := hj
      rw [hz] at hj
      simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2, decide_eq_true_eq] at hj
      exact absurd hj a0
    refine s_mov (.inr rfl) (hh.to 23 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
    refine pt_ok (hM.pc_ne (hh.to 24 rfl) fun _ _ => by simp [I.ins]) ⟨rfl, ((hs'.stand.put (by decide)).flags.flags.put (by decide)), ?_, ?_, ?_, ?_, hs'.one, hs'.other⟩ <;>
      simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte, b2]
    · exact hs'.rbx
    · exact hs'.r12
    · exact hs'.r13
    · exact Nat.mod_eq_of_lt a.isLt

end Soulgem.C
