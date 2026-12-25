import Soulgem.Image.Goes
import Soulgem.Image.Boot
import Soulgem.Image.Loader
import Soulgem.Checker.Infer.Frame
import Soulgem.Machine.OneSound

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Boss Before)
open R (Stmt Fn Mem Loc Col rd Spares)
open Crew (AREA)

section
variable {P : Fn → Stmt} {ops fs : List Fn} {m m' m₀ : Mem}

theorem spares_ev {cs : List Col} {gs : List Nat} (h : Spares P fs cs gs) {f : Fn} (hf : f ∈ fs) {l l' : Loc} (he : Ev P (P f) m l (.go m' l')) : R.Apart cs gs m m' :=
  let ⟨_, n, hn⟩ := he; R.spares_fn h hf (n := n) (l := l) m' (by rw [hn]; rfl)

theorem spares_stop {cs : List Col} {gs : List Nat} (h : Spares P fs cs gs) {f : Fn} (hf : f ∈ fs) {l : Loc} (he : Ev P (P f) m l (.stop m')) : R.Apart cs gs m m' :=
  let ⟨_, n, hn⟩ := he; R.spares_fn h hf (n := n) (l := l) m' (by rw [hn]; rfl)

theorem Reach.spares {cs : List Col} {gs : List Nat} (h : Spares P fs cs gs) (ho : ∀ f ∈ ops, f ∈ fs) (ha : .again ∈ fs) (hr : Reach P ops m m') : R.Apart cs gs m m' := by
  induction hr with
  | refl => exact .refl _
  | call f as n _ hf he ih => exact ih.trans (spares_ev h (ho f hf) ⟨nofun, n, he⟩)
  | again f as _ hf hv he ih => exact (ih.trans (spares_stop h (ho f hf) hv)).trans (spares_ev h ha he)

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
  | text _ e ih => exact fun i => (by simp only [rd, e .cu nofun] : _ = _).trans (ih i)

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

structure StartAt where
  b : Nat
  low : Nat
  lowLen : Nat
  stackLen : Nat
  loader : Nat
  fetch : Nat
  lim : Nat
  no : Nat
  gate : FnI
  top : FnI
  again : FnI
  crew : FnI

def StartAt.tail (S : StartAt) : List Item :=
  [some (.st .W64 (.sl 0) (.i 0)), some (.call S.gate.entry), some (.st .W64 (.sl 0) (.i MARK)), some (.call S.top.entry), some (.st .W64 (.sl 0) (.i 0)), some (.call S.crew.entry)]

structure Im.Starts (M : Im) (S : StartAt) (es : List Col) (T : Region) : Prop where
  areas : M.Items S.b ((M.areas S.low S.lowLen S.stackLen [pageArea]).flatMap (Area.items M.quit) ++ [some (.big .rsp M.sp)])
  load : M.Items (S.b + 51) [some (.call S.loader), some (.big .rsp M.sp)]
  tail : M.Items (S.b + 53) S.tail
  ok : ∀ a ∈ M.areas S.low S.lowLen S.stackLen [pageArea], a.Ok
  stack : M.K.top + 16 ≤ M.K.bot + S.stackLen
  loader : M.Loader es S.loader S.fetch S.no S.lim (M.pc (S.b + 51 + 1)) T
  gate : M.Conv .gate 0 S.gate
  top : M.Conv .top 0 S.top
  again : M.Conv .again 0 S.again
  retry : M.Items (M.D.stop + 4) (retryHead S.again.entry (S.b + 58))
  crew : M.Conv .crew 0 S.crew
  pcrew : M.D.P .crew = Glue.crew
  entry : M.pc S.b = .ofBitVec M.e.entry

def Blank (es : List Col) (m : Mem) : Prop := ∀ c ∈ es, ∀ i, rd m c i = 0

def Topped (P : Fn → Stmt) (m m' : Mem) : Prop :=
  (∃ l, Ev P (P .top) m (R.args []) (.go m' l)) ∨ ∃ m₁ l, Ev P (P .top) m (R.args []) (.stop m₁) ∧ Ev P (P .again) m₁ (R.args []) (.go m' l)

def Began (P : Fn → Stmt) (es : List Col) (m₀ : Mem) : Prop :=
  ∃ m m₁ m₂ l G, Blank es m ∧ Ev P (P .gate) m (R.args []) (.go m₁ l) ∧ Topped P m₁ m₂ ∧ Glue.Planned m₂ m₀ G

/-- A run prints nothing and does not end with 0, or all runs were done and the report printed. -/
def Good (P : Fn → Stmt) (ops lops : List Fn) (es : List Col) (x : Run) : Prop :=
  (x.reported = [] ∧ x.exit ≠ .code 0) ∨ ∃ m₀ before, Began P es m₀ ∧ Closes P ops lops m₀ before x

instance {P : Fn → Stmt} {ops lops : List Fn} {es : List Col} : May (Good P ops lops es) := ⟨fun _ _ h => h.elim (fun h => .inl ⟨h.1, nofun⟩)
  fun ⟨m, b, h, k⟩ => .inr ⟨m, b, h, k.crew, let ⟨m, m₁, m₂, r, a, b, c, d, _⟩ := k.text; ⟨m, m₁, m₂, r, a, b, c, d, nofun⟩⟩⟩

structure Im.Whole (M : Im) (ops lops fs : List Fn) (es : List Col) : Prop where
  ok : M.Ok
  text : M.L.step .tx = 1
  out : M.L.step .ou = 1
  apart : Apart M.D.P ops fs
  noText : .tx ∉ es
  parts : ∃ I T W T' S F T'' cover, M.Starts I es T ∧ M.Works W ops T' ∧ M.Shell S W ∧ M.Crews S (I.b + 59) cover ∧ M.Ends F lops T'' ∧ S.after = F.b

variable {M : Im} {ops lops fs : List Fn} {es : List Col} {n : Nat}

theorem start_ok (h : M.Whole ops lops fs es) {p : Proc} (hp : Loads M.img M.e p) : Safe M.img M.e (fun _ => True) (Before M.img M.e (fun _ => True) (Good M.D.P ops lops es)) n p := by
  have hM := h.ok
  obtain ⟨S, T, W, T', U, F, T'', cover, hS, hW, hU, hC, hF, hj⟩ := h.parts
  have dead : ∀ rs x, x ≠ .code 0 → Good M.D.P ops lops es ⟨rs, [], x⟩ := fun rs x hx => .inl ⟨rfl, hx⟩
  have quit : ∀ rs x, x = .killed ∨ x = .code 2 → Good M.D.P ops lops es ⟨rs, [], x⟩ := fun rs x hx => dead rs x (by rcases hx with rfl | rfl <;> nofun)
  have hc := hC.items
  have sys : M.Items (S.b + 59 + 7) [none] := fun k it hk => by
    cases k with
    | zero => exact hc 7 it hk
    | succ k => cases hk
  let E : X86.Ends := ⟨Good M.D.P ops lops es, fun p => p.pc = M.pc (S.b + 59 + 7) ∧ (Before M.img M.e (fun _ => True) (Good M.D.P ops lops es)).hand p⟩
  haveI : M.Away E := ⟨fun p h e => hM.call_pc sys (e.symm.trans h.1), inferInstance⟩
  refine safe_then (E := Before M.img M.e (fun _ => True) (Good M.D.P ops lops es)) (E' := E) (fun _ h => h) ?_ fun m _ q h => hand_ok (E := Before M.img M.e (fun _ => True) (Good M.D.P ops lops es)) h.2
  obtain ⟨s, pc, gs, rs, out⟩ := p
  obtain ⟨-, h1, h2, h3, h4⟩ := hp
  obtain rfl : pc = _ := h1
  obtain rfl : gs = _ := h2
  obtain rfl : rs = _ := h3
  obtain rfl : out = _ := h4
  rw [← hS.entry]
  have q := hS.stack
  have q1 := hM.room; have q2 := hM.high; have q3 := hM.size
  have q4 : M.sp = M.K.top + 8 := rfl
  have hA := plain_clear hM
  show (M.X E [] [] [] (quit _ _ (.inl rfl))).Sf n S.b s
  refine boot_ok (E := E) hM hA nofun (quit _) hS.ok (by omega) hS.areas (fun gs' u fr => ?_) fun gs' s' hg hs => ?_
  · refine ⟨fun a x y => ?_, fun c hc => ?_⟩
    · have := fr ⟨M.K.bot, S.stackLen, false⟩ (by simp [Im.areas]) (a.toNat - M.K.bot) (by show _ < S.stackLen; omega)
      rw [show (BitVec.ofNat 64 M.K.bot).plus (a.toNat - M.K.bot) = a by
        apply BitVec.eq_of_toNat_eq
        have hn : (BitVec.ofNat 64 M.K.bot).toNat = M.K.bot := num (by omega)
        rw [toNat_plus (by omega), hn]; omega] at this
      rw [this]; rfl
    · have := fr pageArea (by simp [Im.areas]) c hc
      exact (congrArg Option.isSome (show u[AREA.plus c]? = some 0 from this)).trans rfl
  refine loader_ok (E := E) (I := Blank es) hM h.text hA hg hs (fun _ _ _ => rfl) hS.load hS.loader (fun rs x hx => .inl ⟨rfl, hx⟩)
    (fun m bs h0 _ c hc i => by rw [← h0 c hc i]; simp only [rd, fill_other fun e => h.noText (e ▸ hc)])
    (fun c hc m i v h0 c' hc' j => (R.rd_wr_col (fun e : c' = c => hc (e ▸ hc')) ..).trans (h0 c' hc' j)) fun rs' m s₂ h0 hs₂ => ?_
  have ht := hS.tail
  refine save_ok hM (plain_cell hM) hs₂ (ht.to 0 rfl) (o := .i 0) (a := 0) ⟨by decide, rfl⟩ (by decide) fun s₀ hs₀ _ => ?_
  refine conv_ok hM hA hg hs₀ hS.gate (ht.to 1 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (quit _) fun m₁ l₁ s₁ e₁ hs₁ _ _ => ?_
  suffices crew : ∀ n mg s₃, Topped M.D.P m₁ mg → Stand M M.Idle mg s₃ → (M.X E gs' rs' [] (quit _ _ (.inl rfl))).Sf n (S.b + 58) s₃ by
    refine save_ok hM (plain_cell hM) hs₁.less (ht.to 2 rfl) (o := .i MARK) (a := MARK) ⟨by decide, rfl⟩ (by decide) fun s₂ hs₂ _ => ?_
    refine conv_try hM hA hg hs₂ hS.top (ht.to 3 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun n m₂ s₃ e₂ hs₃ => ?_) fun m₂ l₂ s₃ e₂ hs₃ _ _ => ?_
    · exact retry_ok hM hA (plain_cell hM) hg hS.again hS.retry (by decide) (by decide) (quit _) hs₃ (fun m₃ l₃ s₄ _ e₃ hs₄ => crew n m₃ s₄ (.inr ⟨m₂, l₃, e₂, e₃⟩) hs₄)
        fun _ _ _ h => absurd rfl h
    · exact save_ok hM (plain_cell hM) hs₃.less (ht.to 4 rfl) (o := .i 0) (a := 0) ⟨by decide, rfl⟩ (by decide) fun s₄ hs₄ _ => crew n m₂ s₄ (.inl ⟨l₂, e₂⟩) hs₄
  clear hs₁
  intro n mg s₃ e₀ hs₃
  refine conv_ok hM hA hg hs₃ hS.crew (ht.to 5 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (quit _) fun m₀ l₂ s₄ e₂ hs₄ x₂ _ => ?_
  rw [hS.pcrew] at e₂
  have hp := Glue.crew_ok e₂
  have few := hp.few
  have eG : Glue.GROUPS = 254 := rfl
  have ready : Crewed M U W ops T' (S.b + 59) cover gs' mg m₀ (l₂ 0) := ⟨hM, h.text, hg, hW, hU, hC, hp⟩
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine s_mov (.inr rfl) (hc.to 0 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hc.to 1 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inl rfl) (hc.to 2 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 3 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_big (hc.to 4 rfl) fun _ => ?_
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .rbx) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inl rfl) (hc.to 6 rfl) (v := 22) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine hand_ok (E := E) ⟨rfl, rfl, hg.whole, _, fun n => crew_boss ready dead (goes_ok hM h.out hg hp hF hj dead fun x hx => .inr ⟨m₀, rs', ⟨m, m₁, mg, l₁, _, h0, e₁, e₀, hp⟩, hx⟩)
    ((((((hs₄.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide) |>.put (by decide)) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [V_nat, reduceCtorEq, ↓reduceIte, x₂]
  · omega
  · omega

/-- Every run of the image is good, and it cannot get stuck. -/
theorem machine_ok (h : M.Whole ops lops fs es) : (∀ x, Cpu.Performs M.img x → Good M.D.P ops lops es x) ∧ Cpu.Progresses M.img :=
  One.sound h.ok.elf (fun _ _ hx => .inl ⟨rfl, hx⟩) fun _ _ hp => start_ok h hp

end Soulgem.C
