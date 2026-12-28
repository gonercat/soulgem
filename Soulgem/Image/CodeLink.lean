import Soulgem.Compiler.Whole
import Soulgem.Machine.IsoCheck

/-! Unproved code may call any checked function with any registers (`isolated_safe`). -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem)

def FnI.own (F : FnI) : Bool := F.par.all fun p => decide (p.2 < F.n) && F.par.all fun q => decide (q.2 = p.2 → q = p)

def FnI.args (F : FnI) (s : Cpu.State) : List Nat :=
  (List.range F.n).map fun j => ((F.par.find? fun p => p.2 = j).map fun p => V s p.1).getD 0

theorem FnI.args_ok {F : FnI} (h : F.own = true) (s : Cpu.State) : ∀ p ∈ F.par, V s p.1 = (F.args s).getD p.2 0 := by
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp'
  have : F.par.find? (fun q => q.2 = p.2) = some p := by
    cases e : F.par.find? (fun q => q.2 = p.2) with
    | none => exact absurd (List.find?_eq_none.mp e p hp) (by simp)
    | some q => rw [hp'.2 q (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)]
  simp [args, List.getD_eq_getElem?_getD, hp'.1, this]

def Far (G : Glob) (A : Cpu.Mem → Prop) : Prop :=
  ∀ d d', (∀ a : Addr, G.K.top ≤ a.toNat → ¬ (G.L.lo ≤ a.toNat ∧ a.toNat < G.L.hi) → d' a = d a) → A d → A d'

/-- Between two operations: the columns hold a memory with `I`, the rest is as `A` says, nothing was read or written. -/
structure Held (G : Glob) (I : Mem → Prop) (A : Cpu.Mem → Prop) (p : Proc) : Prop where
  mem : ∃ m, I m ∧ Holds G.L m p.cpu.mem
  far : A p.cpu.mem
  kn : Kn G p.cpu.mem
  gs : p.guards = G.X.gs
  rs : p.reads = G.X.rs
  out : p.reported = G.X.out

variable {G : Glob} {D : Prg} {I : Mem → Prop} {A : Cpu.Mem → Prop}

theorem Holds.congr (hG : G.Ok) {m : Mem} {d d' : Cpu.Mem} (h : Holds G.L m d)
    (e : ∀ a : Addr, G.L.lo ≤ a.toNat → a.toNat < G.L.hi → d' a = d a) : Holds G.L m d' := by
  intro c i hi
  have := hG.L.bound c i hi
  have := hG.L.hi
  have ha : (BitVec.ofNat 64 (G.L.pl c i)).toNat = G.L.pl c i := num (by omega)
  refine (h c i hi).congr fun k hk => ?_
  have := toNat_plus (a := BitVec.ofNat 64 (G.L.pl c i)) (i := k) (by omega)
  exact e _ (by omega) (by omega)

theorem held_stable (hG : G.Ok) (hK : G.K.bot ≤ G.K.top) (hA : Far G A) : Stable G.K (Held G I A) := by
  intro p p' h1 h2 h3 h4 h5 h
  have := hG.top; have := hG.K.low
  obtain ⟨m, hi, hm⟩ := h.mem
  simp only [lowEnd, guardLen] at *
  exact ⟨⟨m, hi, Holds.congr hG hm fun a x y => h5 a (by omega) (by omega)⟩,
    hA _ _ (fun a x _ => h5 a (by omega) (by omega)) h.far, fun a x y => h4 a (h.kn a x y), h1.trans h.gs, h2.trans h.rs, h3.trans h.out⟩

theorem fn_meets (hG : G.Ok) (hD : D.Ok G) (hC : Checked D) (hA : Far G A) {T : Region} {J : Proc → Prop} {f : Fn} {F : FnI}
    (hJ : ∀ p, Held G I A p → J p)
    (hF : D.fn f = some F) (hw : F.own = true)
    (hI : ∀ m as k m' l', I m → (D.P f).exec D.P k m (R.args as) = .go m' l' → I m')
    (stop : ∀ n m as m' s, I m → Ev D.P (D.P f) m (R.args as) (.stop m') → Holds G.L m' s.mem → A s.mem → Kn G s.mem → G.X.Sf n D.stop s) (n : Nat)
    (ih : ∀ p, X86.Out G.K T J p → Safe G.X.img G.X.e G.X.R n p) (p : Proc)
    (hp : p.pc = G.X.pc F.entry) (hh : Held G I A p) (h : Inv G.K T J p 0) : Safe G.X.img G.X.e G.X.R (n + 1) p := by
  obtain ⟨s, gs, rs, out⟩ := p
  obtain ⟨⟨m, hi, hm⟩, far, -, h1, h2, h3⟩ := hh
  cases h1; cases h2; cases h3
  have hr : Rets G.K T s.mem (V s .rsp) := h.rets
  have ht := hr.le
  have hb : G.K.bot ≤ V s .rsp := h.bot
  have hlo := hG.top
  have hkn : Kn G s.mem := h.known
  have main : ∀ a, X86.word s.mem (V s .rsp) a →
      (∀ s' : Cpu.State, s'.pc = a → Held G I A ⟨s', G.X.gs, G.X.rs, G.X.out⟩ → Kn G s'.mem → V s' .rsp = V s .rsp + 8 →
        (∀ b : Addr, V s .rsp ≤ b.toNat → b.toNat < G.K.top + 8 → s'.mem b = s.mem b) →
        X86.Out G.K T J ⟨s', G.X.gs, G.X.rs, G.X.out⟩) →
      Safe G.X.img G.X.e G.X.R (n + 1) ⟨s, G.X.gs, G.X.rs, G.X.out⟩ := by
    intro a hwd k
    have kf : ∀ {m' s'}, End G ⟨V s .rsp, s.get, s.mem, a⟩ m' s' → A s'.mem := fun he =>
      hA _ _ (fun b x y => he.out b (Nat.le_trans ht x) y) far
    refine contract_ok hG hD hC n f F hF ⟨V s .rsp, s.get, s.mem, a⟩ m (F.args s) s ⟨hb, ht, hwd⟩ rfl rfl rfl hm hkn
      (by simp [FnI.args]) (FnI.args_ok hw s) (fun m' l' s' hev he _ hsp' _ => ?_) (fun m' s' hv he => stop n m _ m' s' hi hv he.mem (kf he) he.kn) |>.here hp
    have far' := kf he
    exact fun _ => ih _ (k { s' with pc := a } rfl ⟨⟨m', hI _ _ _ _ _ hi hev.2.choose_spec, he.mem⟩, far', he.kn, rfl, rfl, rfl⟩ he.kn hsp' fun b x y => he.out b x (by omega))
  generalize hq : V s .rsp = q at hr
  cases hr with
  | last hl => exact main _ (hq ▸ hl) fun s' e hk _ _ _ => .stop e (hJ _ hk)
  | @frame _ d a hb' hdm hl hv ht' =>
    have hle := ht'.le
    refine main _ (hq ▸ hl) fun s' e hk kn hsp' ho => .at d (.inl (by show T.V s'.pc d; rw [e]; exact hv)) ⟨?_, ?_, hdm, h.guard, kn, hJ _ hk⟩
    · show Rets G.K T s'.mem (V s' .rsp + d)
      rw [hsp', hq]
      exact ht'.congr hG.K fun b x y => ho b (by omega) y
    · show _ ≤ V s' .rsp + d
      omega

theorem engine_safe (hG : G.Ok) (hK : G.K.bot ≤ G.K.top) (hD : D.Ok G) (hC : Checked D) (hA : Far G A) {T : Region} {ops : List Fn} {no : Nat}
    (hV : ∀ a d, T.V a d → ∃ i len fall goto, X86.Checked G.X.img G.X.e T a d i len fall goto)
    (hE : ∀ a, T.E a → a = G.X.pc no ∨ a = G.X.pc D.quit ∨ ∃ f ∈ ops, ∃ F, D.fn f = some F ∧ F.own = true ∧ a = G.X.pc F.entry)
    (hI : ∀ f ∈ ops, ∀ m as k m' l', I m → (D.P f).exec D.P k m (R.args as) = .go m' l' → I m')
    (stop : ∀ n f m as m' s, f ∈ ops → I m → Ev D.P (D.P f) m (R.args as) (.stop m') → Holds G.L m' s.mem → A s.mem → Kn G s.mem → G.X.Sf n D.stop s)
    (fail : ∀ n p, p.pc = G.X.pc no → Held G I A p → Safe G.X.img G.X.e G.X.R n p)
    (done : ∀ n p, p.pc = T.stop → Held G I A p → Safe G.X.img G.X.e G.X.R n p) :
    ∀ n p, X86.Out G.K T (Held G I A) p → Safe G.X.img G.X.e G.X.R n p :=
  X86.isolated_safe hG.K (held_stable hG hK hA) (fun p h => by
      obtain ⟨s, gs, rs, out⟩ := p
      cases h.rs; cases h.out; exact G.X.dead) hV
    (fun n ih p he hi => by
      obtain hp | hp | ⟨f, hf, F, hF, hw, hp⟩ := hE _ he
      · exact fail _ p hp hi.held
      · obtain ⟨s, gs, rs, out⟩ := p
        have h := hi.held
        cases h.gs; cases h.rs; cases h.out
        exact (hD.quit _ s).here hp
      exact fn_meets hG hD hC hA (fun _ h => h) hF hw (hI f hf) (fun n m as m' s => stop n f m as m' s hf) n ih p hp hi.held hi) done

end Soulgem.C
