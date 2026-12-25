import Soulgem.Compiler.Whole

/-! Unproved code may call any checked function with any registers (`isolated_safe`). -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem)

def FnI.own (F : FnI) : Bool := F.par.all fun p => decide (p.2 < F.n) && F.par.all fun q => decide (q.2 = p.2 → q = p)

def FnI.args (F : FnI) (s : MachineData) : List Nat :=
  (List.range F.n).map fun j => ((F.par.find? fun p => p.2 = j).map fun p => V s p.1).getD 0

theorem FnI.args_ok {F : FnI} (h : F.own = true) (s : MachineData) : ∀ p ∈ F.par, V s p.1 = (F.args s).getD p.2 0 := by
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp'
  have : F.par.find? (fun q => q.2 = p.2) = some p := by
    cases e : F.par.find? (fun q => q.2 = p.2) with
    | none => exact absurd (List.find?_eq_none.mp e p hp) (by simp)
    | some q => rw [hp'.2 q (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)]
  simp [args, List.getD_eq_getElem?_getD, hp'.1, this]

def Far (G : Glob) (A : DataMem → Prop) : Prop :=
  ∀ d d', (∀ a : Addr, G.K.top ≤ a.toNat → ¬ (G.L.lo ≤ a.toNat ∧ a.toNat < G.L.hi) → d'[a]? = d[a]?) → A d → A d'

/-- Between two operations: the columns hold a memory with `I`, the rest is as `A` says, nothing was read or written. -/
structure Held (G : Glob) (I : Mem → Prop) (A : DataMem → Prop) (p : Proc) : Prop where
  mem : ∃ m, I m ∧ Holds G.L m p.data.dmem
  far : A p.data.dmem
  kn : Kn G p.data.dmem
  gs : p.guards = G.X.gs
  rs : p.reads = G.X.rs
  out : p.reported = G.X.out

variable {G : Glob} {D : Prg} {I : Mem → Prop} {A : DataMem → Prop}

theorem Holds.congr (hG : G.Ok) {m : Mem} {d d' : DataMem} (h : Holds G.L m d)
    (e : ∀ a : Addr, G.L.lo ≤ a.toNat → a.toNat < G.L.hi → d'[a]? = d[a]?) : Holds G.L m d' := by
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

theorem mapM_length {α} : ∀ {l : List (Option α)} {r : List α}, l.mapM id = some r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, -, y, hy, rfl⟩ := h
    simp [mapM_length hy]

theorem has_word {d : DataMem} {r : Nat} {a : Int64} (h : X86.word d r = some a) : Has d (.ofNat 64 r) 8 a.toBitVec.toNat := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Has
  rw [hx]
  simp only [Mem.loadInt, Option.map_eq_some_iff] at hx
  obtain ⟨bs, hb, rfl⟩ := hx
  have h0 := Int.ofBytes_ge_zero bs
  have h1 := Int.ofBytes_lt bs
  have hl : bs.length = 8 := (mapM_length hb).trans (by simp)
  rw [hl] at h1
  simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_ofInt]
  congr 1; omega

theorem fn_meets (hG : G.Ok) (hD : D.Ok G) (hC : Checked D) (hA : Far G A) {T : Region} {J : Proc → Prop} {f : Fn} {F : FnI}
    (hJ : ∀ p, Held G I A p → J p)
    (hF : D.fn f = some F) (hw : F.own = true)
    (hI : ∀ m as k m' l', I m → (D.P f).exec D.P k m (R.args as) = .go m' l' → I m')
    (stop : ∀ n m as m' s, I m → Ev D.P (D.P f) m (R.args as) (.stop m') → Holds G.L m' s.dmem → A s.dmem → Kn G s.dmem → G.X.Sf n D.stop s) (n : Nat)
    (ih : ∀ p, X86.Out G.K T J p → Safe G.X.img G.X.e (fun _ => True) G.X.R n p) (p : Proc)
    (hp : p.pc = G.X.pc F.entry) (hh : Held G I A p) (h : Inv G.K T J p 0) : Safe G.X.img G.X.e (fun _ => True) G.X.R (n + 1) p := by
  obtain ⟨s, pc, gs, rs, out⟩ := p
  obtain ⟨⟨m, hi, hm⟩, far, -, h1, h2, h3⟩ := hh
  cases hp; cases h1; cases h2; cases h3
  have hr : Rets G.K T s.dmem (V s .rsp) := h.rets
  have ht := hr.le
  have hb : G.K.bot ≤ V s .rsp := h.bot
  have hlo := hG.top
  have hkn : Kn G s.dmem := h.known
  have main : ∀ a, X86.word s.dmem (V s .rsp) = some a →
      (∀ s', Held G I A ⟨s', a, G.X.gs, G.X.rs, G.X.out⟩ → Kn G s'.dmem → V s' .rsp = V s .rsp + 8 →
        (∀ b : Addr, V s .rsp ≤ b.toNat → b.toNat < G.K.top + 8 → s'.dmem[b]? = s.dmem[b]?) →
        X86.Out G.K T J ⟨s', a, G.X.gs, G.X.rs, G.X.out⟩) →
      G.X.Sf (n + 1) F.entry s := by
    intro a hwd k
    have kf : ∀ {m' s'}, End G ⟨V s .rsp, s.regs.get64, s.dmem, a⟩ m' s' → A s'.dmem := fun he =>
      hA _ _ (fun b x y => he.out b (Nat.le_trans ht x) y) far
    refine contract_ok hG hD hC n f F hF ⟨V s .rsp, s.regs.get64, s.dmem, a⟩ m (F.args s) s ⟨hb, ht, has_word hwd⟩ rfl rfl rfl hm hkn
      (by simp [FnI.args]) (FnI.args_ok hw s) (fun m' l' s' hev he _ hsp' _ => ?_) fun m' s' hv he => stop n m _ m' s' hi hv he.mem (kf he) he.kn
    exact fun _ => ih _ (k s' ⟨⟨m', hI _ _ _ _ _ hi hev.2.choose_spec, he.mem⟩, kf he, he.kn, rfl, rfl, rfl⟩ he.kn hsp' fun b x y => he.out b x (by omega))
  generalize hq : V s .rsp = q at hr
  cases hr with
  | last hl => exact main _ (hq ▸ hl) fun s' hk _ _ _ => .stop rfl (hJ _ hk)
  | @frame _ d a hb' hdm hl hv ht' =>
    have hle := ht'.le
    refine main _ (hq ▸ hl) fun s' hk kn hsp' ho => .at d (.inl hv) ⟨?_, ?_, hdm, h.guard, kn, hJ _ hk⟩
    · show Rets G.K T s'.dmem (V s' .rsp + d)
      rw [hsp', hq]
      exact ht'.congr hG.K fun b x y => ho b (by omega) y
    · show _ ≤ V s' .rsp + d
      omega

theorem engine_safe (hG : G.Ok) (hK : G.K.bot ≤ G.K.top) (hD : D.Ok G) (hC : Checked D) (hA : Far G A) {T : Region} {ops : List Fn} {no : Nat}
    (hV : ∀ a d, T.V a d → ∃ c fall goto, X86.Checked G.X.img G.X.e T a d c fall goto)
    (hE : ∀ a, T.E a → a = G.X.pc no ∨ a = G.X.pc D.quit ∨ ∃ f ∈ ops, ∃ F, D.fn f = some F ∧ F.own = true ∧ a = G.X.pc F.entry)
    (hI : ∀ f ∈ ops, ∀ m as k m' l', I m → (D.P f).exec D.P k m (R.args as) = .go m' l' → I m')
    (stop : ∀ n f m as m' s, f ∈ ops → I m → Ev D.P (D.P f) m (R.args as) (.stop m') → Holds G.L m' s.dmem → A s.dmem → Kn G s.dmem → G.X.Sf n D.stop s)
    (fail : ∀ n p, p.pc = G.X.pc no → Held G I A p → Safe G.X.img G.X.e (fun _ => True) G.X.R n p)
    (done : ∀ n p, p.pc = T.stop → Held G I A p → Safe G.X.img G.X.e (fun _ => True) G.X.R n p) :
    ∀ n p, X86.Out G.K T (Held G I A) p → Safe G.X.img G.X.e (fun _ => True) G.X.R n p :=
  X86.isolated_safe hG.K (held_stable hG hK hA) (fun p h => by
      obtain ⟨s, pc, gs, rs, out⟩ := p
      cases h.rs; cases h.out; exact G.X.dead) hV
    (fun n ih p he hi => by
      obtain hp | hp | ⟨f, hf, F, hF, hw, hp⟩ := hE _ he
      · exact fail _ p hp hi.held
      · obtain ⟨s, pc, gs, rs, out⟩ := p
        have h := hi.held
        cases hp; cases h.gs; cases h.rs; cases h.out
        exact hD.quit _ s
      exact fn_meets hG hD hC hA (fun _ h => h) hF hw (hI f hf) (fun n m as m' s => stop n f m as m' s hf) n ih p hp hi.held hi) done

end Soulgem.C
