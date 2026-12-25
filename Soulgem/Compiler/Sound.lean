import Soulgem.Compiler.Cond

/-! Statements: the code does what the text says. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {m m' : Mem} {ls ls' : Nat → Loc} {s : MachineData} {D : Prg} {N : Nat} {st st' : St} {fs : Facts}

theorem eval_congr {f : Nat → Bool} {g : Col → Bool} {l l' : Loc} (hv : ∀ x, f x = true → l' x = l x)
    (hc : ∀ c, g c = true → ∀ j, m' c j = m c j) {e : Exp} : e.over f g = true → e.eval m' l' = e.eval m l := by
  induction e with
  | lit => intro _; rfl
  | var x => exact hv x
  | load c i ih =>
    intro h
    have h := Bool.and_eq_true_iff.mp h
    show rd m' c _ = rd m c _
    rw [ih h.2, rd, hc c h.1]; rfl
  | text k a ih =>
    intro h
    have h := Bool.and_eq_true_iff.mp h
    have : ∀ i k, R.word m' i k = R.word m i k := fun i k => by
      induction k with
      | zero => rfl
      | succ k ih => simp only [R.word, ih, hc _ h.1]
    simp only [Exp.eval, ih h.2, this]
  | shl k a ih | shr k a ih | low k a ih | ctz a ih | drop a ih | pop a ih => intro h; simp only [Exp.eval, ih h]
  | add a b iha ihb | sub a b iha ihb | xor a b iha ihb | mul a b iha ihb | shrv a b iha ihb | shlv a b iha ihb | and a b iha ihb | or a b iha ihb =>
    intro h
    have h := Bool.and_eq_true_iff.mp h
    simp only [Exp.eval, iha h.1, ihb h.2]

theorem ne_of {a b : Nat} (h : (!Nat.beq a b) = true) : a ≠ b := by rintro rfl; rw [show Nat.beq a a = true from Nat.beq_refl a] at h; cases h

theorem Fact.Ok.congr {f : Fact} {g : Nat → Exp → Bool} (h : f.Ok A m ls s) (ht : f.test g = true)
    (hg : ∀ v e, g v e = true → e.eval m' (ls' v) = e.eval m (ls v)) : f.Ok A m' ls' s := by
  cases f with
  | «at» p x =>
    cases x with
    | e v e => simp only [Fact.Ok, Val.num] at *; rw [hg v e ht]; exact h
    | sc j v e => simp only [Fact.Ok, Val.num] at *; rw [hg v e ht]; exact h
    | old => exact h
  | lt j v e => simp only [Fact.Ok] at *; rw [hg v e ht]; exact h
  | nz v e => simp only [Fact.Ok] at *; rw [hg v e ht]; exact h

def upd (ls : Nat → Loc) (k : Nat) (l : Loc) : Nat → Loc := fun j => if j = k then l else ls j
theorem upd_same {k : Nat} {l : Loc} : upd ls k l k = l := ite_eq_left rfl
theorem upd_ne {k j : Nat} {l : Loc} (h : j ≠ k) : upd ls k l j = ls j := ite_eq_right h

theorem noVar_ok {x v : Nat} {l : Loc} {e : Exp} (h : e.noVar x = true) : e.eval m (R.set l x v) = e.eval m l :=
  eval_congr (fun y hy => by simp [R.set, (ne_of hy).symm]) (fun _ _ _ => rfl) h

theorem other_ok {k x v : Nat} {l : Loc} (h : ls k = l) (H : ∀ f ∈ fs, f.Ok A m ls s) :
    ∀ f ∈ fs.filterK (Fact.test fun v e => !Nat.beq v k || e.noVar x), f.Ok A m (upd ls k (R.set l x v)) s := by
  intro f hf
  obtain ⟨hf, ht⟩ := List.mem_filterK.mp hf
  refine (H f hf).congr ht fun j e h' => ?_
  by_cases hj : j = k
  · subst hj
    rw [show Nat.beq j j = true from Nat.beq_refl j] at h'
    rw [upd_same, noVar_ok h', h]
  · rw [upd_ne hj]

theorem setF_ok {k x v : Nat} {e : Exp} (H : ∀ f ∈ fs, f.Ok A m ls s) :
    ∀ f ∈ setF k x v e fs, f.Ok A m (upd ls k (R.set (ls k) x (e.eval m (ls v)))) s := by
  have hx : (Exp.var x).eval m (upd ls k (R.set (ls k) x (e.eval m (ls v))) k) = e.eval m (ls v) := by
    rw [upd_same]; simp [Exp.eval, R.set]
  intro f hf
  unfold setF at hf
  rw [List.mem_appK, List.mem_appK, List.mem_appK] at hf
  rcases hf with hf | hf | hf | hf
  · split at hf
    · cases List.mem_singleton.mp hf; exact hx.symm
    · cases hf
  · split at hf
    · next hb => cases List.mem_singleton.mp hf; show Exp.eval _ _ _ < _; rw [hx]; exact bd_ok H hb
    · cases hf
  · obtain ⟨g, hg, hf⟩ := List.mem_filterMapK.mp hf
    have hg := H g hg
    cases g with
    | «at» p y => cases y with
      | old => cases hf
      | e | sc => have ⟨a, b⟩ := of_onlyIf hf; obtain ⟨rfl, rfl⟩ := of_same a; cases b; simp only [Fact.Ok, Val.num] at hg ⊢; rw [hx]; exact hg
    | lt | nz => have ⟨a, b⟩ := of_onlyIf hf; obtain ⟨rfl, rfl⟩ := of_same a; cases b; simp only [Fact.Ok] at hg ⊢; rw [hx]; exact hg
  · exact other_ok rfl H f hf

theorem storeF_ok {c : Col} {v : Nat} {i e : Exp} (H : ∀ f ∈ fs, f.Ok A m ls s) :
    ∀ f ∈ storeF c v i e fs, f.Ok A (wr m c (i.eval m (ls v)) (e.eval m (ls v))) ls s := by
  have hn {v' : Nat} {e' : Exp} (h : e'.noCol c = true) :
      e'.eval (wr m c (i.eval m (ls v)) (e.eval m (ls v))) (ls v') = e'.eval m (ls v') :=
    eval_congr (fun _ _ => rfl) (fun c' h j => by
      have : c' ≠ c := by rintro rfl; exact ne_of h rfl
      simp [wr, this]) h
  intro f hf
  unfold storeF at hf
  rcases List.mem_appK.mp hf with hf | hf
  · split at hf
    · next hh =>
      rw [Bool.and_eq_true] at hh
      obtain ⟨g, hg, hf1⟩ := List.mem_filterMapK.mp hf
      clear hf
      have hg := H g hg
      cases g with
      | lt | nz => cases hf1
      | «at» p y => cases y with
        | old | sc => cases hf1
        | e =>
          have ⟨a, b⟩ := of_onlyIf hf1
          obtain ⟨rfl, rfl⟩ := of_same a
          cases b
          have hb := bd_ok H hh.2
          rw [← (size_wd c).1] at hb
          simp only [Fact.Ok, Val.num, Exp.eval] at hg ⊢
          have he : ∀ j v, rd (wr m c j v) c j = v % c.size := fun j v => by simp [rd, wr]
          rw [hn hh.1, he, Nat.mod_eq_of_lt hb]
          exact hg
    · cases hf
  · obtain ⟨hf, ht⟩ := List.mem_filterK.mp hf
    exact (H f hf).congr ht fun _ _ h => hn h

theorem any_mem {l : List Reg64} {a : Reg64} (h : l.anyK (· = a) = true) : a ∈ l := by
  obtain ⟨b, hb, h⟩ := List.anyK_eq_true.mp h
  exact of_decide_eq_true h ▸ hb

structure End (G : Glob) (A : Act) (m : Mem) (s : MachineData) : Prop where
  mem : Holds G.L m s.dmem
  out : Out G A s.dmem
  kn : Kn G s.dmem

def Contract (G : Glob) (D : Prg) (N : Nat) (f : Fn) (F : FnI) : Prop :=
  ∀ (A : Act) (m : Mem) (as : List Nat) (s : MachineData), A.Ok G → V s .rsp = A.r0 → A.old = s.regs.get64 →
    A.d0 = s.dmem → Holds G.L m s.dmem → Kn G s.dmem → as.length = F.n → (∀ p ∈ F.par, V s p.1 = as.getD p.2 0) →
    (∀ m' l' s', Ev D.P (D.P f) m (R.args as) (.go m' l') → End G A m' s' → V s' F.res = l' 0 → V s' .rsp = A.r0 + 8 →
      (∀ a ∈ F.keep, s'.regs.get64 a = s.regs.get64 a) → ¬ Faults G.X.e G.X.gs false (.ofNat 64 A.r0) 8 →
      G.X.Fin N (.next ⟨s', A.ra⟩)) →
    (∀ m' s', Ev D.P (D.P f) m (R.args as) (.stop m') → End G A m' s' → G.X.Sf N D.stop s') → G.X.Sf (N + 1) F.entry s

theorem getD_map (as : List Exp) (l : Loc) (j : Nat) : (as.map (·.eval m l)).getD j 0 = (as.getD j (.lit 0)).eval m l := by
  simp only [List.getD, List.getElem?_map]
  cases as[j]? <;> rfl

theorem Rel.toEnd {dep : Nat} (h : Rel G A dep fs m ls s) : End G A m s := ⟨h.mem, h.out, h.kn⟩

theorem after_ok {F : FnI} {k x v dep : Nat} {s' : MachineData} (H : ∀ f ∈ fs, f.Ok A m ls s) (hv : V s' F.res = v)
    (hk : ∀ a ∈ F.keep, V s' a = V s a)
    (hs : ∀ j y, 8 * j ≤ dep → Fact.Ok A m ls s (.at (.s j) y) → Fact.Ok A m ls s' (.at (.s j) y)) :
    ∀ f ∈ after F k x dep fs, f.Ok A m' (upd ls k (R.set (ls k) x v)) s' := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · show V s' _ = Exp.eval _ _ _
    rw [hv, upd_same]; simp [Exp.eval, R.set]
  · refine other_ok (fs := kill (.r F.res) (keepF F.keep dep fs)) rfl (fun f hf => ?_) f hf
    obtain ⟨hf, ht⟩ := List.mem_filterK.mp (List.mem_filterK.mp hf).1
    rw [Bool.and_eq_true] at ht
    have h0 := H f hf
    refine Fact.Ok.congr (m := m) (ls := ls) ?_ ht.1 fun v e h => eval_congr (fun _ _ => rfl) (fun _ h => by cases h) h
    cases f with
    | «at» p y =>
      cases p with
      | r a => show V s' a = _; rw [hk a (any_mem ht.2)]; exact h0
      | s j => exact hs j y (of_decide_eq_true ht.2) h0
      | n n => exact h0
    | lt | nz => exact h0

theorem argsAt_ok {F : FnI} {k : Nat} {as : List Exp} (h : argsAt F k as fs = true) (H : ∀ f ∈ fs, f.Ok A m ls s) :
    (as.map (·.eval m (ls k))).length = F.n ∧
      ∀ p ∈ F.par, p.1 ≠ .rsp ∧ V s p.1 = (as.map (·.eval m (ls k))).getD p.2 0 := by
  unfold argsAt at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by rw [List.length_map, h.1], fun p hp => ?_⟩
  have := List.allK_eq_true.mp h.2 p hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [getD_map]
  exact ⟨this.1, has_ok this.2 H⟩

variable (hG : G.Ok) (hD : D.Ok G)
include hG hD

theorem tail_ok (hA : A.Ok G) {k x : Nat} {f : Fn} {as : List Exp} {F : FnI} (hf : ∀ N' < N, Contract G D N' f F)
    (hrs : F.res ≠ .rsp) (hd : st.dep = 0) (hc : D.code D.back = some .ret) (hp : argsAt F k as st.fs = true) (hr : Rel G A st.dep st.fs m ls s)
    (K : ∀ m' l', Ev D.P (D.P f) m (R.args (as.map (·.eval m (ls k)))) (.go m' l') →
      Go G A N [⟨D.back, true, 0, after F k x 0 st.fs⟩] m' (upd ls k (R.set (ls k) x (l' 0))))
    (S : ∀ m' s', Ev D.P (D.P f) m (R.args (as.map (·.eval m (ls k)))) (.stop m') → End G A m' s' → G.X.Sf N D.stop s') :
    G.X.Sf N F.entry s := by
  have hb := r0_bound hG hA
  have hlt := r0_lt hG hA
  have hlo := hG.L.bound .nd 0 (by decide)
  have hsp : V s .rsp = A.r0 := by have := hr.sp; omega
  cases N with
  | zero => trivial
  | succ N =>
    obtain ⟨h1, h2⟩ := argsAt_ok hp hr.fs
    have far : ∀ i < 8, ((BitVec.ofNat 64 A.r0).plus i).toNat = A.r0 + i := fun i hi => by
      have := toNat_plus (a := BitVec.ofNat 64 A.r0) (i := i) (by rw [num hlt]; omega)
      rwa [num hlt] at this
    have hra : ∀ {d}, (∀ a : Addr, A.r0 ≤ a.toNat → ¬ (G.L.lo ≤ a.toNat ∧ a.toNat < G.L.hi) → d[a]? = A.d0[a]?) →
        Has d (.ofNat 64 A.r0) 8 A.ra.toBitVec.toNat := fun h =>
      hA.ra.congr fun i hi => by have := far i hi; exact h _ (by omega) (by omega)
    let A1 : Act := ⟨A.r0, s.regs.get64, s.dmem, A.ra⟩
    refine hf N (Nat.lt_succ_self N) A1 m _ s ⟨hA.bot, hA.top, hra hr.out⟩ hsp rfl rfl hr.mem hr.kn h1 (fun p hp => (h2 p hp).2)
      (fun m' l' s' hev hend hres hsp' hkeep hn => ?_) fun m' s' hev hend => (S m' s' hev
        ⟨hend.mem, fun a x y => (hend.out a x y).trans (hr.out a x y), hend.kn⟩).mono (Nat.le_succ N)
    have hout : Out G A s'.dmem := fun a x y => (hend.out a x y).trans (hr.out a x y)
    have hsp' : V s' .rsp = A.r0 + 8 := hsp'
    let s0 : MachineData := { s' with regs := s'.regs.set64 .rsp (.ofNat 64 A.r0) }
    have h0 : s0.regs.get64 .rsp = .ofNat 64 A.r0 := by simp only [s0, get_set, ite_true]
    have ne : ∀ {r}, r ≠ .rsp → s0.regs.get64 r = s'.regs.get64 r := fun h => by simp only [s0, get_set, ite_eq_right h]
    have hgo : G.X.Sf (N + 1) D.back s0 := by
      refine (K m' l' hev _ (.head _) s0 ⟨?_, after_ok hr.fs ?_ (fun a ha => ?_) (fun j y hj h => ?_), hend.mem, hout, hend.kn⟩).sf rfl
      · show (s0.regs.get64 .rsp).toNat + 0 = _; rw [h0, num hlt]; rfl
      · show (s0.regs.get64 F.res).toNat = _; rw [ne hrs]; exact hres
      · by_cases e : a = .rsp
        · subst e; show (s0.regs.get64 .rsp).toNat = _; rw [h0, num hlt, hsp]
        · show (s0.regs.get64 a).toNat = _; rw [ne e, hkeep a ha]; rfl
      · have := h.1.1; omega
    have := ret_inv (hD.code _ _ hc) (hD.back _) (by rw [h0]; exact hra hout) (by rw [h0]; exact hn) hgo
    rw [h0] at this
    have e : Ops.put s0 .rsp (.ofNat 64 A.r0 + 8) s0.status = s' := by
      have : BitVec.ofNat 64 A.r0 + 8 = s'.regs.get64 .rsp := by
        apply BitVec.eq_of_toNat_eq
        rw [show (8 : BitVec 64) = .ofNat 64 8 from rfl, ← BitVec.ofNat_add, num (by omega)]; exact hsp'.symm
      rw [this]; rfl
    rwa [e] at this

theorem call_ok (hA : A.Ok G) {k x t : Nat} {f : Fn} {as : List Exp} {F : FnI} (hf : ∀ N' < N, Contract G D N' f F)
    (hc : D.code st.i = some (.call t)) (ht : t = F.entry) (h8 : st.dep % 8 = 0) (hd : st.dep + 8 ≤ maxDep)
    (hp : argsAt F k as st.fs = true)
    (hr : Rel G A st.dep st.fs m ls s)
    (K : ∀ m' l', Ev D.P (D.P f) m (R.args (as.map (·.eval m (ls k)))) (.go m' l') →
      Go G A N [⟨st.i + 1, true, st.dep, after F k x st.dep st.fs⟩] m' (upd ls k (R.set (ls k) x (l' 0))))
    (S : ∀ m' s', Ev D.P (D.P f) m (R.args (as.map (·.eval m (ls k)))) (.stop m') → End G A m' s' → G.X.Sf N D.stop s') :
    Owe G N st s := by
  have hb := r0_bound hG hA
  have hlt := r0_lt hG hA
  have hsp := hr.sp
  have he := sp_eq hr
  have hM : maxDep = 61440 := rfl
  have e : s.regs.get64 .rsp - 8 = .ofNat 64 (A.r0 - 8 * (st.dep / 8 + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have : (s.regs.get64 .rsp).toNat = V s .rsp := rfl
    rw [show (8 : BitVec 64) = 8#64 from rfl, push_range (by omega), num (by omega)]; omega
  have hk := stack_ok hG hA hr.kn (a := A.r0 - 8 * (st.dep / 8 + 1)) (by have := hA.bot; omega) (by omega)
  rw [← e] at hk
  refine .of (s_call (hD.code _ _ hc) hk.1 fun hn fl => ?_)
  have hbot := hk.2 hn
  have h1 := hr.slot hG hA (k := st.dep / 8 + 1) (v := (G.X.pc (st.i + 1)).toBitVec) (fs' := []) ⟨by omega, by omega⟩ (fun _ h => by cases h)
  rw [← e] at h1
  have h1 := h1.move (v := s.regs.get64 .rsp - 8) (st := fl) (dep' := st.dep + 8) (by rw [e, num (by omega)]; omega)
  generalize hs1 : Ops.put _ _ _ _ = s1 at h1 ⊢
  have hra : Has s1.dmem (.ofNat 64 (A.r0 - 8 * (st.dep / 8 + 1))) 8 (G.X.pc (st.i + 1)).toBitVec.toNat := by
    subst hs1; rw [← e]; exact Has.stored (w := .W64) _ _ _
  have hreg : ∀ r, r ≠ .rsp → s1.regs.get64 r = s.regs.get64 r := fun r hr => by
    subst hs1; simp only [Ops.put, get_set, ite_eq_right hr]
  have hsp1 := h1.sp
  cases N with
  | zero => trivial
  | succ N =>
    let A1 : Act := ⟨A.r0 - 8 * (st.dep / 8 + 1), s1.regs.get64, s1.dmem, G.X.pc (st.i + 1)⟩
    have hA1 : A1.Ok G := ⟨hbot, by have := hA.top; show A.r0 - _ ≤ _; omega, hra⟩
    obtain ⟨q1, q2⟩ := argsAt_ok hp hr.fs
    have hout : ∀ {m' s'}, End G A1 m' s' → End G A m' s' := fun h => ⟨h.mem, fun a x y => by
      rw [h.out a (by show A.r0 - _ ≤ _; omega) y]; exact h1.out a x y, h.kn⟩
    rw [ht]
    refine hf N (Nat.lt_succ_self N) A1 m (as.map (·.eval m (ls k))) s1 hA1 (by show _ = A.r0 - _; omega) rfl rfl h1.mem h1.kn
      q1 (fun p hp' => ?_) (fun m' l' s' hev hend hres hsp' hkeep _ => ?_)
      fun m' s' hev hend => (S m' s' hev (hout hend)).mono (Nat.le_succ N)
    · rw [show V s1 p.1 = V s p.1 by unfold V; rw [hreg _ (q2 p hp').1]]; exact (q2 p hp').2
    · have hsp' : V s' .rsp = A.r0 - 8 * (st.dep / 8 + 1) + 8 := hsp'
      refine ((K m' l' hev _ (.head _) s' ⟨by dsimp only; omega, after_ok hr.fs hres (fun a ha => ?_) (fun j y hj h => ?_), hend.mem, (hout hend).out, hend.kn⟩).sf rfl).mono (Nat.le_succ N)
      · have ha := hkeep a ha
        have : a ≠ .rsp := by
          rintro rfl
          have : V s' .rsp = V s1 .rsp := congrArg _ ha
          omega
        show V s' a = V s a
        unfold V; rw [ha, hreg a this]
      · have h2 : Fact.Ok A m ls s1 (.at (.s j) y) := by
          obtain ⟨h3, h4⟩ := h
          refine ⟨h3, ?_⟩
          subst hs1
          show Has (s.dmem.storeInt _ 8 _) _ _ _
          rw [e]
          have a1 : (BitVec.ofNat 64 (A.r0 - 8 * j)).toNat = A.r0 - 8 * j := num (by omega)
          have a2 : (BitVec.ofNat 64 (A.r0 - 8 * (st.dep / 8 + 1))).toNat = A.r0 - 8 * (st.dep / 8 + 1) := num (by omega)
          exact h4.other (by omega) (by omega) (by omega)
        obtain ⟨h3, h4⟩ := h2
        refine ⟨h3, h4.congr fun i hi => ?_⟩
        have ha : (BitVec.ofNat 64 (A.r0 - 8 * j)).toNat = A.r0 - 8 * j := num (by omega)
        have := toNat_plus (a := BitVec.ofNat 64 (A.r0 - 8 * j)) (i := i) (by omega)
        exact hend.out _ (by show A.r0 - _ ≤ _; omega) (by omega)

end Soulgem.C
