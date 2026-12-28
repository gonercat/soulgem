import Soulgem.Compiler.Walk

/-! Checked functions do what their texts say, whatever they call. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {m : Mem} {ls : Nat → Loc} {s : Cpu.State} {D : Prg} {N : Nat}

def Checked (D : Prg) : Prop := ∀ f F, D.fn f = some F → ∃ n h, fnOk D f F n h = true

theorem fin_ok (hG : G.Ok) (hD : D.Ok G) (hA : A.Ok G) {F : FnI} (hres : F.res ≠ .rsp) (hkp : .rsp ∉ F.keep)
    (K : ∀ s', End G A m s' → V s' F.res = ls 0 0 → V s' .rsp = A.r0 + 8 → (∀ a ∈ F.keep, s'.get a = A.old a) →
      ¬ Faults G.X.e G.X.gs false (.ofNat 64 A.r0) 8 → G.X.From A.ra s') :
    ∀ {st : St} {s : Cpu.State}, fin D F st = true → Rel G A st.dep st.fs m ls s → Owe G st s := by
  have hb := r0_bound hG hA
  have hlt := r0_lt hG hA
  have hlo := hG.L.bound .nd 0 (by decide)
  intro st s e hr
  simp only [fin, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨hc, h0⟩, h1⟩, h2⟩ := e
  have hsp := hr.sp
  have he := sp_eq hr
  rw [h0, Nat.sub_zero] at he
  have ne : ∀ {fl r}, r ≠ .rsp → (Ops.put s .rsp (s.get .rsp + 8) fl).get r = s.get r := fun hr => by
    rw [get_put, if_neg hr]
  refine s_ret (a := A.ra) (hD.code _ _ hc) ?_ fun hn => K _ ⟨hr.mem, hr.out, hr.kn, hr.left⟩ ?_ ?_ (fun a ha => ?_) (he ▸ hn)
  · rw [he]
    refine hA.ra.congr fun i hi => ?_
    have := toNat_plus (a := BitVec.ofNat 64 A.r0) (i := i) (by rw [num hlt]; omega)
    rw [num hlt] at this
    exact hr.out _ (by omega) (by omega)
  · unfold V; rw [ne hres]; exact has_ok h1 hr.fs
  · unfold V; rw [get_put, if_pos rfl, he, show (8 : BitVec 64) = .ofNat 64 8 from rfl, ← BitVec.ofNat_add, num (by omega)]
  · rw [ne fun e => hkp (e ▸ ha)]
    exact BitVec.eq_of_toNat_eq (has_ok (List.allK_eq_true.mp h2 a ha) hr.fs)

theorem look_ok (hD : D.Ok G) {F : FnI} (h : looks D F = true) (k : ∀ st, G.X.Sf F.body { s with flags := st }) (k' : G.X.Sf F.body s) : G.X.Sf F.entry s := by
  unfold looks at h
  unfold FnI.body at k k'
  cases e : F.deep with
  | false => rw [e] at k'; exact k'
  | true =>
    rw [e] at h k
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    refine s_cmp (.inl rfl) (hD.code _ _ h.1) (v := SPARE) (a := .r .rsp) rfl nofun ⟨by decide, rfl⟩ (Nat.mod_lt _ (by decide)) (by decide) fun st _ _ => ?_
    exact s_jcc (hD.code _ _ h.2) (fun _ => hD.quit _) fun _ => k st

theorem contract_ok (hG : G.Ok) (hD : D.Ok G) (hC : Checked D) : ∀ (A : Act) f F, D.fn f = some F → Contract G D A f F := by
  suffices ∀ r q (A : Act) f F, A.r0 = r → F.rank = q → D.fn f = some F → Contract G D A f F from fun A f F => this _ _ A f F rfl rfl
  intro r
  induction r using Nat.strongRecOn with
  | _ r ihr =>
  intro q
  induction q using Nat.strongRecOn with
  | _ q ihq =>
    intro A f F hr hq hf m as s hA h1 h2 h3 h4 h5 hl h6 h7 K S
    have below : Below G D A F.rank := fun g F' hg A' h => h.elim (fun h => ihr _ (hr ▸ h) _ A' g F' rfl rfl hg)
      fun h => ihq _ (hq ▸ h.2) A' g F' (h.1.trans hr) rfl hg
    obtain ⟨n, h, hc⟩ := hC f F hf
    unfold fnOk at hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, hc⟩ := hc
    have c2 : (.rsp : Gpr) ∉ F.keep := fun h => by
      rw [Bool.not_eq_true'] at c2
      exact absurd (List.anyK_eq_true.mpr ⟨_, h, decide_eq_true rfl⟩) (by rw [c2]; decide)
    split at hc
    · next l hk =>
      have hs : Small (R.args as) := fun j => by
        show as.getD j 0 < _
        by_cases hj : j < F.n
        · obtain ⟨p, hp, rfl⟩ := List.mem_mapK.mp (c4 ▸ List.mem_range.mpr hj)
          rw [← h7 p hp]; exact V_lt _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.two_pow_pos 64
      suffices go : ∀ st, G.X.Sf F.body { s with flags := st } from look_ok hD c0 go (go s.flags)
      intro fl
      refine chk_ok hG hD hA below (ls := fun _ => R.args as) (m := m) (s := { s with flags := fl }) hk
        ⟨h1, fun q hq => ?_, h4, fun a _ _ => by rw [h3], h5, hl⟩ hs (fun m' ls' hev _ _ st hst s' hr => ?_) S
      · rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨p, hp, rfl⟩ := List.mem_mapK.mp hq; exact h7 p hp
          · obtain ⟨a, ha, rfl⟩ := List.mem_mapK.mp hq
            show V s a = (A.old a).toNat
            rw [h2]; rfl
        · obtain ⟨j, hj, rfl⟩ := List.mem_mapK.mp hq
          have := of_decide_eq_true (List.allK_eq_true.mp c1 j hj)
          show 0 = as.getD j 0
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · exact fin_ok hG hD hA c3 c2 (fun s'' a b c d => K m' _ s'' hev a b c fun r hr => by rw [d r hr, h2])
          (List.allK_eq_true.mp hc st hst) hr
    · cases hc

end Soulgem.C
