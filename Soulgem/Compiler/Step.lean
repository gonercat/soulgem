import Soulgem.Compiler.Sem

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {m : Mem} {ls : Nat → Loc} {s : Cpu.State} {D : Prg} {st st' : St}

def Owe (G : Glob) (st : St) (s : Cpu.State) : Prop := G.X.Sf st.i s

structure Prg.Ok (D : Prg) (G : Glob) : Prop where
  L : D.L = G.L
  code : ∀ i c, D.code i = some c → At G.X i c
  back : ∀ s : Cpu.State, ¬ G.X.R.hand ⟨{ s with pc := G.X.pc D.back }, G.X.gs, G.X.rs, G.X.out⟩
  quit : ∀ s, G.X.Sf D.quit s

variable (hG : G.Ok) (hA : A.Ok G)
include hG hA

theorem r0_lt : A.r0 < 2 ^ 64 := by have := r0_bound hG hA; have := hG.top; have := hG.L.hi; have := hG.L.bound .nd 0 (by decide); omega

omit hG hA in
theorem sp_eq {dep : Nat} {fs : List Fact} (hr : Rel G A dep fs m ls s) : s.get .rsp = .ofNat 64 (A.r0 - dep) := by
  rw [← ofV]; congr 1; have := hr.sp; omega

theorem step_ok (hD : D.Ok G) {hs : List Val} (h : step D.L D.code hs st = some st') (hr : Rel G A st.dep st.fs m ls s)
    (k : ∀ s', Rel G A st'.dep st'.fs m ls s' → Owe G st' s') : Owe G st s := by
  have hb := r0_bound hG hA
  have hlt := r0_lt hG hA
  have hsp := hr.sp
  have he := sp_eq hr
  have hM : maxDep = 61440 := rfl
  have copied {a : Gpr} {k : Nat} : ∀ f ∈ copy (.r a) (.s k) st.fs, ∃ x, f = .at (.s k) x ∧ x.num A m ls = (s.get a).toNat := by
    intro f hf
    obtain ⟨x, rfl, hx⟩ := mem_copy hf
    exact ⟨x, rfl, (hr.fs _ hx).symm⟩
  unfold step at h
  split at h
  · next t hc => cases h; exact s_jmp (hD.code _ _ hc) (k _ hr)
  · next a hc =>
    split at h
    · next hh =>
      cases h
      obtain ⟨h1, h2, h3⟩ := hh
      have e : s.get .rsp - 8 = .ofNat 64 (A.r0 - 8 * (st.dep / 8 + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have : (s.get .rsp).toNat = V s .rsp := rfl
        rw [show (8 : BitVec 64) = 8#64 from rfl, push_range (by omega), num (by omega)]; omega
      refine s_push (hD.code _ _ hc) fun hf f => (k _ ?_)
      rw [e] at hf ⊢
      refine (hr.slot hG hA (k := st.dep / 8 + 1) ⟨by omega, by omega⟩ (stack_ok hG hA (by have := hA.bot; omega) (by omega) hf) (V_lt a) copied).move ?_
      rw [num (by omega)]; dsimp only; omega
    · cases h
  · next a hc =>
    simp only at h
    split at h
    · next hh =>
      cases h
      obtain ⟨h1, h2, h3⟩ := hh
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h3
      obtain ⟨x, rfl, hx⟩ := mem_copy hf
      obtain ⟨h4, h5⟩ := hr.fs _ hx
      have hv : Has s.mem (s.get .rsp) 8 (x.num A m ls) := by
        rw [he]; rwa [show 8 * (st.dep / 8) = st.dep by omega] at h5
      refine s_pop (hD.code _ _ hc) hv fun f => (k _ ?_)
      refine (hr.move ?_).put h1 fun f hf => ?_
      · rw [he, show (8 : BitVec 64) = .ofNat 64 8 from rfl, ← BitVec.ofNat_add, num (by omega)]; dsimp only; omega
      · obtain ⟨y, rfl, hy⟩ := mem_copy hf
        refine ⟨y, rfl, ?_⟩
        have hy := (hr.fs _ hy).2
        rw [num h5.1]; exact Has.inj hy h5
    · cases h
  · next d a hc =>
    split at h
    · next hh =>
      cases h
      obtain ⟨h1, h2, h3⟩ := hh
      have e : s.get .rsp + .ofNat 64 d = .ofNat 64 (A.r0 - 8 * ((st.dep - d) / 8)) := by
        rw [he, ← BitVec.ofNat_add]; congr 1; omega
      refine s_st (v := V s a) (.inr (.inr rfl)) (hD.code _ _ hc) (congrArg some e) (Nat.mod_eq_of_lt (V_lt a)) fun hf => (k _ ?_)
      rw [Nat.mod_eq_of_lt (V_lt a)]
      exact hr.slot hG hA ⟨by omega, by omega⟩ (stack_ok hG hA (by have := hA.bot; omega) (by omega) hf) (V_lt a) copied
    · cases h
  · next n hc =>
    split at h
    · next hh =>
      cases h
      refine s_bin (hD.code _ _ hc) (o := .i n) (v := n) ⟨by omega, by omega⟩ fun f => (k _ (hr.move ?_))
      show (s.get .rsp - .ofNat 64 n).toNat + _ = _
      rw [he, BitVec.toNat_sub, num (by omega), num (by omega)]; dsimp only; omega
    · cases h
  · next n hc =>
    split at h
    · next hh =>
      cases h
      refine s_bin (hD.code _ _ hc) (o := .i n) (v := n) ⟨by omega, by omega⟩ fun f => (k _ (hr.move ?_))
      show (s.get .rsp + .ofNat 64 n).toNat + _ = _
      rw [he, ← BitVec.ofNat_add, num (by omega)]; dsimp only; omega
    · cases h
  · next c _ _ _ _ _ _ hc =>
    split at h
    · next d p hd =>
      simp only at h
      split at h
      · next hh =>
        cases h
        obtain ⟨h1, h2, h3⟩ := hh
        have key : ∀ f ∈ (hs.mapK (Fact.at (.r d))).appK (cp st.fs (.r d) p), ∃ x, f = .at (.r d) x ∧
            ∃ v, c.Val s v ∧ x.num A m ls = v.toNat := by
          intro f hf
          rcases List.mem_appK.mp hf with hf | hf
          · obtain ⟨x, hx, rfl⟩ := List.mem_mapK.mp hf
            have := List.allK_eq_true.mp h3 x hx
            rw [hD.L] at this
            exact ⟨x, rfl, just_ok hlt hr this⟩
          · cases p with
            | none => cases hf
            | some p =>
              obtain ⟨x, rfl, hx⟩ := mem_copy hf
              exact ⟨x, rfl, copy_ok hlt hr hd hx⟩
        obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h2
        obtain ⟨-, -, v, hv, -⟩ := key f hf
        refine run_ok (hD.code _ _ hc) hv hd fun f => (k _ (hr.put h1 fun f hf => ?_))
        obtain ⟨x, hx, u, hu, e⟩ := key f hf
        exact ⟨x, hx, hu.inj hv ▸ e⟩
      · cases h
    · cases h
  · cases h

end Soulgem.C
