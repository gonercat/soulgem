import Soulgem.Compiler.Sound

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {m m' : Mem} {ls ls' : Nat → Loc} {s : MachineData} {D : Prg} {N : Nat} {st st' : St} {fs : Facts}

theorem Owe.mono {M : Nat} (h : Owe G N st s) (hm : M ≤ N) : Owe G M st s := Ctx.Sf.mono h (by split <;> omega)

theorem valH_ok {o : Opd} {v : Nat} {e : Exp} {w : Width} (h : valH fs w o v e = true) (H : ∀ f ∈ fs, f.Ok A m ls s) :
    o.val w s (e.eval m (ls v) % 2 ^ w.bits) := by
  unfold valH at h
  split at h
  · have h : V s _ = _ := has_ok h H
    show V s _ % _ = _; rw [h]; rfl
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have h2 : _ = e.eval m (ls v) := has_ok h.2 H
    refine ⟨h.1.1, ?_⟩
    rw [← h2, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h.1.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))]
  · cases h

theorem parF_ok {k : Nat} {as : List Exp} (H : ∀ f ∈ fs, f.Ok A m ls s) {f : Fact} (h : parF k as fs f = true) :
    f.Ok A m (upd ls (k + 1) (R.args (as.map (·.eval m (ls k))))) s := by
  have arg : ∀ j, (Exp.var j).eval m (upd ls (k + 1) (R.args (as.map (·.eval m (ls k)))) (k + 1)) =
      (as.getD j (.lit 0)).eval m (ls k) := fun j => by rw [upd_same]; exact getD_map as _ j
  unfold parF at h
  split at h
  · next p v j =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Fact.Ok, Val.num]
    rw [arg, List.getD]
    split at h
    · next a ha => rw [ha]; exact has_ok h H
    · next ha => rw [ha]; cases of_decide_eq_true h; rfl
  · next b v j =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Fact.Ok]
    rw [arg, List.getD]
    split at h
    · next a ha => rw [ha]; exact bd_ok H h
    · next ha => rw [ha]; exact Nat.two_pow_pos b
  · cases h

theorem below_ok {k : Nat} {l : Loc} (H : ∀ f ∈ fs, f.Ok A m ls s) :
    ∀ f ∈ fs.filterK (Fact.test fun v _ => v ≤ k), f.Ok A m (upd ls (k + 1) l) s := by
  intro f hf
  obtain ⟨hf, ht⟩ := List.mem_filterK.mp hf
  exact (H f hf).congr ht fun v e h => by rw [upd_ne (by have := of_decide_eq_true h; omega)]

theorem mapO_ok {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, mapO f l = some r → ∀ a ∈ l, ∃ b, f a = some b ∧ b ∈ r
  | [], _, _, _, h => by cases h
  | a :: as, r, h, b, hb => by
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, h1, .head _⟩
    · obtain ⟨c, h4, h5⟩ := mapO_ok h3 b hb
      exact ⟨c, h4, .tail _ h5⟩

variable (hG : G.Ok) (hD : D.Ok G) (hA : A.Ok G)
include hG hD hA

theorem chk_ok : ∀ {n N k : Nat} {t : Stmt} {h : H} {st : St} {r : List St} {m : Mem} {ls : Nat → Loc} {s : MachineData},
    (∀ N' < N, ∀ f F, D.fn f = some F → Contract G D N' f F) → chk D n k t h st = some r → Rel G A st.dep st.fs m ls s →
    (∀ m' ls', Ev D.P t m (ls k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls j) → Go G A N r m' ls') →
    (∀ m' s', Ev D.P t m (ls k) (.stop m') → End G A m' s' → G.X.Sf N D.stop s') → Owe G N st s := by
  intro n
  induction n with
  | zero => intro N k t h st r m ls s _ e; simp [chk] at e
  | succ n ih =>
    have all : ∀ {N k : Nat} {t : Stmt} {g : Soulgem.C.G} {l : List St} {r : List St} {m : Mem} {ls : Nat → Loc},
        (∀ N' < N, ∀ f F, D.fn f = some F → Contract G D N' f F) → all (chk D n k t) g l = some r →
        (∀ m' ls', Ev D.P t m (ls k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls j) → Go G A N r m' ls') →
        (∀ m' s', Ev D.P t m (ls k) (.stop m') → End G A m' s' → G.X.Sf N D.stop s') → Go G A N l m ls := by
      intro N k t g l r m ls hf e K S st hst s hr
      unfold Soulgem.C.all at e
      split at e
      · obtain ⟨a, x, h1, h2⟩ := zipM_ok e st hst
        exact ih hf h1 hr (fun m' ls' h h' st hst => K m' ls' h h' st (h2 st hst)) S
      · split at e
        · next hc =>
          obtain ⟨b, hb, hle⟩ := cover_ok (List.allK_eq_true.mp hc st hst)
          obtain ⟨x, h1, h2⟩ := joinM_ok e b hb
          have := St.le_ok (N := N) hle hr
          exact this.2 (ih hf h1 this.1 (fun m' ls' h h' st hst => K m' ls' h h' st (h2 st hst)) S)
        · cases e
    intro N k t h st r m ls s hf e hr K S
    cases h with
    | i hs h =>
      have e : (stp D.L D.code hs st).bind (chk D n k t h) = some r := by cases t <;> simpa only [chk] using e
      obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.mp e
      exact stp_ok hG hA hD h1 hr fun s' hr' => ih hf h2 hr' K S
    | post h l =>
      have e : (chk D n k t h st).bind (mapO (stps D.L D.code l)) = some r := by cases t <;> simpa only [chk] using e
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp e
      refine ih hf h1 hr (fun m' ls' h h' st hst s hr => ?_) S
      obtain ⟨y, h3, h4⟩ := mapO_ok h2 st hst
      exact stps_ok hG hA hD h3 hr (K m' ls' h h' y h4)
    | leaf =>
      cases t with
      | skip => simp only [chk] at e; cases e; exact K m ls .skip (fun _ _ => rfl) _ (.head _) s hr
      | refuse =>
        simp only [chk] at e
        split at e
        · next hh => unfold Owe; rw [ite_eq_left hh.2, hh.1]; exact S m s .refuse hr.toEnd
        · cases e
      | set x a =>
        simp only [chk] at e
        cases e
        refine K m (upd ls k (R.set (ls k) x (a.eval m (ls k)))) (by rw [upd_same]; exact .set) (fun j hj => upd_ne (by omega)) _ (.head _) s ?_
        exact { hr with fs := setF_ok hr.fs }
      | store c i a =>
        simp only [chk] at e
        split at e
        · next w ad o hc =>
          split at e
          · next hh =>
            cases e
            rw [Bool.and_eq_true, Bool.and_eq_true] at hh
            obtain ⟨⟨hw, h1⟩, h2⟩ := hh
            obtain rfl := of_decide_eq_true hw
            rw [hD.L] at h1
            have ha := cellH_ok h1 hr.fs
            refine .of (s_st (fit_wd c) (hD.code _ _ hc) (congrArg some ha) (valH_ok h2 hr.fs) (fun h => absurd ?_ h) ?_)
            · have := hr.mem c (i.eval m (ls k) % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1)
              unfold Has at this; rw [this]; rfl
            · refine (Go.land hG hD (l := [_]) (K _ ls .store (fun _ _ => rfl)) _ (.head _) _ ?_).sf rfl
              rw [← (size_wd c).1]
              exact hr.cell hG hA (storeF_ok hr.fs)
          · cases e
        · cases e
      | _ => simp [chk] at e
    | seq a g =>
      cases t with
      | seq t u =>
        simp only [chk] at e
        obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp e
        exact ih hf h1 hr (fun m1 ls1 e1 l1 => all hf h2 (fun m2 ls2 e2 l2 => K m2 ls2 (e1.seq e2) fun j hj => (l2 j hj).trans (l1 j hj))
          fun m2 s2 e2 => S m2 s2 (e1.seq e2)) fun m1 s1 e1 => S m1 s1 e1.seq_stop
      | _ => simp [chk] at e
    | ite c g g' =>
      cases t with
      | ite b t u =>
        simp only [chk] at e
        obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨x, h5, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
        refine chkC_ok hG hA hD h1 hr (fun hb => all hf h5 (fun m1 ls1 e1 l1 st hst => ?_) fun m1 s1 e1 => S m1 s1 (.yes hb e1))
          fun hb => all hf h4 (fun m1 ls1 e1 l1 st hst => ?_) fun m1 s1 e1 => S m1 s1 (.no hb e1)
        · exact K m1 ls1 (.yes hb e1) l1 st (List.mem_append_left _ hst)
        · exact K m1 ls1 (.no hb e1) l1 st (List.mem_append_right _ hst)
      | _ => simp [chk] at e
    | loop inv =>
      cases t with
      | loop c t =>
        simp only [chk] at e
        split at e
        · next hh =>
          rw [Bool.and_eq_true] at hh
          have head : ∀ M ≤ N, ∀ m1 (ls1 : Nat → Loc),
              (∀ m' ls', Ev D.P (.loop c t) m1 (ls1 k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls1 j) → Go G A N r m' ls') →
              (∀ m' s', Ev D.P (.loop c t) m1 (ls1 k) (.stop m') → End G A m' s' → G.X.Sf N D.stop s') →
              ∀ b ∈ inv, ∀ s, Rel G A b.1.dep b.1.fs m1 ls1 s → Owe G M b.1 s := by
            intro M
            induction M using Nat.strongRecOn with
            | _ M ihM =>
              intro hM m1 ls1 K S b hb s hr
              obtain ⟨x, h1, h2⟩ := joinM_ok e b hb
              obtain ⟨q, q1, h1⟩ := Option.bind_eq_some_iff.mp h1
              obtain ⟨y, y1, h1⟩ := Option.bind_eq_some_iff.mp h1
              split at h1
              · next hx =>
                cases h1
                refine chkC_ok hG hA hD q1 hr (fun hc => all (fun N' h => hf N' (by omega)) y1 (fun m2 ls2 e2 l2 st hst s2 hr2 => ?_)
                  fun m' s' e' he => (S m' s' (.loop_stop hc e') he).mono hM)
                  fun hc st hst s hr => (K m1 ls1 (.loop_end hc) (fun _ _ => rfl) st (h2 st hst) s hr).mono hM
                have hx := List.allK_eq_true.mp hx st hst
                rw [Bool.and_eq_true] at hx
                obtain ⟨b', hb', hle⟩ := cover_ok hx.2
                unfold Owe; rw [ite_eq_left hx.1]
                cases M with
                | zero => trivial
                | succ M =>
                  have hle := St.le_ok (N := M) hle (s := s2) (m := m2) (ls := ls2) hr2
                  exact hle.2 (ihM M (Nat.lt_succ_self M) (by omega) m2 ls2 (fun m' ls' h h' => K m' ls' (.loop_go hc e2 h) fun j hj => (h' j hj).trans (l2 j hj))
                    (fun m' s' h => S m' s' (.loop_go hc e2 h)) b' hb' s2 hle.1)
              · cases h1
          obtain ⟨b, hb, hle⟩ := cover_ok hh.1
          have := St.le_ok (N := N) hle hr
          exact this.2 (head N (Nat.le_refl _) m ls K S b hb s this.1)
        · cases e
      | _ => simp [chk] at e
    | call =>
      cases t with
      | call x f as =>
        simp only [chk] at e
        split at e
        · next F t hF hc =>
          split at e
          · next hh =>
            cases e
            obtain ⟨h1, h2, h3, h4⟩ := hh
            exact call_ok hG hD hA (fun N' h => hf N' h f F hF) hc h1 h2 h3 h4 hr
              (fun m' l' h => .land hG hD (l := [_]) <| K m' _ (by rw [upd_same]; exact .call h) fun j hj => upd_ne (by omega)) fun m' s' h => S m' s' (.call_stop h)
          · cases e
        · cases e
      | _ => simp [chk] at e
    | tail =>
      cases t with
      | call x f as =>
        simp only [chk] at e
        split at e
        · next F hF =>
          split at e
          · next hh =>
            cases e
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
            refine land_ok hG hD ?_
            unfold Owe; rw [ite_eq_left h2, h1]
            exact tail_ok hG hD hA (fun N' h => hf N' h f F hF) h4 h3 h5 h6 hr
              (fun m' l' h => K m' _ (by rw [upd_same]; exact .call h) fun j hj => upd_ne (by omega)) fun m' s' h => S m' s' (.call_stop h)
          · cases e
        · cases e
      | _ => simp [chk] at e
    | inl fs h =>
      cases t with
      | call x f as =>
        simp only [chk] at e
        split at e
        · next hh =>
          obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.mp e
          refine (show Owe G N { st with fs := fs.appK <| st.fs.filterK (Fact.test fun v _ => v ≤ k) } s from ih (ls := upd ls (k + 1) (R.args (as.map (·.eval m (ls k))))) hf h1 { hr with fs := fun f hf => ?_ } ?_ ?_)
          · rcases List.mem_appK.mp hf with hf | hf
            · exact (parF_ok hr.fs (List.allK_eq_true.mp hh f hf))
            · exact below_ok hr.fs f hf
          · intro m1 ls1 e1 l1 y hy s1 hr1
            rw [upd_same] at e1
            have l2 : ∀ j ≤ k, ls1 j = ls j := fun j hj => (l1 j (by omega)).trans (upd_ne (by omega))
            have := K m1 (upd ls1 k (R.set (ls1 k) x ((Exp.var 0).eval m1 (ls1 (k + 1))))) (by
              rw [upd_same, l2 k (Nat.le_refl k)]; exact .call e1) (fun j hj => (upd_ne (by omega)).trans (l2 j (by omega)))
              _ (List.mem_map_of_mem hy) s1 { hr1 with fs := setF_ok (k := k) (x := x) (v := k + 1) (e := .var 0) hr1.fs }
            exact this
          · intro m1 s1 e1
            rw [upd_same] at e1
            exact S m1 s1 (.call_stop e1)
        · cases e
      | _ => simp [chk] at e

end Soulgem.C
