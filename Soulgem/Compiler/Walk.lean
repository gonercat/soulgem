import Soulgem.Compiler.Sound

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {m m' : Mem} {ls ls' : Nat → Loc} {s : Cpu.State} {D : Prg} {N : Nat} {st st' : St} {fs : Facts}

theorem valH_ok {o : Opd} {v : Nat} {e : Exp} {w : Nat} (h : valH fs w o v e = true) (H : ∀ f ∈ fs, f.Ok A m ls s) :
    o.val w s (e.eval m (ls v) % 2 ^ w) := by
  unfold valH at h
  split at h
  · have h : V s _ = _ := has_ok h H
    show V s _ % _ = _; rw [h]; rfl
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have h2 : _ = e.eval m (ls v) := has_ok h.2 H
    refine ⟨Nat.lt_trans h.1.1 (by decide), ?_⟩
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

theorem args_small {l : Loc} {as : List Exp} (hs : Small l) (h : as.allK Exp.lits = true) : Small (R.args (as.map (·.eval m l))) := fun j => by
  show (as.map (·.eval m l)).getD j 0 < _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : as[j]? with
  | none => exact Nat.two_pow_pos 64
  | some a => exact hs.exp (List.allK_eq_true.mp h a (List.mem_of_getElem? e))

theorem End.fuel {n : Nat} (hn : n ≤ A.fuel) (h : End G { A with fuel := n } m s) : End G A m s :=
  ⟨h.mem, h.out, h.kn, fun v hv => Nat.le_trans (h.left v hv) hn⟩

section
variable (hG : G.Ok) (hA : A.Ok G) (hD : D.Ok G)
include hG hA hD

/-- A tick with rounds left; without one the run ends. -/
theorem tick_ok (h : tick D st = some st') (hr : Rel G A st.dep st.fs m ls s)
    (k : ∀ n s', n + 1 ≤ A.fuel → Rel G { A with fuel := n } st'.dep st'.fs m ls s' → Owe G st' s') : Owe G st s := by
  unfold tick at h
  split at h
  · next c1 =>
    rw [hD.L] at c1
    have hb := r0_bound hG hA
    have ht := hG.tick; have hlo := hG.L.bound .nd 0 (by decide)
    have hK := hG.K.low; have h1 := hA.bot; have h2 := hA.top
    simp only [lowEnd, guardLen] at hK
    have at' : (BitVec.ofNat 64 G.L.tick).toNat = G.L.tick := num (by omega)
    obtain ⟨v, hv⟩ := X86.Known.has (m := s.mem) (a := .ofNat 64 G.L.tick) (n := 8) fun i hi => by
      have := toNat_plus (a := BitVec.ofNat 64 G.L.tick) (i := i) (by omega)
      exact hr.kn _ (.inr (by omega)) (by omega)
    have hle := hr.left v hv
    refine s_tick (hD.code _ _ c1) hv fun fl hcf => ?_
    -- `t`: where the run goes on
    suffices go : ∀ t, st' = St.land D.code { st with i := t } → ¬ v < 1 →
        G.X.Sf t { s with mem := poke s.mem (.ofNat 64 G.L.tick) 8 ((v + 2 ^ 64 - 1) % 2 ^ 64), flags := fl } by
      split at h
      · next t c2 =>
        split at h
        · next e =>
          cases h; subst e
          refine s_jcc (hD.code _ _ c2) (fun _ => hD.quit _) fun hn => go _ rfl fun h0 => ?_
          rw [show Cpu.holds CC.b.code fl = fl.cf from rfl, hcf, decide_eq_true h0] at hn; cases hn
        · cases h
      · next t c2 =>
        split at h
        · next c3 =>
          cases h
          refine s_jcc (hD.code _ _ c2) (fun hn => go _ rfl fun h0 => ?_) fun _ => s_jmp (hD.code _ _ c3) (hD.quit _)
          rw [show Cpu.holds CC.ae.code fl = !fl.cf from rfl, hcf, decide_eq_true h0] at hn; cases hn
        · cases h
      · cases h
    rintro t rfl h0
    have hv64 : v < 2 ^ 64 := hv.1
    rw [show (v + 2 ^ 64 - 1) % 2 ^ 64 = v - 1 by omega]
    have far {b w x : Nat} (hb1 : 2 ^ 32 ≤ b) (hb2 : b + w ≤ 2 ^ 47) (h : Has s.mem (.ofNat 64 b) w x) : Has (poke s.mem (.ofNat 64 G.L.tick) 8 (v - 1)) (.ofNat 64 b) w x := by
      have : (BitVec.ofNat 64 b).toNat = b := num (by omega)
      exact h.other (by omega) (by omega) (by omega)
    suffices R : Rel G { A with fuel := v - 1 } st.dep st.fs m ls { s with mem := poke s.mem (.ofNat 64 G.L.tick) 8 (v - 1), flags := fl } from
      land_ok hG hD (st := { st with i := t }) (k (v - 1) _ (by omega) (by unfold St.land; split <;> exact R))
    refine ⟨hr.sp, fun f hf => ?_, fun c j hj => ?_, fun a h3 h4 => ?_, fun a h3 h4 => isSome_poke.trans (hr.kn a h3 h4), fun u hu => ?_⟩
    · have := hr.fs f hf
      cases f with
      | «at» p x => cases p with
        | s j => cases x <;> exact ⟨this.1, far (b := A.r0 - 8 * j) (by have := this.1; omega) (by omega) this.2⟩
        | r | n => cases x <;> exact this
      | lt | nz => exact this
    · have := hG.L.bound c j hj
      exact far (by omega) (by omega) (hr.mem c j hj)
    · exact (poke_other (by omega) (by have h3 : A.r0 ≤ a.toNat := h3; omega)).trans (hr.out a h3 h4)
    · exact Nat.le_of_eq (Has.inj hu (.poke hv.known (by decide) (by omega)))
  · cases h

theorem tests_ok {k n : Nat} {c : Cnd} : ∀ {inv : List (St × HC × Bool)} {r : Two}, tests D k n c inv = some r → ∀ {b : St × HC × Bool}, b ∈ inv →
    Rel G A b.1.dep b.1.fs m ls s → (c.holds m (ls k) → Go G A r.1 m ls) → (¬ c.holds m (ls k) → Go G A r.2 m ls) → Owe G b.1 s
  | (st, h, t) :: l, r, e, b, hb, hr, ky, kn => by
    obtain ⟨q, h1, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨x, h2, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨p, h3, rfl⟩ := Option.map_eq_some_iff.mp e
    rcases List.mem_cons.mp hb with rfl | hb
    · refine chkC_ok hG hA hD h1 hr (fun hc st hst s hr1 => ?_) fun hc st hst => kn hc st (List.mem_append_left _ hst)
      cases t with
      | false => cases h2; exact ky hc st (List.mem_append_left _ hst) s hr1
      | true =>
        obtain ⟨y, h4, h5⟩ := mapO_ok h2 st hst
        exact tick_ok hG hA hD h4 hr1 fun n s' hn hr' => ky hc y (List.mem_append_left _ h5) s' (hr'.fuel (by omega))
    · exact tests_ok h3 hb hr (fun hc st hst => ky hc st (List.mem_append_right _ hst)) fun hc st hst => kn hc st (List.mem_append_right _ hst)

/-- A state with a tick: a round leaves less. -/
theorem ticks_ok {k n f : Nat} {c : Cnd} : ∀ {inv : List (St × HC × Bool)} {r : Two}, tests D k n c inv = some r → ∀ {b : St × HC × Bool}, b ∈ inv → b.2.2 = true →
    Rel G { A with fuel := f } b.1.dep b.1.fs m ls s → (0 < f → c.holds m (ls k) → Go G { A with fuel := f - 1 } r.1 m ls) →
    (¬ c.holds m (ls k) → Go G { A with fuel := f } r.2 m ls) → Owe G b.1 s
  | (st, h, t) :: l, r, e, b, hb, ht, hr, ky, kn => by
    obtain ⟨q, h1, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨x, h2, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨p, h3, rfl⟩ := Option.map_eq_some_iff.mp e
    have hA' : Act.Ok { A with fuel := f } G := ⟨hA.bot, hA.top, hA.ra⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · cases ht
      refine chkC_ok hG hA' hD h1 hr (fun hc st hst s hr1 => ?_) fun hc st hst => kn hc st (List.mem_append_left _ hst)
      obtain ⟨y, h4, h5⟩ := mapO_ok h2 st hst
      refine tick_ok hG hA' hD h4 hr1 fun n s' hn hr' => ky (by have : n + 1 ≤ f := hn; omega) hc y (List.mem_append_left _ h5) s' ?_
      exact Rel.fuel (A := { A with fuel := f - 1 }) (by have : n + 1 ≤ f := hn; show n ≤ f - 1; omega) hr'
    · exact ticks_ok h3 hb ht hr (fun h0 hc st hst => ky h0 hc st (List.mem_append_right _ hst)) fun hc st hst => kn hc st (List.mem_append_right _ hst)
end

variable (hG : G.Ok) (hD : D.Ok G)
include hG hD

theorem chk_ok {q : Nat} : ∀ {n k : Nat} {A : Act} {t : Stmt} {h : H} {st : St} {r : List St} {m : Mem} {ls : Nat → Loc} {s : Cpu.State},
    A.Ok G → Below G D A q → chk D q n k t h st = some r → Rel G A st.dep st.fs m ls s → Small (ls k) →
    (∀ m' ls', Ev D.P t m (ls k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls j) → Small (ls' k) → Go G A r m' ls') →
    (∀ m' s', Ev D.P t m (ls k) (.stop m') → End G A m' s' → G.X.Sf D.stop s') → Owe G st s := by
  intro n
  induction n with
  | zero => intro k A t h st r m ls s _ _ e; simp [chk] at e
  | succ n ih =>
    have all : ∀ {k : Nat} {A : Act} {t : Stmt} {g : Soulgem.C.G} {l : List St} {r : List St} {m : Mem} {ls : Nat → Loc}, A.Ok G → Below G D A q →
        all (chk D q n k t) g l = some r → Small (ls k) →
        (∀ m' ls', Ev D.P t m (ls k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls j) → Small (ls' k) → Go G A r m' ls') →
        (∀ m' s', Ev D.P t m (ls k) (.stop m') → End G A m' s' → G.X.Sf D.stop s') → Go G A l m ls := by
      intro k A t g l r m ls hA hf e hs K S st hst s hr
      unfold Soulgem.C.all at e
      split at e
      · obtain ⟨a, x, h1, h2⟩ := zipM_ok e st hst
        exact ih hA hf h1 hr hs (fun m' ls' h h' hs st hst => K m' ls' h h' hs st (h2 st hst)) S
      · split at e
        · next hc =>
          obtain ⟨b, hb, hle⟩ := cover_ok (List.allK_eq_true.mp hc st hst)
          obtain ⟨x, h1, h2⟩ := joinM_ok e b hb
          have := St.le_ok hle hr
          exact this.2 (ih hA hf h1 this.1 hs (fun m' ls' h h' hs st hst => K m' ls' h h' hs st (h2 st hst)) S)
        · cases e
    intro k A t h st r m ls s hA hf e hr hs K S
    cases h with
    | i hv h =>
      have e : (stp D.L D.code hv st).bind (chk D q n k t h) = some r := by cases t <;> simpa only [chk] using e
      obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.mp e
      exact stp_ok hG hA hD h1 hr fun s' hr' => ih hA hf h2 hr' hs K S
    | post h l =>
      have e : (chk D q n k t h st).bind (mapO (stps D.L D.code l)) = some r := by cases t <;> simpa only [chk] using e
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp e
      refine ih hA hf h1 hr hs (fun m' ls' h h' hs st hst s hr => ?_) S
      obtain ⟨y, h3, h4⟩ := mapO_ok h2 st hst
      exact stps_ok hG hA hD h3 hr (K m' ls' h h' hs y h4)
    | leaf =>
      cases t with
      | skip => simp only [chk] at e; cases e; exact K m ls .skip (fun _ _ => rfl) hs _ (.head _) s hr
      | refuse =>
        simp only [chk] at e
        split at e
        · next hh => unfold Owe; rw [hh]; exact S m s .refuse hr.toEnd
        · cases e
      | set x a =>
        simp only [chk] at e
        split at e
        · next hl =>
          cases e
          refine K m (upd ls k (R.set (ls k) x (a.eval m (ls k)))) (by rw [upd_same]; exact .set) (fun j hj => upd_ne (by omega))
            (by rw [upd_same]; exact hs.set (hs.exp hl)) _ (.head _) s ?_
          exact { hr with fs := setF_ok hr.fs }
        · cases e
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
            refine s_st (fit_wd c) (hD.code _ _ hc) (congrArg some ha) (valH_ok h2 hr.fs) fun _ => ?_
            refine Go.land hG hD (l := [_]) (K _ ls .store (fun _ _ => rfl) hs) _ (.head _) _ ?_
            rw [Nat.mod_mod, ← (size_wd c).1]
            exact hr.cell hG hA (storeF_ok hr.fs)
          · cases e
        · cases e
      | _ => simp [chk] at e
    | seq a g =>
      cases t with
      | seq t u =>
        simp only [chk] at e
        obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp e
        exact ih hA hf h1 hr hs (fun m1 ls1 e1 l1 hs => all hA hf h2 hs (fun m2 ls2 e2 l2 => K m2 ls2 (e1.seq e2) fun j hj => (l2 j hj).trans (l1 j hj))
          fun m2 s2 e2 => S m2 s2 (e1.seq e2)) fun m1 s1 e1 => S m1 s1 e1.seq_stop
      | _ => simp [chk] at e
    | ite c g g' =>
      cases t with
      | ite b t u =>
        simp only [chk] at e
        obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨x, h5, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
        refine chkC_ok hG hA hD h1 hr (fun hb => all hA hf h5 hs (fun m1 ls1 e1 l1 hs st hst => ?_) fun m1 s1 e1 => S m1 s1 (.yes hb e1))
          fun hb => all hA hf h4 hs (fun m1 ls1 e1 l1 hs st hst => ?_) fun m1 s1 e1 => S m1 s1 (.no hb e1)
        · exact K m1 ls1 (.yes hb e1) l1 hs st (List.mem_append_left _ hst)
        · exact K m1 ls1 (.no hb e1) l1 hs st (List.mem_append_right _ hst)
      | _ => simp [chk] at e
    | loop inv g =>
      cases t with
      | loop c t =>
        simp only [chk] at e
        split at e
        · next hh =>
          obtain ⟨q', h1, e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨y, h2, e⟩ := Option.bind_eq_some_iff.mp e
          split at e
          · next hx =>
            cases e
            -- one round, with what holds at the head of the next one
            have turn : ∀ {A : Act}, A.Ok G → Below G D A q → ∀ {m1 : Mem} {ls1 : Nat → Loc}, Small (ls1 k) →
                (∀ m' ls', Ev D.P (.loop c t) m1 (ls1 k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls1 j) → Small (ls' k) → Go G A q'.2 m' ls') →
                (∀ m' s', Ev D.P (.loop c t) m1 (ls1 k) (.stop m') → End G A m' s' → G.X.Sf D.stop s') →
                (∀ m2 ls2, c.holds m1 (ls1 k) → Ev D.P t m1 (ls1 k) (.go m2 (ls2 k)) → (∀ j < k, ls2 j = ls1 j) → Small (ls2 k) →
                  ∀ b ∈ back c t inv, ∀ s, Rel G A b.1.dep b.1.fs m2 ls2 s → Owe G b.1 s) → c.holds m1 (ls1 k) → Go G A q'.1 m1 ls1 := by
              intro A hA hf m1 ls1 hs K S next hc
              refine all hA hf h2 hs (fun m2 ls2 e2 l2 hs2 st hst s2 hr2 => ?_) fun m' s' e' he => S m' s' (.loop_stop hc e') he
              obtain ⟨b', hb', hle⟩ := cover_ok (List.allK_eq_true.mp hx st hst)
              have hle := St.le_ok hle hr2
              exact hle.2 (next m2 ls2 hc e2 l2 hs2 b' hb' s2 hle.1)
            have go2 : ∀ {A : Act} {m1 m2 : Mem} {ls1 ls2 : Nat → Loc}, c.holds m1 (ls1 k) → Ev D.P t m1 (ls1 k) (.go m2 (ls2 k)) → (∀ j < k, ls2 j = ls1 j) →
                (∀ m' ls', Ev D.P (.loop c t) m1 (ls1 k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls1 j) → Small (ls' k) → Go G A q'.2 m' ls') →
                ∀ m' ls', Ev D.P (.loop c t) m2 (ls2 k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls2 j) → Small (ls' k) → Go G A q'.2 m' ls' :=
              fun hc e2 l2 K m' ls' h h' => K m' ls' (.loop_go hc e2 h) fun j hj => (h' j hj).trans (l2 j hj)
            obtain ⟨b, hb, hle⟩ := cover_ok hh
            have start := St.le_ok hle hr
            refine start.2 ?_
            cases he : R.ends c t with
            | true =>
              rw [show back c t inv = inv by unfold back; rw [he]; rfl] at turn
              obtain ⟨μ, hμ⟩ := ends_ok (P := D.P) he
              have head : ∀ M, ∀ m1 (ls1 : Nat → Loc), μ m1 (ls1 k) = M → Small (ls1 k) →
                  (∀ m' ls', Ev D.P (.loop c t) m1 (ls1 k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls1 j) → Small (ls' k) → Go G A q'.2 m' ls') →
                  (∀ m' s', Ev D.P (.loop c t) m1 (ls1 k) (.stop m') → End G A m' s' → G.X.Sf D.stop s') →
                  ∀ b ∈ inv, ∀ s, Rel G A b.1.dep b.1.fs m1 ls1 s → Owe G b.1 s := by
                intro M
                induction M using Nat.strongRecOn with
                | _ M ihM =>
                  intro m1 ls1 hM hs K S b hb s hr
                  exact tests_ok hG hA hD h1 hb hr (fun hc => turn hA hf hs K S (fun m2 ls2 hc e2 l2 hs2 => ihM (μ m2 (ls2 k)) (hM ▸ hμ hs hc e2) m2 ls2 rfl hs2
                    (go2 hc e2 l2 K) fun m' s' h => S m' s' (.loop_go hc e2 h)) hc) fun hc => K m1 ls1 (.loop_end hc) (fun _ _ => rfl) hs
              exact head _ m ls rfl hs K S b hb s start.1
            | false =>
              rw [show back c t inv = inv.filterK fun b => b.2.2 by unfold back; rw [he]; rfl] at turn
              have head : ∀ n, n ≤ A.fuel → ∀ m1 (ls1 : Nat → Loc), Small (ls1 k) →
                  (∀ m' ls', Ev D.P (.loop c t) m1 (ls1 k) (.go m' (ls' k)) → (∀ j < k, ls' j = ls1 j) → Small (ls' k) → Go G A q'.2 m' ls') →
                  (∀ m' s', Ev D.P (.loop c t) m1 (ls1 k) (.stop m') → End G A m' s' → G.X.Sf D.stop s') →
                  ∀ b ∈ inv, b.2.2 = true → ∀ s, Rel G { A with fuel := n } b.1.dep b.1.fs m1 ls1 s → Owe G b.1 s := by
                intro n
                induction n with
                | zero =>
                  intro hn m1 ls1 hs K S b hb ht s hr
                  exact ticks_ok hG hA hD h1 hb ht hr (fun h => absurd h (Nat.not_lt_zero _)) fun hc st hst s hr => K m1 ls1 (.loop_end hc) (fun _ _ => rfl) hs st hst s (hr.fuel hn)
                | succ n ihn =>
                  intro hn m1 ls1 hs K S b hb ht s hr
                  have hn' : n ≤ A.fuel := Nat.le_of_succ_le hn
                  exact ticks_ok hG hA hD h1 hb ht hr (fun _ hc => turn (A := { A with fuel := n }) ⟨hA.bot, hA.top, hA.ra⟩ hf hs (fun m' ls' a b c st hst s hr => K m' ls' a b c st hst s (hr.fuel hn'))
                    (fun m' s' h he => S m' s' h (he.fuel hn')) (fun m2 ls2 hc e2 l2 hs2 b' hb' => ihn hn' m2 ls2 hs2
                    (go2 hc e2 l2 K) (fun m' s' h => S m' s' (.loop_go hc e2 h)) b' (List.mem_filterK.mp hb').1 (List.mem_filterK.mp hb').2) hc)
                    fun hc st hst s hr => K m1 ls1 (.loop_end hc) (fun _ _ => rfl) hs st hst s (hr.fuel hn)
              have ticked : ∀ m2 (ls2 : Nat → Loc), c.holds m (ls k) → Ev D.P t m (ls k) (.go m2 (ls2 k)) → (∀ j < k, ls2 j = ls j) → Small (ls2 k) →
                  ∀ b ∈ inv.filterK (fun b => b.2.2), ∀ s, Rel G A b.1.dep b.1.fs m2 ls2 s → Owe G b.1 s := fun m2 ls2 hc e2 l2 hs2 b' hb' =>
                head A.fuel (Nat.le_refl _) m2 ls2 hs2 (go2 hc e2 l2 K) (fun m' s' h => S m' s' (.loop_go hc e2 h)) b' (List.mem_filterK.mp hb').1 (List.mem_filterK.mp hb').2
              exact tests_ok hG hA hD h1 hb start.1 (turn hA hf hs K S ticked) fun hc => K m ls (.loop_end hc) (fun _ _ => rfl) hs
          · cases e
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
            exact call_ok hG hD hA (fun A' h => hf f F hF A' (.inl h)) hc h1 h2 h3 h4 hr
              (fun m' l' h0 h => .land hG hD (l := [_]) <| K m' _ (by rw [upd_same]; exact .call h) (fun j hj => upd_ne (by omega)) (by rw [upd_same]; exact hs.set h0)) fun m' s' h => S m' s' (.call_stop h)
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
            unfold Owe; rw [h1]
            exact tail_ok hG hD hA (fun A' h => hf f F hF A' (.inr ⟨h, h2⟩)) h4 h3 h5 h6 hr
              (fun m' l' h0 h => K m' _ (by rw [upd_same]; exact .call h) (fun j hj => upd_ne (by omega)) (by rw [upd_same]; exact hs.set h0)) fun m' s' h => S m' s' (.call_stop h)
          · cases e
        · cases e
      | _ => simp [chk] at e
    | inl fs h =>
      cases t with
      | call x f as =>
        simp only [chk] at e
        split at e
        · next hh =>
          obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp hh
          obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.mp e
          refine (show Owe G { st with fs := fs.appK <| st.fs.filterK (Fact.test fun v _ => v ≤ k) } s from ih (ls := upd ls (k + 1) (R.args (as.map (·.eval m (ls k))))) hA hf h1 { hr with fs := fun f hf => ?_ } (by rw [upd_same]; exact args_small hs hl) ?_ ?_)
          · rcases List.mem_appK.mp hf with hf | hf
            · exact (parF_ok hr.fs (List.allK_eq_true.mp hh f hf))
            · exact below_ok hr.fs f hf
          · intro m1 ls1 e1 l1 hs1 y hy s1 hr1
            rw [upd_same] at e1
            have l2 : ∀ j ≤ k, ls1 j = ls j := fun j hj => (l1 j (by omega)).trans (upd_ne (by omega))
            exact K m1 (upd ls1 k (R.set (ls1 k) x ((Exp.var 0).eval m1 (ls1 (k + 1))))) (by
              rw [upd_same, l2 k (Nat.le_refl k)]; exact .call e1) (fun j hj => (upd_ne (by omega)).trans (l2 j (by omega)))
              (by rw [upd_same, l2 k (Nat.le_refl k)]; exact hs.set (hs1 0))
              _ (List.mem_map_of_mem hy) s1 { hr1 with fs := setF_ok (k := k) (x := x) (v := k + 1) (e := .var 0) hr1.fs }
          · intro m1 s1 e1
            rw [upd_same] at e1
            exact S m1 s1 (.call_stop e1)
        · cases e
      | _ => simp [chk] at e

end Soulgem.C
