module

public import Soulgem.Checker.StoreParts
public import Soulgem.Checker.MakeProg

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name} {P : Fn → Stmt} {S R : List Fn}

theorem within_ok [Tabs C.B] {m : Mem} {G : Ghost} {l : Loc} {n : Nat} {Q : Mem → Loc → Prop} (hI : Inv m G C.B)
    (used : ∀ t < 2 ^ 31, (t < 2 ^ 30 → t < rd m .gl 36) → (2 ^ 30 ≤ t → t < rd m .gl 37) → rd m .nd t ≠ 0 → (G.term t).isSome)
    (hQ : ∀ tt l', G.term (l 1) = some tt → (∀ i, tt.reads i → i < l 4) → (∀ y, y ≠ 7 → l' y = l y) → Q m l') :
    wp P (fun _ => True) n within Q m l := by
  refine wp_seq (wp_need fun ⟨h1, h2⟩ => wp_seq ?_)
  evloc at h1 h2
  suffices ∀ tt, G.term (l 1) = some tt → wp P (fun _ => True) n (7 ≔ L .mk &1 ;;
      .ite (wideE &7) (need (.not (&4 ≺ rangeE &7))) (.ite (&4 ≺ #30) (need (.low 30 &7 ≺ .shlv #1 &4)) .skip)) Q m l by
    refine wp_ite (fun h3 => wp_need fun h4 => ?_) fun h3 => wp_need fun h4 => ?_ <;> evloc at h3 h4
    · obtain ⟨tt, e⟩ := Option.isSome_iff_exists.mp (used (l 1) h1 (fun _ => h4) (fun h => absurd h (by omega)) h2)
      exact this tt e
    · obtain ⟨tt, e⟩ := Option.isSome_iff_exists.mp (used (l 1) h1 (fun h => absurd h h3) (fun _ => h4) h2)
      exact this tt e
  intro tt ht
  have T := hI.terms _ tt ht
  have e : ∀ y, y ≠ 7 → set l 7 (rd m .mk (l 1)) y = l y := fun y hy => ite_eq_right hy
  refine wp_seq (wp_set (wp_ite (fun hw => wp_need fun h3 => ?_) fun hw => wp_ite (fun h3 => wp_need fun h4 => ?_) fun h3 => wp_skip ?_))
  · evloc [wideE, rangeE] at hw h3
    have hw := wide_iff.mp hw
    refine hQ tt _ ht (fun i hi => ?_) e
    have := (T.wide hw i hi).1
    rw [rng, ite_eq_left hw] at this
    omega
  · evloc [wideE] at hw h3 h4
    have hm := T.mask (by simpa using mt wide_iff.mpr hw)
    refine hQ tt _ ht (fun i hi => ?_) e
    obtain ⟨a, b⟩ := (hm i).mp hi
    have hb : (rd m .mk (l 1) % 2 ^ 30).testBit i = true := by
      rw [Nat.testBit_mod_two_pow, b, decide_eq_true a]; rfl
    have h5 : 2 ^ i ≤ rd m .mk (l 1) % 2 ^ 30 := Nat.ge_two_pow_of_testBit hb
    have h6 : 2 ^ l 4 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (show l 4 < 64 by omega), Nat.one_mul, Nat.mod_eq_of_lt h6] at h4
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt h5 h4)
  · evloc [wideE] at hw h3
    have hm := T.mask (by simpa using mt wide_iff.mpr hw)
    exact hQ tt _ ht (fun i hi => by have := ((hm i).mp hi).1; omega) e

theorem make_ok (h : AllFns P S R) (inj : Function.Injective o.nm) (hm : P .make = remakeP) : @OpOk Φ P C (full o pn) .make := by
  let _ := full o pn
  intro m G as n hI
  unfold Runs; rw [hm]
  have pt := fun j => parts (C := C) (pn := pn) h inj j
  have own := h.own
  have hT := fits_all (nm := o.nm) (pn := pn) (others_free (o := o))
  have H : RecHost o.nm C := host_levels (nm := o.nm) (pn := pn) others_bears
  have plug : ∀ j, PlugSpec C.B P j := fun j => by
    have := plug_ok (B := C.B) (Y := P) (n := j) (fun k _ => by rw [own]; exact (pt k).outside.instkey)
      (fun k _ => by rw [own]; exact (pt k).inside.scope) (fun k _ => by rw [own]; exact (pt k).inside.eval) h.red.plug
    rwa [own] at this
  have levs : ∀ {m G}, Inv m G C.B → Levels.Holds o.nm pn m G := fun hI => hT.has hI.tabs
  have file : ∀ {m G}, Inv m G C.B → FileTab o.M m G := fun hI => hI.tabs.2.2.2.2.2.2.2.2.2.1
  have name : ∀ {m G a}, Inv m G C.B → a ≤ rd m .gl 144 → G.name a = some (nameOf o.M a) := fun {m G a} hI ha => by
    rw [(file hI).name, ite_eq_left]; rwa [(file hI).counts 144 (by decide)] at ha
  have made : ∀ {m r s}, (r = 0 ∨ rd m .lx s = r) → Levels.Made m r := fun h => h.imp id fun h => ⟨_, h⟩
  generalize args as = l
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun ⟨b0, b1, b2⟩ => wp_ite (fun k0 => ?_) fun k0 => ?_)))))))
  · evloc at b0 b1 b2 k0
    have hL0 := (levs hI).lists
    refine wp_ite (fun h4 => ?_) fun h4 => wp_ite (fun h5 => wp_seq (wp_need fun h6 => ?_)) fun h5 => ?_
    · evloc at h4
      refine wp_seq (wp_mono (Q' := fun m' l' => m' = m ∧ (∀ y < 3, l' y = l y) ∧ (l 0 = 1 → l 1 + 1 < Levels.maxParam) ∧
        (l 0 ≠ 1 → l 1 < Levels.count m)) ?_ ?_)
      · refine wp_ite (fun h7 => wp_need fun h8 => ?_) fun h7 => wp_need fun h8 => ?_ <;> evloc at h7 h8
        · refine ⟨rfl, fun y hy => ?_, fun _ => by omega, fun h => absurd h7 h⟩
          simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · refine ⟨rfl, fun y hy => ?_, fun h => absurd h h7, fun _ => h8⟩
          simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rintro m l₁ ⟨rfl, e, h1, h2⟩
      refine wp_seq (wp_mono (Q' := fun m' l' => m' = m ∧ (∀ y < 3, l' y = l y) ∧ (2 ≤ l 0 → l 2 < Levels.count m) ∧
        (l 0 < 2 → l 2 = 0)) ?_ ?_)
      · refine wp_ite (fun h7 => wp_need fun h8 => ?_) fun h7 => wp_need fun h8 => ?_ <;>
          evloc [e 0 (by decide), e 2 (by decide)] at h7 h8
        · exact ⟨rfl, e, fun h => absurd h (by omega), fun _ => h8⟩
        · exact ⟨rfl, e, fun _ => h8, fun h => absurd h h7⟩
      rintro m l₂ ⟨rfl, e₂, h3, h7⟩
      refine call_to (vs := ([l 0, l 1, l 2])) (by evloc [e₂ 0 (by decide), e₂ 1 (by decide), e₂ 2 (by decide)])
        (fun j _ => Levels.runs_in h.link.levels (by decide) (Levels.lnode_ok hL0.lev (by omega) h1 h2 h3 h7)) ?_
      rintro m' r ⟨s, -, -⟩
      exact ⟨_, (s.ext.step (s.lists hL0) hT hI 0).inv⟩
    · evloc [madeE] at h6
      refine call_to (vs := ([l 1, l 2])) (by evloc)
        (fun j _ => Levels.runs_in h.link.levels (by decide) (Levels.inst_ok hL0 ([l 1, l 2]) rfl rfl (made h6))) ?_
      rintro m' r ⟨e, s, -, -⟩
      exact ⟨_, (e.step s hT hI 0).inv⟩
    · refine call_to (vs := ([l 1])) (by evloc) (fun j _ => Levels.runs_in h.link.levels (by decide) (Levels.lrow_ok hL0 b1)) ?_
      rintro m' r ⟨e, s, -⟩
      exact ⟨_, (e.step s hT hI 0).inv⟩
  evloc at b0 b1 b2 k0
  have hv := hI.vsp
  refine wp_seq (wp_need fun h31 => wp_seq (wp_set ?_))
  evloc at h31
  generalize hl₁ : set _ 7 _ = l₁
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ : l₁ 0 = l 0 ∧ l₁ 1 = l 1 ∧ l₁ 2 = l 2 ∧ l₁ 3 = l 3 ∧ l₁ 4 = l 0 / 2 ^ 16 % 2 ^ 12 ∧
    l₁ 5 = l 0 / 2 ^ 28 ∧ l₁ 6 = vsp m ∧ l₁ 7 = 0 := by subst hl₁; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hl₁
  generalize hc : l 0 / 2 ^ 16 % 2 ^ 12 = c at *
  generalize hp : vsp m = p at *
  have hc12 : c < 2 ^ 12 := hc ▸ Nat.mod_lt _ (by decide)
  have h31 : p + c < 2 ^ 31 := by
    have : rd m .gl 3 = p := hp
    rw [this] at h31; omega
  refine wp_seq (wp_loop (fun m' l' => (∀ y < 7, l' y = l₁ y) ∧ l' 7 ≤ c ∧ Inv m' G C.B ∧ ∀ j < l' 7, Is m' (rd m' .st (p + j)))
    ⟨fun _ _ => rfl, by omega, hI, fun j hj => by omega⟩ ?_ ?_)
  · rintro j - m' l' ⟨e, h7, I, hs⟩ hlt
    refine wp_seq (wp_set (wp_seq (wp_need fun iu => wp_seq (wp_store (wp_set ?_)))))
    evloc [inUse, e 4 (by decide), e4, e 6 (by decide), e6] at iu hlt ⊢
    have a1 : (p + l' 7) % 2 ^ 64 = p + l' 7 := by omega
    rw [a1, Nat.mod_eq_of_lt (show l' 7 + 1 < 2 ^ 64 by omega)]
    obtain ⟨I', K, q, es⟩ := st_put I (i := p + l' 7) (x := rd m' .rp (l' 7)) (by omega)
    have iv : Is m' (rd m' .rp (l' 7)) := iu
    refine ⟨fun y hy => ?_, by omega, I', fun i hi => ?_⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact e y hy
    · rw [es _ (by omega)]
      by_cases he : p + i = p + l' 7
      · rw [ite_eq_left he, Nat.mod_eq_of_lt (by have := I.is_lt iv; omega)]; exact K.is iv
      · rw [ite_eq_right he]; exact K.is (hs i (by omega))
  rintro m₁ l₂ ⟨e, h7, I₁, hs⟩ hge
  evloc [e 4 (by decide), e4] at hge
  have hs : ∀ j < c, Is m₁ (rd m₁ .st (p + j)) := fun j hj => hs j (by omega)
  refine wp_seq (wp_store (wp_seq ?_))
  evloc [e 4 (by decide), e4, e 6 (by decide), e6]
  rw [Nat.mod_eq_of_lt (show p + c < 2 ^ 64 by omega)]
  obtain ⟨I₂, K₂, v₂, s₂⟩ := vsp_put I₁ (x := p + c) (by omega)
  generalize wr m₁ .gl 3 (p + c) = m₂ at *
  have hi : ∀ j < c, Is m₂ (rd m₂ .st (p + j)) := fun j hj => by rw [s₂]; exact K₂.is (hs j hj)
  clear hge h7 I₁ K₂ s₂
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ : l₂ 0 = l 0 ∧ l₂ 1 = l 1 ∧ l₂ 2 = l 2 ∧ l₂ 3 = l 3 ∧ l₂ 4 = c ∧ l₂ 5 = l 0 / 2 ^ 28 ∧
    l₂ 6 = p := ⟨(e 0 (by decide)).trans e0, (e 1 (by decide)).trans e1, (e 2 (by decide)).trans e2, (e 3 (by decide)).trans e3,
      (e 4 (by decide)).trans e4, (e 5 (by decide)).trans e5, (e 6 (by decide)).trans e6⟩
  clear e e0 e1 e2 e3 e4 e5 e6 e7
  refine wp_mono (Q' := fun m' l' => (∃ G', Inv m' G' C.B) ∧ l' 6 = p) ?_ fun m' l' ⟨⟨G', I⟩, e⟩ =>
    wp_store (by evloc [e]; exact ⟨G', (vsp_put I (x := p) (by omega)).1⟩)
  have fin : ∀ {m' : Mem} {G'} {r : Nat} {l' : Loc}, Inv m' G' C.B → l' 6 = p → (∃ G', Inv m' G' C.B) ∧ set l' 0 r 6 = p :=
    fun I e => ⟨⟨_, I⟩, by simp only [set]; exact e⟩
  refine wp_ite (fun k6 => wp_seq ?_) fun k6 => wp_ite (fun k8 => wp_seq (wp_need fun h1 => ?_)) fun k8 => wp_ite (fun k2 => ?_) fun k2 => wp_seq ?_
  · refine within_ok I₂ (H.get I₂.tabs).used fun tt l₃ ht hr e => wp_seq (wp_need fun h2 => ?_)
    evloc [e 2 (by decide), g2] at h2
    refine call_to (vs := ([l 1, l 2, p, c, border])) (by evloc [e 1 (by decide), e 2 (by decide), e 6 (by decide), e 4 (by decide), g1, g2, g4, g6])
      (fun j _ => plug j m₂ G (l 1) tt (l 2) p c border I₂ (g1 ▸ ht) ((levs I₂).isSome h2) b2 (g4 ▸ hr) (by omega) hi border_ok.2) ?_
    rintro m' r ⟨G', S', -⟩
    exact fin S'.inv ((e 6 (by decide)).trans g6)
  · evloc [madeE, g1, g2, g3] at h1
    refine call_to (vs := ([l 1, l 2, p, c])) (by evloc [g1, g2, g4, g6]) (fun j _ => (pt j).inside.mkcapp m₂ G (l 1) (l 2) p c _ _ I₂
      (by rw [(levs I₂).con]; exact Levels.cons_some.mpr ⟨made h1.2, name I₂ (Nat.not_lt.mp h1.1), rfl⟩) b1 b2 (by omega) (.inl (by omega))
      fun j hj => .inl (hi j hj)) ?_
    rintro m' r ⟨G', S', -⟩
    exact fin (S' 0).inv g6
  · refine call_to (vs := ([litH, l 1, 0, 0, 0])) (by evloc [g1]) (fun j _ => by
      have := mksmall (B := C.B) (X := P) (n := j) (m := m₂) (G := G) (k := l 1) (by rw [own]; exact (pt j).inside.intern) I₂ b1
      rwa [own] at this) ?_
    rintro m' r ⟨G', S', -⟩
    exact fin (S' 0).inv g6
  evloc [g5] at k6 k8 k2
  let W : Prop := l 0 / 2 ^ 28 = 1 ∧ l 1 < Levels.count m₂ ∨ l 0 / 2 ^ 28 = 10 ∧ c = 1 ∧ l 1 ≤ rd m₂ .gl 144 ∧ bnd m₂ (rd m₂ .st p) ≤ l 0 % 2 ^ 16 ∨
    (l 0 / 2 ^ 28 = 5 ∧ l 2 < l 0 % 2 ^ 16 ∨ l 0 / 2 ^ 28 = 9 ∨ l 0 / 2 ^ 28 = 11) ∧ Is m₂ (l 1) ∧ bnd m₂ (l 1) ≤ l 0 % 2 ^ 16
  refine wp_mono (Q' := fun m' l' => m' = m₂ ∧ l' = l₂ ∧ W) ?_ ?_
  · refine wp_ite (fun k1 => wp_need fun h1 => ?_) fun _ => wp_ite (fun k1 => wp_need fun h1 => ?_) fun _ => wp_need fun h1 => ?_
    · evloc [g5, g1] at k1 h1; exact ⟨rfl, rfl, .inl ⟨k1, h1⟩⟩
    · evloc [g5, g1, g4, g0, g6, bndOf] at k1 h1; exact ⟨rfl, rfl, .inr (.inl ⟨k1, h1.1, Nat.not_lt.mp h1.2.1, Nat.not_lt.mp h1.2.2⟩)⟩
    · evloc [g5, g1, g2, g0, inUse, bndOf] at h1; exact ⟨rfl, rfl, .inr (.inr ⟨h1.1, h1.2.1, Nat.not_lt.mp h1.2.2⟩)⟩
  rintro m₂ l₂ ⟨rfl, rfl, hW⟩
  refine call_to (vs := ([l 0, l 1, l 2, p, c])) (by evloc [g0, g1, g2, g4, g6]) (fun j _ => (pt j).inside.intern m₂ G (l 0) (l 1) (l 2) p c I₂
    (by omega) b0 hc b1 b2 (by omega) hi fun m' v K e1 e2 e3 e4 e5 e6 => ?_) ?_
  · rcases hW with ⟨k, h1⟩ | ⟨k, rfl, h1, h2⟩ | ⟨k, h1, h2⟩
    · refine .leaf (by omega) (by omega) (t := .sort ((Levels.lev m₂ (l 1)).raw pn)) ?_ fun _ h => h
      rw [e1, k, e3, (levs I₂).sort, Levels.sorts, ite_eq_left h1]
    · have e6 := e6 0 (by decide)
      rw [arg, ite_eq_left e2, Nat.add_zero] at e6
      have i0 := hi 0 (by decide)
      rw [Nat.add_zero] at i0
      exact .proj (e1.trans k) (by rw [e3]; exact name I₂ h1) (by rw [e6]; exact K.is i0) (by rw [e6, K.bnd i0]; omega)
    · have i1 : Is m' (rd m' .va v) := e3 ▸ K.is h1
      have b1 : bnd m' (rd m' .va v) ≤ bnd m' v := by rw [e3, K.bnd h1]; omega
      rcases k with ⟨k, h3⟩ | k | k
      · exact .var (e1.trans k) i1 b1 (by omega)
      · exact .happ (e1.trans k) i1 b1
      · exact .lamTy (e1.trans k) i1 b1
  · rintro m' r ⟨G', S', -⟩
    exact fin (S' 0).inv g6

end Soulgem.R
