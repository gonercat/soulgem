module

public import Soulgem.Checker.Numbers.Num
public import Soulgem.Checker.Evaluate.EvalOk

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

theorem red_sort {l₁ l₂ : RawLevel} (h : LevelEq l₁ l₂) (w : World B) : w.Red (.sort l₁) (.sort l₂) :=
  have h' : Red B (.sort l₁) (.sort l₂) := .of_eq (.of_sub subset_rfl subset_rfl) (eq_sort h) fun w _ ⟨a, A, e, hA⟩ =>
    ⟨a, A, by simpa only [World.tr, go, interp, h w.lv] using e, hA⟩
  h'.at w

theorem World.Good.proj {w : World B} {S : Name} {i : Nat} {s : Tree} (h : w.Good (.proj S i s)) : w.Good s := by
  have s1 : Supp B (.proj S i s) s := .of_sub Set.subset_union_right subset_rfl
  obtain ⟨e, T, he, hT⟩ := h.2
  simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
  obtain ⟨-, a, e1, rfl⟩ := he
  obtain ⟨A, ha⟩ := proj_major w.builds.envWF hT
  exact ⟨s1.sat h.1, a, A, e1, ha⟩

namespace R

section
variable (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat)

def LinstSpec : Prop := ∀ m G t l I ps ls, Inv m G B → G.term t = some (.sort l) → G.inst I = some (ps, ls) →
  Runs P n .linst [idxOf (rd m .nd t), I] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    ∃ v, G'.leaf 1 r 0 = some (.sort v) ∧ LevelEq (l.subst ps ls) v

def LitnumSpec : Prop := ∀ m G p k, Inv m G B →
  Runs P n .litnum [p, k] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
    IsNum m' G' r (digits (fun i => rd m .ld (p + i)) k)

end

def Structs (B : Blocks Φ) [Tabs B] : Prop := ∀ m G a S k us as i, Inv m G B → G.name a = some S →
  rd m .rr (rd m .ci a * 4) = 0 → rd m .rr (rd m .ci a * 4 + 1) ≠ 0 → G.name (rd m .rr (rd m .ci a * 4 + 1) - 1) = some k → (∀ t ∈ as, t.Closed) →
  ∀ h : rd m .rr (rd m .ci a * 4 + 2) + i < as.length, ∀ w : World B,
    w.Good (.proj S i ((Tree.const k us).apps as)) →
    w.Red (.proj S i ((Tree.const k us).apps as)) as[rd m .rr (rd m .ci a * 4 + 2) + i]

def otherP : Stmt :=
  4 ≔ L .nd &0 ;; 5 ≔ .shr 58 &4 ;; 6 ≔ idxE &4 ;; 7 ≔ listE &4 ;;
  .ite (&5 ≐ #49) (.call 6 .linst [&6, &2] ;; .call 0 .intern [#(2 ^ 28), &6, #0, #0, #0])
  (.ite (&5 ≐ #52) proj
  (.ite (&5 ≐ #53 ⋏ .not (&7 ≐ #0)) (.call 0 .litnum [&6, &7])
    (need (#52 ≺ &5) ;; .call 0 .intern [.shl 28 (&5 ⊟ #51), &6, &7, #0, #0])))
where
  proj : Stmt :=
    14 ≔ .mul &6 #3 ;;
    .ite (&0 ≺ #(2 ^ 30)) (6 ≔ L .jt &14 ;; 7 ≔ L .jt (&14 ⊞ #1) ;; 13 ≔ L .jt (&14 ⊞ #2))
      (6 ≔ L .jw &14 ;; 7 ≔ L .jw (&14 ⊞ #1) ;; 13 ≔ L .jw (&14 ⊞ #2)) ;;
    .call 8 .eval [&13, &1, &2, &3] ;;
    .ite (&8 ≐ #1) (0 ≔ #1) (
    9 ≔ .mul (L .ci &6) #4 ;; 11 ≔ .low 12 (.shr 16 (L .vh &8)) ;; 10 ≔ L .rr (&9 ⊞ #2) ⊞ &7 ;; 12 ≔ L .vc &8 ;;
    .ite (.shr 28 (L .vh &8) ≐ #8 ⋏ L .rr &9 ≐ #0 ⋏ L .rr (&9 ⊞ #1) ≐ L .va &8 ⊞ #1 ⋏ &10 ≺ &11)
      (ifArg &11 &12 &10 0)
      (.store .st (C 3) &8 ;;
        .call 0 .intern [#(10 * 2 ^ 28 + 2 ^ 16) ⊞ .low 16 (L .vh &8), &6, &7, C 3, #1]))

variable [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost} {S : Named B → Tree → Prop} {t r v : Nat}

theorem leaf_ok (hi : InternSpec B (prog X) n) (hI : Inv m G B) {c a b : Nat} {tt : Tree} (hc : 0 < c) (hc' : c < 5)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hl : G.leaf c a b = some tt) (ht : tt.Closed) :
    Runs (prog X) n .intern [c * 2 ^ 28, a, b, 0, 0] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ Is m' r ∧
      ∀ w : Named B, Fill m' G' w r tt := by
  refine wp_mono (hi m G _ a b 0 0 hI (by omega) (by omega) (by omega) ha hb (by omega) (fun j hj => absurd hj (Nat.not_lt_zero j))
    fun m₂ v K e1 e2 e3 e4 _ _ => ?_) ?_
  · have e1 : kind m₂ v = c := by omega
    exact .leaf (by omega) (by omega) (t := tt) (by rw [e1, e3, e4]; exact hl) ht
  · rintro m₂ l₂ ⟨G₂, S₂, h4, h5, -, h6, h7, -⟩
    have h5 : kind m₂ (l₂ 0) = c := by omega
    exact ⟨G₂, S₂, h4, fun w => .leaf (by omega) (by omega) (by rw [h5, h6, h7]; exact (S₂ 0).grow.ghost.leaf hl) ht⟩

theorem Ok.lit {l : Literal} {E : Nat → Nat} {I : Nat} (h : Is m r) (hf : ∀ w : Named B, Fill m G w r (.lit l)) :
    Ok (B := B) m G (Cl m G (.lit l) E I) r :=
  ⟨h, fun w _ ⟨_, _, _, _, _, _, hs⟩ _ => ⟨.lit l, hf w, by rw [hs]; exact .refl _⟩⟩

theorem Ok.proj {Sn : Name} {i : Nat} {e : Tree} {E : Nat → Nat} {I : Nat} (h : Ok (B := B) m G (Cl m G e E I) v)
    (h' : ∀ (w : Named B) u, Fill m G w v u → w.Good (.proj Sn i u) → ∃ y, Fill m G w r y ∧ w.Red (.proj Sn i u) y) (hr : Is m r) :
    Ok (B := B) m G (Cl m G (.proj Sn i e) E I) r := by
  refine ⟨hr, fun w s ⟨ps, us, ρ, h1, h2, h3, hs⟩ hg => ?_⟩
  have hs : s = .proj Sn i ((e.instL ps us).close ρ 0) := hs
  subst hs
  obtain ⟨u, hu, e1⟩ := h.2 w _ ⟨ps, us, ρ, h1, h2, h3, rfl⟩ hg.proj
  obtain ⟨y, hy, e2⟩ := h' w u hu (e1.proj.good hg)
  exact ⟨y, hy, e1.proj.trans e2⟩

theorem other_ok (hX : X .other = otherP) (hl : ∀ j < n, LinstSpec B (prog X) j) (hd : ∀ j < n, LitnumSpec B (prog X) j)
    (hi : ∀ j < n, InternSpec B (prog X) j) (he : ∀ j < n, EvalSpec B (prog X) j .eval) (hR : Structs B) :
    EvalSpec B (prog X) n .other := by
  intro m G t tt F I sp E hI ht f hF hsp hI32
  show wp (prog X) _ n (X .other) _ _ _
  rw [hX]
  have T := hI.terms t tt ht
  have hw : rd m .nd t < 2 ^ 64 := rd_lt m .nd t
  have hid : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have hls : rd m .nd t % 2 ^ 27 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have N := T.node
  obtain ⟨⟨ps, ls⟩, hin⟩ := Option.isSome_iff_exists.mp (f.inst hI)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
  refine (?_ : ∀ l' : Loc, l' 0 = t ∧ l' 1 = F ∧ l' 2 = I ∧ l' 3 = sp ∧ l' 5 = rd m .nd t / 2 ^ 58 ∧
    l' 6 = idxOf (rd m .nd t) ∧ l' 7 = rd m .nd t % 2 ^ 27 → wp (prog X) (fun _ => True) n _ _ m l') _ ?_
  swap
  · simp [Exp.eval, set, args, idxOf, idxE, listE]
  rintro l ⟨l0, l1, l2, l3, l5, l6, l7⟩
  refine wp_ite (fun h => ?_) fun h1 => wp_ite (fun h => ?_) fun h2 => wp_ite (fun h => ?_) fun h3 => wp_seq (wp_need fun h4 => ?_)
  all_goals try evloc [l5, l7] at h
  all_goals try evloc [l5, l7] at h1
  all_goals try evloc [l5, l7] at h2
  all_goals try evloc [l5, l7] at h3
  all_goals try evloc [l5, l7] at h4
  · cases N with
    | @sort lv _ =>
      refine wp_seq (call_eq (fun j hj => hl j hj m G t lv I ps ls hI ht hin)
        (by evloc [l6, l2]) ?_)
      rintro m₁ r ⟨G₁, S₁, hr, v, hv, hle⟩
      refine call_eq (fun j hj => leaf_ok (c := 1) (hi j hj) (S₁ 0).inv (by decide) (by decide) hr (by decide) hv fun _ h => h)
        (by simp [Exp.eval, set]) ?_
      rintro m₂ r₂ ⟨G₂, S₂, is, hf⟩
      refine ⟨G₂, (S₁ F).trans (S₂ F) (Nat.le_refl _), .of_eq fun i => (cx_all S₂ i).trans (cx_all S₁ i), is,
        fun w s ⟨ps', us', ρ, e1, _, _, hs⟩ _ => ⟨.sort v, hf w, ?_⟩⟩
      cases ((S₁ 0).grow.trans (S₂ 0).grow).ghost.inst hin |>.symm.trans e1
      rw [hs]; exact red_sort hle w.toWorld
    | _ => omega
  · cases N with
    | @proj Sn i e _ hS hx hs =>
      have hS32 : pcell m t 0 < 2 ^ 32 := by unfold pcell; split <;> exact rd_lt _ _ _
      have hi32 : i < 2 ^ 32 := by rw [← hx]; unfold pcell; split <;> exact rd_lt _ _ _
      refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₁ l' => m = m₁ ∧ (∀ y < 4, l' y = l y) ∧ l' 6 = pcell m t 0 ∧ l' 7 = i ∧
        l' 13 = pcell m t 2) ?_ ?_)))
      · refine wp_ite (fun h => ?_) (fun h => ?_) <;> refine wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))
        all_goals
          evloc [l0, l6] at h ⊢
          rw [Nat.mod_eq_of_lt (by omega : idxOf (rd m .nd t) * 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idxOf (rd m .nd t) * 3 + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idxOf (rd m .nd t) * 3 + 2 < 2 ^ 64), ← hx]
          refine ⟨trivial, fun y hy => ?_, ?_, ?_, ?_⟩
          · simp only [show y ≠ 14 ∧ y ≠ 6 ∧ y ≠ 7 ∧ y ≠ 13 by omega, ite_false]
          all_goals simp only [pcell, h, ite_true, ite_false, Nat.add_zero]
      rintro _ l₁ ⟨rfl, k₁, l6, l7, l13⟩
      refine wp_seq (call_eq (fun j hj => he j hj m G _ e F I sp E hI hs (f.mono fun i h => h) hF hsp hI32)
        (by evloc [l13, k₁ 1 (by decide), k₁ 2 (by decide), k₁ 3 (by decide), l1, l2, l3]) ?_)
      rintro m₁ v ⟨G₁, S₁, kp, h⟩
      have V := S₁.inv.vals v h.1
      have hv31 := S₁.inv.is_lt h.1
      refine wp_ite (fun hb => wp_set ?_) fun hb => ?_
      · obtain rfl : v = 1 := hb
        refine ⟨G₁, S₁, kp, h.proj (fun w u hu hg => ?_) h.1⟩
        have k1 := S₁.inv.blank.2.1
        cases hu with
        | blank _ hp hc => exact ⟨_, .blank k1 (hp.proj hg.2) hc, .refl _⟩
        | _ => omega
      have hS₁ := S₁.grow.ghost.name hS
      refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
      refine (?_ : ∀ l' : Loc, l' 6 = pcell m t 0 ∧ l' 7 = i ∧ l' 8 = v ∧ l' 9 = rd m₁ .ci (pcell m t 0) * 4 ∧ l' 11 = cnt m₁ v ∧
        l' 10 = rd m₁ .rr (rd m₁ .ci (pcell m t 0) * 4 + 2) + i ∧ l' 12 = rd m₁ .vc v →
          wp (prog X) (fun _ => True) n _ _ m₁ l') _ ?_
      swap
      · have b1 := rd_lt m₁ .ci (pcell m t 0)
        have b2 := rd_lt m₁ .rr (rd m₁ .ci (pcell m t 0) * 4 + 2)
        have b1 : rd m₁ .ci (pcell m t 0) < 2 ^ 32 := b1
        have b2 : rd m₁ .rr (rd m₁ .ci (pcell m t 0) * 4 + 2) < 2 ^ 32 := b2
        evloc [l6, l7, cnt]
        rw [Nat.mod_eq_of_lt (by omega : rd m₁ .ci (pcell m t 0) * 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rd m₁ .ci (pcell m t 0) * 4 + 2 < 2 ^ 64)]
        repeat' apply And.intro
        all_goals first | trivial | rfl | exact Nat.mod_eq_of_lt (by omega)
      have b1 : rd m₁ .ci (pcell m t 0) < 2 ^ 32 := rd_lt m₁ .ci _
      rintro l₂ ⟨p6, p7, p8, p9, p11, p10, p12⟩
      refine wp_ite (fun hc => ?_) fun _ => ?_
      · evloc [p8, p9, p10, p11] at hc
        rw [Nat.mod_eq_of_lt (by omega : rd m₁ .ci (pcell m t 0) * 4 + 1 < 2 ^ 64)] at hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        have c1 : kind m₁ v = 8 := c1
        have b2 : rd m₁ .rr (rd m₁ .ci (pcell m t 0) * 4 + 2) < 2 ^ 32 := rd_lt m₁ .rr _
        have b3 : rd m₁ .vc v < 2 ^ 32 := rd_lt m₁ .vc _
        have b4 : rd m₁ .va v < 2 ^ 32 := rd_lt m₁ .va _
        rw [Nat.mod_eq_of_lt (by omega : rd m₁ .va v + 1 < 2 ^ 64)] at c3
        refine arg_eval (v := v) p11 p12 (by omega) ?_
        rw [p10]
        refine ⟨G₁, S₁, kp, h.proj (fun w u hu hg => ?_) (V.args _ c4).1⟩
        cases hu with
        | capp as _ hcon hlen ha =>
          refine ⟨_, ha _ (hlen ▸ c4), hR m₁ G₁ (pcell m t 0) Sn _ _ as i S₁.inv hS₁ c2 (by omega) (by rw [c3]; exact S₁.inv.con _ _ _ _ hcon)
            (fun a h => ?_) (hlen ▸ c4) w.toWorld hg⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
          exact (ha j hj).closed
        | _ => omega
      · have hp := S₁.inv.vsp
        have S₂ := fun F => st_step (F := F) S₁.inv (i := vsp m₁) (v := v) (Nat.le_refl _) (by omega)
        refine wp_seq (wp_store ?_)
        rw [show (C 3).eval m₁ l₂ = vsp m₁ from rfl, show (&8 : Exp).eval m₁ l₂ = v from p8]
        have new : rd (wr m₁ .st (vsp m₁) v) .st (vsp m₁) = v := by
          rw [rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans hv31 (by decide))
        generalize wr m₁ .st (vsp m₁) v = m₂ at *
        have v₂ := (S₂ 0).grow.is h.1
        have hb : bnd m₂ v < 2 ^ 16 := Nat.mod_lt _ (by decide)
        have eh : ((10 * 2 ^ 28 + 2 ^ 16) + rd m₂ .vh v % 2 ^ 16) % 2 ^ 64 = 10 * 2 ^ 28 + 2 ^ 16 + bnd m₂ v := by
          rw [show rd m₂ .vh v % 2 ^ 16 = bnd m₂ v from rfl]; omega
        refine call_of (R := fun m₃ r => ∃ G₃, (∀ F, Step m₂ G₁ B m₃ G₃ F) ∧ Is m₃ r ∧ kind m₃ r = 10 ∧
          rd m₃ .va r = pcell m t 0 ∧ rd m₃ .vb r = i ∧ rd m₃ .vc r = v) (fun j hj => ?_) ?_
        · evloc [p6, p7, p8, eh]
          rw [show rd m₂ .gl 3 = vsp m₁ from (S₂ 0).vsp]
          refine wp_mono (hi j hj m₂ G₁ _ (pcell m t 0) i (vsp m₁) 1 (S₂ 0).inv (by omega) (by omega) (by omega) hS32 hi32
            hp (fun j hj => ?_) fun m' g K a1 a2 a3 a4 a5 a6 => ?_) ?_
          · obtain rfl : j = 0 := by omega
            rw [Nat.add_zero, new]; exact v₂
          · have ec : rd m' .vc g = v := by
              have := a6 0 (by decide)
              rwa [arg, ite_eq_left a2, Nat.add_zero, new] at this
            refine .proj (S := Sn) (by omega) (by rw [a3]; exact K.ghost.name hS₁) (ec ▸ K.is v₂) ?_
            rw [ec, K.bnd v₂]; omega
          · rintro m₃ l₃ ⟨G₃, S₃, c1, c2, c3, c4, c5, c6, -⟩
            refine ⟨G₃, S₃, c1, by omega, c4, c5, ?_⟩
            have := c6 0 (by decide)
            rwa [arg, ite_eq_left c3, Nat.add_zero, new] at this
        rintro m₃ r ⟨G₃, S₃, c1, c2, c4, c5, c6⟩
        have f₁ := (f.mono (M' := e.reads) fun _ h => h).step S₁
        have S := fun F => (S₂ F).trans (S₃ F) (Nat.le_refl _)
        refine ⟨G₃, S₁.trans (S F) (Nat.le_refl _), kp.trans (.of_eq (cx_all S)), Ok.proj (h.fwd (S 0).grow S₁.inv.vals fun w s hs =>
          hs.back (S 0).grow S₁.inv.vals (f₁.inst S₁.inv) fun i h => f₁.is i h) (fun w u hu _ => ⟨_, ?_, .refl _⟩) c1⟩
        have := Fill.proj (v := r) c2 (by rw [c4]; exact (S 0).grow.ghost.name hS₁) (by rw [c6]; exact hu)
        rwa [c5] at this
    | _ => omega
  · cases N with
    | nat h9 =>
      rw [ite_eq_right h.2]
      refine call_eq (fun j hj => hd j hj m G _ _ hI) (by evloc [l6, l7]; rfl) ?_
      rintro m₁ r ⟨G₁, S₁, hr⟩
      exact ⟨G₁, S₁ F, .of_eq (cx_all S₁), .lit hr.is fun w => hr.fill⟩
    | _ => omega
  · have h4 : 52 < rd m .nd t / 2 ^ 58 := h4
    have fin : ∀ q : Literal, tt = .lit q → G.leaf (rd m .nd t / 2 ^ 58 - 51) (idxOf (rd m .nd t)) (rd m .nd t % 2 ^ 27) =
        some (.lit q) → rd m .nd t / 2 ^ 58 < 56 → wp (prog X) (fun _ => True) n (.call 0 .intern
          [.shl 28 (&5 ⊟ #51), &6, &7, #0, #0]) (fun m' l' => ∃ G', Step m G B m' G' F ∧ Kept m m' F sp ∧
            Ok (B := B) m' G' (Cl m' G' tt E I) (l' 0)) m l := by
      rintro q rfl hq h5
      have e : (rd m .nd t / 2 ^ 58 + 2 ^ 64 - 51) % 2 ^ 64 * 2 ^ 28 % 2 ^ 64 = (rd m .nd t / 2 ^ 58 - 51) * 2 ^ 28 := by omega
      refine call_eq (fun j hj => leaf_ok (hi j hj) hI (by omega) (by omega) (Nat.lt_trans hid (by decide)) hls hq fun _ h => h)
        (by evloc [l5, l6, l7, e]) ?_
      rintro m₂ r₂ ⟨G₂, S₂, is, hf⟩
      exact ⟨G₂, S₂ F, .of_eq (cx_all S₂), .lit is hf⟩
    cases N with
    | nat h9 =>
      have h0 : rd m .nd t % 2 ^ 27 = 0 := by_contra fun h0 => h3 ⟨h9, h0⟩
      rw [ite_eq_left h0]
      refine call_eq (fun j hj => mksmall (hi j hj) hI (Nat.lt_trans hid (by decide)))
        (by evloc [l5, l6, l7, h0, h9] <;> rfl) ?_
      rintro m₁ r ⟨G₁, S₁, hr⟩
      exact ⟨G₁, S₁ F, .of_eq (cx_all S₁), .lit hr.is fun w => hr.fill⟩
    | str h9 hq => exact fin _ rfl (by rw [h9]; exact hq) (by omega)
    | bytes h9 hq => exact fin _ rfl (by rw [h9]; exact hq) (by omega)
    | _ => omega

end R

end Soulgem
