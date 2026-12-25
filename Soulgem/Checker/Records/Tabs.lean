module

public import Soulgem.Checker.Records.RecOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {nm : Nat → Name} {C : Fixed Φ} {m m' : Mem} {G : Ghost}

def Bears (C : Fixed Φ) (T : Tabs C.B) : Prop := ∀ {m G m'}, Core m G C.B → T.holds m G → Edit C.B m G m' → T.holds m' G

def BearsInfer (B : Blocks Φ) (T : Tabs B) : Prop := ∀ {m G m'}, Core m G B → Grow m G m' G → Pairs m m' →
  T.holds m G → (∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i) →
  (∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) → T.holds m' G

theorem Bears.and {S T : Tabs C.B} (h : Bears C S) (k : Bears C T) : Bears C (S.and T) :=
  fun c ⟨a, b⟩ e => ⟨h c a e, k c b e⟩

theorem BearsInfer.and {B : Blocks Φ} {S T : Tabs B} (h : BearsInfer B S) (k : BearsInfer B T) : BearsInfer B (S.and T) :=
  fun c K p ⟨a, b⟩ x y => ⟨h c K p a x y, k c K p b x y⟩

section
variable [Stat C.B] {n I r t k : Nat} {E τ : Nat → Nat} {tt : Tree} {P : Named C.B → Tree → Prop}

theorem Jd.edit [Tabs C.B] (e : Edit C.B m G m') (c : Core m G C.B) (he : ∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i))
    {P' : Named C.B → Tree → Prop} (h : Jd m G C.B n E τ I tt P) (hP : ∀ W s, P W s → P' W s) :
    Jd m' G C.B n E τ I tt P' := fun o ps us hi W ρ x hs =>
  hP _ _ (h (e.back c o) _ _ hi W ρ ⟨x.closed, fun i hi =>
    (x.entry i hi).back (e.core c).2 c.vals (he i hi).1 (he i hi).2⟩ hs)

theorem RowOk.edit [Tabs C.B] (e : Edit C.B m G m') (c : Core m G C.B)
    (hn : ∀ I t, Stat.seen C.B m G I t → Stat.seen C.B m' G I t) (h : RowOk m G C.B t k r) : RowOk m' G C.B t k r := by
  have K := (e.core c).2
  obtain ⟨h, x⟩ := h
  refine ⟨?_, fun u tt n E τ E₀ I hu ht hr hk => ?_⟩
  swap
  · obtain ⟨a1, a2, a3, a4⟩ := x u tt n E τ E₀ I hu ht hr hk
    exact ⟨K.is a1, fun i h => (a2 i h).imp K.is K.is, hn _ _ a3, fun N hN => (a4 N hN).edit e c a2 fun _ _ => .fwd K c.vals a1⟩
  intro tt E I ht hk
  obtain ⟨h1, h0, h2⟩ := h tt E I ht hk
  refine ⟨K.is h1, hn _ _ h0, ?_⟩
  simp only [from_, K.fixed .mk (by simp), K.fixed .nd (by simp)] at h2 ⊢
  split at h2
  · next h0 =>
    rw [ite_eq_left h0]
    exact ⟨h2.1, fun N => (h2.2 N).edit e c (fun i hi => absurd hi (h2.1 i)) fun _ _ => .fwd K c.vals h1⟩
  · next h0 =>
    rw [ite_eq_right h0]
    exact h2.map (fun _ => K.is) fun _ _ _ h3 h4 => h4.edit e c h3 fun _ _ => .fwd K c.vals h1

end

theorem rows_bears : Bears C (@rows Φ C.B (seenStat C)) := by
  let _ := seenStat C
  let _ : Tabs C.B := rows C.B
  intro m G m' c (h : Rows m G C.B) e
  have q : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv, .m4], ∀ i, rd m' c i = rd m c i :=
    fun c hc => e.col c (by rintro rfl; simp at hc) (by rintro rfl; simp at hc)
  have K := (e.core c).2
  have s : ser m' = ser m := e.gl 2 (by decide) (by decide) (by decide)
  have old : ∀ {t k r}, RowOk m G C.B t k r → RowOk m' G C.B t k r := fun h =>
    h.edit e c fun _ _ (h : Seen C _ _ _ _) => h.mono id e.limit e.soiled
  exact {
    term := fun t tt ht => by
      obtain ⟨h1, h2⟩ := h.term t tt ht
      exact ⟨h1, h2.same rfl fun c hc => q c (by simp at hc ⊢; tauto)⟩
    sorts := h.sorts
    kept := fun i => by
      rw [q .gk (by simp), q .gt (by simp), q .gv (by simp), s]
      exact ⟨(h.kept i).1, old (h.kept i).2⟩
    blank := (q .m4 (by simp) 1).trans h.blank
    types := fun v iv h0 => by
      have iv' : Is m v := ⟨iv.1, Nat.lt_of_lt_of_eq iv.2 (e.gl 0 (by decide) (by decide) (by decide))⟩
      rw [q .m4 (by simp)] at h0 ⊢
      obtain ⟨a, b⟩ := h.types v iv' h0
      exact ⟨K.is a, b.fwd K c.vals iv' a⟩ }

theorem recs_bearsInfer : BearsInfer C.B (recs nm C) := fun c K p h a b => recs_put h c p K a b

theorem marks_bearsInfer : BearsInfer C.B (marks C) := fun _ _ _ h a _ r c hr hm =>
  h r c hr (by rwa [a .cm (by decide) (by decide)] at hm)

@[reducible] def withRecs (nm : Nat → Name) (C : Fixed Φ) (T : Tabs C.B) : Tabs C.B :=
  (recs nm C).and ((@rows Φ C.B (seenStat C)).and T)

variable {T : Tabs C.B}

theorem host_all (hT : Bears C T) (h0 : ∀ {m G b t}, T.holds m G → G.leaf 1 0 b = some t → t = .sort .zero) : @RecHost Φ nm C ((marks C).and (withRecs nm C T)) :=
  @RecHost.mk Φ nm C ((marks C).and (withRecs nm C T)) (fun h => h.2.1) (fun h => h0 h.2.2.2) fun c h e r hm =>
    ⟨fun s x hs hx => (hm s x hs hx).elim (h.1 s x hs) id, r, rows_bears.and hT c h.2.2 e⟩

theorem hosts_all (hT : BearsInfer C.B T) :
    @Hosts Φ C.B (seenStat C) ((marks C).and (withRecs nm C T)) :=
  @Hosts.mk Φ C.B (seenStat C) ((marks C).and (withRecs nm C T)) (fun h => h.2.2.1) fun c K p h r a b =>
    ⟨marks_bearsInfer c K p h.1 a b, recs_bearsInfer c K p h.2.1 a b, r, hT c K p h.2.2.2 a b⟩

end Soulgem.R
