module

public import Soulgem.Checker.Recursors.FormOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m m' : Mem} {G G' : Ghost}

structure SameRows (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop where
  rr : rr m' = rr m
  ru : ru m' = ru m
  name : G'.name = G.name
  term : G'.term = G.term

variable (h : SameRows m G m' G')
include h

theorem SameRows.closes : Closes G' Φ = Closes G Φ := by unfold Closes; rw [h.term]

theorem SameRows.inst {c t us f} : Inst G' Φ c t us f ↔ Inst G Φ c t us f :=
  ⟨fun ⟨a, b⟩ => ⟨a, h.term ▸ b⟩, fun ⟨a, b⟩ => ⟨a, h.term.symm ▸ b⟩⟩

theorem SameRows.right {c x us before fs f} : Right m' G' Φ c x us before fs f ↔ Right m G Φ c x us before fs f := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rw [h.ru] at *
    · exact .term a (h.inst.mp b)
    · exact .arg a b
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact .term (by rwa [h.ru]) (by rw [h.ru]; exact h.inst.mpr b)
    · exact .arg a (by rwa [h.ru])

theorem SameRows.places {a before mid} : Places m' a before mid ↔ Places m a before mid := by unfold Places; rw [h.rr]

theorem SameRows.defs (D : ∀ c ∈ [Col.ck, .ci], ∀ i, rd m' c i = rd m c i) (V : ∀ a c, G.name a = some c → rd m .ck (rd m .ci a) = 4 →
    rd m' .cp (rd m .ci a) = rd m .cp (rd m .ci a)) (R : RedRows m G B)
    (hf : ∀ v, 1 < v → Is m' v → FormOk B m' G' v) : RedRows m' G' B where
  rules x c hn h0 := by
    rw [h.name, h.ru] at hn; rw [h.rr, h.ru] at h0
    obtain ⟨a, b, r⟩ := R.rules x c hn h0
    refine ⟨by rwa [h.rr, h.ru], by rwa [h.rr, h.ru, h.closes], fun k hk ls lk before mid pf fs r' P cl len all hr => ?_⟩
    rw [h.name, h.ru] at hk; rw [h.places, h.ru] at P; rw [h.ru] at len; rw [h.rr, h.ru] at all
    exact r k hk ls lk before mid pf fs r' P cl len all (h.right.mp hr)
  etas a c hn h0 h1 hx := by
    rw [h.name] at hn; rw [h.rr] at h0 h1 hx ⊢; rw [h.ru] at hx
    obtain ⟨S, h2, h3⟩ := R.etas a c hn h0 h1 hx
    refine ⟨S, by rwa [h.name, h.rr], fun ls before mid e r P he hr => h3 ls before mid e r (h.places.mp P) he ?_⟩
    rw [h.ru] at hr; exact h.right.mp hr
  ks a c hn h0 h1 hx := by
    rw [h.name] at hn; rw [h.rr] at h0 h1 hx ⊢; rw [h.ru] at hx
    obtain ⟨ps, A, D, k, kps, kA, S, U, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := R.ks a c hn h0 h1 hx
    refine ⟨ps, A, D, k, kps, kA, S, U, e1, by rwa [h.term, h.rr], by rwa [h.rr], by rwa [h.name, h.ru], e5, by rwa [h.name, h.ru],
      by rwa [h.term, h.ru], by rwa [h.ru], fun w ls before mid e f P he hg hr => ?_⟩
    rw [h.ru]
    exact e9 w ls before mid e f (h.places.mp P) he hg (h.right.mp hr)
  sizes a S hn h0 h1 h2 := by
    rw [h.name] at hn; rw [h.rr] at h0 h1 h2 ⊢; exact R.sizes a S hn h0 h1 h2
  structs a S hn h0 h1 := by
    rw [h.name] at hn; rw [h.rr] at h0 h1
    have := R.structs a S hn h0 h1
    unfold StructOk at *; rwa [h.name, h.rr]
  defs a c hn h0 h1 := by
    rw [h.name] at hn; rw [D .ck (by simp), D .ci (by simp)] at h0; rw [D .ci (by simp), V a c hn h0] at h1
    obtain ⟨h2, h3⟩ := R.defs a c hn h0 h1
    refine ⟨by rwa [D .ci (by simp), V a c hn h0, h.closes], fun us r hr => h3 us r ?_⟩
    rw [D .ci (by simp), V a c hn h0] at hr; exact h.inst.mp hr
  forms := hf

theorem SameRows.rows (D : ∀ c ∈ [Col.ck, .cp, .ci], ∀ i, rd m' c i = rd m c i) (R : RedRows m G B)
    (hf : ∀ v, 1 < v → Is m' v → FormOk B m' G' v) : RedRows m' G' B :=
  h.defs (fun c hc => D c (by simp at hc ⊢; grind)) (fun _ _ _ _ => D .cp (by simp) _) R hf

omit h

@[reducible] def reds (B : Judge Φ) [B.Lawful] : Tabs B where
  holds m G := RedRows m G B
  keep C _ K _ s q _ R := by
    refine SameRows.rows ⟨funext₂ fun a i => rr_grow K a i, funext₂ fun a i => ru_grow K a i, s.1, K.ghost.term⟩
      (fun c hc => K.fixed c (by revert hc; cases c <;> decide)) R fun v h1 hv c hc h0 => ?_
    rcases q.2.2 c (by rcases hc with rfl | rfl <;> simp) v hv with ⟨hv', e2⟩ | e2
    · rw [e2] at h0 ⊢
      exact (R.forms v h1 hv' c hc h0).fwd K C.vals fun _ _ h => h.back K C.vals hv'
    · exact absurd e2 h0
  drop {m m' G G'} _ _ D R := by
    have e : ∀ c, c ≠ .sl → c ≠ .gl → ∀ i, rd m' c i = rd m c i := D.same
    refine SameRows.rows ⟨funext₂ fun a i => ?_, funext₂ fun a i => ?_, by rw [D.ghost]; rfl, by rw [D.ghost]; rfl⟩
      (fun c hc => e c (by rintro rfl; simp at hc) (by rintro rfl; simp at hc)) R fun v h1 hv => ?_
    · rw [rr, rr, e .rr (by decide) (by decide), e .ci (by decide) (by decide)]
    · exact e .ru (by decide) (by decide) _
    · have := hv.2; rw [D.two] at this; omega

theorem forms_reds : @Forms Φ B _ (reds B) :=
  @Forms.mk Φ B _ (reds B) id fun {m G c v r} hc hI o (R : RedRows m G B) => by
    have q : ∀ d, d ≠ c → ∀ i, rd (wr m c v r) d i = rd m d i := fun d h i => rd_wr_col h ..
    have ne : ∀ d, d ≠ .m2 → d ≠ .m3 → d ≠ c := fun d h h' e => hc.elim (fun x => h (e.trans x)) fun x => h' (e.trans x)
    have z : ∀ d, d ≠ .m2 → d ≠ .m3 → ∀ i, rd (wr m c v r) d i = rd m d i := fun d h h' => q d (ne d h h')
    refine SameRows.rows (m := m) (G := G) ⟨funext₂ fun a i => ?_, funext₂ fun a i => z _ (by decide) (by decide) _, rfl, rfl⟩
      (fun d hd => z d (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)) R fun u h2 hu d hd h0 => ?_
    · rw [rr, rr, z .rr (by decide) (by decide), z .ci (by decide) (by decide)]
    have K : Grow m G (wr m c v r) G := ⟨.refl G, Nat.le_of_eq (z _ (by decide) (by decide) 0).symm,
      Nat.le_of_eq (z _ (by decide) (by decide) 1).symm, fun _ d hd => z d (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) _,
      fun _ => z _ (by decide) (by decide) _, fun d hd => z d (by rintro rfl; simp at hd) (by rintro rfl; simp at hd),
      fun _ => z _ (by decide) (by decide) _⟩
    have hu' : Is m u := ⟨hu.1, by have := hu.2; rwa [R.nv, z _ (by decide) (by decide)] at this⟩
    let _ := reds B
    have u31 := hI.is_lt hu'
    by_cases e : d = c ∧ u % 2 ^ 32 = v % 2 ^ 32
    · obtain ⟨rfl, e⟩ := e
      have e1 : rd (wr m d v r) d u = r % d.size := by rw [rd_wr, ite_eq_left ⟨rfl, e⟩]
      have r0 : r ≠ 0 := by rintro rfl; rw [e1, Nat.zero_mod] at h0; exact h0 rfl
      obtain ⟨h1, hv, o⟩ := o r0
      obtain rfl : u = v := by have := hI.is_lt hv; omega
      rw [e1, Nat.mod_eq_of_lt (Nat.lt_trans (hI.is_lt o.1) (by rcases hc with rfl | rfl <;> decide))]
      exact o.fwd K hI.vals fun _ _ h => h.back K hI.vals hv
    · have e2 : rd (wr m c v r) d u = rd m d u := by
        by_cases h : d = c
        · subst h; rw [rd_wr, ite_eq_right]; exact e
        · exact q d h u
      rw [e2] at h0 ⊢
      exact (R.forms u h2 hu' d hd h0).fwd K hI.vals fun _ _ h => h.back K hI.vals hu'

end Soulgem.R
