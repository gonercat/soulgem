module

public import Soulgem.Checker.Infer.TypeofOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k sp i j a r v np : Nat} {m m' m₀ : Mem} {G G' G₀ : Ghost}
  {Q : Mem → Loc → Prop} {l : Loc} {W : Named B} {S c : Name} {us : List RawLevel} {ps as : List Tree} {e t D C : Tree}

section
omit [Stat B] [Tabs B]

theorem projs_length : (projs S e i).length = i := by simp [projs]

theorem projs_take (h : j ≤ i) : (ps ++ projs S e i).take (ps.length + j) = ps ++ projs S e j := by
  simp [projs, List.take_append, ← List.map_take, List.take_range, Nat.min_eq_left h, List.take_of_length_le (Nat.le_add_right ps.length j)]

theorem projs_get (h : j < i) (h' : ps.length + j < (ps ++ projs S e i).length) :
    (ps ++ projs S e i)[ps.length + j] = .proj S j e := by
  simp [projs, List.getElem_append_right]

theorem apps_iff {P : Tree → Prop} (h : ∀ f a, P (.app f a) ↔ P f ∧ P a) : P (t.apps as) ↔ P t ∧ ∀ x ∈ as, P x := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons x as ih => rw [show t.apps (x :: as) = (Tree.app t x).apps as from rfl, ih, h]; simp [and_assoc]

theorem sat_apps {w : World B} : w.Sat (t.apps as) ↔ w.Sat t ∧ ∀ x ∈ as, w.Sat x := apps_iff fun f a =>
  ⟨sat_parts (A := f) (b := a) rfl rfl, fun ⟨h, h'⟩ => ⟨fun c hc => hc.elim (h.1 c) (h'.1 c), fun y hy => hy.elim (h.2 y) (h'.2 y)⟩⟩

theorem _root_.Soulgem.World.HasType.proj_unred {w : World B} {s u : Tree} (h : w.HasType (.proj S i u) D) (g : w.Good s)
    (hr : w.Red s u) : w.HasType (.proj S i s) D := by
  obtain ⟨x, D', e1, e2, h1⟩ := h
  simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e1
  obtain ⟨e3, u', e4, rfl⟩ := e1
  obtain ⟨s1, s', A, e5, h2⟩ := g
  obtain ⟨u₁, e6, h3⟩ := hr.here s1 s' A e5 h2
  cases (show _ = _ from e4.symm.trans e6)
  simp only [World.tr] at e5
  exact ⟨_, D', by simp only [World.tr, go, e3, e5]; rfl, e2,
    (Defeq.proj_congr_defeq w.builds.envWF h1 fun h => h3.symm.retype w.builds.envWF w.ctxWF h).right⟩

theorem _root_.Soulgem.World.HasType.subj {w : World B} {s u T : Tree} (h : w.HasType s T) (g : w.Sat s) (hr : w.Red s u) :
    w.HasType u T := by
  obtain ⟨s', T', e1, e2, h1⟩ := h
  obtain ⟨u', e3, h2⟩ := hr.here g s' T' e1 h1
  exact ⟨u', T', e3, e2, h2.right⟩

structure Strct (m : Mem) (G : Ghost) (S : Name) (us : List RawLevel) (r v N : Nat) (W : Named B) (ps : List Tree) (e : Tree) : Prop where
  len : ps.length = cnt m r
  args : ∀ j (hj : j < ps.length), Fill m G W (arg m r j) ps[j]
  fill : Fill m G W v e
  good : W.Good e
  below : e.Below N
  ty : W.HasType e ((Tree.const S us).apps ps)
  sat : W.Sat ((Tree.const S us).apps ps)
  bel : ((Tree.const S us).apps ps).Below N

def ParY (m : Mem) (G : Ghost) (S c : Name) (us : List RawLevel) (r v : Nat) (N : Nat) (W : Named B) (h : Tree) (as : List Tree) : Prop :=
  h = .const c us ∧ ∃ e, Strct m G S us r v N W as e

def FldY (m : Mem) (G : Ghost) (S c : Name) (us : List RawLevel) (r v i : Nat) (N : Nat) (W : Named B) (h : Tree) (as : List Tree) : Prop :=
  h = .const c us ∧ ∃ ps e, as = ps ++ projs S e i ∧ Strct m G S us r v N W ps e

variable {N : Nat} {big : Prop}

theorem Strct.ctor (L : ProjLaw B S c np big) (h : Strct m G S us r v N W ps e) (hn : cnt m r = np) :
    W.Good ((Tree.const c us).apps ps) ∧ ((Tree.const c us).apps ps).Below N :=
  ⟨⟨sat_apps.mpr ((sat_apps.mp h.sat).imp (L.supp us).sat id), L.ctor W.toWorld us ps e (h.len.trans hn) h.good.1 h.ty⟩,
    (apps_iff fun _ _ => ⟨below_parts rfl, fun ⟨h, h'⟩ k A hk => hk.elim (h k A) (h' k A)⟩).mpr ⟨fun _ _ h => h.elim, (below_apps h.bel).2⟩⟩

theorem Strct.sat_proj (h : Strct m G S us r v N W ps e) (j : Nat) : W.Sat (.proj S j e) :=
  ⟨fun c hc => hc.elim ((sat_apps.mp h.sat).1.1 c) (h.good.1.1 c), h.good.1.2⟩

end

def FieldIn (m₀ : Mem) (G₀ : Ghost) (S c : Name) (us : List RawLevel) (r v j : Nat) (m : Mem) (G : Ghost) (D : Tree) (E₂ : Nat → Nat) (J : Nat)
    (B : Blocks Φ) : Prop :=
  ∀ N (W : Named B) ps e, Strct m₀ G₀ S us r v N W ps e → ∀ D' C', Cl m G D E₂ J W D' →
    Std N 2 W ((Tree.const c us).apps (ps ++ projs S e j)) (.pi D' C') → W.HasType (.proj S j e) D'

variable (O : Outs0 B X)
include O

theorem fault_wp (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m G B) (h : Is m (l 11)) (hs : border ≤ l 8) (hsp : l 8 ≤ 2 ^ 31) :
    wp (IP X) (fun _ => True) k (fieldOk.fault ;; .refuse) Q m l := by
  refine wp_seq (wp_when (fun _ => wp_seq (wp_seq (call_eq (fun j hj => typeof_call O (ht j hj) hI h hs hsp hs) (by evloc) ?_)))
    fun _ => wp_refuse trivial)
  exact fun _ _ _ => wp_need fun _ => wp_seq (wp_need fun _ => wp_store (wp_refuse trivial))

theorem field_wp {s g J q row : Nat} {E₂ : Nat → Nat} {ss : Tree} {big : Prop} (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m G B)
    (hs : border ≤ sp) (L : ProjLaw B S c np big) (hn : cnt m₀ r = np) (hj : j ≤ i)
    (A : Here (B := B) (FldY m₀ G₀ S c us r v i) (np + j) sp m G l s g J q E₂ ss)
    (l13 : l 13 = row) (l11 : l 11 = r) (ir : Is m r) (hrow : row < 2 ^ 40) (hbig : ∀ m' G', Grow m G m' G' → rd m' .rr (row + 3) % 2 = 1 → big)
    (hQ : ∀ m' G' s g J E₂ D C l', SI m G B m' G' border sp →
      Here (B := B) (FldY m₀ G₀ S c us r v i) (np + j) sp m' G' l' s g J 2 E₂ (.pi D C) → rd m' .nd s / 2 ^ 62 = 2 →
      FieldIn m₀ G₀ S c us r v j m' G' D E₂ J B → (∀ y, (openHere.keeps y && fieldOk.keeps y) = true → l' y = l y) → Q m' l') :
    wp (IP X) (fun _ => True) k openHere (wp (IP X) (fun _ => True) k fieldOk Q) m l := by
  have le := Nat.le_refl border
  have rs := Nat.le_refl sp
  refine wp_frame (openHere_wp O ht hI hs A fun m₁ G₁ s₁ g₁ J₁ q₁ E₁ D C l₁ S₁ A₁ n₁ e₁ => wp_frame ?_)
  refine wp_seq (wp_need fun h2 => ?_)
  evloc [A₁.l10] at h2
  subst h2
  simp only [ite_true] at A₁
  have I₁ := S₁.step.inv
  have hg := Nat.le_trans hs A₁.le
  have f₁ := A₁.frame
  have law : ∀ {m' G'} N (W : Named B) ps e, Strct m₀ G₀ S us r v N W ps e → ∀ D' C',
      Std N 2 W ((Tree.const c us).apps (ps ++ projs S e j)) (.pi D' C') → big ∨ W.HasType D' (.sort .zero) →
      Cl m' G' D E₁ J₁ W D' → W.HasType (.proj S j e) D' := fun N W ps e st D' C' h hb _ =>
    L.field W.toWorld us ps e j D' C' (st.len.trans hn) st.good.1 st.ty (by simpa only [Std, ite_true] using h.2.2) (hb.imp id .inr)
  have both : ∀ {l₂ : Loc}, (∀ x, fieldOk.keeps x = true → l₂ x = l₁ x) → ∀ y, (openHere.keeps y && fieldOk.keeps y) = true →
      l₂ y = l y := fun e₂ y hy => (e₂ y (Bool.and_eq_true_iff.mp hy).2).trans (e₁ y (Bool.and_eq_true_iff.mp hy).1)
  have l13' : l₁ 13 = row := (e₁ 13 rfl).trans l13
  have e3 : (row + 3) % 2 ^ 64 = row + 3 := by omega
  refine wp_when (fun _ => ?_) fun h => ?_
  · obtain ⟨-, NX⟩ := (O.hosts.get I₁.tabs).term s₁ _ A₁.term
    obtain ⟨D₁, C₁, e', hD, -⟩ := node_pi (I₁.terms s₁ _ A₁.term) NX n₁
    cases e'
    have fD : TyFrame m₁ G₁ g₁ D.reads E₁ J₁ := f₁.mono fun i h => .inl h
    refine wp_seq (call_eq (fun j _ => evalT_call O I₁ hD fD le j) (by
      evloc [fnE, A₁.l7, A₁.l8, A₁.l9]; rfl) ?_)
    rintro m₂ d ⟨G₂, S₂, h₂⟩
    refine wp_seq (wp_frame (sortOf_wp O ht S₂.step.inv (v := d) (by evloc) h₂.1 (by evloc; exact A₁.l8) (by decide) hg f₁.hi
      fun m₃ G₃ x l₃ S₃ i₃ k₃ h₃ l12 e₃ => ?_))
    refine wp_ite (fun h0 => wp_skip ?_) fun _ => fault_wp O ht S₃.step.inv
      (by rw [e₃ 11 rfl]; evloc; rw [e₁ 11 rfl, l11]; exact ((S₁.trans S₂ (Nat.le_refl _) A₁.le).trans S₃ (Nat.le_refl _) A₁.le).step.grow.is ir)
      (by rw [e₃ 8 rfl]; evloc; rw [A₁.l8]; exact hg) (by rw [e₃ 8 rfl]; evloc; rw [A₁.l8]; exact f₁.hi)
    evloc [l12] at h0
    have S₂₃ := S₂.trans S₃ le (Nat.le_refl _)
    have T := S₁.trans S₂₃ le A₁.le
    have A₃ : Here (B := B) (FldY m₀ G₀ S c us r v i) (np + j) sp m₃ G₃ l₃ s₁ g₁ J₁ 2 E₁ (.pi D C) := (A₁.step I₁ S₂₃).locals
      ⟨e₃ 7 rfl, e₃ 8 rfl, e₃ 9 rfl, e₃ 10 rfl⟩
    refine fun e₂ => hQ m₃ G₃ s₁ g₁ J₁ E₁ D C l₃ T A₃ ((S₂₃.step.grow.fixed .nd (by simp) s₁).symm ▸ n₁) ?_ (both e₂)
    · intro N W ps e st D' C' hD' h
      have h₄ := h₂.stepT (fD.step S₂ (Nat.le_refl _)) S₃ S₂.step.inv
      refine law N W ps e st D' C' h (.inr ?_) hD'
      obtain ⟨sP, -, h5⟩ := id h
      simp only [ite_true] at h5
      obtain ⟨_, P, -, e2, h6⟩ := h5
      obtain ⟨D₂, C₂, e4, rfl, -⟩ := World.tr_pi e2
      obtain ⟨_, h7⟩ := h6.regular
      obtain ⟨_, _, h8, -, -⟩ := h7.forallE_ty_inv
      have gD : W.Good D' := ⟨(sat_parts (A := D') (b := C') rfl rfl sP).1, _, _, e4, h8⟩
      obtain ⟨u, f5, r5⟩ := h₄.2 W D' hD' gD
      obtain ⟨M, hM⟩ := exists_below u
      obtain ⟨lv, h9, h10⟩ := h₃ W M u f5 (r5.good gD) hM
      have := O.zero S₃.step.inv (h0 ▸ h9.2)
      cases this
      exact h10.unred gD r5
  · evloc [l13', e3, Decidable.not_not] at h
    exact fun e₂ => hQ m₁ G₁ s₁ g₁ J₁ E₁ D C l₁ S₁ A₁ n₁ (fun N W ps e st D' C' hD' h' => law N W ps e st D' C' h' (.inl (hbig m₁ G₁ S₁.step.grow h)) hD')
      (both e₂)

theorem projty_ok (ht : ∀ j < k, TypeofSpec B (IP X) j) : ProjtySpec B (IP X) k := by
  intro m G a S i v T sp hI hS a32 i32 iv iT hs hsp
  have le := Nat.le_refl border
  have rs := Nat.le_refl sp
  refine wp_seq (wp_set (wp_seq (whnfS_wp O hI iT (by evloc) (by evloc) hs hsp hs fun m₁ G₁ r S₁ h1 h₁ => ?_)))
  have I₁ := S₁.step.inv
  have K₁ := S₁.step.grow
  have iv₁ := K₁.is iv
  have ir := h₁.1
  have ci32 : rd m₁ .ci a < 2 ^ 32 := rd_lt m₁ .ci a
  have ec : rd m₁ .ci a * 4 % 2 ^ 64 = rd m₁ .ci a * 4 := by omega
  have ec1 : ∀ x < 4, (rd m₁ .ci a * 4 + x) % 2 ^ 64 = rd m₁ .ci a * 4 + x := by omega
  refine wp_seq (wp_set (wp_seq (wp_must fun h8 => wp_seq (wp_ite (fun hk => wp_skip ?_) fun _ => wp_seq (wp_must fun _ => wp_refuse trivial)))))
  simp only [isKind, cntE] at h8 hk
  evloc at h8
  evloc at hk
  rw [ec, ec1 1 (by decide), ec1 2 (by decide)] at hk
  obtain ⟨k8, ka⟩ := h8
  obtain ⟨r0, r1, hn⟩ := hk
  have k8 : kind m₁ r = 8 := k8
  have hn : cnt m₁ r = rd m₁ .rr (rd m₁ .ci a * 4 + 2) := hn
  have hS₁ := K₁.ghost.name hS
  obtain ⟨c, hc, c31, L⟩ := O.struct I₁ hS₁ r0 r1
  obtain ⟨us, hcon⟩ : ∃ us, G₁.con (rd m₁ .va r) (rd m₁ .vb r) = some (S, us) := by
    cases (I₁.vals r ir).shape with
    | @capp x _ h _ _ =>
      obtain ⟨S', us⟩ := x
      have := (I₁.con _ _ _ _ h).symm.trans (ka ▸ hS₁)
      cases this; exact ⟨us, h⟩
    | _ => omega
  have hcc := I₁.cons _ _ _ _ _ _ hcon hc
  generalize hrow : rd m₁ .ci a * 4 = row at *
  have row40 : row < 2 ^ 40 := by omega
  generalize hnp : rd m₁ .rr (row + 2) = np at *
  have hbig : ∀ m' G', Grow m₁ G₁ m' G' → rd m' .rr (row + 3) % 2 = 1 → rd m₁ .rr (row + 3) % 2 = 1 := fun m' G' K h => by
    rwa [K.fixed .rr (by simp)] at h
  refine wp_seq (wp_frame (headConst_wp O (Y := ParY m₁ G₁ S c us r v) I₁ hs hcc c31 (rd_lt m₁ .vb r) (fun m' G' l' K e => ?_) (by evloc)
    (fun m' l' e => ?_) ?_ fun m₂ G₂ s g J q E₂ ss l₂ S₂ A₂ e₂ => ?_))
  · evloc [e 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hrow, Nat.mod_eq_of_lt (show row < 2 ^ 64 by omega), ec1 1 (by decide), K.fixed .rr (by simp) _]
    have := rd_lt m₁ .rr (row + 1)
    have : rd m₁ .rr (row + 1) < 2 ^ 32 := this
    omega
  · evloc [e 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rintro N W h as ⟨rfl, e, st⟩; exact ⟨rfl, (st.ctor L hn).1.head.1⟩
  have K₂ := S₂.step.grow
  refine wp_seq (wp_frame (pastArgs_wp O ht S₂.step.inv hs (.inr rfl) (w := r)
    (by rw [e₂ 11 rfl]; evloc) (K₂.is ir) A₂ ?_ ?_))
  · rintro N W h as ⟨rfl, e, st⟩
    obtain ⟨g1, b1⟩ := st.ctor L hn
    refine ⟨st.len.trans (K₂.cnt ir).symm, fun j hj => ?_, g1, b1⟩
    have hj' := st.len ▸ hj
    rw [K₂.argOf ir (I₁.vals r ir) hj']
    exact (st.args j hj).fwd K₂ I₁.vals ((I₁.vals r ir).args j hj').1
  intro m₃ G₃ s₃ g₃ J₃ q₃ E₃ ss₃ l₃ S₃ A₃ e₃
  rw [K₂.cnt ir, hn] at A₃
  have S₁₃ := S₂.trans S₃ le rs
  have l13 : l₃ 13 = row := by
    rw [e₃ 13 rfl, e₂ 13 rfl]; evloc; rw [hrow]; omega
  have g₃' : Past (FldY m₁ G₁ S c us r v i) (np + 0) fun N => FnAt (B := B) m₃ G₃ N ss₃ E₃ J₃ q₃ := by
    rintro N W h _ ⟨rfl, ps, e, rfl, st⟩
    have := A₃.got N W _ ps ⟨rfl, e, st⟩
    have hl := st.len.trans hn
    rw [← hl, projs_take (Nat.zero_le i)]
    rw [← hl, List.take_length] at this
    simpa [projs] using this
  have A₃ : Here (B := B) (FldY m₁ G₁ S c us r v i) (np + 0) sp m₃ G₃ l₃ s₃ g₃ J₃ q₃ E₃ ss₃ := { A₃ with got := g₃' }
  refine wp_seq (wp_set (wp_seq (wp_loop (J := fun m' l' => ∃ G' j s g J q E₂ ss, j ≤ i ∧ SI m₁ G₁ B m' G' border sp ∧
    Here (B := B) (FldY m₁ G₁ S c us r v i) (np + j) sp m' G' l' s g J q E₂ ss ∧ l' 3 = j ∧ l' 13 = row ∧
    l' 0 = a ∧ l' 1 = i ∧ l' 2 = v ∧ l' 11 = r) ?_ ?_ ?_)))
  · refine ⟨G₃, 0, s₃, g₃, J₃, q₃, E₃, ss₃, Nat.zero_le _, S₁₃, A₃.locals ⟨rfl, rfl, rfl, rfl⟩, by evloc, by evloc; exact l13,
      (e₃ 0 rfl).trans (e₂ 0 rfl), (e₃ 1 rfl).trans (e₂ 1 rfl), (e₃ 2 rfl).trans (e₂ 2 rfl),
      (e₃ 11 rfl).trans (e₂ 11 rfl)⟩
  · -- a field before
    rintro k' hk m₄ l₄ ⟨G₄, j, s₄, g₄, J₄, q₄, E₄, ss₄, hj, S₄, A₄, l3, l13, l0, l1, l2, l11⟩ h
    evloc [l3, l1] at h
    have I₄ := S₄.step.inv
    refine wp_seq (wp_mono (field_wp O (fun j hj => ht j (Nat.lt_of_lt_of_le hj hk)) I₄ hs L hn hj A₄ l13 l11 (S₄.step.grow.is ir) row40
      (fun m' G' K => hbig m' G' (S₄.step.grow.trans K)) ?_) fun _ _ h => wp_seq h)
    intro m₅ G₅ s₅ g₅ J₅ E₅ D C l₅ S₅ A₅ n₅ hf e₅
    have I₅ := S₅.step.inv
    have S₁₅ := S₄.trans S₅ le rs
    have K₅ := S₁₅.step.grow
    have iv₅ := K₅.is iv₁
    have v32 := I₅.lt32 iv₅
    have p31 := I₅.vsp
    have S₆ : SI m₅ G₅ B (wr m₅ .st (vsp m₅) v) G₅ border sp := st_SI I₅ (Nat.le_refl _) (by omega)
    have K₆ := S₆.step.grow
    have cell : rd (wr m₅ .st (vsp m₅) v) .st (vsp m₅ + 0) = v := by
      rw [Nat.add_zero, rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt v32
    have hb : bnd m₅ v < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have l50 : l₅ 0 = a := (e₅ 0 rfl).trans l0
    have l52 : l₅ 2 = v := (e₅ 2 rfl).trans l2
    have l53 : l₅ 3 = j := (e₅ 3 rfl).trans l3
    refine wp_seq (wp_set (wp_seq (wp_store ?_)))
    evloc
    rw [l52]
    change wp _ _ _ _ _ (wr m₅ .st (vsp m₅) v) _
    have e1 : (10 * 2 ^ 28 + 2 ^ 16 + bnd m₅ v) % 2 ^ 64 = 10 * 2 ^ 28 + 2 ^ 16 + bnd m₅ v := by omega
    have bv : bnd (wr m₅ .st (vsp m₅) v) v = bnd m₅ v := K₆.bnd iv₅
    have e10 : (10 * 2 ^ 28 + 2 ^ 16 + bnd m₅ v) / 2 ^ 28 = 10 := by omega
    refine wp_seq (call_eq (vals := [10 * 2 ^ 28 + 2 ^ 16 + bnd m₅ v, a, j, vsp m₅, 1])
      (fun j' _ => ((O.inside j').intern (wr m₅ .st (vsp m₅) v) G₅ (10 * 2 ^ 28 + 2 ^ 16 + bnd m₅ v) a j (vsp m₅) 1 S₆.step.inv
        (by omega) (by omega) (by omega) a32 (by omega) p31
        (fun j hj => by obtain rfl : j = 0 := by omega
                        rw [cell]; exact K₆.is iv₅) (fun m' x K a1 a2 a3 a4 a5 a6 => ?_)).apart O.spares) ?_ ?_)
    · rw [e10] at a1
      have a6 : arg m' x 0 = v := (a6 0 (by decide)).trans cell
      rw [arg, ite_eq_left a2] at a6
      exact .proj a1 (a3 ▸ K₅.ghost.name hS₁) (a6 ▸ K.is (K₆.is iv₅)) (by rw [a6, K.bnd (K₆.is iv₅), bv]; omega)
    · evloc [l52, l50, l53]
      exact congrArg (· :: _) ((congrArg (fun x => (10 * 2 ^ 28 + 2 ^ 16 + x) % 2 ^ 64) bv).trans e1)
    rintro m₇ y ⟨⟨G₇, R₇, i₇, y1, y2, y3, y4, y5, -⟩, a₇⟩
    rw [e10] at y1
    have y5 := (y5 0 (by decide)).trans cell
    rw [arg, ite_eq_left y2] at y5
    have S₅₇ : SI m₅ G₅ B m₇ G₇ border g₅ := (st_SI I₅ (Nat.le_refl _) (by omega)).trans (.all R₇ a₇) le (Nat.le_refl _)
    have K₅₇ := S₅₇.step.grow
    have K₁₇ := K₅.trans K₅₇
    have fD : TyFrame m₅ G₅ g₅ D.reads E₅ J₅ := A₅.frame.mono fun i h => .inl h
    refine wp_seq (wp_frame (bindArg_wp O (q := 2) (y := y) (D := D) (C := C) S₅₇.step.inv hs ((A₅.step I₅ S₅₇).locals ⟨rfl, rfl, rfl, rfl⟩)
      ((K₅₇.fixed .nd (by simp) s₅).symm ▸ n₅) (by evloc) i₇ ?_ ?_))
    · rintro N W h' _ ⟨rfl, ps, e, rfl, st⟩
      have hl := st.len.trans hn
      subst hl
      have hi' : ps.length + j < (ps ++ projs S e i).length := by rw [List.length_append, projs_length]; omega
      refine ⟨hi', ?_⟩
      rw [projs_get h hi', projs_take hj]
      refine ⟨?_, st.sat_proj j, fun k C hk => st.below k C hk, fun D' C' hD hS' => hf N W ps e st D' C' (fD.back S₅₇ I₅ hD) hS'⟩
      have f := Fill.proj (m := m₇) (G := G₇) (w := W) y1 (y3.symm ▸ K₁₇.ghost.name hS₁) (y5.symm ▸ st.fill.fwd K₁₇ I₁.vals iv₁)
      rwa [y4] at f
    intro m₈ G₈ s₈ g₈ l₈ S₈ A₈ e₈
    refine wp_set ⟨G₈, j + 1, s₈, g₈, _, 2, _, C, h, (S₁₅.trans S₅₇ le A₅.le).trans S₈ le rs, 
      A₈.locals ⟨rfl, rfl, rfl, rfl⟩, ?_, ((e₈ 13 rfl).trans (e₅ 13 rfl)).trans l13, (e₈ 0 rfl).trans l50,
      ((e₈ 1 rfl).trans (e₅ 1 rfl)).trans l1, (e₈ 2 rfl).trans l52,
      ((e₈ 11 rfl).trans (e₅ 11 rfl)).trans l11⟩
    have e3 : l₈ 3 = j := (e₈ 3 rfl).trans l53
    evloc [e3]; omega
  · -- the field
    rintro m₄ l₄ ⟨G₄, j, s₄, g₄, J₄, q₄, E₄, ss₄, hj, S₄, A₄, l3, l13, -, l1, -, l11⟩ h
    evloc [l3, l1] at h
    obtain rfl : j = i := by omega
    refine wp_seq (wp_mono (field_wp O ht S₄.step.inv hs L hn hj A₄ l13 l11 (S₄.step.grow.is ir) row40
      (fun m' G' K => hbig m' G' (S₄.step.grow.trans K)) ?_) fun _ _ h => wp_seq h)
    intro m₅ G₅ s₅ g₅ J₅ E₅ D C l₅ S₅ A₅ n₅ hf e₅
    have I₅ := S₅.step.inv
    have S₁₅ := S₄.trans S₅ le rs
    have fD : TyFrame m₅ G₅ g₅ D.reads E₅ J₅ := A₅.frame.mono fun i h => .inl h
    obtain ⟨-, NX⟩ := (O.hosts.get I₅.tabs).term s₅ _ A₅.term
    obtain ⟨D₁, C₁, e', hD, -⟩ := node_pi (I₅.terms s₅ _ A₅.term) NX n₅
    cases e'
    refine call_eq (fun j _ => evalT_call O I₅ hD fD le j) (by
      evloc [fnE, A₅.l7, A₅.l8, A₅.l9]; rfl) ?_
    rintro m₆ x ⟨G₆, S₆, h₆⟩
    have S₁₆ := S₁₅.trans S₆ le A₅.le
    have K₁₆ := S₁₆.step.grow
    have R := S₁.trans S₁₆ le rs
    refine ⟨G₆, R.toStep hsp, by evloc; exact h₆.1, ?_⟩
    evloc
    rintro W n s' ⟨u, fu, ru⟩ hT hs' hb
    have hT' := hT.whnf (fun hk => h1 ((R.step.grow.kind iT).symm.trans hk))
      (h₁.fwd K₁₆ I₁.vals fun W s f => f.back K₁₆ I₁.vals (K₁.is iT))
    obtain ⟨T', f, sT, bT, tT⟩ := hT'.fill (by rw [K₁₆.kind ir, k8]; decide)
    cases f.back K₁₆ I₁.vals ir with
    | capp as _ hc' hl ha =>
      rw [hcon] at hc'; cases hc'
      have gs : W.Good s' := ⟨hs', by obtain ⟨x, y, h1, -, h2⟩ := tT; exact ⟨x, y, h1, h2⟩⟩
      have st : Strct m₁ G₁ S us r v n W as u :=
        ⟨hl, ha, fu.back K₁₆ I₁.vals iv₁, ru.good gs, hb.supp ru.1, tT.subj hs' ru, sT, bT⟩
      obtain ⟨_, ⟨ps', us', σ, hJ, hσ, hfl, rfl⟩, std⟩ := A₅.got n W _ _ ⟨rfl, as, u, rfl, st⟩
      rw [← hl.trans hn, projs_take hj] at std
      have p := hf n W as u st ((D.instL ps' us').close σ 0) ((C.instL ps' us').close σ 1)
        ⟨ps', us', σ, hJ, hσ, fun i hi => hfl i (.inl hi), rfl⟩ std
      have p := p.proj_unred gs ru
      have sD := (sat_parts (A := (D.instL ps' us').close σ 0) (b := (C.instL ps' us').close σ 1) rfl rfl std.1).1
      have bD := (below_parts (A := (D.instL ps' us').close σ 0) (b := (C.instL ps' us').close σ 1) rfl std.2.1).1
      obtain ⟨x, f6, r6⟩ := h₆.2 W _ ⟨ps', us', σ, S₆.step.grow.ghost.inst hJ, hσ,
        fun i hi => (hfl i (.inl hi)).fwd S₆.step.grow I₅.vals (fD.frame.is i hi), rfl⟩ (p.good sD)
      exact .inl ⟨x, f6, r6.1.sat sD, bD.supp r6.1, p.red sD r6⟩
    | _ => omega

theorem types_ok (k : Nat) : TypeofSpec B (IP X) k ∧ ProjtySpec B (IP X) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih => exact ⟨typeof_ok O (fun j h => (ih j h).1) fun j h => (ih j h).2, projty_ok O fun j h => (ih j h).1⟩

theorem Outs0.outs : Outs B X :=
  { O with imax := fun _ => imax_ok O, typeof := fun j => (types_ok O j).1, projty := fun j => (types_ok O j).2 }

end Soulgem.R
