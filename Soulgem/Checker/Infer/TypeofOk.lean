module

public import Soulgem.Checker.Infer.TeleOk
public import Soulgem.Checker.Equality.Grow

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {X : Fn → Stmt} {k sp : Nat} {m m' m₀ : Mem} {G G' G₀ : Ghost}
  {v r x y z D C a b n : Nat} {Q : Mem → Loc → Prop} {l : Loc} {W : Named B}

theorem SI.toStep (S : SI m G B m' G' border sp) (h : sp ≤ 2 ^ 31) : Step m G B m' G' sp :=
  { S.step with cx := fun i hi => if h' : i < border then S.step.cx i h' else S.kept i (Nat.le_of_not_lt h') hi (by omega) }

def SortTy (m : Mem) (G : Ghost) (B : Judge Φ) (v r : Nat) : Prop := ∀ (W : Named B) n u, Fill m G W v u → W.GoodE u →
  u.Below n → HasSort m G r W u

section
variable (K : Grow m G m' G') (V : Vals m G)
include K V

theorem SortTy.fwd (iv : Is m v) (ir : Is m r) (h : SortTy m G B v r) : SortTy m' G' B v r :=
  fun W n u f g b => (h W n u (f.back K V iv) g b).fwd K ir

end

theorem ty_var (hk : kind m v = 5) : TypeOfOk m G B v (rd m .va v) := by
  intro W n u f g b
  cases f with
  | @var _ A u h1 h2 h3 h4 =>
    have s : Supp B (.atom (rd m .vb v) A) A := .of_sub (fun _ h => h) Set.subset_union_right
    have hT : W.HasType (.atom (rd m .vb v) A) A := g.1.2 (rd m .vb v, A) (.inl rfl)
    exact .inl ⟨u, h4, h3.1.sat (s.sat g.1), b.supp (s.trans h3.1), World.HasType.red hT (s.sat g.1) h3⟩
  | _ => omega

theorem ty_lam (hk : kind m r = 11) (hv : rd m .va r = v) : TypeOfOk m G B v r :=
  fun _ _ u f g b => .inr ⟨hk, u, hv ▸ f, g.1, b, .refl g.2⟩

theorem ty_only {t T : Tree} (h : TyOnly B t T) (f : ∀ (W : Named B) u, Fill m G W v u → u = t)
    (hr : Ok (B := B) m G (fun _ s => s = T) r) : TypeOfOk m G B v r := by
  intro W n u f' g b
  obtain rfl := f W u f'
  have hT := h.2 W.toWorld g.1 g.2
  obtain ⟨x, h1, h2⟩ := hr.2 W T rfl (World.IsType.good (regular hT) (h.1.sat g.1))
  exact .inl ⟨x, h1, h2.1.sat (h.1.sat g.1), b.supp (h.1.trans h2.1), World.HasType.red hT (h.1.sat g.1) h2⟩

theorem SortTy.up (h : SortTy m G B D x) {A u : Tree} (tA : W.IsType A) (sA : W.Sat A) (f : Fill m G W D u) (r : W.Red A u) :
    ∃ l, SortV m G x l ∧ W.up.HasType A (.sort l) := by
  have g := World.Good.up (r.good (tA.good sA))
  obtain ⟨N, hN⟩ := u.atoms_bound
  obtain ⟨l, s, t⟩ := h W.up N u f.up g hN
  have r' : W.up.Red A u := r.above (.up .refl)
  exact ⟨l, s, term (symm (r'.eq (World.Good.up (tA.good sA)).good)) t⟩

theorem ty_pi (V : Vals m G) (iv : Is m v) (iD : Is m D) (hB : BindV m G B 2 v) (hD : DomV m G B v D) (hy : IsVar m y D k)
    (bv : bnd m v ≤ k) (bD : bnd m D ≤ k) (hC : BodV m G B v y C) (hx : SortTy m G B D x) (hz : SortTy m G B C z)
    (hr : ∀ l₁ l₂, SortV m G x l₁ → SortV m G z l₂ → ∃ l, SortV m G r l ∧ LevelEq (.imax l₁ l₂) l) : TypeOfOk m G B v r := by
  intro W n t f g _
  obtain ⟨A, b, rfl⟩ := hB W t f
  change Fill m G W v (.pi A b) at f
  change W.GoodE (.pi A b) at g
  show HasTy m G n r W (.pi A b)
  have gt := g.good.2
  have ⟨sA, sb⟩ := sat_parts (A := A) (b := b) rfl rfl g.1
  have tA := pi_dom gt
  obtain ⟨uD, fD, rD⟩ := hD W 2 A b f (tA.good sA)
  obtain ⟨l₁, s1, t1⟩ := hx.up tA sA fD rD
  obtain ⟨P, hP, sP, e, nm, fy, old⟩ := open_var V hy iD bD sA tA (fun j h => f.closed j (.inl h)) rD fD [.pi A b]
  have nb : (k, P) ∉ b.atoms := fun h => nm _ (.head _) (.inr h)
  have tb := pi_body hP gt e nb
  have sb' := World.push_sat hP sP sb nb
  obtain ⟨uC, fC, rC⟩ := hC (W.push k P hP) 2 A b _ (old v _ (.head _) iv bv f) fy (tb.good sb')
  obtain ⟨l₂, s2, t2⟩ := hz.up (W := W.push k P hP) tb sb' fC rC
  obtain ⟨l, s3, q⟩ := hr _ _ s1 s2
  have uP := World.up_isType hP
  have t2 : (W.up.push k P uP).HasType (b.inst (.atom k P)) (.sort l₂) :=
    World.HasType.up_push (w := W.toWorld) hP uP t2
  have t := pi_sort t1 uP (fun _ _ => World.up_defEq e) nb t2
  exact s3.ty (sort_conv (World.HasType.down (w := W.toWorld) t (pi_type gt) g.2) q)

theorem _root_.Soulgem.World.Good.projArg {w : World B} {S : Name} {i : Nat} {e : Tree} (h : w.Good (.proj S i e)) : w.GoodE e :=
  ⟨(Supp.of_sub (B := B) (t := .proj S i e) Set.subset_union_right subset_rfl).sat h.1, proj_major h.2⟩

def TyFin (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (v sp : Nat) (m' : Mem) (l : Loc) : Prop :=
  ∃ G', Step m G B m' G' sp ∧ (l 0 ≠ 0 → Is m' (l 0) ∧ TypeOfOk m' G' B v (l 0) ∧ kind m v ≠ 14)

theorem TyFin.put (S : Step m G B m' G' sp) (i : Is m' r) (h : TypeOfOk m' G' B v r) (hk : kind m v ≠ 14 := by omega) : TyFin B m G v sp m' (set l 0 r) :=
  ⟨G', S, fun _ => by simp only [set, ite_true]; exact ⟨i, h, hk⟩⟩

variable (O : Outs0 B X)
include O

theorem sortVal_wp {e : Exp} {w : RawLevel} (hI : Inv m G B) (he : e.eval m l = a) (a32 : a < 2 ^ 32)
    (hw : ∀ z, G.leaf 1 a z = some (.sort w))
    (hQ : ∀ m' G' r, (∀ F sp, SI m G B m' G' F sp) → Is m' r → SortV m' G' r w → Q m' (set l x r)) :
    wp (IP X) (fun _ => True) k (sortVal x e) Q m l := by
  refine call_eq (fun j _ => ((O.inside j).intern m G (2 ^ 28) a 0 0 0 hI (by decide) (by decide) (by decide) a32
    (by decide) (by decide) (fun j hj => absurd hj (Nat.not_lt_zero j)) fun m' v K a1 _ a3 a4 _ _ => ?_).apart O.spares)
    (by evloc [he]) ?_
  · have a1 : kind m' v = 1 := a1
    exact .leaf (t := .sort w) (by omega) (by omega) (by rw [a1, a3, a4]; exact hw 0) fun _ h => h
  · rintro m' r ⟨⟨G', S, i, a1, -, a3, a4, -⟩, ap⟩
    have a1 : kind m' r = 1 := a1
    exact hQ m' G' r (fun F sp => .all S ap) i ⟨a1, by rw [a3, a4]; exact (S 0).grow.ghost.leaf (hw 0)⟩

theorem imax_ok : ImaxSpec B (IP X) k := by
  intro m G a b hI ia ib
  refine wp_seq (wp_need fun hk => ?_)
  obtain ⟨ka, kb⟩ : kind m a = 1 ∧ kind m b = 1 := hk
  have R := O.hosts.get hI.tabs
  have srt : ∀ {v}, Is m v → kind m v = 1 → ∃ u, SortV m G v u := fun {v} iv kv => by
    cases (hI.vals v iv).shape with
    | leaf _ _ h _ => rw [kv] at h; obtain ⟨u, rfl⟩ := R.sorts _ _ _ h; exact ⟨u, kv, h⟩
    | _ => omega
  obtain ⟨u, -, hu⟩ := srt ia ka
  obtain ⟨u', -, hu'⟩ := srt ib kb
  refine wp_seq (call_eq (fun j _ => ((O.help j).imaxl m G _ _ _ _ u u' hI hu hu').apart O.spares) (by evloc) ?_)
  rintro m₁ r₁ ⟨⟨G₁, S₁, r32, w, hw, hl⟩, a₁⟩
  refine sortVal_wp O (S₁ 0).inv (a := r₁) (by evloc) r32 hw fun m₂ G₂ r₂ S₂ i₂ s₂ => ?_
  evloc
  refine ⟨G₂, fun F => (S₁ F).trans (S₂ F 0).step (Nat.le_refl F), i₂, fun l₁ l₂ h1 h2 => ⟨w, s₂, ?_⟩⟩
  have K := (S₁ 0).grow.trans (S₂ 0 0).step.grow
  have e : ∀ {v u l}, Is m v → G.leaf 1 (rd m .va v) (rd m .vb v) = some (.sort u) → SortV m₂ G₂ v l → l = u := fun iv h h' => by
    have h2 := h'.2
    rw [K.va iv, K.vb iv, K.ghost.leaf h] at h2
    simpa using h2.symm
  rw [e ia hu h1, e ib hu' h2]; exact fun lv => hl lv

theorem sortOf_wp {e : Exp} {t : Nat} (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m G B) (he : e.eval m l = v) (iv : Is m v)
    (et : l t = sp) (d : t ≠ x) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (hQ : ∀ m' G' r l', SI m G B m' G' border sp → Is m' r → kind m' r = 1 → SortTy m' G' B v r → l' x = r → Q m' l') :
    wp (IP X) (fun _ => True) k (sortOf x e (&t)) Q m l := by
  refine wp_seq (wp_seq (call_eq (fun j hj => typeof_call O (ht j hj) hI iv hs hsp hs)
    (by evloc [he, et]) ?_))
  rintro m₁ r₁ ⟨G₁, S₁, h⟩
  refine wp_need fun h0 => ?_
  evloc at h0
  obtain ⟨i₁, h₁⟩ := h h0
  have I₁ := S₁.step.inv
  have fin : ∀ m₂ G₂ r₂ l₂, SI m G B m₂ G₂ border sp → Is m₂ r₂ → TypeOfOk m₂ G₂ B v r₂ → l₂ x = r₂ →
      wp (IP X) (fun _ => True) k (must (isKind &x 1) (formE &x)) Q m₂ l₂ := by
    intro m₂ G₂ r₂ l₂ S₂ i₂ h₂ e1
    refine wp_must fun hk => ?_
    evloc [isKind, e1] at hk
    exact hQ m₂ G₂ r₂ l₂ S₂ i₂ hk (fun W n u f g b => (h₂ W n u f g b).sort (O.hosts.get S₂.step.inv.tabs) hk) e1
  refine wp_seq (wp_when (fun _ => ?_) fun _ => fin m₁ G₁ r₁ _ S₁ i₁ h₁ (by simp only [set, ite_true]))
  refine whnfS_wp O I₁ i₁ (by simp only [set, ite_true]) (by simp only [set, d, ite_false, et]) hs hsp hs fun m₂ G₂ r₂ S₂ h1 h2 => ?_
  have K := S₂.step.grow
  refine fin m₂ G₂ r₂ _ (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)) h2.1 (fun W n u f g b => ?_) (by simp only [set, ite_true])
  exact (h₁.fwd K I₁.vals (S₁.step.grow.is iv) i₁ W n u f g b).whnf (fun hk => h1 ((K.kind i₁).symm.trans hk)) h2

theorem fresh_wp (hI : Inv m G B) (iD : Is m D) (l3 : l 3 = D)
    (hQ : ∀ m' G' y k', (∀ F sp, SI m G B m' G' F sp) → Is m' y → IsVar m' y D k' → bnd m D ≤ k' → l 5 ≤ k' →
      ∀ l', l' 6 = y → Q m' l') :
    wp (IP X) (fun _ => True) k (fresh 6 3 5) Q m l := by
  have D32 := hI.lt32 iD
  refine wp_seq (wp_mono (Q' := fun m' l' => m = m' ∧ l' 5 = max (bnd m D) (l 5) ∧ l' 3 = D) ?_ ?_)
  · refine wp_when (fun h => wp_set ?_) fun h => ?_ <;> evloc [l3] at h
    · refine ⟨rfl, ?_, by evloc; exact l3⟩
      evloc [l3]
      exact (Nat.max_eq_left (Nat.le_of_lt h)).symm
    · exact ⟨rfl, (Nat.max_eq_right (Nat.le_of_not_lt h)).symm, l3⟩
  rintro _ l₁ ⟨rfl, l5, l3⟩
  refine wp_seq (wp_need fun h18 => ?_)
  evloc [l5] at h18
  have b1 : bnd m D ≤ max (bnd m D) (l 5) := Nat.le_max_left _ _
  have b2 : l 5 ≤ max (bnd m D) (l 5) := Nat.le_max_right _ _
  generalize max (bnd m D) (l 5) = b at *
  have e1 : (5 * 2 ^ 28 + (b + 1) % 2 ^ 64) % 2 ^ 64 = 5 * 2 ^ 28 + (b + 1) := by omega
  have k5 : (5 * 2 ^ 28 + (b + 1)) / 2 ^ 28 = 5 := by omega
  refine call_eq (fun j _ => ((O.inside j).intern m G (5 * 2 ^ 28 + (b + 1)) D b 0 0 hI (by omega) (by omega)
    (by omega) D32 (by omega) (by decide) (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun m' v K a1 _ a3 a4 a5 _ => ?_)).apart O.spares)
      (by evloc [l5, l3, e1]) ?_
  · rw [k5] at a1
    have a5 : b + 1 ≤ bnd m' v := by omega
    exact .var a1 (a3 ▸ K.is iD) (by rw [a3, K.bnd iD]; omega) (by omega)
  rintro m₂ y ⟨⟨G₂, S₂, i₂, y1, -, y3, y4, -⟩, a₂⟩
  rw [k5] at y1
  exact hQ m₂ G₂ y b (fun F sp => .all S₂ a₂) i₂ ⟨y1, y3, y4⟩ b1 b2 _ (by simp only [set, ite_true])

def AppY (m : Mem) (G : Ghost) (v : Nat) (H : Named B → Tree → Prop) (N : Nat) (W : Named B) (h : Tree) (as : List Tree) : Prop :=
  H W h ∧ as.length = cnt m v ∧ (∀ j (hj : j < as.length), Fill m G W (arg m v j) as[j]) ∧ W.GoodE (h.apps as) ∧ (h.apps as).Below N

theorem past_end {H : Named B → Tree → Prop} {s g J q : Nat} {E₂ : Nat → Nat} {ss : Tree}
    (ht : ∀ j < k, TypeofSpec B (IP X) j) (hI : Inv m₀ G₀ B) (S : SI m₀ G₀ B m G border sp) (iv : Is m₀ v)
    (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) (l0 : l 0 = v) (A : Here (AppY m₀ G₀ v H) 0 sp m G l s g J q E₂ ss)
    (k14 : kind m₀ v ≠ 14) (hF : ∀ (W : Named B) u, Fill m₀ G₀ W v u → ∃ h as, u = h.apps as ∧ H W h ∧ as.length = cnt m₀ v ∧
      ∀ j (hj : j < as.length), Fill m₀ G₀ W (arg m₀ v j) as[j]) :
    wp (IP X) (fun _ => True) k (pastArgs 0 ;; typeAt 12 7 8 9 10 ;; 0 ≔ &12) (TyFin B m₀ G₀ v sp) m l := by
  have K := S.step.grow
  have c := K.cnt iv
  refine wp_seq (pastArgs_wp O ht S.step.inv hs (.inl rfl) l0 (K.is iv) A ?_ ?_)
  · rintro N W h as ⟨-, h1, h2, h3, h4⟩
    refine ⟨h1.trans c.symm, fun j hj => ?_, World.GoodE.good h3, h4⟩
    have hj' := h1 ▸ hj
    rw [K.argOf iv (hI.vals v iv) hj']
    exact (h2 j hj).fwd K hI.vals ((hI.vals v iv).args j hj').1
  intro m₁ G₁ s₁ g₁ J₁ q₁ E₁ ss₁ l₁ S₁ A₁
  refine wp_seq (typeHere_wp O ht S₁.step.inv A₁ fun m₂ G₂ r l₂ S₂ i₂ h₂ e2 => wp_set ?_)
  have T := (S.trans S₁ (Nat.le_refl _) (Nat.le_refl _)).trans S₂ (Nat.le_refl _) (Nat.le_refl _)
  evloc [e2]
  refine .put (T.toStep hsp) i₂ fun W n u f g b => ?_
  obtain ⟨h, as, rfl, h1, h2, h3⟩ := hF W u (f.back T.step.grow hI.vals iv)
  have := h₂ n W h as ⟨h1, h2, h3, g, b⟩
  rwa [c, ← h2, List.take_length] at this

theorem typeofNew_wp (ht : ∀ j < k, TypeofSpec B (IP X) j) (hp : ∀ j < k, ProjtySpec B (IP X) j) (hI : Inv m G B) (iv : Is m v)
    (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) : wp (IP X) (fun _ => True) k typeofNew (TyFin B m G v sp) m
      (set (set (args [v, sp]) 3 (rd m .m4 v)) 16 v) := by
  have V := hI.vals
  have R := O.hosts.get hI.tabs
  have le := Nat.le_refl border
  have rs := Nat.le_refl sp
  have shp := (V v iv).shape
  refine wp_seq (wp_set ?_)
  have none : ∀ l : Loc, TyFin B m G v sp m (set l 0 0) := fun l => ⟨G, .refl hI sp, fun h => absurd (by simp only [set, ite_true]) h⟩
  refine wp_ite (fun hk => ?_) fun k8 => wp_ite (fun hk => ?_) fun k9 => wp_ite (fun hk => ?_) fun k5 => wp_ite (fun hk => ?_) fun k6 =>
    wp_ite (fun hk => ?_) fun k7 => wp_ite (fun hk => ?_) fun k10 => wp_ite (fun hk => ?_) fun k1 => wp_ite (fun hk => ?_) fun k234 =>
      wp_set (none _)
  · -- a constant
    have hk : kind m v = 8 := hk
    obtain ⟨⟨nm, us⟩, hcon⟩ : ∃ x, G.con (rd m .va v) (rd m .vb v) = some x := by
      cases shp with
      | capp _ h _ _ => exact ⟨_, h⟩
      | _ => omega
    refine wp_seq (wp_need fun h31 => ?_)
    evloc at h31
    refine wp_seq (wp_frame (headConst_wp O (Y := AppY m G v fun _ h => h = .const nm us) hI hs hcon h31 (rd_lt m .vb v)
      (fun m' G' l' K e => ?_) (by evloc) (fun m' l' e => ?_) ?_ fun m₁ G₁ s g J q E₂ ss l₁ S₁ A₁ e₁ => ?_))
    · evloc [e 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.va iv
    · evloc [e 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rintro N W h as ⟨rfl, -, -, g, -⟩; exact ⟨rfl, World.GoodE.head g⟩
    · refine past_end O ht hI S₁ iv hs hsp (by rw [e₁ 0 rfl]; evloc) A₁ (by omega) fun W u f => ?_
      cases f with
      | capp as _ h2 h3 h4 =>
        rw [hcon] at h2; cases h2
        exact ⟨_, as, rfl, rfl, h3, h4⟩
      | _ => omega
  · -- another head
    have hk : kind m v = 9 := hk
    have ih : Is m (rd m .va v) := by
      cases shp with
      | happ _ h _ => exact h
      | _ => omega
    refine wp_seq (wp_seq (call_eq (fun j hj => typeof_call O (ht j hj) hI ih hs hsp hs) (by evloc) ?_))
    rintro m₁ r₁ ⟨G₁, S₁, h⟩
    refine wp_need fun h0 => ?_
    evloc at h0
    obtain ⟨i₁, h₁⟩ := h h0
    refine wp_seq (wp_set (wp_seq (openFn_wp O le (past_lasts (Y := AppY m G v fun W h => Fill m G W (rd m .va v) h) (i := 0))
      S₁.step.inv (by evloc) (by evloc) i₁ (by decide) (by decide) hs hsp ?_ ?_)))
    · rintro N W h as ⟨f, -, -, g, b⟩
      exact h₁ W N h (f.fwd S₁.step.grow V ih) (World.GoodE.head g) (below_apps b).1
    intro m₂ G₂ s g J q E₂ A b l₂ S₂ lt U a7 a8 a9 a10 e₂
    refine past_end O ht hI (S₁.trans S₂ le rs) iv hs hsp
      (by rw [e₂ 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc)
      ⟨a7, a8, a9, a10, U.mode, Nat.le_of_lt lt, U.term, U.frame, U.got⟩ (by omega) fun W u f => ?_
    cases f with
    | happ as _ h2 h3 h4 => exact ⟨_, as, rfl, h2, h3, h4⟩
    | _ => omega
  · -- a variable
    have hk : kind m v = 5 := hk
    refine wp_set (.put (.refl hI sp) ?_ (ty_var hk))
    cases shp with
    | var _ h _ _ => exact h
    | _ => omega
  · -- a lambda
    have hk : kind m v = 6 := hk
    have v32 := hI.lt32 iv
    have hb : bnd m v < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have e1 : (11 * 2 ^ 28 + bnd m v) % 2 ^ 64 = 11 * 2 ^ 28 + bnd m v := by omega
    have k11 : (11 * 2 ^ 28 + bnd m v) / 2 ^ 28 = 11 := by omega
    refine call_eq (fun j _ => ((O.inside j).intern m G (11 * 2 ^ 28 + bnd m v) v 0 0 0 hI (by omega) (by omega)
      (by omega) v32 (by decide) (by decide) (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun m' x K a1 _ a3 _ a5 _ => ?_)).apart O.spares)
      (by evloc; exact congrArg (· :: _) e1) ?_
    · rw [k11] at a1
      exact .lamTy a1 (a3 ▸ K.is iv) (by rw [a3, K.bnd iv]; omega)
    rintro m₂ x ⟨⟨G₂, S₂, i₂, y1, -, y3, -⟩, a₂⟩
    rw [k11] at y1
    exact .put (S₂ sp) i₂ (ty_lam y1 y3)
  · -- a function type
    have hk : kind m v = 7 := hk
    refine wp_seq (call_eq (fun j _ => ((O.help j).dom m G v sp hI iv (.inr hk) hsp).apart O.spares) (by evloc) ?_)
    rintro m₁ D ⟨⟨G₁, S₁, i₁, d₁, b₁⟩, a₁⟩
    rw [hk] at b₁
    have S₁ : SI m G B m₁ G₁ border sp := .high S₁ a₁ hs
    have I₁ := S₁.step.inv
    refine wp_seq (wp_frame (sortOf_wp O ht I₁ (v := D) (by evloc) i₁ (by evloc) (by decide) hs hsp fun m₂ G₂ x l₂ S₂ i₂ _ h₂ l4 e₂ => ?_))
    have K₂ := S₂.step.grow
    have S₁₂ := S₁.trans S₂ le rs
    have I₂ := S₂.step.inv
    refine wp_seq (wp_set (wp_seq (wp_frame (fresh_wp O I₂ (K₂.is i₁) (by simp only [set]; rw [e₂ 3 rfl]; evloc) ?_))))
    intro m₃ G₃ y k' S₃ i₃ h₃ bD bv l₃ l6 e₃
    have K₃ := (S₃ 0 0).step.grow
    have iv₂ := S₁₂.step.grow.is iv
    have bv : bnd m v ≤ k' := by
      evloc [e₂ 0 rfl] at bv
      have : bnd m₂ v ≤ k' := bv
      rwa [S₁₂.step.grow.bnd iv] at this
    have S₁₃ := S₁₂.trans (S₃ border sp) le rs
    have I₃ := S₁₃.step.inv
    have iv₃ := S₁₃.step.grow.is iv
    have old0 : l₃ 0 = v := by rw [e₃ 0 rfl]; evloc; rw [e₂ 0 rfl]; evloc
    have old1 : l₃ 1 = sp := by rw [e₃ 1 rfl]; evloc; rw [e₂ 1 rfl]; evloc
    refine wp_seq (call_eq (fun j _ => ((O.help j).cod m₃ G₃ v y sp I₃ iv₃ (.inr ((S₁₃.step.grow.kind iv).trans hk)) i₃ hsp).apart O.spares)
      (by evloc [l6, old0, old1]) ?_)
    rintro m₄ C ⟨⟨G₄, S₄, i₄, h₄⟩, a₄⟩
    have S₄ : SI m₃ G₃ B m₄ G₄ border sp := .high S₄ a₄ hs
    have K₄ := S₄.step.grow
    refine wp_seq (wp_frame (sortOf_wp O ht S₄.step.inv (v := C) (by evloc) i₄ (by evloc; exact old1) (by decide) hs hsp
      fun m₅ G₅ z l₅ S₅ i₅ _ h₅ l11 e₅ => ?_))
    have K₅ := S₅.step.grow
    have K₃₅ := K₄.trans K₅
    have K₂₅ := K₃.trans K₃₅
    refine call_eq (fun j _ => (imax_ok O (k := j) m₅ G₅ x z S₅.step.inv (K₂₅.is i₂) i₅).apart O.spares) (by
      evloc [l11, e₅ 4 rfl]
      rw [e₃ 4 rfl]; evloc; rw [l4]) ?_
    rintro m₆ r ⟨⟨G₆, S₆, i₆, h₆⟩, a₆⟩
    have K₆ := (S₆ 0).grow
    have T := ((S₁₃.trans S₄ le rs).trans S₅ le rs).trans (.all S₆ a₆ (F := border) (sp := sp)) le rs
    have K₂₆ := K₂₅.trans K₆
    have K₃₆ := K₃₅.trans K₆
    have K₄₆ := K₅.trans K₆
    have K₁₆ := K₂.trans K₂₆
    have iv₁ := S₁.step.grow.is iv
    exact .put (T.toStep hsp) i₆ (ty_pi (k := k') T.step.inv.vals (T.step.grow.is iv) (K₁₆.is i₁) (b₁.fwd K₁₆ I₁.vals iv₁)
      (d₁.fwd K₁₆ I₁.vals iv₁ i₁) ⟨(K₃₆.kind i₃).trans h₃.1, (K₃₆.va i₃).trans h₃.2.1, (K₃₆.vb i₃).trans h₃.2.2⟩
      (by rw [T.step.grow.bnd iv]; exact bv) (by rw [K₂₆.bnd (K₂.is i₁)]; exact bD)
      (h₄.fwd K₄₆ S₄.step.inv.vals (K₄.is iv₃) (K₄.is i₃) i₄) (h₂.fwd K₂₆ I₂.vals (K₂.is i₁) i₂)
      (h₅.fwd K₆ S₅.step.inv.vals (K₅.is i₄) i₅) h₆)
  · -- a projection
    have hk : kind m v = 10 := hk
    obtain ⟨S, hS, ic⟩ : ∃ S, G.name (rd m .va v) = some S ∧ Is m (rd m .vc v) := by
      cases shp with
      | proj _ h h' _ => exact ⟨_, h, h'⟩
      | _ => omega
    refine wp_seq (wp_seq (call_eq (fun j hj => typeof_call O (ht j hj) hI ic hs hsp hs) (by evloc) ?_))
    rintro m₁ T₁ ⟨G₁, S₁, h⟩
    refine wp_need fun h0 => ?_
    evloc at h0
    obtain ⟨i₁, h₁⟩ := h h0
    have K₁ := S₁.step.grow
    refine call_eq (fun j hj => (hp j hj m₁ G₁ (rd m .va v) S (rd m .vb v) (rd m .vc v) T₁ sp S₁.step.inv (K₁.ghost.name hS)
      (rd_lt m .va v) (rd_lt m .vb v) (K₁.is ic) i₁ hs hsp).apart O.spares) (by evloc; rw [K₁.va iv, K₁.vb iv, K₁.vc iv]) ?_
    rintro m₂ r ⟨⟨G₂, S₂, i₂, h₂⟩, a₂⟩
    have T := S₁.trans (.high S₂ a₂ hs) le rs
    refine .put (T.toStep hsp) i₂ fun W n u f g b => ?_
    cases f.back T.step.grow V iv with
    | proj _ h h' =>
      rw [hS] at h; cases h
      have f₁ := h'.fwd K₁ V ic
      have b' : Tree.Below n _ := fun k C hk => b k C hk
      exact h₂ W n _ ⟨_, f₁.fwd S₂.grow S₁.step.inv.vals (K₁.is ic), .refl _⟩
        ((h₁ W n _ f₁ g.good.projArg b').fwd S₂.grow S₁.step.inv.vals i₁) g.good.projArg.1 b'
    | _ => omega
  · -- a sort
    have hk : kind m v = 1 := hk
    obtain ⟨u, hu⟩ : ∃ u, G.leaf 1 (rd m .va v) (rd m .vb v) = some (.sort u) := by
      cases shp with
      | leaf _ _ h _ => rw [hk] at h; obtain ⟨u, rfl⟩ := R.sorts _ _ _ h; exact ⟨u, h⟩
      | _ => omega
    refine wp_seq (call_eq (fun j _ => ((O.help j).succl m G _ _ u hI hu).apart O.spares) (by evloc) ?_)
    rintro m₁ r₁ ⟨⟨G₁, S₁, r32, w, hw, hl⟩, a₁⟩
    refine sortVal_wp O (S₁ 0).inv (a := r₁) (by evloc) r32 hw fun m₂ G₂ r₂ S₂ i₂ s₂ => ?_
    have T := (SI.all S₁ a₁ (F := border) (sp := sp)).trans (S₂ border sp) le rs
    refine .put (T.toStep hsp) i₂ fun W n x f g b => ?_
    cases f.back T.step.grow V iv with
    | leaf _ _ h _ =>
      rw [hk, hu] at h; cases h
      exact s₂.ty (sort_conv (sort (sort_room g.2)) hl)
    | _ => omega
  · -- a literal
    have hk : kind m v = 2 ∨ kind m v = 3 ∨ kind m v = 4 := by
      evloc [or_assoc] at hk; exact hk
    obtain ⟨t, hlf, hcl⟩ : ∃ t, G.leaf (kind m v) (rd m .va v) (rd m .vb v) = some t ∧ t.Closed := by
      cases shp with
      | leaf _ _ h h' => exact ⟨_, h, h'⟩
      | _ => omega
    have e2 : (kind m v + 14) % 2 ^ 64 = kind m v + 14 := by omega
    have e2' : (rd m .vh v / 2 ^ 28 + 14) % 2 ^ 64 = kind m v + 14 := e2
    refine wp_seq (wp_set (wp_ite (fun _ => wp_set (none _)) fun h0 => ?_))
    evloc at h0
    rw [e2'] at h0
    obtain ⟨g32, T, hT, h1⟩ := O.leaf hI hk h0 hlf hcl
    refine call_eq (fun j _ => ((O.inside j).mkcapp m G (rd m .gl (kind m v + 14)) 0 (vsp m) 0 T [] hI hT g32 (by decide)
      hI.vsp (.inl (Nat.le_refl _)) fun j hj => absurd hj (Nat.not_lt_zero j)).apart O.spares) (by evloc; rw [e2']) ?_
    rintro m₂ r ⟨⟨G₂, S₂, h₂⟩, a₂⟩
    replace S₂ := fun F => (S₂ F).step (.inl rfl)
    rcases h₂ with ⟨-, h, -⟩ | ⟨-, h₂⟩
    · exact h.elim
    refine .put (S₂ sp) h₂.1 (ty_only h1 (fun W u f => ?_) (h₂.mono fun W s e => ⟨_, [], e, .nil, rfl⟩))
    cases f.back (S₂ 0).grow V iv with
    | leaf _ _ h _ => exact (Option.some.inj (hlf.symm.trans h)).symm
    | _ => omega

theorem typeof_ok (ht : ∀ j < k, TypeofSpec B (IP X) j) (hp : ∀ j < k, ProjtySpec B (IP X) j) : TypeofSpec B (IP X) k := by
  intro m G v sp hI iv hs hsp
  refine wp_seq (wp_set (wp_ite (fun h => wp_set ?_) fun _ => wp_seq (wp_set (wp_seq (wp_frame (wp_mono
    (typeofNew_wp O ht hp hI iv hs hsp) ?_))))))
  · evloc at h
    evloc
    exact ⟨G, .refl hI sp, fun _ => ⟨((O.hosts.get hI.tabs).types v iv h).1, ((O.hosts.get hI.tabs).types v iv h).2.1⟩⟩
  rintro m' l' ⟨G', S, h⟩ e
  have e : l' 16 = v := e 16 rfl
  refine wp_when (fun h1 => wp_store ?_) fun _ => ⟨G', S, fun h0 => ⟨(h h0).1, (h h0).2.1⟩⟩
  evloc [e] at h1 ⊢
  obtain ⟨i, t, k14⟩ := h h1.2
  have S' := m4_step (F := sp) O.hosts S.inv (S.grow.is iv) (by omega) i ⟨t, fun h => absurd ((S.grow.kind iv).symm.trans h) k14⟩
  exact ⟨G', S.trans S' (Nat.le_refl _), fun _ => ⟨S'.grow.is i, t.fwd S'.grow S.inv.vals (S.grow.is iv) i⟩⟩

end Soulgem.R
