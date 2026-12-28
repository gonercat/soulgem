module

public import Soulgem.Checker.Infer.HeadOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {X : Fn → Stmt} {k n I J F sp g s q c d x b t : Nat} {m m₀ m' : Mem}
  {G G' : Ghost} {E E₂ τ : Nat → Nat} {tt ss f a : Tree} {W : Named B} {Q : Mem → Loc → Prop} {l : Loc}

theorem gl3_other {i : Nat} {c : Col} (h : c ≠ .gl ∨ i ≠ 3 ∧ i < 2 ^ 32) : rd (wr m .gl 3 x) c i = rd m c i := by
  rw [rd_wr, ite_eq_right]
  rintro ⟨rfl, h'⟩
  rcases h with h | h
  · exact h rfl
  · omega

theorem gl3_seen (hI : Inv m G B) (hx : x ≤ 2 ^ 31) {I : Nat} (h : Stat.seen B m G I tt) :
    Stat.seen B (wr m .gl 3 x) G I tt := by
  have v : vsp (wr m .gl 3 x) = x := by rw [vsp, gl3 (by omega) (by decide)]; rfl
  exact Stat.keep (hI.quiet (m' := wr m .gl 3 x) (fun c _ _ h i => gl3_other (.inl h)) (fun i h1 h2 => gl3_other (.inr ⟨h1, h2⟩))
    (by rw [v]; exact hx)).2 (gl3_other (.inr ⟨by decide, by decide⟩)) (fun i hi => by
      obtain ⟨h1, h2⟩ := Stat.high i hi; exact gl3_other (.inr ⟨by omega, h2⟩)) h

theorem gl3_pairs : Pairs m (wr m .gl 3 x) :=
  ⟨Nat.le_of_eq (gl3_other (.inr ⟨by decide, by decide⟩)).symm, fun _ _ => ⟨gl3_other (.inl (by decide)), gl3_other (.inl (by decide))⟩⟩

theorem CtxOk.gl3 (h : CtxOk m G n E τ I) (K : Grow m G (wr m .gl 3 x) G) : CtxOk (wr m .gl 3 x) G n E τ I where
  lt := h.lt
  inst := h.inst
  lt32 := h.lt32
  is i hi := (h.is i hi).imp K.is K.is
  val i hi := by rw [gl3_other (.inl (by decide))]; exact h.val i hi
  ty i hi := by rw [gl3_other (.inl (by decide))]; exact h.ty i hi
  vals i hi := by rw [gl3_other (.inl (by decide))]; exact h.vals i hi
  tys i hi := by rw [gl3_other (.inl (by decide))]; exact h.tys i hi

theorem lower (hI : Inv m G B) (hc : vsp m + c < 2 ^ 31) (S : SI (wr m .gl 3 (vsp m + c)) G B m' G' F sp) :
    SI m G B (wr m' .gl 3 (vsp m)) G' F sp ∧ Grow m' G' (wr m' .gl 3 (vsp m)) G' := by
  have U := up_start (F := F) hI hc
  obtain ⟨S', K⟩ := (U.step S.step).end hI
  refine ⟨⟨S', fun i hi => ?_, fun i h1 h2 h3 => ?_, (gl3_pairs.trans S.pairs).trans gl3_pairs, ?_, fun I t h => ?_⟩, K⟩
  · rw [gl3_other (.inl (by decide)), S.tc i hi, gl3_other (.inl (by decide))]
  · rw [gl3_other (.inl (by decide)), S.kept i h1 h2 h3, gl3_other (.inl (by decide))]
  · rw [gl3_other (.inr ⟨by decide, by decide⟩), S.me, gl3_other (.inr ⟨by decide, by decide⟩)]
  · exact gl3_seen S.step.inv hI.vsp (S.seen _ _ (gl3_seen hI (Nat.le_of_lt hc) h))

theorem spine_add (t e : Nat) : ∀ i, spine m (spine m t e) i = spine m t (e + i)
  | 0 => rfl
  | i + 1 => by rw [spine, spine_add t e i]; rfl

def Bits (B : Judge Φ) (m : Mem) (G : Ghost) (t x d : Nat) : Prop :=
  ∀ j < d, x.testBit j → ∀ f a, G.term (spine m t (d - 1 - j)) = some (.app f a) → ArgProof B f a

theorem Bits.next (h : Bits B m G t x (d + 1)) : Bits B m G t (x / 2 ^ 1) d := fun j hj hb f a ht =>
  h (j + 1) (Nat.succ_lt_succ hj) (by rwa [Nat.testBit_div_two_pow] at hb) f a (by rwa [show d + 1 - 1 - (j + 1) = d - 1 - j by omega])

theorem Bits.zero : Bits B m G t 0 d := fun j _ hb => by simp at hb

theorem bits_const {nm : Name} {us : List RawLevel} (hI : Inv m G B) (hI' : Inv m' G' B) (hc : Chain m t c)
    (hh : G.term (spine m t c) = some (.const nm us)) (hn : G'.name x = some nm) (h0 : rd m' .pr (rd m' .ci x) ≠ 0) :
    Bits B m G t (rd m' .pr (rd m' .ci x) % 2 ^ 48) c := by
  intro j hj hb f a ht ps vs w ρ hg
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff] at hb
  have hc' : Chain m (spine m t (c - 1 - j)) (j + 1) := fun e he => by rw [spine_add]; exact hc _ (by omega)
  obtain ⟨hh', as, h1, h2, h3, h4⟩ := spine_tree hI ht hc'
  rw [spine_add, show c - 1 - j + (j + 1) = c by omega, hh] at h1
  cases h1
  obtain ⟨f', a', e, -, h5⟩ := node_app (hI.terms _ _ ht) (hc _ (by omega))
  cases e
  have ej : j < as.length := by omega
  have ea : a = as[j] := by
    have := h4 j ej
    rw [argAt, show j + 1 - 1 - j = 0 by omega] at this
    exact Option.some.inj (h5.symm.trans this)
  rw [h3, close_apps] at hg
  have hg : w.Good ((Tree.const nm (us.map (·.subst ps vs))).apps (as.map fun a => (a.instL ps vs).close ρ 0)) := hg
  have := hI'.proofs x nm hn h0 j hb w (us.map (·.subst ps vs)) (as.map fun a => (a.instL ps vs).close ρ 0) hg
    (by rw [List.length_map]; exact ej)
  rw [List.getElem_map] at this
  rw [ea]; exact this

theorem ground_ok : ∀ k v d m, Runs (IP X) k .ground [v, d] m fun m' r => m' = m ∧ (r ≠ 0 → Ground m v) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro v d m
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h => wp_set ?_) fun _ => ?_))))))))))
    · evloc at h
      exact ⟨rfl, fun _ => .sort h⟩
    simp only [cntE]
    evloc
    have c12 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
    have v32 : rd m .vc v < 2 ^ 32 := rd_lt m _ _
    have start : ∀ a l, l 3 = cnt m v → l 4 = rd m .vc v → l 5 = 0 → l 7 = a → (a ≠ 0 → kind m v = 8 ∨ kind m v = 7) →
        wp (IP X) (fun _ => True) k (.loop (&5 ≺ &3 ⋏ .not (&7 ≐ #0)) (ifArg &3 &4 &5 6 ;; .call 7 .ground [&6, &1 ⊟ #1] ;; 5 ≔ &5 ⊞ #1) ;; 0 ≔ &7)
          (fun m' l => m' = m ∧ (l 0 ≠ 0 → Ground m v)) m l := by
      intro a l l3 l4 l5 l7 ha
      refine wp_seq (wp_loop (fun m' l => m' = m ∧ l 3 = cnt m v ∧ l 4 = rd m .vc v ∧ l 5 ≤ cnt m v ∧
        (l 7 ≠ 0 → (kind m v = 8 ∨ kind m v = 7) ∧ ∀ j < l 5, Ground m (arg m v j)))
        ⟨rfl, l3, l4, by omega, fun h => ⟨ha (l7 ▸ h), fun j hj => by omega⟩⟩ ?_ ?_)
      · rintro j hj _ l ⟨rfl, l3, l4, l5, h⟩ ⟨h1, h2⟩
        evloc at h1
        evloc at h2
        refine wp_seq (arg_eval (v := v) l3 l4 (by omega) (wp_seq (call_of (fun i hi => ih i (Nat.lt_of_lt_of_le hi hj) _ _ _) ?_)))
        rintro _ r ⟨rfl, hr⟩
        refine wp_set ⟨rfl, by evloc; exact l3, by evloc; exact l4, ?_, ?_⟩
        · evloc; omega
        · evloc
          rw [show (l 5 + 1) % 2 ^ 64 = l 5 + 1 by omega]
          refine fun h0 => ⟨(h h2).1, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact (h h2).2 i hi
          · exact hr h0
      · rintro _ l ⟨rfl, l3, l4, l5, h⟩ h1
        refine wp_set ⟨rfl, ?_⟩
        evloc
        intro h0
        obtain ⟨h2, h3⟩ := h h0
        refine .node h2 fun j hj => h3 j (Nat.lt_of_lt_of_le hj ?_)
        by_contra h4
        exact h1 ⟨by evloc; omega, by evloc; exact h0⟩
    refine wp_seq (wp_when (fun h => wp_set (start 1 _ ?_ ?_ ?_ ?_ fun _ => ?_)) fun _ => start 0 _ ?_ ?_ ?_ ?_ fun h => absurd rfl h)
    all_goals first | rfl | (evloc at h; exact h.1)

structure At (m₀ : Mem) (G₀ : Ghost) (B : Judge Φ) [Stat B] [Tabs B] (n : Nat) (E τ : Nat → Nat) (I sp V : Nat) (f : Tree) (m : Mem)
    (G : Ghost) (t s g J q : Nat) (E₂ : Nat → Nat) (ss : Tree) (l : Loc) : Prop where
  si : SI m₀ G₀ B m G (n + 1) sp
  l0 : l 0 = t
  l1 : l 1 = n + 1
  l2 : l 2 = sp
  l3 : l 3 = V
  l7 : l 7 = s
  l8 : l 8 = g
  l9 : l 9 = J
  l10 : l 10 = q
  mode : q = 2 ∨ q = 1
  le : sp ≤ g
  term : G.term s = some ss
  frame : TyFrame m G g ss.reads E₂ J
  got : Got m G B n E τ I f fun N => FnAt m G N ss E₂ J q
  kept : l 16 ≠ 0 → q = 1 ∧ Is m (l 16) ∧ Ground m (l 16) ∧ Got m G B n E τ I f fun _ => ArrTy m G (l 16) (lamsOf ss)

theorem Got.arr {c₀ : Nat} (S : SI m G B m' G' F sp) (hI : Inv m G B) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n) (hx : Is m x)
    (h : Got m G B n E τ I tt fun _ => ArrTy m G x c₀) : Got m' G' B n E τ I tt fun _ => ArrTy m' G' x c₀ :=
  h.step S hI c hr fun _ _ _ h => h.fwd S.step.grow hI.vals hx

variable (O : Outs B X)
include O

theorem marks_SI (hI : Inv m G B) {r u : Nat} {e : Exp} {a : Nat} {l : Loc}
    (he : ∀ m' v w, e.eval m' (set (set l r v) u w) = a ∧ e.eval m' (set l r v) = a)
    (he' : e.eval m l = a) (ha : (G.name a).isSome)
    (hQ : ∀ m' G' l', SI m G B m' G' F sp → rd m' .pr (rd m' .ci a) ≠ 0 →
      l' r = rd m' .pr (rd m' .ci a) → (∀ y, y ≠ r → y ≠ u → l' y = l y) → Q m' l') :
    wp (IP X) (fun _ => True) k (mkcappP.proofs r e u) Q m l := by
  refine wp_seq (wp_set (wp_when (fun h => wp_seq (call_of (R := fun m' _ => ∃ G', SI m G B m' G' F sp ∧
    rd m' .pr (rd m' .ci a) ≠ 0) (fun j hj => ?_) fun m' x ⟨G', S, h2⟩ => wp_set ?_)) fun h => ?_))
  · simp only [List.map_cons, List.map_nil, (he _ _ 0).2]
    refine wp_mono (((O.outside j).marks m G a hI ha).apart O.spares) ?_
    rintro m' l ⟨⟨G', S, h⟩, a⟩
    exact ⟨G', .all S a, h⟩
  · evloc [he'] at h
    refine hQ m' G' _ S h2 ?_ (fun y h3 h4 => by simp only [set, h3, h4, ite_false])
    evloc [he', (he _ _ _).1]
  · evloc [he'] at h
    refine hQ m G _ (.refl hI _ _) h ?_ (fun y h3 _ => by simp only [set, h3, ite_false])
    evloc [he']

theorem headTy_wp {m₁ : Mem} {G₁ : Ghost} {V : Nat} (A : At m₁ G₁ B n E τ I sp V f m G t s g J q E₂ ss l) (c₁ : CtxOk m₁ G₁ n E τ I)
    (hr : ∀ i, f.reads i → i < n) (hQ : ∀ m' G' r l', SI m G B m' G' (n + 1) g → Is m' r →
      (CtxOk m' G' n E τ I ∧ Got m' G' B n E τ I f fun N => HasTy m' G' N r) → l' 12 = r → (∀ y, y ≠ 12 → l' y = l y) → Q m' l') :
    wp (IP X) (fun _ => True) k typeHere Q m l := by
  have hI := A.si.step.inv
  have c₀ := c₁.step A.si (Nat.le_refl _)
  refine wp_ite (fun _ => typeAt_wp O.toOuts0 (fun j _ => O.typeof j) (Nat.le_of_lt c₁.lt) (got_lasts hr) hI A.l7 A.l8 A.l9 A.l10 (by decide)
    A.mode A.term A.frame ⟨c₀, A.got⟩ hQ) fun h => wp_set ?_
  evloc [A.l7, not_or] at h
  evloc
  obtain ⟨-, i, p, g⟩ := A.kept h.1
  have h0 : lamsOf ss = 0 := by
    cases ss with
    | lam D C => cases (hI.terms s _ A.term).node with | lam h' _ => exact absurd h' h.2
    | _ => rfl
  rw [h0] at g
  exact hQ m G _ _ (.refl hI _ _) i ⟨c₀, g.1, fun N hN => (g.2 N hN).imp fun _ _ _ h => h.has (O.hosts.get hI.tabs) hI.vals i p⟩ (by evloc)
    fun y hy => by simp only [set, hy, ite_false]

theorem due_wp {m₁ : Mem} {G₁ : Ghost} {V : Nat} (A : At m₁ G₁ B n E τ I sp V f m G t s g J q E₂ ss l) (hs : border ≤ sp)
    (c₁ : CtxOk m₁ G₁ n E τ I) (hr : ∀ i, f.reads i → i < n)
    (hQ : ∀ m' G' s g J q E₂ D C l', At m₁ G₁ B n E τ I sp V f m' G' t s g J q E₂ (if q = 2 then .pi D C else .lam D C) l' →
      rd m' .nd s / 2 ^ 62 = q → (∀ y, y < 7 ∨ y = 11 ∨ 12 < y ∧ y ≠ 16 → l' y = l y) → Q m' l') :
    wp (IP X) (fun _ => True) k (when (.not (.shr 62 (L .nd &7) ≐ &10)) (typeHere ;; 16 ≔ #0 ;; openFn 12 7 8 9 10)) Q m l := by
  have hI := A.si.step.inv
  have le := Nat.le_refl (n + 1)
  have c₀ := c₁.step A.si le
  have hg := Nat.le_trans hs A.le
  refine wp_when (fun _ => wp_seq ?_) fun h => ?_
  · refine headTy_wp O A c₁ hr ?_
    intro m₂ G₂ r l₂ S₂ i₂ g₂ e12 e₂
    refine wp_seq (wp_set ?_)
    evloc
    refine openFn_wp O.toOuts0 (Nat.le_of_lt c₁.lt) (got_lasts hr) S₂.step.inv (by evloc; exact e12) (by evloc; exact (e₂ 8 (by decide)).trans A.l8) i₂ (by decide) (by decide) hg A.frame.hi g₂ ?_
    intro m₃ G₃ s₃ g₃ J₃ q₃ E₃ D C l₃ S₃ lt U a7 a8 a9 a10 e₃
    have e : ∀ y, y < 7 ∨ y = 11 ∨ 12 < y ∧ y ≠ 16 → l₃ y = l y := fun y hy =>
      (e₃ y (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((show set l₂ 16 0 y = l₂ y by simp only [set, show y ≠ 16 by omega, ite_false]).trans (e₂ y (by omega)))
    have e0 : l₃ 16 = 0 := (e₃ 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rfl
    refine hQ m₃ G₃ s₃ g₃ J₃ q₃ E₃ D C l₃ ⟨A.si.trans (S₂.trans S₃ le (Nat.le_refl g)) le A.le, ?_, ?_, ?_, ?_, a7, a8, a9, a10,
      U.mode, Nat.le_of_lt (Nat.lt_of_le_of_lt A.le lt), U.term, U.frame, U.got.2, fun h => absurd e0 h⟩ U.node e
    · exact (e 0 (by decide)).trans A.l0
    · exact (e 1 (by decide)).trans A.l1
    · exact (e 2 (by decide)).trans A.l2
    · exact (e 3 (by decide)).trans A.l3
  · evloc [A.l7, A.l10, Classical.not_not] at h
    obtain ⟨-, N⟩ := (O.hosts.get hI.tabs).term s ss A.term
    have T := hI.terms s ss A.term
    rcases A.mode with e | e
    · obtain ⟨D, C, e', -⟩ := node_pi T N (h.trans e)
      have e' : ss = if q = 2 then .pi D C else .lam D C := by rw [ite_eq_left e]; exact e'
      exact hQ m G s g J q E₂ D C l (e' ▸ A) h fun _ _ => rfl
    · obtain ⟨D, C, e', -⟩ := node_lam T N (h.trans e)
      have e' : ss = if q = 2 then .pi D C else .lam D C := by rw [ite_eq_right (by omega)]; exact e'
      exact hQ m G s g J q E₂ D C l (e' ▸ A) h fun _ _ => rfl

def argStep : Stmt := 6 ≔ L .nd &7 ;; against &13 (L .nd &13) &1 (fnE &6) &8 &9 12 12 ;; 7 ≔ argE &6 ;;
      .ite (reads0 (L .mk &7)) (.ite (.low 1 &11 ≐ #0) (fetch 14 12 &13 &1 me &8) (14 ≔ #1))
        (14 ≔ #0) ;;
      need (&8 ≺ #(2 ^ 30)) ;; .call 15 .scope [scopeOf &8, &14] ;; .store .cx &8 (cell &15 &14) ;;
      8 ≔ &8 ⊞ #1 ;; 11 ≔ .shr 1 &11

theorem argStep_wp (ih : ∀ j < k, Infers B (IP X) j) {m₁ : Mem} {G₁ : Ghost} {V a₀ : Nat} {D C : Tree}
    (A : At m₁ G₁ B n E τ I sp V f m G t s g J q E₂ (if q = 2 then .pi D C else .lam D C) l) (hn : rd m .nd s / 2 ^ 62 = q)
    (hs : border ≤ sp) (c₁ : CtxOk m₁ G₁ n E τ I) (hme : rd m₁ .gl 9 = I) (hr : ∀ i, (Tree.app f a).reads i → i < n)
    (hat : (Tree.app f a).atoms = ∅) (l13 : l 13 = a₀) (ha : G.term a₀ = some a) (l11 : l 11 = x)
    (hx : x.testBit 0 → ArgProof B f a)
    (hQ : ∀ m' G' s g J q E₂ ss l', At m₁ G₁ B n E τ I sp V (.app f a) m' G' t s g J q E₂ ss l' →
      l' 4 = l 4 → l' 11 = x / 2 ^ 1 → Q m' l') :
    wp (IP X) (fun _ => True) k argStep Q m l := by
  obtain ⟨S, l0, l1, l2, l3, l7, l8, l9, l10, mode, hle, term, F, got, kept⟩ := A
  have hI := S.step.inv
  have le := Nat.le_refl (n + 1)
  have rf := Nat.le_refl g
  have c₀ := c₁.step S le
  have lo := F.lo
  have hi := F.hi
  have ra : ∀ i, a.reads i → i < n := fun i h => hr i (.inr h)
  have rf' : ∀ i, f.reads i → i < n := fun i h => hr i (.inl h)
  have hat' : f.atoms = ∅ ∧ a.atoms = ∅ := Set.union_empty_iff.mp hat
  obtain ⟨-, N⟩ := (O.hosts.get hI.tabs).term s _ term
  have T := hI.terms s _ term
  obtain ⟨hD, hC⟩ : G.term (fnOf (rd m .nd s)) = some D ∧ G.term (argOf (rd m .nd s)) = some C := by
    rcases mode with rfl | rfl
    · obtain ⟨D', C', e, h1, h2⟩ := node_pi T N hn; cases e; exact ⟨h1, h2⟩
    · obtain ⟨D', C', e, h1, h2⟩ := node_lam T N hn; cases e; exact ⟨h1, h2⟩
  have rd1 : ∀ i, D.reads i → (if q = 2 then Tree.pi D C else .lam D C).reads i := fun i h => by split <;> exact .inl h
  have rd2 : ∀ i, C.reads (i + 1) → (if q = 2 then Tree.pi D C else .lam D C).reads i := fun i h => by split <;> exact .inr h
  refine wp_seq (wp_set (wp_seq (against_wp O ih hI ha ra (S.me.trans hme) c₀ hD (F.mono rd1)
    (by simp only [fnE]; evloc; rw [l7]; exact ⟨rfl, l8, l9⟩) (fun m' _ h => by evloc; rw [l13, h]; exact ⟨rfl, rfl, l1, l8⟩) ?_)))
  intro m₂ G₂ _ _ S₂ g₂
  have I₂ := S₂.step.inv
  have c₂ := c₀.step S₂ le
  have t₂ := S₂.step.grow.ghost.term
  have F₂ := F.step S₂ rf
  have TC := I₂.terms _ _ (t₂ ▸ hC)
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₃ l₃ => ∃ G₃ y, SI m₂ G₂ B m₃ G₃ (n + 1) g ∧ (C.reads 0 → Is m₃ y) ∧ y < 2 ^ 32 ∧
    ArgVal m₃ G₃ B f a C E I y ∧ l₃ 14 = y ∧ l₃ 7 = argOf (rd m .nd s) ∧ ∀ i, i ≠ 7 → i ≠ 6 → i ≠ 12 → i ≠ 14 → l₃ i = l i) ?_ ?_)))
  · have e7 : ∀ m' (l' : Loc), l' 6 = rd m .nd s → (argE &6).eval m' l' = argOf (rd m .nd s) := fun m' l' h => by
      simp only [argE]; evloc; rw [h]; rfl
    refine wp_ite (fun _ => wp_ite (fun h => ?_) fun h => wp_set ?_) fun h => wp_set ?_
    · refine wp_fetch (fun j _ => eval_call O.toOuts0 I₂ (t₂ ▸ ha) ra c₂ (Nat.le_of_lt lo) hi j)
        (fun h => ⟨G₂, .refl I₂ _ _, eval_var I₂ (t₂ ▸ ha) (c₂.frame ra) (Nat.le_trans (Nat.le_of_lt c₂.lt) (by decide : border ≤ 2 ^ 31)) h⟩) (by evloc; exact l13) (fun v => by
        simp only [me]; evloc; rw [l13, l1, l8, S₂.me, S.me, hme]) ?_
      rintro m₃ y v ⟨G₃, S₃, h₃⟩
      refine ⟨G₃, y, S₃, fun _ => h₃.1, S₃.step.inv.lt32 h₃.1, fun _ => .inl h₃, by evloc, ?_, fun i h1 h2 h3 h4 => ?_⟩
      · evloc; rw [l7]; exact e7 _ _ (by evloc)
      · simp only [set, h1, h2, h3, h4, ite_false]
    · refine ⟨G₂, 1, .refl I₂ _ _, fun _ => ⟨by decide, I₂.blank.1⟩, by decide, fun _ => .inr ⟨I₂.blank.2.1, hx ?_⟩, by evloc, ?_,
        fun i h1 h2 h3 h4 => ?_⟩
      · evloc at h
        rw [l11] at h
        rw [Nat.testBit_zero, decide_eq_true_iff]; omega
      · evloc; rw [l7]; exact e7 _ _ (by evloc)
      · simp only [set, h1, h2, h3, h4, ite_false]
    · have no := reads0_not h TC (by evloc; rw [l7]; exact congrArg _ (e7 _ _ (by evloc)))
      refine ⟨G₂, 0, .refl I₂ _ _, fun h => absurd h no, by decide, fun h => absurd h no, by evloc, ?_, fun i h1 h2 h3 h4 => ?_⟩
      · evloc; rw [l7]; exact e7 _ _ (by evloc)
      · simp only [set, h1, h2, h3, h4, ite_false]
  rintro m₃ l₃ ⟨G₃, y, S₃, iy, y32, hy, e14, e7, e₃⟩
  have I₃ := S₃.step.inv
  have F₃ := F₂.step S₃ rf
  have e8 := (e₃ 8 (by decide) (by decide) (by decide) (by decide)).trans l8
  refine wp_seq (wp_need fun h30 => ?_)
  evloc at h30
  rw [e8] at h30
  obtain ⟨E', h5, h5'⟩ := F₃.frame.top
  have e1 : (g + 2 ^ 64 - 1) % 2 ^ 64 = g - 1 := by omega
  have e2 : (g + 1) % 2 ^ 64 = g + 1 := by omega
  refine wp_seq (call_eq (fun j _ => scope_call O.toOuts0 I₃ h5 y32 j) (by simp only [scopeOf]; evloc; rw [e8, e1, e14]) ?_)
  rintro m₄ r ⟨G₄, S₄, r32, h6⟩
  have S₄ := S₄ (n + 1) g
  obtain ⟨S₅, F₅⟩ := (F₃.step S₄ rf).bind (n := n) (M' := C.reads) S₄.step.inv r32 y32 h6 h5'
    (fun h => S₄.step.grow.is (iy h)) rd2 h30 c₀.lt
  refine wp_seq (wp_store ?_)
  simp only [cell]
  evloc
  rw [e8, e14, (cell_eval r32 y32).1]
  have S₄₅ := S₄.trans S₅ le rf
  have S₃₅ := S₃.trans S₄₅ le rf
  have S₂₅ := S₂.trans S₃₅ le rf
  have t₅ := S₂₅.step.grow.ghost.term
  have got' : Got (wr m₄ .cx g (r * 2 ^ 32 + y)) G₄ B n E τ I (.app f a) fun N => FnAt (wr m₄ .cx g (r * 2 ^ 32 + y)) G₄ N C (pushN y E₂) J q := by
    have gf := got.fnAt S₂₅ hI c₀ rf' F
    have ga := g₂.step S₃₅ I₂ c₂ ra (P' := fun N => HasAll N (Cl (wr m₄ .cx g (r * 2 ^ 32 + y)) G₄ D E₂ J)) fun N W s h =>
      h.sub fun T hT => (F₂.mono rd1).back S₃₅ I₂ hT
    have hy' : ArgVal (wr m₄ .cx g (r * 2 ^ 32 + y)) G₄ B f a C E I y := fun h0 => (hy h0).imp
      (fun h => h.step S₄₅ I₃ (c₂.step S₃ le) ra) fun ⟨h1, h2⟩ => ⟨(S₄₅.step.grow.kind (iy h0)).trans h1, h2⟩
    exact ⟨Stat.app gf.1 ga.1, fun N hN => jd_app hat mode (gf.2 N hN) (ga.2 N hN) hy'⟩
  refine wp_seq (wp_set (wp_set (hQ _ G₄ _ (g + 1) J q _ C _ ⟨S.trans S₂₅ le hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mode, by omega, t₅ ▸ hC, F₅, got', ?_⟩
    ?_ ?_)))
  · evloc; exact (e₃ 0 (by decide) (by decide) (by decide) (by decide)).trans l0
  · evloc; exact (e₃ 1 (by decide) (by decide) (by decide) (by decide)).trans l1
  · evloc; exact (e₃ 2 (by decide) (by decide) (by decide) (by decide)).trans l2
  · evloc; exact (e₃ 3 (by decide) (by decide) (by decide) (by decide)).trans l3
  · evloc; exact e7
  · evloc; rw [e8, e2]
  · evloc; exact (e₃ 9 (by decide) (by decide) (by decide) (by decide)).trans l9
  · evloc; exact (e₃ 10 (by decide) (by decide) (by decide) (by decide)).trans l10
  · evloc
    rw [e₃ 16 (by decide) (by decide) (by decide) (by decide)]
    intro h
    obtain ⟨rfl, i, p, ga⟩ := kept h
    exact ⟨rfl, S₂₅.step.grow.is i, p.fwd S₂₅.step.grow hI.vals i, got'.1, fun N hN => jd_arrApp ((ga.arr S₂₅ hI c₀ rf' i).2 N hN)
      ((got'.2 N hN).imp fun _ _ _ ⟨_, _, h⟩ => h.typed)⟩
  · evloc; exact e₃ 4 (by decide) (by decide) (by decide) (by decide)
  · evloc; rw [e₃ 11 (by decide) (by decide) (by decide) (by decide), l11]

theorem args_wp (ih : ∀ j < k, Infers B (IP X) j) {m₁ : Mem} {V : Nat} (hI : Inv m₀ G B) (hV : V = vsp m₀) (hc : V + c < 2 ^ 31)
    (e₁ : m₁ = wr m₀ .gl 3 (V + c)) (hs : border ≤ sp)
    (cells : ∀ j < c, rd m₁ .st (V + j) = argOf (rd m₀ .nd (spine m₀ t j))) (hch : Chain m₀ t c)
    (ht : G.term t = some tt) (hr : ∀ i, tt.reads i → i < n) (hat : ∀ t tt, G.term t = some tt → tt.atoms = ∅)
    (c₁ : CtxOk m₁ G n E τ I) (hme : rd m₁ .gl 9 = I)
    (ht₀ : G.term (spine m₀ t c) = some f) (hx : Bits B m₀ G t x c) (A : At m₁ G B n E τ I sp V f m G' t s g J q E₂ ss l) (l4 : l 4 = c)
    (l11 : l 11 = x) :
    wp (IP X) (fun _ => True) k (.loop (.not (&4 ≐ #0)) (4 ≔ &4 ⊟ #1 ;; 13 ≔ L .st (&3 ⊞ &4) ;;
        when (.not (.shr 62 (L .nd &7) ≐ &10)) (typeHere ;; 16 ≔ #0 ;; openFn 12 7 8 9 10) ;; argStep) ;;
      typeHere ;; .store .gl #3 &3 ;; 0 ≔ &12)
      (fun m' l => ∃ G', SI m₀ G B m' G' (n + 1) sp ∧ Is m' (l 0) ∧ Got m' G' B n E τ I tt fun N => HasTy m' G' N (l 0)) m l := by
  have le := Nat.le_refl (n + 1)
  have sub : ∀ d ≤ c, ∀ f, G.term (spine m₀ t d) = some f → ∀ i, f.reads i → i < n := fun d hd f hf i hi => by
    obtain ⟨hh, as, h1, -, rfl, -⟩ := spine_tree hI ht (c := d) fun e he => hch e (Nat.lt_of_lt_of_le he hd)
    cases h1.symm.trans hf
    exact hr i (reads_apps_of as _ (.inl hi))
  refine wp_seq (wp_loop (fun m l => ∃ d G' s g J q E₂ ss f, d ≤ c ∧ G.term (spine m₀ t d) = some f ∧ Bits B m₀ G t (l 11) d ∧
    At m₁ G B n E τ I sp V f m G' t s g J q E₂ ss l ∧ l 4 = d) ⟨c, G', s, g, J, q, E₂, ss, f, Nat.le_refl _, ht₀, l11 ▸ hx, A, l4⟩ ?_ ?_)
  · rintro k' hk m l ⟨d, G', s, g, J, q, E₂, ss, f, hd, hf, hx, A, l4⟩ h0
    evloc at h0
    rw [l4] at h0
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain ⟨tt', ht'⟩ : ∃ a, G.term (spine m₀ t d) = some a := by
      obtain ⟨hh, _, h1, _⟩ := spine_tree hI ht (c := d) fun e he => hch e (by omega)
      exact ⟨hh, h1⟩
    obtain ⟨f', a, rfl, h1, h2⟩ := node_app (hI.terms _ _ ht') (hch d (by omega))
    cases h1.symm.trans hf
    have es : (d + 1 + 2 ^ 64 - 1) % 2 ^ 64 = d := by omega
    have ev : (V + d) % 2 ^ 64 = V + d := by omega
    have hcell : rd m .st (V + d) = argOf (rd m₀ .nd (spine m₀ t d)) := by
      rw [A.si.step.st _ (by rw [e₁, vsp, gl3 (by omega) (by decide)]; simp only [ite_true]; omega)]
      exact cells d (by omega)
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
    refine due_wp O (V := V) (t := t) (s := s) (g := g) (J := J) (q := q) (E₂ := E₂) (ss := ss) (G := G') ?_ hs c₁ (fun i hi => sub d (by omega) _ ht' i (.inl hi)) ?_
    · exact { A with
        l0 := by evloc; exact A.l0
        l1 := by evloc; exact A.l1
        l2 := by evloc; exact A.l2
        l3 := by evloc; exact A.l3
        l7 := by evloc; exact A.l7
        l8 := by evloc; exact A.l8
        l9 := by evloc; exact A.l9
        l10 := by evloc; exact A.l10
        kept := by evloc; exact A.kept }
    intro m₂ G₂ s₂ g₂ J₂ q₂ E₃ D C l₂ A₂ hn₂ e₂
    refine argStep_wp O (fun j hj => ih j (Nat.lt_of_lt_of_le hj hk)) (a₀ := argOf (rd m₀ .nd (spine m₀ t d))) (x := l 11) A₂ hn₂ hs c₁ hme
      (sub d (by omega) _ ht') (hat _ _ ht') ?_ (A₂.si.step.grow.ghost.term ▸ h2) ?_ (fun h => hx 0 (by omega) h _ _ (by simpa using ht')) ?_
    · rw [e₂ 13 (by decide)]; evloc; rw [A.l3, l4, es, ev]; exact hcell
    · rw [e₂ 11 (by decide)]; evloc
    · intro m₃ G₃ s₃ g₃ J₃ q₃ E₄ ss₃ l₃ A₃ a4 a11
      refine ⟨d, G₃, s₃, g₃, J₃, q₃, E₄, ss₃, _, by omega, ht', a11 ▸ hx.next, A₃, ?_⟩
      rw [a4, e₂ 4 (by decide)]; evloc; rw [l4, es]
  · rintro m l ⟨d, G', s, g, J, q, E₂, ss, f, hd, hf, hx, A, l4⟩ h0
    evloc at h0
    rw [l4, Classical.not_not] at h0
    subst h0
    cases hf.symm.trans ht
    have c₀ := c₁.step A.si le
    refine wp_seq (headTy_wp O A c₁ hr ?_)
    intro m₂ G₂ r l₂ S₂ i₂ g₂ e12 e₂
    have T := A.si.trans S₂ le A.le
    subst hV e₁
    obtain ⟨S, K⟩ := lower hI hc T
    refine wp_seq (wp_store (wp_set ⟨G₂, ?_⟩))
    evloc
    rw [e₂ 3 (by decide), A.l3, e12]
    obtain ⟨c₂, g₂⟩ := g₂
    exact ⟨S, K.is i₂, gl3_seen S₂.step.inv hI.vsp g₂.1, fun N hN => (g₂.2 N hN).fwd K S₂.step.inv.vals gl3_pairs c₂.inst
      (fun i hi => c₂.is i (hr i hi)) fun _ _ h => h.fwd K S₂.step.inv.vals i₂⟩

def HeadOk (m₀ m₁ : Mem) (G : Ghost) (B : Judge Φ) [Stat B] [Tabs B] (n : Nat) (E τ : Nat → Nat) (I sp t c : Nat) (hh : Tree)
    (m : Mem) (l : Loc) : Prop :=
  ∃ G' s g J q E₂ ss, At m₁ G B n E τ I sp (vsp m₀) hh m G' t s g J q E₂ ss l ∧ l 4 = c ∧ Bits B m₀ G t (l 11) c

theorem head_const {m₁ : Mem} {h : Nat} {nm : Name} {us : List RawLevel} (hI : Inv m₀ G B) (I₁ : Inv m₁ G B)
    (c₁ : CtxOk m₁ G n E τ I) (hme : rd m₁ .gl 9 = I) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) (hch : Chain m₀ t c) (eh : h = spine m₀ t c)
    (hh : G.term h = some (.const nm us)) (h50 : rd m₁ .nd h / 2 ^ 58 = 50) (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = sp)
    (l3 : l 3 = vsp m₀) (l4 : l 4 = c) (l5 : l 5 = h) (l6 : l 6 = rd m₁ .nd h) (l8 : l 8 = sp) (l10 : l 10 = 2) (l16 : l 16 = 0) :
    wp (IP X) (fun _ => True) k (.call 9 .see [&5] ;; .call 9 .levels [listE &6, me] ;; .call 9 .conty [idxE &6, &9] ;;
      7 ≔ L .ct (L .ci (idxE &6)) ;; .call 15 .instkey [&9] ;; need (&8 ≺ #(2 ^ 30)) ;; .store .cx &8 (cell &15 #0) ;;
      8 ≔ &8 ⊞ #1 ;; mkcappP.proofs 11 (idxE &6) 12 ;; 11 ≔ .low 48 &11) (HeadOk m₀ m₁ G B n E τ I sp t c (.const nm us)) m₁ l := by
  have hF := c₁.lt
  have le := Nat.le_refl (n + 1)
  have rf := Nat.le_refl sp
  obtain ⟨nm', us', e, hn, hu⟩ := node_const (I₁.terms _ _ hh) h50
  cases e
  obtain ⟨⟨ps, ls⟩, hin⟩ := Option.isSome_iff_exists.mp c₁.inst
  have id31 : idxOf (rd m₁ .nd h) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  refine wp_seq (call_eq (fun j _ => (O.help j).see m₁ G h _ I I₁ hh hme c₁.inst (.inl h50)) (by evloc; rw [l5]) ?_)
  rintro m₂ _ ⟨G₂, S₂, s₂⟩
  have S₂ := S₂ (n + 1) sp
  have s₂ := s₂ fun _ _ _ e => by cases e
  have K₂ := S₂.step.grow
  refine wp_seq (call_eq (fun j _ => ((O.outside j).levels m₂ G₂ _ I us ps ls S₂.step.inv (K₂.ghost.list hu) (K₂.ghost.inst hin)).apart O.spares)
    (by simp only [listE, me]; evloc; rw [l6, S₂.me, hme]) ?_)
  rintro m₃ r ⟨⟨G₃, S₃, r32, vs, hvs, hcon⟩, a₃⟩
  have S₃ := SI.all (F := n + 1) (sp := sp) S₃ a₃
  have K₃ := S₃.step.grow
  refine wp_seq (call_eq (fun j _ => ((O.help j).conty m₃ G₃ _ r nm vs S₃.step.inv (hcon _ _ (K₂.ghost.name hn)) id31 r32).apart O.spares)
    (by simp only [idxE]; evloc; rw [l6]; rfl) ?_)
  rintro m₄ J ⟨⟨G₄, cps, A, S₄, J32, hJ, hl, hty, hA, hcl⟩, a₄⟩
  have S₄ := SI.all (F := n + 1) (sp := sp) S₄ a₄
  refine wp_seq (wp_set (wp_seq (call_eq (fun j _ => ((O.outside j).instkey m₄ G₄ J S₄.step.inv (by rw [hJ]; rfl)).apart O.spares)
    (by evloc) ?_)))
  rintro m₅ j ⟨⟨G₅, E', S₅, hj⟩, a₅⟩
  have S₅ := SI.all (F := n + 1) (sp := sp) S₅ a₅
  have I₅ := S₅.step.inv
  have j32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt (I₅.hist _ _ hj).2.1 I₅.ser
  refine wp_seq (wp_need fun h30 => wp_seq (wp_store (wp_seq (wp_set (wp_seq ?_)))))
  evloc at h30
  rw [l8] at h30
  simp only [cell]
  evloc
  have z32 : 0 < 2 ^ 32 := by decide
  rw [l8, (cell_eval j32 z32).1]
  have S₆ : SI m₅ G₅ B (wr m₅ .cx sp (j * 2 ^ 32 + 0)) G₅ (n + 1) sp := cx_SI I₅ (by omega) (by omega) (.inr rf)
  have T := (S₂.trans S₃ le rf).trans (S₄.trans (S₅.trans S₆ le rf) le rf) le rf
  have T₂ := S₃.trans (S₄.trans (S₅.trans S₆ le rf) le rf) le rf
  have e1 : (sp + 1) % 2 ^ 64 = sp + 1 := by omega
  have top : rd (wr m₅ .cx sp (j * 2 ^ 32 + 0)) .cx sp = j * 2 ^ 32 + 0 := by
    rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt (cell_eval j32 z32).2.2.2
  have F : TyFrame (wr m₅ .cx sp (j * 2 ^ 32 + 0)) G₅ (sp + 1) A.reads E' J :=
    ⟨⟨Nat.succ_pos _, fun i hi => absurd hi (hcl i), E', by
      rw [Nat.add_sub_cancel, top, (cell_back z32).1]; exact hj, fun _ _ => rfl⟩, fun i hi => absurd hi (hcl i), J32,
      Nat.lt_succ_of_le hs, by omega⟩
  have hn₆ := T.step.grow.ghost.name hn
  have ev : ∀ (m' : Mem) (l' : Loc), l' 6 = rd m₁ .nd h → (idxE &6).eval m' l' = idxOf (rd m₁ .nd h) := fun m' l' e => by
    simp only [idxE]; evloc; rw [e]; rfl
  refine marks_SI O (F := n + 1) (sp := sp + 1) (a := idxOf (rd m₁ .nd h)) T.step.inv (fun m' v w => ⟨ev _ _ (by evloc; exact l6), ev _ _ (by evloc; exact l6)⟩)
    (ev _ _ (by evloc; exact l6)) (by rw [hn₆]; rfl) fun m₇ G₇ l₇ S₇ hpr e11 e₇ => wp_set ?_
  have K₇ := S₇.step.grow
  have Z := T.trans S₇ le (Nat.le_succ sp)
  have F₇ := F.step S₇ (Nat.le_refl _)
  have e : ∀ y, y ≠ 11 → y ≠ 12 → l₇ y = _ := e₇
  refine ⟨G₇, rd m₄ .ct (rd m₄ .ci (idxOf (rd m₁ .nd h))), sp + 1, J, 2, E', A, ⟨Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl rfl, Nat.le_succ sp, ?_, F₇, ?_, ?_⟩, ?_, ?_⟩
  · evloc; rw [e 0 (by decide) (by decide)]; evloc; exact l0
  · evloc; rw [e 1 (by decide) (by decide)]; evloc; exact l1
  · evloc; rw [e 2 (by decide) (by decide)]; evloc; exact l2
  · evloc; rw [e 3 (by decide) (by decide)]; evloc; exact l3
  · evloc; rw [e 7 (by decide) (by decide)]; evloc
    exact congrArg (fun a => rd m₄ .ct (rd m₄ .ci a)) (ev _ _ (by evloc; exact l6))
  · evloc; rw [e 8 (by decide) (by decide)]; evloc; exact e1
  · evloc; rw [e 9 (by decide) (by decide)]; evloc
  · evloc; rw [e 10 (by decide) (by decide)]; evloc; exact l10
  · exact K₇.ghost.term ▸ (S₅.trans S₆ le rf).step.grow.ghost.term ▸ hA
  · refine ⟨S₇.seen _ _ (T₂.seen _ _ s₂), fun N _ => jd_const O.const (Z.step.grow.ghost.inst hin) hvs hty hl hcl ?_⟩
    exact K₇.ghost.inst ((S₅.trans S₆ le rf).step.grow.ghost.inst hJ)
  · evloc; rw [e 16 (by decide) (by decide)]; evloc; exact fun h => absurd l16 h
  · evloc; rw [e 4 (by decide) (by decide)]; evloc; exact l4
  · evloc; rw [e11]
    exact bits_const hI S₇.step.inv hch (eh ▸ hh) (K₇.ghost.name hn₆) hpr

theorem head_other (ih : ∀ j < k, Infers B (IP X) j) {m₁ : Mem} {h : Nat} {hh : Tree} (I₁ : Inv m₁ G B)
    (c₁ : CtxOk m₁ G n E τ I) (hme : rd m₁ .gl 9 = I) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (ht : G.term h = some hh) (hr : ∀ i, hh.reads i → i < n) (l0 : l 0 = t) (l1 : l 1 = n + 1) (l2 : l 2 = sp)
    (l3 : l 3 = vsp m₀) (l4 : l 4 = c) (l5 : l 5 = h) (l6 : l 6 = rd m₁ .nd h) (l8 : l 8 = sp) (l11 : l 11 = 0) (l16 : l 16 = 0) :
    wp (IP X) (fun _ => True) k (.ite (.shr 62 &6 ≐ #1)
      (.call 16 .lamok [&5, &1, &2] ;; .call 12 .eval [&5, &1, me, &2] ;; enterAt 12 7 8 9 6 ;; 10 ≔ #1 ;;
        .ite (&7 ≐ &5) (.call 15 .ground [&16, #3] ;; when (&15 ≐ #0) (16 ≔ #0)) (16 ≔ #0))
      (.call 12 .infer [&5, &1, &2] ;; openFn 12 7 8 9 10)) (HeadOk m₀ m₁ G B n E τ I sp t c hh) m₁ l := by
  have hF := c₁.lt
  have le := Nat.le_refl (n + 1)
  have rf := Nat.le_refl sp
  refine wp_ite (fun _ => ?_) fun _ => ?_
  · refine wp_seq (call_eq (fun j hj => (ih j hj).lamok m₁ G h hh n E τ I sp I₁ ht hr hme c₁ hs hsp) (by evloc; rw [l5, l1, l2]) ?_)
    rintro m₂ w ⟨G₂, S₂, g₂, iw, pw⟩
    have I₂ := S₂.step.inv
    have c₂ := c₁.step S₂ le
    refine wp_seq (call_eq (fun j _ => eval_call O.toOuts0 I₂ (S₂.step.grow.ghost.term ▸ ht) hr c₂ hs hsp j)
      (by simp only [me]; evloc; rw [l5, l1, l2, S₂.me, hme]) ?_)
    rintro m₃ v ⟨G₃, S₃, h₃⟩
    have I₃ := S₃.step.inv
    have c₃ := c₂.step S₃ le
    refine wp_seq (enterAt_wp O.toOuts0 (sp := sp) (F := n + 1) (q := 1) I₃ h₃.1 (by evloc) (by evloc; exact l8) (.inr rfl) (by decide) hs hsp (by omega)
      fun m₄ G₄ A b g₄ S₄ t₄ f₄ lt _ hc => wp_seq (wp_set (wp_mono (Q' := fun m' l' => m' = m₄ ∧
        (l' 16 ≠ 0 → l' 16 = w ∧ Ground m₄ w ∧ rd m₃ .va v = h) ∧ ∀ y, y ≠ 15 → y ≠ 16 → l' y =
          set (set (set (set (set (set l 16 w) 12 v) 7 (rd m₃ .va v)) 9 (rd m₃ .vb v)) 8 g₄) 10 1 y) ?_ ?_)))
    · have off : ∀ l₁ : Loc, l₁ 16 = 0 → ∀ P : Prop, l₁ 16 ≠ 0 → P := fun _ e _ h => absurd e h
      refine wp_ite (fun h7 => ?_) fun _ => wp_set ⟨rfl, off _ rfl _, fun y _ hy => by simp only [set, hy, ite_false]; rfl⟩
      evloc at h7
      refine wp_seq (call_eq (fun j _ => ground_ok j w 3 m₄) (by evloc) ?_)
      rintro _ a ⟨rfl, ha⟩
      refine wp_when (fun _ => wp_set ⟨rfl, off _ rfl _, fun y h1 h2 => by simp only [set, h1, h2, ite_false]; rfl⟩) fun h' =>
        ⟨rfl, fun _ => ⟨rfl, ?_, h7.trans l5⟩, fun y h1 _ => by simp only [set, h1, ite_false]; rfl⟩
      evloc at h'
      exact ha h'
    rintro _ l' ⟨rfl, hw, e'⟩
    have S := S₂.trans (S₃.trans S₄ le rf) le rf
    refine ⟨G₄, rd m₃ .va v, g₄, rd m₃ .vb v, 1, _, _, ⟨S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inr rfl, Nat.le_of_lt lt, t₄, f₄, ?_, ?_⟩, ?_, ?_⟩
    · rw [e' 0 (by decide) (by decide)]; evloc; exact l0
    · rw [e' 1 (by decide) (by decide)]; evloc; exact l1
    · rw [e' 2 (by decide) (by decide)]; evloc; exact l2
    · rw [e' 3 (by decide) (by decide)]; evloc; exact l3
    · rw [e' 7 (by decide) (by decide)]; evloc
    · rw [e' 8 (by decide) (by decide)]; evloc
    · rw [e' 9 (by decide) (by decide)]; evloc
    · rw [e' 10 (by decide) (by decide)]; evloc
    · have g₃ := g₂.step S₃ I₂ c₂ hr fun _ _ _ h => h
      have at0 := ((O.hosts.get I₃.tabs).term h hh ((S₂.trans S₃ le rf).step.grow.ghost.term ▸ ht)).1
      exact ⟨S₄.seen _ _ g₃.1, fun N hN => (jd_lamHead at0 (g₃.2 N hN) h₃ hc).fwd S₄.step.grow I₃.vals S₄.pairs c₃.inst
        (fun i hi => c₃.is i (hr i hi)) fun _ _ h => h⟩
    · intro h0
      obtain ⟨e1, p, e2⟩ := hw h0
      have K := (S₃.trans S₄ le rf).step.grow
      rw [e1]
      have e3 := t₄.symm.trans (e2 ▸ S.step.grow.ghost.term ▸ ht)
      rw [Option.some.inj e3]
      exact ⟨rfl, K.is iw, p, have g := pw (p.back K I₂.vals iw)
          Got.arr (S₃.trans S₄ le rf) I₂ c₂ hr iw ⟨g.1, fun N hN => (g.2 N hN).imp fun _ _ _ => LamTy.arr⟩⟩
    · rw [e' 4 (by decide) (by decide)]; evloc; exact l4
    · rw [e' 11 (by decide) (by decide)]; evloc; rw [l11]; exact .zero
  · refine wp_seq (call_eq (fun j hj => (ih j hj).infer m₁ G h hh n E τ I sp I₁ ht trivial hr hme c₁ hs hsp) (by evloc; rw [l5, l1, l2]) ?_)
    rintro m₂ D ⟨G₂, S₂, i₂, g₂⟩
    refine openFn_wp O.toOuts0 (g := sp) (Nat.le_of_lt hF) (got_lasts hr) S₂.step.inv (by evloc) (by evloc; exact l8) i₂ (by decide) (by decide) hs hsp ⟨c₁.step S₂ le, g₂⟩ ?_
    intro m₃ G₃ s₃ g₃ J₃ q₃ E₃ A b l₃ S₃ lt U a7 a8 a9 a10 e₃
    refine ⟨G₃, s₃, g₃, J₃, q₃, E₃, _, ⟨S₂.trans S₃ le rf, ?_, ?_, ?_, ?_, a7, a8, a9, a10, U.mode, Nat.le_of_lt lt, U.term, U.frame, U.got.2, ?_⟩, ?_, ?_⟩
    · rw [e₃ 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; exact l0
    · rw [e₃ 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; exact l1
    · rw [e₃ 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; exact l2
    · rw [e₃ 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; exact l3
    · rw [e₃ 16 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; exact fun h => absurd l16 h
    · rw [e₃ 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; exact l4
    · rw [e₃ 11 (by decide) (by decide) (by decide) (by decide) (by decide)]; evloc; rw [l11]; exact .zero

theorem inferapp_ok (ih : ∀ j < k, Infers B (IP X) j) : InferappSpec B (IP X) k := by
  intro m G t tt n E τ I sp hI ht _ hr hme c hs hsp
  have le := Nat.le_refl (n + 1)
  have rf := Nat.le_refl sp
  have hv := hI.vsp
  have hat : ∀ t tt, G.term t = some tt → tt.atoms = ∅ := fun t tt h => ((O.hosts.get hI.tabs).term t tt h).1
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))))))))))
  refine wp_loop (fun m₀ l => ∃ d, SI m G B m₀ G (n + 1) sp ∧ Chain m t d ∧ l 5 = spine m t d ∧ l 6 = rd m .nd (l 5) ∧
    l 0 = t ∧ l 1 = n + 1 ∧ l 2 = sp ∧ l 3 = vsp m ∧ l 8 = sp ∧ l 10 = 2 ∧ l 11 = 0 ∧ l 16 = 0 ∧ (l 4 = vsp m + d ∧ vsp m + d ≤ 2 ^ 31) ∧
    ∀ j < d, rd m₀ .st (vsp m + j) = argOf (rd m .nd (spine m t j))) ?_ ?_ ?_
  · refine ⟨0, .refl hI _ _, fun d hd => absurd hd (Nat.not_lt_zero d), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, fun j hd => absurd hd (Nat.not_lt_zero j)⟩ <;>
      first | rfl | exact hv
  · rintro j - m₀ l ⟨d, S, hc, l5, l6, l0, l1, l2, l3, l8, l10, l11, l16, ⟨e4, l4⟩, cells⟩ h6
    evloc at h6
    refine wp_seq (wp_need fun h => ?_)
    evloc at h
    rw [e4] at h
    have e2 : (vsp m + d + 1) % 2 ^ 64 = vsp m + (d + 1) := by omega
    have S₁ : SI m₀ G B (wr m₀ .st (vsp m + d) (argOf (rd m .nd (l 5)))) G (n + 1) sp :=
      .of (st_step S.step.inv (by rw [S.step.vsp]; omega) (by omega)) (apart_wr (fun _ => by decide) fun h => by cases h) fun i _ _ => by
        rw [rd_wr_col (by decide)]
    have hnd : ∀ a, rd (wr m₀ .st (vsp m + d) (argOf (rd m .nd (l 5)))) .nd a = rd m .nd a := fun a =>
      (S.trans S₁ le rf).step.grow.fixed _ (by simp) a
    refine wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))))
    simp only [argE, fnE]
    evloc
    rw [e4, e2, l6]
    refine ⟨d + 1, S.trans S₁ le rf, fun d hd => ?_, by rw [l5]; rfl, hnd _, l0, l1, l2, l3, l8, l10, l11, l16, ⟨rfl, by omega⟩, fun j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
      · exact hc d hd
      · rw [← l5, ← l6]; exact h6
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · refine Eq.trans ?_ (cells j hj)
        exact rd_wr_ne _ _ _ (by omega)
      · refine Eq.trans (?_ : _ = argOf (rd m .nd (l 5)) % 2 ^ 32) ?_
        · exact rd_wr_same ..
        · rw [l5]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rintro m₀ l' ⟨d, S, hc, l5, l6, l0, l1, l2, l3, l8, l10, l11, l16, ⟨e4, l4⟩, cells⟩ h6
  refine wp_seq (wp_need fun h => wp_seq (wp_store (wp_seq (wp_set (wp_seq ?_)))))
  evloc at h
  evloc
  rw [e4] at h ⊢
  rw [l3, show (vsp m + d + 2 ^ 64 - vsp m) % 2 ^ 64 = d by omega]
  generalize hl : set l' 4 d = l
  have hc' : l 4 = d := by subst hl; rfl
  have el : ∀ y, y ≠ 4 → l y = l' y := fun y h => by subst hl; exact if_neg h
  rw [← el _ (by decide)] at l5 l6 l0 l1 l2 l3 l8 l10 l11 l16
  rw [← el 5 (by decide)] at l6
  have I₀ := S.step.inv
  have ev : vsp m₀ = vsp m := S.step.vsp
  have U := up_start (F := n + 1) I₀ (c := d) (by rw [ev]; exact h)
  rw [ev] at U
  generalize e₁ : wr m₀ .gl 3 (vsp m + d) = m₁ at *
  have hnd : ∀ a, rd m₁ .nd a = rd m .nd a := fun a => by
    subst e₁; rw [gl3_other (.inl (by decide))]; exact S.step.grow.fixed _ (by simp) a
  have sp0 : ∀ e, spine m₀ t e = spine m t e := fun e => by
    induction e with
    | zero => rfl
    | succ e ih => rw [spine, spine, ih, S.step.grow.fixed _ (by simp)]
  have hc₀ : Chain m₀ t d := fun e he => by rw [sp0, S.step.grow.fixed _ (by simp)]; exact hc e he
  have c₁ : CtxOk m₁ G n E τ I := e₁ ▸ (c.step S le).gl3 (e₁ ▸ U.grow)
  have me₁ : rd m₁ .gl 9 = I := by subst e₁; rw [gl3_other (.inr ⟨by decide, by decide⟩), S.me, hme]
  obtain ⟨hh, as, h1, -, e, -⟩ := spine_tree hI ht hc
  have rh : ∀ i, hh.reads i → i < n := fun i hi => hr i (e ▸ reads_apps_of as hh (.inl hi))
  refine wp_mono (Q' := HeadOk m₀ m₁ G B n E τ I sp t d hh) ?_ ?_
  · refine wp_ite (fun h50 => ?_) fun _ => ?_
    · evloc at h50
      rw [l6, l5] at h50
      obtain ⟨nm, us, e', -⟩ := node_const (hI.terms _ _ h1) h50
      subst e'
      exact head_const O I₀ U.inv c₁ me₁ hs hsp hc₀ (sp0 d).symm h1 (by rw [hnd]; exact h50) l0 l1 l2 (l3.trans ev.symm) hc' l5
        (by rw [l6, l5, hnd]) l8 l10 l16
    · exact head_other O ih U.inv c₁ me₁ hs hsp h1 rh l0 l1 l2 (l3.trans ev.symm) hc' l5 (by rw [l6, l5, hnd]) l8 l11 l16
  · rintro m₂ l₂ ⟨G₂, s, g, J, q, E₂, ss, A, a4, hx⟩
    refine wp_mono (args_wp O ih (V := vsp m₀) I₀ rfl (by rw [ev]; exact h) (by rw [ev]; exact e₁.symm) hs (fun j hj => ?_) hc₀ ht hr hat
      c₁ me₁ (by rw [sp0]; exact h1) hx A a4 rfl) ?_
    · subst e₁
      rw [gl3_other (.inl (by decide)), ev, sp0, S.step.grow.fixed .nd (by simp)]; exact cells j hj
    · rintro m₃ l₃ ⟨G₃, S₃, i₃, g₃⟩
      exact ⟨G₃, S.trans S₃ le rf, i₃, g₃⟩

end Soulgem.R
