module

public import Soulgem.Theory.Native.TableOk

/-! The whole table. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {V : Lean.Name → Prop} {P : Fn → Stmt} {n : Nat} {m : Mem} {l : Loc} {σ : Nat → Tree}

def fitsAll (B : List Nat) : List Ent → Nat → Bool
  | [], _ => true
  | e :: es, i => e.fits B i && fitsAll B es (i + 1)

theorem fitsAll_at {B : List Nat} : ∀ {es : List Ent} {i k : Nat} (_ : fitsAll B es i = true) (hk : k < es.length), es[k].fits B (i + k) = true
  | e :: es, i, 0, h, _ => (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
  | e :: es, i, k + 1, h, hk => by
    have := fitsAll_at (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2 (Nat.lt_of_succ_lt_succ hk)
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem means_snoc (e : Ent) : ∀ (es : List Ent) (env : List Mean) (i : Nat),
    means (es ++ [e]) env i = e.mean (means es env i) (i + es.length) :: means es env i
  | [], _, _ => rfl
  | x :: es, env, i => by
    rw [List.cons_append, means, means_snoc e es, means, List.length_cons, show i + 1 + es.length = i + (es.length + 1) by omega]

def meanAt (es : List Ent) (a : Nat) : Mean := (means es [] 0).getD (es.length - 1 - a) .none

theorem means_append : ∀ (xs ys : List Ent) (env : List Mean) (i : Nat), means (xs ++ ys) env i = means ys (means xs env i) (i + xs.length)
  | [], _, _, _ => rfl
  | x :: xs, ys, env, i => by
    rw [List.cons_append, means, means_append xs, means, List.length_cons, show i + 1 + xs.length = i + (xs.length + 1) by omega]

theorem means_skip : ∀ (ys : List Ent) (env : List Mean) (i k : Nat), (means ys env i).getD (ys.length + k) .none = env.getD k .none
  | [], _, _, _ => by rw [List.length_nil, Nat.zero_add]; rfl
  | y :: ys, env, i, k => by
    rw [means, List.length_cons, show ys.length + 1 + k = ys.length + (k + 1) by omega, means_skip ys]; rfl

theorem meanAt_eq {es : List Ent} {a : Nat} (h : a < es.length) : meanAt es a = es[a].mean (means (es.take a) [] 0) a := by
  have e : es = es.take a ++ (es[a] :: es.drop (a + 1)) := by rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have l : es.length - 1 - a = (es.drop (a + 1)).length + 0 := by rw [List.length_drop]; omega
  unfold meanAt
  rw [l]
  conv => lhs; arg 1; rw [e]
  rw [means_append, means, means_skip, List.length_take_of_le (Nat.le_of_lt h), Nat.zero_add]; rfl

def Plain : Lean.Name → Prop
  | .str p s => Plain p ∧ s ≠ "Quot"
  | _ => True

theorem Plain.not_quot {x : Lean.Name} (h : Plain x) : x ∉ quotNames := by
  intro hx
  simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [Plain] at h

def PlainM : Mean → Prop
  | .name x => Plain x
  | _ => True

theorem mean_plain {B : List Nat} {env : List Mean} {i : Nat} {e : Ent} (hf : e.fits B i = true) (h : ∀ M ∈ env, PlainM M) : PlainM (e.mean env i) := by
  cases e with
  | str a s k o =>
    simp only [Ent.fits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    simp only [Ent.mean]
    split
    · next p ep =>
      refine ⟨?_, fun e => hf.1.2 (by rw [e]; rfl)⟩
      rw [List.getD_eq_getElem?_getD] at ep
      cases hg : env[i - 1 - a]? with
      | none => rw [hg] at ep; cases ep
      | some M => rw [hg] at ep; have := h M (List.mem_of_getElem? hg); rw [show M = .name p from ep] at this; exact this
    · trivial
  | anon => trivial
  | _ => simp only [Ent.mean]; repeat' split
         all_goals trivial

theorem means_plain {B : List Nat} : ∀ {es : List Ent} {env : List Mean} {i : Nat}, fitsAll B es i = true → (∀ M ∈ env, PlainM M) → ∀ M ∈ means es env i, PlainM M
  | [], _, _, _, h => h
  | e :: es, env, i, hf, h => by
    have hf : _ ∧ _ := Bool.and_eq_true _ _ ▸ hf
    exact means_plain (es := es) hf.2 fun M hM => (List.mem_cons.mp hM).elim (fun e => e ▸ mean_plain hf.1 h) (h M)

theorem fitsAll_take {B : List Nat} : ∀ {es : List Ent} {i : Nat} (k : Nat), fitsAll B es i = true → fitsAll B (es.take k) i = true
  | _, _, 0, _ => rfl
  | [], _, _ + 1, _ => rfl
  | e :: es, i, k + 1, h => by
    have h : _ ∧ _ := Bool.and_eq_true _ _ ▸ h
    exact (Bool.and_eq_true _ _).mpr ⟨h.1, fitsAll_take k h.2⟩

structure HintsOk (Φ : Table) (V : Lean.Name → Prop) (m : Mem) (σ : Nat → Tree) (es : List Ent) : Prop where
  ids : ∀ a < es.length, HintSays Φ V m σ (hintOf m a) (meanAt es a)
  holes : ∀ a k, es[a]? = some (.hole k) → hintOf m a ≠ absent → rd m .mk (hintOf m a) % 2 ^ 31 ≤ k

theorem HintsOk.snoc {es : List Ent} {e : Ent} (h : HintsOk Φ V m σ es) (h1 : HintSays Φ V m σ (hintOf m es.length) (e.mean (means es [] 0) es.length))
    (h2 : ∀ k, e = .hole k → hintOf m es.length ≠ absent → rd m .mk (hintOf m es.length) % 2 ^ 31 ≤ k) : HintsOk Φ V m σ (es ++ [e]) where
  ids a ha := by
    rw [List.length_append, List.length_singleton] at ha
    unfold meanAt
    rw [means_snoc, List.length_append, List.length_singleton, Nat.zero_add]
    by_cases h' : a = es.length
    · rw [h', show es.length + 1 - 1 - es.length = 0 by omega]; exact h1
    · rw [show es.length + 1 - 1 - a = es.length - 1 - a + 1 by omega]; exact h.ids a (by omega)
  holes a k ha := by
    rcases Nat.lt_trichotomy a es.length with h' | rfl | h'
    · exact h.holes a k (by rwa [List.getElem?_append_left h'] at ha)
    · rw [List.getElem?_concat_length] at ha; exact h2 k (Option.some.inj ha)
    · rw [List.getElem?_eq_none (by simp; omega)] at ha; cases ha

theorem table_ok {B : List Nat} {es : List Ent} (hW : TermsAt m) (hN : NamesOk Φ V m) (hB : TabAt m byteBase B) (hE : TabAt m entBase (es.map Ent.code)) (hl : es.length < 2 ^ 14)
    (hf : fitsAll B es 0 = true) {g : Lean.Name} (hg : V (Φ.home g)) (hσ : ∀ k, σ k = holeAt g m k) (l12 : l 12 = es.length)
    {Q : Mem → Loc → Prop} (hQ : ∀ v, (∀ x, 12 ≤ x → v x = l x) → (v 0 ≠ 0 → HintsOk Φ V m σ es) → Q m v) :
    wp P (fun _ => True) n tableP Q m l := by
  refine wp_seq (wp_set (wp_seq (made_ok hW fun l₀ k12 k0 => ?_)))
  have k12 : ∀ x, 12 ≤ x → l₀ x = l x := fun x hx => (k12 x hx).trans (by simp only [set, show ¬ x = 0 by omega, ite_false])
  refine wp_seq (wp_set (wp_loop (fun m' x => m' = m ∧ (∀ z, 12 ≤ z → x z = l z) ∧ x 1 ≤ es.length ∧ (x 0 ≠ 0 → l₀ 0 ≠ 0 ∧ HintsOk Φ V m σ (es.take (x 1))))
    ⟨rfl, fun z hz => (show set l₀ 1 _ z = l₀ z by simp only [set, show ¬ z = 1 by omega, ite_false]).trans (k12 z hz), Nat.zero_le _, fun h => ⟨h, fun a ha => absurd ha (Nat.not_lt_zero a), fun a k h => by cases h⟩⟩ ?_ ?_))
  · rintro k - m x ⟨rfl, x12, x1, hx⟩ hi
    have hi : x 1 < x 12 := hi
    rw [x12 12 (Nat.le_refl _), l12] at hi
    have hlen : (es.take (x 1)).length = x 1 := List.length_take_of_le x1
    have hc : rd m .st (entBase + x 1) = es[x 1].code := by rw [hE _ (by rw [List.length_map]; exact hi), List.getElem_map]
    refine wp_seq (ent_ok (env := means (es.take (x 1)) [] 0) (fun h => (k0 (hx h).1).2) hN hB (Nat.lt_trans hi hl) (by have := fitsAll_at hf hi; rwa [Nat.zero_add] at this) hc rfl
      (fun h a ha => by have := (hx h).2.ids a (by omega); rwa [meanAt, hlen] at this) hg hσ
      (fun a ha y hx => Plain.not_quot (by
        have := means_plain (env := []) (fitsAll_take (x 1) hf) (by simp)
        rw [List.getD_eq_getElem?_getD] at hx
        cases hg : (means (es.take (x 1)) [] 0)[x 1 - 1 - a]? with
        | none => rw [hg] at hx; cases hx
        | some M => rw [hg] at hx; have := this M (List.mem_of_getElem? hg); rw [show M = _ from hx] at this; exact this)) fun v v1 v12 h => wp_set ?_)
    refine ⟨rfl, fun z hz => (show R.set v 1 _ z = v z by simp only [set, show ¬ z = 1 by omega, ite_false]).trans ((v12 z hz).trans (x12 z hz)), ?_, fun h0 => ?_⟩
    · show (v 1 + 1) % 2 ^ 64 ≤ _; omega
    · obtain ⟨h1, h2, h3⟩ := h h0
      rw [show R.set v 1 ((&1 ⊞ #1).eval m v) 1 = x 1 + 1 by show (v 1 + 1) % 2 ^ 64 = _; omega, List.take_succ_eq_append_getElem hi]
      exact ⟨(hx h1).1, (hx h1).2.snoc (by rw [hlen]; exact h2) (by rw [hlen]; exact h3)⟩
  · rintro m x ⟨rfl, x12, x1, hx⟩ hi
    have hi : ¬ x 1 < x 12 := hi
    rw [x12 12 (Nat.le_refl _), l12] at hi
    exact hQ x x12 fun h => by have := (hx h).2; rwa [List.take_of_length_le (by omega)] at this

def putTab : Nat → List Nat → Stmt → Stmt
  | _, [], s => s
  | b, w :: ws, s => .store .st #b #w ;; putTab (b + 1) ws s

theorem putTab_ok {Q : Mem → Loc → Prop} : ∀ {ws : List Nat} {b : Nat} {m : Mem} {s : Stmt}, b + ws.length ≤ 2 ^ 32 → (∀ w ∈ ws, w < 2 ^ 32) →
    (∀ m', (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) → (∀ i < 2 ^ 32, i < b ∨ b + ws.length ≤ i → rd m' .st i = rd m .st i) → TabAt m' b ws →
      wp P (fun _ => True) n s Q m' l) → wp P (fun _ => True) n (putTab b ws s) Q m l
  | [], b, m, s, _, _, h => h m (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun k hk => absurd hk (Nat.not_lt_zero k)
  | w :: ws, b, m, s, hb, hw, h => by
    rw [List.length_cons] at hb
    refine wp_seq (wp_store (putTab_ok (b := b + 1) (by omega) (fun w h => hw w (.tail _ h)) fun m' h1 h2 h3 => ?_))
    refine h m' (fun c hc i => (h1 c hc i).trans (rd_wr_col hc ..)) (fun i hi hn => ?_) fun k hk => ?_
    · rw [List.length_cons] at hn
      exact (h2 i hi (by omega)).trans (rd_wr_ne _ _ _ (by simp only [Exp.eval]; omega))
    · match k with
      | 0 =>
        rw [Nat.add_zero, h2 b (by omega) (.inl (Nat.lt_succ_self b))]
        exact (rd_wr_same ..).trans (Nat.mod_eq_of_lt (hw w (.head _)))
      | k + 1 => rw [show b + (k + 1) = b + 1 + k by omega]; exact h3 k (Nat.lt_of_succ_lt_succ hk)

end Soulgem.R
