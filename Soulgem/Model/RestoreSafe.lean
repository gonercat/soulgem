import Soulgem.Model.NestedLe
import Soulgem.Model.NestedData
import Soulgem.Model.CertEnv
import Soulgem.Spec.Eta

/-! # Restore-safety under renaming and substitution

A nested record's hidden projection has a type and an iota rule built from its field types by `place'`, `subst`,
`liftN` and `consumeAnn`. `RestoreSafe` checks the field types; these lemmas carry the check through those
operations when every parameter variable goes to the same parameter variable and every other variable to a term
naming nothing in `ms`. The projections' names are no restored name, so the terms a field variable
becomes qualify. -/

namespace Soulgem.Nested
open Lean4Lean Spec

variable {ns ms : List Name} {us : List VLevel} {n : Nat}

theorem mentions_appN (ns : List Name) : ∀ (h : VExpr) (as : List VExpr),
    mentions ns (appN h as) = (mentions ns h || as.any (mentions ns))
  | h, [] => by simp [appN]
  | h, a :: as => by
    rw [show appN h (a :: as) = appN (.app h a) as from rfl, mentions_appN ns (.app h a) as]
    simp [mentions, List.any_cons, Bool.or_assoc]

theorem not_ns_head {e : VExpr} (he : mentions ns e = false) {c : Name} {us' : List VLevel}
    (hh : (headArgs e).1 = .const c us') : ns.contains c = false := by
  have := appN_headArgs e
  rw [← this, mentions_appN, hh] at he
  simp only [mentions, Bool.or_eq_false_iff] at he
  exact he.1

theorem mentions_liftN : ∀ (e : VExpr) (m k : Nat), mentions ns (e.liftN m k) = mentions ns e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f a, m, k => by simp [VExpr.liftN, mentions, mentions_liftN f, mentions_liftN a]
  | .lam A b, m, k | .forallE A b, m, k => by
    simp [VExpr.liftN, mentions, mentions_liftN A, mentions_liftN b]

theorem mentions_subst {f : Nat → VExpr} (hf : ∀ i, mentions ns (f i) = false) :
    ∀ (e : VExpr) (k : Nat), mentions ns e = false → mentions ns (subst f e k) = false
  | .bvar i, k, _ => by simp only [subst]; split <;> simp [mentions, mentions_liftN, hf]
  | .sort _, _, h | .const _ _, _, h => h
  | .app g a, k, h | .lam g a, k, h | .forallE g a, k, h => by
    simp only [mentions, Bool.or_eq_false_iff] at h
    simp [subst, mentions, mentions_subst hf g _ h.1, mentions_subst hf a _ h.2]

/-- A term naming nothing in `ns` is restore-safe at any depth. -/
theorem restoreSafe_of_not_mentions : ∀ {e : VExpr} {d : Nat}, mentions ns e = false →
    restoreSafe ns ms us n e d = true
  | .bvar _, _, _ | .sort _, _, _ => by simp [restoreSafe]
  | .const c _, _, h => by simp only [mentions] at h; simp only [restoreSafe, h, Bool.not_false, Bool.true_or]
  | .app f a, d, h => by
    have h' := h
    simp only [mentions, Bool.or_eq_false_iff] at h'
    have hf := restoreSafe_of_not_mentions (d := d) h'.1
    have ha := restoreSafe_of_not_mentions (d := d) h'.2
    rw [restoreSafe]
    split
    · next c us' args hh =>
      rw [not_ns_head h (by rw [hh])]
      simp [hf, ha]
    · simp [hf, ha]
  | .lam A b, d, h | .forallE A b, d, h => by
    simp only [mentions, Bool.or_eq_false_iff] at h
    simp only [restoreSafe, restoreSafe_of_not_mentions (d := d) h.1,
      restoreSafe_of_not_mentions (d := d + 1) h.2, Bool.and_self]

/-- An application whose head is no `ns` constant is restore-safe when its two parts are. -/
theorem restoreSafe_app_of_head {g a : VExpr} {D : Nat}
    (hh : ∀ c us', (headArgs (.app g a)).1 = .const c us' → ns.contains c = false) :
    restoreSafe ns ms us n (.app g a) D = (restoreSafe ns ms us n g D && restoreSafe ns ms us n a D) := by
  rw [restoreSafe]
  split
  · next c us' args heq =>
    rw [hh c us' (by rw [heq])]
    simp
  · rfl

theorem headArgs_subst_const {f : Nat → VExpr} {k : Nat} {e : VExpr} {c : Name} {us' : List VLevel}
    {args : List VExpr} (hh : headArgs e = (.const c us', args)) :
    headArgs (subst f e k) = (.const c us', args.map (subst f · k)) := by
  have := appN_headArgs e
  rw [hh] at this
  rw [← this, subst_appN]
  exact headArgs_appN_of_not_app (h := .const c us') (fun _ _ h => by cases h) _

/-- The head of a substituted spine is the old head, or the head of a substituted term. -/
theorem subst_head_not_ns {f : Nat → VExpr} (hf : ∀ i, mentions ns (f i) = false) {k : Nat} {e : VExpr}
    (he : ∀ c us', (headArgs e).1 = .const c us' → ns.contains c = false)
    {c : Name} {us' : List VLevel} (hh : (headArgs (subst f e k)).1 = .const c us') : ns.contains c = false := by
  have := appN_headArgs e
  rw [← this, subst_appN, headArgs_appN] at hh
  have hna := headArgs_not_app e
  generalize hH : (headArgs e).1 = H at hh he hna
  cases H with
  | bvar i =>
    simp only [subst] at hh
    split at hh
    · simp [headArgs] at hh
    · exact not_ns_head (by rw [mentions_liftN]; exact hf _) hh
  | const c₀ us₀ =>
    simp only [subst, headArgs] at hh
    cases hh
    exact he _ _ rfl
  | app f a => exact absurd rfl (hna f a)
  | sort _ | lam _ _ | forallE _ _ => simp [subst, headArgs] at hh

theorem subst_var {f : Nat → VExpr} {d d' k p : Nat} (hd : p < d) (hd' : p < d')
    (hpar : f (d - 1 - p) = .bvar (d' - 1 - p)) : subst f (var (d + k) p) k = var (d' + k) p := by
  simp only [var, subst]
  rw [ite_eq_right (by omega), show d + k - 1 - p - k = d - 1 - p by omega, hpar]
  simp only [VExpr.liftN, liftVar]
  rw [ite_eq_right (by omega)]
  congr 1; omega

/-- `restoreSafe` survives a substitution that keeps each parameter variable and sends every other variable to
a term naming nothing in `ms`. -/
theorem restoreSafe_subst (hns : ∀ c ∈ ns, c ∈ ms) {f : Nat → VExpr} (hf : ∀ i, mentions ms (f i) = false)
    {d d' : Nat} (hd : n ≤ d) (hd' : n ≤ d') (hpar : ∀ p < n, f (d - 1 - p) = .bvar (d' - 1 - p)) :
    ∀ (e : VExpr) (k : Nat), restoreSafe ns ms us n e (d + k) = true →
      restoreSafe ns ms us n (subst f e k) (d' + k) = true
  | .bvar i, k, _ => by
    simp only [subst]
    split
    · simp [restoreSafe]
    · exact restoreSafe_of_not_mentions (by rw [mentions_liftN]; exact mentions_mono hns (hf _))
  | .sort _, _, _ => by simp [subst, restoreSafe]
  | .const _ _, _, h => by simpa [subst, restoreSafe] using h
  | .lam A b, k, h | .forallE A b, k, h => by
    simp only [restoreSafe, Bool.and_eq_true] at h
    simp only [subst, restoreSafe, Bool.and_eq_true]
    exact ⟨restoreSafe_subst hns hf hd hd' hpar A k h.1, restoreSafe_subst hns hf hd hd' hpar b (k + 1) h.2⟩
  | .app g a, k, h => by
    have hfn : ∀ i, mentions ns (f i) = false := fun i => mentions_mono hns (hf i)
    by_cases hc : ∃ c us₀, (headArgs (.app g a)).1 = .const c us₀ ∧ ns.contains c = true
    · obtain ⟨c, us₀, hh1, hcn⟩ := hc
      have hh : headArgs (.app g a) = (.const c us₀, (headArgs (.app g a)).2) := by
        rw [← hh1]
      have hS := headArgs_subst_const (f := f) (k := k) hh
      generalize (headArgs (.app g a)).2 = args at hh hS
      rw [restoreSafe, hh] at h
      simp only [hcn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hus, hlen⟩, htake⟩, hdrop⟩ := h
      show restoreSafe ns ms us n (subst f (.app g a) k) (d' + k) = true
      have e : subst f (.app g a) k = .app (subst f g k) (subst f a k) := rfl
      rw [e, restoreSafe, show headArgs (.app (subst f g k) (subst f a k)) = _ from hS]
      simp only [hcn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map]
      refine ⟨⟨⟨hus, hlen⟩, ?_⟩, ?_⟩
      · rw [← List.map_take, htake]
        unfold vars
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        have hp' := List.mem_range.mp hp
        simp only [Function.comp, Nat.zero_add]
        exact subst_var (by omega) (by omega) (hpar p hp')
      · intro x hx
        rw [← List.map_drop] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := hdrop y hy
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this ⊢
        exact mentions_subst hf y k this
    · have hno : ∀ c us', (headArgs (.app g a)).1 = .const c us' → ns.contains c = false :=
        fun c us' h1 => by
          cases h2 : ns.contains c
          · rfl
          · exact absurd ⟨c, us', h1, h2⟩ hc
      rw [restoreSafe_app_of_head hno, Bool.and_eq_true] at h
      show restoreSafe ns ms us n (subst f (.app g a) k) (d' + k) = true
      have hno' := fun c us' h1 => subst_head_not_ns (k := k) hfn hno (c := c) (us' := us') h1
      have e : subst f (.app g a) k = .app (subst f g k) (subst f a k) := rfl
      rw [e] at hno' ⊢
      rw [restoreSafe_app_of_head hno', Bool.and_eq_true]
      exact ⟨restoreSafe_subst hns hf hd hd' hpar g k h.1, restoreSafe_subst hns hf hd hd' hpar a k h.2⟩

theorem restoreSafe_remap (hns : ∀ c ∈ ns, c ∈ ms) {g : Nat → Nat} {d d' : Nat} (hd : n ≤ d) (hd' : n ≤ d')
    (hpar : ∀ p < n, g (d - 1 - p) = d' - 1 - p) (e : VExpr) (k : Nat)
    (h : restoreSafe ns ms us n e (d + k) = true) : restoreSafe ns ms us n (remap g e k) (d' + k) = true := by
  rw [remap_eq_subst]
  exact restoreSafe_subst hns (fun _ => rfl) hd hd' (fun p hp => by rw [hpar p hp]) e k h

/-- `place` keeps restore-safety when it fixes the parameter levels. -/
theorem restoreSafe_place (hns : ∀ c ∈ ns, c ∈ ms) {d0 D : Nat} {σ : Nat → Nat} (h0 : n ≤ d0) (hD : n ≤ D)
    (hσ : ∀ p < n, σ p = p) {e : VExpr} (h : restoreSafe ns ms us n e d0 = true) :
    restoreSafe ns ms us n (place d0 σ D e) D = true := by
  unfold place
  exact restoreSafe_remap (d := d0) (d' := D) hns h0 hD
    (fun p hp => by rw [show d0 - 1 - (d0 - 1 - p) = p by omega, hσ p hp]) e 0 h

theorem liftN_eq_remap (m : Nat) : ∀ (e : VExpr) (k : Nat), e.liftN m k = remap (· + m) e k
  | .bvar i, k => by
    simp only [VExpr.liftN, remap, liftVar]
    split
    · rfl
    · congr 1; omega
  | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by simp only [VExpr.liftN, remap, liftN_eq_remap m f k, liftN_eq_remap m a k]
  | .lam A b, k | .forallE A b, k => by
    simp only [VExpr.liftN, remap, liftN_eq_remap m A k, liftN_eq_remap m b (k + 1)]

theorem restoreSafe_liftN (hns : ∀ c ∈ ns, c ∈ ms) {d : Nat} (hd : n ≤ d) (m : Nat) {e : VExpr}
    (h : restoreSafe ns ms us n e d = true) : restoreSafe ns ms us n (e.liftN m) (d + m) = true := by
  rw [liftN_eq_remap]
  exact restoreSafe_remap (d := d) (d' := d + m) hns hd (by omega) (fun p hp => by omega) e 0 h

theorem restoreSafe_bvar {i d : Nat} : restoreSafe ns ms us n (.bvar i) d = true := by simp [restoreSafe]

theorem restoreSafe_var_mem {D L m d : Nat} {a : VExpr} (ha : a ∈ vars D L m) :
    restoreSafe ns ms us n a d = true := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact restoreSafe_bvar

/-- An argument of a restore-safe application of a constant is restore-safe. -/
theorem restoreSafe_arg (hns : ∀ c ∈ ns, c ∈ ms) {d : Nat} {c : Name} {u : List VLevel} :
    ∀ (e : VExpr) (args : List VExpr), restoreSafe ns ms us n e d = true →
      headArgs e = (.const c u, args) → ∀ a ∈ args, restoreSafe ns ms us n a d = true
  | .app g x, args, h, hh, a, ha => by
    rw [restoreSafe, hh] at h
    by_cases hc : ns.contains c = true
    · simp only [hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨_, _⟩, htake⟩, hdrop⟩ := h
      rw [← List.take_append_drop n args] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rw [htake] at ha; exact restoreSafe_var_mem ha
      · exact restoreSafe_of_not_mentions (mentions_mono hns (by simpa using hdrop a ha))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hg : headArgs (.app g x) = ((headArgs g).1, (headArgs g).2 ++ [x]) := rfl
      rw [hg, Prod.mk.injEq] at hh
      rw [← hh.2] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact restoreSafe_arg hns g _ h.1 (Prod.ext hh.1 rfl) a ha
      · rw [List.mem_singleton.mp ha]; exact h.2
  | .const _ _, args, _, hh, a, ha => by simp only [headArgs, Prod.mk.injEq] at hh; rw [← hh.2] at ha; simp at ha
  | .bvar _, _, _, hh, _, _ | .sort _, _, _, hh, _, _ | .lam _ _, _, _, hh, _, _
  | .forallE _ _, _, _, hh, _, _ => by simp [headArgs] at hh

theorem restoreSafe_consumeAnn (hns : ∀ c ∈ ns, c ∈ ms) {d : Nat} :
    ∀ (e : VExpr), restoreSafe ns ms us n e d = true → restoreSafe ns ms us n (consumeAnn e) d = true := by
  intro e h
  unfold consumeAnn
  split
  · exact restoreSafe_consumeAnn hns _ (restoreSafe_arg hns _ _ h rfl _ (by simp))
  · exact restoreSafe_consumeAnn hns _ (restoreSafe_arg hns _ _ h rfl _ (by simp))
  · exact restoreSafe_consumeAnn hns _ (restoreSafe_arg hns _ _ h rfl _ (by simp))
  · exact restoreSafe_consumeAnn hns _ (restoreSafe_arg hns _ _ h rfl _ (by simp))
  · exact h

theorem restoreSafe_appN_head {d : Nat} :
    ∀ (as : List VExpr) (h : VExpr), (∀ c u, (headArgs h).1 = .const c u → ns.contains c = false) →
      restoreSafe ns ms us n h d = true → (∀ a ∈ as, restoreSafe ns ms us n a d = true) →
      restoreSafe ns ms us n (appN h as) d = true
  | [], _, _, hh, _ => hh
  | a :: as, h, hH, hh, ha => by
    refine restoreSafe_appN_head as (.app h a) hH ?_ fun b hb => ha b (.tail _ hb)
    rw [restoreSafe_app_of_head hH, hh, ha a (.head _), Bool.and_self]

/-- An application of a constant outside `ns` is restore-safe when its arguments are. -/
theorem restoreSafe_appN_of_not_ns {x : Name} {u : List VLevel} (hx : ns.contains x = false) {d : Nat}
    (as : List VExpr) (h : ∀ a ∈ as, restoreSafe ns ms us n a d = true) :
    restoreSafe ns ms us n (appN (.const x u) as) d = true :=
  restoreSafe_appN_head as _ (fun c u' e => by cases e; exact hx)
    (by simp only [restoreSafe, hx, Bool.not_false, Bool.true_or]) h

/-- A constant applied to the parameter variables and then to `ms`-free terms is restore-safe. -/
theorem restoreSafe_appN_vars (hns : ∀ c ∈ ns, c ∈ ms) {x : Name} {D : Nat} (hD : n ≤ D) {rest : List VExpr}
    (hr : ∀ a ∈ rest, mentions ms a = false) :
    restoreSafe ns ms us n (appN (.const x us) (vars D 0 n ++ rest)) D = true := by
  cases hx : ns.contains x
  · refine restoreSafe_appN_of_not_ns hx _ fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact restoreSafe_var_mem ha
    · exact restoreSafe_of_not_mentions (mentions_mono hns (hr a ha))
  · have hl : (vars D 0 n).length = n := by simp [vars]
    refine Soulgem.Nested.restoreSafe_appN_const hx (by rw [List.length_append, hl]; omega)
      (List.take_left' hl) ?_
    rw [List.drop_left' hl]
    simpa using hr

theorem restoreSafe_forallTel_of {d : Nat} :
    ∀ (As : List VExpr) (X : VExpr), (∀ k (hk : k < As.length), restoreSafe ns ms us n As[k] (d + k) = true) →
      restoreSafe ns ms us n X (d + As.length) = true →
      restoreSafe ns ms us n (Spec.forallTel As X) d = true
  | [], X, _, hX => by simpa [Spec.forallTel] using hX
  | A :: As, X, hA, hX => by
    simp only [Spec.forallTel, restoreSafe, Bool.and_eq_true]
    refine ⟨by have h0 := hA 0 (by simp); rwa [List.getElem_cons_zero, Nat.add_zero] at h0, ?_⟩
    refine restoreSafe_forallTel_of (d := d + 1) As X (fun k hk => ?_) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hX)
    have := hA (k + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem restoreSafe_lamTel_of {d : Nat} :
    ∀ (As : List VExpr) (X : VExpr), (∀ k (hk : k < As.length), restoreSafe ns ms us n As[k] (d + k) = true) →
      restoreSafe ns ms us n X (d + As.length) = true →
      restoreSafe ns ms us n (Spec.lamTel As X) d = true
  | [], X, _, hX => by simpa [Spec.lamTel] using hX
  | A :: As, X, hA, hX => by
    simp only [Spec.lamTel, restoreSafe, Bool.and_eq_true]
    refine ⟨by have h0 := hA 0 (by simp); rwa [List.getElem_cons_zero, Nat.add_zero] at h0, ?_⟩
    refine restoreSafe_lamTel_of (d := d + 1) As X (fun k hk => ?_) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hX)
    have := hA (k + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem restoreSafeTop_go_forallTel :
    ∀ (As : List VExpr) (R : VExpr) (d : Nat), (∀ A ∈ As, mentions ms A = false) →
      restoreSafe ns ms us n R (d + As.length) = true →
      restoreSafeTop.go ns ms us n As.length (Spec.forallTel As R) d = true
  | [], R, d, _, h => by simpa [restoreSafeTop.go, Spec.forallTel] using h
  | A :: As, R, d, hA, h => by
    simp only [List.length_cons, Spec.forallTel, restoreSafeTop.go, hA A (.head _),
      Bool.not_false, Bool.true_and]
    exact restoreSafeTop_go_forallTel As R (d + 1) (fun B hB => hA B (.tail _ hB))
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)

/-! ## The hidden projections of a record whose fields are restore-safe -/

section Proj
variable {b : SBlock} {nm : Nat → Name} {c : SCtor}

theorem mentions_var {D L : Nat} : mentions ns (var D L) = false := rfl

theorem mentions_vars {D L m : Nat} : ∀ a ∈ vars D L m, mentions ns a = false := by
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rfl

theorem mentions_projAppM {m D' L i : Nat} (hi : nm i ∉ ms) : mentions ms (b.projAppM nm m D' L i) = false := by
  unfold SBlock.projAppM
  rw [mentions_appN, Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨by simpa [mentions] using hi, fun a ha => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with (ha | ha) | rfl
  · simpa using mentions_vars a ha
  · simpa using mentions_vars a ha
  · simp [mentions_var]

theorem σ1_par {D p : Nat} (hp : p < b.nparams) : b.σ1 D p = p := by simp [SBlock.σ1, hp]

theorem fieldTyPM_restoreSafe (hns : ∀ c ∈ ns, c ∈ ms) {m D' L i : Nat} (hD : b.nparams ≤ D')
    (hnm : ∀ k < i, nm k ∉ ms)
    (hfld : restoreSafe ns ms us b.nparams (c.fields[i]!).ty (b.nparams + i) = true) :
    restoreSafe ns ms us b.nparams (b.fieldTyPM nm m c D' L i) D' = true := by
  unfold SBlock.fieldTyPM
  simp only
  split
  · exact restoreSafe_place hns (by omega) hD (fun p hp => σ1_par hp) hfld
  · have h := restoreSafe_subst (n := b.nparams) (us := us) hns
      (f := fun k => if k < i then b.projAppM nm m D' L (i - 1 - k) else var D' (b.nparams - 1 - (k - i)))
      (fun k => by
        split
        · exact mentions_projAppM (hnm _ (by omega))
        · exact mentions_var)
      (d := b.nparams + i) (d' := D') (by omega) hD
      (fun p hp => by
        rw [if_neg (by omega)]
        simp only [var]
        congr 1
        omega)
      _ 0 (by simpa using hfld)
    simpa using h

theorem projTyPM_restoreSafeTop (hns : ∀ c ∈ ns, c ∈ ms) {j i : Nat}
    (hpar : ∀ A ∈ b.params, mentions ms A = false)
    (hidx : ∀ A ∈ (b.types[j]!).indices, mentions ms A = false) (hnm : ∀ k < i, nm k ∉ ms)
    (hfld : restoreSafe ns ms (ownLevels b.uvars) b.nparams (c.fields[i]!).ty (b.nparams + i) = true) :
    restoreSafeTop ns ms (ownLevels b.uvars) b.nparams (b.projTyPM nm j c i) = true := by
  have hn : b.params.length = b.nparams := rfl
  unfold restoreSafeTop SBlock.projTyPM SBlock.projTelM
  simp only
  rw [List.append_assoc, BlockModel.forallTel_append, BlockModel.forallTel_append]
  show restoreSafeTop.go _ _ _ _ b.params.length _ 0 = true
  refine restoreSafeTop_go_forallTel _ _ 0 hpar ?_
  rw [Nat.zero_add, hn]
  refine restoreSafe_forallTel_of _ _ (fun k hk => ?_) ?_
  · simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    refine restoreSafe_place hns (by omega) (by omega) (fun p hp => σ1_par hp) ?_
    exact restoreSafe_of_not_mentions (mentions_mono hns (hidx _ (getElem!_mem' hk)))
  · simp only [List.length_map, List.length_range, Spec.forallTel, restoreSafe, Bool.and_eq_true]
    refine ⟨restoreSafe_appN_vars hns (by omega) (mentions_vars), ?_⟩
    exact fieldTyPM_restoreSafe hns (by omega) hnm hfld

theorem etaFields_restoreSafe (hns : ∀ c ∈ ns, c ∈ ms) {k : Nat} (hk : k < c.fields.length)
    (hfld : restoreSafe ns ms us b.nparams (c.fields[k]!).ty (b.nparams + k) = true) :
    restoreSafe ns ms us b.nparams ((b.etaFields c b.nparams)[k]'(by simp [SBlock.etaFields]; exact hk))
      (b.nparams + k) = true := by
  simp only [SBlock.etaFields, List.getElem_map, List.getElem_range]
  exact restoreSafe_consumeAnn hns _
    (restoreSafe_place hns (by omega) (by omega) (fun p hp => σ1_par hp) hfld)

/-- Each part of the projection-iota rule of field `i` is restore-safe. -/
theorem projIotaPM_restoreSafeTop (hns : ∀ c ∈ ns, c ∈ ms) {i : Nat} (hi : i < c.fields.length)
    (hpar : ∀ A ∈ b.params, mentions ms A = false) (hcidx : ∀ t ∈ c.idx, mentions ms t = false)
    (hnm : nm i ∉ ms)
    (hfld : ∀ k < c.fields.length,
      restoreSafe ns ms (ownLevels b.uvars) b.nparams (c.fields[k]!).ty (b.nparams + k) = true) :
    restoreSafeTop ns ms (ownLevels b.uvars) b.nparams (b.projIotaPM nm c i).lhs = true ∧
    restoreSafeTop ns ms (ownLevels b.uvars) b.nparams (b.projIotaPM nm c i).rhs = true ∧
    restoreSafeTop ns ms (ownLevels b.uvars) b.nparams (b.projIotaPM nm c i).type = true := by
  have hn : b.params.length = b.nparams := rfl
  have hEl : (b.etaFields c b.nparams).length = c.fields.length := by simp [SBlock.etaFields]
  have hE : ∀ k (hk : k < (b.etaFields c b.nparams).length),
      restoreSafe ns ms (ownLevels b.uvars) b.nparams (b.etaFields c b.nparams)[k] (b.nparams + k) = true :=
    fun k hk => etaFields_restoreSafe hns (hEl ▸ hk) (hfld k (hEl ▸ hk))
  have hns' : ns.contains (nm i) = false := by
    cases h : ns.contains (nm i)
    · rfl
    · exact absurd (hns _ (List.contains_iff_mem.mp h)) hnm
  unfold restoreSafeTop SBlock.projIotaPM
  simp only
  refine ⟨?_, ?_, ?_⟩
  · rw [lamTel_append]
    show restoreSafeTop.go _ _ _ _ b.params.length _ 0 = true
    refine restoreSafeTop_go_lamTel _ _ 0 hpar ?_
    rw [Nat.zero_add, hn]
    refine restoreSafe_lamTel_of _ _ hE ?_
    rw [hEl]
    refine restoreSafe_appN_of_not_ns hns' _ fun a ha => ?_
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
    rcases ha with ((ha | ⟨t, ht, rfl⟩) | rfl)
    · exact restoreSafe_var_mem ha
    · exact restoreSafe_place hns (by omega) (by omega) (fun p hp => σ1_par hp)
        (restoreSafe_of_not_mentions (mentions_mono hns (hcidx t ht)))
    · exact restoreSafe_appN_vars hns (by omega) mentions_vars
  · rw [lamTel_append]
    show restoreSafeTop.go _ _ _ _ b.params.length _ 0 = true
    refine restoreSafeTop_go_lamTel _ _ 0 hpar ?_
    rw [Nat.zero_add, hn]
    exact restoreSafe_lamTel_of _ _ hE restoreSafe_bvar
  · rw [BlockModel.forallTel_append]
    show restoreSafeTop.go _ _ _ _ b.params.length _ 0 = true
    refine restoreSafeTop_go_forallTel _ _ 0 hpar ?_
    rw [Nat.zero_add, hn]
    refine restoreSafe_forallTel_of _ _ hE ?_
    rw [hEl]
    have h := restoreSafe_liftN (us := ownLevels b.uvars) hns (Nat.le_add_right b.nparams i)
      (c.fields.length - i) (hE i (hEl ▸ hi))
    rw [show b.nparams + i + (c.fields.length - i) = b.nparams + c.fields.length by omega,
      getElem_eq_getElem! (hEl ▸ hi)] at h
    exact h

end Proj

/-! ## Restoring a term that names no auxiliary recursor

`RBlock.restoreP` restores with `auxRecTable`; on a term naming none of its keys that is restoring with `[]`, which
`NestCanon.restore` describes. -/

section NoRec
variable {tr : Translated} {auxRec : List (Name × Name)} {n : Nat}

theorem restoreNode_noRec {d : Nat} {t : VExpr} (h : mentions (auxRec.map (·.1)) t = false) :
    tr.restoreNode auxRec n d t = tr.restoreNode [] n d t := by
  cases t with
  | const c ls =>
    have hf : auxRec.find? (·.1 == c) = none := find_rec_none fun p hp hpc => by
      have hm : (auxRec.map (·.1)).contains c = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hp, hpc⟩)
      simp only [mentions, hm] at h
      cases h
    simp only [Translated.restoreNode, hf, List.find?_nil]
  | _ => rfl

theorem restoreBody_noRec : ∀ (t : VExpr) (d : Nat), mentions (auxRec.map (·.1)) t = false →
    tr.restoreBody auxRec n t d = tr.restoreBody [] n t d := by
  intro t
  induction t with
  | bvar i => intro d _; rw [restoreBody_bvar, restoreBody_bvar]
  | sort u => intro d _; rw [restoreBody_sort, restoreBody_sort]
  | const c ls =>
    intro d h
    have hn := restoreNode_noRec (tr := tr) (n := n) (d := d) h
    cases hr : tr.restoreNode [] n d (.const c ls) with
    | some r => rw [restoreBody_some _ _ _ _ (hn.trans hr), restoreBody_some _ _ _ _ hr]
    | none => rw [restoreBody_const _ _ _ _ (hn.trans hr), restoreBody_const _ _ _ _ hr]
  | app f x ihf ihx =>
    intro d h
    have hn := restoreNode_noRec (tr := tr) (n := n) (d := d) h
    simp only [mentions, Bool.or_eq_false_iff] at h
    cases hr : tr.restoreNode [] n d (.app f x) with
    | some r => rw [restoreBody_some _ _ _ _ (hn.trans hr), restoreBody_some _ _ _ _ hr]
    | none => rw [restoreBody_app _ _ _ _ (hn.trans hr), restoreBody_app _ _ _ _ hr, ihf d h.1, ihx d h.2]
  | lam A b ihA ihb =>
    intro d h
    simp only [mentions, Bool.or_eq_false_iff] at h
    rw [restoreBody_lam, restoreBody_lam, ihA d h.1, ihb (d + 1) h.2]
  | forallE A b ihA ihb =>
    intro d h
    simp only [mentions, Bool.or_eq_false_iff] at h
    rw [restoreBody_forallE, restoreBody_forallE, ihA d h.1, ihb (d + 1) h.2]

theorem strip_mentions {ns : List Name} : ∀ (k : Nat) (e : VExpr), mentions ns e = false →
    mentions ns (Translated.restore.strip k e).2 = false
  | 0, _, h => h
  | k + 1, .forallE A b, h | k + 1, .lam A b, h => by
    simp only [mentions, Bool.or_eq_false_iff] at h
    exact strip_mentions k b h.2
  | _ + 1, .bvar _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h | _ + 1, .app _ _, h => h

theorem restore_noRec {e : VExpr} (h : mentions (auxRec.map (·.1)) e = false) :
    tr.restore auxRec n e = tr.restore [] n e := by
  unfold Translated.restore
  have hb := strip_mentions n e h
  revert hb
  cases Translated.restore.strip n e with
  | mk As body =>
    intro hb
    simp only []
    rw [restoreBody_noRec _ _ hb]

end NoRec

end Soulgem.Nested
