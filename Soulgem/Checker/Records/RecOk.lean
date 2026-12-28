module

public import Soulgem.Checker.Records.See

@[expose] public section

namespace Soulgem.R

variable {Φ : Table}

section
variable {B : Judge Φ} [B.Lawful] {m : Mem} {G : Ghost} {E τ : Nat → Nat} {I x D : Nat} {A p : Tree} {ps us}

theorem closed_use {t : Tree} (hr : ∀ i, ¬ t.reads i) (ps us) :
    (t.instL ps us).close (fun _ => .sort .zero) 0 = t.instL ps us :=
  Tree.close_closed _ _ 0 fun j h => absurd ((Tree.reads_instL _ _ _ j).mp h) (hr j)

theorem env_none {W : Named B} {M : Nat → Prop} (h : ∀ i, ¬ M i) : EnvOk m G W 0 E τ M fun _ => .sort .zero :=
  ⟨fun _ _ h => h, fun i hi => absurd hi (h i)⟩

theorem type_fact {Z : RawLevel → Prop} (h : Jd m G B 0 E τ I A fun W s => ∃ l, Z l ∧ W.HasType s (.sort l)) (o : Owed m G B) (hi : G.inst I = some (ps, us))
    (hr : ∀ i, ¬ A.reads i) : TypeFact B ps us Z A := fun w ft hs => by
  have := h o ps us hi ⟨w, fun _ => none⟩ _ (env_none hr) ft (by rw [closed_use hr]; exact hs)
  rw [closed_use hr] at this; exact this

theorem value_fact (h : Jd m G B 0 E τ I p (HasAll 0 fun W T => Fill m G W D T)) (o : Owed m G B)
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hi : G.inst I = some (ps, us)) (hr : ∀ i, ¬ A.reads i)
    (hp : ∀ i, ¬ p.reads i) (ha : A.atoms = ∅) : ValueFact B ps us A p := fun w ft h1 h2 h3 => by
  let W : Named B := ⟨w, fun _ => none⟩
  have h4 := h o ps us hi W _ (env_none hp) ft (by rw [closed_use hp]; exact h1)
  rw [closed_use hp] at h4
  have good : W.Good (A.instL ps us) := ⟨h2, .inr h3⟩
  obtain ⟨u, f, hu⟩ := (env_none (m := m) (G := G) (E := E) (τ := τ) (W := W) hr).eval hi hD (by rw [closed_use hr]; exact good)
  rw [closed_use hr] at hu
  have b : (A.instL ps us).Below 0 := below_of_atoms (Tree.atoms_instL _ _ _ ha)
  exact HasType.expand (h4 u f (hu.1.sat h2) (b.supp hu.1) (h3.red h2 hu)) h2 h3 hu

end

section
variable (nm : Nat → Name) (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat)

def SelfSpec : Prop := ∀ m G o, Inv m G B → o < 2 ^ 32 → Runs P n .self [o] m fun m' I => ∃ G' us,
  (∀ F, Step m G B m' G' F) ∧ I < 2 ^ 32 ∧ G'.inst I = some (namesAt nm m o, us) ∧ Params (namesAt nm m o) us

def BaseSpec : Prop := ∀ m G I, Inv m G B → (G.inst I).isSome → I < 2 ^ 32 →
  Runs P n .base [I] m fun m' _ => ∃ G' E τ, Step m G B m' G' 0 ∧ rd m' .gl 9 = I ∧ CtxOk m' G' 0 E τ I

def RecSameSpec : Prop := ∀ m G a b, Inv m G B → Runs P n .eqsame [a, b] m fun m' x => m' = m ∧ (x ≠ 0 → PairOk m G B a b)

end

def still : List Col := [.ck, .cl, .ct, .cp, .co]

structure Callees (nm : Nat → Name) (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) (n : Nat) : Prop where
  self : SelfSpec nm C.B P n
  base : BaseSpec C.B P n
  sort : @SortSpec Φ C.B (seenStat C) _ P n
  eval : EvalSpec C.B P n .eval
  check : @CheckSpec Φ C.B (seenStat C) _ P n

def Leaves (P : Fn → Stmt) (S : List Fn) : Prop :=
  Spares P S still [4, 96] ∧ ∀ f ∈ [Fn.self, .base, .sort, .eval, .check], f ∈ S

variable {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] {P : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' G'' : Ghost}
  {l : Loc} {Q : Mem → Loc → Prop}

theorem RowIs.extra {r : Nat} {c : Name} (h : RowIs nm C m G r c) : ExtraAxiom Φ c ↔ rd m .ck r = 7 := by
  unfold RowIs at h
  split at h
  · next ps A hd =>
    rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h => absurd h2 h.2, fun h => by omega⟩
    · exact ⟨fun _ => h1, fun _ => ⟨⟨ps, A, hd⟩, h2⟩⟩
  all_goals first
    | exact h.elim
    | next hd => exact ⟨fun ⟨⟨_, _, h1⟩, _⟩ => (by rw [hd] at h1; cases h1), fun h' => (by first | (have := h.1; omega) | omega)⟩

structure Mid (C : Fixed Φ) [Tabs C.B] (m : Mem) (G : Ghost) (r : Nat) (c : Name) : Prop where
  inv : Inv m G C.B
  row : C.record r = some c
  extra : ExtraAxiom Φ c ↔ rd m .ck r = 7
  limit : limit m = r
  checked : Owed m G C.B → C.Ok c (C.pf c)
  noted : ∀ a ∈ ext Φ c (C.pf c), RecNoted C m a

theorem Mid.mark {r : Nat} {c : Name} (h : Mid C m G r c) (H : RecHost nm C)
    (ho : rd m .co r = 0 ∧ rd m .ck r ≠ 7 ∧ soiled m ≠ epoch m ∨
      rd m .co r ≠ 0 ∧ (rd m .ck r = 7 ∨ ∃ a ∈ ext Φ c (C.pf c), C.out a = true)) (o : Owed m G C.B) :
    Mark Φ C.Ok C.rank C.out c (C.pf c) := by
  obtain ⟨-, a1, a2, -⟩ := (H.get h.inv.tabs).row r c h.row
  refine ⟨h.checked o, fun a ha => ?_, ?_⟩
  · obtain ⟨b1, b2, -⟩ := h.noted a ha
    exact ⟨b1, by rw [a1, ← h.limit]; exact b2⟩
  · rw [a2, h.extra]
    rcases ho with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ⟨fun h => absurd h1 h, fun h' => h'.elim (fun h => absurd h h2) fun ⟨a, ha, hx⟩ =>
        absurd ((h.noted a ha).2.2 hx) h3⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩

theorem index_eq {w i : Nat} (hi : i < 3) : (w / 2 ^ 27 % 2 ^ 31 * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf w * 3 + i :=
  part_index hi

theorem wp_path (H : RecHost nm C) (hI : Inv m G C.B) {X : Set Name} {tt : Tree} (ht : G.term (l 8) = some tt)
    (hX : tt.consts Φ ⊆ X) (hQ : ∀ l', (∃ a ∈ X, C.out a = true ∧ C.rank a ≤ l' 11) → l' 0 = l 0 → Q m l') :
    wp P (fun _ => True) n pathP Q m l := by
  have R := H.get hI.tabs
  have fin : ∀ {S : Name} {v : Nat}, G.name v = some S → Φ.home S ∈ X → rd m .ci v ≠ 0 →
      ∃ a ∈ X, (C.out a = true ↔ rd m .co (rd m .ci v) ≠ 0) ∧ C.rank a ≤ rd m .ci v := fun h1 h2 h3 =>
    ⟨_, h2, (R.home _ _ h1 h3).2.2, (R.home _ _ h1 h3).2.1⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ l' 0 = l 0 ∧
    (l' 11 = 0 → ∃ tt, G.term (l' 8) = some tt ∧ tt.consts Φ ⊆ X) ∧
    (l' 11 ≠ 0 → ∃ a ∈ X, (C.out a = true ↔ rd m .co (l' 11) ≠ 0) ∧ C.rank a ≤ l' 11)) ?_ ?_ ?_)))))
  · exact ⟨rfl, rfl, fun _ => ⟨tt, ht, hX⟩, fun h => absurd rfl h⟩
  · rintro k - m' v ⟨rfl, h0, h1, -⟩ hv
    obtain ⟨tt, ht, hX⟩ := h1 hv
    have hv : v 11 = 0 := hv
    have hn := (hI.terms _ tt ht).node
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun c1 => ?_) fun c1 => wp_ite (fun c2 => ?_) fun c2 =>
      wp_ite (fun c3 => ?_) fun c3 => wp_seq (wp_need fun c4 => ?_)))))))
    all_goals evloc at *
    · have key : ∃ a b, G.term (fnOf (rd m' .nd (v 8))) = some a ∧ G.term (argOf (rd m' .nd (v 8))) = some b ∧
          a.consts Φ ⊆ X ∧ b.consts Φ ⊆ X := by
        cases hn with
        | @app f a _ h1 h2 => exact ⟨f, a, h1, h2, fun x hx => hX (.inl hx), fun x hx => hX (.inr hx)⟩
        | @lam A b _ h2 => exact ⟨A, b, R.binder _ A b (.inl ht), h2, fun x hx => hX (.inl hx), fun x hx => hX (.inr hx)⟩
        | @pi A b _ h2 => exact ⟨A, b, R.binder _ A b (.inr ht), h2, fun x hx => hX (.inl hx), fun x hx => hX (.inr hx)⟩
        | _ => omega
      obtain ⟨a, b, h1, h2, h3, h4⟩ := key
      refine wp_ite (fun _ => wp_set ?_) fun _ => wp_set ?_
      · exact ⟨rfl, h0, fun _ => ⟨a, h1, h3⟩, fun h => absurd hv h⟩
      · exact ⟨rfl, h0, fun _ => ⟨b, h2, h4⟩, fun h => absurd hv h⟩
    · have : ∃ c vs, tt = .const c vs ∧ G.name (idxOf (rd m' .nd (v 8))) = some c := by
        cases hn with
        | const _ a b => exact ⟨_, _, rfl, a⟩
        | _ => omega
      obtain ⟨c, vs, rfl, hc⟩ := this
      refine wp_seq (wp_set (wp_need fun h5 => ?_))
      exact ⟨rfl, h0, fun h => absurd h h5, fun _ => fin hc (hX rfl) h5⟩
    · have : ∃ A x b, tt = .letE A x b ∧ G.term (part m' (v 8) 1) = some x ∧ G.term (part m' (v 8) 2) = some b := by
        cases hn with
        | letE _ a b => exact ⟨_, _, _, rfl, a, b⟩
        | _ => omega
      obtain ⟨A, x, b, rfl, hx, hb⟩ := this
      have hA := R.letE _ A x b ht
      refine wp_seq (wp_need fun h5 => ?_)
      evloc at *
      have key : ∃ s, G.term (part m' (v 8) (rd m' .rp (v 9))) = some s ∧ s.consts Φ ⊆ X := by
        obtain h | h | h : rd m' .rp (v 9) = 0 ∨ rd m' .rp (v 9) = 1 ∨ rd m' .rp (v 9) = 2 := by omega
        · rw [h]; exact ⟨A, hA, fun y hy => hX (.inl (.inl hy))⟩
        · rw [h]; exact ⟨x, hx, fun y hy => hX (.inl (.inr hy))⟩
        · rw [h]; exact ⟨b, hb, fun y hy => hX (.inr hy)⟩
      unfold part at key
      refine wp_ite (fun h6 => wp_set ⟨rfl, h0, fun _ => ?_, fun h => absurd hv h⟩) fun h6 =>
        wp_set ⟨rfl, h0, fun _ => ?_, fun h => absurd hv h⟩
      · rw [ite_eq_left (show v 8 < 2 ^ 30 from h6)] at key
        evloc [idxE]
        rw [index_eq h5]; exact key
      · rw [ite_eq_right (show ¬ v 8 < 2 ^ 30 from h6)] at key
        evloc [idxE]
        rw [index_eq h5]; exact key
    · obtain ⟨S, i, e, rfl, hs, he⟩ := hn.proj_of c4
      unfold pcell at hs he
      have i0 := index_eq (w := rd m' .nd (v 8)) (i := 0) (by decide)
      rw [Nat.add_zero, Nat.mod_mod] at i0
      refine wp_ite (fun _ => wp_seq (wp_ite (fun h6 => wp_set ?_) fun h6 => wp_set ?_)) fun _ =>
        wp_ite (fun h6 => wp_set ?_) fun h6 => wp_set ?_
      · rw [ite_eq_left (show v 8 < 2 ^ 30 from h6)] at hs
        refine wp_seq (wp_set (wp_need fun h5 => ?_))
        evloc [idxE, i0] at h5 ⊢
        exact ⟨trivial, h0, fun h => absurd h h5, fun _ => fin hs (hX (.inl rfl)) h5⟩
      · rw [ite_eq_right (show ¬ v 8 < 2 ^ 30 from h6)] at hs
        refine wp_seq (wp_set (wp_need fun h5 => ?_))
        evloc [idxE, i0] at h5 ⊢
        exact ⟨trivial, h0, fun h => absurd h h5, fun _ => fin hs (hX (.inl rfl)) h5⟩
      · rw [ite_eq_left (show v 8 < 2 ^ 30 from h6)] at he
        refine ⟨rfl, h0, fun _ => ⟨e, ?_, fun y hy => hX (.inr hy)⟩, fun h => absurd hv h⟩
        evloc [idxE]
        rw [index_eq (by decide)]; exact he
      · rw [ite_eq_right (show ¬ v 8 < 2 ^ 30 from h6)] at he
        refine ⟨rfl, h0, fun _ => ⟨e, ?_, fun y hy => hX (.inr hy)⟩, fun h => absurd hv h⟩
        evloc [idxE]
        rw [index_eq (by decide)]; exact he
  · rintro m' v ⟨rfl, h0, -, h1⟩ hv
    obtain ⟨a, ha, h2, h3⟩ := h1 hv
    exact wp_need fun h => hQ v ⟨a, ha, h2.mpr h, h3⟩ h0

theorem RowIs.head {r : Nat} {c : Name} (h : RowIs nm C m G r c) (h2 : rd m .ck r ≠ 2) (h6 : rd m .ck r ≠ 6) :
    ∃ ps A, HeadIs nm m G r ps A ∧
      ((rd m .ck r = 3 ∨ rd m .ck r = 7) ∧ ext Φ c (C.pf c) = A.consts Φ ∧
        (∀ us Z, TypeShown (C.At c) ps us Z A → C.Ok c (C.pf c)) ∨
      (rd m .ck r ≠ 3 ∧ rd m .ck r ≠ 7) ∧ (rd m .cp r ≠ 0 → ∃ p, G.term (rd m .cp r - 1) = some p ∧
        ext Φ c (C.pf c) = A.consts Φ ∪ p.consts Φ ∧ ∀ us (Z : RawLevel → Prop), TypeShown (C.At c) ps us Z A → ValueShown (C.At c) ps us A p →
          (rd m .ck r = 1 → ∀ l, Z l → LevelEq l .zero) → C.Ok c (C.pf c))) := by
  unfold RowIs at h
  split at h
  · next ps A hd =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨ps, A, h2, .inl ⟨h1.imp And.left And.left, by simp [ext, hd, h3, RawDecl.consts],
      fun us Z a => h3 ▸ C.okAxiom hd a⟩⟩
  · next ps A v hd =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨ps, A, h2, .inr ⟨by omega, fun h => ⟨v, h4 h, by simp [ext, hd, h3, RawDecl.consts],
      fun us Z a b _ => h3 ▸ C.okDef hd a b⟩⟩⟩
  · next ps A hd =>
    obtain ⟨h1, h2, h4⟩ := h
    refine ⟨ps, A, h2, .inr ⟨by omega, fun h => ?_⟩⟩
    obtain ⟨p, h3, h5⟩ := h4 h
    exact ⟨p, h5, by simp [ext, hd, h3, RawDecl.consts], fun us Z a b g => h3 ▸ C.okThm hd (g h1) a b⟩
  · next ps A hd =>
    obtain ⟨h1, h2, h4⟩ := h
    refine ⟨ps, A, h2, .inr ⟨by omega, fun h => ?_⟩⟩
    obtain ⟨p, h3, h5⟩ := h4 h
    exact ⟨p, h5, by simp [ext, hd, h3, RawDecl.consts], fun us Z a b _ => h3 ▸ C.okOpaque hd a b⟩
  · exact absurd h h2
  · exact absurd h.1 h6
  · exact h.elim

theorem Seen.plain {I : Nat} {t : Tree} {ps us} {c : Name} (h : Seen C m G I t) (hi : G.inst I = some (ps, us)) (ha : t.atoms = ∅)
    (hc : limit m = C.rank c) (hp : Params ps us) :
    RecPlain ps t ∧ FitsFact (C.At c) ps us t ∧ ∀ a ∈ t.consts Φ, RecNoted C m a := by
  have hf := h.fits hc hp hi
  obtain ⟨_, _, h1, h2, -, -, h3⟩ := h
  cases h1.symm.trans hi
  exact ⟨⟨ha, h2⟩, hf, h3⟩

theorem limit_new {r : Nat} (hr : r < 2 ^ 32) (he : epoch m < 2 ^ 32) : limit (wr m .gl 96 (epoch m * 2 ^ 32 + r)) = r := by
  have h1 := gl_wr m 96 (epoch m * 2 ^ 32 + r) 96 (by omega) (by decide) (by decide)
  have h2 : epoch (wr m .gl 96 (epoch m * 2 ^ 32 + r)) = epoch m := gl_wr _ _ _ _ (by omega) (by decide) (by decide)
  rw [limit, h1, h2, ite_eq_left rfl]; omega

theorem limit_edit {r : Nat} (hr : r < 2 ^ 32) (he : epoch m < 2 ^ 32) (h : limit m ≤ r) : Edit C.B m G (wr m .gl 96 (epoch m * 2 ^ 32 + r)) := by
  have g : ∀ i < 2 ^ 32, i ≠ 96 → rd (wr m .gl 96 (epoch m * 2 ^ 32 + r)) .gl i = rd m .gl i := fun i hi h1 => by
    rw [gl_wr _ _ _ _ (by omega) (by decide) hi, ite_eq_right h1]
  exact {
    col := fun c h _ i => rd_wr_col h _ _ _ _
    gl := fun i hi _ h2 => g i hi (by omega)
    owed := .inl (g 8 (by decide) (by decide))
    limit := by
      rw [limit_new hr he]; exact h
    soiled := fun h => (g 97 (by decide) (by decide)).trans (h.trans (g 4 (by decide) (by decide)).symm) }

theorem limit_step (H : RecHost nm C) (hI : Inv m G C.B) {r : Nat} (hr : r < 2 ^ 32) (h : limit m ≤ r) :
    ∀ F, Step m G C.B (wr m .gl 96 (epoch m * 2 ^ 32 + r)) G F := by
  have e : Edit C.B m G (wr m .gl 96 (epoch m * 2 ^ 32 + r)) := limit_edit hr (epoch_lt hI) h
  have he := epoch_lt hI
  have g : ∀ i < 2 ^ 32, i ≠ 96 → rd (wr m .gl 96 (epoch m * 2 ^ 32 + r)) .gl i = rd m .gl i := fun i hi h1 => by
    rw [gl_wr _ _ _ _ (by omega) (by decide) hi, ite_eq_right h1]
  refine H.step hI e ((H.get hI.tabs).fwd hI.toCore (e.core hI.toCore).2 rfl (g 4 (by decide) (by decide))
    (Nat.le_of_eq (g 2 (by decide) (by decide)).symm)
    ⟨Nat.le_of_eq (g 8 (by decide) (by decide)).symm, fun j _ => ⟨rd_wr_col (by decide) .., rd_wr_col (by decide) ..⟩⟩
    (fun c hc i => rd_wr_col (by rintro rfl; revert hc; decide) ..) (fun i hi => g i (by revert i; decide) (by revert i; decide)) fun i h1 h2 => g i (by omega) (by omega)) ?_
  exact fun r c _ h1 => .inl (by rwa [rd_wr_col (by decide)] at h1)

def RecFound (C : Fixed Φ) [Tabs C.B] (m : Mem) (l : Loc) : Prop := ∃ G c, Mid C m G (l 0) c ∧
  (rd m .co (l 0) = 0 ∧ rd m .ck (l 0) ≠ 7 ∧ soiled m ≠ epoch m ∨
    rd m .co (l 0) ≠ 0 ∧ (rd m .ck (l 0) = 7 ∨ ∃ a ∈ ext Φ c (C.pf c), C.out a = true))

theorem wp_open (H : RecHost nm C) (hF : RecFound C m l) :
    wp P (fun _ => True) n (.store .gl #98 &0 ;; .store .gl #99 (R.C 4)) (fun m' _ => ∃ G', Inv m' G' C.B) m l := by
  obtain ⟨G, c, h, ho⟩ := hF
  generalize hr : l 0 = r at h ho
  refine wp_seq (wp_store (wp_store ?_))
  have R := H.get h.inv.tabs
  have hr2 := (R.row r c h.row).1
  have he : epoch m < 2 ^ 64 := rd_lt m .gl 4
  have e4 : rd (wr m .gl 98 r) .gl 4 = epoch m := by
    rw [gl_wr _ _ _ _ (by omega) (by decide) (by decide)]; rfl
  evloc [hr, e4]
  generalize hm' : wr (wr m .gl 98 r) .gl 99 (epoch m) = m'
  have g : ∀ i < 2 ^ 32, rd m' .gl i = if i = 99 then epoch m else if i = 98 then r else rd m .gl i := fun i hi => by
    rw [← hm', gl_wr _ _ _ _ he (by decide) hi, gl_wr _ _ _ _ (by omega) (by decide) hi]
  have q : ∀ c, c ≠ .gl → ∀ i, rd m' c i = rd m c i := fun c h i => by
    rw [← hm', rd_wr_col h, rd_wr_col h]
  have g' : ∀ i < 2 ^ 32, i ≠ 98 → i ≠ 99 → rd m' .gl i = rd m .gl i := fun i hi h1 h2 => by
    rw [g i hi, ite_eq_right h2, ite_eq_right h1]
  have e : Edit C.B m G m' := {
    col := fun c h _ i => q c h i
    gl := fun i hi _ h2 => g' i hi (by omega) (by omega)
    owed := .inl (g' 8 (by decide) (by decide) (by decide))
    limit := Nat.le_of_eq (limit_eq (g' 96 (by decide) (by decide) (by decide)) (g' 4 (by decide) (by decide) (by decide))).symm
    soiled := fun h => (g' 97 (by decide) (by decide) (by decide)).trans (h.trans (g' 4 (by decide) (by decide) (by decide)).symm) }
  refine ⟨G, (H.step h.inv e ⟨R.toStated.same rfl rfl (fun c hc => q c (by rintro rfl; revert hc; decide)) (fun i hi => g' i (by revert i; decide) (by revert i; decide) (by revert i; decide)) fun k hk =>
    g' _ (by omega) (by omega) (by omega), ?_, ?_⟩ (fun r c _ h1 => .inl (by rwa [q .cm (by decide)] at h1)) 0).inv⟩
  · show rd m' .gl 99 ≤ rd m' .gl 2
    rw [g 99 (by decide), g' 2 (by decide) (by decide) (by decide)]
    exact (Core.epoch_le h.inv.toCore).2
  · intro x h1 _ o
    replace h1 : C.record (rd m' .gl 98) = some x := h1
    rw [g 98 (by decide)] at h1
    cases h.row.symm.trans h1
    let _ := seenStat C
    exact h.mark H ho (e.back h.inv.toCore o)

theorem wp_outside (H : RecHost nm C) {r : Nat} {c : Name} (h : Mid C m G r c)
    (ht : ∀ t, t = l 2 ∨ t = l 6 → ∃ tt, G.term t = some tt ∧ tt.consts Φ ⊆ ext Φ c (C.pf c)) (h0 : l 0 = r)
    (h1 : l 1 = rd m .ck r) :
    wp P (fun _ => True) n (.ite (L .co &0 ≐ #0) (need (.not (&1 ≐ #7) ⋏ .not (R.C 97 ≐ R.C 4)))
      (.ite (&1 ≐ #7) .skip (.ite (L .rp #0 ≐ #0) (8 ≔ &2) (8 ≔ &6) ;; pathP))) (RecFound C) m l := by
  subst h0
  refine wp_ite (fun c1 => wp_need fun ⟨c2, c3⟩ => ⟨G, c, h, .inl ⟨c1, h1 ▸ c2, c3⟩⟩) fun c1 =>
    wp_ite (fun c2 => wp_skip ⟨G, c, h, .inr ⟨c1, .inl (h1 ▸ c2)⟩⟩) fun c2 => ?_
  have fin : ∀ v : Loc, (∃ a ∈ ext Φ c (C.pf c), C.out a = true) → v 0 = l 0 → RecFound C m v := fun v hv e =>
    ⟨G, c, e ▸ h, .inr ⟨e ▸ c1, .inr hv⟩⟩
  refine wp_seq (wp_ite (fun _ => wp_set ?_) fun _ => wp_set ?_)
  · obtain ⟨tt, a, b⟩ := ht _ (.inl rfl)
    exact wp_path H h.inv (tt := tt) a b fun v ⟨a, h1, h2, _⟩ => fin v ⟨a, h1, h2⟩
  · obtain ⟨tt, a, b⟩ := ht _ (.inr rfl)
    exact wp_path H h.inv (tt := tt) a b fun v ⟨a, h1, h2, _⟩ => fin v ⟨a, h1, h2⟩

theorem Apart.still {gs : List Nat} (h : Apart still gs m m') {c : Col} (hc : c ∈ still) (i : Nat) :
    rd m' c i = rd m c i := h.1 c hc (by rintro rfl; revert hc; decide) i

theorem set_self (l : Loc) (r : Nat) (h : l 0 = r) : ∃ l', l = set l' 0 r :=
  ⟨l, by funext x; simp only [set]; split <;> simp_all⟩

theorem const_ok {S : List Fn} (H : RecHost nm C) (hc : ∀ k < n, Callees nm C P k)
    (hO : Spares P outer own [8, 9, 96, 97]) (hL : Leaves P S) {r : Nat} {c : Name} (hI : Inv m G C.B) (h0 : l 0 = r)
    (h1 : l 1 = rd m .ck r) (hl : limit m = r) (hrc : C.record r = some c) (k2 : rd m .ck r ≠ 2) (k6 : rd m .ck r ≠ 6) (kn : rd m .ci (rowName m r) = r) :
    wp P (fun _ => True) n constP (RecFound C) m l := by
  let _ := seenStat C
  have hO : Spares P outer own (8 :: 9 :: @Stat.gls Φ C.B (seenStat C)) := hO
  obtain ⟨l, rfl⟩ : ∃ l', l = set (set l' 0 r) 1 (rd m .ck r) :=
    ⟨l, by funext x; simp only [set]; split <;> [simp_all; split <;> simp_all]⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h3 => ?_)))))
  evloc [closedE] at h3 ⊢
  have R := H.get hI.tabs
  obtain ⟨ps, A, ⟨hps, hA⟩, hrow⟩ := ((R.row r c hrc).2.2.2 kn).head k2 k6
  have ex := ((R.row r c hrc).2.2.2 kn).extra
  have rk := (R.row r c hrc).2.1
  have rA := closed_of_mask (hI.terms _ _ hA) h3
  have aA := R.atoms _ _ hA
  refine wp_seq (call_of (fun k hk' => ((hc k hk').self m G (rd m .cl r) hI (rd_lt m .cl _)).spares hL.1
    (hL.2 _ (by simp))) ?_)
  rintro m₂ I ⟨⟨G₂, us, S₂, hI32, i₂, hpar⟩, a₂⟩
  rw [hps] at i₂ hpar
  refine wp_seq (call_of (fun k hk' => ((hc k hk').base m₂ G₂ I (S₂ 0).inv (by rw [i₂]; rfl) hI32).spares hL.1 (hL.2 _ (by simp))) ?_)
  rintro m₃ _ ⟨⟨G₃, E, τ, S₃, rfl, c₃⟩, a₃⟩
  have t₃ : G₃.term (rd m .ct r) = some A := by
    rw [S₃.grow.ghost.term, (S₂ 0).grow.ghost.term]; exact hA
  have none : ∀ {t : Tree}, (∀ i, ¬ t.reads i) → ∀ i, t.reads i → i < 0 := fun h i hi => absurd hi (h i)
  refine wp_seq (call_of (fun k hk' => ((hc k hk').sort m₃ G₃ (rd m .ct r) A 0 E τ _ border S₃.inv t₃ trivial (none rA) rfl c₃
    (Nat.le_refl _) (by decide)).spares hL.1 (hL.2 _ (by simp))) ?_)
  rintro m₄ x ⟨⟨G₄, S₄, hx, g₄⟩, a₄⟩
  have a14 : Apart still [4, 96] m m₄ := a₂.trans (a₃.trans a₄)
  have i₄ : G₄.inst (rd m₃ .gl 9) = some (ps, us) := S₄.step.grow.ghost.inst (S₃.grow.ghost.inst i₂)
  have t₄ : G₄.term = G.term := S₄.step.grow.ghost.term.trans (S₃.grow.ghost.term.trans (S₂ 0).grow.ghost.term)
  have s₄ : ∀ c ∈ still, ∀ i, rd m₄ c i = rd m c i := fun c hc i =>
    a14.still hc i
  have L₄ : limit m₄ = r := (limit_eq (a14.2 96 (by simp) (by decide)) (a14.2 4 (by simp) (by decide))).trans hl
  have g₄' : Got m₄ G₄ C.B 0 E τ (rd m₃ .gl 9) A fun _ W s => ∃ l, SortV m₄ G₄ x l ∧ W.HasType s (.sort l) := g₄
  obtain ⟨p₄, f₄, n₄⟩ := Seen.plain g₄.1 i₄ aA (L₄.trans rk.symm) hpar
  refine wp_seq (wp_ite (fun hk => wp_set (wp_outside (G := G₄) H (r := r) (c := c) ?_ ?_ ?_ ?_)) fun hk => ?_)
  · rcases hrow with ⟨-, h5, h6⟩ | ⟨h5, -⟩
    · exact ⟨S₄.step.inv, hrc, by rw [s₄ .ck (by decide)]; exact ex, L₄, fun o => h6 us _ ⟨hpar, p₄, type_fact (g₄'.2 0 (Nat.le_refl _)) o i₄ rA, f₄⟩, by rw [h5]; exact n₄⟩
    · exact absurd hk (not_or.mpr h5)
  · rcases hrow with ⟨-, h5, -⟩ | ⟨h5, -⟩
    · exact fun t h => by rcases h with rfl | rfl <;> exact ⟨A, by rw [t₄]; exact hA, by rw [h5]⟩
    · exact absurd hk (not_or.mpr h5)
  · rfl
  · exact (s₄ .ck (by decide) r).symm
  · obtain ⟨-, hrow⟩ := hrow.resolve_left fun h => hk h.1
    have cont : ∀ v : Loc, v 0 = r → v 1 = rd m .ck r → v 2 = rd m .ct r → v 6 = rd m .cp r →
        (rd m .ck r = 1 → ∀ l, SortV m₄ G₄ x l → LevelEq l .zero) →
        ∀ Q, (∀ m' G' v, Mid C m' G' r c →
          (∀ t, t = v 2 ∨ t = v 6 → ∃ tt, G'.term t = some tt ∧ tt.consts Φ ⊆ ext Φ c (C.pf c)) → v 0 = r → v 1 = rd m' .ck r → Q m' v) →
        wp P (fun _ => True) n (need (.not (&6 ≐ #0)) ;; 6 ≔ &6 ⊟ #1 ;; need (closedE &6) ;;
          .call 5 .eval [&2, #1, me, #border] ;; .call 7 .check [&6, #1, &5, #border]) Q m₄ v := by
      intro v v0 v1 v2 v6 hz Q hQ
      refine wp_seq (wp_need fun h4 => wp_seq (wp_set (wp_seq (wp_need fun h5 => ?_))))
      evloc [closedE, v6] at h4 h5 ⊢
      have cp32 : rd m .cp r < 2 ^ 32 := rd_lt m .cp r
      have e6 : (rd m .cp r + 2 ^ 64 - 1) % 2 ^ 64 = rd m .cp r - 1 := by omega
      rw [e6] at h5 ⊢
      obtain ⟨p, hp, hext, hlaw⟩ := hrow h4
      have rp : ∀ i, ¬ p.reads i := closed_of_mask (S₄.step.inv.terms _ _ (by rw [t₄]; exact hp)) h5
      have ap := R.atoms _ _ hp
      have me₄ : rd m₄ .gl 9 = rd m₃ .gl 9 := S₄.me
      have c₄ : CtxOk m₄ G₄ 0 E τ (rd m₄ .gl 9) := by rw [me₄]; exact c₃.step S₄ (by decide)
      refine wp_seq (call_of (fun k hk' => (EvalSpec.to (hc k hk').eval hO (t := v 2) (tt := A) (E := E) (τ := τ) S₄.step.inv
        (by rw [t₄, v2]; exact hA) (none rA) c₄ (Nat.le_refl _) (by decide) (by rw [me₄]; exact hI32)).spares hL.1 (hL.2 _ (by simp))) ?_)
      rintro m₅ D ⟨⟨G₅, S₅, o₅⟩, a₅⟩
      have me₅ : rd m₅ .gl 9 = rd m₃ .gl 9 := S₅.me.trans me₄
      have t₅ : G₅.term = G.term := S₅.step.grow.ghost.term.trans t₄
      have c₅ : CtxOk m₅ G₅ 0 E τ (rd m₅ .gl 9) := by rw [me₅, ← me₄]; exact c₄.step S₅ (by decide)
      refine call_of (fun k hk' => ((hc k hk').check m₅ G₅ (rd m .cp r - 1) p 0 E τ _ D border S₅.step.inv (by rw [t₅]; exact hp)
        (none rp) me₅ (me₅ ▸ c₅) o₅.1 (Nat.le_refl _) (by decide)).spares hL.1 (hL.2 _ (by simp))) ?_
      rintro m₆ y ⟨⟨G₆, S₆, g₆⟩, a₆⟩
      have a46 : Apart still [4, 96] m₄ m₆ := a₅.trans a₆
      have t₆ : G₆.term = G.term := S₆.step.grow.ghost.term.trans t₅
      have S46 := S₅.trans S₆ (Nat.le_refl _) (Nat.le_refl _)
      have i₆ : G₆.inst (rd m₃ .gl 9) = some (ps, us) := S46.step.grow.ghost.inst i₄
      have gA := g₄'.step S46 S₄.step.inv (me₄ ▸ c₄) (none rA) fun _ _ _ h => h
      rw [me₄] at o₅
      have o₆ : Ok (B := C.B) m₆ G₆ (Cl m₆ G₆ A E (rd m₃ .gl 9)) D := o₅.fwd S₆.step.grow S₅.step.inv.vals fun W s hs =>
        hs.back S₆.step.grow S₅.step.inv.vals (by rw [S₅.step.grow.ghost.inst i₄]; rfl) fun i hi => absurd hi (rA i)
      have L₆ : limit m₆ = r := (limit_eq (a46.2 96 (by simp) (by decide)) (a46.2 4 (by simp) (by decide))).trans L₄
      obtain ⟨pA, fA, nA⟩ := Seen.plain gA.1 i₆ aA (L₆.trans rk.symm) hpar
      obtain ⟨pp, fp, np⟩ := Seen.plain g₆.1 i₆ ap (L₆.trans rk.symm) hpar
      refine hQ m₆ G₆ _ ⟨S₆.step.inv, hrc, by rw [a46.still (by decide), s₄ .ck (by decide)]; exact ex, L₆, fun o => ?_, ?_⟩ ?_ ?_ ?_
      · exact hlaw us _ ⟨hpar, pA, type_fact (gA.2 0 (Nat.le_refl _)) o i₆ rA, fA⟩ ⟨pp, value_fact (g₆.2 0 (Nat.le_refl _)) o o₆ i₆ rA rp aA, fp⟩ hz
      · rw [hext]; exact fun a ha => ha.elim (nA a) (np a)
      · intro t h
        simp only [set, Nat.reduceEqDiff, ite_true, ite_false] at h
        rcases h with rfl | rfl
        · exact ⟨A, by rw [t₆, v2]; exact hA, by rw [hext]; exact Set.subset_union_left⟩
        · exact ⟨p, by rw [t₆]; exact hp, by rw [hext]; exact Set.subset_union_right⟩
      · simpa only [set, Nat.reduceEqDiff, ite_false] using v0
      · simp only [set, Nat.reduceEqDiff, ite_false]
        rw [v1, a46.still (by decide), s₄ .ck (by decide)]
    refine wp_seq (wp_when (fun h1 => wp_must fun hz => ?_) fun h1 => ?_)
    · refine cont _ rfl rfl rfl rfl (fun _ l hl => ?_) _ fun m' G' v a t b d => wp_outside H a t b d
      have := hl.2
      rw [show rd m₄ .va x = 0 from hz] at this
      cases H.zero S₄.step.inv.tabs this; exact fun _ => rfl
    · exact cont _ rfl rfl rfl rfl (fun h => absurd h h1) _ fun m' G' v a t b d => wp_outside H a t b d

theorem quot_ok (H : RecHost nm C) {r : Nat} {c : Name} (hI : Inv m G C.B) (h0 : l 0 = r) (hl : limit m = r)
    (hrc : C.record r = some c) (k6 : rd m .ck r = 6) (kn : rd m .ci (rowName m r) = r) :
    wp P (fun _ => True) n quotP (RecFound C) m l := by
  subst h0
  have isq : ∀ {m G}, Inv m G C.B → rd m .ck (l 0) = 6 → rd m .ci (rowName m (l 0)) = l 0 → Φ.decl c = some .quot ∧ C.pf c = none ∧
      G.name (rd m .cp (l 0)) = some `Eq := fun hI k6 kn => by
    have h := ((H.get hI.tabs).row _ c hrc).2.2.2 kn
    unfold RowIs at h
    split at h
    · obtain ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ := h <;> omega
    · have := h.1; omega
    · have := h.1; omega
    · have := h.1; omega
    · omega
    · next hd => exact ⟨hd, h.2⟩
    · exact h.elim
  obtain ⟨hd, hp, hn⟩ := isq hI k6 kn
  have hx : ext Φ c (C.pf c) = {Φ.home `Eq} := by simp [ext, hd, hp, RawDecl.consts]
  refine wp_seq (wp_note H hI hn fun m' v S e hN => wp_seq (wp_need fun h2 => ?_))
  let _ := seenStat C
  have hI' := (S 0 0).step.inv
  have R := H.get hI'.tabs
  have k6' : rd m' .ck (l 0) = 6 := (e.2 .ck (by decide) _).trans k6
  obtain ⟨-, -, hn'⟩ := isq hI' k6' (by unfold rowName at kn ⊢; rw [e.2 .ci (by decide), e.2 .gc (by decide)]; exact kn)
  have M : Mid C m' G (l 0) c := ⟨hI', hrc, by rw [e.2 .ck (by decide)]; exact (((H.get hI.tabs).row _ c hrc).2.2.2 kn).extra, e.1.trans hl, fun _ => by rw [hp]; exact R.quot c hd, by
    rw [hx]; rintro a rfl; exact hN⟩
  refine wp_ite (fun c1 => wp_need fun c3 => ⟨G, c, M, .inl ⟨c1, ?_, c3⟩⟩) fun c1 => wp_need fun c3 =>
    ⟨G, c, M, .inr ⟨c1, .inr ⟨_, by rw [hx]; rfl, (R.home _ _ hn' h2).2.2.mpr c3⟩⟩⟩
  show rd m' .ck (l 0) ≠ 7
  omega

theorem record_ok {S : List Fn} (H : RecHost nm C) (hP : P .record = recordP) (hc : ∀ k, Callees nm C P k)
    (hO : Spares P outer own [8, 9, 96, 97]) (hL : Leaves P S) : OpOk P C .record := by
  intro m₀ G as n hI₀
  unfold Runs; rw [hP]
  refine wp_seq (wp_noPair hI₀ fun m hI => ?_)
  obtain ⟨l, hl⟩ := set_self (args as) _ rfl
  rw [hl]; generalize args as 0 = r
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h2, h1, h3⟩ => wp_seq (wp_need fun ⟨k0, k8, k2⟩ => wp_seq (wp_need fun kn => wp_seq (wp_store ?_))))))
  evloc [epochRowE] at h1 h2 h3 k0 k8 k2 kn ⊢
  have he := epoch_lt hI
  rw [row_lt he h2] at h1
  rw [epochRow_eval he h2]
  obtain ⟨c, hrc⟩ := Option.isSome_iff_exists.mp ((H.get hI.tabs).known r (Nat.not_lt.mp h3) k0 (by omega))
  rw [Nat.mod_eq_of_lt h2] at hrc
  have S₁ := (limit_step H hI h2 (Nat.not_lt.mp h1) 0).inv
  have ck : rd (wr m .gl 96 (epoch m * 2 ^ 32 + r)) .ck r = rd m .ck r := rd_wr_col (by decide) ..
  have kn : rd (wr m .gl 96 (epoch m * 2 ^ 32 + r)) .ci (rowName (wr m .gl 96 (epoch m * 2 ^ 32 + r)) r) = r := by
    rw [rowName, rd_wr_col (by decide), rd_wr_col (by decide)]; exact kn
  have l₁ := limit_new (m := m) h2 he
  refine wp_seq (wp_ite (fun h6 => ?_) fun h6 => ?_)
  · exact wp_mono (quot_ok H S₁ rfl l₁ hrc (ck.trans h6) kn) fun _ _ h => wp_open H h
  · exact wp_mono (const_ok H (fun k _ => hc k) hO hL S₁ rfl ck.symm l₁ hrc (ck ▸ k2) (ck ▸ h6) kn)
      fun _ _ h => wp_open H h

theorem typing_ok {S : List Fn} (H : RecHost nm C) (hP : P .typing = typingP) (hc : ∀ k, Callees nm C P k)
    (hO : Spares P outer own [8, 9, 96, 97]) (hL : Leaves P S) : OpOk P C .typing := by
  intro m₀ G as n hI₀
  let _ := seenStat C
  have hO : Spares P outer own (8 :: 9 :: @Stat.gls Φ C.B (seenStat C)) := hO
  unfold Runs; rw [hP]
  refine wp_seq (wp_noPair hI₀ fun m hI => ?_)
  generalize hr : args as 0 = r
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h1, h2, h3, h4, h5, h6⟩ => wp_seq (wp_store ?_))))
  evloc [epochRowE, hr] at h1 h2 h3 h4 h5 h6 ⊢
  have he := epoch_lt hI
  rw [row_lt he h1] at h2
  rw [epochRow_eval he h1]
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp ((H.get hI.tabs).used _ (Nat.lt_trans h3 (by decide)) (fun _ => h4) (fun h => absurd h3 (Nat.not_lt.mpr h)) h5)
  have S₁ := limit_step H hI h1 (Nat.not_lt.mp h2) 0
  have rA := closed_of_mask (hI.terms _ _ hA) h6
  have none : ∀ i, A.reads i → i < 0 := fun i hi => absurd hi (rA i)
  refine wp_seq (call_of (fun k _ => (hc k).self _ G _ S₁.inv (rd_lt _ .cl _)) ?_)
  rintro m₂ I ⟨G₂, us, S₂, hI32, i₂, -⟩
  refine wp_seq (call_of (fun k _ => (hc k).base m₂ G₂ I (S₂ 0).inv (by rw [i₂]; rfl) hI32) ?_)
  rintro m₃ _ ⟨G₃, E, τ, S₃, rfl, c₃⟩
  have t₃ : G₃.term (rd m .ct (as.getD 0 0)) = some A := by
    rw [S₃.grow.ghost.term, (S₂ 0).grow.ghost.term]; exact hA
  refine wp_seq (call_of (fun k _ => (hc k).sort m₃ G₃ _ A 0 E τ _ border S₃.inv t₃ trivial none rfl c₃ (Nat.le_refl _) (by decide)) ?_)
  rintro m₄ x ⟨G₄, S₄, -, -⟩
  have me₄ : rd m₄ .gl 9 = rd m₃ .gl 9 := S₄.me
  have c₄ : CtxOk m₄ G₄ 0 E τ (rd m₄ .gl 9) := by rw [me₄]; exact c₃.step S₄ (by decide)
  refine call_of (fun k _ => EvalSpec.to (hc k).eval hO S₄.step.inv (by rw [S₄.step.grow.ghost.term]; exact t₃) none
    c₄ (Nat.le_refl _) (show border ≤ 2 ^ 31 by decide) (by show rd m₄ .gl 9 < _; rw [me₄]; exact hI32)) ?_
  exact fun m₅ D ⟨G₅, S₅, _⟩ => ⟨G₅, S₅.step.inv⟩

theorem mark_ok (H : RecHost nm C) (hP : P .mark = markP) (hc : ∀ k, RecSameSpec C.B P k) : OpOk P C .mark := by
  intro m G as n hI
  unfold Runs; rw [hP]
  generalize args as = l
  refine wp_seq (wp_need fun ⟨h1, h2, h3⟩ => wp_seq (wp_set (wp_seq (wp_loop
    (fun m' v => m' = m ∧ v 0 = l 0 ∧ ∀ j < v 1, PairOk m G C.B (rd m .oa j) (rd m .ob j)) ⟨rfl, rfl, ?_⟩ ?_ ?_))))
  · exact fun j hj => absurd hj (Nat.not_lt_zero _)
  · rintro k - m' v ⟨e, h0, hj⟩ hv
    obtain rfl : m = m' := e.symm
    refine wp_seq (call_of (fun k _ => hc k m G _ _ hI) ?_)
    rintro m' y ⟨e, hy⟩
    obtain rfl : m = m' := e.symm
    refine wp_seq (wp_need fun h4 => wp_set ⟨rfl, h0, fun j h5 => ?_⟩)
    have hb : v 1 < rd m .gl 8 := hv
    have : rd m .gl 8 < 2 ^ 64 := rd_lt m .gl 8
    evloc at h5
    rw [Nat.mod_eq_of_lt (by omega)] at h5
    rcases Nat.lt_succ_iff_lt_or_eq.mp h5 with h | rfl
    · exact hj j h
    · exact hy h4
  · rintro m' v ⟨e, h0, hj⟩ hv
    obtain rfl : m = m' := e.symm
    have o : Owed m G C.B := fun j h _ _ => hj j (Nat.lt_of_lt_of_le h (Nat.not_lt.mp hv))
    have R := H.get hI.tabs
    refine wp_seq (wp_store (wp_store ?_))
    evloc [h0] at h1 h2 h3 ⊢
    generalize l 0 = r at h1 h3 ⊢
    generalize hm : wr (wr m .gl 8 0) .cm r 1 = m₁
    have g : ∀ i < 2 ^ 32, rd m₁ .gl i = if i = 8 then 0 else rd m .gl i := fun i hi => by
      rw [← hm, rd_wr_col (by decide), gl_wr _ _ _ _ (by decide) (by decide) hi]
    have q : ∀ c, c ≠ .gl → c ≠ .cm → ∀ i, rd m₁ c i = rd m c i := fun c h h' i => by
      rw [← hm, rd_wr_col h', rd_wr_col h]
    have g' : ∀ i < 2 ^ 32, i ≠ 8 → rd m₁ .gl i = rd m .gl i := fun i hi h => by rw [g i hi, ite_eq_right h]
    have e : Edit C.B m G m₁ := {
      col := q
      gl := fun i hi h _ => g' i hi h
      owed := .inr ⟨g 8 (by decide), o⟩
      limit := Nat.le_of_eq (limit_eq (g' 96 (by decide) (by decide)) (g' 4 (by decide) (by decide))).symm
      soiled := fun h => (g' 97 (by decide) (by decide)).trans (h.trans (g' 4 (by decide) (by decide)).symm) }
    have e2 : rd m₁ .gl 98 = rd m .gl 98 := g' 98 (by decide) (by decide)
    have e3 : rd m₁ .gl 99 = rd m .gl 99 := g' 99 (by decide) (by decide)
    refine ⟨G, (H.step hI e ⟨R.toStated.same rfl rfl (fun c hc => q c (by rintro rfl; revert hc; decide)
      (by rintro rfl; revert hc; decide)) (fun i hi => g' i (by revert i; decide) (by revert i; decide)) fun k hk => g' _ (by omega) (by omega), ?_, ?_⟩ (fun s c hs h => ?_) 0).inv⟩
    · show rd m₁ .gl 99 ≤ rd m₁ .gl 2
      rw [e3, g' 2 (by decide) (by decide)]; exact R.stamp
    · intro x h4 _ _
      exact R.opened x (by rw [openRow, ← e2]; exact h4) h2 o
    · have hs2 := (R.row s c hs).1
      by_cases h5 : s = r
      · subst h5
        exact .inr (R.opened c (by rw [openRow, h1]; exact hs) h2 o)
      · refine .inl ?_
        rw [← hm, rd_wr_ne _ _ _ (by rw [Nat.mod_eq_of_lt hs2, Nat.mod_eq_of_lt h3]; exact h5), rd_wr_col (by decide)] at h
        exact h

end Soulgem.R
