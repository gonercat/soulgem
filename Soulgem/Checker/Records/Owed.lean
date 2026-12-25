module

public import Soulgem.Checker.Evaluate.Evaluator

/-! Column `pt` has five cells for each run, the fifth its first declaration; cell 1 of a declaration in `gd` is its
first constant. Constant `j` has row `j + 1`. -/

@[expose] public section

namespace Soulgem.R

variable {P : Fn → Stmt} {n : Nat} {m m' : Mem} {l : Loc}

def firstConst (m : Mem) (k : Nat) : Nat := rd m .gd (8 * rd m .pt (5 * k + 4) + 1)

def InRun (m : Mem) (k r : Nat) : Prop := firstConst m k < r ∧ r ≤ firstConst m (k + 1)

def Settled (m : Mem) (r : Nat) : Prop := rd m .ck r = 0 ∨ rd m .ck r = 8 ∨ rd m .cm r ≠ 0

def Lent (m : Mem) (r : Nat) : Prop := rd m .ck r = 0 ∨ rd m .ck r = 1 ∨ rd m .ck r = 5

def OwnRow (m : Mem) (r : Nat) : Prop := rd m .ck r ≠ 0 ∧ 2 ^ 31 ≤ rd m .gc (16 * (r - 1) + 6)

def ownName (m : Mem) (r : Nat) : Nat := rd m .gc (16 * (r - 1))

def cellE (k : Nat) : Exp := .load .gc (.add (.shl 4 (.sub (.var 1) (.lit 1))) (.lit k))

def firstE (k : Exp) : Exp :=
  .load .gd (.add (.shl 3 (.load .pt (.add (.add (.shl 2 k) k) (.lit 4)))) (.lit 1))

def payP : Stmt :=
  .seq (.set 3 (.add (firstE (.var 0)) (.lit 1))) <| .seq (.set 2 (firstE (.add (.var 0) (.lit 1)))) <|
  .seq (.set 1 (.var 3)) <|
  .seq (.loop (.not (.lt (.var 2) (.var 1))) (.seq
    (.ite (.or (.eq (.load .ck (.var 1)) (.lit 0)) (.or (.eq (.load .ck (.var 1)) (.lit 8))
      (.not (.eq (.load .cm (.var 1)) (.lit 0))))) .skip .refuse)
    (.set 1 (.add (.var 1) (.lit 1))))) <|
  .seq (.call 4 .reset []) <| .seq (.store .pr (.lit 0) (.lit 0)) <| .seq (.set 1 (.var 3)) <|
  .loop (.not (.lt (.var 2) (.var 1))) (.seq
    (.ite (.or (.eq (.load .ck (.var 1)) (.lit 0)) (.or (.eq (.load .ck (.var 1)) (.lit 1))
      (.eq (.load .ck (.var 1)) (.lit 5)))) (.store .cp (.var 1) (.lit 0)) .skip) <| .seq
    (.ite (.and (.not (.eq (.load .ck (.var 1)) (.lit 0))) (.and (.not (.lt (cellE 6) (.lit (2 ^ 31)))) (.eq (.load .ci (cellE 0)) (.var 1)))) (.store .ci (cellE 0) (.lit 0)) .skip)
    (.set 1 (.add (.var 1) (.lit 1))))

theorem firstE_eval {k : Exp} {j : Nat} (h : k.eval m l = j) (hj : j < 2 ^ 32) :
    (firstE k).eval m l = firstConst m j := by
  have := rd_lt m .pt (5 * j + 4)
  have e : Col.size .pt = 2 ^ 32 := rfl
  evloc [firstE, h, firstConst]
  rw [show ((j * 2 ^ 2 % 2 ^ 64 + j) % 2 ^ 64 + 4) % 2 ^ 64 = 5 * j + 4 by omega]
  congr 1; omega

theorem cellE_eval {k r : Nat} (hk : k < 16) (h : l 1 = r) (h0 : 0 < r) (hr : r < 2 ^ 32) :
    (cellE k).eval m l = rd m .gc (16 * (r - 1) + k) := by
  simp only [cellE, Exp.eval, h]
  congr 1; omega

structure Paid (m : Mem) (k : Nat) (m₁ m' : Mem) : Prop where
  marked : ∀ r, InRun m k r → Settled m r
  other : ∀ c i, c ≠ .cp → c ≠ .ci → c ≠ .pr → rd m' c i = rd m₁ c i
  back : ∀ r, InRun m k r → Lent m₁ r → rd m' .cp r = 0
  kept : ∀ r < 2 ^ 32, ¬ (InRun m k r ∧ Lent m₁ r) → rd m' .cp r = rd m₁ .cp r
  gone : ∀ r, InRun m k r → OwnRow m₁ r → rd m₁ .ci (ownName m₁ r) = r → rd m' .ci (ownName m₁ r) = 0
  names : ∀ a, rd m' .ci a = rd m₁ .ci a ∨ ∃ r, InRun m k r ∧ OwnRow m₁ r ∧ a % 2 ^ 32 = ownName m₁ r ∧ rd m₁ .ci a = r ∧ rd m' .ci a = 0
  proofs : rd m' .pr 0 = 0 ∧ ∀ i, rd m' .pr i = rd m₁ .pr i ∨ rd m' .pr i = 0

theorem clear_ok {b : Cnd} {c : Col} {i : Exp} : wp P (fun _ => True) n (.ite b (.store c i (.lit 0)) .skip) (fun m' l' => l' = l ∧
    (∀ d, d ≠ c → ∀ x, rd m' d x = rd m d x) ∧ (∀ x, rd m' c x = rd m c x ∨ b.holds m l ∧ x % 2 ^ 32 = i.eval m l % 2 ^ 32 ∧ rd m' c x = 0) ∧
      (b.holds m l → rd m' c (i.eval m l) = 0)) m l := by
  refine wp_ite (fun h => wp_store ⟨rfl, fun d hd x => rd_wr_col hd .., fun x => ?_, fun _ => rd_wr_same ..⟩) fun h =>
    wp_skip ⟨rfl, fun _ _ _ => rfl, fun _ => .inl rfl, fun h' => absurd h' h⟩
  by_cases e : x % 2 ^ 32 = i.eval m l % 2 ^ 32
  · refine .inr ⟨h, e, ?_⟩
    rw [show ∀ m', rd m' c x = rd m' c (i.eval m l) from fun _ => by simp only [rd, e]]; exact rd_wr_same ..
  · exact .inl (rd_wr_ne _ _ _ e)

theorem pay_ok {R : Mem → Prop} {k : Nat} (hk : k + 1 < 2 ^ 32)
    (hR : ∀ j < n, wp P (fun _ => True) j (P .reset) (fun m₁ _ => R m₁) m (args [])) :
    wp P (fun _ => True) n payP (fun m' _ => ∃ m₁, R m₁ ∧ Paid m k m₁ m') m (args [k]) := by
  have b1 : firstConst m k < 2 ^ 32 := rd_lt m .gd _
  have b2 : firstConst m (k + 1) < 2 ^ 32 := rd_lt m .gd _
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  rw [show ((firstE (.var 0)).add (.lit 1)).eval m (args [k]) = firstConst m k + 1 by
    show ((firstE (.var 0)).eval m _ + 1) % 2 ^ 64 = _
    rw [firstE_eval (j := k) rfl (by omega)]; omega]
  rw [firstE_eval (j := k + 1) (by show (k + 1) % 2 ^ 64 = k + 1; omega) (by omega)]
  refine wp_loop (fun m' l => m' = m ∧ l 2 = firstConst m (k + 1) ∧ l 3 = firstConst m k + 1 ∧ l 1 ≤ 2 ^ 32 ∧
    firstConst m k < l 1 ∧ ∀ r, firstConst m k < r → r < l 1 → Settled m r)
    ⟨rfl, rfl, rfl, by show firstConst m k + 1 ≤ _; omega, Nat.lt_succ_self _, fun r h1 h2 => by
      have : r < firstConst m k + 1 := h2
      omega⟩ ?_ ?_
  · rintro j _ m l ⟨rfl, h2, h3, h4, h5, h6⟩ hc
    have hc : ¬ l 2 < l 1 := hc
    refine wp_seq (wp_ite (fun hs => wp_skip (wp_set ?_)) fun _ => wp_refuse trivial)
    have e : (Exp.add (.var 1) (.lit 1)).eval m l = l 1 + 1 := by show (l 1 + 1) % 2 ^ 64 = _; omega
    rw [e]
    refine ⟨rfl, h2, h3, by show l 1 + 1 ≤ _; omega, by show _ < l 1 + 1; omega, fun r a b => ?_⟩
    have b : r < l 1 + 1 := b
    rcases Nat.lt_succ_iff_lt_or_eq.mp b with b | rfl
    · exact h6 r a b
    · exact hs
  rintro m l ⟨rfl, h2, h3, h4, h5, h6⟩ hc
  have hc : ¬ ¬ l 2 < l 1 := hc
  have hc := Decidable.not_not.mp hc
  refine wp_seq (wp_call fun j hj => wp_mono (hR j hj) fun m₁ l₁ hm => wp_seq (wp_store (wp_seq (wp_set ?_))))
  generalize hz : wr m₁ .pr _ _ = m₀
  have p0 : rd m₀ .pr 0 = 0 ∧ ∀ i, rd m₀ .pr i = rd m₁ .pr i ∨ rd m₀ .pr i = 0 := by
    subst hz
    refine ⟨rd_wr_same .., fun i => ?_⟩
    by_cases e : i % 2 ^ 32 = (Exp.lit 0).eval m₁ l₁ % 2 ^ 32
    · right; rw [show ∀ m', rd m' .pr i = rd m' .pr ((Exp.lit 0).eval m₁ l₁) from fun _ => by simp only [rd, e]]; exact rd_wr_same ..
    · exact .inl (rd_wr_ne _ _ _ e)
  have pc : ∀ c, c ≠ .pr → ∀ i, rd m₀ c i = rd m₁ c i := fun c h i => by subst hz; exact rd_wr_col h ..
  generalize hF : firstConst m k = F at *
  refine wp_loop (fun m' l => l 2 = firstConst m (k + 1) ∧ l 1 ≤ 2 ^ 32 ∧ F < l 1 ∧
      (∀ c i, c ≠ .cp → c ≠ .ci → rd m' c i = rd m₀ c i) ∧ (∀ r, F < r → r < l 1 → Lent m₁ r → rd m' .cp r = 0) ∧
      (∀ r < 2 ^ 32, ¬ (F < r ∧ r < l 1 ∧ Lent m₁ r) → rd m' .cp r = rd m₁ .cp r) ∧
      (∀ r, F < r → r < l 1 → r ≤ firstConst m (k + 1)) ∧
      (∀ r, F < r → r < l 1 → OwnRow m₁ r → rd m₁ .ci (ownName m₁ r) = r → rd m' .ci (ownName m₁ r) = 0) ∧
      ∀ a, rd m' .ci a = rd m₁ .ci a ∨ ∃ r, F < r ∧ r < l 1 ∧ OwnRow m₁ r ∧ a % 2 ^ 32 = ownName m₁ r ∧ rd m₁ .ci a = r ∧ rd m' .ci a = 0)
    ⟨h2, by show l 3 ≤ _; omega, by show _ < l 3; omega, fun _ _ _ _ => rfl, fun r a b => absurd (show r < l 3 from b) (by omega),
      fun _ _ _ => pc _ (by decide) _, fun r a b => absurd (show r < l 3 from b) (by omega), fun r a b => absurd (show r < l 3 from b) (by omega),
      fun _ => .inl (pc _ (by decide) _)⟩ ?_ ?_
  · rintro j _ m' l ⟨h2, h4, h5, o, z, s, t, y, x⟩ hc
    have hc : ¬ l 2 < l 1 := hc
    have hr : l 1 < 2 ^ 32 := by omega
    have ck : ∀ v, rd m' .ck (l 1) = v ↔ rd m₁ .ck (l 1) = v := fun v => by rw [o .ck _ (by decide) (by decide), pc _ (by decide)]
    refine wp_seq (wp_mono clear_ok ?_)
    rintro m2 _ ⟨rfl, u1, u2, u3⟩
    refine wp_seq (wp_mono clear_ok ?_)
    rintro m3 l3 ⟨e3, v1, v2, v3⟩
    subst e3
    refine wp_set ?_
    have e : (Exp.add (.var 1) (.lit 1)).eval m3 l3 = l3 1 + 1 := by show (l3 1 + 1) % 2 ^ 64 = _; omega
    rw [e]
    have b1 : ∀ {r}, r < l3 1 + 1 → r < l3 1 ∨ r = l3 1 := fun h => Nat.lt_succ_iff_lt_or_eq.mp h
    have o2 : ∀ c i, c ≠ .cp → c ≠ .ci → rd m2 c i = rd m₀ c i := fun c i a b => (u1 c a i).trans (o c i a b)
    have cond : ∀ {l1 : Loc}, l1 1 = l3 1 → ((Cnd.or (.eq (.load .ck (.var 1)) (.lit 0)) (.or (.eq (.load .ck (.var 1)) (.lit 1))
        (.eq (.load .ck (.var 1)) (.lit 5)))).holds m' l1 ↔ Lent m₁ (l3 1)) := fun {l1} e => by
      show rd m' .ck (l1 1) = 0 ∨ rd m' .ck (l1 1) = 1 ∨ rd m' .ck (l1 1) = 5 ↔ _
      rw [e, ck, ck, ck]; rfl
    have nm : (cellE 0).eval m2 l3 = ownName m₁ (l3 1) := by
      rw [cellE_eval (by decide) rfl (by omega) hr, o2 _ _ (by decide) (by decide), pc _ (by decide)]; rfl
    have own : (Cnd.and (.not (.eq (.load .ck (.var 1)) (.lit 0))) (.and (.not (.lt (cellE 6) (.lit (2 ^ 31)))) (.eq (.load .ci (cellE 0)) (.var 1)))).holds m2 l3 ↔
        OwnRow m₁ (l3 1) ∧ rd m2 .ci (ownName m₁ (l3 1)) = l3 1 := by
      show ¬ rd m2 .ck (l3 1) = 0 ∧ ¬ (cellE 6).eval m2 l3 < 2 ^ 31 ∧ rd m2 .ci ((cellE 0).eval m2 l3) = l3 1 ↔ _
      rw [nm, ← and_assoc, cellE_eval (by decide) rfl (by omega) hr, o2 _ _ (by decide) (by decide), o2 _ _ (by decide) (by decide), pc _ (by decide), pc _ (by decide), Nat.not_lt]; rfl
    rw [nm] at v2 v3
    rw [own] at v3
    have nlt : ownName m₁ (l3 1) % 2 ^ 32 = ownName m₁ (l3 1) := Nat.mod_eq_of_lt (rd_lt m₁ .gc _)
    refine ⟨h2, by show l3 1 + 1 ≤ _; omega, by show F < l3 1 + 1; omega, fun c i a b => (v1 c b i).trans (o2 c i a b), fun r a b hL => ?_, fun r hr' hn => ?_,
      fun r a b => ?_, fun r a b hO hE => ?_, fun a => ?_⟩
    · rw [v1 .cp (by decide)]
      rcases b1 b with b | rfl
      · rcases u2 r with q | ⟨-, -, q⟩
        · rw [q]; exact z r a b hL
        · exact q
      · exact u3 ((cond rfl).mpr hL)
    · have hn : ¬ (F < r ∧ r < l3 1 + 1 ∧ Lent m₁ r) := hn
      rw [v1 .cp (by decide)]
      rcases u2 r with q | ⟨q1, q2, -⟩
      · rw [q]; exact s r hr' fun ⟨a, b, c⟩ => hn ⟨a, by omega, c⟩
      · have q2 : r % 2 ^ 32 = l3 1 % 2 ^ 32 := q2
        rw [Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hr] at q2
        exact absurd ⟨by omega, by omega, q2 ▸ (cond rfl).mp q1⟩ hn
    · rcases b1 b with b | rfl
      · exact t r a b
      · omega
    · rcases b1 b with b | rfl
      · rcases v2 (ownName m₁ r) with q | ⟨-, -, q⟩
        · rw [q, u1 .ci (by decide)]; exact y r a b hO hE
        · exact q
      · rcases x (ownName m₁ (l3 1)) with q | ⟨-, -, -, -, -, -, q⟩
        · exact v3 ⟨hO, by rw [u1 .ci (by decide), q]; exact hE⟩
        · rcases v2 (ownName m₁ (l3 1)) with q' | ⟨-, -, q'⟩
          · rw [q', u1 .ci (by decide)]; exact q
          · exact q'
    · rcases v2 a with q | ⟨q1, q2, q3⟩
      · rw [q, u1 .ci (by decide)]
        exact (x a).imp id fun ⟨r, a1, a2, a3⟩ => ⟨r, a1, by show r < l3 1 + 1; omega, a3⟩
      · obtain ⟨hO, hE⟩ := own.mp q1
        have e : rd m2 .ci a = l3 1 := (show rd m2 .ci a = rd m2 .ci (ownName m₁ (l3 1)) by simp only [rd, q2]).trans (.trans (by simp only [rd, nlt]) hE)
        rw [u1 .ci (by decide)] at e
        refine .inr ⟨l3 1, h5, Nat.lt_succ_self _, hO, q2.trans nlt, ?_, q3⟩
        rcases x a with q | ⟨-, -, -, -, -, -, q⟩
        · exact q.symm.trans e
        · omega
  · rintro m' l ⟨g2, g4, g5, o, z, s, t, y, x⟩ hc'
    have hc' := Decidable.not_not.mp (show ¬ ¬ l 2 < l 1 from hc')
    have inRun : ∀ {r}, InRun m k r ↔ F < r ∧ r ≤ firstConst m (k + 1) := by subst hF; exact Iff.rfl
    refine ⟨m₁, hm, ⟨fun r h => ?_, fun c i a b d => (o c i a b).trans (pc c d i), fun r h hL => ?_, fun r hr hn => s r hr fun ⟨a, b, c⟩ => hn ⟨inRun.mpr ⟨a, t r a b⟩, c⟩,
      fun r h hO hE => ?_, fun a => (x a).imp id fun ⟨r, a1, a2, a3⟩ => ⟨r, inRun.mpr ⟨a1, t r a1 a2⟩, a3⟩,
      ⟨(o _ _ (by decide) (by decide)).trans p0.1, fun i => (p0.2 i).imp (o _ _ (by decide) (by decide)).trans (o _ _ (by decide) (by decide)).trans⟩⟩⟩ <;> obtain ⟨a, b⟩ := inRun.mp h
    · exact h6 r a (by omega)
    · exact z r a (by omega) hL
    · exact y r a (by omega) hO hE

def owedP : Stmt :=
  .seq payP (.ite (.eq (.load .gl (.lit 35)) (.load .gl (.lit 157))) .skip
    (.seq (.store .gl (.lit 35) (.load .gl (.lit 157))) (.call 0 .again [])))

theorem owed_ok {R : Mem → Prop} {A : Mem → Mem → Prop} {k : Nat} (hk : k + 1 < 2 ^ 32)
    (hR : ∀ j < n, wp P (fun _ => True) j (P .reset) (fun m₁ _ => R m₁) m (args []))
    (hA : ∀ j < n, ∀ m₃, wp P (fun _ => True) j (P .again) (fun m' _ => A m₃ m') m₃ (args [])) :
    wp P (fun _ => True) n owedP (fun m' _ => ∃ m₁ m₂, R m₁ ∧ Paid m k m₁ m₂ ∧
      (m' = m₂ ∨ A (wr m₂ .gl 35 (rd m₂ .gl 157)) m')) m (args [k]) :=
  wp_seq (wp_mono (pay_ok hk hR) fun m₂ _ ⟨m₁, h1, h2⟩ => wp_ite (fun _ => wp_skip ⟨m₁, m₂, h1, h2, .inl rfl⟩) fun _ =>
    wp_seq (wp_store (wp_call fun j hj => wp_mono (hA j hj _) fun _ _ a => ⟨m₁, m₂, h1, h2, .inr a⟩)))

end Soulgem.R
