import Soulgem.Image.Boss
import Soulgem.Image.After
import Soulgem.Theory.Typing.Basics

/-! The first process behind its workers, and how a run ends. -/

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open X86.One (Parts)
open R (Stmt Fn Mem Loc Col rd)

theorem mem_upTo {a n k : Nat} : k ∈ upTo a n ↔ a ≤ k ∧ k < a + n := by
  rw [upTo, List.mem_reverse, List.mem_range'_1]

theorem upTo_nodup (a n : Nat) : (upTo a n).Nodup := by unfold upTo; exact List.nodup_reverse.mpr (List.nodup_range' ..)

theorem cut_once {b : Nat → Nat} {G kids : Nat} (hk : kids ≤ G) (h0 : b 0 = 0) (mono : ∀ i j, i ≤ j → j ≤ G → b i ≤ b j) {ks : Nat → List Nat}
    (h1 : ∀ i < kids, ks i = upTo (b i) (b (i + 1) - b i)) (h2 : ks kids = upTo (b kids) (b G - b kids)) :
    ∀ k < b G, ∃ j < kids + 1, k ∈ ks j ∧ ∀ i < kids + 1, k ∈ ks i → i = j := by
  intro k hkG
  have hm : ∀ i < kids, k ∈ ks i ↔ b i ≤ k ∧ k < b (i + 1) := fun i hi => by
    have := mono i (i + 1) (by omega) (by omega)
    rw [h1 i hi, mem_upTo]; omega
  have hl : k ∈ ks kids ↔ b kids ≤ k := by
    have := mono kids G hk (Nat.le_refl G)
    rw [h2, mem_upTo]; omega
  by_cases hb : b kids ≤ k
  · refine ⟨kids, by omega, hl.mpr hb, fun i hi h => ?_⟩
    by_cases hi' : i < kids
    · have := (hm i hi').mp h; have := mono (i + 1) kids (by omega) hk; omega
    · omega
  · have : ∀ t ≤ kids, k < b t → ∃ i < t, b i ≤ k ∧ k < b (i + 1) := by
      intro t
      induction t with
      | zero => intro _ h; omega
      | succ t ih =>
        intro ht h
        by_cases h' : k < b t
        · obtain ⟨i, x, y⟩ := ih (by omega) h'; exact ⟨i, by omega, y⟩
        · exact ⟨t, by omega, by omega, h⟩
    obtain ⟨j, hj, j1, j2⟩ := this kids (Nat.le_refl _) (by omega)
    refine ⟨j, by omega, (hm j hj).mpr ⟨j1, j2⟩, fun i hi h => ?_⟩
    by_cases hi' : i < kids
    · obtain ⟨i1, i2⟩ := (hm i hi').mp h
      rcases Nat.lt_trichotomy i j with x | x | x
      · have := mono (i + 1) j (by omega) (by omega); omega
      · exact x
      · have := mono (j + 1) i (by omega) (by omega); omega
    · obtain rfl : i = kids := by omega
      exact absurd (hl.mp h) hb

structure Closes (P : Fn → Stmt) (ops : List Fn) (m₀ : Mem) (before : List ReadEv) (x : Run) : Prop where
  crew : ∃ (N : Nat) (last : List ReadEv) (log : Nat → List ReadEv) (ks : Nat → List Nat),
    x.reads = before ++ last ∧ (∀ r, r ∈ last ↔ ∃ i < N, r ∈ log i) ∧ (∀ i < N, (ks i).Nodup ∧ ∃ m, Did P ops m₀ (ks i) (log i) m) ∧
    ∀ k < rd m₀ .cu 0, ∃ j < N, k ∈ ks j ∧ ∀ i < N, k ∈ ks i → i = j
  text : ∃ m m₂ r, Went P ops m₀ m ∧ Ev P (P .report) m (R.args []) (.go m₂ r) ∧ x.reported <+: shown m₂ (r 0) ∧ (x.exit = .code 0 → x.reported = shown m₂ (r 0))

variable {M : Im} {m₀ mg : Mem} {gs : List Range} {ops : List Fn} {before : List ReadEv} {Rn : Run → Prop} [May Rn] {S : ShellAt} {G : Nat}

theorem goes_ok (hM : M.Ok) (ho : M.L.step .ou = 1) (hg : M.Guards gs) (hp : Glue.Planned mg m₀ G) {F : EndAt} (hF : M.Ends F) (hj : S.after = F.b)
    (dead : ∀ rs x, x ≠ .code 0 → Rn ⟨rs, [], x⟩) (good : ∀ b x, Closes M.D.P ops m₀ b x → Rn x) : After M S ops gs before m₀ G Rn := by
  intro kids hk m l em hl l' s m' hd hs
  obtain ⟨before, l, e, L, hl, hL⟩ : ∃ b l', before ++ l = b ++ l' ∧ Parts (Share M.D.P ops m₀) 0 kids l' := hl.elim
    (fun h => ⟨before ++ l, [], (List.append_nil _).symm, fun _ => [], fun r => ⟨nofun, fun ⟨_, _, _, h⟩ => nomatch h⟩, fun i _ hi => by omega⟩) fun h => ⟨_, _, rfl, h⟩
  rw [e]
  have cu : rd m₀ .cu (16384 + G) = rd m₀ .cu 0 := by
    rw [hp.high]; simp only [rd]; rw [hp.cu _ (by decide)]
  rw [hj]
  refine end_ok (E := Rn) hM ho (plain_clear hM) hg hF hs (dead _) fun m₂ r h2 => ?_
  have crew : ∃ (N : Nat) (last : List ReadEv) (log : Nat → List ReadEv) (ks : Nat → List Nat),
      before ++ l ++ l' = before ++ last ∧ (∀ r, r ∈ last ↔ ∃ i < N, r ∈ log i) ∧ (∀ i < N, (ks i).Nodup ∧ ∃ m, Did M.D.P ops m₀ (ks i) (log i) m) ∧
      ∀ k < rd m₀ .cu 0, ∃ j < N, k ∈ ks j ∧ ∀ i < N, k ∈ ks i → i = j := by
    refine ⟨kids + 1, l ++ l', fun i => if i < kids then L i else l', fun i => if i < kids then group m₀ i else upTo (rd m₀ .cu (16384 + kids)) (rd m₀ .cu (16384 + G) - rd m₀ .cu (16384 + kids)),
      List.append_assoc .., fun r => ?_, fun i hi => ?_, ?_⟩
    · rw [List.mem_append, hl]
      constructor
      · rintro (⟨i, _, hi, h⟩ | h)
        · exact ⟨i, by omega, by dsimp only; rw [ite_eq_left hi]; exact h⟩
        · exact ⟨kids, by omega, by dsimp only; rw [ite_eq_right (by omega)]; exact h⟩
      · rintro ⟨i, hi, h⟩
        dsimp only at h
        split at h
        · next h' => exact .inl ⟨i, Nat.zero_le _, h', h⟩
        · exact .inr h
    · dsimp only
      split
      · next h => exact ⟨upTo_nodup .., hL i (Nat.zero_le _) h⟩
      · refine ⟨upTo_nodup .., ?_⟩
        rcases hd.text em with ⟨h1, h2⟩ | h
        · rw [h1, h2]; exact ⟨_, .nil⟩
        · exact ⟨_, h⟩
    · rw [← cu]
      exact cut_once (b := fun i => rd m₀ .cu (16384 + i)) hk hp.low (fun i j => planned_le hp) (fun i hi => ite_eq_left hi) (ite_eq_right (Nat.lt_irrefl _))
  have w : Went M.D.P ops m₀ m' := (Went.text .refl em).did hd
  refine ⟨fun k x hx => good _ _ ⟨crew, m', m₂, r, w, h2, List.take_prefix _ _, fun h => ?_⟩, good _ _ ⟨crew, m', m₂, r, w, h2, List.prefix_rfl, fun _ => rfl⟩⟩
  rcases hx with rfl | rfl <;> cases h

end Soulgem.C
