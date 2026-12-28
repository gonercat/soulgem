module

public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Gate.NoAtoms
public import Soulgem.Checker.Report.Output
public import Soulgem.Theory.Typing.Input

/-! A run accepts only admissible files, from what each part of the program is proved to do. -/

@[expose] public section

namespace Soulgem

structure Store where
  Mem : Type
  Ctx : Table → Type 1
  Good : {Φ : Table} → Ctx Φ → Name → Option Tree → Prop
  pf : {Φ : Table} → Ctx Φ → Name → Option Tree
  rank : {Φ : Table} → Ctx Φ → Name → Nat
  out : {Φ : Table} → Ctx Φ → Name → Bool
  record : {Φ : Table} → Ctx Φ → Nat → Option Name
  Inv : {Φ : Table} → Ctx Φ → Mem → Prop
  Marked : Mem → Nat → Prop
  Reach : Mem → Mem → Prop

/-- What the loader leaves before the workers start. Nothing is assumed of it. -/
structure Frozen (S : Store) where
  mem : S.Mem
  runs : Nat
  cut : Nat → Nat

structure Program (S : Store) where
  read : Frozen S → (Nat → Bytes) → Nat → S.Mem → Prop
  owed : Frozen S → Nat → Nat → Prop
  gate : Frozen S → Prop
  report : Frozen S → Bytes → Prop
  Tied : Frozen S → Bytes → File → Prop
  About : {Φ : Table} → S.Ctx Φ → Frozen S → Prop

variable {S : Store} (P : Program S)

def Program.Done (F : Frozen S) (s : Nat → Bytes) (k : Nat) (m : S.Mem) : Prop :=
  P.read F s k m ∧ ∃ m', S.Reach m m' ∧ ∀ r, P.owed F k r → S.Marked m' r

def Frozen.text (F : Frozen S) (s : Nat → Bytes) : Bytes := (List.range F.runs).flatMap s

structure Program.For {Φ : Table} (C : S.Ctx Φ) (F : Frozen S) (f : File) : Prop where
  proofs : S.pf C = f.proof
  about : P.About C F
  records : ∀ c ∈ Φ.safe, ∃ k < F.runs, ∃ r, P.owed F k r ∧ S.record C r = some c

def Program.ReadOk : Prop := ∀ (F : Frozen S) (s : Nat → Bytes) (m : Nat → S.Mem),
  0 < F.runs → P.gate F → (∀ k < F.runs, P.read F s k (m k)) →
  ∃ f, (∃ g, Short.Denotes (F.text s) g ∧ g.Same f) ∧ P.Tied F (F.text s) f ∧
    ∀ Φ, Passed f Φ → ∃ C : S.Ctx Φ, P.For C F f ∧ ∀ k < F.runs, S.Inv C (m k)

/-- The operations keep the invariant, and it makes each mark true. -/
structure Store.Ok (S : Store) : Prop where
  keeps : ∀ {Φ : Table} (C : S.Ctx Φ) {m m' : S.Mem}, S.Inv C m → S.Reach m m' → S.Inv C m'
  mark : ∀ {Φ : Table} (C : S.Ctx Φ) {m : S.Mem} {r : Nat} {c : Name}, S.Inv C m → S.record C r = some c →
    S.Marked m r → Mark Φ (S.Good C) (S.rank C) (S.out C) c (S.pf C c)

def Program.GateOk : Prop := ∀ F b f, P.Tied F b f → P.gate F → ∃ Φ, Passed f Φ

def Program.ReportOk : Prop := ∀ (F : Frozen S) (b : Bytes) (f : File) (Φ : Table) (C : S.Ctx Φ),
  P.Tied F b f → Passed f Φ → P.For C F f →
  (∀ c ∈ Φ.safe, Mark Φ (S.Good C) (S.rank C) (S.out C) c (S.pf C c)) → ∀ t, P.report F t →
  ∃ ls, t = (Output.accept b.length ls).text ∧
  (∀ a, f.Unproved a ↔ .unproved a ∈ ls) ∧ ∀ l ∈ ls, match l with
    | .unproved _ => True
    | .true φ => ∃ d ∈ f.decls, ∃ t, d.Proves t φ.tree ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ ¬ f.Unproved t
    | .note t => printable t
    | .accept .. => False

/-- What the marks of a run show of its file, by the theory behind the store. -/
def Program.Shows (Adm : File → Prop) : Prop := ∀ (F : Frozen S) (f : File) (Φ : Table) (C : S.Ctx Φ),
  Passed f Φ → P.For C F f → (∀ c ∈ Φ.safe, Mark Φ (S.Good C) (S.rank C) (S.out C) c (S.pf C c)) → Adm f

structure Frozen.Got (F : Frozen S) (k : Nat) (s : Bytes) (rs : List ReadEv) : Prop where
  next : F.cut (k + 1) = F.cut k + s.length
  agree : ∀ r ∈ rs, ∀ i x, r.at i = some x → F.cut k ≤ i ∧ s[i - F.cut k]? = some x
  cover : ∀ i < s.length, ∃ r ∈ rs, (r.at (F.cut k + i)).isSome
  ends : ∀ r ∈ rs, r.isEnd = true → k + 1 = F.runs ∧ r.off = F.cut F.runs
  seen : k + 1 = F.runs → ∃ r ∈ rs, r.isEnd = true

def Program.Worked (F : Frozen S) (rs : List ReadEv) (ks : List Nat) : Prop :=
  ∃ (s : Nat → Bytes) (l : Nat → List ReadEv), (∀ r, r ∈ rs ↔ ∃ k ∈ ks, r ∈ l k) ∧
    ∀ k ∈ ks, F.Got k (s k) (l k) ∧ ∃ m, ∀ s', (∀ i ∈ ks, s' i = s i) → P.Done F s' k m

structure Program.Ready (F : Frozen S) (rs : List ReadEv) : Prop where
  start : F.cut 0 = 0
  some_run : 0 < F.runs
  crew : ∃ (before last : List ReadEv) (N : Nat) (log : Nat → List ReadEv) (out : Nat → List Nat),
    rs = before ++ last ∧ (∀ r, r ∈ last ↔ ∃ j < N, r ∈ log j) ∧ (∀ j < N, P.Worked F (log j) (out j)) ∧
    (∀ k < F.runs, ∃ j < N, k ∈ out j) ∧ (∀ j < N, ∀ k ∈ out j, k < F.runs) ∧
    ∀ i < N, ∀ j < N, ∀ k, k ∈ out i → k ∈ out j → i = j
  gate : P.gate F

/-- The machine: a run prints notes only and does not end with 0, or it is ready and prints the report,
all of it if it ends with 0. -/
def Program.MachineOk (Runs : Run → Prop) : Prop := ∀ x, Runs x →
  (∃ ts, (∀ t ∈ ts, printable t) ∧ x.reported <+: (Output.other 2 ts).text ∧ x.exit ≠ .code 0) ∨
  ∃ F t, P.Ready F x.reads ∧ P.report F t ∧ x.reported <+: t ∧ (x.exit = .code 0 → x.reported = t)

variable {P}

section
variable {F : Frozen S} {s : Nat → Bytes}

theorem flat_length (h0 : F.cut 0 = 0) : ∀ n, (∀ k < n, F.cut (k + 1) = F.cut k + (s k).length) →
    ((List.range n).flatMap s).length = F.cut n
  | 0, _ => h0.symm
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      flat_length h0 n fun k hk => h k (by omega), h n (by omega)]
    simp

theorem flat_get (h0 : F.cut 0 = 0) : ∀ n, (∀ k < n, F.cut (k + 1) = F.cut k + (s k).length) →
    ∀ k < n, ∀ i < (s k).length, ((List.range n).flatMap s)[F.cut k + i]? = (s k)[i]?
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk, i, hi => by
    have hl := flat_length (s := s) h0 n fun k hk => h k (by omega)
    rw [List.range_succ, List.flatMap_append]
    by_cases e : k = n
    · subst e
      rw [List.getElem?_append_right (by omega), hl]
      simp
    · have mono : ∀ a b, a ≤ b → b ≤ n → F.cut a ≤ F.cut b := by
        intro a b hab
        induction b with
        | zero => intro _; rw [Nat.le_zero.mp hab]
        | succ b ih =>
          intro hb
          rcases Nat.lt_or_ge a (b + 1) with h1 | h1
          · have := ih (by omega) (by omega); have := h b (by omega); omega
          · rw [Nat.le_antisymm hab h1]
      have h1 := mono (k + 1) n (by omega) (by omega)
      have h2 := h k (by omega)
      rw [List.getElem?_append_left (by omega)]
      exact flat_get h0 n (fun k hk => h k (by omega)) k (by omega) i hi

theorem flat_find (h0 : F.cut 0 = 0) : ∀ n, (∀ k < n, F.cut (k + 1) = F.cut k + (s k).length) →
    ∀ i < F.cut n, ∃ k < n, ∃ j < (s k).length, i = F.cut k + j
  | 0, _, _, hi => by omega
  | n + 1, h, i, hi => by
    rcases Nat.lt_or_ge i (F.cut n) with h1 | h1
    · obtain ⟨k, hk, h2⟩ := flat_find h0 n (fun k hk => h k (by omega)) i h1
      exact ⟨k, by omega, h2⟩
    · exact ⟨n, by omega, i - F.cut n, by have := h n (by omega); omega, by omega⟩

end

theorem Program.Ready.input {F : Frozen S} {rs : List ReadEv} (h : P.Ready F rs) :
    ∃ (s : Nat → Bytes) (m : Nat → S.Mem), inputOf rs = some (F.text s) ∧ (F.text s).length = F.cut F.runs ∧
      ∀ k < F.runs, P.Done F s k (m k) := by
  classical
  obtain ⟨h0, hpos, ⟨before, last, N, log, out, rfl, hl, hw, hall, hin, hone⟩, -⟩ := h
  obtain ⟨s, hw⟩ := Classical.exists_fun hw
  obtain ⟨l, hw⟩ := Classical.exists_fun hw
  have hrs := fun j hj => (hw j hj).1
  have hks := fun j hj => (hw j hj).2
  obtain ⟨w, hall⟩ := Classical.exists_fun hall
  have hw := fun k hk => (hall k hk).1
  have hkw := fun k hk => (hall k hk).2
  have hd : ∀ k < F.runs, F.Got k (s (w k) k) (l (w k) k) ∧ ∃ m, P.Done F (fun k => s (w k) k) k m :=
    fun k hk => by
      obtain ⟨h1, m, h2⟩ := hks _ (hw k hk) k (hkw k hk)
      refine ⟨h1, m, h2 _ fun i hi => ?_⟩
      have hr := hin _ (hw k hk) i hi
      exact congrFun (congrArg s (hone _ (hw i hr) _ (hw k hk) i (hkw i hr) hi)) i
  have hdone : ∀ k, ∃ m, k < F.runs → P.Done F (fun k => s (w k) k) k m := fun k => by
    by_cases hk : k < F.runs
    · obtain ⟨m, hm⟩ := (hd k hk).2; exact ⟨m, fun _ => hm⟩
    · exact ⟨F.mem, fun h => absurd h hk⟩
  choose m hm using hdone
  have hn : ∀ k < F.runs, F.cut (k + 1) = F.cut k + (s (w k) k).length := fun k hk => (hd k hk).1.next
  have hlen := flat_length (s := fun k => s (w k) k) h0 _ hn
  refine ⟨fun k => s (w k) k, m, ?_, hlen, hm⟩
  have run : ∀ r ∈ last, ∃ k < F.runs, r ∈ l (w k) k := by
    intro r hr
    obtain ⟨j, hj, hr⟩ := (hl r).mp hr
    obtain ⟨k, hk, hr⟩ := (hrs j hj r).mp hr
    have hkr := hin j hj k hk
    obtain rfl := hone j hj (w k) (hw k hkr) k hk (hkw k hkr)
    exact ⟨k, hkr, hr⟩
  have back : ∀ k < F.runs, ∀ r ∈ l (w k) k, r ∈ last := fun k hk r hr =>
    (hl r).mpr ⟨w k, hw k hk, (hrs _ (hw k hk) r).mpr ⟨k, hkw k hk, hr⟩⟩
  refine input_of_tiles ⟨?_, ?_, ?_, ?_⟩
  · intro r hr i x hx
    obtain ⟨k, hk, hr⟩ := run r hr
    obtain ⟨h1, h2⟩ := (hd k hk).1.agree r hr i x hx
    have h3 : i - F.cut k < (s (w k) k).length := (List.getElem?_eq_some_iff.mp h2).1
    have := flat_get (s := fun k => s (w k) k) h0 _ hn k hk _ h3
    rw [Nat.add_sub_cancel' h1] at this
    exact this.trans h2
  · intro i hi
    obtain ⟨k, hk, j, hj, rfl⟩ := flat_find (s := fun k => s (w k) k) h0 _ hn i (hlen ▸ hi)
    obtain ⟨r, hr, h1⟩ := (hd k hk).1.cover j hj
    exact ⟨r, back k hk r hr, h1⟩
  · intro r hr he
    obtain ⟨k, hk, hr⟩ := run r hr
    exact ((hd k hk).1.ends r hr he).2.trans hlen.symm
  · obtain ⟨r, hr, he⟩ := (hd (F.runs - 1) (by omega)).1.seen (by omega)
    exact ⟨r, back _ (by omega) r hr, he⟩

theorem Program.Ready.holds {Adm : File → Prop} (hA : P.Shows Adm) {F : Frozen S} {rs : List ReadEv}
    (h : P.Ready F rs) (hR : P.ReadOk) (hS : S.Ok) (hG : P.GateOk) (hP : P.ReportOk) {t : Bytes}
    (hl : P.report F t) : ∃ ls, t = (Output.accept (F.cut F.runs) ls).text ∧
      (Output.accept (F.cut F.runs) ls).Holds Adm (inputOf rs) := by
  obtain ⟨s, m, h1, h2, h3⟩ := h.input
  obtain ⟨f, h4, h5, h6⟩ := hR F s m h.some_run h.gate fun k hk => (h3 k hk).1
  obtain ⟨Φ, h7⟩ := hG F _ f h5 h.gate
  obtain ⟨C, hC, hI⟩ := h6 Φ h7
  have hm : ∀ c ∈ Φ.safe, Mark Φ (S.Good C) (S.rank C) (S.out C) c (S.pf C c) := fun c hc => by
    obtain ⟨k, hk, r, hr, hn⟩ := hC.records c hc
    obtain ⟨-, m', h8, h9⟩ := h3 k hk
    exact hS.mark C (hS.keeps C (hI k hk) h8) hn (h9 r hr)
  obtain ⟨ls, h8, h9, h10⟩ := hP F _ f Φ C h5 h7 hC hm t hl
  refine ⟨ls, h2 ▸ h8, _, f, h1, h2, h4, hA F f Φ C h7 hC hm, fun l hl => ?_, fun a => (h9 a).mp⟩
  have := h10 l hl
  cases l with
  | unproved a => exact (h9 a).mpr hl
  | «true» φ =>
    obtain ⟨d, hd, t, h11, h12, h13⟩ := this
    exact ⟨d, hd, t, h11, h12, h13⟩
  | note t => exact this
  | accept => exact this

theorem Program.runs {Adm : File → Prop} (hA : P.Shows Adm) {Runs : Run → Prop} (hM : P.MachineOk Runs) (hR : P.ReadOk) (hS : S.Ok) (hG : P.GateOk)
    (hP : P.ReportOk) : Output.Runs Adm Runs := fun x hx => by
  rcases hM x hx with ⟨ts, h1, h2, h3⟩ | ⟨F, t, h1, h2, h3, h4⟩
  · exact ⟨.other 2 ts, ⟨by decide, h1⟩, h2, fun h => absurd h h3⟩
  · obtain ⟨ls, rfl, h5⟩ := h1.holds hA hR hS hG hP h2
    exact ⟨_, h5, h3, fun h => ⟨rfl, h4 h⟩⟩

/-- A run that ends with 0 read an admissible file. -/
theorem Output.Runs.accepts {Adm : File → Prop} {R : Run → Prop} (h : Output.Runs Adm R) {x : Run} (hx : R x)
    (h0 : x.exit = .code 0) : ∃ b f, x.input = some b ∧ (∃ g, Short.Denotes b g ∧ g.Same f) ∧ Adm f := by
  obtain ⟨r, h1, -, h2⟩ := h x hx
  cases r with
  | accept n ls => obtain ⟨b, f, h3, -, h4, h5, -⟩ := h1; exact ⟨b, f, h3, h4, h5⟩
  | other c ts => exact absurd (h2 h0).1 h1.1

end Soulgem
