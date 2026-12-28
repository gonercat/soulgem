import Soulgem.Theory.Native.NatReady
import Soulgem.Checker.StoreNative
import Soulgem.Checker.StoreProgram

namespace Soulgem.C

open R Reader
open GateR (ownRecord rowOf outAt constName)

variable {P : R.Fn → Stmt} {ops : List R.Fn} {es : List Col} {M T m m' m₁ m₂ m₃ : Mem} {Φ : Table} {C : Fixed Φ} {f : File} {w : Nat → Tree}
  {τ : State} {s : Nat → Bytes} {nm pn : Nat → Name} {k n : Nat} {b : Bytes} {r l : Loc} {ks : List Nat} {c : List Char}

theorem header_split : ∀ {h h' c c' : List Char}, '\n' ∉ h → '\n' ∉ h' → h ++ '\n' :: c = h' ++ '\n' :: c' → h = h' ∧ c = c'
  | [], [], _, _, _, _, e => ⟨rfl, (List.cons.inj e).2⟩
  | [], x :: h', _, _, _, n', e => absurd ((List.cons.inj e).1 ▸ List.mem_cons_self ..) n'
  | x :: h, [], _, _, n, _, e => absurd ((List.cons.inj e).1 ▸ List.mem_cons_self ..) n
  | x :: h, y :: h', _, _, n, n', e => by
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain ⟨rfl, q⟩ := header_split (h := h) (h' := h') (fun h => n (.tail _ h)) (fun h => n' (.tail _ h)) e'
    exact ⟨rfl, q⟩

theorem front_split {t t' c c' : List Char} (F : Front M k t) (F' : Front M k t') (e : t ++ c = t' ++ c') : t = t' ∧ c = c' := by
  by_cases h : k = 0
  · obtain ⟨-, -, h, _, rfl, H⟩ := F.first h
    obtain ⟨-, -, h', _, rfl, H'⟩ := F'.first ‹k = 0›
    simp only [List.append_assoc, List.singleton_append] at e
    obtain ⟨rfl, q⟩ := header_split H.line H'.line e
    exact ⟨rfl, q⟩
  · rw [F.later h, F'.later h] at e ⊢; exact ⟨rfl, e⟩

theorem enc_inj {a b : List Char} (h : enc a = enc b) : a = b := Reader.bytes_inj (congrArg (List.map UInt8.toNat) h)

theorem text_enc (hT : Text m b m') (hb : b.length ≤ 2 ^ 31) (h : Reader.Has m' 0 c) (hl : (bytes c).length = b.length) : b = enc c := by
  have hl : (enc c).length = b.length := by rw [← hl, bytes, List.length_map]
  refine List.ext_getElem hl.symm fun i h1 h2 => UInt8.toNat_inj.mp ?_
  have e := at_get h i (by rw [bytes, List.length_map]; exact h2)
  simp only [bytes, List.getElem_map, Nat.zero_add] at e
  rw [e, rd, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), hT.text i h1, List.getElem?_eq_getElem h1]
  exact (Nat.mod_eq_of_lt (UInt8.toNat_lt _)).symm

structure Reading (P : R.Fn → Stmt) : Prop where
  read : P .read = readP
  more : P .put = partP
  fin : P .fin = finP
  procs : Procs P
  quiet : ∃ S, Spares P S (.cons .cp (.cons .ci (.cons .pr .nil))) .nil ∧ ∀ g ∈ readRun.calls, g ∈ S

def RunIs (M : Mem) (k : Nat) (b : Bytes) (τ : State) (c : List Char) : Prop := ∃ t σ υ σ₀, b = enc (t ++ c) ∧ Front M k t ∧
  Reader.Ren (Reader.cells M) σ₀ σ ∧ Agree M (pointAt M k) σ ∧ Reader.ReadsBy (Reader.cells M) σ (lines c) υ ∧ υ.Le τ

theorem fed_half (hP : Reading P) (hS : SharedBut M m) (h : Fed P k m b m') (hk : k < 2 ^ 32) (hr : rd M .cu 0 ≤ 16382) (h0 : rd M .gl 157 = levelCount M) :
    ∃ t, Front M k t ∧ ∀ σ, Agree M (pointAt M k) σ → ∃ c υ, b = enc (t ++ c) ∧ Midway M m k 0 c σ υ m' := by
  let _ := hP.procs
  obtain ⟨S, q1, q2⟩ := hP.quiet
  induction h with
  | @first b m₁ m' r hT he =>
    have o : ∀ c, c ≠ .tx → ∀ i, rd m₁ c i = rd m c i := fun c hc i => by simp only [rd, hT.other c hc]
    have S₁ : SharedBut M m₁ := hS.other (fun c hc => o c (by rintro rfl; exact hc (by decide))) fun c hc i _ => o c (by rcases hc with rfl | rfl <;> decide) i
    rw [hP.read] at he
    obtain ⟨hl, t, F, -, h⟩ := Glue.of_wp (fun n => readP_ok (M := M) (a := k) hP.more q1 q2 (S₁.like h0) (S₁.col .pt (by decide)) (S₁.runs 0 (by decide)) hr rfl hk) he
    refine ⟨t, F, fun σ A => ?_⟩
    obtain ⟨c, υ, h1, h2, H⟩ := h σ A
    exact ⟨c, υ, text_enc hT hl h1 h2, { H with
      cols := fun c h i => (H.cols c h i).trans (o c (by rintro rfl; exact h (by decide)) i)
      gl := fun i a b => (H.gl i a b).trans (o _ (by decide) i) }⟩
  | @more b b' m₁ m₂ m' r _ hT he ih =>
    obtain ⟨t, F, ih⟩ := ih
    refine ⟨t, F, fun σ A => ?_⟩
    obtain ⟨c, υ, rfl, H⟩ := ih σ A
    rw [hP.more] at he
    obtain ⟨hl, c', υ', h1, h2, H'⟩ := Glue.of_wp (fun n => partP_ok (M := M) (a := k) q1 q2 H (fun c hc i => by simp only [rd, hT.other c hc]) (hS.col .pt (by decide)) rfl hk) he
    exact ⟨c ++ c', υ', by rw [text_enc hT hl h1 ((Nat.zero_add _).symm.trans h2)]; simp [enc], H'⟩

theorem read_step (hP : Reading P) (hS : SharedBut M m) (he : Took P k m b m') (hk : k < 2 ^ 32)
    (hr : rd M .cu 0 ≤ 16382) (h0 : rd M .gl 157 = levelCount M) : ∃ t, Front M k t ∧ ∀ σ, Agree M (pointAt M k) σ → ∃ c υ, b = enc (t ++ c) ∧
      RunRead M (pointAt M k) (pointAt M (k + 1)) c σ υ m' ∧ RunLeft M m k m' υ := by
  obtain ⟨m₁, m₂, r, h1, h2, h3⟩ := he
  let _ := hP.procs
  obtain ⟨t, F, h⟩ := fed_half hP hS h1 hk hr h0
  refine ⟨t, F, fun σ A => ?_⟩
  obtain ⟨c, υ, e, H⟩ := h σ A
  rw [hP.fin] at h3
  exact ⟨c, υ, e, Glue.of_wp (fun n => finP_ok H A (fun c hc i => by simp only [rd, h2 c hc]) (hS.col .pt (by decide)) (hS.col .ck (by decide)) rfl hk) h3⟩

theorem _root_.Soulgem.Reader.ReadsBy.one {g : Nat → Nat} {σ σ₀ τ υ : State} {ls : List (List Char)} (h : Reader.ReadsBy g σ ls τ) (h' : Reader.ReadsBy g σ ls υ) (R : Reader.Ren g σ₀ σ) : τ.Le υ := fun w t e => by
  obtain ⟨τ₀, h1, R1⟩ := h σ₀ R
  obtain ⟨υ₀, h2, R2⟩ := h' σ₀ R
  cases h1.one h2
  obtain ⟨v, S⟩ := R1.all w (by rw [e]; rfl)
  exact (R2.term S).symm.trans ((R1.term S).trans e)

theorem run_again (hP : Reading P) (I : RunIs M k b τ c) (hS : SharedBut M m) (he : Took P k m b m') (hk : k < 2 ^ 32) (hr : rd M .cu 0 ≤ 16382) (h0 : rd M .gl 157 = levelCount M) :
    ∃ σ υ, RunRead M (pointAt M k) (pointAt M (k + 1)) c σ υ m' ∧ RunLeft M m k m' υ ∧ υ.Le τ := by
  obtain ⟨t, σ, υ, σ₀, rfl, F, R₀, A, e, le⟩ := I
  obtain ⟨t', F', h⟩ := read_step hP hS he hk hr h0
  obtain ⟨c', υ', e', R, X⟩ := h σ A
  obtain ⟨rfl, rfl⟩ := front_split F F' (enc_inj e')
  exact ⟨σ, _, R, X, fun v t h => le v t (R.read.one e R₀ v t h)⟩

theorem took_sure {S : List R.Fn} (hS : AllSure P S givers) (h : ∀ f ∈ ofRun, f ∈ S) (s : Sure m) (ht : Took P k m b m') : Sure m' := by
  obtain ⟨m₁, m₂, r, h1, h2, h3⟩ := ht
  have go : ∀ f ∈ ofRun, ∀ {m m' as l}, Ev P (P f) m as (.go m' l) → Sure m → Sure m' := fun f hf m m' as l ⟨_, i, he⟩ s =>
    sure_exec hS givers_sure i _ (hS _ (h f hf)).1 (hS _ (h f hf)).2 m as s m' (by rw [he]; rfl)
  have text : ∀ {m m' : Mem}, (∀ c, c ≠ .tx → m' c = m c) → Sure m → Sure m' := fun o s =>
    s.congr fun c hc i => by simp only [rd, o c (by rintro rfl; revert hc; decide)]
  refine go .fin (by decide) h3 (text h2 ?_)
  clear h2 h3
  induction h1 with
  | first g1 g2 => exact go .read (by decide) g2 (text g1.other s)
  | more _ g1 g2 ih => exact go .put (by decide) g2 (text g1.other ih)

structure Known (C : Fixed Φ) (M T : Mem) (f : File) (w : Nat → Tree) (τ : State) (s : Nat → Bytes) (n : Nat) (nm pn : Nat → Name) : Prop where
  gated : Gated M f w Φ
  says : Says C M f
  values : ∀ i < declCount M, ∀ v, Cites M i v → τ.terms[v]? = some (w v)
  old : ∀ e < rd M .gl 36, ∃ t, Reader.Held M e t
  deep : R.Deep M
  names : Numbered M nm
  zero : ZeroSucc M nm
  list : rd M .dw 0 = 0
  first : AtRest C M T
  supply : ∀ m', SharedBut M m' → SameValues M m' False → FileNames M nm (startGhost nm pn m') → GateR.Points M (rd m' .ci) →
    GateR.Brought M w (rd m' .ci) (startGhost nm pn m') →
    ((∀ v, 1 < v → R.Is m' v → FormOk C.B m' (startGhost nm pn m') v) → RedRows m' (startGhost nm pn m') C.B) ∧ TypeTab Φ m' (startGhost nm pn m')
  runs : ∀ k < n, ∃ c, RunIs M k (s k) τ c
  count : rd M .cu 0 ≤ 16382
  levels : rd M .gl 157 = levelCount M
  most : n ≤ 16382
  few : ∀ k < n, (pointAt M (k + 1)).decl ≤ declCount M

structure Fits (P : R.Fn → Stmt) (ops : List R.Fn) (pn : Nat → Name) : Prop where
  own : prog P = P
  read : Reading P
  owed : P .owed = owedP
  goesOn : ∃ S T N, Restarts P ops S T N
  sure : ∃ S, AllSure P S givers ∧ ∀ f ∈ ofRun, f ∈ S
  ops : ∀ {Φ : Table} (C : Fixed Φ), ∀ f ∈ ops, Owes P (allTables pn) C f

theorem inv_in {G : Ghost} {o : Origin C} (h : @R.Inv Φ m G C.B (full o pn)) : @R.Inv Φ m G C.B (allTabs (allTables pn) C) :=
  @R.Inv.mk Φ m G C.B (allTabs (allTables pn) C) (@R.Inv.toCore Φ m G C.B (full o pn) h)
    ⟨(@R.Inv.tabs Φ m G C.B (full o pn) h).1, o, (@R.Inv.tabs Φ m G C.B (full o pn) h).2⟩

theorem inv_out {G : Ghost} (h : @R.Inv Φ m G C.B (allTabs (allTables pn) C)) : ∃ o, @R.Inv Φ m G C.B (full o pn) :=
  let ⟨i, h'⟩ := (@R.Inv.tabs Φ m G C.B (allTabs (allTables pn) C) h).2
  ⟨i, @R.Inv.mk Φ m G C.B (full i pn) (@R.Inv.toCore Φ m G C.B (allTabs (allTables pn) C) h)
    ⟨(@R.Inv.tabs Φ m G C.B (allTabs (allTables pn) C) h).1, h'⟩⟩

theorem run_shared (hs : Stays P ops es Shared) (h : Shared T m) {a : Nat} (h1 : Took P a m b m₂) {m₄ : Mem} {l' : Loc}
    (h2 : Soulgem.C.Reach P ops m₂ m₃) (h3 : Ev P (P .owed) m₃ (args [k]) (.go m₄ l')) : Shared T m₂ ∧ Shared T m₃ ∧ Shared T m₄ :=
  have a := h1.stays hs h
  have b := h2.stays hs (fun _ h => h) a
  ⟨a, b, hs.step (.inl (by decide)) b h3⟩

section
variable (H : Fits P ops pn) (K : Known C M T f w τ s n nm pn)
include H K

omit H in
theorem file_cells (S : SharedBut M m) (P : ∀ a ≤ lastName M, rd m .ci a ≠ 0 → ∃ j < constCount M, rd m .ci a = j + 1) (h : LevelsWf m) : OfFile m := by
  refine ⟨fileOk h, (S.col .dw (by decide) 0).trans K.list, ?_, fun a ha => ?_⟩
  · rw [S.count 145 (by decide)]; have : constCount M < _ := K.gated.stores.small.2.1; exact Nat.lt_trans this (by decide)
  · rw [lastName, S.count 144 (by decide)] at ha
    rw [S.count 145 (by decide)]
    by_cases h0 : rd m .ci a = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨j, hj, e⟩ := P a ha h0
      rw [e]; exact hj

omit H in
theorem cells_back (I : RunIn C M k w m) : fileOf (tablesOf pn) C m :=
  ⟨I.fine, file_cells K I.shared (fun a ha h0 => let ⟨j, hj, e, _⟩ := (I.points K.gated).lead a ha h0; ⟨j, hj, e⟩) I.fine.levels, fun m₂ e R₂ A₂ =>
    ⟨_, inv_in (run_inv K.gated K.says (I.grown e) A₂.single R₂ A₂.none K.names K.zero (K.supply m₂)).2.2⟩⟩

theorem first_run (hk : k < n) (A : AtRest C M m) (he : Took P k m (s k) m') :
    RunIn C M k w m' ∧ SameValues M m' False ∧ (∀ r, 0 < r → r ≤ constCount M → OfProof M r → rd m' .cp r ≠ rd M .cp r → InRun M k r) ∧
      Stands (allTables pn) C m' := by
  obtain ⟨c, I⟩ := K.runs k hk
  have most := K.most
  obtain ⟨σ, υ, R, X, le⟩ := run_again H.read I A.shared he (by omega) K.count K.levels
  have I := run_in K.gated K.deep A K.levels K.old R X le K.values (K.few k hk)
  have rest : Rest C m' := A.rest.read (fun c h1 h2 => X.cols c (fun h => h1 ((by decide : ∀ c ∈ .tx :: .wm :: Reader.written, c ∈ runCols) c h)) h2) X.gl fun x => by
    obtain ⟨_, -, V⟩ := X.proofs
    rcases V.names x with e | ⟨j, -, -, -, -, e, e'⟩
    · rw [e]; exact V.proofs _
    · rw [e]; exact .inr e'
  obtain ⟨h1, h2, h3⟩ := run_inv K.gated K.says I (A.one.move (fun c hc => X.cols c (by revert c; decide) (by rintro rfl; revert hc; decide)) fun i hi =>
    X.gl i ((by decide : ∀ i ∈ claimGls, i < 2 ^ 32) i hi) ((by decide : ∀ i ∈ claimGls, i ∉ Reader.runGls) i hi)) rest X.none K.names K.zero (K.supply m')
  obtain ⟨S, hS, hr⟩ := H.sure
  exact ⟨I, h1, h2, ⟨_, inv_in h3⟩, took_sure hS hr A.sure he, cells_back K I⟩

theorem chain_rest (hs : Stays P ops es Shared) (h : Chain P ops n s T ks m) : Shared T m ∧ AtRest C M m := by
  induction h with
  | nil => exact ⟨.refl _, K.first⟩
  | @run ks m a m₂ m₃ m₄ l' _ ha hr hc ho ih =>
    obtain ⟨sh, ih⟩ := ih
    obtain ⟨R₂, V₂, W₂, I₂⟩ := first_run H K ha ih hr
    obtain ⟨-, T₃, T₄⟩ := run_shared hs sh hr hc ho
    obtain ⟨S, Y, N, go⟩ := H.goesOn
    have S₃ : SharedBut M m₃ := K.first.shared.trans T₃.but
    obtain ⟨⟨⟨G₃, I₃⟩, Q₃, -⟩, g⟩ := calls_stand go (fileOf_back (tablesOf pn)) H.ops hc.calls I₂
    have cp : ∀ r, rd m₃ .cp r = rd m₂ .cp r := g.cols .cp (by decide) (by decide)
    obtain ⟨o, I₃⟩ := inv_out I₃
    obtain ⟨S', hS', ow⟩ := H.sure
    have ow := ow .owed (by decide)
    have ow' := (hS' _ ow).2
    rw [H.owed] at ow' ho
    have sure : ∀ f ∈ S', ∀ {m m' n l}, m' ∈ ((P f).exec P n m l).mem → Sure m → Sure m' := fun f hf m m' n l h h' =>
      sure_exec hS' givers_sure n _ (hS' f hf).1 (hS' f hf).2 m l h' m' h
    have small := K.gated.stores.small.2.1
    have most := K.most
    obtain ⟨m₅, m₆, ⟨D, Q₅⟩, Q, q⟩ := Glue.of_wp (fun j => owed_ok (R := fun m₁ => (∃ G', Drop m₃ G₃ m₁ G' ∧ @R.Inv Φ m₁ G' C.B (full o pn)) ∧ Sure m₁)
      (A := fun m m' => SameFile m m' ∧ (Sure m → Sure m' ∧ (OfFile m → (∀ r c, C.record r = some c → rd m .cm r ≠ 0 → Mark Φ C.Ok C.rank C.out c (C.pf c)) → Rest C m' ∧ One m')))
      (k := a) (by omega)
      (fun i _ => by
        let _ := full o pn
        have := reset_ok (X := P) (n := i) [] I₃
        rw [H.own] at this
        unfold Soulgem.R.Runs wp at this; unfold wp
        cases e : (P .reset).exec P i m₃ (args []) with
        | go m' l' => rw [e] at this; exact ⟨this, sure .reset (ow' _ (by decide)) (by rw [e]; rfl) Q₃⟩
        | stop | none => trivial)
      fun i _ m => by
        unfold wp
        cases e : (P .again).exec P i m (args []) with
        | go m' l' =>
          refine ⟨spares_fn go.file go.rest.1 m' (by rw [e]; rfl), fun h => ⟨sure .again (ow' _ (by decide)) (by rw [e]; rfl) h, fun F mk => ?_⟩⟩
          have := again_rest G₃ (P := P) (n := i) (l := args []) go.reset h F mk
          rw [← go.again] at this
          unfold wp at this; rw [e] at this; exact ⟨this.1, this.2.single⟩
        | stop | none => trivial) ho
    have Q₆ : Sure m₆ := Q₅.congr fun c hc i => Q.other c i (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)
    have T₆ : Shared m₃ m₆ := by
      obtain ⟨_, D, -⟩ := D
      have o : ∀ c, c ∉ [Col.cp, .ci, .pr, .sl, .gl] → ∀ i, rd m₆ c i = rd m₃ c i := fun c h i => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        exact (Q.other c i h.1 h.2.1 h.2.2.1).trans (D.same c h.2.2.2.1 h.2.2.2.2 i)
      exact ⟨fun c hc => o c (by revert c; decide),
        fun i hi => by
          obtain ⟨h1, h2, h3⟩ := (by decide : ∀ i ∈ sharedGl, 6 ≤ i ∧ i < 2 ^ 32 ∧ i ≠ 8) i hi
          exact (Q.other _ i (by decide) (by decide) (by decide)).trans (D.gl i h1 h2 h3),
        fun c hc i _ => o c (by rcases hc with rfl | rfl <;> decide) i,
        fun c hc i _ => o c (by rcases hc with rfl | rfl <;> decide) i⟩
    have S₆ : SharedBut M m₆ := S₃.trans T₆.but
    have A₆ : AtRest C M m₆ := owed_rest K.gated (R₂.grown g) S₃ (fun r r0 r1 h h' => (cp r).trans (V₂ r r0 r1 h h')) S₆ ((T₃.trans T₆).claims K.first.claims) I₃ D Q
      (fun r r0 r1 h h' => W₂ r r0 r1 h (by rwa [cp r] at h')) Q₆
    have A₄ : AtRest C M m₄ := by
      rcases q with rfl | ⟨e, q⟩
      · exact A₆
      generalize e₇ : wr m₆ .gl 35 (rd m₆ .gl 157) = m₇ at e q
      have S₇ : SharedBut M m₇ := S₆.trans (Shared.but (e₇ ▸ shared_wr (by decide) (by decide) (fun _ => by decide) (by simp)))
      have c₇ : levelCount m₇ = levelCount M := by
        rw [← K.levels, ← S₆.count 157 (by decide), ← e₇]; exact (rd_wr_same ..).trans (Nat.mod_eq_of_lt (rd_lt m₆ .gl 157))
      have o : ∀ c, c ≠ .gl → ∀ i, rd m₇ c i = rd m₆ c i := fun c hc i => by rw [← e₇, rd_wr_col hc]
      have Q₇ : Sure m₇ := sure_exec (l := fun _ => 0) hS' givers_sure 1 (.store .gl (.lit 35) (.load .gl (.lit 157))) (by decide) (by simp [Stmt.calls]) m₆ Q₆ m₇ (by rw [← e₇]; rfl)
      obtain ⟨Q₈, R₈⟩ := q Q₇
      have P₇ : ∀ x ≤ lastName M, rd m₇ .ci x = rd M .ci x := fun x hx => (o .ci (by decide) x).trans (A₆.names x hx)
      have F₇ := file_cells K S₇ (fun x hx h0 => by
        rw [P₇ x hx] at h0 ⊢
        obtain ⟨j, hj, q, -⟩ := (GateR.Red.points K.gated.stores K.gated.found K.gated.marked).lead x hx h0
        exact ⟨j, hj, q⟩) (file_levels K.gated (S₇.fixes K.levels (Nat.le_of_eq c₇.symm)) c₇)
      obtain ⟨R₉, O₉⟩ := R₈ F₇ fun r x hr hx => A₆.rest.marks r x hr (by rwa [o .cm (by decide)] at hx)
      exact ⟨S₇.grown (by rw [K.levels, c₇]) e.grown, R₉,
        fun r h1 h2 h3 h4 => ((e.col .cp (by decide) r).trans (o .cp (by decide) r)).trans (A₆.values r h1 h2 h3 h4),
        fun x hx => (e.col .ci (by decide) x).trans (P₇ x hx), Q₈, T₄.claims K.first.claims, O₉⟩
    exact ⟨T₄, A₄⟩

end

theorem Stays.shared {S : List R.Fn} (h : Shares P S) (hf : ∀ f, f ∈ ofRun ∨ f = .again ∨ f ∈ ops → f ∈ S) : Stays P ops es Shared where
  start _ := .refl _
  step hx hk he := by
    obtain ⟨-, n, he⟩ := he
    exact hk.trans (shared_fn h (hf _ hx) _ (by rw [he]; rfl))
  halt hx hk he := by
    obtain ⟨-, n, he⟩ := he
    exact hk.trans (shared_fn h (hf _ (.inr (.inr hx))) _ (by rw [he]; rfl))
  other h hk := hk.other (fun d hd i => by simp only [rd, h d fun hs => hd ((by decide : ∀ c ∈ R.scratch, c ∈ runCols) d hs)])
    fun d hd i _ => by simp only [rd, h d (by rcases hd with rfl | rfl <;> decide)]

theorem wp_any {s : Stmt} {m : Mem} {l : Loc} : wp P (fun _ => True) n s (fun _ _ => True) m l := by unfold wp; split <;> trivial

theorem texts_enc {t : List Char} {sc : Nat → List Char} (h0 : s 0 = enc (t ++ sc 0)) (h : ∀ k < n, k ≠ 0 → s k = enc (sc k)) :
    ∀ j < n, (List.range (j + 1)).flatMap s = enc (t ++ (List.range (j + 1)).flatMap sc)
  | 0, _ => by simpa using h0
  | j + 1, hj => by
    rw [List.range_succ, List.flatMap_append, texts_enc h0 h j (by omega), List.flatMap_append]
    simp [enc, h (j + 1) hj (Nat.succ_ne_zero _)]

theorem says_same {m m' : Mem} (h : SharedBut m m') : ownRecord m' = ownRecord m ∧ rowOf m' = rowOf m ∧ outAt m' = outAt m := by
  have n : ∀ j, constName m' j = constName m j := fun j => by
    simp only [constName, gcAt, h.col .gc (by decide), sameName (h.col .nm (by decide)) (h.col .nb (by decide))]
  have c : constCount m' = constCount m := h.count 145 (by decide)
  have r : rowOf m' = rowOf m := funext fun a => by simp only [rowOf, c, n]
  exact ⟨funext fun j => by simp only [ownRecord, c, n, h.col .ck (by decide)], r, funext fun a => by simp only [outAt, r, h.col .co (by decide)]⟩

/-- For each gated file there is a kernel of the kind `Kern` that speaks of its tables. -/
def Offers (Kern : ∀ {Φ : Table}, Fixed Φ → Prop) : Prop := ∀ {M : Mem} {f : File} {w Φ}, Gated M f w Φ → Φ.Proper → ∃ C : Fixed Φ, Says C M f ∧ Kern C

/-- What the marks of the real program show of a file in a theory of the kind `Kern`. -/
def Shows (Kern : ∀ {Φ : Table}, Fixed Φ → Prop) (Adm : File → Prop) : Prop := ∀ (f : File) (Φ : Table) (C : Fixed Φ), Passed f Φ → Kern C → C.pf = f.proof →
  (∀ c ∈ Φ.safe, Mark Φ C.Ok C.rank C.out c (C.pf c)) → Adm f

theorem about_of {Φ : Table} {C : Fixed Φ} {f : File} {ts : Tables} {F : Frozen (rStore P ops ts)} (S : Says C M f) (h : SharedBut M F.mem) :
    About (P := P) (ops := ops) C F :=
  ⟨S.record.trans (says_same h).1.symm, S.rank.trans (says_same h).2.1.symm, S.out.trans (says_same h).2.2.symm⟩

theorem topped_rest {N S R : List R.Fn} (hA : AllFns P S R) (X : TopFns P N) (inj : Function.Injective pn) {o : Origin C} (hM : Ready o pn M) {m₁ : Mem} (h : Topped P M m₁) :
    (Rest C m₁ ∧ Claims C m₁ ∧ One m₁) ∧ Sure m₁ ∧ ∀ i, (rd m₁ .cp i = rd M .cp i ∧ rd m₁ .ci i = rd M .ci i) := by
  rcases h with ⟨l, -, n, e⟩ | ⟨m, l, ⟨-, n, e⟩, -, k, e'⟩ <;> rw [X.top] at e
  · exact ⟨top_real hA X inj hM (.inl ⟨n, _, e⟩), top_sure X.sure X.has hM.sure m₁ (by rw [e]; rfl), top_values X m₁ (by rw [e]; rfl)⟩
  · have hm : m₁ ∈ ((P .again).exec P k m (args [])).mem := by rw [e']; rfl
    have ha := X.has .again (by decide)
    exact ⟨top_real hA X inj hM (.inr ⟨m, n, k, _, e, e'⟩), sure_exec X.sure givers_sure k _ (X.sure _ ha).1 (X.sure _ ha).2 m _ (top_sure X.sure X.has hM.sure m (by rw [e]; rfl)) m₁ hm, fun i =>
      have t := top_values X m (by rw [e]; rfl) i
      ⟨((spares_fn X.spares ha m₁ hm).1 .cp (by decide) (by decide) i).trans t.1, ((spares_fn X.spares ha m₁ hm).1 .ci (by decide) (by decide) i).trans t.2⟩⟩

theorem first_rest {N S R : List R.Fn} (hA : AllFns P S R) (X : TopFns P N) (inj : Function.Injective pn) (L : Loaded C M f w nm) (st : Started P es M T) : AtRest C M T := by
  obtain ⟨m₁, he, same⟩ := st.top
  obtain ⟨⟨R₁, c₁, o₁⟩, s₁, v₁⟩ := topped_rest hA X inj (L.ready (pn := pn)) he
  exact {
    shared := st.but
    rest := R₁.keep (fun c h h' _ _ _ => same c h') (fun i _ _ => same .gl (by decide) i)
      fun a => .inl (by rw [same .pr (by decide), same .ci (by decide)])
    values := fun r _ _ _ _ => (same .cp (by decide) r).trans (v₁ r).1
    names := fun a _ => (same .ci (by decide) a).trans (v₁ a).2
    sure := s₁.congr fun c hc => same c (by rintro rfl; revert hc; decide)
    claims := c₁.move (fun c hc => same c (by rintro rfl; revert hc; decide)) fun i _ => same .gl (by decide) i
    one := o₁.move (fun c hc => same c (by rintro rfl; revert hc; decide)) fun i _ => same .gl (by decide) i }

theorem file_read {Kern : ∀ {Φ : Table}, Fixed Φ → Prop} (hK : Offers Kern) {N S R : List R.Fn} (H : Fits P ops pn) (hg : P .gate = gateP) (hq : P .recrows = recrowsP) (hA : AllFns P S R) (X : TopFns P N)
    (hs : Stays P ops es Shared) (inj : Function.Injective pn) (hE : ∀ c, isEmpty c = true ∨ c = .rr ∨ c = .ru → c ∈ es) :
    (program P ops (allTables pn) es Shared (Tied es) (AboutOf Kern)).ReadOk := by
  intro F s m hpos hG hr
  obtain ⟨hB, hruns, hcut⟩ := id hG
  obtain ⟨-, hR, hstart⟩ := hB.runs
  rw [← hruns] at hR
  obtain ⟨M₀, st⟩ := gate_start hg hq X.top X.shares X.spares X.has hB
  have hr0 : F.runs = rd M₀ .cu 0 := hruns.trans (st.but.runs 0 (by decide))
  have hR' : rd M₀ .cu 0 ≤ 16382 := hr0 ▸ hR
  have lv := st.fresh.levels
  have shared : ∀ {ks m}, Chain P ops F.runs s F.mem ks m → Shared F.mem m := fun h => by
    induction h with
    | nil => exact .refl _
    | run _ _ h1 h2 h3 ih => exact (run_shared hs ih h1 h2 h3).2.2
  have each : ∀ k, ∃ t m₂, k < F.runs → Front M₀ k t ∧ ∀ σ, Agree M₀ (pointAt M₀ k) σ → ∃ c υ, s k = enc (t ++ c) ∧
      RunRead M₀ (pointAt M₀ k) (pointAt M₀ (k + 1)) c σ υ (m k) ∧ RunLeft M₀ m₂ k (m k) υ := fun k => by
    by_cases hk : k < F.runs
    · obtain ⟨-, ks, m₁, h1, h2⟩ := hr k hk
      obtain ⟨t, h⟩ := read_step H.read (st.but.trans (shared h1).but) h2 (by omega) hR' lv
      exact ⟨t, m₁, fun _ => h⟩
    · exact ⟨[], M₀, fun h => absurd h hk⟩
  obtain ⟨t, each⟩ := Classical.axiomOfChoice each
  obtain ⟨m₂, each⟩ := Classical.axiomOfChoice each
  have texts : ∀ k, ∃ c, k < F.runs → ∀ σ, Agree M₀ (pointAt M₀ k) σ → s k = enc (t k ++ c) ∧ ∃ υ,
      RunRead M₀ (pointAt M₀ k) (pointAt M₀ (k + 1)) c σ υ (m k) ∧ RunLeft M₀ (m₂ k) k (m k) υ := fun k => by
    by_cases h : k < F.runs ∧ ∃ σ, Agree M₀ (pointAt M₀ k) σ
    · obtain ⟨hk, σ, A⟩ := h
      obtain ⟨c, -, e, -⟩ := (each k hk).2 σ A
      refine ⟨c, fun _ σ' A' => ?_⟩
      obtain ⟨c', υ', e', R, X⟩ := (each k hk).2 σ' A'
      obtain rfl := List.append_cancel_left (enc_inj (e.symm.trans e'))
      exact ⟨e, υ', R, X⟩
    · exact ⟨[], fun hk σ A => absurd ⟨hk, σ, A⟩ h⟩
  obtain ⟨sc, texts⟩ := Classical.axiomOfChoice texts
  obtain ⟨⟨p0, pn'⟩, T, h, J, ht, hh⟩ := (each 0 hpos).1.first rfl
  rw [← hr0] at pn'
  obtain ⟨f, w, τ, FR⟩ := file_ok (X := fun k υ => RunLeft M₀ (m₂ k) k (m k) υ) (s := sc) (m := m) hh T p0
    (fun k hk σ A => (texts k hk σ A).2) pn' fun _ _ _ X => X.placed
  have is : ∀ k < F.runs, RunIs M₀ k (s k) τ (sc k) := fun k hk => by
    obtain ⟨σ, υ, σ₀, R₀, A, R, -, le⟩ := FR.own k hk
    exact ⟨t k, σ, υ, σ₀, (texts k hk σ A).1, (each k hk).1, R₀, A, R.read, le⟩
  obtain ⟨g, read, same⟩ := FR.read
  have den : Short.Denotes (F.text s) g := by
    have e : F.text s = enc (h ++ '\n' :: (List.range F.runs).flatMap sc) := by
      obtain ⟨j, e⟩ : ∃ j, F.runs = j + 1 := ⟨F.runs - 1, by omega⟩
      have := texts_enc (s := s) (sc := sc) (t := t 0) (n := F.runs) (by obtain ⟨_, _, _, _, _, _, _, A, _⟩ := is 0 hpos; exact (texts 0 hpos _ A).1)
        (fun k hk h0 => by
          obtain ⟨_, σ, _, _, -, -, -, A, -⟩ := is k hk
          have := (texts k hk σ A).1
          rwa [(each k hk).1.later h0] at this) j (by omega)
      rw [Frozen.text, e, this, ht]; simp
    rw [e]; exact read
  obtain ⟨v, v1, v2⟩ := FR.version
  obtain ⟨Φ, g1, g2, g3, rw₀⟩ := gate_table st FR.rows v2 (v1.trans (by cases v <;> rfl))
  have fr := st.fresh
  have K₀ : Gated M₀ f w Φ := ⟨FR.rows, g1, g2, g3, st.room⟩
  refine ⟨f, ⟨g, den, same⟩, ⟨hruns, ?_, M₀, st, ⟨w, FR.rows⟩, ⟨v, v2, v1.trans (by cases v <;> rfl)⟩, fun r hr hk hl => ?_⟩, fun Φ' hP => ?_⟩
  · have : (F.text s).length = F.cut F.runs := flat_length (by rw [hcut 0 (by omega)]; exact hstart) _ fun k hk => (hr k hk).1
    rw [this, hcut _ (Nat.le_refl _)]
  · exact GateR.type_shared FR.rows rfl g1 g2 g3 hr (by omega) (by omega) hl
  cases hP.unique_table g1.toIsTable
  have pr : Φ.Proper := File.proper (fun d hd => den.noAtoms d (same.2.mem_iff.mpr hd)) hP.toIsTable
  obtain ⟨C, S, kern⟩ := hK K₀ pr
  obtain ⟨nm, N⟩ := numbered (m := M₀) fun i hi j hj e => by
    have small := FR.rows.small.1
    have z : (GateR.V M₀ 119 0).toNat = lastName M₀ := (GateR.sizes FR.rows).1
    have ei : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have ej : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    have := g2.injective (.ofNat 32 i) (.ofNat 32 j) (by omega) (by omega) (by rw [ei, ej]; exact e)
    rw [← ei, ← ej, this]
  have own : ∀ i k c, (k, c) ∈ GateW.ownIds → k < 2 ^ 31 → rd M₀ .gl i = rd M₀ .gl (k + 128) → rd M₀ .gl i ≤ lastName M₀ →
      nm (rd M₀ .gl i) = c := fun i k c h hk e hi => by
    have small := FR.rows.small.1
    have z : (GateR.V M₀ 119 0).toNat = lastName M₀ := (GateR.sizes FR.rows).1
    have g := GateR.gl127 (M := M₀) hk
    rw [← e, Nat.mod_eq_of_lt (by omega)] at g
    have := (g3.own _ h (by rw [g, z]; exact hi)).1
    rwa [g, ← N.name _ hi] at this
  have R₀ := rw₀ (hE _ (.inr (.inl rfl))) (hE _ (.inr (.inr rfl)))
  have em : ∀ c, isEmpty c = true → ∀ i, rd M₀ c i = 0 := fun c h => st.empty c (hE c (.inl h)) (by rintro rfl; revert h; decide) (by rintro rfl; revert h; decide)
  have zs : ZeroSucc M₀ nm := ⟨own 6 1 _ (by decide) (by decide) fr.zero, own 7 2 _ (by decide) (by decide) fr.succ⟩
  have L : Loaded C M₀ f w nm := ⟨K₀, S, N, fr, R₀, em, zs, FR.old, pn'.2.2.2 ▸ FR.agree.few.2, ⟨by rw [fr.unread.1]; exact Nat.zero_le _, fr.unread.2⟩⟩
  have K : Known C M₀ F.mem f w τ s F.runs nm pn := {
    gated := K₀, says := S, values := FR.proof, old := FR.old, deep := FR.deep, names := N, zero := zs, list := fr.counters.list
    first := first_rest hA X inj L st
    supply := fun m' h v N' Pt Br => rows_supply K₀ S pr fr R₀ h v N' Pt Br
    runs := fun k hk => ⟨_, is k hk⟩
    count := hR', levels := lv, most := hR, few := fun k hk => FR.few (k + 1) hk }
  refine ⟨C, ⟨S.pf, ⟨about_of S st.but, kern⟩, fun c hc => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨r, r1, r2⟩ := GateR.covered FR.rows rfl g1 g2 g3 hc
    obtain ⟨q1, q2, q3, q4, -⟩ := ownRecord_some r2
    obtain ⟨k, hk, hin⟩ := find_run (F := firstConst M₀) (r := r) (by
      show gdAt M₀ (pointAt M₀ 0).decl 1 = 0; rw [p0]; exact T.first) q1 F.runs (by
      show r ≤ gdAt M₀ (pointAt M₀ F.runs).decl 1; rw [pn'.2.2.1, T.last]; exact q2)
    refine ⟨k, hk, r, fun m m' l hS he => ?_, (congrFun S.record r).trans r2⟩
    have hS := st.but.trans hS.but
    rw [H.owed] at he
    obtain ⟨_, _, -, Q, -⟩ := Glue.of_wp (fun j => owed_ok (R := fun _ => True) (A := fun _ _ => True) (k := k) (by omega) (fun _ _ => wp_any) fun _ _ _ => wp_any) he
    have := Q.marked r ((inRun_eq hS).mpr hin)
    unfold Settled at this
    rw [hS.col .ck (by decide)] at this
    exact (this.resolve_left q3).resolve_left q4
  · obtain ⟨-, ks, m₁, h1, h2⟩ := hr k hk
    exact (first_run H K hk (chain_rest H K hs h1).2 h2).2.2.2

end Soulgem.C
