module

public import Soulgem.Theory.Truth.Constants
public import Soulgem.Theory.Truth.Reading
public import Soulgem.Theory.Typing.Laws
public import Metalean.SetTheory.ZFC.Aczel

@[expose] public section

universe u

namespace Soulgem

open Metalean ZFSet

variable [Universes.{u}] {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place}

def Table.Own (Φ : Table) (c : Name) : Prop := Φ.decl (Φ.home c) = Φ.fixed (Φ.home c)

omit [Universes.{u}] in
theorem trConst_record (hS : B.Std) (hE : Builds B E pl) {ℓ : Nat} {c : Name}
    {ls : List (Level ℓ)} {e} (h : trConst B E pl c ls = some e) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pl₀ : Place) (pre : E₀.Prefix E) (d : RawDecl) (sig : Sig)
      (e₀ : Entry ζ₀ sig) (η : Head ζ sig) (x : Σ nl, Expr ζ nl 0),
      Φ.decl (Φ.home c) = some d ∧ c ∈ d.declares (Φ.home c) ∧
      trEntry B E₀ pl₀ (Φ.home c) d = some ⟨sig, e₀⟩ ∧ E.get η = e₀.map pre.sigs ∧
      headTerm B E c ⟨sig, η⟩ = some x ∧ atLevels ls x = some e := by
  unfold trConst at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨i, h1, ⟨sig, η⟩, h2, x, h3, h4⟩ := h
  obtain ⟨ζ₀, E₀, pl₀, pre, d, sig', e₀, η', g1, g2, g3, g4, -⟩ := hE.get h1
  rw [h2] at g3
  cases g3
  refine ⟨ζ₀, E₀, pl₀, pre, d, sig, e₀, η, x, g1, ?_, g2, g4, h3, h4⟩
  cases sig with
  | const kind nl =>
    simp only [headTerm] at h3
    split at h3
    · next hc =>
      rw [hc]
      cases d <;> simp [RawDecl.declares]
      · simp only [trEntry] at g2
        split at g2
        · simp at g2
        · cases g2
      · simp [trEntry] at g2
    · cases h3
  | «inductive» ι =>
    simp only [headTerm, g1] at h3
    split at h3
    · next hd => cases hd; exact hS.own _ _ _ _ _ h3
    · cases h3
  | «init_quot» =>
    have hd : d = .quot := by
      cases d <;> simp only [trEntry, Option.map_eq_some_iff, Option.bind_eq_some_iff] at g2 <;>
        try rfl
      all_goals first
        | (obtain ⟨_, _, _, _, g2⟩ := g2; cases g2)
        | (obtain ⟨_, _, g2⟩ := g2; cases g2)
        | (split at g2 <;> simp at g2)
    subst hd
    simp only [headTerm, quotTerm] at h3
    simp only [RawDecl.declares, quotNames]
    split at h3
    · simp [*]
    split at h3
    · simp [*]
    split at h3
    · simp [*]
    split at h3
    · simp [*]
    · cases h3

omit [Universes.{u}] in
theorem fixedRecord_cases {f : Version} {h : Name} {d : RawDecl} (hd : fixedRecord f h = some d) :
    (h = `Eq ∧ d = .block (eqRaw f)) ∨ (h = `Iff ∧ d = .block (iffRaw f)) ∨
    (h = `Nonempty ∧ d = .block (nonemptyRaw f)) ∨ (h = `Nat ∧ d = .block (natRaw f)) ∨
    (h = `False ∧ d = .block (falseRaw f)) ∨ (h = `Quot ∧ d = .quot) ∨
    (h = `propext ∧ d = .axiom [] propextRaw) ∨
    (h = `Classical.choice ∧ d = .axiom [`u] choiceRaw) ∨
    (h = `Quot.sound ∧ d = .axiom [`u] (quotSoundRaw f)) := by
  unfold fixedRecord at hd
  split_ifs at hd <;> cases hd <;> simp [*]

omit [Universes.{u}] in
theorem fixedRecord_of_declares {f : Version} {h c : Name} {d : RawDecl} (hd : fixedRecord f h = some d)
    (hc : c ∈ d.declares h) :
    (c = `Eq → d = .block (eqRaw f)) ∧ (c = `Iff → d = .block (iffRaw f)) ∧
    (c = `Nonempty → d = .block (nonemptyRaw f)) ∧ (c = `False → d = .block (falseRaw f)) ∧
    (c = `Nat ∨ c = `Nat.zero ∨ c = `Nat.succ ∨ c = `Nat.rec → d = .block (natRaw f)) ∧
    (c = `Quot ∨ c = `Quot.mk → d = .quot) := by
  rcases fixedRecord_cases hd with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw, iffRaw, nonemptyRaw, natRaw, falseRaw,
      quotNames] at hc ⊢ <;>
    rcases hc with rfl | rfl | rfl | rfl <;> simp

omit [Universes.{u}] in
theorem trConst_block (hS : B.Std) (hE : Builds B E pl) {ℓ : Nat} {c : Name}
    {ls : List (Level ℓ)} {e} (h : trConst B E pl c ls = some e) (ho : Φ.Own c) {b : RawBlock}
    (hb : ∀ d, Φ.fixed (Φ.home c) = some d → c ∈ d.declares (Φ.home c) → d = .block b)
    {ι : IndSig} {I : ∀ {ζ}, Inductive ζ ι}
    (hI : ∀ {ζ₁ ζ₂} (pre : Sigs.Prefix ζ₁ ζ₂), (I (ζ := ζ₁)).map pre = I)
    (he : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c b = some r → r = ⟨ι, I⟩) :
    ∃ (η : Head ζ (.inductive ι)) (x : Σ nl, Expr ζ nl 0), (E.get η).block = I ∧
      B.term E η b c = some x ∧ atLevels ls x = some e := by
  obtain ⟨ζ₀, E₀, pl₀, pre, d, sig, e₀, η, x, h1, h2, h3, h4, h5, h6⟩ := trConst_record hS hE h
  obtain rfl := hb d (ho.symm.trans h1) h2
  simp only [trEntry] at h3
  split at h3
  · obtain ⟨r, h7, h8⟩ := Option.map_eq_some_iff.mp h3
    obtain rfl := he _ _ _ _ h7
    cases h8
    refine ⟨η, x, ?_, by simpa [headTerm, h1] using h5, h6⟩
    rw [h4, Entry.block_map]
    exact hI pre.sigs
  · cases h3

omit [Universes.{u}] in
theorem exists_of_atLevels {ℓ : Nat} {ls : List (Level ℓ)} {k : Nat} {t : Expr ζ k 0} {e}
    (h : atLevels ls ⟨k, t⟩ = some e) : ∃ us : Fin k → Level ℓ, e = t{us} ∧
      ls = List.ofFn us := by
  unfold atLevels at h
  split at h
  · next hl =>
    cases h
    refine ⟨_, rfl, List.ext_getElem (by simpa using hl) fun i _ _ => by simp [argLevels]⟩
  · cases h

def Interp.only {ℓ : Nat} (I : Interp ζ ℓ) (S : Set Name) [DecidablePred (· ∈ S)] : Interp ζ ℓ :=
  { I with const := fun c ls => if c ∈ S then I.const c ls else none }

omit [Universes.{u}] in
theorem Tree.go_only {ℓ n : Nat} (I : Interp ζ ℓ) (S : Set Name) [DecidablePred (· ∈ S)] (t : Tree)
    (val : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)) (h : t.names ⊆ S) :
    go (I.only S) val bv t = go I val bv t := by
  induction t generalizing n with
  | atom | bvar | sort | lit => rfl
  | const c => simp only [go, Interp.only, ite_eq_left (h rfl)]
  | app f a hf ha => simp only [go, hf _ _ fun _ h' => h (.inl h'), ha _ _ fun _ h' => h (.inr h')]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, hA _ _ fun _ h' => h (.inl h'), hb _ _ fun _ h' => h (.inr h')]
  | letE A v b hA hv hb =>
    simp only [go, hA _ _ fun _ h' => h (.inl (.inl h')), hv _ _ fun _ h' => h (.inl (.inr h')),
      hb _ _ fun _ h' => h (.inr h')]
  | proj S i e he =>
    simp only [go, he _ _ fun _ h' => h (.inr h')]
    rfl

theorem natRep_mem : ∀ n, natRep.{u} n ∈ U_ 0
  | 0 => by
    rw [natRep, entryValue]
    exact (type_isUniverse 0).pair ((type_isUniverse 0).pair ((type_isUniverse 0).numeral _) ((type_isUniverse 0).numeral _))
      ((type_isUniverse 0).encode fun i => i.elim0)
  | n + 1 => by
    rw [natRep, entryValue]
    refine (type_isUniverse 0).pair ((type_isUniverse 0).pair ((type_isUniverse 0).numeral _) ((type_isUniverse 0).numeral _))
      ((type_isUniverse 0).encode fun i => ?_)
    obtain rfl := Fin.eq_zero i
    exact natRep_mem n

theorem natRec_rep (a : Ty) (z : a.El) (s : Nat → a.El → a.El) (g : Nat → a.El) (h0 : g 0 = z)
    (h1 : ∀ k, g (k + 1) = s k (g k)) {ε : SemEnv.{u} ζ 0} {η : Head ζ (.inductive natSig)}
    (hN : ∀ us, Inductive.Sound E ε η us) (hb : (E.get η).block = natBlock) (us : Fin 1 → Level 0)
    (hu : a.set natRep.{u} ∈ S_ ((us 0).eval ![])) (n : Nat) :
    Aczel.app (Aczel.app (Aczel.app (Aczel.app ε[![]]⟦(natRecTerm η){us}⟧
      (Aczel.lam (rangeNat natRep) fun _ => a.set natRep)) (a.rep natRep z))
      ((Ty.fn .nat (.fn a a)).rep natRep s)) (natRep n) = a.rep natRep (g n) := by
  have hr := natRep_injective.{u}
  have mem (k : Nat) : natRep.{u} k ∈ rangeNat natRep.{u} := mem_rangeNat.mpr ⟨k, rfl⟩
  refine natRec_value hN hb us (fun n => a.rep natRep (g n)) ?_ ?_ ?_ (by rw [h0]) ?_ n
  · exact Aczel.lam_mem_pi fun _ _ => hu
  · rw [Aczel.app_lam (mem 0)]
    exact Ty.rep_mem hr z
  · have := Ty.rep_mem hr (a := .fn .nat (.fn a a)) s
    simp only [Ty.set] at this
    refine (Aczel.pi_congr fun x hx => ?_) ▸ this
    rw [Aczel.app_lam hx, Aczel.app_lam (mem _)]
  · intro k
    have h2 : Aczel.app ((Ty.fn .nat (.fn a a)).rep natRep s) (natRep k) =
        (Ty.fn a a).rep natRep (s k) := Ty.app_rep hr (a := .nat) (b := .fn a a) s k
    rw [h2, Ty.app_rep hr, h1]

theorem Ty.set_mem : ∀ a : Ty, a.set natRep.{u} ∈ S_ 1
  | prop => truth_mem_type 0
  | nat => by
    have ⟨w, hw, h⟩ := (Small.nat (type_isUniverse 0)).range (type_isUniverse 0) natRep_mem
    have e : rangeNat natRep = w := ZFSet.ext fun z => mem_rangeNat.trans (h z).symm
    change rangeNat natRep ∈ U_ 0
    exact e ▸ hw
  | fn a b => by
    have := pi_mem_sort_imax a.set_mem fun _ _ => b.set_mem
    simpa [set] using this

structure SentenceBlocks (E : Env ζ) (ε : SemEnv.{u} ζ 0) : Prop where
  nat : ∀ (η : Head ζ (.inductive natSig)) us, Inductive.Sound E ε η us
  false : ∀ (η : Head ζ (.inductive falseSig)) us, Inductive.Sound E ε η us
  eq : ∀ η : Head ζ (.inductive Eq.sig), Inductive.Sound E ε η fun _ => .succ .zero

open Classical in
theorem reads (hS : B.Std) (hE : Builds B E pl) {ε : SemEnv.{u} ζ 0}
    (hs : SentenceBlocks E ε) (lv : Name → Level 0)
    {S : Set Name} (ho : ∀ c ∈ S, Φ.Own c) :
    InterpReads ((interp B E pl lv).only S) ε natRep.{u} := by
  have use {c : Name} {ls : List (Level 0)} {e}
      (h : ((interp B E pl lv).only S).const c ls = some e) :
      trConst B E pl c ls = some e ∧ Φ.Own c := by
    simp only [Interp.only] at h
    split at h
    · next hc => exact ⟨h, ho c hc⟩
    · cases h
  have nat {c : Name} {ls : List (Level 0)} {e}
      (h : ((interp B E pl lv).only S).const c ls = some e)
      (hc : c = `Nat ∨ c = `Nat.zero ∨ c = `Nat.succ ∨ c = `Nat.rec) :=
    trConst_block hS hE (use h).1 (use h).2
      (fun d hd h' => (fixedRecord_of_declares hd h').2.2.2.2.1 hc) natBlock_map hS.natBlock
  constructor
  · intro e h
    obtain ⟨η, x, hb, hx, he⟩ := nat h (by simp)
    obtain rfl := hS.nat _ _ _ hb hx
    obtain ⟨us, rfl, -⟩ := exists_of_atLevels he
    exact natTerm_value (hs.nat η) hb us _
  · intro e h
    obtain ⟨η, x, hb, hx, he⟩ := nat h (by simp)
    obtain rfl := hS.zero _ _ _ hb hx
    obtain ⟨us, rfl, -⟩ := exists_of_atLevels he
    exact zeroTerm_value (hs.nat η) hb us _
  · intro e h
    obtain ⟨η, x, hb, hx, he⟩ := nat h (by simp)
    obtain rfl := hS.succ _ _ _ hb hx
    obtain ⟨us, rfl, -⟩ := exists_of_atLevels he
    exact succTerm_value (hs.nat η) hb us
  · intro e h a z s n
    obtain ⟨η, x, hb, hx, he⟩ := nat h (by simp)
    obtain rfl := hS.natRec _ _ _ hb hx
    obtain ⟨us, rfl, hu⟩ := exists_of_atLevels he
    have hu0 : us 0 = .succ .zero := by simpa using hu.symm
    exact natRec_rep a z s (fun n => Nat.rec z s n) rfl (fun _ => rfl) (hs.nat η) hb us
      (by rw [hu0]; simpa using a.set_mem) n
  · intro e h
    obtain ⟨η, x, hb, hx, he⟩ := trConst_block hS hE (use h).1 (use h).2
      (fun d hd h' => (fixedRecord_of_declares hd h').2.2.2.1 rfl) falseBlock_map hS.falseBlock
    obtain rfl := hS.false _ _ _ hb hx
    obtain ⟨us, rfl, -⟩ := exists_of_atLevels he
    exact false_value (hs.false η) hb us
  · intro e h a x y
    obtain ⟨η, t, hb, hx, he⟩ := trConst_block hS hE (use h).1 (use h).2
      (fun d hd h' => (fixedRecord_of_declares hd h').1 rfl) Eq.block_map hS.eqBlock
    obtain rfl := hS.eq _ _ _ hb hx
    obtain ⟨us, rfl, hu⟩ := exists_of_atLevels he
    have hu0 : us 0 = .succ .zero := by simpa using hu.symm
    obtain rfl : us = fun _ => .succ .zero := funext fun i => by rw [Fin.eq_zero i, hu0]
    have hr := natRep_injective.{u}
    have ha : a.set natRep.{u} ∈ S_ ((Level.succ .zero : Level 0).eval ![]) := by simpa using a.set_mem
    rw [eqTerm_apps _ ha (Ty.rep_mem hr x) (Ty.rep_mem hr y),
      eq_value (hs.eq η) hb ha (Ty.rep_mem hr x) natRep, (Ty.rep_spec hr a).1.eq_iff]

end Soulgem
