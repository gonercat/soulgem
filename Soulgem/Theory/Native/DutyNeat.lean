module

public import Soulgem.Theory.Native.FillDuties
public import Soulgem.Theory.Native.DutySound
import all Init.Prelude

/-! What the terms of the duties look like, by one test of the duties with markers. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {N M : Nat} {O : Holes}

def Tidy (N : Nat) (t : Tree) : Prop := t.Closed ∧ t.Upto N

theorem Tidy.mono {t : Tree} (h : Tidy N t) (hN : N ≤ M) : Tidy M t :=
  ⟨h.1, fun x hx => Nat.lt_of_lt_of_le (h.2 x hx) hN⟩

theorem Tidy.sort {l} : Tidy N (.sort l) := ⟨fun _ h => h, fun _ h => h.elim⟩

theorem Tidy.neat {Ts : List Tree} {t : Tree} (h : t.neat Ts 0 = true) (hN : Ts.length ≤ N) : Tidy N t :=
  Tidy.mono (Tree.neat.ok h) hN

theorem nat_tidy : Tidy N nat := ⟨fun _ h => h, fun _ h => h.elim⟩

theorem Tree.neat_closed {Ts : List Tree} {t : Tree} {d : Nat} (h : t.atoms = ∅) (hr : ∀ j, t.reads j → j < d) : t.neat Ts d = true := by
  induction t generalizing d with
  | atom k A => simp [atoms] at h
  | bvar i => exact decide_eq_true (hr i rfl)
  | sort | const | lit => rfl
  | app f a hf ha =>
    simp only [atoms, Set.union_empty_iff] at h
    simp only [neat, hf h.1 fun j hj => hr j (.inl hj), ha h.2 fun j hj => hr j (.inr hj), Bool.and_self]
  | lam A b hA hb | pi A b hA hb =>
    simp only [atoms, Set.union_empty_iff] at h
    have hb := hb (d := d + 1) h.2 fun j hj => match j, hj with
      | 0, _ => Nat.succ_pos d
      | j + 1, hj => Nat.succ_lt_succ (hr j (.inr hj))
    simp only [neat, hA h.1 fun j hj => hr j (.inl hj), hb, Bool.and_self]
  | letE A v b hA hv hb =>
    simp only [atoms, Set.union_empty_iff] at h
    have hb := hb (d := d + 1) h.2 fun j hj => match j, hj with
      | 0, _ => Nat.succ_pos d
      | j + 1, hj => Nat.succ_lt_succ (hr j (.inr (.inr hj)))
    simp only [neat, hA h.1.1 fun j hj => hr j (.inl hj), hv h.1.2 fun j hj => hr j (.inr (.inl hj)), hb, Bool.and_self]
  | proj _ _ e he => exact he h hr

/-! ### Terms that are filled in -/

variable {σ : Nat → Tree}

theorem Tree.neat_fill (hσ : ∀ i, (σ i).atoms = ∅ ∧ (σ i).Closed) {Ts : List Tree} {t : Tree} : ∀ {d : Nat}, t.neat Ts d = true →
    (t.fillIn σ).neat (Ts.map (Tree.fillIn σ)) d = true := by
  induction t with
  | atom k A ih =>
    intro d h
    simp only [neat, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [fillIn, neat, List.getElem?_map, h.1, Option.map_some, decide_true, ih h.2, Bool.and_self]
  | sort l => intro d _; simp only [fillIn]; split <;> [exact neat_closed (hσ _).1 fun j h => absurd h ((hσ _).2 j); rfl]
  | bvar | const | lit => exact fun h => h
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro d h
    simp only [neat, Bool.and_eq_true] at h
    simp only [fillIn, neat, h1 h.1, h2 h.2, Bool.and_self]
  | letE _ _ _ h1 h2 h3 =>
    intro d h
    simp only [neat, Bool.and_eq_true] at h
    simp only [fillIn, neat, h1 h.1.1, h2 h.1.2, h3 h.2, Bool.and_self]
  | proj _ _ _ h1 => exact fun h => h1 h

theorem neatTele_fill (hσ : ∀ i, (σ i).atoms = ∅ ∧ (σ i).Closed) {Ts : List Tree} (h : neatTele Ts = true) : neatTele (Ts.map (Tree.fillIn σ)) = true :=
  List.all_eq_true.mpr fun i hi => by
    have hi := List.mem_range.mp hi
    rw [List.length_map] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, ← List.map_take]
    exact Tree.neat_fill hσ (neatTele_at h i hi)

/-- The head is not a sort, so it stays when markers are filled in. -/
def Tree.sure (t : Tree) : Bool := match t.headArgs.1 with
  | .sort _ => false
  | _ => true

/-- A call of a test on terms over three numbers, and its value. -/
def callOk (e : Tree × Tree) : Bool := match e.1 with
  | .app (.app (.const c []) a) b => [Test.ble, .beq, .mod].any (fun t => decide (t.name = c)) && a.neat [nat, nat, nat] 0 && b.neat [nat, nat, nat] 0 &&
      e.2.neat [] 0 && e.2.sure
  | _ => false

def Duty.good (d : Duty) : Bool := match d.claim with
  | .uses _ => true
  | .ty a b => neatTele d.vars && a.neat d.vars 0 && b.neat d.vars 0
  | .eq a b => neatTele d.vars && a.neat d.vars 0 && b.neat d.vars 0 && a.sure
  | .row es a b => neatTele d.vars && a.neat d.vars 0 && b.neat d.vars 0 && a.sure && Nat.ble 3 d.vars.length && Nat.ble d.vars.length 6 && es.all callOk

theorem duties_good : ∀ once, (duties markers once).all Duty.good = true := by decide +kernel

theorem callOk.ok {e : Tree × Tree} (h : callOk e = true) : ∃ (t : Test) (a b : Tree), e.1 = op₂ t.name a b ∧ a.neat [nat, nat, nat] 0 = true ∧
    b.neat [nat, nat, nat] 0 = true ∧ e.2.neat [] 0 = true ∧ e.2.sure = true := by
  obtain ⟨e, o⟩ := e
  unfold callOk at h
  split at h
  · next c a b he =>
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨t, -, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨t, a, b, he, h1, h2, h3, h4⟩
  · cases h

/-- The holes that the duties use. -/
def Holes.cut (O : Holes) : Holes := fun i => if i < 9 then O i else .sort .zero

theorem Holes.Ok.cut (hO : O.Ok) (i : Nat) : (O.cut i).atoms = ∅ ∧ (O.cut i).Closed := by
  unfold Holes.cut
  split
  · next h => exact hO i h
  · exact ⟨rfl, fun _ h => h⟩

theorem duties_cut (O : Holes) (once : Bool) : duties O.cut once = duties O once := by
  have h : term O.cut = term O := funext fun j => by
    cases j with
    | bitGo o => cases o <;> rfl
    | _ => rfl
  simp only [duties, rowDuties, orderDuties, charDuties, CharRow.equs, numTree, h]
  rfl

theorem duty_from (hO : O.Ok) {once : Bool} {d : Duty} (hd : d ∈ duties O once) : ∃ d₀ : Duty, d₀.good = true ∧ d₀.fill O.cut = d := by
  rw [← duties_cut, ← duties_fill fun i => (hO.cut i).1] at hd
  obtain ⟨d₀, h, e⟩ := List.mem_map.mp hd
  exact ⟨d₀, List.all_eq_true.mp (duties_good once) d₀ h, e⟩

theorem duty_neat (hO : O.Ok) {once : Bool} : ∀ d ∈ duties O once, d.Neat := fun d hd => by
  obtain ⟨⟨of, vars, claim⟩, h, rfl⟩ := duty_from hO hd
  cases claim with
  | uses => trivial
  | _ =>
    simp only [Duty.good, Bool.and_eq_true] at h
    first
    | exact ⟨neatTele_fill hO.cut h.1.1, Tree.neat_fill hO.cut h.1.2, Tree.neat_fill hO.cut h.2⟩
    | exact ⟨neatTele_fill hO.cut h.1.1.1, Tree.neat_fill hO.cut h.1.1.2, Tree.neat_fill hO.cut h.1.2⟩
    | exact ⟨neatTele_fill hO.cut h.1.1.1.1.1.1, Tree.neat_fill hO.cut h.1.1.1.1.1.2, Tree.neat_fill hO.cut h.1.1.1.1.2⟩

theorem certs_of_found (hB : B.Facts) (hO : O.Ok) {once : Bool} {K : List Name → Prop} (H : ∀ d ∈ duties O once, K d.of → d.Found B) : Certs B K :=
  ⟨O, once, hO, fun d hd h => (H d hd h).holds hB fun _ => duty_neat hO d hd⟩

end Soulgem
