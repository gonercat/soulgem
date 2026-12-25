module

public import Soulgem.Theory.Native.DutyNeat
public import Soulgem.Theory.Native.NativeOk

/-! The duties of a file as the items and rows of `nativeP`, and why an answer other than 0 proves them. -/

@[expose] public section

namespace Soulgem

open Metalean Tree R

variable {Φ : Table} {B : Blocks Φ} {S : Set Name} {Ts : List Tree} {O : Holes}

def cod (a : Tree) : Tree :=
  match a.headArgs.1 with
  | .const c _ =>
    if c = `Nat.ble ∨ c = `Nat.beq then .const `Bool []
    else if c = `List.utf8Encode ∨ c = `List.toByteArray.loop then bytes
    else if c = `List.flatMap ∨ c = `List.append ∨ c = `List.concat ∨ c = `String.utf8EncodeChar then listOf u8
    else nat
  | .proj S _ _ => if S = `String then bytes else .app (.const `Array [.zero]) u8
  | _ => nat

theorem cod_cases (a : Tree) : cod a = .const `Bool [] ∨ cod a = bytes ∨ cod a = listOf u8 ∨
    cod a = .app (.const `Array [.zero]) u8 ∨ cod a = nat := by
  unfold cod
  split
  · split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · split
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inr rfl)))
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))

theorem cod_neat (a : Tree) (Ts : List Tree) (d : Nat) : (cod a).neat Ts d = true := by
  rcases cod_cases a with h | h | h | h | h <;> rw [h] <;> rfl

def outTy : Tree → Tree
  | .const _ _ => .const `Bool []
  | _ => nat

def condOf (e : Tree × Tree) : RCond :=
  match e.1 with
  | .app (.app (.const c _) a) b => ⟨c, a, b, e.2⟩
  | _ => ⟨`Nat.ble, zero, zero, e.2⟩

def condItems (c : RCond) : List Item :=
  [⟨[c.op], some (pis 0 [nat, nat, nat] nat), fn3 c.a⟩, ⟨[c.op], some (pis 0 [nat, nat, nat] nat), fn3 c.b⟩,
   ⟨[c.op], some (outTy c.out), c.out⟩]

def proofItem (d : Duty) (i : Nat) : Item :=
  ⟨d.of, some (pis 0 (d.vars.take i) (.sort .zero)), lams 0 (d.vars.take i) (d.vars.getD i (.sort .zero))⟩

def sideItem (d : Duty) (t A : Tree) : Item := ⟨d.of, some (pis 0 d.vars A), lams 0 d.vars t⟩

def Duty.items (d : Duty) : List Item :=
  match d.claim with
  | .eq a b => [sideItem d a (cod a), sideItem d b (cod a)]
  | .row es a b => [sideItem d a (cod a), sideItem d b (cod a)] ++
      (List.range (d.vars.length - 3)).map (fun i => proofItem d (3 + i)) ++ es.flatMap fun e => condItems (condOf e)
  | .ty a A => [sideItem d a A]
  | .uses cs => cs.map fun c => ⟨d.of, none, .const c []⟩

def Duty.rows (d : Duty) : List SRow :=
  match d.claim with
  | .eq a b => [⟨[], lams 0 d.vars a, lams 0 d.vars b, 0⟩]
  | .row es a b => [⟨es.map condOf, lams 0 d.vars a, lams 0 d.vars b, d.vars.length⟩]
  | _ => []

def Duty.Tests (d : Duty) : Prop :=
  match d.claim with
  | .row es _ _ => 3 ≤ d.vars.length ∧ d.vars.length ≤ 6 ∧
      ∀ e ∈ es, ∃ (t : Test) (a b : Tree), Tidy 3 a ∧ Tidy 3 b ∧ e.1 = op₂ t.name a b ∧ e.2.atoms = ∅ ∧ e.2.Closed
  | _ => True

theorem Cmp.out_atoms (e : Cmp) : e.out.atoms = ∅ := by
  obtain ⟨o, a, b, v⟩ := e
  cases o <;> simp only [Cmp.out] <;> first | rfl | (cases (v == 1) <;> rfl)

theorem Cmp.out_closed (e : Cmp) : e.out.Closed := by
  obtain ⟨o, a, b, v⟩ := e
  cases o <;> simp only [Cmp.out] <;> first | exact fun _ h => h | (cases (v == 1) <;> exact fun _ h => h) | exact (num_tidy (N := 0) _).1

theorem plain_tidy {T : Nat → Tree} {G : Fn → Tree} {hs : List (RT × RT)} (hc : ∀ i, (T i).Closed) :
    ∀ {t : RT}, t.plain = true → t.wf hs = true → Tidy 3 (t.tree G T) := by
  intro t hp hw
  have h0 : t.fns = [] := by induction t <;> simp_all [RT.plain, RT.fns, RT.wf]
  exact tree_tidy le_rfl (fun _ _ _ => by omega) hc hw (by simp [h0]) (by simp [h0])

theorem Fn.rows_short (j : Fn) : ∀ r ∈ j.rows, r.hs.length ≤ 3 := by
  cases j
  case bitGo o => cases o <;> decide
  case bit o => cases o <;> decide
  all_goals decide

theorem charRows_plain : ∀ r ∈ charRows, ∀ e ∈ r.eqs, (e.a.plain = true ∧ e.b.plain = true) ∧
    e.a.wf [] = true ∧ e.b.wf [] = true := by decide

theorem duty_tests (hO : O.Ok) {once : Bool} : ∀ d ∈ duties O once, d.Tests := by
  intro d hd
  simp only [duties, List.mem_append] at hd
  rcases hd with (((((((((hd | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd)
  · simp only [baseDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hd
    simp only [rowDuties, List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨r, hr, rfl⟩
    · trivial
    · have hl : (r.types (term O)).length = 3 + r.hs.length := by simp [NRow.types]; omega
      have := j.rows_short r hr
      refine ⟨by simp only; omega, by simp only; omega, fun e' he' => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      obtain ⟨h1, h2⟩ := j.rows_plain r hr e he
      have hwf := (j.rows_wf r hr).2
      simp only [NRow.wf, Bool.and_eq_true, List.all_eq_true] at hwf
      have w {t} (ht : t = e.a ∨ t = e.b) : t.wf r.hs = true :=
        hwf.2 t (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simpa using ht⟩))
      have hc (i : Nat) : ((r.types (term O)).getD i (.sort .zero)).Closed := by
        rw [List.getD_eq_getElem?_getD]
        by_cases hi : i < (r.types (term O)).length
        · rw [List.getElem?_eq_getElem hi]; exact ((row_tidy hr fun _ _ k _ => term_tidy hO k).1 i hi).1
        · rw [List.getElem?_eq_none (by omega)]; exact fun _ h => h
      exact ⟨e.op, _, _, plain_tidy hc h1 (w (.inl rfl)), plain_tidy hc h2 (w (.inr rfl)), rfl, e.out_atoms, e.out_closed⟩
  · simp only [testDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [testDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [byteDuties, listDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl) | rfl | rfl | rfl | rfl <;> trivial
  · simp only [sizeDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> trivial
  · simp only [getDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> trivial
  · cases once
    · simp only [arrayDuties, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp only [arrayDuties, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; trivial
  · simp only [strDuties, listDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [charDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hd
    rcases hd with (rfl | rfl) | ⟨r, hr, rfl⟩
    · trivial
    · trivial
    · refine ⟨by simp, by simp, fun e' he' => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := charRows_plain r hr e he
      exact ⟨e.op, _, _, plain_tidy (T := fun _ => .sort .zero) (hs := []) (fun _ _ h => h) h1 h3, plain_tidy (T := fun _ => .sort .zero) (hs := []) (fun _ _ h => h) h2 h4, rfl, e.out_atoms, e.out_closed⟩

theorem Brings.sees {cs : List Name} (h : ∀ c ∈ cs, Brings B S ((Tree.const c []).consts Φ)) : Sees B S cs := by
  rintro w hw _ ⟨c, hc, rfl⟩
  exact h c hc w hw _ rfl

theorem isProof_at {w : World B} {as : List Tree} (hT : Tele Ts) (h : Args w Ts as) (hs : ∀ a ∈ as, w.Sat a) {i : Nat}
    (hi : i < as.length) (hp : w.HasType (lams 0 (Ts.take i) (Ts[i]'(h.length ▸ hi))) (pis 0 (Ts.take i) (.sort .zero)))
    (hf : w.Sat (lams 0 (Ts.take i) (Ts[i]'(h.length ▸ hi)))) : w.IsProof as[i] := by
  have hi' : i < Ts.length := h.length ▸ hi
  have n0 : ∀ x ∈ ([] : List Tree), x.Closed := by simp
  have hl : (as.take i).length = (Ts.take i).length := by simp [h.length]
  have cl : ∀ a ∈ as.take i, a.Closed := fun a ha => h.closed a (List.mem_of_mem_take ha)
  have same {t : Tree} {k : Nat} (hk : k ≤ i) (ht : t.Upto k) : t.sub (at_ (as.take i)) = t.sub (at_ as) :=
    sub_congr t fun x hx => by
      have := ht x hx
      simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_take, show x.1 < i by omega, ite_true]
  have shut0 {t : Tree} (ht : t.Closed) (ρ) : t.close ρ 0 = t := close_closed ρ t 0 fun j hj => absurd hj (ht j)
  have r := lams_red (w := w) (Ts.take i) Ts[i] [] hl n0 cl
  have cf := w.closed_of_tr hp.choose_spec.choose_spec.1
  have cT := w.closed_of_tr hp.choose_spec.choose_spec.2.1
  have ty := lams_type (w := w) (C := .sort .zero) (Ts.take i) (f := lams 0 (Ts.take i) Ts[i]) [] hl n0 cl
    (fun k hk => by
      have := hT k (by simp at hk; omega)
      simpa using this)
    (fun k hk => by
      have hk' : k < i := by simp at hk; omega
      have := h.typed k (by simp at hk; omega)
      simp only [List.nil_append, List.getElem_take]
      rw [same (Nat.le_of_lt hk') (hT k (by omega)).2]; exact this)
    (by rw [List.length_nil, shut0 cT]; exact hp)
  have li : (as.take i).length = i := by simp; omega
  simp only [List.nil_append, List.length_nil, shut0 cf] at r ty
  rw [abs_close Ts[i] 0 (by rw [li]; exact (hT i hi').2) fun j hj => absurd hj ((hT i hi').1 j), same le_rfl (hT i hi').2] at r
  obtain ⟨t, U, e1, e2, h1⟩ := ty
  obtain ⟨T, e3, h2⟩ := r.here (sat_apps hf fun a ha => hs a (List.mem_of_mem_take ha)) t U e1 h1
  obtain ⟨a, T', e4, e5, h3⟩ := h.typed i hi
  rw [e3] at e5; cases e5
  have : U = .sort .zero := (World.tr_sort e2)
  subst this
  exact ⟨a, T, e4, h2.right, h3⟩

theorem side_good {w : World B} {as : List Tree} {f C : Tree} (hT : Tele Ts) (h : Args w Ts as) (hs : ∀ a ∈ as, w.Sat a)
    (hf : w.HasType f (pis 0 Ts C)) (sf : w.Sat f) : w.Good (f.apps as) := by
  refine ⟨sat_apps sf hs, ?_⟩
  have cT := w.closed_of_tr hf.choose_spec.choose_spec.2.1
  obtain ⟨t, A, e, -, ht⟩ := lams_type (w := w) (C := C) Ts (f := f) [] h.length (by simp) h.closed (by simpa [Tele] using hT)
    (by simpa using h.typed)
    (by rw [List.length_nil, close_closed _ _ 0 fun j hj => absurd hj (cT j)]; exact hf)
  exact ⟨t, A, e, ht⟩

theorem condOf_at {ρ : Nat → Nat} {as : List Tree} {e : Tree × Tree} {t : Test} {a b : Tree} (ha : Tidy 3 a) (hb : Tidy 3 b)
    (he : e.1 = op₂ t.name a b) (hs : ∀ i < 3, ∀ A, at_ as (i, A) = at_ (nums [ρ 0, ρ 1, ρ 2]) (i, A))
    (h : Cv B ((e.1.sub (at_ as)).consts Φ) [] (e.1.sub (at_ as)) e.2) : (condOf e).At B ρ := by
  obtain ⟨e, o⟩ := e
  obtain rfl := he
  have eq {t : Tree} (ht : Tidy 3 t) : t.sub (at_ as) = t.sub (at_ (nums [ρ 0, ρ 1, ρ 2])) :=
    sub_congr t fun x hx => hs x.1 (ht.2 x hx) x.2
  simp only [Tree.sub, eq ha, eq hb] at h
  exact h

theorem Duty.found (d : Duty) (hn : d.Neat) (ht : d.Tests) (hi : ∀ i ∈ d.items, i.Holds B)
    (hr : ∀ ρ, ∀ r ∈ d.rows, r.At B ρ) : d.Found B := by
  obtain ⟨cs, Ts, claim⟩ := d
  cases claim with
  | uses ds => exact Brings.sees fun c hc => hi _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  | ty a A => exact (hi _ (.head _)).1
  | eq a b =>
    have h1 := hi (sideItem ⟨cs, Ts, .eq a b⟩ a (cod a)) (.head _)
    have h2 := hi (sideItem ⟨cs, Ts, .eq a b⟩ b (cod a)) (.tail _ (.head _))
    refine ⟨cod a, cod_neat .., h1.1, h2.1, fun w hw => ?_⟩
    have good {t A : Tree} (h : Shut B (Φ.homes cs) t A) : w.Good t :=
      ⟨h.sat hw, let ⟨x, X, e1, _, e2⟩ := h w hw; ⟨x, X, e1, e2⟩⟩
    exact hr (fun _ => 0) _ (.head _) (by simp) ⟨w, fun _ => none⟩ [] ⟨rfl, Nat.zero_le _, by simp⟩ (good h1.1) (good h2.1)
  | row es a b =>
    have h1 := hi (sideItem ⟨cs, Ts, .row es a b⟩ a (cod a)) (.head _)
    have h2 := hi (sideItem ⟨cs, Ts, .row es a b⟩ b (cod a)) (.tail _ (.head _))
    obtain ⟨t1, t2, t3⟩ := ht
    refine ⟨cod a, ?_, h1.1, h2.1, ?_⟩
    · obtain ⟨c1, c2⟩ := Tree.neat.ok (cod_neat a [] 0)
      exact ⟨c1, fun x hx => absurd (c2 x hx) (Nat.not_lt_zero _)⟩
    intro ρ f w hw as has ar hes
    refine hr ρ _ (.head _) (fun c hc => ?_) ⟨w, fun _ => none⟩ as ⟨ar.length, t2, fun j hj => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
      (side_good hn.1 ar (fun a h => (has a h).2) (h1.1 w hw) (h1.1.sat hw)) (side_good hn.1 ar (fun a h => (has a h).2) (h2.1 w hw) (h2.1.sat hw))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨t, x, y, hx, hy, e1, -⟩ := t3 e he
      refine condOf_at hx hy e1 (fun i hi A => ?_) (hes e he)
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
    · match j, h3 with
      | 0, _ | 1, _ | 2, _ => rfl
    · refine ⟨?_, (has _ (List.getElem_mem hj)).1⟩
      have hj' : j < Ts.length := ar.length ▸ hj
      have hp := hi (proofItem ⟨cs, Ts, .row es a b⟩ (3 + (j - 3))) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j - 3, List.mem_range.mpr (by simp only; omega), rfl⟩)))
      rw [show 3 + (j - 3) = j by omega] at hp
      have hp : Shut B (Φ.homes cs) (lams 0 (Ts.take j) (Ts.getD j (.sort .zero))) (pis 0 (Ts.take j) (.sort .zero)) := hp.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hp
      exact isProof_at hn.1 ar (fun a h => (has a h).2) hj (hp w hw) (hp.sat hw)

theorem test_nums {once : Bool} (hB : B.Laws) (hi : ∀ d ∈ duties O once, ∀ i ∈ d.items, i.Holds B) (t : Test) (k : Nat) :
    Shut B {Φ.home t.name} (Tree.num k) nat := by
  have uses {cs ds : List Name} (hd : (⟨cs, [], .uses ds⟩ : Duty) ∈ duties O once) : Duty.Holds B ⟨cs, [], .uses ds⟩ :=
    Brings.sees fun c hc => hi _ hd _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have base {d : Duty} (hd : d ∈ baseDuties) : d ∈ duties O once := by simp only [duties, List.mem_append]; tauto
  have ty {c : Name} {A : Tree} (hd : (⟨[c], [], .ty (.const c []) A⟩ : Duty) ∈ baseDuties) (hA : A.neat [] 0 = true) :
      Duty.Holds B ⟨[c], [], .ty (.const c []) A⟩ :=
    Duty.Found.holds (hi _ (base hd) _ (.head _)).1 fun _ => ⟨by simp [neatTele], rfl, hA⟩
  have hz : Typed B Tree.zero nat := typed_const (ds := [`Nat]) rfl (uses (base (by simp [baseDuties]))) (ty (by simp [baseDuties]) rfl)
    (by simp [Tree.consts])
  have hs : Typed B (.const `Nat.succ []) (.pi nat nat) := typed_const (ds := [`Nat]) (by simp [Tree.atoms])
    (uses (base (by simp [baseDuties]))) (ty (by simp [baseDuties]) rfl) (by simp [Tree.consts])
  have hd : ∃ ds, (⟨[t.name], [], .uses ds⟩ : Duty) ∈ duties O once ∧ `Nat.zero ∈ ds ∧ `Nat.succ ∈ ds := by
    cases t
    · exact ⟨_, by simp only [duties, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (.head _)))))))), .head _, .tail _ (.head _)⟩
    · exact ⟨_, by simp only [duties, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (.head _))))))), .head _, .tail _ (.head _)⟩
    · refine ⟨Fn.mod.needs, ?_, by simp [Fn.needs], by simp [Fn.needs]⟩
      simp only [duties, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨.mod, by decide, .head _⟩))))))))) 
  obtain ⟨ds, hd, d1, d2⟩ := hd
  have hu := uses hd
  have N : Nums B {Φ.home t.name} := ⟨hB.lawful, hz, hs, fun w hw => by
    have := hu w (by rw [show (⟨[t.name], [], .uses ds⟩ : Duty).of = [t.name] from rfl, homes_one]; exact hw)
    rintro c (rfl | rfl)
    · exact this _ ⟨_, d1, rfl⟩
    · exact this _ ⟨_, d2, rfl⟩⟩
  exact fun w hw => N.num k w ⟨hw, by simp⟩

theorem Duty.fine (d : Duty) (ht : d.Tests) (hi : ∀ i ∈ d.items, i.Holds B)
    (hN : ∀ (t : Test) k, Shut B {Φ.home t.name} (Tree.num k) nat) : ∀ r ∈ d.rows, r.Fine B := by
  obtain ⟨cs, Ts, claim⟩ := d
  intro r hr
  cases claim with
  | uses | ty => cases hr
  | eq a b =>
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨(hi _ (.head _)).2.1, (hi _ (.tail _ (.head _))).2.1, Nat.zero_le _, by simp⟩
  | row es a b =>
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨-, t2, t3⟩ := ht
    refine ⟨(hi _ (.head _)).2.1, (hi _ (.tail _ (.head _))).2.1, t2, fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨t, x, y, hx, hy, e1, e2, -⟩ := t3 e he
    have hh : ∀ i ∈ condItems (condOf e), i.Holds B := fun i h =>
      hi i (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, h⟩))
    obtain ⟨e, o⟩ := e
    obtain rfl := e1
    have h1 := hh _ (.head _)
    have h2 := hh _ (.tail _ (.head _))
    have h3 := hh _ (.tail _ (.tail _ (.head _)))
    simp only [Item.Holds, homes_one] at h1 h2 h3
    have hnat : nat.Closed ∧ nat.atoms = ∅ := ⟨fun _ h => h, rfl⟩
    exact ⟨hx, hy, ⟨nat, nat, _, hnat, hnat, h1.1, h2.1, h3.1⟩, hN t, e2, h1.2.1, h2.2.1, h3.2.1⟩

theorem abs_reads {N : Nat} : ∀ {t : Tree} {d j : Nat}, t.Upto N → (abs N d t).reads j → t.reads j ∨ j < d + N
  | .atom k A, d, j, h, hj => by
    have : k < N := h (k, A) (.inl rfl)
    have hj : d + (N - 1 - k) = j := hj
    exact .inr (by omega)
  | .bvar _, _, _, _, hj => .inl hj
  | .app f a, _, _, h, hj => hj.elim (fun hj => (abs_reads (fun x hx => h x (.inl hx)) hj).imp .inl id) fun hj => (abs_reads (fun x hx => h x (.inr hx)) hj).imp .inr id
  | .lam A b, _, _, h, hj | .pi A b, _, _, h, hj =>
    hj.elim (fun hj => (abs_reads (fun x hx => h x (.inl hx)) hj).imp .inl id) fun hj => (abs_reads (fun x hx => h x (.inr hx)) hj).imp .inr (by omega)
  | .letE A v b, _, _, h, hj => hj.elim (fun hj => (abs_reads (fun x hx => h x (.inl (.inl hx))) hj).imp .inl id) fun hj =>
      hj.elim (fun hj => (abs_reads (fun x hx => h x (.inl (.inr hx))) hj).imp (.inr ∘ .inl) id) fun hj =>
        (abs_reads (fun x hx => h x (.inr hx)) hj).imp (.inr ∘ .inr) (by omega)
  | .proj _ _ e, _, _, h, hj => abs_reads (t := e) h hj

theorem lams_reads : ∀ {Ts : List Tree} {N : Nat} {b : Tree}, (∀ i (hi : i < Ts.length), Tidy (N + i) Ts[i]) → Tidy (N + Ts.length) b →
    (∀ j, (lams N Ts b).reads j → j < N) ∧ ∀ j, (pis N Ts b).reads j → j < N
  | [], N, b, _, hb => by
    have : ∀ j, (abs N 0 b).reads j → j < N := fun j hj => (abs_reads (N := N) hb.2 hj).elim (fun h => absurd h (hb.1 j)) (by omega)
    exact ⟨this, this⟩
  | T :: Ts, N, b, hT, hb => by
    have h0 : ∀ j, (abs N 0 T).reads j → j < N := fun j hj => (abs_reads (hT 0 (Nat.succ_pos _)).2 hj).elim (fun h => absurd h ((hT 0 (Nat.succ_pos _)).1 j)) (by omega)
    have ih := lams_reads (Ts := Ts) (N := N + 1) (b := b) (fun i hi => by
      have := hT (i + 1) (Nat.succ_lt_succ hi)
      rwa [show N + (i + 1) = N + 1 + i by omega] at this) (by rwa [List.length_cons, show N + (Ts.length + 1) = N + 1 + Ts.length by omega] at hb)
    exact ⟨fun j hj => hj.elim (h0 j) fun hj => Nat.lt_of_succ_lt_succ (ih.1 _ hj), fun j hj => hj.elim (h0 j) fun hj => Nat.lt_of_succ_lt_succ (ih.2 _ hj)⟩

theorem lams_closed {Ts : List Tree} {b : Tree} (hT : Tele Ts) (hb : Tidy Ts.length b) : (lams 0 Ts b).Closed ∧ (pis 0 Ts b).Closed := by
  have := lams_reads (N := 0) (b := b) (fun i hi => by rw [Nat.zero_add]; exact hT i hi) (by rw [Nat.zero_add]; exact hb)
  exact ⟨fun j h => absurd (this.1 j h) (Nat.not_lt_zero j), fun j h => absurd (this.2 j h) (Nat.not_lt_zero j)⟩

theorem Duty.items_closed {d : Duty} (hn : d.Neat) (ht : d.Tests) : ∀ i ∈ d.items, i.term.Closed ∧ ∀ A, i.type = some A → A.Closed := by
  obtain ⟨cs, Ts, claim⟩ := d
  have side {t A : Tree} (hT : Tele Ts) (h1 : Tidy Ts.length t) (h2 : Tidy Ts.length A) :
      (sideItem ⟨cs, Ts, claim⟩ t A).term.Closed ∧ ∀ A', (sideItem ⟨cs, Ts, claim⟩ t A).type = some A' → A'.Closed :=
    ⟨(lams_closed hT h1).1, fun _ e => Option.some.inj e ▸ (lams_closed hT h2).2⟩
  have hc (a : Tree) : Tidy Ts.length (cod a) := .neat (cod_neat a [] 0) (Nat.zero_le _)
  cases claim with
  | uses ds =>
    intro i hi
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
    exact ⟨fun _ h => h, nofun⟩
  | ty a A =>
    obtain ⟨h1, h2, h3⟩ := hn
    rintro i (_ | ⟨_, ⟨⟩⟩)
    exact side (neatTele_tele h1) (.neat h2 (Nat.le_refl _)) (.neat h3 (Nat.le_refl _))
  | eq a b =>
    obtain ⟨h1, h2, h3⟩ := hn
    rintro i (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
    · exact side (neatTele_tele h1) (.neat h2 (Nat.le_refl _)) (hc a)
    · exact side (neatTele_tele h1) (.neat h3 (Nat.le_refl _)) (hc a)
  | row es a b =>
    obtain ⟨h1, h2, h3⟩ := hn
    obtain ⟨-, -, t3⟩ := ht
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · rcases hi with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
        · exact side h1 h2 (hc a)
        · exact side h1 h3 (hc a)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
        have hk : k < Ts.length - 3 := List.mem_range.mp hk
        have hk' : 3 + k < Ts.length := by omega
        have T : Tele (Ts.take (3 + k)) := fun i hi => by
          rw [List.getElem_take]; exact h1 i (show i < Ts.length by rw [List.length_take] at hi; omega)
        have l : (Ts.take (3 + k)).length = 3 + k := List.length_take_of_le (Nat.le_of_lt hk')
        refine ⟨(lams_closed T ?_).1, fun _ e => Option.some.inj e ▸ (lams_closed T .sort).2⟩
        rw [l, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; exact h1 _ hk'
    · obtain ⟨e, he, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨t, x, y, hx, hy, e1, -, e2⟩ := t3 e he
      obtain ⟨e, o⟩ := e
      obtain rfl := e1
      have T : Tele [nat, nat, nat] := fun i hi => match i, hi with | 0, _ | 1, _ | 2, _ => nat_tidy
      have n := (lams_closed T (b := nat) nat_tidy).2
      rcases hi with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
      · exact ⟨(lams_closed T hx).1, fun _ e => Option.some.inj e ▸ n⟩
      · exact ⟨(lams_closed T hy).1, fun _ e => Option.some.inj e ▸ n⟩
      · refine ⟨e2, fun _ e => Option.some.inj e ▸ ?_⟩
        show (outTy o).Closed
        unfold outTy; split <;> exact fun _ h => h

def allItems (O : Holes) (once : Bool) : List Item := (duties O once).flatMap Duty.items
def allRows (O : Holes) (once : Bool) : List SRow := (duties O once).flatMap Duty.rows

theorem allItems_closed (hO : O.Ok) {once : Bool} : ∀ i ∈ allItems O once, i.term.Closed ∧ ∀ A, i.type = some A → A.Closed := fun i hi => by
  obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp hi
  exact Duty.items_closed (duty_neat hO d hd) (duty_tests hO d hd) i hi

theorem allRows_fine (hO : O.Ok) {once : Bool} (hB : B.Laws) (hi : ∀ i ∈ allItems O once, i.Holds B) :
    ∀ r ∈ allRows O once, r.Fine B := by
  intro r hr
  obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp hr
  have hi : ∀ d ∈ duties O once, ∀ i ∈ d.items, i.Holds B := fun d hd i h => hi i (List.mem_flatMap.mpr ⟨d, hd, h⟩)
  exact d.fine (duty_tests hO d hd) (hi d hd) (test_nums hB hi) r hr

theorem certs_of_items (hO : O.Ok) {once : Bool} (hi : ∀ i ∈ allItems O once, i.Holds B)
    (hr : ∀ ρ, ∀ r ∈ allRows O once, r.At B ρ) : Certs B :=
  certs_of_found hO fun d hd => d.found (duty_neat hO d hd) (duty_tests hO d hd)
    (fun i h => hi i (List.mem_flatMap.mpr ⟨d, hd, h⟩)) (fun ρ r h => hr ρ r (List.mem_flatMap.mpr ⟨d, hd, h⟩))

end Soulgem
