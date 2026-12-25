module

public import Soulgem.Theory.Gate.GateFacts
public import Soulgem.Theory.Typing.Basics
public import Std.Data.String.ToNat

@[expose] public section

namespace Soulgem

def Decl.records (d : Decl) : List Info := d.infos.map (·.2)

def File.records (f : File) : List Info := f.infos.map (·.2)

structure BlocksOK (S : List Info) : Prop where
  types : ∀ t, .type t ∈ S →
    ∃ h, .type h ∈ S ∧ h.all.head? = some h.name ∧ t.all = h.all ∧ t.name ∈ h.all
  members : ∀ h, .type h ∈ S → h.all.head? = some h.name →
    h.all.Nodup ∧ ∀ n ∈ h.all, ∃ u, .type u ∈ S ∧ u.name = n ∧ u.all = h.all
  ctors : ∀ c, .ctor c ∈ S → ∃ t, .type t ∈ S ∧ c.name ∈ t.ctors
  listed : ∀ t, .type t ∈ S → t.ctors.Nodup ∧ ∀ n ∈ t.ctors,
    (∃ c, .ctor c ∈ S ∧ c.name = n) ∧ ∀ u, .type u ∈ S → n ∈ u.ctors → u = t
  recs : ∀ r, .recursor r ∈ S → ∃ t, .type t ∈ S ∧ (r.name = t.name.str "rec" ∨
    t.all.head? = some t.name ∧ ∃ i < t.nnested, r.name = t.name.str s!"rec_{i + 1}")

def RecsNamed (S : List Info) : Prop := ∀ h, .type h ∈ S → h.all.head? = some h.name →
  ∀ n ∈ recNames h.all h.nnested, ∃ r, .recursor r ∈ S ∧ r.name = n

def File.QuotOK (f : File) : Prop := f.quots ≠ [] → ∀ i ∈ f.safe, i.quot? = none → i.name ∉ quotNames

theorem mapM_total {α β : Type} {g : α → Option β} {l : List α} (h : ∀ a ∈ l, ∃ b, g a = some b) :
    ∃ r, l.mapM g = some r := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a (.head _)
    obtain ⟨r, hr⟩ := ih fun x hx => h x (.tail _ hx)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

theorem recName_ne (k : Nat) : "rec" ≠ s!"rec_{k + 1}" := by
  intro h
  have := congrArg String.length h
  simp [toString] at this
  omega

theorem recName_inj {i k : Nat} (h : s!"rec_{i + 1}" = s!"rec_{k + 1}") : i = k := by
  have h := String.toList_inj.mpr h
  simp only [toString, String.toList_append, List.append_cancel_left_eq] at h
  have := Nat.repr_injective (String.toList_injective h)
  omega

theorem recNames_nodup {l : List Name} (hl : l.Nodup) (k : Nat) : (recNames l k).Nodup := by
  refine List.nodup_append.mpr ⟨hl.map fun a b h => by injection h, ?_, ?_⟩
  · exact List.nodup_range.map fun a b h => by injection h with _ h; exact recName_inj h
  · rintro a ha b hb rfl
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, h⟩ := List.mem_map.mp hb
    injection h with _ h
    exact recName_ne i h.symm

theorem mem_recNames {l : List Name} {k : Nat} {n h : Name} (hh : l.head? = some h) :
    n ∈ recNames l k ↔ (∃ a ∈ l, n = a.str "rec") ∨ ∃ i < k, n = h.str s!"rec_{i + 1}" := by
  have : l.headD .anonymous = h := by cases l <;> simp_all
  simp only [recNames, this, List.mem_append, List.mem_map, List.mem_range, eq_comm]

section
variable {f : File} (ht : (f.infos.map (·.2.name)).Nodup) (hf : BlocksOK f.safe)
  (hg : RecsNamed f.safe) (hu : f.QuotOK)
include ht hf

theorem blockOf_ok {h : IndType} (h1 : .type h ∈ f.safe) (h2 : h.all.head? = some h.name) :
    ∃ b, blockOf f.look h = some b ∧ b.names = h.all ++ b.types.flatMap (·.ctors) ++
        recNames h.all h.nnested ∧ b.types.map (·.name) = h.all ∧
      (∀ u, .type u ∈ f.safe → u.name ∈ h.all → u ∈ b.types) ∧
      (∀ u ∈ b.types, .type u ∈ f.safe ∧ u.all = h.all) ∧
      b.ctors.map (·.name) = b.types.flatMap (·.ctors) ∧
      ∀ r, .recursor r ∈ f.safe → r.name ∈ recNames h.all h.nnested → r ∈ b.recs := by
  have ⟨m1, m2⟩ := hf.members h h1 h2
  have lt {u : IndType} (hu : .type u ∈ f.safe) : (f.look u.name).bind Info.type? = some u := by
    rw [show f.look u.name = _ from f.look_of_mem ht hu]; rfl
  have tl {n : Name} {u : IndType} (hu : (f.look n).bind Info.type? = some u) :
      .type u ∈ f.safe ∧ u.name = n := by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hu
    cases j <;> cases hk
    exact f.of_look ht hj
  obtain ⟨types, ht1⟩ := mapM_total (g := fun c => (f.look c).bind Info.type?) (l := h.all)
    fun n hn => by obtain ⟨u, hu, rfl, _⟩ := m2 n hn; exact ⟨u, lt hu⟩
  have ht2 := mapM_map (fun _ _ h => (tl h).2) ht1
  have ht3 : ∀ u ∈ types, .type u ∈ f.safe ∧ u.all = h.all := by
    intro u hu
    obtain ⟨n, hn, h3⟩ := (mapM_some ht1).2 u hu
    obtain ⟨u', hu', rfl, h4⟩ := m2 n hn
    rw [lt hu'] at h3; cases h3
    exact ⟨hu', h4⟩
  have ct {n : Name} {c : Ctor} (hc : (f.look n).bind Info.ctor? = some c) : c.name = n := by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hc
    cases j <;> cases hk
    exact (f.of_look ht hj).2
  obtain ⟨ctors, hc1⟩ := mapM_total (g := fun c => (f.look c).bind Info.ctor?)
    (l := types.flatMap (·.ctors)) fun n hn => by
      obtain ⟨u, hu, hn⟩ := List.mem_flatMap.mp hn
      obtain ⟨⟨c, hc, rfl⟩, _⟩ := (hf.listed u (ht3 u hu).1).2 n hn
      exact ⟨c, by rw [show f.look c.name = _ from f.look_of_mem ht hc]; rfl⟩
  have hc2 := mapM_map (fun _ _ h => ct h) hc1
  have hnn : (types.head?.map (·.nnested)).getD 0 = h.nnested := by
    cases types with
    | nil => rw [← ht2] at h2; cases h2
    | cons u ts =>
      rw [← ht2] at h2
      cases f.unique ht (ht3 u (.head _)).1 h1 (Option.some.inj h2)
      rfl
  refine ⟨⟨types, ctors, (recNames h.all h.nnested).filterMap fun c =>
    (f.look c).bind Info.recursor?⟩, ?_, ?_, ht2, ?_, ht3, hc2, ?_⟩
  · simp only [blockOf, ht1, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left ⟨m1, fun u hu => (ht3 u hu).2⟩, hc1]
    rfl
  · simp only [RawBlock.names, RawBlock.nnested, ht2, hc2, hnn]
  · intro u hu hn
    obtain ⟨u', hu', h3⟩ := (mapM_some ht1).1 _ hn
    rw [lt hu] at h3; cases h3
    exact hu'
  · intro r hr hn
    refine List.mem_filterMap.mpr ⟨_, hn, ?_⟩
    rw [show f.look r.name = _ from f.look_of_mem ht hr]; rfl

inductive Under (f : File) (n : Name) : Name → Prop
  | plain {c d p} : .plain c d p ∈ f.safe → c.name = n → Under f n n
  | type {t q} : .type t ∈ f.safe → t.name = n → t.all.head? = some q → Under f n q
  | ctor {c t q} : .ctor c ∈ f.safe → c.name = n → .type t ∈ f.safe → n ∈ t.ctors →
      t.all.head? = some q → Under f n q
  | main {t q r} : .type t ∈ f.safe → n = t.name.str "rec" → t.all.head? = some q →
      .recursor r ∈ f.safe → r.name = n → Under f n q
  | nested {t k r} : .type t ∈ f.safe → n = t.name.str s!"rec_{k + 1}" → .recursor r ∈ f.safe → r.name = n → Under f n t.name
  | quot : f.quots ≠ [] → n ∈ quotNames → Under f n `Quot

include hu in
theorem Under.unique {n q q' : Name} (h : Under f n q) (h' : Under f n q') : q = q' := by
  by_cases hi : ∃ i ∈ f.safe, i.name = n ∧ i.recursor? = none ∧ i.quot? = none
  · obtain ⟨i, h1, h2, h3, h4⟩ := hi
    have key {q : Name} (h : Under f n q) : (∃ c d p, i = .plain c d p ∧ q = n) ∨
        (∃ t, i = .type t ∧ t.all.head? = some q) ∨
        ∃ c t, i = .ctor c ∧ .type t ∈ f.safe ∧ n ∈ t.ctors ∧ t.all.head? = some q := by
      cases h with
      | plain a b => exact .inl ⟨_, _, _, f.unique ht h1 a (h2.trans b.symm), rfl⟩
      | type a b c => exact .inr (.inl ⟨_, f.unique ht h1 a (h2.trans b.symm), c⟩)
      | ctor a b c d e => exact .inr (.inr ⟨_, _, f.unique ht h1 a (h2.trans b.symm), c, d, e⟩)
      | main _ _ _ a b | nested _ _ a b => cases f.unique ht h1 a (h2.trans b.symm); cases h3
      | quot a b => exact absurd (h2 ▸ b) (hu a i h1 h4)
    rcases key h with ⟨c, d, p, rfl, rfl⟩ | ⟨t, rfl, a⟩ | ⟨c, t, rfl, a, b, e⟩ <;>
      rcases key h' with ⟨c', d', p', e', rfl⟩ | ⟨t', e', a'⟩ | ⟨c', t', e', a', b', e''⟩ <;> cases e'
    · rfl
    · exact Option.some.inj (a.symm.trans a')
    · obtain rfl := ((hf.listed t' a').2 n b').2 t a b
      exact Option.some.inj (e.symm.trans e'')
  · cases h with
    | plain a b | type a b | ctor a b => exact absurd ⟨_, a, b, rfl, rfl⟩ hi
    | main a b c d e =>
      cases h' with
      | plain a b | type a b | ctor a b => exact absurd ⟨_, a, b, rfl, rfl⟩ hi
      | main a' b' c' _ _ =>
        rw [b] at b'; injection b' with b' _
        cases f.unique ht a a' b'
        exact Option.some.inj (c.symm.trans c')
      | nested a' b' => rw [b] at b'; injection b' with _ b'; exact absurd b' (recName_ne _)
      | quot a' b' => exact absurd b' (e ▸ hu a' _ d rfl)
    | nested a b d e =>
      cases h' with
      | plain a b | type a b | ctor a b => exact absurd ⟨_, a, b, rfl, rfl⟩ hi
      | main a' b' => rw [b] at b'; injection b' with _ b'; exact absurd b'.symm (recName_ne _)
      | nested a' b' => rw [b] at b'; injection b'
      | quot a' b' => exact absurd b' (e ▸ hu a' _ d rfl)
    | quot a b =>
      cases h' with
      | plain a b | type a b | ctor a b => exact absurd ⟨_, a, b, rfl, rfl⟩ hi
      | main _ _ _ d e | nested _ _ d e => exact absurd b (e ▸ hu a _ d rfl)
      | quot => rfl

include hg in
theorem lines_ok {i : Info} (hi : i ∈ f.safe) : ∃ ls, i.lines f.look = some ls ∧
    (ls.map (·.1)).Sublist [i.name] ∧ ∀ x ∈ ls, x.1 = i.name ∧ i.quot? = none ∧ (x.2.declares x.1).Nodup ∧
      ∀ n ∈ x.2.declares x.1, Under f n x.1 := by
  cases i with
  | plain c d p =>
    refine ⟨_, rfl, .refl _, fun x hx => ?_⟩
    cases List.mem_singleton.mp hx
    obtain ⟨d', _, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
    have : d.declares c.name = [c.name] := by
      have := Decl.infos_statement h3
      cases d <;> first | rfl | cases this
    refine ⟨rfl, rfl, ?_⟩
    simp only [this]
    exact ⟨List.nodup_singleton _, fun n hn => by
      obtain rfl := List.mem_singleton.mp hn; exact .plain hi rfl⟩
  | type t =>
    by_cases hh : t.all.head? = some t.name
    · obtain ⟨b, h1, h2, h3, _, h5, h6, _⟩ := blockOf_ok ht hf hi hh
      refine ⟨[(t.name, .block b)], by simp [Info.lines, hh, h1], .refl _, fun x hx => ?_⟩
      cases List.mem_singleton.mp hx
      refine ⟨rfl, rfl, ?_⟩
      have m := hf.members t hi hh
      have tt {n : Name} (hn : n ∈ t.all) : ∃ u, .type u ∈ f.safe ∧ u.name = n ∧ u.all = t.all := m.2 n hn
      have cc {n : Name} (hn : n ∈ b.types.flatMap (·.ctors)) : ∃ u, .type u ∈ f.safe ∧ n ∈ u.ctors ∧
          u.all = t.all ∧ ∃ c, .ctor c ∈ f.safe ∧ c.name = n := by
        obtain ⟨u, hu, hn⟩ := List.mem_flatMap.mp hn
        exact ⟨u, (h5 u hu).1, hn, (h5 u hu).2, ((hf.listed u (h5 u hu).1).2 n hn).1⟩
      have rr {n : Name} (hn : n ∈ recNames t.all t.nnested) :
          ∃ u, .type u ∈ f.safe ∧ (n = u.name.str "rec" ∧ u.all = t.all ∨ ∃ k, n = u.name.str s!"rec_{k + 1}" ∧ u = t) := by
        rcases (mem_recNames hh).mp hn with ⟨a, ha, rfl⟩ | ⟨k, _, rfl⟩
        · obtain ⟨u, h1, rfl, h2⟩ := tt ha
          exact ⟨u, h1, .inl ⟨rfl, h2⟩⟩
        · exact ⟨t, hi, .inr ⟨k, rfl, rfl⟩⟩
      have notRec {i : Info} (hi : i ∈ f.safe) (hr : i.recursor? = none) : i.name ∉ recNames t.all t.nnested := by
        intro hn
        obtain ⟨r, h1, h⟩ := hg t ‹_› hh _ hn
        cases f.unique ht hi h1 h.symm
        cases hr
      show b.names.Nodup ∧ ∀ n ∈ b.names, Under f n t.name
      rw [h2]
      refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨m.1, ?_, ?_⟩, recNames_nodup m.1 _, ?_⟩, ?_⟩
      · refine List.nodup_flatMap.mpr ⟨fun u hu => (hf.listed u (h5 u hu).1).1, ?_⟩
        have hp : b.types.Pairwise fun u w => u.name ≠ w.name :=
          List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp (h3 ▸ m.1))
        refine hp.imp_of_mem fun {u w} hu hw hne n h7 h8 => hne ?_
        rw [((hf.listed w (h5 w hw).1).2 n h8).2 u (h5 u hu).1 h7]
      · rintro n hn _ hc rfl
        obtain ⟨u, a, rfl, _⟩ := tt hn
        obtain ⟨_, _, _, _, c, h7, h8⟩ := cc hc
        cases f.unique ht h7 a h8
      · rintro n hn _ hc rfl
        rcases List.mem_append.mp hn with hn | hn
        · obtain ⟨u, a, rfl, _⟩ := tt hn
          exact notRec a rfl hc
        · obtain ⟨_, _, _, _, c, h7, rfl⟩ := cc hn
          exact notRec h7 rfl hc
      · intro n hn
        rcases List.mem_append.mp hn with hn | hn
        · rcases List.mem_append.mp hn with hn | hn
          · obtain ⟨u, a, rfl, e⟩ := tt hn
            exact .type a rfl (e ▸ hh)
          · obtain ⟨u, a, a2, e, c, h7, h8⟩ := cc hn
            exact .ctor h7 h8 a a2 (e ▸ hh)
        · obtain ⟨r, d, e'⟩ := hg t hi hh _ hn
          obtain ⟨u, a, ⟨h7, e⟩ | ⟨k, h7, rfl⟩⟩ := rr hn
          · exact .main a h7 (e ▸ hh) d e'
          · exact .nested a h7 d e'
    · exact ⟨[], by simp [Info.lines, hh], List.nil_sublist _, fun _ h => nomatch h⟩
  | ctor | recursor | quot => exact ⟨[], rfl, List.nil_sublist _, fun _ h => nomatch h⟩

include hg hu in
theorem table_of_blocks {v : Version} (hv : f.version = some v) : ∃ Φ, f.IsTable Φ ∧ Φ.version = v := by
  obtain ⟨ls, h1⟩ := mapM_total (g := Info.lines f.look) (l := f.safe) fun i hi =>
    (lines_ok ht hf hg hi).imp fun _ h => h.1
  have keys : (ls.flatten.map (·.1)).Sublist (f.safe.map Info.name) := by
    have : ∀ (l : List Info) ls, (∀ i ∈ l, i ∈ f.safe) → l.mapM (Info.lines f.look) = some ls →
        (ls.flatten.map (·.1)).Sublist (l.map Info.name) := by
      intro l
      induction l with
      | nil => rintro _ _ h; cases h; exact .slnil
      | cons i l ih =>
        intro ls hl h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨a, h1, r, h2, rfl⟩ := h
        obtain ⟨a', h3, h4, _⟩ := lines_ok ht hf hg (hl i (.head _))
        rw [h1] at h3; cases h3
        simpa using h4.append (ih r (fun j hj => hl j (.tail _ hj)) h2)
    exact this _ _ (fun _ h => h) h1
  let Q : List (Name × RawDecl) := if f.quots.isEmpty then [] else [(`Quot, .quot)]
  have hQ {x} (hx : x ∈ Q) : f.quots ≠ [] ∧ x = (`Quot, .quot) := by
    simp only [Q] at hx; split at hx <;> simp_all
  have old {x} (hx : x ∈ ls.flatten) : ∃ i ∈ f.safe, x.1 = i.name ∧ i.quot? = none ∧
      (x.2.declares x.1).Nodup ∧ ∀ n ∈ x.2.declares x.1, Under f n x.1 := by
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨i, hi, h2⟩ := (mapM_some h1).2 l hl
    obtain ⟨l', h3, _, h4⟩ := lines_ok ht hf hg hi
    rw [h2] at h3; cases h3
    exact ⟨i, hi, h4 x hx⟩
  have under {x} (hx : x ∈ ls.flatten ++ Q) : (x.2.declares x.1).Nodup ∧
      ∀ n ∈ x.2.declares x.1, Under f n x.1 := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, _, _, h⟩ := old hx; exact h
    · obtain ⟨h2, rfl⟩ := hQ hx
      exact ⟨by simp [RawDecl.declares, quotNames], fun n hn => .quot h2 hn⟩
  have hk : ((ls.flatten ++ Q).map (·.1)).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨keys.nodup ((safe_sublist f.infos).nodup ht), ?_, ?_⟩
    · simp only [Q]; split <;> simp
    · rintro a ha _ hb rfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨x, hx, h3⟩ := List.mem_map.mp ha
      obtain ⟨h4, rfl⟩ := hQ hy
      obtain ⟨i, hi, h5, h6, _⟩ := old hx
      exact hu h4 i hi h6 (by rw [← h5, h3]; simp [quotNames])
  have nodup : ((ls.flatten ++ Q).flatMap fun x => x.2.declares x.1).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun x hx => (under hx).1, ?_⟩
    refine (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hk)).imp_of_mem
      fun {x y} hx hy hne n h2 h3 => hne ?_
    exact ((under hx).2 n h2).unique ht hf hu ((under hy).2 n h3)
  have hl : f.lines = some (ls.flatten ++ Q) := by
    show (f.safe.mapM (Info.lines f.look) >>= fun ls => some (ls.flatten ++ Q)) = _
    rw [h1]; rfl
  refine ⟨⟨v, _, nodup⟩, ⟨hv, ht, hl, fun i hi => ?_⟩, rfl⟩
  have ⟨hi, hb⟩ := List.mem_filter.mp hi
  have inside {t : IndType} (h2 : .type t ∈ f.safe) {n : Name}
      (h : ∀ h b, .type h ∈ f.safe → h.all.head? = some h.name → t.all = h.all → t.name ∈ h.all →
        blockOf f.look h = some b → n ∈ b.members.map (·.name)) :
      n ∈ blockNames (ls.flatten ++ Q) := by
    obtain ⟨h', a1, a2, a3, a4⟩ := hf.types t h2
    obtain ⟨b, a5, _⟩ := blockOf_ok ht hf a1 a2
    refine List.mem_flatMap.mpr ⟨(h'.name, .block b), List.mem_append_left _ ?_, h h' b a1 a2 a3 a4 a5⟩
    obtain ⟨l, h3, h4⟩ := (mapM_some h1).1 _ a1
    simp only [Info.lines, a2, ite_true, a5, Option.map_some, Option.some.injEq] at h4
    exact List.mem_flatten.mpr ⟨l, h3, h4 ▸ .head _⟩
  have mem {b : RawBlock} {n : Name} (h : n ∈ b.types.map (·.name) ∨ n ∈ b.ctors.map (·.name) ∨
      n ∈ b.recs.map (·.name)) : n ∈ b.members.map (·.name) := by
    simpa [RawBlock.members, or_assoc] using h
  cases i with
  | plain | quot => cases hb
  | type t =>
    refine inside hi fun h b a1 a2 a3 a4 a5 => mem (.inl ?_)
    obtain ⟨b', h2, _, h3, _⟩ := blockOf_ok ht hf a1 a2
    rw [a5] at h2; cases h2
    exact h3 ▸ a4
  | ctor c =>
    obtain ⟨t, h2, h3⟩ := hf.ctors c hi
    refine inside h2 fun h b a1 a2 a3 a4 a5 => mem (.inr (.inl ?_))
    obtain ⟨b', h4, _, _, h5, _, h6, _⟩ := blockOf_ok ht hf a1 a2
    rw [a5] at h4; cases h4
    exact h6 ▸ List.mem_flatMap.mpr ⟨t, h5 t h2 a4, h3⟩
  | recursor r =>
    obtain ⟨t, h2, h3⟩ := hf.recs r hi
    refine inside h2 fun h b a1 a2 a3 a4 a5 => mem (.inr (.inr ?_))
    obtain ⟨b', h4, _, _, _, _, _, h6⟩ := blockOf_ok ht hf a1 a2
    rw [a5] at h4; cases h4
    refine List.mem_map.mpr ⟨r, h6 r hi ((mem_recNames a2).mpr ?_), rfl⟩
    refine h3.imp (fun h3 => ⟨_, a4, h3⟩) fun ⟨h4, i, h5, h7⟩ => ⟨i, ?_⟩
    rw [a3, a2] at h4
    cases f.unique ht a1 h2 (Option.some.inj h4)
    exact ⟨h5, h7⟩

end

end Soulgem
