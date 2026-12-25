module

public import Soulgem.Checker.Blocks.PutOwn

@[expose] public section

namespace Soulgem

open Metalean

variable {Ss ps : List Name} {np : Nat}

namespace Tree

theorem names_apps {S : Name} (as : List Tree) : ∀ f : Tree, S ∈ (f.apps as).names ↔ S ∈ f.names ∨ ∃ a ∈ as, S ∈ a.names := by
  induction as with
  | nil => intro f; simp [apps]
  | cons a as ih =>
    intro f
    refine (ih (.app f a)).trans ?_
    simp [names, or_assoc]

theorem ownApp_names (S S' : Name) (d : Nat) : S' ∈ (ownApp S ps np d).names ↔ S' = S := by
  rw [ownApp, names_apps]
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact h.elim
  · exact .inl

theorem put_names : ∀ {G : Tree} {d : Nat}, (∀ S ∈ Ss, S ∉ G.names) →
    ((∃ S ∈ Ss, S ∈ (G.put (ownPut Ss ps np) d).names) ↔ ∃ o < Ss.length, G.reads (d + o)) := by
  have two {X Y : Name → Prop} {P Q : Nat → Prop} (h : (∃ S ∈ Ss, X S) ↔ ∃ o < Ss.length, P o) (h' : (∃ S ∈ Ss, Y S) ↔ ∃ o < Ss.length, Q o) :
      (∃ S ∈ Ss, X S ∨ Y S) ↔ ∃ o < Ss.length, P o ∨ Q o := by
    constructor
    · rintro ⟨S, hS, h1 | h1⟩
      · obtain ⟨o, ho, h2⟩ := h.mp ⟨S, hS, h1⟩; exact ⟨o, ho, .inl h2⟩
      · obtain ⟨o, ho, h2⟩ := h'.mp ⟨S, hS, h1⟩; exact ⟨o, ho, .inr h2⟩
    · rintro ⟨o, ho, h1 | h1⟩
      · obtain ⟨S, hS, h2⟩ := h.mpr ⟨o, ho, h1⟩; exact ⟨S, hS, .inl h2⟩
      · obtain ⟨S, hS, h2⟩ := h'.mpr ⟨o, ho, h1⟩; exact ⟨S, hS, .inr h2⟩
  have up {b : Tree} {d : Nat} {P : Prop} (h : P ↔ ∃ o < Ss.length, b.reads (d + 1 + o)) : P ↔ ∃ o < Ss.length, b.reads (d + o + 1) := by
    simpa only [Nat.add_right_comm] using h
  intro G
  induction G with
  | bvar i =>
    intro d _
    simp only [put]
    split
    · exact ⟨fun ⟨_, _, h⟩ => h.elim, fun ⟨o, _, h⟩ => by cases (show i = d + o from h); omega⟩
    next hi =>
    unfold ownPut
    split
    next hj =>
      rw [ownApp_lift]
      refine ⟨fun _ => ⟨i - d, hj, show i = d + (i - d) by omega⟩, fun _ => ⟨_, ?_, (ownApp_names _ _ _).mpr rfl⟩⟩
      have h1 : Ss.length - 1 - (i - d) < Ss.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      exact List.getElem_mem h1
    next hj =>
      refine ⟨fun ⟨_, _, h⟩ => ?_, fun ⟨o, ho, h⟩ => by cases (show i = d + o from h); omega⟩
      simp [lift, names] at h
  | atom k A => exact fun hc => ⟨fun ⟨S, hS, h⟩ => absurd h (hc S hS), fun ⟨_, _, h⟩ => h.elim⟩
  | sort | lit => exact fun _ => ⟨fun ⟨_, _, h⟩ => h.elim, fun ⟨_, _, h⟩ => h.elim⟩
  | const c ls => exact fun hc => ⟨fun ⟨S, hS, h⟩ => absurd h (hc S hS), fun ⟨_, _, h⟩ => h.elim⟩
  | app f a hf ha => exact fun hc => two (hf fun S hS h => hc S hS (.inl h)) (ha fun S hS h => hc S hS (.inr h))
  | lam A b hA hb => exact fun hc => two (hA fun S hS h => hc S hS (.inl h)) (up (hb fun S hS h => hc S hS (.inr h)))
  | pi A b hA hb => exact fun hc => two (hA fun S hS h => hc S hS (.inl h)) (up (hb fun S hS h => hc S hS (.inr h)))
  | letE A v b hA hv hb =>
    intro d hc
    have := two (hA (d := d) fun S hS h => hc S hS (.inl (.inl h))) (two (hv (d := d) fun S hS h => hc S hS (.inl (.inr h))) (up (hb (d := d + 1) fun S hS h => hc S hS (.inr h))))
    refine Iff.trans ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, or_assoc.mp h⟩, fun ⟨S, hS, h⟩ => ⟨S, hS, or_assoc.mpr h⟩⟩ this
  | proj S i e he =>
    intro d hc
    refine Iff.trans ⟨fun ⟨S', hS, h⟩ => ⟨S', hS, h.resolve_left fun h => hc S' hS (.inl h)⟩, fun ⟨S', hS, h⟩ => ⟨S', hS, .inr h⟩⟩
      (he fun S hS h => hc S hS (.inr h))

theorem cut_names {b : Nat} {u g r : Tree} (h' : u.cut b = some (g, r)) : ∀ {a : Nat} {t d : Tree}, t.cut a = some (d, u) →
    ∃ x, t.cut (a + b) = some (x, r) ∧ ∀ S, S ∈ x.names ↔ S ∈ d.names ∨ S ∈ g.names
  | 0, _, _, h => by
    cases h
    exact ⟨g, by rwa [Nat.zero_add], fun S => ⟨.inr, fun h => h.resolve_left id⟩⟩
  | a + 1, t, _, h => by
    cases t with
    | pi A c =>
      obtain ⟨⟨d, u'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨x, h3, h4⟩ := cut_names h' h1
      refine ⟨.pi A x, by rw [Nat.add_right_comm]; simp [cut, h3], fun S => ?_⟩
      simp only [names, Set.mem_union, h4, or_assoc]
    | _ => cases h

theorem fields_names {W : Nat → Tree} {r : Tree} : ∀ {Fs : List Tree} {d : Nat}, ∃ x u, ((Fs.foldr Tree.pi r).put W d).cut Fs.length = some (x, u) ∧
    ∀ S, S ∈ x.names ↔ ∃ (j : Nat) (A : Tree), Fs[j]? = some A ∧ S ∈ (A.put W (d + j)).names
  | [], d => ⟨_, _, rfl, fun S => ⟨fun h => h.elim, fun ⟨_, _, h, _⟩ => by simp at h⟩⟩
  | A :: Fs, d => by
    obtain ⟨x, u, h1, h2⟩ := fields_names (W := W) (r := r) (Fs := Fs) (d := d + 1)
    refine ⟨.pi (A.put W d) x, u, by simp [put, cut, h1], fun S => ?_⟩
    simp only [names, Set.mem_union, h2]
    constructor
    · rintro (h | ⟨j, B, h3, h4⟩)
      · exact ⟨0, A, rfl, h⟩
      · exact ⟨j + 1, B, h3, by rwa [show d + (j + 1) = d + 1 + j by omega]⟩
    · rintro ⟨_ | j, B, h3, h4⟩
      · cases h3; exact .inl h4
      · exact .inr ⟨j, B, h3, by rwa [show d + (j + 1) = d + 1 + j by omega] at h4⟩

end Tree

theorem ctor_names {t d r : Tree} {Fs : List Tree} (h : t.cut np = some (d, (Fs.foldr Tree.pi r).put (ownPut Ss ps np) 0)) (hd : ∀ S ∈ Ss, S ∉ d.names)
    (hF : ∀ A ∈ Fs, ∀ S ∈ Ss, S ∉ A.names) : (∃ x, t.cut (np + Fs.length) = some x ∧ ∃ S ∈ Ss, S ∈ x.1.names) ↔
      ∃ (j : Nat) (A : Tree), Fs[j]? = some A ∧ ∃ o < Ss.length, A.reads (j + o) := by
  obtain ⟨g, u, h1, h2⟩ := Tree.fields_names (W := ownPut Ss ps np) (r := r) (Fs := Fs) (d := 0)
  obtain ⟨x, h3, h4⟩ := Tree.cut_names h1 h
  have key : (∃ S ∈ Ss, S ∈ x.names) ↔ ∃ (j : Nat) (A : Tree), Fs[j]? = some A ∧ ∃ o < Ss.length, A.reads (j + o) := by
    constructor
    · rintro ⟨S, hS, h5⟩
      obtain ⟨j, A, h6, h7⟩ := (h2 S).mp (((h4 S).mp h5).resolve_left (hd S hS))
      rw [Nat.zero_add] at h7
      exact ⟨j, A, h6, (Tree.put_names (hF A (List.mem_of_getElem? h6))).mp ⟨S, hS, h7⟩⟩
    · rintro ⟨j, A, h6, h7⟩
      obtain ⟨S, hS, h8⟩ := (Tree.put_names (ps := ps) (np := np) (hF A (List.mem_of_getElem? h6))).mpr h7
      exact ⟨S, hS, (h4 S).mpr (.inr ((h2 S).mpr ⟨j, A, h6, by rwa [Nat.zero_add]⟩))⟩
  rw [← key, h3]
  exact ⟨fun ⟨_, e, h5⟩ => by cases e; exact h5, fun h5 => ⟨_, rfl, h5⟩⟩

end Soulgem
