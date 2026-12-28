module

public import Soulgem.Checker.Blocks.PutOwn
public import Soulgem.Theory.Blocks.NestScan

@[expose] public section

namespace Soulgem

variable {Ss ps : List Name} {np : Nat}

namespace Tree

theorem ownApp_names (S S' : Name) (d : Nat) : S' ∈ (ownApp S ps np d).names ↔ S' = S := by
  rw [ownApp, Tree.mem_names_apps]
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact h.elim
  · exact .inl

theorem put_names {G : Tree} {d : Nat} (hc : ∀ S ∈ Ss, S ∉ G.names) :
    (∃ S ∈ Ss, S ∈ (G.put (ownPut Ss ps np) d).names) ↔ ∃ o < Ss.length, G.reads (d + o) := by
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨o, h1, h2⟩ := ((names_part.put _ _).mp h).resolve_left (hc S hS)
    refine ⟨o, Nat.lt_of_not_le fun h3 => ?_, h1⟩
    rw [ownPut, ite_eq_right (Nat.not_lt.mpr h3)] at h2; exact h2
  · rintro ⟨o, ho, h⟩
    have h1 : Ss.length - 1 - o < Ss.length := by omega
    refine ⟨Ss[Ss.length - 1 - o], List.getElem_mem h1, (names_part.put _ _).mpr (.inr ⟨o, h, ?_⟩)⟩
    rw [ownPut, ite_eq_left ho, ownApp_names, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl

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
      simp only [names, Set.mem, h4, or_assoc]
    | _ => cases h

theorem fields_names {W : Nat → Tree} {r : Tree} : ∀ {Fs : List Tree} {d : Nat}, ∃ x u, ((Fs.foldr Tree.pi r).put W d).cut Fs.length = some (x, u) ∧
    ∀ S, S ∈ x.names ↔ ∃ (j : Nat) (A : Tree), Fs[j]? = some A ∧ S ∈ (A.put W (d + j)).names
  | [], d => ⟨_, _, rfl, fun S => ⟨fun h => h.elim, fun ⟨_, _, h, _⟩ => by simp at h⟩⟩
  | A :: Fs, d => by
    obtain ⟨x, u, h1, h2⟩ := fields_names (W := W) (r := r) (Fs := Fs) (d := d + 1)
    refine ⟨.pi (A.put W d) x, u, by simp [put, cut, h1], fun S => ?_⟩
    simp only [names, Set.mem, h2]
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
