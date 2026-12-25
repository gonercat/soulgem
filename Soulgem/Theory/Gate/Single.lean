module

public import Soulgem.Theory.Gate.Own
public import Soulgem.Statement.Claim

/-! In a file that passes the gate, every name belongs to one declaration. -/

@[expose] public section

namespace Soulgem

structure File.Single (f : File) : Prop where
  once : ∀ d ∈ f.decls, ∀ d' ∈ f.decls, ∀ n, n ∈ d.names → n ∈ d'.names → d = d'
  pure : ∀ d ∈ f.decls, d.isSafe = false → ∀ x ∈ d.infos, x.1 = false
  quot : f.quots ≠ [] → ∀ d ∈ f.decls, ∀ n ∈ d.names, n ∈ quotNames → ∃ c k, d = .quot c k

namespace Decl

theorem isSafe_iff (d : Decl) : d.isSafe = false → ∃ x ∈ d.infos, x.1 = false := by
  cases d with
  | «inductive» ts cs rs =>
    simp only [isSafe, Bool.not_eq_false', Bool.or_eq_true, List.any_eq_true, infos, List.mem_append,
      List.mem_map]
    rintro ((⟨t, h, h'⟩ | ⟨t, h, h'⟩) | ⟨t, h, h'⟩)
    · exact ⟨_, .inl (.inl ⟨t, h, rfl⟩), by simp [h']⟩
    · exact ⟨_, .inl (.inr ⟨t, h, rfl⟩), by simp [h']⟩
    · exact ⟨_, .inr ⟨t, h, rfl⟩, by simp [h']⟩
  | «def» c v h s all => cases s <;> simp [isSafe, infos]
  | _ => simp [isSafe, infos]

end Decl

namespace Passed

variable {Φ : Table} {f : File} (hP : Passed f Φ)
include hP

theorem decl_unique {d d' : Decl} (hd : d ∈ f.decls) (hd' : d' ∈ f.decls) {n : Name}
    (h : n ∈ d.consts.map (·.name)) (h' : n ∈ d'.consts.map (·.name)) : d = d' := by
  rw [← Decl.infos_consts] at h h'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h'
  exact f.decl_unique hP.twice hd hd' hx hy e.symm

theorem single : f.Single := by
  refine ⟨fun d hd d' hd' n h h' => hP.decl_unique hd hd' h h', fun d hd hs => ?_, fun hq d hd n hn hn' => ?_⟩
  · obtain ⟨x, hx, h⟩ := d.isSafe_iff hs
    exact (hP.whole d hd).2.resolve_left fun h' => by simp [h' x hx] at h
  · rw [Decl.names, ← Decl.infos_consts] at hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    have := hP.quotOnly hq x (List.mem_flatMap.mpr ⟨d, hd, hx⟩) hn'
    cases d with
    | quot c k => exact ⟨c, k, rfl⟩
    | «inductive» ts cs rs =>
      simp only [Decl.infos, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases this
    | _ => simp only [Decl.infos, List.mem_singleton] at hx; subst hx; cases this

end Passed

end Soulgem
