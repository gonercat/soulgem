module

public import Soulgem.Theory.Gate.Link
public import Soulgem.Statement.Claim
public import Soulgem.Checker.Report.Covered

/-! What the claim means by a typed file: `File.Derived`. -/

@[expose] public section

namespace Soulgem

/-- Flags `hasProjections`, `hasEta`, `isK`, `hasLargeElim` may be false where Lean allows true. -/
inductive Decl.Line (v : Version) : Decl → Name → RawDecl → Prop
  | axiom {c u} : Line v (.axiom c u) c.name (.axiom c.params c.type)
  | def {c x h s l} : Line v (.def c x h s l) c.name (.def c.params c.type x)
  | opaque {c x u l} : Line v (.opaque c x u l) c.name (.opaque c.params c.type)
  | thm {c x l} : Line v (.thm c x l) c.name (.thm c.params c.type)
  | quot {c k} : fixedQuot v (c, k) → Line v (.quot c k) `Quot .quot
  | block {ts cs rs b t} : (∀ t ∈ ts, t.flags.version = v) → b.Agrees →
      b.types.Perm ts → b.ctors.Perm cs → b.recs.Perm rs → b.types.head? = some t → Line v (.inductive ts cs rs) t.name (.block b)

def Decl.proof (c : Name) : Decl → Option Tree
  | .thm k x _ | .opaque k x false _ => if k.name = c then some x else none
  | _ => none

/-- `Φ` holds the safe declarations of the file and nothing else. No name is declared twice. -/
structure File.Holds (f : File) (Φ : Table) : Prop where
  version : f.version = some Φ.version
  once : (f.decls.flatMap Decl.names).Nodup
  all : ∀ d ∈ f.decls, d.isSafe → d.names ≠ [] → ∃ c r, d.Line Φ.version c r ∧ (c, r) ∈ Φ.lines
  only : ∀ c r, (c, r) ∈ Φ.lines → ∃ d ∈ f.decls, d.isSafe ∧ d.Line Φ.version c r

variable {Φ : Table} {f : File}

namespace Passed

variable (hP : Passed f Φ)

include hP

theorem proofs : (fun c => f.decls.findSome? (Decl.proof c)) = f.proof := by
  funext c
  have key {d : Decl} (hd : d ∈ f.decls) {x : Tree} (h : d.proof c = some x) : f.proof c = some x := by
    unfold Decl.proof at h
    split at h
    · split at h
      · next e => cases h; exact e ▸ (hP.plain (mem_infos hd (.head _))).2
      · cases h
    · split at h
      · next e => cases h; exact e ▸ (hP.plain (mem_infos hd (.head _))).2
      · cases h
    · cases h
  cases h : f.decls.findSome? (Decl.proof c) with
  | some x =>
    obtain ⟨d, hd, h⟩ := List.exists_of_findSome?_eq_some h
    exact (key hd h).symm
  | none =>
    cases h1 : f.proof c with
    | none => rfl
    | some x =>
      unfold File.proof at h1
      split at h1
      · next k r p hl =>
        subst h1
        obtain ⟨h2, rfl⟩ := hP.of_look hl
        obtain ⟨d, hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp h2)
        have h4 := List.findSome?_eq_none_iff.mp h d hd
        cases d <;> simp [Decl.infos] at h3
        · grind [Decl.proof, Info.const]
        grind [Decl.proof, Info.const]
      · cases h1

theorem version_eq {ts cs rs} (hd : .inductive ts cs rs ∈ f.decls) : ∀ t ∈ ts, t.flags.version = Φ.version := fun t ht =>
  hP.flags t (List.mem_filterMap.mpr ⟨(!t.isUnsafe, .type t), List.mem_flatMap.mpr ⟨_, hd, by simp [Decl.infos, ht]⟩, rfl⟩)

theorem block_version {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) : ∀ t ∈ b.types, t.flags.version = Φ.version := fun t ht =>
  hP.flags t (List.mem_filterMap.mpr ⟨_, File.mem_safe.mp ((hP.block h).2.1 t ht), rfl⟩)

theorem agrees {ts cs rs b t} (hd : .inductive ts cs rs ∈ f.decls) (h1 : (t.name, .block b) ∈ Φ.lines)
    (h2 : b.types.Perm ts) (h4 : b.recs.Perm rs) (h5 : b.types.head? = some t) : b.Agrees := by
  obtain ⟨t', _, _, H⟩ := hP.holding h1
  cases H.head.symm.trans h5
  have h6 := ((hP.whole _ hd).1 t (h2.mem_iff.mp (List.mem_of_head? h5))).2.2.2.2 (by rw [← H.names, List.head?_map, h5]; rfl)
  refine ⟨hP.filled _ _ h1, ?_⟩
  rw [H.names, RawBlock.nnested, h5, H.recs]
  refine filterMap_names fun c hc => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (h6 c hc)
  have := H.recs ▸ h4.mem_iff.mpr hr
  obtain ⟨c', h7, h8⟩ := List.mem_filterMap.mp this
  obtain rfl := (hP.of_look (Info.recursor?_eq.mp h8)).2
  exact ⟨r, h8, rfl⟩

theorem holds : f.Holds Φ where
  version := hP.version
  once := by
    have := hP.twice
    rw [File.infos, List.map_flatMap] at this
    rwa [show Decl.names = fun d => d.infos.map fun x => x.2.name from funext fun d => (d.infos_consts).symm]
  all d hd hs hn := by
    have plain {c : Const} {r : RawDecl} {p : Option Tree} {b : Bool} (h : (b, .plain c r p) ∈ d.infos) :
        (c.name, r) ∈ Φ.lines := by
      have h1 := Decl.infos_safe hs _ h
      simp only at h1; subst h1
      exact Φ.mem_of_decl (hP.plain (mem_infos hd h)).1
    cases d with
    | «axiom» => exact ⟨_, _, .axiom, plain (.head _)⟩
    | «def» => exact ⟨_, _, .def, plain (.head _)⟩
    | «opaque» => exact ⟨_, _, .opaque, plain (.head _)⟩
    | thm => exact ⟨_, _, .thm, plain (.head _)⟩
    | quot c k =>
      have hq : (c, k) ∈ f.quots := List.mem_filterMap.mpr ⟨_, mem_infos hd (.head _), rfl⟩
      exact ⟨_, _, .quot (hP.quot _ hq), hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem hq, rfl⟩)⟩
    | «inductive» ts cs rs =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (Decl.inductive ts cs rs).consts
        fun h => hn (by simp [Decl.names, h])
      obtain ⟨_, b, h1, h2, h3, h4, t, h5, rfl⟩ := hP.block_of hd hs hx
      exact ⟨_, _, .block (hP.version_eq hd) (hP.agrees hd h1 h2 h4 h5) h2 h3 h4 h5, h1⟩
  only c r h := by
    have hc : Φ.home c = c := Φ.home_of_mem h (hP.own_name h)
    by_cases hr : r = .quot
    · subst hr
      obtain ⟨rfl, hq⟩ := hP.quot_line h
      obtain ⟨⟨k, q⟩, hq⟩ := List.exists_mem_of_ne_nil _ hq
      obtain ⟨i, hi, h1⟩ := List.mem_filterMap.mp hq
      obtain ⟨d, hd, h2⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      cases i <;> cases h1
      cases d <;> simp [Decl.infos] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨_, hd, rfl, .quot (hP.quot _ hq)⟩
    · obtain ⟨d, hd, ⟨x, hx, rfl⟩, -⟩ := hP.line_decl h hr
      have hn := Decl.const_name hx
      have hs : d.isSafe = true :=
        (hP.home_decl (b := x.name) (hc.symm ▸ Table.mem_safe.mpr ⟨r, h⟩) hd hn).1
      have same {c' : Name} {r' : RawDecl} (h1 : d.Line Φ.version c' r') (h2 : (c', r') ∈ Φ.lines)
          (h3 : x.name ∈ r'.declares c') : d.Line Φ.version x.name r := by
        cases Table.eq_of_shared Φ.nodup h h2 (hP.own_name h) h3
        exact h1
      refine ⟨d, hd, hs, ?_⟩
      have plain {c : Const} {r' : RawDecl} {p : Option Tree} {b : Bool} (h : (b, .plain c r' p) ∈ d.infos) :
          (c.name, r') ∈ Φ.lines := by
        have h1 := Decl.infos_safe hs _ h
        simp only at h1; subst h1
        exact Φ.mem_of_decl (hP.plain (mem_infos hd h)).1
      cases d with
      | «inductive» ts cs rs =>
        obtain ⟨_, b, h1, h2, h3, h4, t, h5, rfl⟩ := hP.block_of hd hs hx
        refine same (.block (hP.version_eq hd) (hP.agrees hd h1 h2 h4 h5) h2 h3 h4 h5) h1 ?_
        simp only [Decl.consts, List.mem_append, List.mem_map] at hx
        simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
        rcases hx with (⟨t, hm, rfl⟩ | ⟨t, hm, rfl⟩) | ⟨t, hm, rfl⟩
        · exact .inl (.inl ⟨t, h2.mem_iff.mpr hm, rfl⟩)
        · exact .inl (.inr ⟨t, h3.mem_iff.mpr hm, rfl⟩)
        · simpa [RawBlock.names, or_assoc] using ((hP.block h1).2.2.2 t (h4.mem_iff.mpr hm)).2
      | quot c k =>
        have hq : (c, k) ∈ f.quots := List.mem_filterMap.mpr ⟨_, mem_infos hd (.head _), rfl⟩
        cases List.mem_singleton.mp hx
        refine same (.quot (hP.quot _ hq)) (hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem hq, rfl⟩)) ?_
        have := (hP.quot _ hq).1
        grind [quotType, RawDecl.declares, quotNames]
      | «axiom» =>
        cases List.mem_singleton.mp hx
        exact same .axiom (plain (.head _)) (by simp [RawDecl.declares])
      | «def» =>
        cases List.mem_singleton.mp hx
        exact same .def (plain (.head _)) (by simp [RawDecl.declares])
      | «opaque» =>
        cases List.mem_singleton.mp hx
        exact same .opaque (plain (.head _)) (by simp [RawDecl.declares])
      | thm =>
        cases List.mem_singleton.mp hx
        exact same .thm (plain (.head _)) (by simp [RawDecl.declares])

end Passed

end Soulgem
