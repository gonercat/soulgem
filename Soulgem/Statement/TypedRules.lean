module

public import Soulgem.Statement.RulesIff
public import Soulgem.Statement.TypedDef

@[expose] public section

namespace Soulgem.Short

open Metalean

def Typed (f : File) : Prop := TypedOver @Defeq f

variable {ζ : Sigs} {E : Env ζ}

theorem rules_eq (hE : EnvWF E) {ℓ : Nat} : (@Defeq ζ E ℓ : TypingRel ζ ℓ) = @Metalean.Defeq ζ E ℓ := by
  funext n Γ a b t
  exact propext (defeq_iff hE)

theorem blockWF_change (hE : EnvWF E) {ι : IndSig} {I : Inductive ζ ι} :
    BlockWF (@Defeq ζ E ι.nlevels) E I ↔ InductiveWF E I := by
  rw [rules_eq hE]

theorem entryOK_change (hE : EnvWF E) {sig} {e : Entry ζ sig} : EntryOK @Defeq E e ↔ EntryOK @Metalean.Defeq E e := by
  constructor
  · intro h
    cases h with
    | «axiom» h => exact .axiom ((defeq_iff hE).mp h)
    | «opaque» h => exact .opaque ((defeq_iff hE).mp h)
    | «def» h => exact .def ((defeq_iff hE).mp h)
    | quot h => exact .quot h
    | «inductive» h => exact .inductive ((blockWF_change hE).mp h)
  · intro h
    cases h with
    | «axiom» h => exact .axiom ((defeq_iff hE).mpr h)
    | «opaque» h => exact .opaque ((defeq_iff hE).mpr h)
    | «def» h => exact .def ((defeq_iff hE).mpr h)
    | quot h => exact .quot h
    | «inductive» h => exact .inductive ((blockWF_change hE).mpr h)

theorem entryWF_of {sig} {e : Entry ζ sig} (h : EntryOK @Metalean.Defeq E e) : EntryWF E e := by
  cases h with
  | «axiom» h => exact .axiom ⟨_, h⟩
  | «opaque» h => exact .opaque h h.regular
  | «def» h => exact .def h.regular h
  | quot h => exact .quot h
  | «inductive» h => exact .inductive h

theorem ReadsBlock.change {J J' : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ}
    (hJ : ∀ {ζ : Sigs} {E : Env ζ}, EnvWF E → ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t}, J E Γ a b t → J' E Γ a b t)
    (hE : EnvWF E) {v C b x} (hw : ∀ {κ : IndSig} {I : Inductive ζ κ}, BlockWF (J E) E I → BlockWF (J' E) E I ∧ InductiveWF E I)
    (h : ReadsBlock J v E C b x) : ReadsBlock J' v E C b x := by
  obtain ⟨hwf, hw'⟩ := hw h.wf
  have hE' := EnvWF.snoc hE (.inductive hw')
  refine { h with wf := hwf, unnested := ?_, types := fun s t ht => ⟨{ (h.types s t ht).1 with type := ?_ }, (h.types s t ht).2⟩, typed := ⟨?_, ?_⟩ }
  · obtain ⟨f, r, A, h1, h2, h3⟩ := (h.types s t ht).1.type
    exact ⟨f, r, A, h1, h2, Relation.TransGen.mono (fun _ _ ⟨u, he⟩ => ⟨u, hJ hE he⟩) _ _ h3⟩
  · obtain ⟨f, b', L, cs, y, h1, h2, h4, h3⟩ := h.unnested
    refine ⟨f, b', L, cs, y, h1, h2, h4, { h3 with wf := (hw h3.wf).1, shown := fun j c => (h3.shown j c).mono (hJ hE), types := fun j t ht => ?_ }⟩
    obtain ⟨A, h4, h5⟩ := h3.types j t ht
    exact ⟨A, h4, Relation.TransGen.mono (fun _ _ ⟨u, he⟩ => ⟨u, hJ hE he⟩) _ _ h5⟩
  · intro m hm
    obtain ⟨t, A, h1, h2, h3⟩ := h.typed.1 m hm
    exact ⟨t, A, h1, h2, hJ hE' h3⟩
  · intro R hR
    obtain ⟨k, ls, u, h2, h3⟩ := h.typed.2 R hR
    refine ⟨k, ls, u, h2, { h3 with major := ?_, rules := fun i r hr => ?_ }⟩
    · obtain ⟨f, T, us, as, js, B, h4, h5, a, h6, h7, h8⟩ := h3.major
      exact ⟨f, T, us, as, js, B, h4, h5, a, h6, h7, h8.head, h8.levels, fun p => hJ hE' (h8.params p)⟩
    · obtain ⟨hc, rhs, T, h4, h5, h6, h7⟩ := h3.rules i r hr
      exact ⟨hc, rhs, T, h4, h5, h6, hJ hE' h7⟩

theorem readsBlock_change (hE : EnvWF E) {v} {C : Scope ζ} {b} :
    ReadsBlock @Defeq v E C b = ReadsBlock @Metalean.Defeq v E C b := by
  funext x
  exact propext ⟨.change (fun h => (defeq_iff h).mp) hE fun h => ⟨(blockWF_change hE).mp h, (blockWF_change hE).mp h⟩,
    .change (fun h => (defeq_iff h).mpr) hE fun h => ⟨(blockWF_change hE).mpr h, h⟩⟩

theorem adds_change (hE : EnvWF E) {v} {C : Scope ζ} {d sig} {e : Entry ζ sig} {D} :
    Adds @Defeq v E C d e D ↔ Adds @Metalean.Defeq v E C d e D := by
  have key {P Q : (Σ ι, Inductive ζ ι) → Prop} (e : P = Q) (h : ∃ x, P x) (h' : ∃ x, Q x) :
      Classical.choose h = Classical.choose h' := by subst e; rfl
  constructor
  · intro h
    cases h with
    | «axiom» h => exact .axiom h
    | «def» h h' => exact .def h h'
    | «opaque» h h' h2 => exact .opaque h h' ((defeq_iff hE).mp h2)
    | thm h h' h2 h3 => exact .thm h h' ((defeq_iff hE).mp h2) ((defeq_iff hE).mp h3)
    | quot h => exact .quot h
    | @block ts cs rs h =>
      have e := readsBlock_change hE (v := v) (C := C) (b := ⟨ts, cs, rs⟩)
      have h' : ∃ x, ReadsBlock @Metalean.Defeq v E C ⟨ts, cs, rs⟩ x := e ▸ h
      rw [key e h h']
      exact .block h'
  · intro h
    cases h with
    | «axiom» h => exact .axiom h
    | «def» h h' => exact .def h h'
    | «opaque» h h' h2 => exact .opaque h h' ((defeq_iff hE).mpr h2)
    | thm h h' h2 h3 => exact .thm h h' ((defeq_iff hE).mpr h2) ((defeq_iff hE).mpr h3)
    | quot h => exact .quot h
    | @block ts cs rs h =>
      have e := (readsBlock_change hE (v := v) (C := C) (b := ⟨ts, cs, rs⟩)).symm
      have h' : ∃ x, ReadsBlock @Defeq v E C ⟨ts, cs, rs⟩ x := e ▸ h
      rw [key e h h']
      exact .block h'

theorem built_change {v} {C : Scope ζ} {us} : (Built @Defeq v E C us → Built @Metalean.Defeq v E C us ∧ EnvWF E) ∧
    (Built @Metalean.Defeq v E C us → Built @Defeq v E C us ∧ EnvWF E) := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil, .nil⟩
    | snoc _ hn ha hw ih =>
      have hw := (entryOK_change ih.2).mp hw
      exact ⟨.snoc ih.1 hn ((adds_change ih.2).mp ha) hw, .snoc ih.2 (entryWF_of hw)⟩
  · intro h
    induction h with
    | nil => exact ⟨.nil, .nil⟩
    | snoc _ hn ha hw ih =>
      exact ⟨.snoc ih.1 hn ((adds_change ih.2).mpr ha) ((entryOK_change ih.2).mpr hw), .snoc ih.2 (entryWF_of hw)⟩

theorem typed_iff_over (f : File) : Typed f ↔ TypedOver @Metalean.Defeq f := by
  unfold Typed TypedOver
  refine exists_congr fun v => exists_congr fun us => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact ⟨fun ⟨ζ, E, C, ds, h, h'⟩ => ⟨ζ, E, C, ds, (built_change.1 h).1, h'⟩,
    fun ⟨ζ, E, C, ds, h, h'⟩ => ⟨ζ, E, C, ds, (built_change.2 h).1, h'⟩⟩

end Soulgem.Short
