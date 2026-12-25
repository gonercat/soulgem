module

public import Soulgem.Checker.Equality.FieldOk
public import Soulgem.Checker.Evaluate.AllOk
public import Soulgem.Checker.Evaluate.Mods

@[expose] public section

namespace Soulgem.R

variable {Φ : Table}

theorem eqops_ok {B : Blocks Φ} [Tabs B] [Host B] {P : Fn → Stmt} (hP : Mine P) (hB : Beyond B P) :
    ∀ f ∈ eqOps, Stays B P f :=
  List.forall_mem_cons.mpr ⟨(eqpush_ok hP).stays, List.forall_mem_cons.mpr ⟨(eqgo_ok hP hB).stays, List.forall_mem_cons.mpr
    ⟨(eqclose_ok hP).stays, List.forall_mem_cons.mpr ⟨(eqcong_ok hP hB).stays, List.forall_mem_cons.mpr ⟨(eqproof_ok hP hB).stays,
      List.forall_mem_cons.mpr ⟨(eqbind_ok hP hB).stays, List.forall_mem_cons.mpr ⟨eqext_ok hP hB,
        List.forall_mem_cons.mpr ⟨eqstruct_ok hP hB, List.forall_mem_cons.mpr
          ⟨eqone_ok hP hB, nofun⟩⟩⟩⟩⟩⟩⟩⟩⟩

def convOps : List Fn := [.eqpush, .eqgo, .eqclose, .eqcong, .eqproof, .eqbind]

theorem convOps_ok {B : Blocks Φ} [Tabs B] [Host B] {P : Fn → Stmt} (hP : Mine P) (hB : Beyond B P) : ∀ f ∈ convOps, Moves B P f :=
  List.forall_mem_cons.mpr ⟨eqpush_ok hP, List.forall_mem_cons.mpr ⟨eqgo_ok hP hB, List.forall_mem_cons.mpr
    ⟨eqclose_ok hP, List.forall_mem_cons.mpr ⟨eqcong_ok hP hB, List.forall_mem_cons.mpr ⟨eqproof_ok hP hB,
      List.forall_mem_cons.mpr ⟨eqbind_ok hP hB, nofun⟩⟩⟩⟩⟩⟩

structure Beside {B : Blocks Φ} (T : Tabs B) : Prop where
  put : ∀ {m m' G}, Core m G B → T.holds m G → (∀ c, c ∉ .gl :: eqCols → ∀ i, rd m' c i = rd m c i) →
    (∀ i < 2 ^ 32, i < 64 ∨ 70 ≤ i → rd m' .gl i = rd m .gl i) → T.holds m' G
  dom : ∀ {m G t q A b}, T.holds m G → G.term t = some (binder q A b) → G.term (fnOf (rd m .nd t)) = some A
  zero : ∀ {m G b t}, T.holds m G → G.leaf 1 0 b = some t → t = .sort .zero

theorem Beside.host {B : Blocks Φ} {T : Tabs B} (h : Beside T) : @Host Φ B ((eqTabs B).and T) :=
  @Host.mk Φ B ((eqTabs B).and T) (·.1) (fun c a b g d => ⟨d, h.put c a.2 b g⟩) (fun a => h.dom a.2) (fun a => h.zero a.2)

theorem eqops_store {C : Fixed Φ} {T : Tabs C.B} (h : Beside ((marks C).and T)) {P : Fn → Stmt} (hP : Mine P)
    (hB : @Beyond Φ C.B ((eqTabs C.B).and ((marks C).and T)) P) :
    ∀ f ∈ eqOps, @OpOk Φ P C ((eqTabs C.B).and ((marks C).and T)) f :=
  @eqops_ok Φ C.B ((eqTabs C.B).and ((marks C).and T)) h.host P hP hB

end Soulgem.R
