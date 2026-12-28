module

public import Soulgem.Checker.Equality.FieldOk
public import Soulgem.Checker.Evaluate.AllOk
public import Soulgem.Checker.Evaluate.Mods

@[expose] public section

namespace Soulgem.R

variable {Φ : Table}

theorem eqops_ok {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} (hP : Mine P) (hB : Beyond B P) :
    ∀ f ∈ eqOps, Stays B P f :=
  List.forall_mem_cons.mpr ⟨(eqpush_ok hP).stays, List.forall_mem_cons.mpr ⟨(eqgo_ok hP hB).stays, List.forall_mem_cons.mpr
    ⟨(eqclose_ok hP).stays, List.forall_mem_cons.mpr ⟨(eqcong_ok hP hB).stays, List.forall_mem_cons.mpr ⟨(eqproof_ok hP hB).stays,
      List.forall_mem_cons.mpr ⟨(eqbind_ok hP hB).stays, List.forall_mem_cons.mpr ⟨eqext_ok hP hB,
        List.forall_mem_cons.mpr ⟨eqstruct_ok hP hB, List.forall_mem_cons.mpr
          ⟨eqone_ok hP hB, nofun⟩⟩⟩⟩⟩⟩⟩⟩⟩

def convOps : List Fn := [.eqpush, .eqgo, .eqclose, .eqcong, .eqproof, .eqbind]

theorem convOps_ok {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} (hP : Mine P) (hB : Beyond B P) : ∀ f ∈ convOps, Moves B P f :=
  List.forall_mem_cons.mpr ⟨eqpush_ok hP, List.forall_mem_cons.mpr ⟨eqgo_ok hP hB, List.forall_mem_cons.mpr
    ⟨eqclose_ok hP, List.forall_mem_cons.mpr ⟨eqcong_ok hP hB, List.forall_mem_cons.mpr ⟨eqproof_ok hP hB,
      List.forall_mem_cons.mpr ⟨eqbind_ok hP hB, nofun⟩⟩⟩⟩⟩⟩

end Soulgem.R
