module

public import Soulgem.Checker.Records.All
public import Soulgem.Checker.Infer.AllOk
public import Soulgem.Checker.Equality.Pair
public import Soulgem.Checker.Equality.TableOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {C : Fixed Φ} {P : Fn → Stmt}

theorem needs [Tabs C.B] [Host C.B] (own : inferProg P = P) (hE : Mine P) (O : @Outs0 Φ C.B (seenStat C) _ P) : Needs C P := by
  let _ := seenStat C
  have own : IP P = P := own
  have I := infers O
  have hS := O.spares
  have hi := O.inside
  have ho := O.outside
  rw [own] at I hS hi ho
  refine {
    base := fun k m G I hI hi' h32 => ?_
    sort := fun k => (I k).sort
    eval := fun k => (hi k).eval
    check := fun k => (I k).check
    same := fun k m G a b hI => wp_mono (eqsame_ok hE hI a b) fun _ _ ⟨e, h⟩ => ⟨e, fun hr => (h hr).2.2.pairOk⟩ }
  have b := base_ok (X := P) (k := k) O.hosts O.spares (fun j _ => (O.inside j).scope) (fun j _ => (O.outside j).instkey) hI hi' h32
  rw [own] at b
  exact b

end Soulgem.R
