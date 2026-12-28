import Soulgem.Image.Image
import Soulgem.Image.Procs0
import Soulgem.Image.Procs1
import Soulgem.Image.Procs2
import Soulgem.Image.Procs3
import Soulgem.Image.Groups0
import Soulgem.Image.Groups1
import Soulgem.Image.Groups2
import Soulgem.Image.Groups3

namespace Soulgem.C.Fin
open R Lean Elab Command

theorem procs_nil : ∀ x ∈ ([] : List (R.Fn × FnI)), ∃ n h, fnOk D x.1 x.2 n h = true := nofun
theorem procs_cons {f : R.Fn} {F : FnI} {n : Nat} {h : H} {l : List (R.Fn × FnI)} (h1 : fnOk D f F n h = true) (h2 : ∀ x ∈ l, ∃ n h, fnOk D x.1 x.2 n h = true) :
    ∀ x ∈ (f, F) :: l, ∃ n h, fnOk D x.1 x.2 n h = true := List.forall_mem_cons.mpr ⟨⟨n, h, h1⟩, h2⟩

elab "gather" : command => do
  let env ← getEnv
  let mut k := 0
  while env.contains (name s!"s{k}") do k := k + 1
  let gs ← liftTermElabM do (List.range k).foldrM (fun g pf => Meta.mkAppM ``sheets_cons #[mkConst (name s!"g{g}"), pf]) (mkConst ``sheets_nil)
  let some (.defnInfo t) := env.find? ``tbl | throwError "tbl"
  let some (_, l) := t.value.listLit? | throwError "tbl is not a list"
  let ps ← liftTermElabM do l.foldrM (fun e pf => do
    let #[_, _, f, _] := e.getAppArgs | throwError "pair"
    let n := match f with | .app _ n => s!"own{n.rawNatLit?.getD 0}" | _ => short f.constName!.toString
    Meta.mkAppM ``procs_cons #[mkConst (name n ++ `ok), pf]) (mkConst ``procs_nil)
  let ty (s : TSyntax `term) := liftTermElabM do let e ← Term.elabType s; Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let t1 ← ty (← `(term| ∀ s ∈ $(mkIdent `sheets), Sheets $(mkIdent `off) $(mkIdent `len) s))
  let t2 ← ty (← `(term| ∀ x ∈ $(mkIdent `tbl), ∃ n h, fnOk $(mkIdent `D) x.1 x.2 n h = true))
  liftCoreM do
    addDecl <| .thmDecl { name := name "groups", levelParams := [], type := t1, value := gs }
    addDecl <| .thmDecl { name := name "procs", levelParams := [], type := t2, value := ps }

gather

theorem checked : Checked D := fun f _ h => procs (f, _) (listed h)

theorem image_whole : M.Whole ops quiet R.notLoaded := whole checked groups

end Soulgem.C.Fin
