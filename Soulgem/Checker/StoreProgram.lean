module

public import Soulgem.Checker.StoreParts
public import Soulgem.Checker.Infer.Forms
public import Soulgem.Checker.Blocks.CmpProg
public import Soulgem.Checker.MakeProg

@[expose] public section

namespace Soulgem.R

def numProg (X : Fn → Stmt) : Fn → Stmt
  | .mac => macP | .recipe => recipeP | .dig => digP | .place => placeP | .ncmp => ncmpP | .natop => natopP | .dgnum => numP .dg | .litnum => numP .ld | .fewer => fewerP
  | .qsearch => qsearchP | .natcall => natcallP | .natcon => natconP | .litfield => litfieldP | .litcall => litcallP
  | .conlit => conlitP | .other => otherP | .marks => marksP | .again => againP | .make => remakeP
  | f => X f

def levProg (X : Fn → Stmt) (f : Fn) : Stmt := if f ∈ .instkey :: Levels.ops then Levels.prog f else X f

def cmpProg (X : Fn → Stmt) : Fn → Stmt
  | .nodes => nodesP | .more => Reader.moreP | .morelev => Reader.moreLevP | .note => Blk.noteP
  | .bcmp => Blk.cmpP | .benv => Blk.envP | .bclear => Blk.clearP
  | f => X f

def fullProg (X : Fn → Stmt) : Fn → Stmt := inferProg (recProg (redProg (numProg (levProg (eqProg (cmpProg X))))))

def program : Fn → Stmt := fullProg fun _ => .refuse

def missing (f : Fn) : Bool := match program f with | .refuse => true | _ => false

end Soulgem.R
