import Soulgem.Checker.Records.Owed
import Soulgem.Checker.StoreNative
import Soulgem.Whole.RealParts
import Soulgem.Checker.File.ReadProg

namespace Soulgem.R

def driver : Fn → Stmt
  | .read => Reader.readP | .put => Reader.partP | .fin => Reader.finP
  | .readnum => Reader.procOf .readnum | .readnums => Reader.procOf .readnums | .readmany => Reader.procOf .readmany
  | .readtext => Reader.procOf .readtext | .readgap => Reader.gapProc | .readpass => Reader.passProc
  | .owed => owedP
  | .crew => Glue.crew | .runs => Glue.runs | .cut => Glue.cut | .size => Glue.size | .last => Glue.last
  | .cover => Glue.cover
  | .gate => C.gateP
  | .top => topP
  | .report => C.reportP
  | .recrows => recrowsP
  | .bstep => Blk.bstepP | .bform => Blk.bformP | .bgroup => Blk.bgroupP | .bplace => Blk.bplaceP Blk.recP
  | .bblock => Blk.blockP Blk.stdP (Blk.recChkP ;; Blk.termsP ;; Blk.nestP)
  | .native => nativeAll 16 (tabU.append tabA) | .nall => nallP | .nshut => nshutP | .cred => credP | .nconv => nconvP
  | _ => .refuse

def real : Fn → Stmt := fullProg driver

def walks : Nat := 65536

end Soulgem.R
