import Soulgem.Checker.Records.Owed
import Soulgem.Checker.StoreNative
import Soulgem.Whole.RealParts
import Soulgem.Checker.File.ReadProg
import Soulgem.Whole.OwnTexts

namespace Soulgem.R

def driver : Fn → Stmt
  | .read => Reader.readP | .put => Reader.partP | .fin => Reader.finP
  | .readname => Reader.procOf .readname | .readlevel => Reader.procOf .readlevel | .readterm => Reader.procOf .readterm
  | .readnum => Reader.procOf .readnum | .readnums => Reader.procOf .readnums | .readmany => Reader.procOf .readmany
  | .readtext => Reader.procOf .readtext | .readgap => Reader.gapProc | .readpass => Reader.passProc
  | .owed => owedP
  | .crew => Glue.crew | .runs => Glue.runs | .cut => Glue.cut | .size => Glue.size | .last => Glue.last
  | .cover => Glue.cover
  | .gate => C.gateP
  | .top => topP
  | .report => Report.reportP | .say => Report.sayP | .digit => Report.digitP | .spell => Report.spellP | .typ => Report.typP
  | .fits => Report.fitsP | .same => Report.sameP | .isword => Report.iswordP | .tell => Report.tellP | .can => Report.canP
  | .recrows => recrowsP
  | .bstep => Blk.bstepP | .bform => Blk.bformP | .bgroup => Blk.bgroupP | .bplace => Blk.bplaceP | .bcont => Blk.bcontP
  | .bblock => Blk.blockP Blk.stdP (Blk.restP Blk.termsP)
  | .native => nativeAll noLevels (tabU.append tabA) rowRests | .nall => nallP | .nshut => nshutP | .cred => credP | .nconv => nconvP
  | .own n => ownText n
  | _ => .refuse

def real : Fn → Stmt := fullProg driver

def walks : Nat := 65536

end Soulgem.R
