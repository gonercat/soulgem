import Sgcheck.U.Driver

/-! # Fixed CI fixtures and exit-path plants for Point 0.1 -/

open Lean Sgcheck.U.Sweep

namespace Sgcheck.U.VerdictFixtures

def expect (label : String) (cond : Bool) (detail : String := "") : IO Bool := do
  if cond then
    IO.println s!"FIXTURE PASS {label}"
    return true
  else
    IO.eprintln s!"FIXTURE FAIL {label}: {detail}"
    return false

def runCliCheck (bin : String) (args : Array String) (wantCode : UInt32) (label : String) : IO Bool := do
  let out ← IO.Process.output { cmd := bin, args := args }
  expect label (out.exitCode == wantCode) s!"expected exit {wantCode}, got {out.exitCode}; stderr={out.stderr.trimAscii}"

def checkOutcomePure : IO Bool := do
  let mut ok := true
  let goodAccept := mkSweepOutcome .claim true 10 10 none 0 0 10 true none none
  ok := (← expect "pure/accept-claim" (goodAccept.code == 0) s!"got {goodAccept.code}") && ok
  let goodArena := mkSweepOutcome .arena true 10 10 none 1 1 10 true none none
  ok := (← expect "pure/accept-arena" (goodArena.code == 0) s!"got {goodArena.code}") && ok
  let badReceipt : Outcome := .accept {
    mode := .claim, totalDecls := 10, keptCount := 10, checkedCount := 9,
    unlimited := true, foldOk := true, policyOk := true, linkOk := true, headerOk := true
  }
  ok := (← expect "pure/incomplete-receipt-not-zero" (badReceipt.code == 2) s!"got {badReceipt.code}") && ok
  let limOut := mkSweepOutcome .claim true 10 10 (some 10) 0 0 10 true none none
  ok := (← expect "pure/limit-declines" (limOut.code == 2) s!"got {limOut.code}") && ok
  let polFail := mkSweepOutcome .claim true 10 10 none 1 0 10 true none none
  ok := (← expect "pure/policy-rejects" (polFail.code == 1) s!"got {polFail.code}") && ok
  let polUneval := mkSweepOutcome .claim true 10 10 none 3 0 10 true none none
  ok := (← expect "pure/policy-uneval-declines" (polUneval.code == 2) s!"got {polUneval.code}") && ok
  let linkFail := mkSweepOutcome .claim true 10 10 none 0 1 10 true none none
  ok := (← expect "pure/link-rejects" (linkFail.code == 1) s!"got {linkFail.code}") && ok
  let linkUneval := mkSweepOutcome .claim true 10 10 none 0 3 10 true none none
  ok := (← expect "pure/link-uneval-declines" (linkUneval.code == 2) s!"got {linkUneval.code}") && ok
  let fuelOut := mkSweepOutcome .arena true 10 10 none 0 0 10 false (some (.fuel 0 [`x] "fuel")) (some (.entryFailed 1 [`y] "err"))
  ok := (← expect "pure/fuel-precedes-reject" (fuelOut.code == 2) s!"got {fuelOut.code}") && ok
  let entryRej := mkSweepOutcome .arena true 10 10 none 0 0 10 false none (some (.entryFailed 0 [`x] "type mismatch"))
  ok := (← expect "pure/entry-rejects" (entryRej.code == 1) s!"got {entryRej.code}") && ok
  let noHdr := mkSweepOutcome .arena false 10 10 none 0 0 10 true none none
  ok := (← expect "pure/no-header-declines" (noHdr.code == 2) s!"got {noHdr.code}") && ok
  let shortCnt := mkSweepOutcome .arena true 10 10 none 0 0 9 true none none
  ok := (← expect "pure/short-count-declines" (shortCnt.code == 2) s!"got {shortCnt.code}") && ok
  return ok

def checkDecodeDomain (fixDir : String) : IO Bool := do
  let src ← IO.FS.readFile s!"{fixDir}/tie436.ndjson"
  let lines (s : String) : List ByteArray := ((s.splitOn "\n").filter (· ≠ "")).map String.toUTF8
  let okE {α : Type} (x : Except String α) : Bool := match x with | .ok _ => true | .error _ => false
  let flags := "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":false"
  let h32 := (src.replace "\"format\":{\"version\":\"3.1.0\"}" "\"format\":{\"version\":\"3.2.0\"}").replace "\"isReflexive\":false" flags
  let s32 := src.replace "\"isReflexive\":false" flags
  let stated (s : String) : Option Bool := match (lines s).foldlM Sgcheck.decodeLineAny {} with
    | .ok d => some d.profile.statedFlags
    | .error _ => none
  let mut ok := (← expect "decode/plants-differ" (h32 != src && s32 != src && h32 != s32))
  ok := (← expect "decode/31-read-at-k436" (okE (Sgcheck.decodeLines (lines src)) && stated src == some false)) && ok
  ok := (← expect "decode/32-header-refused-by-decodeLines"
    (!okE (Sgcheck.decodeLines (lines h32)) && okE (Sgcheck.decodeLinesAny (lines h32)) && stated h32 == some true)) && ok
  let n31 := ((lines src).foldlM Sgcheck.decodeLine {}).toOption.map (·.out.size)
  ok := (← expect "decode/31-header-32-records-read-at-k436-flags-unread"
    (match (lines s32).foldlM Sgcheck.decodeLine {} with
      | .ok d => !d.profile.statedFlags && d.iflags.isEmpty && some d.out.size == n31
      | .error _ => false)) && ok
  return ok

def checkLinkControls (fixDir : String) : IO Bool := do
  let mut ok := true
  let path := s!"{fixDir}/link_two_defs.ndjson"
  let .ok dec ← decodeFileOutcome path | return ← expect "link/decode" false s!"failed to decode {path}"
  let E ← Soulgem.Policy.Run.parseE path
  let M : Sgcheck.U.Link.Env := E.constMap.map fun _ c => Sgcheck.U.Link.ofPolicy436 c
  let r0 ← Sgcheck.U.Link.report dec.out M
  ok := (← expect "link/honest-agree" (r0 == 0) s!"got {r0}") && ok
  let ctl := Sgcheck.U.Link.control M dec.out
  ok := (← expect "link/control-swap-2" (ctl == 2) s!"expected 2, got {ctl}") && ok
  let ctlB := Sgcheck.U.Link.controlBinder M dec.out
  ok := (← expect "link/control-binder-1" (ctlB == 1) s!"expected 1, got {ctlB}") && ok
  let perturbed := match M[`g]? with
    | some (.defnInfo d) => M.insert `g (.defnInfo { d with type := .sort .zero })
    | _ => M.erase `g
  let r1 ← Sgcheck.U.Link.report dec.out perturbed
  ok := (← expect "link/perturbed-rejects" (r1 == 1) s!"expected 1, got {r1}") && ok
  let linkOutcome := mkSweepOutcome .claim true dec.out.size (runLog dec).length none 0 r1 (runLog dec).length true none none
  ok := (← expect "link/perturbed-outcome-1" (linkOutcome.code == 1) s!"expected 1, got {linkOutcome.code}") && ok
  return ok

def checkFixtures (fixDir : String) : IO Bool := do
  let mut ok := true
  let nullOut := if System.Platform.isWindows then "NUL" else "/dev/null"
  let rssMissing ← rssKBFrom "/nonexistent/proc/self/status"
  ok := (← expect "proc/missing-returns-0" (rssMissing == 0) s!"got {rssMissing}") && ok
  let oAccept ← runExport .arena s!"{fixDir}/accept_id.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/accept_id-exit-0" (oAccept.code == 0) oAccept.summary) && ok
  let oLim ← runExport .arena s!"{fixDir}/accept_id.ndjson" nullOut (some 1) defaultCap
  ok := (← expect "fixture/accept_id-limit-exit-2" (oLim.code == 2 && oLim matches .decline (.limited ..)) oLim.summary) && ok
  let oFuel ← runExport .arena s!"{fixDir}/accept_id.ndjson" nullOut none 0
  ok := (← expect "fixture/accept_id-fuel-exit-2" (oFuel.code == 2 && oFuel matches .decline (.fuel ..)) oFuel.summary) && ok
  let oPol ← runExport .claim s!"{fixDir}/accept_id.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/accept_id-claim-policy-exit-1" (oPol.code == 1 && oPol matches .reject .policyFailed) oPol.summary) && ok
  let oPV ← runExport .arena s!"{fixDir}/plant_v.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_v-exit-1" (oPV.code == 1 && oPV matches .reject (.entryFailed ..)) oPV.summary) && ok
  let oPI ← runExport .arena s!"{fixDir}/plant_i.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_i-exit-1" (oPI.code == 1 && oPI matches .reject (.entryFailed ..)) oPI.summary) && ok
  let oImg ← runExport .arena s!"{fixDir}/plant_img.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_img-exit-1" (oImg.code == 1 && oImg matches .reject (.entryFailed ..)) oImg.summary) && ok
  let oVer ← runExport .arena s!"{fixDir}/plant_version.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_version-exit-2" (oVer.code == 2 && oVer matches .decline (.unsupportedVersion ..)) oVer.summary) && ok
  let oDec ← runExport .arena s!"{fixDir}/plant_decode.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_decode-exit-2" (oDec.code == 2 && oDec matches .decline (.decodeError ..)) oDec.summary) && ok
  let oAx ← runExport .arena s!"{fixDir}/plant_axiom.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_axiom-exit-2" (oAx.code == 2 && oAx matches .decline (.unsupportedAxiom ..)) oAx.summary) && ok
  let oLn ← runExport .arena s!"{fixDir}/plant_litb_name.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/plant_litb_name-k436-exit-0" (oLn.code == 0) oLn.summary) && ok
  let oBl ← runExport .arena s!"{fixDir}/plant_bytelit_31.ndjson" nullOut none defaultCap
  let blMal := match oBl with
    | .decline (.decodeError m) => m.startsWith "line 9: malformed: record shape: byteArrayVal"
    | _ => false
  ok := (← expect "fixture/plant_bytelit_31-malformed-line-9" blMal oBl.summary) && ok
  let oPh ← runExport .arena s!"{fixDir}/plant_bytelit_preheader.ndjson" nullOut none defaultCap
  let phMal := match oPh with
    | .decline (.decodeError m) => m.startsWith "line 2: malformed: record shape: byteArrayVal"
    | _ => false
  ok := (← expect "fixture/plant_bytelit_preheader-malformed-line-2" phMal oPh.summary) && ok
  let oIo ← runExport .arena s!"{fixDir}/does_not_exist.ndjson" nullOut none defaultCap
  ok := (← expect "fixture/missing-file-exit-2" (oIo.code == 2 && oIo matches .decline (.ioError ..)) oIo.summary) && ok
  return ok

def checkCliBinaries (fixDir : String) : IO Bool := do
  let mut ok := true
  let nullOut := if System.Platform.isWindows then "NUL" else "/dev/null"
  let exeExt := if System.Platform.isWindows then ".exe" else ""
  let claimBin := s!".lake/build/bin/soulgem-claim{exeExt}"
  let sgBin := s!".lake/build/bin/sgcheck-u{exeExt}"
  let acc := s!"{fixDir}/accept_id.ndjson"
  if ← System.FilePath.pathExists claimBin then
    ok := (← runCliCheck claimBin #[acc, nullOut, "policy=off"] 2 "cli/claim-forbids-policy-off") && ok
    ok := (← runCliCheck claimBin #[acc, nullOut, "limit=1"] 2 "cli/claim-forbids-limit") && ok
    ok := (← runCliCheck claimBin #[acc, nullOut, "cap=100"] 2 "cli/claim-forbids-cap") && ok
    ok := (← runCliCheck claimBin #[acc, nullOut, "plant=link"] 2 "cli/claim-forbids-plant") && ok
    ok := (← runCliCheck claimBin #["usweep", acc, nullOut, "policy=off"] 2 "cli/claim-usweep-forbids-policy-off") && ok
    ok := (← runCliCheck claimBin #[acc, nullOut] 1 "cli/claim-policy-fail-exit-1") && ok
    ok := (← runCliCheck claimBin #[s!"{fixDir}/plant_version.ndjson", nullOut] 2 "cli/claim-version-exit-2") && ok
    ok := (← runCliCheck claimBin #[s!"{fixDir}/does_not_exist.ndjson", nullOut] 2 "cli/claim-io-exit-2") && ok
  else
    ok := (← expect "cli/soulgem-claim-exists" false s!"missing {claimBin}") && ok
  if ← System.FilePath.pathExists sgBin then
    ok := (← runCliCheck sgBin #["claim", acc, nullOut, "policy=off"] 2 "cli/sgcheck-claim-forbids-policy-off") && ok
    ok := (← runCliCheck sgBin #["claim", acc, nullOut, "limit=1"] 2 "cli/sgcheck-claim-forbids-limit") && ok
    ok := (← runCliCheck sgBin #["usweep", acc, nullOut, "policy=off"] 0 "cli/sgcheck-arena-accept-exit-0") && ok
    ok := (← runCliCheck sgBin #["usweep", acc, nullOut, "policy=off", "limit=1"] 2 "cli/sgcheck-limit-exit-2") && ok
    ok := (← runCliCheck sgBin #["usweep", acc, nullOut, "policy=off", "cap=0"] 2 "cli/sgcheck-fuel-exit-2") && ok
    ok := (← runCliCheck sgBin #["usweep", acc, nullOut, "plant=link"] 2 "cli/sgcheck-forbids-plant-link") && ok
    ok := (← runCliCheck sgBin #["usweep", s!"{fixDir}/plant_v.ndjson", nullOut, "policy=off"] 1 "cli/sgcheck-plant-v-exit-1") && ok
    ok := (← runCliCheck sgBin #["usweep", s!"{fixDir}/plant_i.ndjson", nullOut, "policy=off"] 1 "cli/sgcheck-plant-i-exit-1") && ok
    ok := (← runCliCheck sgBin #["usweep", s!"{fixDir}/plant_img.ndjson", nullOut, "policy=off"] 1 "cli/sgcheck-plant-img-exit-1") && ok
    ok := (← runCliCheck sgBin #["usweep", s!"{fixDir}/plant_version.ndjson", nullOut, "policy=off"] 2 "cli/sgcheck-version-exit-2") && ok
    ok := (← runCliCheck sgBin #["usweep", s!"{fixDir}/plant_decode.ndjson", nullOut, "policy=off"] 2 "cli/sgcheck-decode-exit-2") && ok
    ok := (← runCliCheck sgBin #["usweep", s!"{fixDir}/plant_axiom.ndjson", nullOut, "policy=off"] 2 "cli/sgcheck-axiom-exit-2") && ok
  else
    ok := (← expect "cli/sgcheck-u-exists" false s!"missing {sgBin}") && ok
  return ok

end Sgcheck.U.VerdictFixtures

def main (args : List String) : IO UInt32 := do
  let fixDir := match args with
    | [d] => d
    | _ => "Checks/Fixtures"
  let ok1 ← Sgcheck.U.VerdictFixtures.checkOutcomePure
  let ok2 ← Sgcheck.U.VerdictFixtures.checkLinkControls fixDir
  let ok3 ← Sgcheck.U.VerdictFixtures.checkFixtures fixDir
  let ok4 ← Sgcheck.U.VerdictFixtures.checkCliBinaries fixDir
  let ok5 ← Sgcheck.U.VerdictFixtures.checkDecodeDomain fixDir
  if ok1 && ok2 && ok3 && ok4 && ok5 then
    IO.println "ALL VERDICT FIXTURES PASSED"
    return 0
  else
    IO.eprintln "VERDICT FIXTURES FAILED"
    return 1
