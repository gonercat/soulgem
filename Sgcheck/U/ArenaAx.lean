module

public import Sgcheck.Decode
public import Reach.Top

@[expose] public section

/-! Safe non-core axioms typed `∀ xs, Sort u` as opaques valued `fun xs => Sort l` or `fun xs => ∀ p  -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK Soulgem.SpecK.Transfer

def pushNode (d : Dec) (x : SNode) : Dec × Nat :=
  ({ d with exprs := d.exprs.push (x.denote d.exprs), kids := d.kids.push (x.pack d.kids.size) }, d.exprs.size)

def witnessAt (d : Dec) : Nat → Nat → Option (Dec × Nat)
  | 0, _ => none
  | n + 1, i => match d.snodes[i]? with
    | some (.pi x t b bi) => (witnessAt d n b).map fun (d', w) => pushNode d' (.lam x t w bi)
    | some (.sort (.succ l)) => some (pushNode d (.sort l))
    | some (.sort .zero) =>
      let (d1, s) := pushNode d (.sort .zero)
      let (d2, v) := pushNode d1 (.bvar 0)
      some (pushNode d2 (.pi `p s v .default))
    | _ => none

def axOpaque (v : AxiomVal) (w : Expr) : KDecl :=
  ⟨.opaqueDecl { toConstantVal := v.toConstantVal, value := w, isUnsafe := false, all := [v.name] }, []⟩

def nameElsewhere (d : Dec) (n : Nat) (nm : Name) : Bool :=
  (List.range d.out.size).any fun m => m != n && (d.out[m]?.any fun k => (declNamesK k).contains nm)

def realizeAt (d : Dec) (n : Nat) : Dec :=
  match d.out[n]?, d.eids[n]? with
  | some k, some c =>
    match k.decl, c[0]? with
    | .axiomDecl v, some i =>
      if keptEntry k || v.isUnsafe || c.size != 1 then d else
      match witnessAt d (i + 1) i with
      | some (d', j) =>
        { d' with out := d'.out.set! n (axOpaque v (tmOfE d'.exprs j)), eids := d'.eids.set! n #[i, j] }
      | none => if nameElsewhere d n v.name then d else
        { d with out := d.out.set! n (axOpaque v (tmOfE d.exprs i)), eids := d.eids.set! n #[i, i] }
    | _, _ => d
  | _, _ => d

def realizeAxioms (d : Dec) : Dec := (List.range d.out.size).foldl realizeAt d

def isCandidate (d : Dec) (n : Nat) : Bool :=
  match (d.out[n]? : Option KDecl) with
  | some k => match k.decl with
    | .axiomDecl v => !(keptEntry k || v.isUnsafe)
    | _ => false
  | none => false

def axCandidates (d : Dec) : List Nat := (List.range d.out.size).filter (isCandidate d)

def realizedNames (d : Dec) (cand : List Nat) : List Name :=
  cand.filterMap fun n => (d.out[n]? : Option KDecl).bind fun k => match k.decl with
    | Declaration.opaqueDecl v => some v.name
    | _ => none

def assumedNames (d : Dec) (cand : List Nat) : List Name :=
  cand.filterMap fun n => match (d.out[n]? : Option KDecl), d.eids[n]? with
    | some ⟨Declaration.opaqueDecl v, _⟩, some c => if c[0]? == c[1]? then some v.name else none
    | _, _ => none

end Sgcheck.U.Sweep
