module

public import Soulgem.Theory.Blocks.Unnest
public import Soulgem.Theory.Blocks.Shown

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat}

namespace IndSig

variable (ι : IndSig)

@[reducible] def flat : IndSig :=
  .mk ι.nlevels ι.nparams ⟨ι.nmotives, fun j => ι.ar ι.classes[j], fun j => (ι.sigOf ι.classes[j].1).nctors ι.classes[j].2,
    fun j => (ι.sigOf ι.classes[j].1).nfields ι.classes[j].2⟩ (fun _ => false) (fun _ => false) false (ninsts := 0) nofun

end IndSig

def Form.cls {K : Type} {α : K → Nat} : {n : Nat} → Form ζ ℓ α n → Option K
  | _, .const => none
  | _, .pi _ φ => φ.cls
  | _, .recur k _ => some k

def IndSig.unflat {ι : IndSig} : ι.flat.Cls → ι.Cls
  | ⟨none, j⟩ => ι.classes[j]

end Metalean

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

def paramVars (np ns : Nat) : List (Expr ζ ℓ (np + ns)) := List.ofFn fun i : Fin np => .var ⟨np - 1 - i.val, by omega⟩

def ownVars (Ss ps : List Name) (np d : Nat) (t : Tree) : Tree :=
  match (List.range Ss.length).find? fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d) with
  | some i => .bvar (d + i)
  | none => match t with
    | .app f a => .app (ownVars Ss ps np d f) (ownVars Ss ps np d a)
    | .lam A b => .lam (ownVars Ss ps np d A) (ownVars Ss ps np (d + 1) b)
    | .pi A b => .pi (ownVars Ss ps np d A) (ownVars Ss ps np (d + 1) b)
    | .letE A v b => .letE (ownVars Ss ps np d A) (ownVars Ss ps np d v) (ownVars Ss ps np (d + 1) b)
    | .proj S i e => .proj S i (ownVars Ss ps np d e)
    | t => t

def SameType (J : TypingRel ζ ℓ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  Relation.TransGen fun A B => ∃ u, J Γ A B (.sort u)

section
variable (J : TypingRel ζ ι.nlevels) (E : Env ζ) (rd : ∀ {n : Nat}, List (Expr ζ ι.nlevels n) → Tree → Option (Expr ζ ι.nlevels n)) (b : RawBlock)

def ReadsNest (np ns : Nat) {κ : IndSig} (K : Nest) (a : IndArgs ζ ι.nlevels (np + ns) κ) : Prop :=
  K.block.types.length = κ.nsorts ∧ ∀ s : Fin κ.nsorts,
    rd (paramVars np ns ++ List.ofFn fun i : Fin ns => .var (i.natAdd np)) (ownVars b.typeNames b.params np np (K.type s)) =
      some (((a.head.formerTerm E s){a.levels}.wkClosed).apps a.params)

/-- `y` is the mutual block that `b` becomes when each container is replaced by a type of its own, and the block `I` recurses as `y` does. The fields
of `y` are shown to be positive, and no container has a recursor that computes on every proof. -/
structure ReadsMutual (I : Inductive ζ ι) (L : List Nest) (cs : List (List Tree)) (y : Inductive ζ ι.flat) : Prop where
  insts : L.length = ι.ninsts ∧ ∀ (g : Fin ι.ninsts) K, L[g.val]? = some K → ReadsNest E rd b ι.nparams ι.nsorts K (I.inst g)
  wf : BlockWF (ι := ι.flat) J E y
  params : y.params = I.params
  level : y.level = I.level
  types : ∀ (j : Fin ι.nmotives) t, (b.unnestedTypes L)[j.val]? = some t →
    ∃ A, rd (paramVars ι.nparams 0) t.2 = some A ∧ SameType J y.params A ((y.indices j).pi (.sort y.level))
  ctors : ∀ (j : Fin ι.nmotives) (c : Fin (ι.flat.nctors j)), ∃ r, (cs[j.val]?).bind (·[c.val]?) = some r ∧
    rd (paramVars ι.nparams ι.nmotives ++ List.ofFn fun i : Fin ι.nmotives => .var (i.natAdd ι.nparams))
      (ownVars ((b.unnestedTypes L).map (·.1)) b.params ι.nparams ι.nparams r) =
      some ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c)))
  forms : ∀ (j : Fin ι.nmotives) c f, (I.forms ι.classes[j].1 ι.classes[j].2 c f).cls = (y.forms none j c f).cls.map IndSig.unflat
  shown : ∀ (j : Fin ι.nmotives) (c : Fin (ι.flat.nctors j)), ShownCtor J E y.ctx (fun v => ι.nparams ≤ v.val)
    ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c)))
  noK : ∀ K ∈ L, K.block.isK ≠ some true

/-- `find` gives the record of a type. Lean compares containers with names and kinds of binders and annotations, which the records leave
out. So `b` and each record may have marks in their place (`b'`, `marked`); a record has the same ones through whichever type it is found. -/
def Unnested (find : Name → Option RawBlock) (I : Inductive ζ ι) : Prop :=
  ∃ (marked : RawBlock → RawBlock) (b' : RawBlock) (L : List Nest) (cs : List (List Tree)) (y : Inductive ζ ι.flat),
    (∀ c, ((find c).map marked).map (·.unmark b.mark) = find c) ∧ b'.unmark b.mark = b ∧ b'.Unnests (fun c => (find c).map marked) L cs ∧
      ReadsMutual J E rd b I (L.map (·.unmark b.mark)) (cs.map (·.map (·.unmark b.mark))) y

end

end Soulgem
