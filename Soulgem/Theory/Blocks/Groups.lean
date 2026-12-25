module

public import Soulgem.Theory.Blocks.Grow

/-! The facts that show that the groups of a block have their forms. Containers are opened with new variables. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat}

structure OGroup where
  own : List (Nat × Tree)
  ctors : List (List RICtor)

def OGroup.ctor (o : OGroup) (s c : Nat) : Option RICtor := (o.ctors[s]?).bind (·[c]?)

def RForm.role : RForm → RRole
  | .const => .plain
  | _ => .recursive

def typesOf (g : Nat) (own : List (Nat × Tree)) : Locals := (own.zipIdx.map fun y => (y.1, RRole.type (g, y.2))).reverse

def RICtor.locals (C : RICtor) (f : Nat) : Locals := (((C.fields.zip C.forms).map fun y => (y.1, y.2.role)).take f).reverse

namespace Skel

variable (S : Skel)

def former (Φ : Table) (g s : Nat) : Option Tree :=
  (S.insts[g]?).bind fun J => match Φ.decl J.head with
    | some (.block b) => (b.types[s]?).map fun t => .const t.name J.levels
    | _ => none

def raw (C : RCtor) : RICtor := ⟨C.fields.map Prod.fst, C.targets, C.forms⟩

def canon : Nat → Nat → Nat → Option RICtor
  | 0, s, c => (S.types[s]?).bind fun T => (T.ctors[c]?).map raw
  | g + 1, s, c => (S.insts[g]?).bind fun J => (J.ctors[s]?).bind fun Cs => Cs[c]?

def locals : Locals := typesOf 0 S.own ++ (S.params.map fun y => (y.1, RRole.param)).reverse

def Closes (Φ : Table) (L : Locals) (z : Nat × Tree → Option Tree) : Prop :=
  ∀ x r, (x, r) ∈ L → match r with
    | .type (g + 1, s) => ∃ C J, S.former Φ g s = some C ∧ S.insts[g]? = some J ∧ z x = some (C.apps J.params)
    | _ => z x = none

def Renames (K C : RICtor) : Prop :=
  ∃ z, (∀ (i : Nat) x y, K.fields[i]? = some x → C.fields[i]? = some y → swapAt z x = .atom y.1 y.2) ∧
    (∀ x ∈ S.params, swapAt z x.1 = .atom x.1.1 x.1.2) ∧ C.forms = K.forms.map (·.swap z) ∧
    K.fields.length = C.fields.length ∧ K.forms.length = K.fields.length ∧
    ∀ φ ∈ K.forms, φ.nums.Nodup ∧ ∀ y ∈ S.params.map Prod.fst ++ C.fields, ∀ u ∈ (Tree.atom y.1 y.2).atoms, u.1 ∉ φ.nums

structure InstAt (Φ : Table) (D : Set Name) (L : Locals) (g : Nat) (J : RInst) (Ds : List Tree) (o : OGroup) : Prop where
  block : ∃ b T, Φ.decl J.head = some (.block b) ∧ b.OpenAt J.levels Ds T ∧
    (∀ t ∈ b.types, ∃ g l, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l)) ∧
    o.own = T.own ∧ ∀ s c t, T.ctor s c = some t → ∃ C x, o.ctor s c = some C ∧
      o.own[s]? = some x ∧ OpensTo t C.fields.reverse ((Tree.atom x.1 x.2).apps C.targets)
  typed : ∃ s C, S.former Φ g s = some C ∧ ∀ w : World (theBlocks Φ), w.Sat (C.apps Ds) → w.IsTyped (C.apps Ds)
  has : ∀ t ∈ Ds, L.Has t
  consts : ∀ t ∈ Ds, t.consts Φ ⊆ D
  params : ∃ z, S.Closes Φ L z ∧ List.Forall₂ (fun t P => EqF (theBlocks Φ) (t.swap z) P ∧ S.locals.Has (t.swap z)) Ds J.params
  fixed : ∀ x ∈ o.own, L.Over RRole.Fixed x.2
  ext : L.Extends (typesOf (g + 1) o.own)
  forms : ∀ s c K C, S.canon (g + 1) s c = some K → o.ctor s c = some C → S.Renames K C

def GHolds (Φ : Table) (D : Set Name) : Nat → Locals → Nat → OGroup → Prop
  | 0, _, _, _ => False
  | depth + 1, L, g, o =>
    ∀ s c C, o.ctor s c = some C → C.forms.length = C.fields.length ∧
      (typesOf g o.own ++ L).Extends (C.locals C.fields.length) ∧
      (∀ (f : Nat) x φ, C.fields[f]? = some x → C.forms[f]? = some φ →
        φ.Holds (theBlocks Φ) D (S.former Φ) (fun g' Ds => ∃ J o', S.insts[g']? = some J ∧
          S.InstAt Φ D (typesOf g o.own ++ L) g' J Ds o' ∧ GHolds Φ D depth (typesOf g o.own ++ L) (g' + 1) o')
          (C.locals f ++ (typesOf g o.own ++ L)) x.2) ∧
      ∀ t ∈ C.targets, (C.locals C.fields.length ++ (typesOf g o.own ++ L)).Over RRole.Fixed t

noncomputable abbrev int (Φ : Table) {ζ : Sigs} (E : Env ζ) (pl : Place) (ℓ : Nat) : Interp ζ ℓ :=
  interp (theBlocks Φ) E pl (levelAt S.lps)

structure Parts (Φ : Table) (E : Env ζ) (pl : Place) (I : Inductive ζ ι) (vP : Val ζ ι.nlevels ι.nparams)
    (vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)) : Prop where
  lps : S.lps.length = ι.nlevels
  params : ReadsTele (S.int Φ E pl ι.nlevels) noVal (S.params.map Prod.fst).reverse vP I.params
  own : ReadsTele (S.int Φ E pl ι.nlevels) vP S.own.reverse vT I.types.fams
  level : S.level.eval (levelAt S.lps) = I.level
  types : S.types.length = ι.nsorts
  nctors : ∀ (s : Fin ι.nsorts) T, S.types[s.val]? = some T → T.ctors.length = ι.nctors s
  indices : ∀ (s : Fin ι.nsorts) T, S.types[s.val]? = some T →
    ∃ v', ReadsTele (S.int Φ E pl ι.nlevels) vP (T.indices.map Prod.fst).reverse v' (I.indices s)
  ctors : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) T C, S.types[s.val]? = some T → T.ctors[c.val]? = some C →
    ∃ v', ReadsTele (S.int Φ E pl ι.nlevels) vT (C.fields.map Prod.fst).reverse v' (I.types.tele s c _ le_rfl) ∧
      ReadsArgs (S.int Φ E pl ι.nlevels) v' C.targets (I.types.target s c) ∧
      ∀ (f : Fin (ι.nfields s c)) y, C.fields[f.val]? = some y → y.2.eval (levelAt S.lps) = I.types.fieldLevel s c f
  eta : ∀ s : Fin ι.nsorts, ι.eta s = S.eta.getD s.val false
  ninsts : S.insts.length = ι.ninsts
  insts : ∀ (g : Fin ι.ninsts) J, S.insts[g.val]? = some J → pl J.head = some (I.inst g).head.position ∧
    J.levels.map (·.eval (levelAt S.lps)) = List.ofFn (I.inst g).levels ∧
    ReadsArgs (S.int Φ E pl ι.nlevels) vT J.params (I.inst g).params

def ReadsForms (Φ : Table) (E : Env ζ) (pl : Place) (I : Inductive ζ ι) (vP : Val ζ ι.nlevels ι.nparams) : Prop :=
  ∀ (k : ι.Cls) (c : Fin ((ι.sigOf k.1).nctors k.2)), ∃ K, S.canon (clsNo k).1 k.2.val c.val = some K ∧
    K.forms.length = (ι.sigOf k.1).nfields k.2 c ∧ K.fields.length = (ι.sigOf k.1).nfields k.2 c ∧
    ∀ (f : Fin ((ι.sigOf k.1).nfields k.2 c)) φ w, K.forms[f.val]? = some φ → Pushed vP (K.fields.take f.val).reverse w →
      ReadsForm (S.int Φ E pl ι.nlevels) w φ (I.forms k.1 k.2 c f)

structure ReadsAt (Φ : Table) (E : Env ζ) (pl : Place) (I : Inductive ζ ι) (vP : Val ζ ι.nlevels ι.nparams)
    (vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)) : Prop extends S.Parts Φ E pl I vP vT where
  forms : S.ReadsForms Φ E pl I vP
  containers : ContainersFixed E I

def Reads (S : Skel) (Φ : Table) (E : Env ζ) (pl : Place) (x : Σ ι, Inductive ζ ι) : Prop :=
  ∃ vP vT, S.ReadsAt Φ E pl x.2 vP vT

end Skel

end Soulgem
