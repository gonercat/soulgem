module

public import Soulgem.Checker.Blocks.BlkForm
public import Soulgem.Checker.Blocks.BlkCells

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B]

section
variable (T : Nat → Option Tree) (b : Nat → Nat)

def roleAt (np i c : Nat) : RRole :=
  if c = 0 then (if i < np then .param else .plain) else if c = 1 then .recursive else .type (classOf c)

def boundAt (n p : Nat) : List Tree := (List.range n).map fun s => tmAt T (b (p + 16 * s + 6))

def typeCell (q : Nat) : Nat × Nat → Nat
  | (0, s) => b (q + 4) + 16 * s
  | (g + 1, s) => b (b (q + 7) + 16 * g + 4) + 16 * s

def ClassOk (q : Nat) : Nat × Nat → Prop
  | (0, s) => s < b (q + 3)
  | (g + 1, s) => g < b (q + 6) ∧ s < b (b (q + 7) + 16 * g + 3)

def closerAt (q r k i : Nat) : Tree :=
  match b (r + (k - 1 - i)) with
  | 0 | 1 => .bvar (i + (b (q + 1) + b (q + 3)) - k)
  | c => match classOf c with
    | (0, _) => .bvar (i + (b (q + 1) + b (q + 3)) - k)
    | (g + 1, s) => tmAt T (b (b (b (q + 7) + 16 * g + 6) + s))

end

def RecordOk (Φ : Table) (ps : List Name) (ls : List RawLevel) (J : DInst) : Prop :=
  ∃ b, Φ.decl J.head = some (.block b) ∧ b.nparams = J.params.length ∧ b.types.length = J.group.own.length ∧
    (∀ t ∈ b.types, ∃ r l, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (r, .sort l)) ∧
    (∀ (s : Nat) t A, b.types[s]? = some t → J.group.own[s]? = some A →
      (b.rest t.type).atoms = ∅ ∧ (∀ i, (b.rest t.type).reads i → i < J.params.length) ∧
        PutAt ps ls t.params J.levels (b.rest t.type) (argsAt J.params) A) ∧
    ∀ (s : Nat) t (c : Nat) k, b.types[s]? = some t → (b.ctorsOf t.name)[c]? = some k →
      ∃ G C, b.Splits k.params k.type G ∧ (J.group.ctors[s]?).bind (·[c]?) = some C ∧
        (∀ i, G.reads i → i < J.group.own.length + J.params.length) ∧ PutAt ps ls k.params J.levels G
          (argsAt (J.params.map (·.lift J.group.own.length 0) ++ (List.range J.group.own.length).map fun j => .bvar (J.group.own.length - 1 - j)))
          (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (J.group.own.length - 1 - s))).apps C.targets))

def HeadsOk (Φ : Table) (ps : List Name) (ls : List RawLevel) (J : DInst) (X : Nat → Tree) (nx : Nat → Nat) (level : RawLevel) : Prop :=
  ∃ b, Φ.decl J.head = some (.block b) ∧ b.params.length = J.levels.length ∧
    (∀ (s : Nat) t, b.types[s]? = some t → X s = (Tree.const t.name J.levels).apps J.params ∧ nx s = t.nindices) ∧
    ∃ (s : Nat) (t : IndType) (f : Tree) (l : RawLevel), b.types[s]? = some t ∧
      ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort l) ∧
      LevelEq (l.subst t.params (J.levels.map (·.subst ps ls))) (level.subst ps ls)

section
variable (B) (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat)

def EndSays (place : Nat → Nat → Prop) (w k r f : Nat) : Prop :=
  let d := k + b f
  let u := tmAt T (b (f + 2))
  let is := argsOf (b (f + 7)) u
  let args (x : Tree) (k' : Nat × Nat) : Prop := u = x.apps is ∧ is.length = b (f + 7) ∧ (∀ a ∈ is, OnlyAt b k r 2 d a) ∧
    ClassOk b q k' ∧ b (f + 7) = b (typeCell b q k' + 1)
  match b (f + 4) with
  | 0 => OnlyAt b k r 1 d u
  | 1 => b (f + 5) < k ∧ 2 ≤ b (r + b (f + 5)) ∧ args (.bvar (d - 1 - b (f + 5))) (classOf (b (r + b (f + 5))))
  | _ => args ((tmAt T (b (b (b (f + 8) + 6) + b (f + 6)))).lift (k - w + b f) 0) (b (f + 5) + 1, b (f + 6)) ∧ place (b (f + 8)) (b (f + 5))

structure FormSays (place : Nat → Nat → Prop) (w r f : Nat) (Γ : List Tree) (t : Tree) (m : Mem) (G : Ghost) : Prop where
  pis : ∀ j < b f, PiOk B ps us I T b Γ Γ.length r f t j m G
  last : Meets B ps us I (Γ ++ domsAt T b f (b f)) (restAt T b f t (b f)) (tmAt T (b (f + 2))) (lvAt T (b (f + 3))) m G
  kind : EndSays T b q place w Γ.length r f

structure CtorSays (place : Nat → Nat → Prop) (n s nx r u c : Nat) (Γ : List Tree) (m : Mem) (G : Ghost) : Prop where
  outer : ∀ i < Γ.length, b (b (c + 4) + i) = b (r + i)
  inner : ∀ i < b c, b (b (c + 4) + Γ.length + i) = if b (b (b (c + 2) + i)) = 0 ∧ b (b (b (c + 2) + i) + 4) = 0 then 0 else 1
  tele : TeleOk B ps us I T Γ u (teleAt T b (b (c + 1)) (b c)) m G
  result : SortedAt B ps us I (Γ ++ (teleAt T b (b (c + 1)) (b c)).map Prod.fst) (tmAt T (b (c + 3))) (lvAt T (b (c + 8))) m G
  level : u ≠ noBound → b (c + 8) = u
  target : tmAt T (b (c + 3)) = (Tree.bvar (b c + (n - 1 - s))).apps (argsOf nx (tmAt T (b (c + 3)))) ∧
    (argsOf nx (tmAt T (b (c + 3)))).length = nx ∧
    ∀ a ∈ argsOf nx (tmAt T (b (c + 3))), OnlyAt b (Γ.length + b c) (b (c + 4)) 2 (Γ.length + b c) a
  forms : ∀ i < b c, FormSays B ps us I T b q place Γ.length (b (c + 4)) (b (b (c + 2) + i))
    (Γ ++ ((teleAt T b (b (c + 1)) (b c)).map Prod.fst).take i) (tmAt T (b (b (c + 1) + 2 * i))) m G

structure PlaceSays (group : (n p r u : Nat) → List Tree → Mem → Ghost → Prop) (r : Nat) (Γ : List Tree) (m : Mem) (G : Ghost)
    (K g : Nat) : Prop where
  inst : g < b (q + 6) ∧ b K = b (b (q + 7) + 16 * g) ∧ b (K + 1) = b (b (q + 7) + 16 * g + 1) ∧ b (K + 3) = b (b (q + 7) + 16 * g + 3)
  record : RecordOk Φ ps us (instAt T b K)
  heads : HeadsOk Φ ps us (instAt T b K) (fun s => tmAt T (b (b (K + 6) + s))) (fun s => b (b (K + 4) + 16 * s + 1)) (lvAt T (b (q + 5)))
  typed : 0 < b (K + 3) ∧ Lies (tmAt T (b (b (K + 6)))) Γ.length ∧ (Owed m G B → TypedIn B ps us Γ (tmAt T (b (b (K + 6))))) ∧
    Sees B m G I (tmAt T (b (b (K + 6))))
  params : ∀ i < b (K + 1), Spelt (((tmAt T (b (b (K + 2) + i))).put (closerAt T b q r Γ.length) 0).instL ps us)
    ((tmAt T (b (b (b (q + 7) + 16 * g + 2) + i))).instL ps us)
  own : ∀ s < b (K + 3), tmAt T (b (b (K + 4) + 16 * s + 6)) = (tmAt T (b (b (K + 4) + 16 * s))).lift s 0 ∧
    OnlyAt b Γ.length r 2 Γ.length (tmAt T (b (b (K + 4) + 16 * s))) ∧
    SortedAt B ps us I (Γ ++ (boundAt T b (b (K + 3)) (b (K + 4))).take s) (tmAt T (b (b (K + 4) + 16 * s + 6)))
      (lvAt T (b (b (K + 4) + 16 * s + 8))) m G
  small : b (K + 3) < 2 ^ 16
  above : b (q + 1) + b (q + 3) ≤ Γ.length
  forms : (instAt T b K).forms = liftForms (Γ.length - (b (q + 1) + b (q + 3))) (instAt T b (b (q + 7) + 16 * g)).forms
  outer : ∀ i < Γ.length, b (b (K + 5) + i) = b (r + i)
  inner : ∀ s < b (K + 3), b (b (K + 5) + Γ.length + s) = codeOf (g + 1) s
  group : group (b (K + 3)) (b (K + 4)) (b (K + 5)) noBound (Γ ++ boundAt T b (b (K + 3)) (b (K + 4))) m G

def GroupSays : Nat → (n p r u : Nat) → List Tree → Mem → Ghost → Prop
  | 0, _, _, _, _, _, _, _ => False
  | depth + 1, n, p, r, u, Γ, m, G => ∀ s < n, ∀ c < b (p + 16 * s + 3),
    let c := b (p + 16 * s + 4) + 16 * c
    CtorSays B ps us I T b q (PlaceSays B ps us I T b q (GroupSays depth) (b (c + 4)) Γ m G) n s (b (p + 16 * s + 1)) r u c Γ m G

def paramsAt : List Tree := (teleAt T b (b (q + 2)) (b (q + 1))).map Prod.fst

def baseAt : List Tree := paramsAt T b q ++ boundAt T b (b (q + 3)) (b (q + 4))

structure BlockSays (m : Mem) (G : Ghost) : Prop where
  level : ∃ l, T (b (q + 5)) = some (.sort l) ∧ l.levelsIn ps = true
  params : TeleOk B ps us I T ([]) noBound (teleAt T b (b (q + 2)) (b (q + 1))) m G
  small : b (q + 3) < 2 ^ 16
  types : ∀ s < b (q + 3), let p := b (q + 4) + 16 * s
    TeleOk B ps us I T (paramsAt T b q) noBound (teleAt T b (b (p + 2)) (b (p + 1))) m G ∧
    tmAt T (b p) = ((teleAt T b (b (p + 2)) (b (p + 1))).map Prod.fst).foldr .pi (.sort (lvAt T (b (q + 5)))) ∧
    tmAt T (b (p + 6)) = (tmAt T (b p)).lift s 0 ∧
    SortedAt B ps us I (paramsAt T b q ++ (boundAt T b (b (q + 3)) (b (q + 4))).take s) (tmAt T (b (p + 6))) (lvAt T (b (p + 8))) m G
  stored : ∀ s < b (q + 3), (T (b (b (q + 4) + 16 * s))).isSome = true
  outer : ∀ i < b (q + 1), b (b (q + 8) + i) = 0
  inner : ∀ s < b (q + 3), b (b (q + 8) + b (q + 1) + s) = codeOf 0 s
  own : ∃ depth, GroupSays B ps us I T b q depth (b (q + 3)) (b (q + 4)) (b (q + 8)) (b (q + 5)) (baseAt T b q) m G
  insts : ∀ g < b (q + 6), ∃ depth, PlaceSays B ps us I T b q (GroupSays B ps us I T b q depth) (b (q + 8)) (baseAt T b q) m G
    (b (q + 7) + 16 * g) g
  eta : ∀ s < b (q + 3), let p := b (q + 4) + 16 * s
    b (p + 5) ≠ 0 → b (p + 3) = 1 ∧ b (p + 1) = 0 ∧ (∀ i < b (b (p + 4)),
        OnlyAt b (b (q + 1) + 1 + i) (b (b (p + 4) + 4)) 1 (b (q + 1) + 1 + i) (tmAt T (b (b (b (p + 4) + 1) + 2 * i)))) ∧ (∀ φ ∈ ctorForms T b (b (p + 4)), φ = .const) ∧
      ∀ l ∈ levelsAt T b (b (p + 4)), LevelLe (l.subst ps us) ((lvAt T (b (q + 5))).subst ps us)

end

end Soulgem.R.Blk
