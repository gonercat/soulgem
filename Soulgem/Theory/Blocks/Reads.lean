module

public import Soulgem.Theory.Blocks.Unnest

@[expose] public section

namespace Soulgem

variable (Φ : Table)

def RawBlock.recursive (b : RawBlock) : Prop :=
  ∃ k ∈ b.ctors, ∃ x, k.type.cut (b.nparams + k.nfields) = some x ∧ ∃ t ∈ b.types, t.name ∈ x.1.names

instance Option.decExistsSome {α : Type} {P : α → Prop} [DecidablePred P] : ∀ o : Option α, Decidable (∃ x, o = some x ∧ P x)
  | none => .isFalse nofun
  | some a => decidable_of_iff (P a) ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => Option.some.inj e ▸ h⟩

instance (b : RawBlock) : Decidable b.recursive := inferInstanceAs (Decidable (∃ k ∈ b.ctors, _))

def Tree.own (Ss ps : List Name) (np d : Nat) (t : Tree) : Tree :=
  match (List.range Ss.length).find? fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d) with
  | some i => .atom i (.sort .zero)
  | none => match t with
    | app f a => .app (f.own Ss ps np d) (a.own Ss ps np d)
    | lam A b => .lam (A.own Ss ps np d) (b.own Ss ps np (d + 1))
    | pi A b => .pi (A.own Ss ps np d) (b.own Ss ps np (d + 1))
    | letE A v b => .letE (A.own Ss ps np d) (v.own Ss ps np d) (b.own Ss ps np (d + 1))
    | proj S i e => .proj S i (e.own Ss ps np d)
    | t => t

def Table.recordAt (pl : Place) (a : Name) : Option RawBlock :=
  if (pl (Φ.home a)).isSome then
    match Φ.decl (Φ.home a) with
    | some (.block b) => if a ∈ b.typeNames then some b else none
    | _ => none
  else none

variable {Φ}

theorem Table.names_nodup {c : Name} {b : RawBlock} (h : Φ.decl c = some (.block b)) : b.names.Nodup :=
  (List.nodup_flatMap.mp Φ.nodup).1 _ (Φ.mem_of_decl h)

end Soulgem
