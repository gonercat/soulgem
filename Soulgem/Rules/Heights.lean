module

public import Soulgem.Rules.Cost
public import Soulgem.Rules.ThreeAxioms

/-! What it means that the derivations behind an environment stay within the heights `H` of its constants. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)

theorem consts_cons {d : Decl} {E : Env} : Env.consts (d :: E) = d.consts ++ E.consts := rfl

theorem typesEnv_consts {E : Env} {B : Block} : (Block.typesEnv E B).consts = B.typeConsts ++ E.consts := by
  simp only [Block.typesEnv, Env.consts, List.flatMap_append, List.flatMap_map, Decl.consts]
  exact congrArg (· ++ _) (List.flatMap_singleton' B.typeConsts)

theorem mem_typesEnv {E : Env} {B : Block} {d : Decl} (hd : d ∈ Block.typesEnv E B) : d ∈ E ∨ d.projections = [] ∧ d.eqns = [] ∧ d.proofProjections = [] :=
  (List.mem_append.1 hd).elim (fun h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact .inr ⟨rfl, rfl, rfl⟩) .inl

theorem typesEnv_rest {E : Env} {B : Block} :
    (Block.typesEnv E B).eqns = E.eqns ∧ (Block.typesEnv E B).projections = E.projections ∧ (Block.typesEnv E B).proofProjections = E.proofProjections := by
  unfold Block.typesEnv
  induction B.typeConsts with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih => exact ih

theorem typesEnv_old {E : Env} {B : Block} {d : Decl} (h : ∀ c n A, d ≠ .axiom c n A) (hd : d ∈ Block.typesEnv E B) : d ∈ E :=
  (List.mem_append.1 hd).resolve_left fun hd => by obtain ⟨c, _, e⟩ := List.mem_map.1 hd; exact h _ _ _ e.symm

/-- The older rules admit every block that the newer ones admit. -/
theorem _root_.LeanRules.Block.OK.older_true {o : Bool} {E : Env} {B : Block} (h : B.OK o E) : B.OK true E :=
  { h with
    largeElim := fun hl => (h.largeElim hl).imp_right fun h => ⟨rfl, h.2⟩ }

/-- The derivations of the rule for blocks stay within the budget `m`. -/
structure BlockCost (H : Name → Nat) (m : Nat) (E : Env) (B : Block) : Prop where
  level : Within B.level (m + 1)
  params : TeleB H m E B.univs [] B.params
  indices : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → TeleB H m E B.univs B.params.reverse f.indices
  field : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ (k : Nat) (c : Ctor), f.ctors[k]? = some c → ∀ (p : Nat) (a : Field),
    c.fields[p]? = some a → (HTb H m E B.univs (B.ctorCtx c p) a.type (.sort a.level) ∧ Within a.level (m + 1)) ∧
    (a.recur = none → ∃ A : Term, DEb H m E B.univs (B.ctorCtx c p) a.type (A.shift B.fams.length p)) ∧
    ∀ γ j is, a.recur = some (γ, j, is) → DEb H m E B.univs (B.ctorCtx c p) a.type (B.occurrence p γ j is)
  target : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ (k : Nat) (c : Ctor), f.ctors[k]? = some c →
    HTb H m E B.univs (B.ctorCtx c c.fields.length) (B.occurrence c.fields.length [] j c.indices) (.sort B.level)

/-- `Block.Follows` with `Conv` for conversion. -/
abbrev FollowsBy (Conv : Ctx → Term → Term → Prop) (B B₀ : Block) (ls : List Level) (Ds : List Term) : Prop :=
  ∀ f ∈ B.nested, ∀ g ∈ B₀.fams, B.Instance B₀ ls Ds f g →
    ∀ (i : Nat) c, f.ctors[i]? = some c → ∀ c₀, g.ctors[i]? = some c₀ →
      ∀ (p : Nat) a, c.fields[p]? = some a → ∀ a₀, c₀.fields[p]? = some a₀ →
        ∀ r, a.recur = some r → ∀ h, B.fams[r.2.1]? = some h → Block.HasOwn B₀ ls Ds (h.at B h.name) →
          ∃ γ₀ j₀ is₀ h₀, a₀.recur = some (γ₀, j₀, is₀) ∧ B₀.fams[j₀]? = some h₀ ∧ B.Instance B₀ ls Ds h h₀ ∧
            Conv (B.ctorCtx c p) a.type (B.occurrence p (γ₀.mapIdx fun i => Term.instAt ls Ds (p + i)) r.2.1
              (is₀.map (Term.instAt ls Ds (p + γ₀.length))))

theorem followsBy_iff {E : Env} {B B₀ : Block} {ls : List Level} {Ds : List Term} :
    B.Follows E B₀ ls Ds ↔ FollowsBy (DefEq (Block.typesEnv E B) B.univs) B B₀ ls Ds :=
  ⟨fun h f hf g hg hi i c hc c₀ hc₀ p a ha a₀ ha₀ ⟨γ, j, is⟩ hr h' => h f hf g hg hi i c c₀ hc hc₀ p a a₀ ha ha₀ γ j is h' hr,
    fun h f hf g hg hi i c c₀ hc hc₀ p a a₀ ha ha₀ γ j is h' hr => h f hf g hg hi i c hc c₀ hc₀ p a ha a₀ ha₀ (γ, j, is) hr h'⟩

section
variable {Conv : Ctx → Term → Term → Prop} {P Q : (Ctx → Term → Term → Prop) → Prop} {α : Type}

/-- `P` follows from finitely many conversions that hold. -/
def Finite (Conv : Ctx → Term → Term → Prop) (P : (Ctx → Term → Term → Prop) → Prop) : Prop :=
  ∃ L : List (Ctx × Term × Term), (∀ x ∈ L, Conv x.1 x.2.1 x.2.2) ∧ ∀ C, (∀ x ∈ L, C x.1 x.2.1 x.2.2) → P C

theorem Finite.all_mem {P : α → (Ctx → Term → Term → Prop) → Prop} : {l : List α} → (∀ a ∈ l, Finite Conv (P a)) → Finite Conv fun C => ∀ a ∈ l, P a C
  | [], _ => ⟨[], nofun, fun _ _ => nofun⟩
  | a :: l, h =>
    let ⟨L, h1, h2⟩ := h a (.head _)
    let ⟨L', h3, h4⟩ := all_mem fun b hb => h b (.tail _ hb)
    ⟨L ++ L', fun x hx => (List.mem_append.1 hx).elim (h1 x) (h3 x), by simp_all⟩

theorem Finite.mono (h : Finite Conv P) (f : ∀ C, P C → Q C) : Finite Conv Q :=
  let ⟨L, h1, h2⟩ := h; ⟨L, h1, fun C hC => f C (h2 C hC)⟩

theorem Finite.imp {p : Prop} (h : p → Finite Conv P) : Finite Conv fun C => p → P C := by
  by_cases hp : p
  · exact (h hp).mono fun _ h _ => h
  · exact ⟨[], nofun, fun _ _ h => absurd h hp⟩

theorem Finite.all_some {P : α → (Ctx → Term → Term → Prop) → Prop} {o : Option α} (h : ∀ a, o = some a → Finite Conv (P a)) :
    Finite Conv fun C => ∀ a, o = some a → P a C := by
  cases o with
  | none => exact ⟨[], nofun, fun _ _ => nofun⟩
  | some a => exact (h a rfl).mono fun _ h _ e => by cases e; exact h

theorem Finite.all_getElem? {P : Nat → α → (Ctx → Term → Term → Prop) → Prop} {l : List α} (h : ∀ i a, l[i]? = some a → Finite Conv (P i a)) :
    Finite Conv fun C => ∀ i a, l[i]? = some a → P i a C :=
  (all_mem (l := l.zipIdx) (P := fun x => P x.2 x.1) fun _ hx => h _ _ (List.mk_mem_zipIdx_iff_getElem?.1 hx)).mono
    fun _ h i a ha => h (a, i) (List.mk_mem_zipIdx_iff_getElem?.2 ha)

theorem FollowsBy.finite {B B₀ : Block} {ls : List Level} {Ds : List Term} (h : FollowsBy Conv B B₀ ls Ds) :
    Finite Conv fun C => FollowsBy C B B₀ ls Ds := by
  refine .all_mem fun f hf => .all_mem fun g hg => .imp fun hi => .all_getElem? fun i c hc => .all_some fun c₀ hc₀ =>
    .all_getElem? fun p a ha => .all_some fun a₀ ha₀ => .all_some fun r hr => .all_some fun h' hh => .imp fun ho => ?_
  obtain ⟨γ₀, j₀, is₀, h₀, h1, h2, h3, h4⟩ := h f hf g hg hi i c hc c₀ hc₀ p a ha a₀ ha₀ r hr h' hh ho
  exact ⟨[(_, _, _)], fun x hx => by cases List.mem_singleton.1 hx; exact h4,
    fun C hC => ⟨γ₀, j₀, is₀, h₀, h1, h2, h3, hC _ (.head _)⟩⟩

theorem FollowsBy.mono {C : Ctx → Term → Term → Prop} (hC : ∀ Γ t t', Conv Γ t t' → C Γ t t') {B B₀ : Block} {ls : List Level} {Ds : List Term}
    (h : FollowsBy Conv B B₀ ls Ds) : FollowsBy C B B₀ ls Ds :=
  let ⟨_, h1, h2⟩ := h.finite; h2 _ fun x hx => hC _ _ _ (h1 x hx)
end

/-- The heights for a block: `t` for its types, that of `blockKey B` for its constructors and recursors. -/
structure BlockCosts (H : Name → Nat) (t : Nat) (E : Env) (B : Block) : Prop extends BlockCost H t E B where
  types : ∀ f ∈ B.own, t ≤ H f.name
  le : t ≤ H (blockKey B)
  rest : ∀ c ∈ B.ctorConsts ++ B.recConsts, H (blockKey B) ≤ H c.name
  nested : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → B.own.length ≤ j → ∀ ls Ds, f.outer = some (ls, Ds) →
    (∀ B₀, .induct B₀ ∈ E → f.name ∈ B₀.names → Fits (H f.name) (H (blockKey B)) ls ∧ Fits (H (blockKey B₀)) (H (blockKey B)) ls) ∧
      HTb H (H (blockKey B)) (Block.typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f) ∧
      ∃ B₀, .induct B₀ ∈ E ∧ f.name ∈ B₀.names ∧ FollowsBy (DEb H (H (blockKey B)) (Block.typesEnv E B) B.univs) B B₀ ls Ds

/-- The blocks that the axioms and quotients speak about have height at most `m`. -/
structure Below (H : Name → Nat) (E : Env) (m : Nat) : Prop where
  eq : .induct eqBlock ∈ E → H `Eq.rec ≤ m
  iff : Declares E iffBlock → H `Iff.rec ≤ m
  nonempty : Declares E nonemptyBlock → H `Nonempty.rec ≤ m

/-- The derivations behind a declaration that is added to `E`. -/
def DeclCosts (H : Name → Nat) (E : Env) : Decl → Prop
  | .axiom c n A => (∃ l, HTb H (H c) E n [] A (.sort l) ∧ Within l (H c + 1)) ∧ Below H E (H c)
  | .def c n A e | .opaque c n A e | .theorem c n A e => HTb H (H c) E n [] e A
  | .quot o => Below H E (H `Quot) ∧ ∀ c ∈ Quot.consts o, H `Quot ≤ H c.name
  | .induct B => ∃ t, BlockCosts H t E B
  | .proofProjs _ => True

/-- The three blocks lie below every axiom and below the quotients. -/
def Lows (H : Name → Nat) : Env → Prop
  | [] => True
  | .axiom c _ _ :: E => Below H E (H c) ∧ Lows H E
  | .quot _ :: E => Below H E (H `Quot) ∧ Lows H E
  | _ :: E => Lows H E

def Costs (H : Name → Nat) : Env → Prop
  | [] => True
  | d :: E => DeclCosts H E d ∧ Costs H E

end OwnTheory
