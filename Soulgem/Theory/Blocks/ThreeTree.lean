import Soulgem.Theory.Blocks.ThreeList

/-! The mutual types of the sample file. -/

namespace Soulgem.Three

open Metalean

variable {ζ : Sigs}

@[reducible] def treeCtors : Fin 2 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

@[reducible] def treeFields : (s : Fin 2) → Fin (treeCtors s) → Nat
  | ⟨0, _⟩, _ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 2

@[reducible] def treeSig (r : Bool := true) : IndSig := .mk 1 1 ⟨2, fun _ => 0, treeCtors, treeFields⟩ (fun _ => false) (fun s => r && s.val == 0) r (ninsts := 0) nofun

@[reducible] def treeType : (s : Fin 2) → (c : Fin (treeCtors s)) → (f : Fin (treeFields s c)) → Expr ζ 1 (3 + f.val)
  | ⟨0, _⟩, _, ⟨0, _⟩ => .var (0 : Fin 3)
  | ⟨0, _⟩, _, ⟨1, _⟩ => .var (2 : Fin 4)
  | ⟨1, _⟩, ⟨0, _⟩, f => f.elim0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .var (1 : Fin 3)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => .var (2 : Fin 4)

abbrev kT : treeSig.Cls := ⟨none, (0 : Fin 2)⟩
abbrev kF : treeSig.Cls := ⟨none, (1 : Fin 2)⟩

@[reducible] def treeForm {r : Bool} {m : Nat} : (s : Fin 2) → (c : Fin (treeCtors s)) → (f : Fin (treeFields s c)) →
    Form ζ 1 (treeSig r).ar (m + f.val)
  | ⟨0, _⟩, _, ⟨0, _⟩ => .const
  | ⟨0, _⟩, _, ⟨1, _⟩ => .recur ⟨none, (1 : Fin 2)⟩ fun i : Fin 0 => i.elim0
  | ⟨1, _⟩, ⟨0, _⟩, f => f.elim0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .recur ⟨none, (0 : Fin 2)⟩ fun i : Fin 0 => i.elim0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => .recur ⟨none, (1 : Fin 2)⟩ fun i : Fin 0 => i.elim0

@[reducible] def treeI (r : Bool := true) : Inductive ζ (treeSig r) where
  params := .snoc .nil (.sort lv)
  types := {
    indices _ := .nil
    level := lv
    fieldLevel _ _ _ := lv
    type := treeType
    target _ _ := nofun }
  inst := nofun
  forms
    | none => treeForm
    | some g => g.elim0

theorem tree_typed (E : Env ζ) : ∀ s c f, E[(treeI (ζ := ζ)).ctx ++ (treeI (ζ := ζ)).types.tele s c f.val f.isLt.le] ⊢
    (treeI (ζ := ζ)).types.type s c f : .sort ((treeI (ζ := ζ)).types.fieldLevel s c f)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => var_lv (0 : Fin 3) rfl
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => var_lv (2 : Fin 4) rfl
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => var_lv (1 : Fin 3) rfl
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => var_lv (2 : Fin 4) rfl

theorem tree_pos {r : Bool} {E : Env ζ} {n : Nat} {Γ : Ctx ζ 1 0 n} {R : Roles ζ (treeSig r) n} (x : Var n) (s : Fin 2)
    (hx : Γ.get x = .sort lv) (hR : R x = .type ⟨none, s⟩) :
    (treeI r).Pos E (typing E) Γ R (.var x) lv (.recur ⟨none, s⟩ fun i : Fin 0 => i.elim0) :=
  Inductive.Pos.type (I := treeI r) x ⟨none, s⟩ (fun i : Fin 0 => i.elim0) (var_lv x hx) hR fun i : Fin 0 => i.elim0

theorem tree_wf (E : Env ζ) (r : Bool := true) : InductiveWF E (treeI (ζ := ζ) r) where
  params := Tele.Forall.nil.snoc ⟨_, .sortDF⟩
  indices _ := .nil
  fields := tree_typed E
  levelOK _ _ _ := .inr le_rfl
  targets _ _ i := Fin.elim0 i
  insts g := g.elim0
  levels g := g.elim0
  positive
    | some g => g.elim0
    | none => .mk treeForm (fun
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => .const (.var (0 : Fin 3)) (var_lv (0 : Fin 3) rfl)
            ⟨1, fun _ => (0 : Fin 3), .var 0, rfl, fun _ => trivial⟩
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => tree_pos (2 : Fin 4) 1 rfl rfl
        | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => tree_pos (1 : Fin 3) 0 rfl rfl
        | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => tree_pos (2 : Fin 4) 1 rfl rfl)
        (fun _ _ i => Fin.elim0 i) (fun
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => .const
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => .recur fun i : Fin 0 => i.elim0
        | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .recur fun i : Fin 0 => i.elim0
        | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => .recur fun i : Fin 0 => i.elim0)
  eta _ h := nomatch h

section
variable (E : Env ζ) (pl : Place)

abbrev withTree : Env (.snoc ζ (.inductive treeSig)) := E.snoc (.inductive treeI)
abbrev plTree : Place := Function.update pl `Three.Tree (some E.size)

theorem tree_home : treeRaw.names.map table.home = treeRaw.names.map fun _ => `Three.Tree := by krfl

theorem covers_tree : PlacedIn table (withTree E) (plTree E pl)
    fun i => if i = (Head.here (ζ := ζ) (sig := .inductive treeSig)).position then some treeRaw else none :=
  .one (c₀ := `Three.Tree) (by krfl) (by
    unfold plTree; rw [Function.update_self, E.size_eq]; rfl) tree_home
    fun _ _ _ => by rw [Env.get_here]; exact ⟨rfl, .inl one_le⟩

end

variable {E : Env ζ} {pl : Place}

set_option maxRecDepth 20000 in
theorem tree_at (hW : EnvWF E) (hs : Short E) :
    ReadsAt table (withTree E) (plTree E pl) treeRaw (.here : Head _ (.inductive treeSig)) := by
  have hE := hW.snoc (.inductive (tree_wf E))
  have hC := covers_tree E pl
  cases hs <;> exact {
    shape := {
      levels := rfl
      nparams := rfl
      types := rfl
      nested := by krfl
      isRec := by decide +kernel
      ctors
        | ⟨0, _⟩, _, rfl => ⟨rfl, by krfl, fun
          | ⟨0, _⟩, k, hk => by
            obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some treeRaw.ctors[0] = _).trans hk)
            exact ⟨rfl, _, [.bvar 2], rfl⟩⟩
        | ⟨1, _⟩, _, rfl => ⟨rfl, by krfl, fun
          | ⟨0, _⟩, k, hk => by
            obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some treeRaw.ctors[1] = _).trans hk)
            exact ⟨rfl, _, [.bvar 0], rfl⟩
          | ⟨1, _⟩, k, hk => by
            obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some treeRaw.ctors[2] = _).trans hk)
            exact ⟨rfl, _, [.bvar 2], rfl⟩⟩ }
    flags
      | ⟨0, _⟩, _, rfl => ⟨rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl, fun _ _ => by rw [Env.get_here]; exact le_rfl⟩, nofun, fun _ => .inl (by rw [Env.get_here]; exact one_le), by rw [Env.get_here]; exact fun h => absurd h lv_ne⟩
      | ⟨1, _⟩, _, rfl => ⟨rfl, rfl, rfl, nofun, nofun, nofun, fun _ => .inl (by rw [Env.get_here]; exact one_le), by rw [Env.get_here]; exact fun h => absurd h lv_ne⟩
    typed := hC.members hE rfl [.type (0 : Fin 2), .type (1 : Fin 2), .ctor (0 : Fin 2) (0 : Fin 1),
        .ctor (1 : Fin 2) (0 : Fin 2), .ctor (1 : Fin 2) (1 : Fin 2), .recr kT, .recr kF]
      (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩
        (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ .nil)))))))
    recs := by
      have m0 : treeRaw.recs[0] ∈ treeRaw.recs := List.getElem_mem _
      have m1 : treeRaw.recs[1] ∈ treeRaw.recs := List.getElem_mem _
      refine List.forall_mem_cons.mpr ⟨⟨kT, by krfl, rfl, by krfl, by krfl, rfl, ?_, nofun, .inl rfl, ?_⟩,
        List.forall_mem_singleton.mpr ⟨kF, by krfl, rfl, by krfl, by krfl, rfl, ?_, nofun, .inl rfl, ?_⟩⟩
      · exact hC.major_of hE (x := listLevels) rfl m0 rfl (by krfl) [.param `u] [.bvar 5]
          (by krfl) (by krfl) (by krfl) holds
      · refine Rules.cons ⟨by decide, ?_⟩ Rules.nil
        exact hC.rule hE (x := listLevels) rfl m0 kT (0 : Fin 1) (by krfl) rfl rfl (by krfl) holds
      · exact hC.major_of hE (x := listLevels) rfl m1 rfl (by krfl) [.param `u] [.bvar 5]
          (by krfl) (by krfl) (by krfl) holds
      · refine Rules.cons ⟨by decide, ?_⟩ (Rules.cons ⟨by decide, ?_⟩ Rules.nil)
        · exact hC.rule hE (x := listLevels) rfl m1 kF (0 : Fin 2) (by krfl) rfl rfl (by krfl) holds
        · exact hC.rule hE (x := listLevels) rfl m1 kF (1 : Fin 2) (by krfl) rfl rfl (by krfl) holds }

set_option maxRecDepth 20000 in
abbrev treeCs : List (List Tree) :=
  [[.pi (.bvar 0) (.pi (at1 `Three.Forest 1) (at1 `Three.Tree 2))],
    [at1 `Three.Forest 0, .pi (at1 `Three.Tree 0) (.pi (at1 `Three.Forest 1) (at1 `Three.Forest 2))]]

theorem tree_unnests : treeRaw.Unnests (table.recordAt pl) [] treeCs := by
  obtain ⟨g, hg⟩ := split_at (recordAt_of (pl := pl) (n := `Three.Tree) (r := treeRaw) (by krfl))
  have h2 := recordAt_of (pl := pl) (n := `Three.Forest) (r := treeRaw) (by krfl)
  rw [hg] at h2 ⊢
  obtain ⟨g', hg'⟩ := split_at ((ite_eq_right (by decide)).symm.trans h2)
  rw [hg', show table.home `Three.Forest = table.home `Three.Tree by krfl]
  cases (pl (table.home `Three.Tree)).isSome <;> exact ⟨2, by krfl⟩

theorem tree_flat : flatOf treeSig treeSig.types = treeSig.flat :=
  IndSig.eq_flat rfl rfl (by decide +kernel)
    (fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl) (fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, ⟨1, _⟩, _ => fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl rfl

theorem tree_reads (hE : EnvWF E) (hs : Short E) : Reads table E pl `Three.Tree treeRaw ⟨treeSig, treeI⟩ where
  head := by krfl
  eqName h := absurd (congrArg IndSig.nparams h) (by decide : (1 : Nat) ≠ 2)
  exact := {
    params
      | _, rfl => ⟨_, _, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
    types
      | ⟨0, _⟩, _, rfl | ⟨1, _⟩, _, rfl =>
        ⟨_, _, .sort lv, rfl, readAt_known (K := []) nofun (by krfl) (by krfl), .ofDefEq .sortDF⟩
    spelled
      | ⟨0, _⟩, _, _, _, rfl, h | ⟨1, _⟩, _, _, _, rfl, h => by cases h; exact ⟨readAt_known (K := []) nofun (by krfl) (by krfl), by krfl⟩
    ctors
      | ⟨0, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some treeRaw.ctors[0] = _).trans hk)
        exact ⟨_, _, .snoc .nil (.sort lv), rfl, readAt_known (K := []) nofun (by krfl) (by krfl),
          readAt_known (K := []) nofun (by krfl) (by krfl)⟩
      | ⟨1, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some treeRaw.ctors[1] = _).trans hk)
        exact ⟨_, _, .snoc .nil (.sort lv), rfl, readAt_known (K := []) nofun (by krfl) (by krfl),
          readAt_known (K := []) nofun (by krfl) (by krfl)⟩
      | ⟨1, _⟩, ⟨1, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some treeRaw.ctors[2] = _).trans hk)
        exact ⟨_, _, .snoc .nil (.sort lv), rfl, readAt_known (K := []) nofun (by krfl) (by krfl),
          readAt_known (K := []) nofun (by krfl) (by krfl)⟩ }
  unnested := by
    refine unnested_of (G := treeSig.types) (L := []) tree_flat (treeI false) (table_plain _ (by krfl)) ⟨by krfl, rfl, by krfl⟩ tree_unnests ⟨rfl, fun g => g.elim0⟩ (tree_wf E false) rfl rfl ?_ ?_ ?_ ?_ nofun
    · exact fun
        | ⟨0, _⟩, t, h => by
          obtain rfl : _ = t := Option.some.inj ((show _ = some _ by krfl : some ((`Three.Tree, .sort (.succ (.param `u))) : Name × Tree) = _).trans h)
          exact ⟨_, readAt_known (K := []) nofun (by krfl) (by krfl), .single ⟨_, .sortDF⟩⟩
        | ⟨1, _⟩, t, h => by
          obtain rfl : _ = t := Option.some.inj ((show _ = some _ by krfl : some ((`Three.Forest, .sort (.succ (.param `u))) : Name × Tree) = _).trans h)
          exact ⟨_, readAt_known (K := []) nofun (by krfl) (by krfl), .single ⟨_, .sortDF⟩⟩
    · exact fun
        | ⟨0, _⟩, ⟨0, _⟩ => ⟨_, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
        | ⟨1, _⟩, ⟨0, _⟩ => ⟨_, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
        | ⟨1, _⟩, ⟨1, _⟩ => ⟨_, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
    · exact fun
        | ⟨0, _⟩, ⟨0, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
        | ⟨0, _⟩, ⟨0, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _ => by krfl
        | ⟨1, _⟩, ⟨1, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _, _, f', _ => f'.elim0
        | ⟨1, _⟩, ⟨1, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _ => by krfl
        | ⟨1, _⟩, ⟨1, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _ => by krfl
    · exact fun
        | ⟨0, _⟩, ⟨0, _⟩ => .field (.var _) (.field (.var _) (.result (k := 0) (is := nofun) (by decide : 1 ≤ 1) nofun))
        | ⟨1, _⟩, ⟨0, _⟩ => .result (k := 0) (is := nofun) (by decide : 1 ≤ 2) nofun
        | ⟨1, _⟩, ⟨1, _⟩ => .field (.var _) (.field (.var _) (.result (k := 0) (is := nofun) (by decide : 1 ≤ 2) nofun))
  containers := fun g => g.elim0
  at_ := tree_at hE hs
  std := not_std _ (by decide +kernel)

end Soulgem.Three
