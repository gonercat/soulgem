import Soulgem.Theory.Blocks.ThreeTree

/-! The nested type of the sample file, and the laws of the translation for this file. -/

namespace Soulgem.Three

open Metalean

variable {ζ : Sigs}

@[reducible] def roseSig : IndSig :=
  .mk 1 1 ⟨1, fun _ => 0, fun _ => 1, fun _ _ => 2⟩ (fun _ => false) (fun _ => true) true (ninsts := 1) fun _ => listSig

abbrev kR : roseSig.Cls := ⟨none, (0 : Fin 1)⟩
abbrev kL : roseSig.Cls := ⟨some (0 : Fin 1), (0 : Fin 1)⟩

abbrev σ₀ : Fin 1 → Level 1 := argLevels [.param 0] rfl

@[reducible] def listAt (η : Head ζ (.inductive listSig)) {n : Nat} (e : Expr ζ 1 n) : IndArgs ζ 1 n listSig :=
  ⟨η, σ₀, fun _ => e⟩

abbrev listRose (E : Env ζ) (η : Head ζ (.inductive listSig)) : Expr ζ 1 3 :=
  .app ((η.formerTerm E (0 : Fin 1)){σ₀}.wkClosed) (.var (1 : Fin 3))

@[reducible] def roseForm {m : Nat} : (f : Fin 2) → Form ζ 1 roseSig.ar (m + f.val)
  | ⟨0, _⟩ => .const
  | ⟨1, _⟩ => .recur kL fun i : Fin 0 => i.elim0

@[reducible] def roseListForm {m : Nat} : (c : Fin 2) → (f : Fin (listFields c)) → Form ζ 1 roseSig.ar (m + f.val)
  | ⟨0, _⟩, f => f.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => .recur kR fun i : Fin 0 => i.elim0
  | ⟨1, _⟩, ⟨1, _⟩ => .recur kL fun i : Fin 0 => i.elim0

@[reducible] def roseI (E : Env ζ) (η : Head ζ (.inductive listSig)) : Inductive ζ roseSig where
  params := .snoc .nil (.sort lv)
  types := {
    indices _ := .nil
    level := lv
    fieldLevel _ _ _ := lv
    type _ _
      | ⟨0, _⟩ => .var (0 : Fin 2)
      | ⟨1, _⟩ => listRose E η
    target _ _ := nofun }
  inst _ := listAt η (.var (1 : Fin 2))
  forms
    | none => fun _ _ => roseForm
    | some _ => fun _ => roseListForm

section
variable {E : Env ζ} {η : Head ζ (.inductive listSig)} {φ : ListForms ζ} (hη : (E.get η).block = listI φ)

include hη in
theorem list_typed {n : Nat} {Γ : Ctx ζ 1 0 n} {e : Expr ζ 1 n} (he : E[Γ] ⊢ e : .sort lv) :
    ArgsEq (typing E) E Γ (listAt η e) (listAt η e) ∧ ∀ is, E[Γ] ⊢ (listAt η e).ind 0 is : .sort lv := by
  have hp : ∀ p, E[Γ] ⊢ (listAt η e).params p : ((listAt η e).block E).paramType (listAt η e).levels
      (listAt η e).params p := fun p => by
    obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [IndArgs.block, hη]; exact he
  refine ⟨⟨rfl, rfl, hp⟩, fun is => ?_⟩
  have h := Defeq.indDF (a₁ := listAt η e) (a₂ := listAt η e) (s := 0) (is₁ := is) (is₂ := is) rfl rfl hp
    fun i : Fin 0 => i.elim0
  rw [IndArgs.block, hη] at h
  exact h

abbrev Γ₂ : Ctx ζ 1 0 2 := .snoc (.snoc .nil (.sort lv)) (.sort lv)

include hη in
theorem listRose_eq (hE : EnvWF E) {Γ : Ctx ζ 1 0 3} (hΓ : E[Γ] ⊢ ok) (hx : Γ.get (1 : Fin 3) = .sort lv) (is) :
    E[Γ] ⊢ listRose E η ≡ (listAt η (.var (1 : Fin 3))).ind 0 is : .sort lv := by
  have h := Head.ind_value hE hΓ ((list_typed hη (var_lv (1 : Fin 3) hx)).2 is)
  rw [Expr.apps_append] at h
  exact h

include hη in
theorem list_group {σ} : (roseI E η).GroupPos E (typing E) Γ₂ (Roles.bind .param none) (some (0 : Fin 1))
    (((listAt η (.var (1 : Fin 2))).block E).types.inst (listAt η (.var (1 : Fin 2))).levels
      (listAt η (.var (1 : Fin 2))).params) σ := by
  rw [IndArgs.block, hη]
  refine Inductive.GroupPos.mk (I := roseI E η) (g := some (0 : Fin 1)) (fun _ => roseListForm) (fun
      | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ?_
      | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ?_) (fun _ _ i => Fin.elim0 i) (fun
      | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .recur fun i : Fin 0 => i.elim0
      | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => .recur fun i : Fin 0 => i.elim0)
  · exact Inductive.Pos.type (I := roseI E η) (1 : Fin 3) kR (fun i : Fin 0 => i.elim0)
      (var_lv (Γ := Γ₂.snoc (.sort lv)) (1 : Fin 3) rfl) rfl fun i : Fin 0 => i.elim0
  · exact Inductive.Pos.type (I := roseI E η) (2 : Fin 4) kL (fun i : Fin 0 => i.elim0)
      (var_lv (Γ := (Γ₂.snoc (.sort lv)).snoc (.var (1 : Fin 3))) (2 : Fin 4) rfl) rfl fun i : Fin 0 => i.elim0

abbrev Γ₃ : Ctx ζ 1 0 3 := Γ₂.snoc (.var (0 : Fin 2))

theorem ok₃ : E[(Γ₃ : Ctx ζ 1 0 3)] ⊢ ok :=
  have h0 : E[(.nil : Ctx ζ 1 0 0)] ⊢ ok := .nil
  ((h0.snoc ⟨_, .sortDF⟩).snoc ⟨_, .sortDF⟩).snoc ⟨_, var_lv (0 : Fin 2) rfl⟩

theorem close_rose : (roseI E η).close E (Roles.bind .param none) = Subst.id := by
  funext v
  match v with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

include hη in
theorem rose_wf (hE : EnvWF E) : InductiveWF E (roseI E η) where
  params := Tele.Forall.nil.snoc ⟨_, .sortDF⟩
  indices _ := .nil
  fields
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => var_lv (0 : Fin 2) rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (listRose_eq hη hE ok₃ rfl nofun).left
  levelOK _ _ _ := .inr le_rfl
  targets _ _ i := Fin.elim0 i
  insts _ := (list_typed hη (var_lv (1 : Fin 2) rfl)).1
  levels _ := by
    change (((listAt η _).block E).level){_} = _
    rw [IndArgs.block, hη]
    rfl
  positive
    | some ⟨0, _⟩ => list_group hη
    | none => .mk (fun _ _ => roseForm) (fun
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => .const (.var (0 : Fin 2)) (var_lv (0 : Fin 2) rfl)
            ⟨1, fun _ => (0 : Fin 2), .var 0, rfl, fun _ => trivial⟩
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => by
          have hv : E[(Γ₃ : Ctx ζ 1 0 3)] ⊢ .var (1 : Fin 3) : .sort lv := var_lv (1 : Fin 3) rfl
          refine Inductive.Pos.nest (I := roseI E η) (m := 2) (Γ₀ := Γ₂) (R₀ := Roles.bind .param none)
            Fin.castSucc (0 : Fin 1) (listAt η (.var (1 : Fin 2))) (0 : Fin 1) (fun i : Fin 0 => i.elim0)
            (listRose_eq hη hE ok₃ rfl _) (list_typed hη hv).1 (fun i : Fin 0 => i.elim0) ⟨fun v => ?_, fun v => ?_⟩
            (fun v => ?_) ?_ (list_group hη)
          · match v with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
          · match v with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
          · rw [close_rose, Expr.subst_id]
            match v with
            | ⟨0, _⟩ => exact var_lv (Γ := Γ₂) (0 : Fin 2) rfl
            | ⟨1, _⟩ => exact var_lv (Γ := Γ₂) (1 : Fin 2) rfl
          · rw [close_rose, IndArgs.subst_id]
            exact (list_typed hη (var_lv (Γ := Γ₂) (1 : Fin 2) rfl)).1)
        (fun _ _ i => Fin.elim0 i) (fun
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => .const
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => .recur fun i : Fin 0 => i.elim0)
  eta _ h := nomatch h

end

inductive ListAt : {ζ : Sigs} → Env ζ → Head ζ (.inductive listSig) → Prop
  | last₁ (φ) : ListAt (Env.nil.snoc (.inductive (listI φ))) .here
  | last₂ {s} (e : Entry .nil s) (φ) : ListAt ((Env.nil.snoc e).snoc (.inductive (listI φ))) .here
  | last₃ {s s'} (e : Entry .nil s) (e' : Entry (.snoc .nil s) s') (φ) :
      ListAt (((Env.nil.snoc e).snoc e').snoc (.inductive (listI φ))) .here
  | mid₂ (φ) {s} (e : Entry (.snoc .nil (.inductive listSig)) s) :
      ListAt ((Env.nil.snoc (.inductive (listI φ))).snoc e) (.there .here)
  | mid₃ {s} (e : Entry .nil s) (φ) {s'} (e' : Entry (.snoc (.snoc .nil s) (.inductive listSig)) s') :
      ListAt (((Env.nil.snoc e).snoc (.inductive (listI φ))).snoc e') (.there .here)
  | first₃ (φ) {s s'} (e : Entry (.snoc .nil (.inductive listSig)) s)
      (e' : Entry (.snoc (.snoc .nil (.inductive listSig)) s) s') :
      ListAt (((Env.nil.snoc (.inductive (listI φ))).snoc e).snoc e') (.there (.there .here))

theorem listI_map {ζ₁ ζ₂ : Sigs} (pre : Sigs.Prefix ζ₁ ζ₂) (φ : ListForms ζ₁) :
    (listI φ).map pre = listI fun g s c f => (φ g s c f).map pre :=
  (Inductive.mk.injEq ..).mpr ⟨rfl, (Group.mk.injEq ..).mpr ⟨rfl, rfl, rfl, funext fun _ => funext fun c => funext fun f =>
    match c, f with
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl, funext fun _ => funext fun _ => funext fun i => Fin.elim0 i⟩, funext fun g => g.elim0, rfl⟩

abbrev IsList (E : Env ζ) (η : Head ζ (.inductive listSig)) : Prop := ∃ φ, (E.get η).block = listI φ

theorem IsList.here {E : Env ζ} (φ) : IsList (E.snoc (.inductive (listI φ))) .here := ⟨_, by
  rw [Env.get_here]; exact listI_map _ φ⟩

theorem IsList.there {E : Env ζ} {η} (h : IsList E η) {s} (e : Entry ζ s) : IsList (E.snoc e) η.there :=
  have ⟨φ, h⟩ := h
  ⟨_, by rw [Env.get_there, Entry.block_map, h]; exact listI_map _ φ⟩

variable {E : Env ζ} {η : Head ζ (.inductive listSig)} {pl : Place}

theorem ListAt.isList (h : ListAt E η) : IsList E η := by
  cases h with
  | last₁ | last₂ | last₃ => exact .here _
  | mid₂ | mid₃ => exact (IsList.here _).there _
  | first₃ => exact ((IsList.here _).there _).there _

theorem rose_home : roseRaw.names.map table.home = roseRaw.names.map fun _ => `Three.Rose := by krfl

theorem covers_before (hη : IsList E η) (hp : pl `Three.List = some η.position) :
    PlacedIn table E pl fun i => if i = η.position then some listRaw else none :=
  .one (c₀ := `Three.List) (by krfl) hp list_home fun _ _ _ => by obtain ⟨_, h⟩ := hη; rw [h]; exact ⟨rfl, .inl one_le⟩

abbrev withRose (E : Env ζ) (η : Head ζ (.inductive listSig)) : Env (.snoc ζ (.inductive roseSig)) :=
  E.snoc (.inductive (roseI E η))
abbrev plRose (E : Env ζ) (pl : Place) : Place := Function.update pl `Three.Rose (some E.size)

theorem covers_rose (hη : IsList E η) (hp : pl `Three.List = some η.position) :
    PlacedIn table (withRose E η) (plRose E pl)
      fun i => if i = E.size then some roseRaw else if i = η.position then some listRaw else none :=
  (covers_before hη hp).snoc _ (c₀ := `Three.Rose) (by krfl) rose_home (fun _ _ _ => ⟨rfl, .inl one_le⟩) fun i b' hb c hc => by
    split at hb
    · cases hb
      rw [List.map_inj_left.mp list_home c hc]
      decide
    · cases hb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem rose_at (hW : EnvWF E) (hs : ListAt E η) (hp : pl `Three.List = some η.position) :
    ReadsAt table (withRose E η) (plRose E pl) roseRaw (.here : Head _ (.inductive roseSig)) := by
  have hE : EnvWF (withRose E η) := hW.snoc (.inductive (rose_wf hs.isList.choose_spec hW))
  have hC := covers_rose hs.isList hp
  clear hW hp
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
            obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some roseRaw.ctors[0] = _).trans hk)
            exact ⟨rfl, _, [.bvar 2], rfl⟩⟩ }
    flags
      | ⟨0, _⟩, _, rfl => ⟨rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl, fun _ _ => by rw [Env.get_here]; exact le_rfl⟩, nofun, fun _ => .inl (by rw [Env.get_here]; exact one_le), by rw [Env.get_here]; exact fun h => absurd h lv_ne⟩
    typed := hC.members hE rfl [.type (0 : Fin 1), .ctor (0 : Fin 1) (0 : Fin 1), .recr kR, .recr kL]
      (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ .nil))))
    recs := by
      have m0 : roseRaw.recs[0] ∈ roseRaw.recs := List.getElem_mem _
      have m1 : roseRaw.recs[1] ∈ roseRaw.recs := List.getElem_mem _
      refine List.forall_mem_cons.mpr ⟨⟨kR, by krfl, rfl, by krfl, by krfl, rfl, ?_, nofun, .inl rfl, ?_⟩,
        List.forall_mem_singleton.mpr ⟨kL, by krfl, rfl, by krfl, by krfl, rfl, ?_, nofun, .inl rfl, ?_⟩⟩
      · exact hC.major_of hE (x := listLevels) rfl m0 rfl (by krfl) [.param `u] [.bvar 5]
          (by krfl) (by krfl) (by krfl) holds
      · refine Rules.cons ⟨by decide, ?_⟩ Rules.nil
        exact hC.rule hE (x := listLevels) rfl m0 kR (0 : Fin 1) (by krfl) rfl rfl (by krfl) holds
      · exact hC.major_of hE (x := listLevels) rfl m1 rfl (by krfl) [.param `u]
          [.app (.const `Three.Rose [.param `u]) (.bvar 5)] (by krfl) (by krfl) (by krfl) holds
      · refine Rules.cons ⟨by decide, ?_⟩ (Rules.cons ⟨by decide, ?_⟩ Rules.nil)
        · exact hC.rule hE (x := listLevels) (b' := listRaw) rfl m1 kL (0 : Fin 2) (by krfl) rfl (by krfl) (by krfl) holds
        · exact hC.rule hE (x := listLevels) (b' := listRaw) rfl m1 kL (1 : Fin 2) (by krfl) rfl (by krfl) (by krfl) holds }

abbrev roseNest : Nest := ⟨listRaw, [.param `u], [at1 `Three.Rose 0]⟩

abbrev rec1 : Name := .str `Three.Rose "rec_1"

abbrev roseCs : List (List Tree) :=
  [[.pi (.bvar 0) (.pi (at1 rec1 1) (at1 `Three.Rose 2))], [at1 rec1 0, .pi (at1 `Three.Rose 0) (.pi (at1 rec1 1) (at1 rec1 2))]]

theorem rose_unnests (hp : pl `Three.List = some η.position) :
    roseRaw.Unnests (table.recordAt pl) [roseNest] roseCs := by
  have h1 := recordAt_of (pl := pl) (n := `Three.List) (r := listRaw) (by krfl)
  rw [show table.home `Three.List = `Three.List by krfl, hp] at h1
  obtain ⟨g, hg⟩ := split_at h1
  have h2 := recordAt_of (pl := pl) (n := `Three.Rose) (r := roseRaw) (by krfl)
  rw [hg] at h2 ⊢
  obtain ⟨g', hg'⟩ := split_at ((ite_eq_right (by decide)).symm.trans h2)
  rw [hg']
  cases (pl (table.home `Three.Rose)).isSome <;> exact ⟨3, by krfl⟩

theorem rose_flat : flatOf roseSig treeSig.types = roseSig.flat :=
  IndSig.eq_flat rfl rfl (by decide +kernel)
    (fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl) (fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, ⟨1, _⟩, _ => fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl rfl

set_option maxRecDepth 20000 in
theorem rose_reads (hE : EnvWF E) (hs : ListAt E η) (hp : pl `Three.List = some η.position) :
    Reads table E pl `Three.Rose roseRaw ⟨roseSig, roseI E η⟩ where
  head := by krfl
  eqName h := absurd (congrArg IndSig.nparams h) (by decide : (1 : Nat) ≠ 2)
  exact := {
    params
      | _, rfl => ⟨_, _, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
    types
      | ⟨0, _⟩, _, rfl => ⟨_, _, .sort lv, rfl, readAt_known (K := []) nofun (by krfl) (by krfl), .ofDefEq .sortDF⟩
    spelled
      | ⟨0, _⟩, _, _, _, rfl, h => by cases h; exact ⟨readAt_known (K := []) nofun (by krfl) (by krfl), by krfl⟩
    ctors
      | ⟨0, _⟩, ⟨0, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some roseRaw.ctors[0] = _).trans hk)
        exact ⟨_, _, .snoc .nil (.sort lv), rfl, readAt_known (K := []) nofun (by krfl) (by krfl),
          readAt_known (K := [(`Three.List, ⟨1, η.formerTerm E (0 : Fin 1)⟩)])
            (List.forall_mem_singleton.mpr ((covers_before hs.isList hp).const (η := η) (ite_eq_left rfl) (p := .type (0 : Fin 1)) (by krfl) rfl))
            (by krfl) (by krfl)⟩ }
  unnested := by
    refine unnested_of (G := treeSig.types) (L := [roseNest]) rose_flat (treeI false) (table_plain _ (by krfl)) ⟨by krfl, by krfl, by krfl⟩ (rose_unnests hp) ⟨rfl, ?_⟩ (tree_wf E false) rfl rfl ?_ ?_ ?_ ?_ (List.forall_mem_singleton.mpr nofun)
    · exact fun
        | ⟨0, _⟩, _, rfl => ⟨rfl, fun
          | ⟨0, _⟩ => readAt_known (K := [(`Three.List, ⟨1, η.formerTerm E (0 : Fin 1)⟩)])
            (List.forall_mem_singleton.mpr ((covers_before hs.isList hp).const (η := η) (ite_eq_left rfl) (p := .type (0 : Fin 1)) (by krfl) rfl))
            (by krfl) (by krfl)⟩
    · exact fun
        | ⟨0, _⟩, t, h => by
          obtain rfl : _ = t := Option.some.inj ((show _ = some _ by krfl : some ((`Three.Rose, .sort (.succ (.param `u))) : Name × Tree) = _).trans h)
          exact ⟨_, readAt_known (K := []) nofun (by krfl) (by krfl), .single ⟨_, .sortDF⟩⟩
        | ⟨1, _⟩, t, h => by
          obtain rfl : _ = t := Option.some.inj ((show _ = some _ by krfl : some ((rec1, .sort (.succ (.param `u))) : Name × Tree) = _).trans h)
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
  containers
    | ⟨0, _⟩, ⟨0, _⟩, i => i.elim0
  at_ := rose_at hE hs hp
  std := not_std _ (by decide +kernel)

end Soulgem.Three
