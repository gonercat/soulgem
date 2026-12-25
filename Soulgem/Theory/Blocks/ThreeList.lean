import Soulgem.Theory.Blocks.Check
import Soulgem.Theory.Blocks.StdOf
import Soulgem.Theory.Blocks.ThreeRaw
import Soulgem.Theory.Blocks.Krfl
import Soulgem.Theory.Blocks.OwnVars
import Soulgem.Theory.Blocks.ShownCases

namespace Soulgem.Three

open Metalean

macro "holds" : term => `(Holds.of (by krfl) (by krfl))

variable {ζ : Sigs}

abbrev lv : Level 1 := .succ (.param 0)

@[reducible] def listFields : Fin 2 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2

@[reducible] def listSig (r : Bool := true) : IndSig := .mk 1 1 ⟨1, fun _ => 0, fun _ => 2, fun _ => listFields⟩ (fun _ => false) (fun _ => false) r (ninsts := 0) nofun

@[reducible] def listType : (c : Fin 2) → (f : Fin (listFields c)) → Expr ζ 1 (2 + f.val)
  | ⟨0, _⟩, f => f.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => .var (0 : Fin 2)
  | ⟨1, _⟩, ⟨1, _⟩ => .var (1 : Fin 3)

abbrev ListForms (ζ : Sigs) (r : Bool := true) := (g : (listSig r).Grp) → (s : Fin ((listSig r).sigOf g).nsorts) → (c : Fin (((listSig r).sigOf g).nctors s)) →
  (f : Fin (((listSig r).sigOf g).nfields s c)) → Form ζ 1 (listSig r).ar (1 + f.val)

@[reducible] def listI {r : Bool} (φ : ListForms ζ r) : Inductive ζ (listSig r) where
  params := .snoc .nil (.sort lv)
  types := {
    indices _ := .nil
    level := lv
    fieldLevel _ _ _ := lv
    type _ := listType
    target _ _ := nofun }
  inst := nofun
  forms := φ

@[reducible] def listForm {r : Bool} {m : Nat} : (c : Fin 2) → (f : Fin (listFields c)) → Form ζ 1 (listSig r).ar (m + f.val)
  | ⟨0, _⟩, f => f.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => .const
  | ⟨1, _⟩, ⟨1, _⟩ => .recur ⟨none, (0 : Fin 1)⟩ fun i : Fin 0 => i.elim0

@[reducible] def listForms (r : Bool := true) : ListForms ζ r
  | none => fun _ => listForm
  | some g => g.elim0

theorem var_lv {ℓ n : Nat} {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} (x : Var n) (hx : Γ.get x = .sort u) :
    E[Γ] ⊢ .var x : .sort u := by
  have := Defeq.var (E := E) (Γ := Γ) (v := x) (l := .succ u) (by rw [hx]; exact .sortDF)
  rwa [hx] at this

theorem one_le : Level.one ≤ lv := fun ν => by simp

theorem lv_ne : lv ≠ .zero := fun h => absurd ((h ▸ one_le : Level.one ≤ Level.zero) fun _ => 0) (by simp)

theorem list_wf (E : Env ζ) (r : Bool := true) : InductiveWF E (listI (ζ := ζ) (listForms r)) where
  params := Tele.Forall.nil.snoc ⟨_, .sortDF⟩
  indices _ := .nil
  fields
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => var_lv (0 : Fin 2) rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => var_lv (1 : Fin 3) rfl
  levelOK _ _ _ := .inr le_rfl
  targets _ _ i := Fin.elim0 i
  insts g := g.elim0
  levels g := g.elim0
  positive
    | some g => g.elim0
    | none => .mk (fun _ => listForm) (fun
        | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .const (.var (0 : Fin 2)) (var_lv (0 : Fin 2) rfl)
            ⟨1, fun _ => (0 : Fin 2), .var 0, rfl, fun _ => trivial⟩
        | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => Inductive.Pos.type (I := listI (listForms r)) (1 : Fin 3) ⟨none, (0 : Fin 1)⟩
            (fun i : Fin 0 => i.elim0) (var_lv (1 : Fin 3) rfl) rfl fun i : Fin 0 => i.elim0)
        (fun _ _ i => Fin.elim0 i) (fun
        | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => .const
        | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => .recur fun i : Fin 0 => i.elim0)
  eta _ h := nomatch h

inductive Short : {ζ : Sigs} → Env ζ → Prop
  | nil : Short .nil
  | one {s₁} (e₁ : Entry .nil s₁) : Short (Env.nil.snoc e₁)
  | two {s₁ s₂} (e₁ : Entry .nil s₁) (e₂ : Entry (.snoc .nil s₁) s₂) : Short ((Env.nil.snoc e₁).snoc e₂)
  | three {s₁ s₂ s₃} (e₁ : Entry .nil s₁) (e₂ : Entry (.snoc .nil s₁) s₂) (e₃ : Entry (.snoc (.snoc .nil s₁) s₂) s₃) :
      Short (((Env.nil.snoc e₁).snoc e₂).snoc e₃)

section
variable {ι : IndSig} {J : TypingRel ζ ι.nlevels} {E : Env ζ} {b : RawBlock}
  {rd : ∀ {n : Nat}, List (Expr ζ ι.nlevels n) → Tree → Option (Expr ζ ι.nlevels n)} {find : Name → Option RawBlock} {I : Inductive ζ ι}

@[reducible] def flatOf (ι : IndSig) (G : GSig) : IndSig := .mk ι.nlevels ι.nparams G (fun _ => false) (fun _ => false) false (ninsts := 0) nofun

theorem unnested_of {G : GSig} (h : flatOf ι G = ι.flat) {L : List Nest} {cs : List (List Tree)} (y : Inductive ζ (flatOf ι G))
    (plain : ∀ c, (find c).map (·.unmark b.mark) = find c) (unmarked : b.unmark b.mark = b ∧ L.map (·.unmark b.mark) = L ∧ cs.map (·.map (·.unmark b.mark)) = cs)
    (unnests : b.Unnests find L cs)
    (insts : L.length = ι.ninsts ∧ ∀ (g : Fin ι.ninsts) K, L[g.val]? = some K → ReadsNest E rd b ι.nparams ι.nsorts K (I.inst g))
    (wf : BlockWF (ι := flatOf ι G) J E y) (params : y.params = I.params) (level : y.level = I.level)
    (types : ∀ (j : Fin G.nsorts) t, (b.unnestedTypes L)[j.val]? = some t →
      ∃ A, rd (paramVars ι.nparams 0) t.2 = some A ∧ SameType J y.params A ((y.indices j).pi (.sort y.level)))
    (ctors : ∀ (j : Fin G.nsorts) (c : Fin (G.nctors j)), ∃ r, (cs[j.val]?).bind (·[c.val]?) = some r ∧
      rd (paramVars ι.nparams G.nsorts ++ List.ofFn fun i : Fin G.nsorts => .var (i.natAdd ι.nparams))
        (ownVars ((b.unnestedTypes L).map (·.1)) b.params ι.nparams ι.nparams r) =
        some ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c))))
    (forms : ∀ (j : Fin ι.nmotives) (j' : Fin G.nsorts), j.val = j'.val → ∀ (c : Fin ((ι.sigOf ι.classes[j].1).nctors ι.classes[j].2)) (c' : Fin (G.nctors j')), c.val = c'.val →
      ∀ (f : Fin ((ι.sigOf ι.classes[j].1).nfields ι.classes[j].2 c)) (f' : Fin (G.nfields j' c')), f.val = f'.val →
        (I.forms ι.classes[j].1 ι.classes[j].2 c f).cls = (y.forms none j' c' f').cls.bind fun k => ι.classes[k.2.val]?)
    (shown : ∀ (j : Fin G.nsorts) (c : Fin (G.nctors j)), ShownCtor J E y.ctx (fun v => ι.nparams ≤ v.val)
      ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c)))) (noK : ∀ K ∈ L, K.block.isK ≠ some true) :
    Unnested J E rd b find I := by
  have h1 : G = ⟨ι.nmotives, fun j => ι.ar ι.classes[j], fun j => (ι.sigOf ι.classes[j].1).nctors ι.classes[j].2,
      fun j => (ι.sigOf ι.classes[j].1).nfields ι.classes[j].2⟩ := congrArg IndSig.types h
  subst h1
  obtain ⟨u1, u2, u3⟩ := unmarked
  refine ⟨id, b, L, cs, y, by simpa only [Option.map_id, id_eq] using plain, u1, by simpa only [Option.map_id, id_eq] using unnests, ?_⟩
  rw [u2, u3]
  refine ⟨insts, wf, params, level, types, ctors, fun j c f => ?_, shown, noK⟩
  refine (forms j j rfl c c rfl f f rfl).trans ?_
  cases (y.forms none j c f).cls with
  | none => rfl
  | some k =>
    obtain ⟨_ | g, s⟩ := k
    · exact List.getElem?_eq_getElem _
    · exact g.elim0

end

theorem split_at {α : Type} {f : Name → Option α} {n : Name} {x : Option α} (h : f n = x) : ∃ g : Name → Option α, f = fun a => if a = n then x else g a :=
  ⟨f, funext fun a => by split; · next e => rw [e, h]
                         · rfl⟩

theorem table_plain {pl : Place} (r : Name) (h : (table.lines.all fun x => match x.2 with
      | .block b => b.ctors.all fun k => decide (k.type.unmarkRest r b.nparams = k.type)
      | _ => true) = true) (c : Name) : (table.recordAt pl c).map (·.unmark r) = table.recordAt pl c := by
  unfold Table.recordAt
  split
  · split
    · next b hb =>
      split
      · obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp hb
        have h3 := List.all_eq_true.mp h _ (List.mem_of_find?_eq_some h1)
        rw [h2] at h3
        have h4 : (b.ctors.map fun k => { k with type := k.type.unmarkRest r b.nparams }) = b.ctors :=
          (List.map_congr_left fun k hk => by rw [of_decide_eq_true (List.all_eq_true.mp h3 k hk)]; rfl : _ = b.ctors.map id).trans (List.map_id _)
        exact congrArg some (congrArg (fun cs => { b with ctors := cs }) h4)
      · rfl
    · rfl
  · rfl

theorem recordAt_of {pl : Place} {n : Name} {r : RawBlock} (h : (table.decl (table.home n)).bind (fun | .block b => if n ∈ b.typeNames then some b else none | _ => none) = some r) :
    table.recordAt pl n = if (pl (table.home n)).isSome then some r else none := by
  unfold Table.recordAt
  split
  · cases e : table.decl (table.home n) with
    | none => rw [e] at h; cases h
    | some d => rw [e] at h; cases d <;> first | exact h | cases h
  · rfl

abbrev at1 (n : Name) (i : Nat) : Tree := .app (.const n [.param `u]) (.bvar i)

abbrev listCtors : List (List Tree) := [[at1 `Three.List 0, .pi (.bvar 0) (.pi (at1 `Three.List 1) (at1 `Three.List 2))]]

theorem list_flat : flatOf listSig listSig.types = listSig.flat :=
  IndSig.eq_flat rfl rfl (by decide +kernel)
    (fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl) (fun | ⟨0, _⟩, ⟨0, _⟩, _ => rfl)
    (fun | ⟨0, _⟩, ⟨0, _⟩, _ => fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, ⟨1, _⟩, _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl rfl

section
variable (E : Env ζ) (pl : Place)

abbrev withList : Env (.snoc ζ (.inductive listSig)) := E.snoc (.inductive (listI listForms))
abbrev plList : Place := Function.update pl `Three.List (some E.size)

theorem list_home : listRaw.names.map table.home = listRaw.names.map fun _ => `Three.List := by krfl

theorem covers_list : PlacedIn table (withList E) (plList E pl)
    fun i => if i = (Head.here (ζ := ζ) (sig := .inductive listSig)).position then some listRaw else none :=
  .one (c₀ := `Three.List) (by krfl) (by
    unfold plList; rw [Function.update_self, E.size_eq]; rfl) list_home
    fun _ _ _ => by rw [Env.get_here]; exact ⟨rfl, .inl one_le⟩

end

variable {E : Env ζ} {pl : Place}

abbrev listLevels : (Fin 1 → Level 2) × Level 2 := (fun i => .param ⟨i.val + 1, by omega⟩, .param 0)

theorem list_at (hE : EnvWF E) (hs : Short E) :
    ReadsAt table (withList E) (plList E pl) listRaw (.here : Head _ (.inductive listSig)) := by
  have env := hE.snoc (.inductive (list_wf E))
  have hC := covers_list E pl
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
            obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some listRaw.ctors[0] = _).trans hk)
            exact ⟨rfl, _, [.bvar 0], rfl⟩
          | ⟨1, _⟩, k, hk => by
            obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some listRaw.ctors[1] = _).trans hk)
            exact ⟨rfl, _, [.bvar 2], rfl⟩⟩ }
    flags
      | ⟨0, _⟩, _, rfl => ⟨rfl, rfl, rfl, nofun, nofun, nofun, fun _ => .inl (by rw [Env.get_here]; exact one_le), by rw [Env.get_here]; exact fun h => absurd h lv_ne⟩
    typed := hC.members env rfl [.type (0 : Fin 1), .ctor (0 : Fin 1) (0 : Fin 2), .ctor (0 : Fin 1) (1 : Fin 2),
        .recr ⟨none, (0 : Fin 1)⟩]
      (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ (.cons ⟨by krfl, holds⟩ .nil))))
    recs := by
      refine List.forall_mem_singleton.mpr ⟨⟨none, (0 : Fin 1)⟩, by krfl, rfl, by krfl, by krfl, rfl, ?_, nofun, .inl rfl, ?_⟩
      · exact hC.major_of env (x := listLevels) rfl (List.mem_singleton.mpr rfl) rfl (by krfl) [.param `u] [.bvar 3]
          (by krfl) (by krfl) (by krfl) holds
      · refine Rules.cons ⟨by decide, ?_⟩ (Rules.cons ⟨by decide, ?_⟩ Rules.nil)
        · exact hC.rule env (x := listLevels) rfl (List.mem_singleton.mpr rfl) (⟨none, (0 : Fin 1)⟩ : listSig.Cls) (0 : Fin 2)
            (by krfl) rfl rfl (by krfl) holds
        · exact hC.rule env (x := listLevels) rfl (List.mem_singleton.mpr rfl) (⟨none, (0 : Fin 1)⟩ : listSig.Cls) (1 : Fin 2)
            (by krfl) rfl rfl (by krfl) holds }

theorem not_std (v : Version) {ζ : Sigs} {b : RawBlock} {x : Σ ι, Inductive ζ ι}
    (h : (b.types.map (·.name)) ∉ [[`Eq], [`Iff], [`Nonempty], [`Nat], [`False]]) :
    ∀ y ∈ stdBlocks v ζ, b = y.1 → x = y.2 := by
  intro y hy hb
  have e : (stdBlocks v ζ).map (fun y => y.1.types.map (·.name)) = [[`Eq], [`Iff], [`Nonempty], [`Nat], [`False]] := by
    cases v <;> krfl
  have := List.mem_map_of_mem (f := fun y => y.1.types.map (·.name)) hy
  rw [e, ← hb] at this
  exact absurd this h

theorem list_unnests : listRaw.Unnests (table.recordAt pl) [] listCtors := by
  obtain ⟨g, hg⟩ := split_at (recordAt_of (pl := pl) (n := `Three.List) (r := listRaw) (by krfl))
  rw [hg]
  cases (pl (table.home `Three.List)).isSome <;> exact ⟨2, by krfl⟩

theorem list_reads (hE : EnvWF E) (hs : Short E) : Reads table E pl `Three.List listRaw ⟨listSig, listI listForms⟩ where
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
        obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some listRaw.ctors[0] = _).trans hk)
        exact ⟨_, _, .snoc .nil (.sort lv), rfl, readAt_known (K := []) nofun (by krfl) (by krfl),
          readAt_known (K := []) nofun (by krfl) (by krfl)⟩
      | ⟨0, _⟩, ⟨1, _⟩, _, k, rfl, hk => by
        obtain rfl : _ = k := Option.some.inj ((show _ = some _ by krfl : some listRaw.ctors[1] = _).trans hk)
        exact ⟨_, _, .snoc .nil (.sort lv), rfl, readAt_known (K := []) nofun (by krfl) (by krfl),
          readAt_known (K := []) nofun (by krfl) (by krfl)⟩ }
  unnested := by
    refine unnested_of (G := listSig.types) (L := []) list_flat (listI (listForms false)) (table_plain _ (by krfl)) ⟨by krfl, rfl, by krfl⟩ list_unnests ⟨rfl, fun g => g.elim0⟩ (list_wf E false) rfl rfl ?_ ?_ ?_ ?_ nofun
    · exact fun
        | ⟨0, _⟩, t, h => by
          obtain rfl : _ = t := Option.some.inj ((show _ = some _ by krfl : some ((`Three.List, .sort (.succ (.param `u))) : Name × Tree) = _).trans h)
          exact ⟨_, readAt_known (K := []) nofun (by krfl) (by krfl), .single ⟨_, .sortDF⟩⟩
    · exact fun
        | ⟨0, _⟩, ⟨0, _⟩ => ⟨_, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
        | ⟨0, _⟩, ⟨1, _⟩ => ⟨_, rfl, readAt_known (K := []) nofun (by krfl) (by krfl)⟩
    · exact fun
        | ⟨0, _⟩, ⟨0, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _, _, f', _ => f'.elim0
        | ⟨0, _⟩, ⟨0, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
        | ⟨0, _⟩, ⟨0, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _, ⟨1, _⟩, ⟨1, _⟩, _ => by krfl
    · exact fun
        | ⟨0, _⟩, ⟨0, _⟩ => .result (k := 0) (is := nofun) (by decide : 1 ≤ 1) nofun
        | ⟨0, _⟩, ⟨1, _⟩ => .field (.var _) (.field (.var _) (.result (k := 0) (is := nofun) (by decide : 1 ≤ 1) nofun))
  containers := fun g => g.elim0
  at_ := list_at hE hs
  std := not_std _ (by decide +kernel)

theorem ctx_nil {ℓ a b : Nat} (Δ : Ctx ζ ℓ a b) (h : a = b) : HEq Δ (.nil : Ctx ζ ℓ a a) := by
  cases Δ with
  | nil => rfl
  | snoc Δ A => exact absurd (Tele.le Δ) (by omega)

theorem one_class {ι : IndSig} (h : 1 = ι.nmotives) (k k' : ι.Cls) : k = k' := by
  have e : ι.classPos k = ι.classPos k' := Fin.ext (by
    have := (ι.classPos k).isLt
    have := (ι.classPos k').isLt
    omega)
  have h : ι.classes[(ι.classPos k).val] = ι.classes[(ι.classPos k').val] := by simp only [e]
  rwa [ι.classes_classPos, ι.classes_classPos] at h

abbrev HasTypes (ζ : Sigs) : Prop := ∀ ι, Head ζ (.inductive ι) → 0 < ι.nsorts

theorem list_entry (hE : EnvWF E) (hs : Short E) (hn : HasTypes ζ) {x}
    (h : (theBlocks table).entry E pl `Three.List listRaw = some x) : ∃ φ : ListForms ζ, x = ⟨listSig, listI φ⟩ := by
  obtain ⟨h2, h3⟩ := theBlocks_entry h
  obtain ⟨ι, I⟩ := x
  obtain ⟨ind, m, insts, inst, forms, h4, _⟩ := (list_reads hE hs).half.agree hE (list_wf _) h2.half h3
  have hl := h2.at_.shape.nested
  cases h4
  obtain rfl : m = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      have hk := congrArg Sigma.fst (one_class (show 1 = _ from hl) ⟨none, (0 : Fin 1)⟩
        ⟨some (0 : Fin (m + 1)), ⟨0, hn _ (inst 0).head⟩⟩)
      exact nomatch hk
  obtain rfl : insts = nofun := funext fun i => i.elim0
  obtain rfl : inst = nofun := funext fun i => i.elim0
  obtain rfl : ind = fun _ => .nil := funext fun s => eq_of_heq (ctx_nil (ind s) rfl)
  refine ⟨forms, ?_⟩
  refine congrArg (Sigma.mk listSig) ?_
  unfold listI
  congr 1
  exact funext fun g => g.elim0

end Soulgem.Three
