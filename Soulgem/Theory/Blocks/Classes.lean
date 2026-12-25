module

public import Soulgem.Theory.Blocks.Put
public import Soulgem.Theory.Blocks.Nested

/-! Every class of a block, its own types and its containers, read at levels and parameters. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n : Nat}

structure GroupAt where
  block : RawBlock
  levels : List RawLevel
  params : List Tree

def GroupAt.typeAt (G : GroupAt) (t : IndType) : Tree := restAt G.params.length t.params G.levels G.params t.type

def GroupAt.ctorAt (G : GroupAt) (k : Ctor) : Tree := restAt G.params.length k.params G.levels G.params k.type

structure GroupRead (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (a : IndArgs ζ ℓ n ι) (G : GroupAt) : Prop where
  types : G.block.types.length = ι.nsorts
  params : G.params.length = ι.nparams
  inst : ∀ (s : Fin ι.nsorts) t, G.block.types[s.val]? = some t → InstRead E I Γ v a s t.name G.levels G.params (G.typeAt t)
  ctor : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) t k, G.block.types[s.val]? = some t → (G.block.ctorsOf t.name)[c.val]? = some k →
    CtorRead E I Γ v a s c k.name G.levels (G.ctorAt k)
  levels : G.levels.map (·.eval I.lv) = List.ofFn a.levels

theorem GroupRead.conv {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {a a' : IndArgs ζ ℓ n ι} {G : GroupAt} (h : GroupRead E I Γ v a G) (he : IndArgsEq E Γ a a') : GroupRead E I Γ v a' G :=
  ⟨h.types, h.params, fun s t ht => (h.inst s t ht).conv hE hΓ he, fun s c t k ht hk => (h.ctor s c t k ht hk).conv hE hΓ he, by
    have h1 := h.levels
    obtain ⟨η, us, qs⟩ := a
    obtain ⟨η', us', qs'⟩ := a'
    obtain ⟨h6, h7, _⟩ := he
    dsimp only at h6 h7
    subst h6 h7
    exact h1⟩

section

variable {E : Env ζ} {pl : Place} {c : Name} {b : RawBlock} {η : Head ζ (.inductive ι)} (h : Entered Φ E pl c b η)
include h

theorem Entered.groupRead (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι} (hη : a.head = η)
    (ha : IndArgsEq E Γ a a) {lv : Name → Level ℓ} {ls : List RawLevel} (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params)) :
    GroupRead E (interp (blockTerms Φ) E pl lv) Γ v a ⟨b, ls, Ds⟩ := by
  obtain ⟨η, us, ps⟩ := a
  subst hη
  have hn : Ds.length = ι.nparams := by simpa using hD.length_eq
  have := h.reads hE hΓ ha hl hD
  refine ⟨h.ntypes, hn, fun s t ht => ?_, fun s c t k ht hk => ?_, hl⟩
  · rw [GroupAt.typeAt]; dsimp only; rw [hn]; exact this.1 s t ht
  · rw [GroupAt.ctorAt]; dsimp only; rw [hn]; exact this.2 s c t k ht hk

theorem Entered.applied {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι} (hη : a.head = η) {lv : Name → Level ℓ} {ls : List RawLevel}
    (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params)) (s : Fin ι.nsorts) :
    go (interp (blockTerms Φ) E pl lv) v ([]) ((Tree.const ((b.types.map (·.name)).getD s.val .anonymous) ls).apps Ds) = some (a.applied E s) := by
  subst hη
  have h1 : s.val < b.types.length := by rw [h.ntypes]; exact s.isLt
  have h2 : (b.types.map (·.name)).getD s.val .anonymous = b.types[s.val].name := by simp [h1]
  rw [h2, apps_go _ _ _ (t' := ((a.head.formerTerm E s){a.levels}).wkClosed) (as' := List.ofFn a.params) _ hD]
  · rw [appL_eq_apps _ _ (List.length_ofFn)]
    unfold IndArgs.applied
    congr 2
    funext j
    exact congrFun (toFn_ofFn _) j
  · simp only [go]
    exact congrArg (Option.map _) (h.placed.type_const (List.getElem?_eq_getElem h1) hl)

theorem Entered.head_eq {ι' : IndSig} {η' : Head ζ (.inductive ι')} (hp : pl c = some η'.position) :
    (⟨_, η⟩ : Σ sig, Head ζ sig) = ⟨_, η'⟩ := by
  have h1 : η.position = η'.position := by have := h.at_.symm.trans hp; simpa using this
  have h2 := Sigs.lookup_position η
  rw [h1, Sigs.lookup_position η'] at h2
  exact (Option.some.inj h2).symm

end

def recordOf (Φ : Table) (b : RawBlock) (c : Name) : RawBlock :=
  match Φ.decl c with
  | some (.block b') => b'
  | _ => b

def Skel.group (S : Skel) (Φ : Table) (b : RawBlock) (ls : List RawLevel) (Ds : List Tree) : Nat → GroupAt
  | 0 => ⟨b, ls, Ds⟩
  | g + 1 => match S.insts[g]? with
    | some J => ⟨recordOf Φ b J.head, J.levels.map (·.subst S.lps ls), J.params.map (S.at_ (b.types.map (·.name)) ls Ds)⟩
    | none => ⟨b, ls, Ds⟩

def Skel.InstLevels (S : Skel) : Prop :=
  ∀ J ∈ S.insts, (∀ t ∈ J.params, t.levelsIn S.lps) ∧ ∀ l ∈ J.levels, l.levelsIn S.lps

theorem Skel.Parts.groupRead {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {vP : Val ζ₀ ι.nlevels ι.nparams}
    {vT : Val ζ₀ ι.nlevels (ι.nparams + ι.nsorts)} (h : S.Parts Φ E₀ pl₀ I vP vT) (hn : (S.params.map Prod.fst ++ S.own).Nodup)
    (hu : S.lps.Nodup) (hi : S.InstLevels) {E : Env ζ} {pl : Place} (pre : E₀.Prefix E) (hp : ∀ a j, pl₀ a = some j → pl a = some j)
    {c : Name} {b : RawBlock} {η : Head ζ (.inductive ι)} (hb : Entered Φ E pl c b η) (hI : (E.get η).block = I.map pre.sigs)
    (hJ : ∀ J ∈ S.insts, ∃ (b' : RawBlock) (ι' : IndSig) (η' : Head ζ (.inductive ι')), Φ.decl J.head = some (.block b') ∧ Entered Φ E pl J.head b' η')
    (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι} (hη : a.head = η)
    (ha : IndArgsEq E Γ a a) {lv : Name → Level ℓ} {ls : List RawLevel} (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params)) (g : ι.Grp) :
    GroupRead E (interp (blockTerms Φ) E pl lv) Γ v (a.grp E g) (S.group Φ b ls Ds (grpNo g)) := by
  cases g with
  | none => exact hb.groupRead hE hΓ hη ha hl hD
  | some g =>
    have h1 : g.val < S.insts.length := by rw [h.ninsts]; exact g.isLt
    have h2 := List.getElem?_eq_getElem h1
    obtain ⟨h3, h4⟩ := hi _ (List.getElem_mem h1)
    obtain ⟨b', ι', η', h5, h6⟩ := hJ _ (List.getElem_mem h1)
    obtain ⟨h7, h8, h9⟩ := h.inst_params hn hu pre hp (by rw [hη]; exact hI) hl hD (hb.applied hη hl hD) h2 h3 h4
    have h10 := h6.head_eq h7
    have e : S.group Φ b ls Ds (grpNo (some g)) = ⟨b', S.insts[g.val].levels.map (·.subst S.lps ls),
        S.insts[g.val].params.map (S.at_ (b.types.map (·.name)) ls Ds)⟩ := by
      simp only [Skel.group, grpNo, h2, recordOf, h5]
    rw [e]
    have h11 := IndArgs.written_eq hE hΓ ha g
    refine GroupRead.conv hE hΓ ?_ h11
    generalize hw : a.written E g = w at h7 h8 h9 h10 h11
    cases h10
    exact h6.groupRead hE hΓ rfl h11.left h8 h9

theorem Skel.Parts.own_at {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {vP : Val ζ₀ ι.nlevels ι.nparams}
    {vT : Val ζ₀ ι.nlevels (ι.nparams + ι.nsorts)} (h : S.Parts Φ E₀ pl₀ I vP vT) (hn : (S.params.map Prod.fst ++ S.own).Nodup)
    (hu : S.lps.Nodup) {E : Env ζ} {pl : Place} (pre : E₀.Prefix E) (hp : ∀ a j, pl₀ a = some j → pl a = some j) {lv : Name → Level ℓ}
    {v : Val ζ ℓ n} {Ts : List Name} {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us)
    {Ds : List Tree} {ps : Subst ζ ℓ ι.nparams n}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn ps)) {fs : Subst ζ ℓ ι.nsorts n}
    (hS : ∀ s : Fin ι.nsorts, go (interp (blockTerms Φ) E pl lv) v ([]) ((Tree.const (Ts.getD s.val .anonymous) ls).apps Ds) = some (fs s))
    (s : Fin ι.nsorts) (ht : ∀ x ∈ S.own, x.2.levelsIn S.lps) : ∃ x, S.own[s.val]? = some x ∧
      go (interp (blockTerms Φ) E pl lv) v ([]) (S.at_ Ts ls Ds x.2) = some (carry pre.sigs us ps ((I.indices s).pi (.sort I.level))) := by
  have hown := h.own
  unfold Group.fams Ctx.ofTypes at hown
  obtain ⟨x, w, h1, h2, h3⟩ := hown.first s
  refine ⟨x, h1, ?_⟩
  have hll : ls.length = S.lps.length := by rw [h.lps]; simpa using congrArg List.length hl
  have T : Transport pre.sigs S.lps ls us (interp (blockTerms Φ) E₀ pl₀ (levelAt S.lps)) (interp (blockTerms Φ) E pl lv) :=
    interp_transport (blockTerms_lawful (Φ := Φ)) pre hp fun l hl' => by
      rw [eval_levelAt hll h.lps lv l hl', levelsOf_eq hl]
  have hlp : (S.params.map Prod.fst).length = ι.nparams := by simpa using h.params.length.symm
  have hw : Pushed (noVal : Val ζ₀ ι.nlevels 0) (S.params.map Prod.fst ++ S.own.take s.val).reverse w := by
    rw [List.reverse_append]; exact h.params.pushed.append h2.pushed
  have hn' := List.nodup_append.mp hn
  have hnw : (S.params.map Prod.fst ++ S.own.take s.val).Nodup := hn.sublist (List.Sublist.append_left (List.take_sublist _ _) _)
  let τ : Subst ζ ℓ (ι.nparams + s.val) n := Fin.append ps fun i => fs (i.castLE s.isLt.le)
  have h4 : go (interp (blockTerms Φ) E pl lv) v ([]) (S.at_ Ts ls Ds x.2) =
      some (carry pre.sigs us τ (((I.indices s).pi (.sort I.level)).wkN s.val)) := by
    refine go_fill T x.2 (ht x (List.mem_of_getElem? h1)) (fun y _ a hy => ?_) (fun i hi => by omega) (fun i a _ h => by simp at h) h3
    obtain ⟨i, h5, rfl⟩ := hw.inv_closed hnw hy
    cases i using Fin.addCases with
    | left i =>
      rw [List.getElem?_append_left (by rw [hlp]; exact i.isLt)] at h5
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h5
      have h6 : i.val < Ds.length := by have := hD.length_eq; simp at this; omega
      have h7 := hD.get h6 (by simp)
      simp only [List.get_eq_getElem, List.getElem_ofFn] at h7
      simp only [Fin.val_castAdd]
      rw [Skel.put, ite_eq_left (List.getElem_mem _), hn'.1.idxOf_getElem, List.getElem?_eq_getElem h6, Option.getD_some, h7]
      simp [carry, instL_var', Expr.subst, τ]
    | right i =>
      rw [List.getElem?_append_right (by simp [hlp])] at h5
      have h6 : S.own[i.val]? = some y := by
        simp only [Fin.val_natAdd, hlp, Nat.add_sub_cancel_left] at h5
        rwa [List.getElem?_take_of_lt i.isLt] at h5
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h6
      have h7 : S.own[i.val] ∉ S.params.map Prod.fst := fun h8 => hn'.2.2 _ h8 _ (List.getElem_mem _) rfl
      have h8 := hS (i.castLE s.isLt.le)
      rw [Skel.put, ite_eq_right h7, ite_eq_left (List.getElem_mem _), hn'.2.1.idxOf_getElem, Option.getD_some]
      refine h8.trans ?_
      simp [carry, instL_var', Expr.subst, τ]
  rw [h4]
  congr 1
  simp [carry, τ]

def Skel.typeTree (S : Skel) (Φ : Table) (b : RawBlock) (ls : List RawLevel) (Ds : List Tree) (k : Nat × Nat) (t : IndType) : Tree :=
  if k.1 = 0 then S.at_ (b.types.map (·.name)) ls Ds ((S.own[k.2]?).getD (0, .sort .zero)).2 else (S.group Φ b ls Ds k.1).typeAt t

theorem Skel.Parts.typeRead {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {vP : Val ζ₀ ι.nlevels ι.nparams}
    {vT : Val ζ₀ ι.nlevels (ι.nparams + ι.nsorts)} (h : S.Parts Φ E₀ pl₀ I vP vT) (hn : (S.params.map Prod.fst ++ S.own).Nodup)
    (hu : S.lps.Nodup) (ho : ∀ x ∈ S.own, x.2.levelsIn S.lps) {E : Env ζ} {pl : Place} (pre : E₀.Prefix E) (hp : ∀ a j, pl₀ a = some j → pl a = some j)
    {c : Name} {b : RawBlock} {η : Head ζ (.inductive ι)} (hb : Entered Φ E pl c b η) (hI : (E.get η).block = I.map pre.sigs)
    (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι} (hη : a.head = η)
    (ha : IndArgsEq E Γ a a) {lv : Name → Level ℓ} {ls : List RawLevel} (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params)) (k : ι.Cls) {t : IndType}
    (hG : GroupRead E (interp (blockTerms Φ) E pl lv) Γ v (a.grp E k.1) (S.group Φ b ls Ds (grpNo k.1)))
    (ht : (S.group Φ b ls Ds (grpNo k.1)).block.types[k.2.val]? = some t) :
    InstRead E (interp (blockTerms Φ) E pl lv) Γ v (a.grp E k.1) k.2 t.name (S.group Φ b ls Ds (grpNo k.1)).levels
      (S.group Φ b ls Ds (grpNo k.1)).params (S.typeTree Φ b ls Ds (clsNo k) t) := by
  obtain ⟨g, s⟩ := k
  have h1 := hG.inst s t ht
  cases g with
  | some g => exact h1
  | none =>
    refine ⟨h1.const, h1.args, ?_⟩
    obtain ⟨x, h2, h3⟩ := h.own_at hn hu pre hp hl hD (hb.applied hη hl hD) s ho
    have e : carry pre.sigs a.levels a.params ((I.indices s).pi (.sort I.level)) =
        ((a.block E).indexTele a.levels s a.params).pi (.sort (a.block E).level{a.levels}) := by
      rw [IndArgs.block, hη, hI]
      simp [carry, Expr.map, Inductive.indexTele, Ctx.map_pi, Ctx.pi_instL, Ctx.pi_subst]
      rfl
    rw [e] at h3
    have h4 : S.typeTree Φ b ls Ds (clsNo ⟨none, s⟩) t = S.at_ (b.types.map (·.name)) ls Ds x.2 := by
      rw [typeTree, ite_eq_left (show (clsNo ⟨none, s⟩ : Nat × Nat).1 = 0 from rfl)]
      change S.at_ _ ls Ds ((S.own[s.val]?).getD _).2 = _
      rw [h2]; rfl
    obtain ⟨_, h5⟩ := h1.indices.right
    rw [h4]
    exact .of_go h3 h5

end Soulgem
