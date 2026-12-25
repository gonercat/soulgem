module

public import Soulgem.Theory.Blocks.Good

/-! The block that a good skeleton states, up to the forms of its fields. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {S : Skel}
  {Ix : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem Pushed.mem {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {v' : Val ζ ℓ m} (h : Pushed v xs v') :
    ∀ x a, v' x = some a → x ∈ xs ∨ ∃ b, v x = some b := by
  induction h with
  | nil => exact fun x a hx => .inr ⟨a, hx⟩
  | cons y _ ih =>
    intro x a hx
    unfold pushVal at hx
    split at hx
    · next e => exact .inl (e ▸ List.mem_cons_self)
    · obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp hx
      exact (ih x b hb).imp (List.mem_cons_of_mem _) id

namespace Skel

@[reducible] def sig (S : Skel) (proj : Fin S.types.length → Bool) (elim : Bool) (κ : Fin S.insts.length → IndSig) : IndSig :=
  .mk S.lps.length S.params.length
    ⟨S.types.length, fun s => S.types[s].indices.length, fun s => S.types[s].ctors.length,
      fun s c => S.types[s].ctors[c].fields.length⟩ (fun s => S.eta.getD s.val false) proj elim κ

structure Stated (S : Skel) (Φ : Table) (D : Set Name) (E : Env ζ) (pl : Place) (Ix : Inductive ζ ι)
    (vP : Val ζ ι.nlevels ι.nparams) (vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)) : Prop where
  base : Base S Φ D E pl Ix vP vT
  scope : Scope (S.int Φ E pl ι.nlevels) E Ix.params vP S.paramLocals .param
  vars : ∀ (w : Fin ι.nparams) y, S.params[w.val]? = some y → vP y.1 = some (.var w)
  params : TypedTele (typing E) .nil Ix.params
  indices : ∀ s, TypedTele (typing E) Ix.params (Ix.indices s)
  fields : ∀ s c f, E[Ix.ctx ++ Ix.types.tele s c f.val f.isLt.le] ⊢ Ix.types.type s c f : .sort (Ix.types.fieldLevel s c f)
  levelOK : ∀ s c f, Ix.LevelOK (Ix.types.fieldLevel s c f)
  targets : ∀ s c i, E[Ix.ctx ++ Ix.types.tele s c _ le_rfl] ⊢ Ix.types.target s c i :
    (((Ix.indices s).proj i).subst (Fin.append
      (fun v => .var ((v.castAdd _).castAdd _)) fun j => Ix.types.target s c (j.castLE i.isLt.le)))

theorem Good.stated (proj : Fin S.types.length → Bool) (elim : Bool) (hG : S.Good Φ D) (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome) :
    ∃ (κ : _) (Ix : Inductive ζ (S.sig proj elim κ)) (vP : _) (vT : _), S.Stated Φ D E pl Ix vP vT := by
  have hw := hE.envWF
  have hκ (g : Fin S.insts.length) : ∃ (κ : IndSig) (η : Head ζ (.inductive κ)) (b : RawBlock), pl S.insts[g].head = some η.position ∧
      Φ.decl S.insts[g].head = some (.block b) ∧ Shape b κ := by
    have hJ := hG.insts g.val _ (List.getElem?_eq_getElem g.isLt)
    obtain ⟨own, depth, h1, _⟩ := hJ.group
    obtain ⟨b, _, hd, _⟩ := h1.block
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hD _ hJ.head)
    obtain ⟨κ, η, h2, h3, _⟩ := hE.reads hi hd
    exact ⟨κ, η, b, (Sigs.position_of_lookup h2) ▸ hi, hd, h3.shape⟩
  choose κ η b hη hd hsh using hκ
  obtain ⟨vP, Δp, p1, p2, p3, p4⟩ := hG.reads_params (ι := S.sig proj elim κ) hE hD rfl
  have hown (s : Fin S.types.length) : ∃ x, S.own[s.val]? = some x :=
    ⟨_, List.getElem?_eq_getElem (hG.own.1.symm ▸ s.isLt)⟩
  choose own₀ hown using hown
  have hix (s : Fin S.types.length) := hG.reads_indices hE hD p3 (List.getElem?_eq_getElem s.isLt) (hown s)
  choose vI Θ i1 i2 i3 using hix
  let lv : Level S.lps.length := S.level.eval (levelAt S.lps)
  obtain ⟨vT, t1⟩ := ReadsTele.ofTypes (ts := fun s : Fin S.types.length => (Θ s).pi (.sort lv)) hG.own.1
    (fun j x hx => by
      obtain rfl := Option.some.inj ((hown j).symm.trans hx)
      exact i3 j) hG.own.2.1 hG.own.2.2
  have hPok : E[Δp] ⊢ ok := p3.wf
  have hTok : E[Δp ++ Ctx.ofTypes fun s : Fin S.types.length => (Θ s).pi (.sort lv)] ⊢ ok := by
    refine TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun s => ?_) hPok
    obtain ⟨u, hu⟩ := Ctx.pi_isType (e := .sort lv) (TeleWF.appendCtxWF (TypedTele.teleWF (i2 s)) hPok) .sortDF
    exact ⟨u, trivial, hu⟩
  have hTr : ReadsTele (S.int Φ E pl S.lps.length) vP ((typesOf 0 S.own).map Prod.fst) vT _ := (typesOf_fst 0 S.own).symm ▸ t1
  have hTv := hTr.values hG.own.2.1
  have hs : Scope (S.int Φ E pl (S.sig proj elim κ).nlevels) E (Δp ++ Ctx.ofTypes fun s : Fin S.types.length => (Θ s).pi (.sort lv)) vT
      S.locals (Roles.bind .param none : Roles ζ (S.sig proj elim κ) _) := by
    refine p3.tele hTr hTok hG.own.2.1 (fun i r hi => ?_) fun j z hz => ?_
    · rw [Roles.bind_cast]; exact (RRole.is_subst _).mpr hi
    · rw [(typesOf_get hG.own.1 j hz).2, Roles.bind_new]; exact clsNo_eq (ι := S.sig proj elim κ) none j
  have hc (s : Fin S.types.length) (c : Fin S.types[s].ctors.length) := hG.reads_ctor hE hD hs
    (List.getElem?_eq_getElem s.isLt) (hown s) (List.getElem?_eq_getElem c.isLt)
  choose vC Δc tc c1 c2 c3 c5 c4 using hc
  have hus (g : Fin S.insts.length) : ∃ us : Fin (κ g).nlevels → Level S.lps.length,
      S.insts[g].levels.map (·.eval (levelAt S.lps)) = List.ofFn us := by
    have h1 := (hG.insts g.val _ (List.getElem?_eq_getElem g.isLt)).sizes _ (hd g)
    have h2 : S.insts[g].levels.length = (κ g).nlevels := h1.1.symm.trans (hsh g).levels
    exact ⟨fun i => (S.insts[g].levels[Fin.cast h2.symm i]).eval (levelAt S.lps),
      List.ext_getElem (by simpa using h2) fun i _ _ => by simp⟩
  choose us hus using hus
  have ha (g : Fin S.insts.length) : ∃ xs, ReadsArgs (S.int Φ E pl (S.sig proj elim κ).nlevels) vT S.insts[g].params xs ∧
      IndArgsEq E (Δp ++ Ctx.ofTypes fun s : Fin S.types.length => (Θ s).pi (.sort lv)) (⟨η g, us g, xs⟩ : IndArgs ζ _ _ (κ g)) ⟨η g, us g, xs⟩ := by
    have hJ := hG.insts g.val _ (List.getElem?_eq_getElem g.isLt)
    obtain ⟨own, depth, h1, _⟩ := hJ.group
    obtain ⟨s, C, hC, hX⟩ := h1.typed
    exact Skel.args_typed hE hD hs (List.getElem?_eq_getElem g.isLt) (hη g) (hus g) hC hX
      ((hJ.sizes _ (hd g)).2.symm.trans (hsh g).nparams) h1.has h1.consts
  choose xs a1 a2 using ha
  let Ix : Inductive ζ (S.sig proj elim κ) :=
    { params := Δp
      types :=
        { indices := Θ
          level := lv
          fieldLevel := fun s c f => (S.types[s].ctors[c].fields[f]).2.eval (levelAt S.lps)
          type := fun s c f => (Δc s c).proj f
          target := tc }
      inst := fun g => ⟨η g, us g, xs g⟩
      forms := fun _ _ _ _ => .const }
  have htele (s c) : Ix.types.tele s c _ le_rfl = Δc s c := Ctx.ofEntries_proj (Δc s c)
  have hT {s : Fin S.types.length} {T} (h : S.types[s.val]? = some T) : S.types[s] = T :=
    Option.some.inj ((List.getElem?_eq_getElem s.isLt).symm.trans h)
  have hP : S.Parts Φ E pl Ix vP vT :=
    { lps := rfl
      params := p1
      own := t1
      level := rfl
      types := rfl
      nctors := fun s T h => by cases hT h; rfl
      indices := fun s T h => by cases hT h; exact ⟨_, i1 s⟩
      ctors := fun s c T C h h' => by
        cases hT h
        obtain rfl : S.types[s].ctors[c] = C := Option.some.inj ((List.getElem?_eq_getElem c.isLt).symm.trans h')
        refine ⟨vC s c, (htele s c).symm ▸ c1 s c, c3 s c, fun f y hy => ?_⟩
        obtain rfl : S.types[s].ctors[c].fields[f] = y := Option.some.inj ((List.getElem?_eq_getElem f.isLt).symm.trans hy)
        rfl
      eta := fun s => rfl
      ninsts := rfl
      insts := fun g J h => by
        obtain rfl : S.insts[g] = J := Option.some.inj ((List.getElem?_eq_getElem g.isLt).symm.trans h)
        exact ⟨hη g, hus g, a1 g⟩ }
  have hB : Base S Φ D E pl Ix vP vT :=
    { builds := hE
      reads := hP
      names := hD
      ctxOk := hTok
      insts := a2
      levels := fun g => by
        have hJ := hG.insts g.val _ (List.getElem?_eq_getElem g.isLt)
        obtain ⟨own, depth, h1, _⟩ := hJ.group
        obtain ⟨b', T, h2, hT, hsp, _⟩ := h1.block
        cases (hd g).symm.trans h2
        have hcut (s : Nat) (h : s < (κ g).nsorts) t (ht : (b g).types[s]? = some t) := ((hsh g).ctors ⟨s, h⟩ t ht).1
        obtain ⟨_, _, h3⟩ := opened_reads hE (hd g) (hη g) (a := Ix.inst g) rfl (hus g) (a1 g) (fun s t ht => by
          have := hsp t (List.mem_of_getElem? ht)
          rwa [(hsh g).nparams, hcut s.val s.isLt t ht] at this) hT
        obtain ⟨s, t, f, l, ht, h4, h5⟩ := hJ.level _ (hd g)
        have hs' : s < (κ g).nsorts := (hsh g).types ▸ (List.getElem?_eq_some_iff.mp ht).1
        rw [(hsh g).nparams, hcut s hs' t ht] at h4
        exact (h3 ⟨s, hs'⟩ t f l ht h4).symm.trans (h5 _)
      scope := hs
      params := fun y hy => by
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
        have h1 : S.params[i]? = some y := e ▸ List.getElem?_eq_getElem hi
        refine ⟨⟨i, hi⟩, h1, p4 ⟨i, hi⟩ y h1, ?_⟩
        have h2 := hTv.1 y.1 .param (List.mem_reverse.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩))
        rw [p4 ⟨i, hi⟩ y h1] at h2
        exact h2.trans (congrArg some (Expr.var_wkN _ _))
      own := fun s x hx => hTv.2 s _ (typesOf_at hG.own.1 s hx)
      dom := fun x a hx => by
        rcases p1.pushed.mem x a hx with h | ⟨_, h⟩
        · obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.mem_reverse.mp h)
          exact ⟨y, hy, e⟩
        · cases h
      has := fun J hJ P hP => by
        obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hJ
        obtain ⟨own, depth, h1, _⟩ := (hG.insts g _ (List.getElem?_eq_getElem hg)).group
        exact h1.has P hP }
  refine ⟨κ, Ix, vP, vT, hB, p3, p4, p2, i2, fun s c f => ?_, fun s c f => ?_, fun s c i => ?_⟩
  · exact c2 s c f _ (List.getElem?_eq_getElem f.isLt)
  · have := (hG.fields _ (List.getElem_mem s.isLt) _ (List.getElem_mem c.isLt) _ (List.getElem_mem f.isLt)).2
    exact this.imp (fun h => h _) fun h => h _
  · have h1 := hTv.2 s _ (typesOf_at hG.own.1 s (hown s))
    obtain ⟨X, h2⟩ := c4 s c _ h1
    have h3 := (hTok.var (s.natAdd S.params.length)).wkN (Δ := Δc s c)
    rw [Ctx.get_append_ofTypes, Expr.var_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst] at h3
    have hok : E[Ix.ctx ++ Δc s c] ⊢ ok := c5 s c
    rw [htele]
    refine (Ctx.args_open hw hok (σ := fun v => .var ((v.castAdd _).castAdd _)) (fun i => (Θ s).proj i) (T := .sort lv) ?_ h2).1 i
    rw [Ctx.ofEntries_proj]
    exact h3

end Skel

end Soulgem
