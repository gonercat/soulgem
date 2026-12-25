module

public import Soulgem.Theory.Blocks.Groups

/-! The facts about the groups of a block are sound: containers. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m k : Nat} {S : Skel}
  {Ix : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem typesOf_fst (g : Nat) (own : List (Nat × Tree)) : (typesOf g own).map Prod.fst = own.reverse := by
  refine List.ext_getElem? fun i => ?_
  simp [typesOf, List.map_reverse, List.map_map, Function.comp_def]

theorem typesOf_get {g : Nat} {own : List (Nat × Tree)} (hl : own.length = k) (j : Fin k) {z}
    (h : (typesOf g own)[k - 1 - j.val]? = some z) : own[j.val]? = some z.1 ∧ z.2 = .type (g, j.val) := by
  have := j.isLt
  rw [typesOf, List.getElem?_reverse (by simp; omega)] at h
  simp only [List.length_map, List.length_zipIdx, List.getElem?_map, List.getElem?_zipIdx, Option.map_map,
    Option.map_eq_some_iff, hl, Nat.zero_add] at h
  obtain ⟨x, h1, rfl⟩ := h
  have e : k - 1 - (k - 1 - j.val) = j.val := by omega
  rw [e] at h1
  exact ⟨h1, by simp [e]⟩

theorem mem_typesOf {g : Nat} {own : List (Nat × Tree)} {x r} (h : (x, r) ∈ typesOf g own) :
    ∃ s, own[s]? = some x ∧ r = .type (g, s) := by
  simp only [typesOf, List.mem_reverse, List.mem_map] at h
  obtain ⟨⟨y, s⟩, h1, h2⟩ := h
  cases h2
  exact ⟨s, by simpa using List.mem_zipIdx_iff_getElem?.mp h1, rfl⟩

theorem typesOf_mem {g s : Nat} {own : List (Nat × Tree)} {x} (h : own[s]? = some x) :
    (x, .type (g, s)) ∈ typesOf g own := by
  simp only [typesOf, List.mem_reverse, List.mem_map]
  exact ⟨(x, s), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

theorem Skel.mem_locals {x r} (h : (x, r) ∈ S.locals) :
    (∃ s, S.own[s]? = some x ∧ r = .type (0, s)) ∨ ∃ y ∈ S.params, y.1 = x ∧ r = .param := by
  rcases List.mem_append.mp h with h | h
  · exact .inl (mem_typesOf h)
  · simp only [List.mem_reverse, List.mem_map] at h
    obtain ⟨y, h1, h2⟩ := h
    cases h2
    exact .inr ⟨y, h1, rfl, rfl⟩

theorem args_exist {I : Interp ζ ℓ} {v : Val ζ ℓ n} {f : Tree} : ∀ {k : Nat} {ts : List Tree} {e}, ts.length = k →
    go I v ([]) (f.apps ts) = some e → ∃ (f' : Expr ζ ℓ n) (xs : Fin k → Expr ζ ℓ n), go I v ([]) f = some f' ∧
      ReadsArgs I v ts xs ∧ e = f'.apps xs := by
  intro k
  induction k with
  | zero =>
    intro ts e hl h
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨e, fun i => i.elim0, h, by simp [ReadsArgs], by simp⟩
  | succ k ih =>
    intro ts e hl h
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, t, rfl⟩
    · simp at hl
    · simp only [Tree.apps, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, go,
        Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨g, h1, a, h2, rfl⟩ := h
      obtain ⟨f', xs, h3, h4, rfl⟩ := ih (by simpa using hl) h1
      refine ⟨f', Fin.snoc (α := Expr ζ ℓ n) xs a, h3, ?_, ?_⟩
      · unfold ReadsArgs at *
        rw [List.concat_eq_append, List.ofFn_succ_last]
        simpa using List.Forall₂.append h4 (.cons h2 .nil)
      · rw [Expr.apps_last]; simp

structure Base (S : Skel) (Φ : Table) (D : Set Name) (E : Env ζ) (pl : Place) (Ix : Inductive ζ ι)
    (vP : Val ζ ι.nlevels ι.nparams) (vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)) : Prop where
  builds : Builds (theBlocks Φ) E pl
  reads : S.Parts Φ E pl Ix vP vT
  names : ∀ c ∈ D, (pl c).isSome
  ctxOk : E[Ix.ctx] ⊢ ok
  insts : ∀ g, IndArgsEq E Ix.ctx (Ix.inst g) (Ix.inst g)
  levels : ∀ g, ((Ix.inst g).block E).level{(Ix.inst g).levels} = Ix.level
  scope : Scope (S.int Φ E pl ι.nlevels) E Ix.ctx vT S.locals (Roles.bind .param none)
  params : ∀ x ∈ S.params, ∃ w : Fin ι.nparams, S.params[w.val]? = some x ∧ vP x.1 = some (.var w) ∧
    vT x.1 = some (.var (w.castAdd _))
  own : ∀ (s : Fin ι.nsorts) x, S.own[s.val]? = some x → vT x = some (.var (s.natAdd _))
  dom : ∀ x a, vP x = some a → ∃ y ∈ S.params, y.1 = x
  has : ∀ J ∈ S.insts, ∀ P ∈ J.params, S.locals.Has P

structure Over (S : Skel) (hm : ι.nparams ≤ m) (v : Val ζ ι.nlevels m) (L : Locals) : Prop where
  known : ∀ x r, (x, r) ∈ L → (∃ g s, r = .type (g + 1, s)) ∨ (x, r) ∈ S.locals
  mem : ∀ x ∈ S.params, (x.1, .param) ∈ L
  params : ∀ (w : Fin ι.nparams) x, S.params[w.val]? = some x → v x.1 = some (.var (w.castLE hm))

def rawClose (E : Env ζ) (Ix : Inductive ζ ι) (R : Roles ζ ι n) : Subst ζ ι.nlevels n (ι.nparams + ι.nsorts) := fun i =>
  match R i with
  | .type ⟨some g, s⟩ => (((Ix.inst g).head.formerTerm E s){(Ix.inst g).levels}).wkClosed.apps (Ix.inst g).params
  | _ => Ix.close E R i

theorem Skel.former_go (hE : Builds (theBlocks Φ) E pl) {g s : Nat} {J : RInst} (hJ : S.insts[g]? = some J) {κ : IndSig}
    {η : Head ζ (.inductive κ)} (h1 : pl J.head = some η.position) {us : Fin κ.nlevels → Level ℓ}
    (h2 : J.levels.map (·.eval (levelAt S.lps)) = List.ofFn us) {C : Tree} (hC : S.former Φ g s = some C) :
    ∃ h : s < κ.nsorts, ∀ {n : Nat} (v : Val ζ ℓ n), go (S.int Φ E pl ℓ) v ([]) C = some ((η.formerTerm E ⟨s, h⟩){us}).wkClosed := by
  simp only [Skel.former, hJ, Option.bind_some] at hC
  split at hC
  · next b hd =>
    obtain ⟨t, h5, rfl⟩ := Option.map_eq_some_iff.mp hC
    obtain ⟨κ', η', h6, hr, _⟩ := hE.reads h1 hd
    rw [Sigs.lookup_position] at h6
    cases h6
    have hs : s < κ.nsorts := by
      rw [← hr.shape.types]; exact (List.getElem?_eq_some_iff.mp h5).1
    refine ⟨hs, fun v => ?_⟩
    have h7 : blockTerm E η b t.name = some ⟨_, η.formerTerm E ⟨s, hs⟩⟩ :=
      blockTerm_of (Φ.names_nodup hd) (p := Part.type ⟨s, hs⟩) (by simp [Part.name, h5]) E _
    have htn : t.name ∈ b.names := by
      simp only [RawBlock.names, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨t, List.mem_of_getElem? h5, rfl⟩)
    simp only [go, Option.map_eq_some_iff]
    refine ⟨_, ?_, rfl⟩
    have hlen : (List.ofFn us).length = κ.nlevels := by simp
    simp only [interp, trConst, Φ.home_of_declares hd htn, h1, Option.bind_some, Sigs.lookup_position, headTerm, hd,
      theBlocks, h7, h2, atLevels, dite_eq_left hlen]
    congr 2
    funext i
    simp [argLevels]
  · cases hC

theorem Skel.former_atoms {g s : Nat} {C : Tree} (hC : S.former Φ g s = some C) : C.atoms = ∅ := by
  simp only [Skel.former, Option.bind_eq_some_iff] at hC
  obtain ⟨_, _, h4⟩ := hC
  split at h4
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h4; rfl
  · cases h4

theorem Skel.args_typed (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome) {Γ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m}
    {v : Val ζ ι.nlevels m} {L : Locals} (hs : Scope (S.int Φ E pl ι.nlevels) E Γ v L R) {g s : Nat} {J : RInst}
    (hJ : S.insts[g]? = some J) {κ : IndSig} {η : Head ζ (.inductive κ)} (h1 : pl J.head = some η.position)
    {us : Fin κ.nlevels → Level ι.nlevels} (h2 : J.levels.map (·.eval (levelAt S.lps)) = List.ofFn us) {C : Tree}
    (hC : S.former Φ g s = some C) {Ds : List Tree} 
    (hX : ∀ w : World (theBlocks Φ), w.Sat (C.apps Ds) → w.IsTyped (C.apps Ds)) (hl : Ds.length = κ.nparams)
    (hh : ∀ t ∈ Ds, L.Has t) (hc : ∀ t ∈ Ds, t.consts Φ ⊆ D) :
    ∃ xs, ReadsArgs (S.int Φ E pl ι.nlevels) v Ds xs ∧ IndArgsEq E Γ (⟨η, us, xs⟩ : IndArgs ζ ι.nlevels m κ) ⟨η, us, xs⟩ := by
  obtain ⟨hs', hf⟩ := S.former_go hE hJ h1 h2 hC
  have hCa := Skel.former_atoms hC
  have here : Scope.Here Φ pl L (C.apps Ds) := by
    refine ⟨fun c hc' => ?_, fun x hx => ?_⟩
    · rw [Tree.consts_apps] at hc'
      rcases hc' with h | ⟨t, ht, h⟩
      · exact placed_of_go C (fun x hx => by rw [hCa] at hx; exact hx.elim) (hf v) c h
      · exact hD c (hc t ht h)
    · rw [Tree.atoms_apps, hCa] at hx
      rcases hx with hx | ⟨t, ht, hx⟩
      exacts [hx.elim, hh t ht x hx]
  obtain ⟨t', X', h4, h5⟩ := hX (hs.world hE) (hs.sat hE here)
  obtain ⟨f', xs, h6, h7, rfl⟩ := args_exist hl h4
  cases (hf v).symm.trans h6
  refine ⟨xs, h7, rfl, rfl, ?_⟩
  have h8 := ((η.formerTerm_typed hE.envWF ⟨s, hs'⟩).instLevel us).wkClosed (Γ := Γ)
  rw [Head.formerCtx, Ctx.append_pi, Ctx.pi_instL] at h8
  exact ((E.get η).block.forall_paramSubst _ (Defeq E Γ)).mp (Ctx.args_closed hE.envWF hs.wf _ h8 h5).1

section

variable (h0 : Base S Φ D E pl Ix vP vT)
include h0

theorem Base.former {g : Fin ι.ninsts} {s : Nat} {C : Tree} (hC : S.former Φ g.val s = some C) :
    ∃ h : s < (ι.insts g).nsorts, ∀ {n : Nat} (v : Val ζ ι.nlevels n), go (S.int Φ E pl ι.nlevels) v ([]) C =
      some (((Ix.inst g).head.formerTerm E ⟨s, h⟩){(Ix.inst g).levels}).wkClosed :=
  have hJ := List.getElem?_eq_getElem (l := S.insts) (i := g.val) (h0.reads.ninsts.symm ▸ g.isLt)
  have ⟨h1, h2, _⟩ := h0.reads.insts g _ hJ
  S.former_go h0.builds hJ h1 h2 hC

theorem Base.rawClose {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} (hc : E[Ix.ctx] ⊢ Ix.close E R ⊣ Γ) :
    E[Ix.ctx] ⊢ Ix.close E R ≡ rawClose E Ix R ⊣ Γ := by
  intro i
  have h1 := hc i
  unfold Soulgem.rawClose
  split
  · next g s hR =>
    have h2 := IndArgs.former_value h0.builds.envWF h0.ctxOk (h0.insts g) s
    have h3 : Ix.close E R i = (Ix.inst g).former E s := by simp only [Inductive.close, hR, Inductive.former]
    rw [h3] at h1 ⊢
    exact h2.symm.retype h0.builds.envWF h0.ctxOk h1
  · exact h1

theorem Base.swap {hm : ι.nparams ≤ m} {Γ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m} {v : Val ζ ι.nlevels m} {L : Locals}
    (hs : Scope (S.int Φ E pl ι.nlevels) E Γ v L R) (ho : Over S hm v L) (hp : ∀ w, R (w.castLE hm) = .param w) {z}
    (hz : S.Closes Φ L z) {t : Tree} {e} (ht : L.Has t) (h : go (S.int Φ E pl ι.nlevels) v ([]) t = some e) :
    go (S.int Φ E pl ι.nlevels) vT ([]) (t.swap z) = some (e.subst (Soulgem.rawClose E Ix R)) := by
  classical
  let v' : Val ζ ι.nlevels m := fun x => if ∃ r, (x, r) ∈ L then v x else none
  rw [go_congr _ t v v' ([]) fun x hx => ?_] at h
  · refine go_swap z t (fun x a hx => ?_) h
    simp only [v'] at hx
    split at hx
    · next hr =>
      obtain ⟨r, hr⟩ := hr
      obtain ⟨i, h1, h2, _⟩ := hs.sees x r hr
      cases h1.symm.trans hx
      have h3 := hz x r hr
      rcases ho.known x r hr with ⟨g, s, rfl⟩ | h4
      · obtain ⟨C, J, h5, h6, h7⟩ := h3
        have hg : g < ι.ninsts := h0.reads.ninsts ▸ (List.getElem?_eq_some_iff.mp h6).1
        obtain ⟨hs', h8⟩ := h0.former (g := ⟨g, hg⟩) h5
        simp only [swapAt, h7, Option.getD_some]
        rw [(h0.reads.insts ⟨g, hg⟩ J h6).2.2.apps (h8 vT)]
        cases hR : R i with
        | param | field => rw [hR] at h2; cases h2
        | type k =>
          rw [hR] at h2
          have h9 : k = ⟨some ⟨g, hg⟩, ⟨s, hs'⟩⟩ := clsNo_inj h2
          subst h9
          simp only [Expr.subst, Soulgem.rawClose, hR]
      · rcases S.mem_locals h4 with ⟨s, h5, rfl⟩ | ⟨y, h5, rfl, rfl⟩
        · have hsn : s < ι.nsorts := by
            have := (List.getElem?_eq_some_iff.mp h5).1
            have := h0.reads.own.length
            simp at this; omega
          have h6 := h0.own ⟨s, hsn⟩ x h5
          simp only [swapAt, show z x = none from h3, Option.getD_none, go, h6]
          cases hR : R i with
          | param | field => rw [hR] at h2; cases h2
          | type k =>
            rw [hR] at h2
            have h9 : k = ⟨none, ⟨s, hsn⟩⟩ := clsNo_inj h2
            subst h9
            simp only [Expr.subst, Soulgem.rawClose, hR, Inductive.close, Inductive.former]
        · obtain ⟨w, h6, _, h7⟩ := h0.params y h5
          have h8 := ho.params w y h6
          cases h1.symm.trans h8
          simp only [swapAt, show z y.1 = none from h3, Option.getD_none, go, h7]
          simp only [Expr.subst, Soulgem.rawClose, hp w, Inductive.close]
    · cases hx
  · obtain ⟨r, hr, _⟩ := ht x hx
    simp only [v']
    rw [ite_eq_left ⟨r, hr⟩]

end

end Soulgem
