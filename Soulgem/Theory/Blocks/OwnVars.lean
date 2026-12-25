module

public import Soulgem.Theory.Blocks.NestScan
public import Soulgem.Theory.Blocks.Reads

/-! The types of a block as variables; the spelling of levels does not matter here. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n : Nat}

theorem go_ownVars (I : Interp ζ ℓ) (Ss ps : List Name) (np : Nat) (t : Tree) : ∀ {n d : Nat} (val : Val ζ ℓ n)
    (bv owns : List (Expr ζ ℓ n)), bv.length = d → (∀ i A, i < Ss.length → val (i, A) = owns[i]?) →
    (∃ (ζ' : Sigs) (k m : Nat) (J : Interp ζ' k) (bv' : List (Expr ζ' k m)), bv'.length = d ∧ (go J noVal bv' t).isSome) →
    go I val bv (t.own Ss ps np d) = go I noVal (bv ++ owns) (ownVars Ss ps np d t) ∧
      ∀ qs, (t.own Ss ps np d).levelsIn qs = (ownVars Ss ps np d t).levelsIn qs := by
  have up {n : Nat} {val : Val ζ ℓ n} {owns : List (Expr ζ ℓ n)} (h : ∀ i A, i < Ss.length → val (i, A) = owns[i]?)
      (i : Nat) (A : Tree) (hi : i < Ss.length) : val.up (i, A) = (owns.map Expr.wk)[i]? := by
    simp [Val.up, h i A hi]
  have step {n d : Nat} {val : Val ζ ℓ n} {bv owns : List (Expr ζ ℓ n)} {t : Tree} (hb : bv.length = d)
      (hv : ∀ i A, i < Ss.length → val (i, A) = owns[i]?)
      (h : (List.range Ss.length).find? (fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d)) = none →
        go I val bv (t.own Ss ps np d) = go I noVal (bv ++ owns) (ownVars Ss ps np d t) ∧
          ∀ qs, (t.own Ss ps np d).levelsIn qs = (ownVars Ss ps np d t).levelsIn qs) :
      go I val bv (t.own Ss ps np d) = go I noVal (bv ++ owns) (ownVars Ss ps np d t) ∧
        ∀ qs, (t.own Ss ps np d).levelsIn qs = (ownVars Ss ps np d t).levelsIn qs := by
    cases hf : (List.range Ss.length).find? (fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d)) with
    | none => exact h hf
    | some i =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have e1 : t.own Ss ps np d = .atom i (.sort .zero) := by unfold Tree.own; rw [hf]
      have e2 : ownVars Ss ps np d t = .bvar (d + i) := by unfold ownVars; rw [hf]
      rw [e1, e2]
      refine ⟨?_, fun _ => rfl⟩
      simp only [go]
      rw [hv i _ hi, List.getElem?_append_right (by omega)]
      congr 1; omega
  have wk {ζ' : Sigs} {k m d : Nat} {bv : List (Expr ζ' k m)} (h : bv.length = d) : (upBv bv).length = d + 1 := by simp [upBv, h]
  induction t with
  | atom => rintro n d val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h⟩; simp [go] at h
  | bvar j =>
    rintro n d val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h⟩
    refine step hb hv fun hf => ?_
    have e1 : (Tree.bvar j).own Ss ps np d = .bvar j := by unfold Tree.own; rw [hf]
    have e2 : ownVars Ss ps np d (.bvar j) = .bvar j := by unfold ownVars; rw [hf]
    rw [e1, e2]
    refine ⟨?_, fun _ => rfl⟩
    have : j < d := by simpa [go, hb'] using h
    simp only [go]
    rw [List.getElem?_append_left (by omega)]
  | sort l | const c l | lit l =>
    rintro n d val bv owns hb hv -
    refine step hb hv fun hf => ?_
    unfold Tree.own ownVars; rw [hf]
    exact ⟨rfl, fun _ => rfl⟩
  | app a b i1 i2 =>
    rintro n d val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h⟩
    refine step hb hv fun hf => ?_
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, y, h2, -⟩ := h
    have h1 := i1 val bv owns hb hv ⟨ζ', k, m, J, bv', hb', Option.isSome_iff_exists.mpr ⟨_, h1⟩⟩
    have h2 := i2 val bv owns hb hv ⟨ζ', k, m, J, bv', hb', Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩
    unfold Tree.own ownVars; rw [hf]
    exact ⟨by simp only [go, h1.1, h2.1], fun _ => by simp only [Tree.levelsIn, h1.2, h2.2]⟩
  | lam a b i1 i2 | pi a b i1 i2 =>
    rintro n d val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h⟩
    refine step hb hv fun hf => ?_
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, y, h2, -⟩ := h
    have h1 := i1 val bv owns hb hv ⟨ζ', k, m, J, bv', hb', Option.isSome_iff_exists.mpr ⟨_, h1⟩⟩
    have h2 := i2 val.up (upBv bv) (owns.map Expr.wk) (wk hb) (up hv) ⟨ζ', k, _, J, upBv bv', wk hb', Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩
    unfold Tree.own ownVars; rw [hf]
    exact ⟨by simp only [go, h1.1, h2.1, upBv_append, noVal_up], fun _ => by simp only [Tree.levelsIn, h1.2, h2.2]⟩
  | letE a b c i1 i2 i3 =>
    rintro n d val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h⟩
    refine step hb hv fun hf => ?_
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, y, h2, z, h3, -⟩ := h
    have h1 := i1 val bv owns hb hv ⟨ζ', k, m, J, bv', hb', Option.isSome_iff_exists.mpr ⟨_, h1⟩⟩
    have h2 := i2 val bv owns hb hv ⟨ζ', k, m, J, bv', hb', Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩
    have h3 := i3 val.up (upBv bv) (owns.map Expr.wk) (wk hb) (up hv) ⟨ζ', k, _, J, upBv bv', wk hb', Option.isSome_iff_exists.mpr ⟨_, h3⟩⟩
    unfold Tree.own ownVars; rw [hf]
    exact ⟨by simp only [go, h1.1, h2.1, h3.1, upBv_append, noVal_up],
      fun _ => by simp only [Tree.levelsIn, h1.2, h2.2, h3.2]⟩
  | proj S i e ih =>
    rintro n d val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h⟩
    refine step hb hv fun hf => ?_
    have h1 : (go J noVal bv' e).isSome := by
      simp only [go] at h
      split at h
      · simpa using h
      · cases h
    have h1 := ih val bv owns hb hv ⟨ζ', k, m, J, bv', hb', h1⟩
    unfold Tree.own ownVars; rw [hf]
    exact ⟨by simp only [go, h1.1], fun _ => by simp only [Tree.levelsIn, h1.2]⟩

namespace Tree

def Clean (N : Name → Prop) (ps : List Name) : Tree → Prop
  | atom _ _ | bvar _ | lit _ => True
  | sort l => l.levelsIn ps
  | const c us => us.all (·.levelsIn ps) ∧ (N c → us = ps.map .param)
  | app f a => f.Clean N ps ∧ a.Clean N ps
  | lam A b | pi A b => A.Clean N ps ∧ b.Clean N ps
  | letE A v b => A.Clean N ps ∧ v.Clean N ps ∧ b.Clean N ps
  | proj _ _ e => e.Clean N ps

variable {N : Name → Prop} {ps : List Name}

theorem Clean.levelsIn {t : Tree} (h : t.Clean N ps) : t.levelsIn ps := by
  induction t with
  | atom | bvar | lit => rfl
  | sort => exact h
  | const => exact h.1
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Tree.levelsIn, h1 h.1, h2 h.2, Bool.and_self]
  | letE _ _ _ h1 h2 h3 => simp only [Tree.levelsIn, h1 h.1, h2 h.2.1, h3 h.2.2, Bool.and_self]
  | proj _ _ _ h1 => exact h1 h

theorem clean_of {t : Tree} (h : t.levelsIn ps) (hn : ∀ c ∈ t.names, ¬ N c) : t.Clean N ps := by
  induction t with
  | atom | bvar | lit => trivial
  | sort => exact h
  | const c us => exact ⟨h, fun h => absurd h (hn c rfl)⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact ⟨h1 h.1 fun c hc => hn c (.inl hc), h2 h.2 fun c hc => hn c (.inr hc)⟩
  | letE _ _ _ h1 h2 h3 =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact ⟨h1 h.1.1 fun c hc => hn c (.inl (.inl hc)), h2 h.1.2 fun c hc => hn c (.inl (.inr hc)), h3 h.2 fun c hc => hn c (.inr hc)⟩
  | proj _ _ _ h1 => exact h1 h fun c hc => hn c (.inr hc)

theorem clean_lift {t : Tree} {s : Nat} : ∀ {c}, (t.lift s c).Clean N ps ↔ t.Clean N ps := by
  induction t with
  | atom | bvar | lit | sort | const => exact Iff.rfl
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact and_congr h1 h2
  | letE _ _ _ h1 h2 h3 => exact and_congr h1 (and_congr h2 h3)
  | proj _ _ _ h => exact h

theorem Clean.put {W : Nat → Tree} (hW : ∀ i, (W i).Clean N ps) {t : Tree} (h : t.Clean N ps) : ∀ {d}, (t.put W d).Clean N ps := by
  induction t with
  | atom | lit | sort | const => exact h
  | bvar i =>
    intro d
    simp only [Tree.put]
    split
    · trivial
    · exact clean_lift.mpr (hW _)
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact ⟨h1 h.1, h2 h.2⟩
  | letE _ _ _ h1 h2 h3 => exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  | proj _ _ _ h1 => exact h1 h

theorem clean_apps {as : List Tree} : ∀ {f : Tree}, (f.apps as).Clean N ps ↔ f.Clean N ps ∧ ∀ a ∈ as, a.Clean N ps := by
  induction as with
  | nil => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
  | cons a as ih =>
    intro f
    refine (ih (f := .app f a)).trans ?_
    simp only [Clean, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem Clean.spine {t : Tree} (h : t.Clean N ps) : (t.spine []).1.Clean N ps ∧ ∀ a ∈ (t.spine []).2, a.Clean N ps :=
  clean_apps.mp ((t.apps_spine []).symm ▸ h : ((t.spine []).1.apps (t.spine []).2).Clean N ps)

theorem levelsIn_own (ps : List Name) : (ps.map RawLevel.param).all (·.levelsIn ps) = true := by
  simp [RawLevel.levelsIn]

theorem clean_ownApp (S : Name) (np d : Nat) : (ownApp S ps np d).Clean N ps := by
  refine clean_apps.mpr ⟨⟨levelsIn_own ps, fun _ => rfl⟩, fun a ha => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  trivial

end Tree

theorem _root_.Metalean.IndSig.eq_flat {ι κ : IndSig} (h1 : κ.nlevels = ι.nlevels) (h2 : κ.nparams = ι.nparams) (h3 : κ.nsorts = ι.nmotives)
    (h4 : ∀ (j : Fin κ.nsorts) (j' : Fin ι.nmotives), j.val = j'.val → κ.nindices j = ι.ar ι.classes[j'])
    (h5 : ∀ (j : Fin κ.nsorts) (j' : Fin ι.nmotives), j.val = j'.val → κ.nctors j = (ι.sigOf ι.classes[j'].1).nctors ι.classes[j'].2)
    (h6 : ∀ (j : Fin κ.nsorts) (j' : Fin ι.nmotives), j.val = j'.val → ∀ (c : Fin (κ.nctors j)) (c' : Fin ((ι.sigOf ι.classes[j'].1).nctors ι.classes[j'].2)),
      c.val = c'.val → κ.nfields j c = (ι.sigOf ι.classes[j'].1).nfields ι.classes[j'].2 c')
    (h7 : ∀ j, κ.eta j = false ∧ κ.proj j = false) (h9 : κ.elim = false) (h8 : κ.ninsts = 0) : κ = ι.flat := by
  obtain ⟨nl, np, ⟨ns, ix, nc, nf⟩, eta, proj, elim, insts⟩ := κ
  dsimp only at *
  subst h1 h2 h3 h8 h9
  obtain rfl : ix = fun j : Fin ι.nmotives => ι.ar ι.classes[j] := funext fun j => h4 j j rfl
  obtain rfl : nc = fun j : Fin ι.nmotives => (ι.sigOf ι.classes[j].1).nctors ι.classes[j].2 := funext fun j => h5 j j rfl
  obtain rfl : nf = fun j : Fin ι.nmotives => (ι.sigOf ι.classes[j].1).nfields ι.classes[j].2 := funext fun j => funext fun c => h6 j j rfl c c rfl
  obtain rfl : eta = fun _ => false := funext fun j => (h7 j).1
  obtain rfl : proj = fun _ => false := funext fun j => (h7 j).2
  obtain rfl : insts = nofun := funext nofun
  rfl

end Soulgem
