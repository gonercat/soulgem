module

public import Soulgem.Rules.Env
public import Soulgem.Rules.Arity

/-! Constants whose values are functions of their arguments. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- A constant of type `tele → res` whose value at the arguments is `g`. -/
structure DC where
  name : Name
  univs : Nat
  tele : Tele
  res : Term
  g : Itp → List Level → Bdy

def DC.const (d : DC) : Const := ⟨d.name, d.univs, pis d.tele d.res⟩

section
variable {E₀ E E' : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}

/-- The type of `d` is a type of `E`, and its value depends on the arguments in the way terms do, for values of constants in `P`. -/
structure DCOK (E : Sig) (S : Sys E₀ n) (v : Nat → Nat) (P : Itp → Prop) (d : DC) : Prop where
  tel : IsTel (E.at (E.H.c d.name)) d.univs [] d.tele
  res : ∃ l, J (E.at (E.H.c d.name)) d.univs (d.tele.reverse ++ []) d.res d.res (.sort l)
  cont : ∀ ls, ContB fun K => d.g K ls
  eq : ∀ K, P K → ∀ ls ls', LvOK E n d.const ls → LvOK E n d.const ls' → LevelsEquiv ls ls' → ∀ ρ σ σ', EnvOK S K (litV S K v) v ((Tele.instL d.tele ls).reverse ++ []) ρ σ σ' → d.g K ls ρ σ = d.g K ls' ρ σ'
  coh : ∀ K, P K → ∀ ls, LvOK E n d.const ls → ∀ ρ σ, EnvOK S K (litV S K v) v ((Tele.instL d.tele ls).reverse ++ []) ρ σ σ → Coh (d.g K ls ρ σ)

variable (S v) in
def DVal (K : Itp) (d : DC) : Prop := ∀ ls, K d.name ls = R S.ops (val S K (litV S K v) v (d.const.type.instL ls) (fun _ => bot) .var)
  (Lams S K (litV S K v) v (Tele.instL d.tele ls) (d.g K ls) (fun _ => bot) .var) (S.cls (d.const.type.instL ls) (.const d.name ls))

theorem DCOK.body {P : Itp → Prop} {d : DC} (hd : DCOK E S v P d) {K : Itp} (hK : P K) {ls : List Level} (hl : LvOK E n d.const ls) :
    Body S K (litV S K v) v ((Tele.instL d.tele ls).reverse ++ []) (d.g K ls) :=
  ⟨fun h => hd.eq K hK _ _ hl hl .rfl _ _ _ h, fun h => (hd.cont ls).env h, fun h => hd.coh K hK _ hl _ _ h⟩

theorem defs_extend {ds : List DC} {I : Itp} (hE : SigOK E) (hc : New E (ds.map DC.const)) (hu : ∀ d ∈ ds, ∀ d' ∈ ds, d.name = d'.name → d = d')
    (hS : Closed (E.add (ds.map DC.const)) S) (hI : IOK E S I (litV S I v) v)
    (hd : ∀ d ∈ ds, DCOK E S v (fun K => (∀ c, E.Has c → K c = I c) ∧ IOK (E.add (ds.map DC.const)) S K (litV S K v) v) d) :
    ∃ K, (∀ c, E.Has c → K c = I c) ∧ IOK (E.add (ds.map DC.const)) S K (litV S K v) v ∧ ∀ d ∈ ds, DVal S v K d := by
  have hE' := (hE.add hc).closed
  let F : Itp → Itp := fun K c ls t => ∃ d ∈ ds, d.name = c ∧ Lams S K (litV S K v) v (Tele.instL d.tele ls) (d.g K ls) (fun _ => bot) .var t
  have hF {K : Itp} {d : DC} (h : d ∈ ds) (ls : List Level) : F K d.name ls = Lams S K (litV S K v) v (Tele.instL d.tele ls) (d.g K ls) (fun _ => bot) .var := D.ext fun t =>
    ⟨fun ⟨d', h1, h2, h3⟩ => hu _ h1 _ h h2 ▸ h3, fun h1 => ⟨d, h, rfl, h1⟩⟩
  have ht {d : DC} (h : d ∈ ds) {ls ls' : List Level} (hl : LvOK E n d.const ls) (hl' : LvOK E n d.const ls') (hq : LevelsEquiv ls ls') :
      TelEq (E.add (ds.map DC.const)) n [] (Tele.instL d.tele ls) (Tele.instL d.tele ls') :=
    (((hd d h).tel.mono (Sig.le_add.at (Nat.le_refl _))).instL hE' (hE.add hc).lev hl.1 hl.2 hl'.2 hq hl.3 .nil).1
  obtain ⟨K, h1, h2, h3⟩ := extend (F := F) hE hc hS hI
    (fun c ls J hJ => cont_exists fun d => by
      by_cases h : d ∈ ds
      · exact cont_and (p := fun _ => d ∈ ds) cont_const (cont_and (p := fun _ => d.name = c) cont_const (((hd d h).cont ls).lams.itp hJ))
      · exact ((funext fun X => D.ext fun t => ⟨fun h1 => (h h1.1).elim, False.elim⟩ : (fun X t => d ∈ ds ∧ _) = fun _ => bot) ▸ cont_const : Cont fun X t => d ∈ ds ∧ _))
    (fun K hK h1 c hc ls hl => by
      obtain ⟨d, h, rfl⟩ := List.mem_map.1 hc
      show Coh (F K d.name ls)
      rw [hF h]; exact (Body.lams hS h1 hE' (ht h hl hl .rfl).tel ((hd d h).body ⟨hK, h1⟩ hl)).coh (σ := .var) .nil)
    (fun K hK h1 c hc ls ls' hl hl' hq => by
      obtain ⟨d, h, rfl⟩ := List.mem_map.1 hc
      show F K d.name ls = F K d.name ls'
      rw [hF h, hF h]
      exact Lams_eq hS h1 hE' (ht h hl hl' hq) .nil fun h2 => (hd d h).eq K ⟨hK, h1⟩ _ _ hl hl' hq _ _ _ h2)
  refine ⟨K, h1, h2, fun d h ls => ?_⟩
  have := h3 _ (List.mem_map_of_mem h) ls
  rw [← hF h]; exact this

/-- The value of a constant at typed arguments, over any signature that has it. -/
theorem DVal.app {P : Itp → Prop} {d : DC} {K : Itp} (hV : DVal S v K d) (hd : DCOK E S v P d) (hK : P K) (hE : SigOK E') (hS : Closed E' S) (hI : IOK E' S K (litV S K v) v)
    (hm : d.const ∈ E'.consts) (hle : E.Le E') {ls : List Level} (hl : LvOK E n d.const ls) {as : List (D × Term)} (hc : ∀ a ∈ as, Coh a.1)
    (hn : as.length = d.tele.length) (hg : Good S (Tele.instL d.tele ls) .var as) :
    let e := ret S K (litV S K v) v (Tele.instL d.tele ls) (fun _ => bot) .var as
    EnvOK S K (litV S K v) v (Tele.instL d.tele ls).reverse e.1 e.2 e.2 ∧
      appD S (K d.name ls) as = R S.ops (val S K (litV S K v) v (d.res.instL ls) e.1 e.2) (d.g K ls e.1 e.2) (S.cls ((d.res.instL ls).subst e.2) (apps (.const d.name ls) (as.map (·.2)))) := by
  obtain ⟨l, hr⟩ := hd.res
  have hl₁ := hl
  have hl := hl.le hle
  have hf := hl₁.3.mono hle.bud
  have h0 := (hd.tel.mono (hle.at (Nat.le_refl _))).instL hE.closed hE.lev hl.1 hl.2 hl.2 .rfl hf .nil
  have hr' := (hr.mono (hle.at (Nat.le_refl _))).instL hE.closed hE.lev hl.1 hl.2 hl.2 .rfl hf h0.2.ctx h0.2.var
  have h1 : d.const.type.instL ls = pis (Tele.instL d.tele ls) (d.res.instL ls) := pis_instL
  obtain ⟨_, h2⟩ := h0.1.tel.pis hr'
  have h3 : S.Eq (.const d.name ls) (.const d.name ls) ((pis (Tele.instL d.tele ls) (d.res.instL ls)).subst .var) :=
    h1 ▸ hS.sub (Δ := []) (.const hm hl.1 hl.2 hl.2 .rfl hl.3 (h1 ▸ h2)) (σ := .var) (σ' := .var) ⟨nofun, nofun, nofun⟩
  have h4 := (appD_R hS hI hE.closed h0.1.tel hr' (hd.body hK hl₁) (EnvOK.nil (ρ := fun _ => bot) (σ := .var)) h3 (by simp [hn]) hc).2 hg
  have h5 := hV ls
  rw [h1] at h5
  rw [subst_var] at h4
  rw [h5]
  exact ⟨by simpa using h4.1, h4.2.2⟩

/-! ### Values that do not change when constants are added -/

variable {K K' : Itp} {P : Name → Prop} (hK : ∀ c, P c → K c = K' c)
include hK

theorem Lams_old {Δ : Tele} (h : ∀ A ∈ Δ, Uses P A) {f f' : Bdy} (hf : f = f') : Lams S K (litV S K v) v Δ f = Lams S K' (litV S K' v) v Δ f' := by
  induction Δ with
  | nil => exact hf
  | cons A Δ ih => funext ρ σ; simp only [Lams, ih fun B hB => h B (.tail _ hB), val_old hK (h A (.head _))]

theorem ret_old {Δ : Tele} (h : ∀ A ∈ Δ, Uses P A) : ∀ {ρ : Nat → D} {σ : Nat → Term} {as : List (D × Term)}, ret S K (litV S K v) v Δ ρ σ as = ret S K' (litV S K' v) v Δ ρ σ as := by
  induction Δ with
  | nil => intros; rfl
  | cons A Δ ih =>
    intro ρ σ as
    cases as with
    | nil => rfl
    | cons a as => simp only [ret, ih fun B hB => h B (.tail _ hB), val_old hK (h A (.head _))]

omit hK in
theorem IsTel.uses {Δ : Tele} : ∀ {Γ : Ctx}, IsTel E n Γ Δ → ∀ A ∈ Δ, Uses E.Has A := by
  induction Δ with
  | nil => exact fun _ _ h => nomatch h
  | cons B Δ ih =>
    intro Γ ⟨⟨_, h⟩, h'⟩ A hA
    cases hA with
    | head => exact h.uses.1
    | tail _ hA => exact ih h' A hA

omit hK in
theorem uses_tele {Δ : Tele} {ls : List Level} (h : ∀ A ∈ Δ, Uses P A) : ∀ A ∈ Tele.instL Δ ls, Uses P A := fun A hA => by
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA; exact all_instL.2 (h B hB)
end
end Inj
