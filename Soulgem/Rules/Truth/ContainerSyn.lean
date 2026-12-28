module

public import Soulgem.Rules.Truth.Nested
public import Soulgem.Rules.Connect.TermSub

/-! What the rule for nested occurrences says about terms: family, indices and constructors are those of the container. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Term

open Lean (Name)

/-- Not a function type. -/
def NotPi : Term → Prop
  | pi _ _ => False
  | _ => True

theorem pis_inj {Δ Δ' : Tele} {b b' : Term} (hb : b.NotPi) (hb' : b'.NotPi) (h : pis Δ b = pis Δ' b') : Δ = Δ' ∧ b = b' := by
  induction Δ generalizing Δ' with
  | nil =>
    cases Δ' with
    | nil => exact ⟨rfl, h⟩
    | cons A Δ' => rw [show pis [] b = b from rfl] at h; rw [h] at hb; exact hb.elim
  | cons A Δ ih =>
    cases Δ' with
    | nil => rw [show pis [] b' = b' from rfl] at h; rw [← h] at hb'; exact hb'.elim
    | cons A' Δ' =>
      have h := pi.inj h
      obtain ⟨h1, h2⟩ := ih h.2
      exact ⟨by rw [h.1, h1], h2⟩

theorem const_apps_inj {c c' : Name} {ls ls' : List Level} {as as' : List Term}
    (h : (const c ls).apps as = (const c' ls').apps as') : c = c' ∧ ls = ls' ∧ as = as' := by
  have := congrArg spine h
  simp only [spine_apps, spine, List.nil_append, Prod.mk.injEq, const.injEq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem const_apps_notPi {c : Name} {ls : List Level} {as : List Term} : ((const c ls).apps as).NotPi := by
  rcases as.eq_nil_or_concat with rfl | ⟨bs, b, rfl⟩
  · trivial
  · rw [List.concat_eq_append, apps_concat]; trivial

end LeanRules.Term

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)

theorem instMany_eq {ls : List Level} {Ds : List Term} {t : Term} : (t.instL ls).instMany Ds = instAt ls Ds 0 t := by
  rw [instAt_eq]; rfl

theorem inst_pis {ls : List Level} {Ds : List Term} {Δ : Tele} {b : Term} :
    ((pis Δ b).instL ls).instMany Ds = pis (Δ.mapIdx (instAt ls Ds)) (instAt ls Ds Δ.length b) := by
  rw [instMany_eq, instAt_eq, instL_pis, subst_pis, instAt_eq, List.length_map]
  congr 1
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  refine congrArg (fun f => Option.map f Δ[i]?) (funext fun A => ?_)
  exact instAt_eq.symm

theorem vars_inst {Ds : List Term} {p : Nat} : (vars Ds.length 0).map (fun t => (t.shift p 0).subst (upn p (argSub Ds))) = Ds.map (·.shift p 0) := by
  refine List.ext_getElem (by simp [vars]) fun i h1 h2 => ?_
  have hi : i < Ds.length := by simpa using h2
  simp only [vars, List.map_map, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range, Function.comp_def,
    Term.shift, Term.subst, Nat.not_lt_zero, ite_false, Nat.add_zero]
  rw [upn_eq, ite_eq_right (by omega), argSub, Nat.add_sub_cancel, List.getElem?_reverse (by omega),
    List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  congr 2; omega

/-- The type or a constructor of the container `g`, shifted and at the arguments. -/
theorem at_inst {B₀ : Block} {g : Family} {c : Name} {ls : List Level} {Ds : List Term} {p : Nat} (hg : g.outer = none)
    (hl : ls.length = B₀.univs) (hd : Ds.length = B₀.params.length) :
    instAt ls Ds p ((g.at B₀ c).shift p 0) = (apps (const c ls) Ds).shift p 0 := by
  rw [instAt_eq, Family.at, hg, ← hd]
  simp only
  rw [shift_apps, instL_apps, subst_apps, shift_apps]
  simp only [Term.shift, Term.instL, Term.subst, params_inst hl, List.map_map]
  congr 1
  rw [← vars_inst (p := p)]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
  rfl

theorem nf_argσ {Ds : List Term} : (fun i => (argSub Ds i).nf) = argSub (Ds.map Term.nf) := by
  funext i
  rw [argSub, argSub, ← List.map_reverse, List.getElem?_map, List.length_map]
  cases Ds.reverse[i]? <;> rfl

theorem nf_upn {k : Nat} {Ds : List Term} : (fun i => (upn k (argSub Ds) i).nf) = upn k (argSub (Ds.map Term.nf)) := by
  funext i
  rw [upn_eq, upn_eq]
  split
  · rfl
  · rw [nf_shift, ← nf_argσ]

theorem nf_instL {ls ls' : List Level} (h : ls.map Level.nf = ls'.map Level.nf) {t : Term} : (t.instL ls).nf = (t.instL ls').nf := by
  have hl (l : Level) : (l.inst ls).nf = (l.inst ls').nf := Level.nf_eq.2 fun v => by
    rw [Level.eval_inst, Level.eval_inst]
    congr 1; funext i
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map] at this
    cases h1 : ls[i]? <;> cases h2 : ls'[i]? <;> rw [h1, h2] at this <;> first | rfl | cases this; done | exact Level.nf_eq.1 (Option.some.inj this) v
  induction t with
  | var | lit => rfl
  | sort l => exact congrArg Term.sort (hl l)
  | const c us => simp only [Term.instL, Term.nf, List.map_map]; exact congrArg _ (List.map_congr_left fun l _ => hl l)
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => simp only [Term.instL, Term.nf, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp only [Term.instL, Term.nf, ih1, ih2, ih3]
  | proj _ _ _ ih => simp only [Term.instL, Term.nf, ih]

theorem nf_instAt {ls ls' : List Level} {Ds Ds' : List Term} (h : ls.map Level.nf = ls'.map Level.nf) (h' : Ds.map Term.nf = Ds'.map Term.nf) {p : Nat}
    {t : Term} : (instAt ls Ds p t).nf = (instAt ls' Ds' p t).nf := by
  rw [instAt_eq, instAt_eq, nf_subst, nf_subst, nf_upn, nf_upn, h', nf_instL h]

/-- What it says that the family `f` is `g` at `ls` and `Ds`. -/
structure FamAt (B B₀ : Block) (ls : List Level) (Ds : List Term) (f g : Family) : Prop where
  name : f.name = g.name
  inst : ∀ c, (f.at B c).nf = (instAt ls Ds 0 (g.at B₀ c)).nf
  indices : f.indices.map nf = (g.indices.mapIdx (instAt ls Ds)).map nf
  ctors : f.ctors.length = g.ctors.length
  ctor : ∀ (i : Nat) (c c₀ : Ctor), f.ctors[i]? = some c → g.ctors[i]? = some c₀ →
    c.name = c₀.name ∧ c.indices.map nf = (c₀.indices.map (instAt ls Ds c.fields.length)).map nf ∧
    c.fields.length = c₀.fields.length ∧ ∀ (p : Nat) (a a₀ : Field), c.fields[p]? = some a → c₀.fields[p]? = some a₀ →
      (B.close p a.type).nf = (instAt ls Ds p (B₀.close p a₀.type)).nf

theorem types_length' {B : Block} {c : Ctor} : (B.types c).length = c.fields.length := by simp [Block.types]

theorem at_form (f : Family) (B : Block) : ∃ ls Ds, ∀ c, f.at B c = apps (const c ls) Ds := by
  cases h : f.outer with
  | none => exact ⟨_, _, fun c => by rw [Family.at, h]⟩
  | some r => exact ⟨r.1, r.2, fun c => by rw [Family.at, h]⟩

theorem instAt_form (g : Family) (B₀ : Block) (ls : List Level) (Ds : List Term) (p : Nat) :
    ∃ ls' Ds', ∀ c, instAt ls Ds p ((g.at B₀ c).shift p 0) = apps (const c ls') Ds' := by
  obtain ⟨ls', Ds', h⟩ := at_form g B₀
  exact ⟨_, _, fun c => by rw [h, instAt_eq, shift_apps, instL_apps, subst_apps]; rfl⟩

theorem famAt {B B₀ : Block} {f g : Family} {ls : List Level} {Ds : List Term} (h : B.Instance B₀ ls Ds f g) : FamAt B B₀ ls Ds f g := by
  have hat := eqUpToLevels_iff.1 h.type
  rw [instMany_eq] at hat
  obtain ⟨l₁, D₁, e₁⟩ := at_form f B
  obtain ⟨l₂, D₂, e₂⟩ := instAt_form g B₀ ls Ds 0
  simp only [shift_zero] at e₂
  rw [e₁, e₂, nf_apps, nf_apps] at hat
  obtain ⟨hnm₀, h2, h3⟩ := const_apps_inj hat
  have hin : ∀ c, (f.at B c).nf = (instAt ls Ds 0 (g.at B₀ c)).nf := fun c => by
    rw [e₁, e₂, nf_apps, nf_apps, Term.nf, Term.nf, h2, h3]
  obtain ⟨hnm, hc⟩ := h.ctors
  have hlen : f.ctors.length = g.ctors.length := by simpa using congrArg List.length hnm
  refine ⟨hnm₀, hin, ?_, hlen, fun i c c₀ hi hi₀ => ?_⟩
  · have := eqUpToLevels_iff.1 h.indices
    rw [inst_pis, nf_pis, nf_pis] at this
    exact (pis_inj (b := Term.nf (.sort .zero)) (b' := (instAt ls Ds _ (.sort .zero)).nf) trivial (by rw [instAt_eq]; trivial) this).1
  · have h1 : c.name = c₀.name := by simpa [hi, hi₀] using congrArg (·[i]?) hnm
    have h2 := eqUpToLevels_iff.1 (hc i c c₀ hi hi₀)
    have e₃ : (instAt ls Ds c₀.fields.length ((g.at B₀ g.name).shift c₀.fields.length 0)).nf = ((f.at B f.name).nf).shift c₀.fields.length 0 := by
      rw [hin, hnm₀, ← nf_shift, instAt_eq, instAt_eq, instL_shift, shift0_subst, subst_shift]
      refine congrArg Term.nf (subst_congr fun i => ?_)
      rw [upn_eq, ite_eq_right (by omega), Nat.add_sub_cancel]; rfl
    rw [Block.ctorType, Block.ctorType, inst_pis, types_length', instAt_eq, instL_apps, subst_apps, ← instAt_eq,
      nf_pis, nf_pis, nf_apps, nf_apps, e₃, nf_shift, e₁, nf_apps, shift_apps, shift_apps, Term.nf, Term.shift, Term.shift, ← apps_append, ← apps_append] at h2
    obtain ⟨h3, h4⟩ := pis_inj const_apps_notPi const_apps_notPi h2
    have h5 : c.fields.length = c₀.fields.length := by simpa [Block.types] using congrArg List.length h3
    rw [h5] at h4
    refine ⟨h1, ?_, h5, fun p a a₀ ha ha₀ => ?_⟩
    · have := List.append_cancel_left (const_apps_inj h4).2.2
      rw [this, h5, List.map_map, List.map_map, List.map_map]
      exact List.map_congr_left fun i _ => congrArg Term.nf instAt_eq.symm
    · have := congrArg (·[p]?) h3
      simpa [Block.types, ha, ha₀] using this

/-- An occurrence of a declared type has as many levels and arguments as the type. -/
theorem instance_lengths {B B₀ : Block} {f g : Family} {ls : List Level} {Ds : List Term} (h : B.Instance B₀ ls Ds f g)
    (hf : f.outer = some (ls, Ds)) (hg : g.outer = none) : ls.length = B₀.univs ∧ Ds.length = B₀.params.length := by
  have h1 := eqUpToLevels_iff.1 h.type
  rw [instMany_eq, instAt_eq, Family.at, Family.at, hf, hg, instL_apps, subst_apps, nf_apps, nf_apps] at h1
  obtain ⟨_, h2, h3⟩ := const_apps_inj h1
  exact ⟨by simpa [Level.params] using congrArg List.length h2, by simpa [vars] using congrArg List.length h3⟩

theorem instance_congr {B B₀ : Block} {f g : Family} {ls ls' : List Level} {Ds Ds' : List Term} (h : B.Instance B₀ ls Ds f g)
    (h1 : ls.map Level.nf = ls'.map Level.nf) (h2 : Ds.map Term.nf = Ds'.map Term.nf) : B.Instance B₀ ls' Ds' f g := by
  have e (t : Term) : ((t.instL ls).instMany Ds).nf = ((t.instL ls').instMany Ds').nf := by rw [instMany_eq, instMany_eq]; exact nf_instAt h1 h2
  refine ⟨eqUpToLevels_iff.2 ?_, eqUpToLevels_iff.2 ?_, h.ctors.1, fun i c c' hc hc' => eqUpToLevels_iff.2 ?_⟩ <;> rw [← e]
  · exact eqUpToLevels_iff.1 h.type
  · exact eqUpToLevels_iff.1 h.indices
  · exact eqUpToLevels_iff.1 (h.ctors.2 i c c' hc hc')

end OwnTheory
