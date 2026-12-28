module

public import Soulgem.Rules.Truth.Reals

/-! The elements of the type that a nested family stands for are elements of the nested family: by induction in the container,
for all families of the container together. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

/-! ### Terms inside a term -/

/-- Some part of the term, types of `let` excluded, satisfies `P k` below `k` binders. -/
def _root_.LeanRules.Term.Part (P : Nat → Term → Prop) (k : Nat) : Term → Prop
  | var i => P k (var i)
  | sort l => P k (sort l)
  | const c ls => P k (const c ls)
  | lit l => P k (lit l)
  | app f a => P k (app f a) ∨ f.Part P k ∨ a.Part P k
  | lam A b => P k (lam A b) ∨ A.Part P k ∨ b.Part P (k + 1)
  | pi A B => P k (pi A B) ∨ A.Part P k ∨ B.Part P (k + 1)
  | letE A e b => P k (letE A e b) ∨ e.Part P k ∨ b.Part P (k + 1)
  | proj T i s => P k (proj T i s) ∨ s.Part P k

/-- `t`, below `k` binders, contains the closed term `m`. -/
abbrev Has (m : Term) (k : Nat) (t : Term) : Prop := t.Part (fun k s => s = m.shift k 0) k

theorem part_self {P : Nat → Term → Prop} {k : Nat} {t : Term} (h : P k t) : t.Part P k := by
  cases t <;> first | exact h | exact .inl h

theorem has_inst {m : Term} {k : Nat} {t : Term} (h : Has m k t) : ∃ s : Term, s.hasVar k ∧ t = s.subst (upn k (inst1 m)) := by
  have self {k : Nat} {t : Term} (h : t = m.shift k 0) : ∃ s : Term, s.hasVar k ∧ t = s.subst (upn k (inst1 m)) :=
    ⟨var k, by simp [hasVar], h.trans (by rw [Term.subst, upn_eq, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]; rfl)⟩
  have other (k : Nat) (t : Term) : (t.shift 1 k).subst (upn k (inst1 m)) = t := by
    rw [shift_subst]
    refine (subst_congr fun i => ?_).trans subst_var
    rw [upn_eq, upn_eq]
    split
    · rfl
    · rw [ite_eq_right (by omega), show i + 1 - k = (i - k) + 1 by omega]
      show Term.var _ = _
      congr 1; omega
  induction t generalizing k with
  | var | sort | const | lit => exact self h
  | app a b ih1 ih2 =>
    rcases h with h | h | h
    · exact self h
    · obtain ⟨s, h1, h2⟩ := ih1 h; exact ⟨app s (b.shift 1 k), by simp [hasVar, h1], by rw [Term.subst, ← h2, other]⟩
    · obtain ⟨s, h1, h2⟩ := ih2 h; exact ⟨app (a.shift 1 k) s, by simp [hasVar, h1], by rw [Term.subst, ← h2, other]⟩
  | lam a b ih1 ih2 =>
    rcases h with h | h | h
    · exact self h
    · obtain ⟨s, h1, h2⟩ := ih1 h; exact ⟨lam s (b.shift 1 (k + 1)), by simp [hasVar, h1], by rw [Term.subst, ← h2, ← upn, other]⟩
    · obtain ⟨s, h1, h2⟩ := ih2 h; exact ⟨lam (a.shift 1 k) s, by simp [hasVar, h1], by rw [Term.subst, ← upn, ← h2, other]⟩
  | pi a b ih1 ih2 =>
    rcases h with h | h | h
    · exact self h
    · obtain ⟨s, h1, h2⟩ := ih1 h; exact ⟨pi s (b.shift 1 (k + 1)), by simp [hasVar, h1], by rw [Term.subst, ← h2, ← upn, other]⟩
    · obtain ⟨s, h1, h2⟩ := ih2 h; exact ⟨pi (a.shift 1 k) s, by simp [hasVar, h1], by rw [Term.subst, ← upn, ← h2, other]⟩
  | letE a e b _ ih1 ih2 =>
    rcases h with h | h | h
    · exact self h
    · obtain ⟨s, h1, h2⟩ := ih1 h; exact ⟨letE (a.shift 1 k) s (b.shift 1 (k + 1)), by simp [hasVar, h1], by rw [Term.subst, ← h2, ← upn, other, other]⟩
    · obtain ⟨s, h1, h2⟩ := ih2 h; exact ⟨letE (a.shift 1 k) (e.shift 1 k) s, by simp [hasVar, h1], by rw [Term.subst, ← upn, ← h2, other, other]⟩
  | proj T i a ih =>
    rcases h with h | h
    · exact self h
    · obtain ⟨s, h1, h2⟩ := ih h; exact ⟨proj T i s, h1, by rw [Term.subst, ← h2]⟩

theorem has_shift {m t : Term} {k n c : Nat} (h : Has m (k + c) t) : Has m (k + n + c) (t.shift n c) := by
  have key {c : Nat} {s : Term} (h : s = m.shift (k + c) 0) : s.shift n c = m.shift (k + n + c) 0 := by
    rw [h, Inj.shift_shift (Nat.zero_le _) (by omega)]; congr 1; omega
  induction t generalizing c with
  | var i => have := key h; simp only [Term.shift] at this ⊢; split at this <;> rename_i h' <;> simp only [h', ite_true, ite_false] <;> exact this
  | sort | const | lit => exact key h
  | app _ _ ih1 ih2 => exact h.imp key (·.imp ih1 ih2)
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact h.imp key (·.imp ih1 (ih2 (c := c + 1)))
  | letE _ _ _ _ ih1 ih2 => exact h.imp key (·.imp ih1 (ih2 (c := c + 1)))
  | proj _ _ _ ih => exact h.imp key ih

section
variable {At : Nat → Term → Prop} {P : Nat → Prop} {Ms : Term → Prop}

/-- Atom `i` contains a term from `Ms`. -/
def Contains (At : Nat → Term → Prop) (Ms : Term → Prop) (i : Nat) : Prop := ∃ a m, At i a ∧ Ms m ∧ Has m 0 a

/-- In a term that contains no term from `Ms`, the atoms contain none. -/
theorem lits_without (hA : ∀ i a a', At i a → At i a' → a = a') {k : Nat} {t : Term} (h : Lits At (fun i => P i ∨ Contains At Ms i) k t)
    (hn : ∀ m, Ms m → ¬ Has m k t) : Lits At P k t := by
  have here {k : Nat} {s : Term} (h : Here At (fun i => P i ∨ Contains At Ms i) k s) (hn : ∀ m, Ms m → ¬ Has m k s) : Here At P k s :=
    fun i a ha e => (h i a ha e).resolve_right fun ⟨a', m, ha', hm, hp⟩ => by
      cases hA _ _ _ ha ha'
      have := has_shift (n := k) (k := 0) (c := 0) hp
      simp only [Nat.zero_add, Nat.add_zero] at this
      exact hn m hm (e ▸ this)
  induction t generalizing k with
  | var | sort | const | lit => exact here h hn
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    exact ⟨here h.1 hn, ih1 h.2.1 fun m hm h' => hn m hm (.inr (.inl h')), ih2 h.2.2 fun m hm h' => hn m hm (.inr (.inr h'))⟩
  | letE _ _ _ _ ih1 ih2 =>
    exact ⟨here h.1 hn, ih1 h.2.1 fun m hm h' => hn m hm (.inr (.inl h')), ih2 h.2.2 fun m hm h' => hn m hm (.inr (.inr h'))⟩
  | proj _ _ _ ih => exact ⟨here h.1 hn, ih h.2 fun m hm h' => hn m hm (.inr h')⟩

theorem inner_without (hA : ∀ i a a', At i a → At i a' → a = a') {k : Nat} {t : Term} (h : Inner At (fun i => P i ∨ Contains At Ms i) k t)
    (hn : ∀ m, Ms m → ¬ Has m k t) : Inner At P k t := by
  cases t with
  | var | sort | const | lit => trivial
  | app | lam | pi | letE =>
    exact ⟨lits_without hA h.1 fun m hm h' => hn m hm (.inr (.inl h')), lits_without hA h.2 fun m hm h' => hn m hm (.inr (.inr h'))⟩
  | proj => exact lits_without hA h fun m hm h' => hn m hm (.inr h')
end


/-! ### The field types of a container -/

section
variable {M : Model.{u}} {E : Env} {B : Block} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} (hs : Setup E B I v ρ)

theorem atom_eq {i : Nat} {a a' : Term} (h : Atom B i a) (h' : Atom B i a') : a = a' := by
  obtain ⟨_, f, hf, rfl, _⟩ := h
  exact (h'.first hf).1.symm

/-- The nested families that stand for atom `i` are the types that they stand for. -/
def Good₁ (B : Block) (I : Itp M) (v : Nat → Nat) (ρ : Nat → M.V) (i : Nat) : Prop :=
  ∀ (j : Nat) (f : Family), B.own.length ≤ j → B.fams[j]? = some f → Atom B i (f.at B f.name).nf → Real B I v ρ j

/-- The types of `B₀` at `ls` and `Ds`. -/
def Mates (B₀ : Block) (ls : List Level) (Ds : List Term) (m : Term) : Prop := ∃ g ∈ B₀.own, m = (apps (const g.name ls) Ds).nf

theorem not_has {B₀ : Block} {ls : List Level} {Ds : List Term} {t : Term} (h : ¬ Block.HasOwn B₀ ls Ds t) (m : Term) (hm : Mates B₀ ls Ds m) : ¬ Has m 0 t.nf := by
  obtain ⟨g, hg, rfl⟩ := hm
  intro h'
  obtain ⟨s, h1, h2⟩ := has_inst h'
  refine h ⟨g, hg, s, h1, eqUpToLevels_iff.2 ?_⟩
  have h3 := congrArg Term.nf h2
  rw [nf_nf, upn, nf_subst] at h3
  rw [inst_eq, nf_subst, h3]
  exact subst_congr fun | 0 => nf_nf | _ + 1 => rfl

theorem good_real {j : Nat} {f : Family} (hj : B.own.length ≤ j) (hf : B.fams[j]? = some f) (h : Lits (Atom B) (Good₁ B I v ρ) 0 (f.at B f.name).nf) :
    Real B I v ρ j := by
  obtain ⟨r, hr⟩ := exists_atom hj hf
  exact (lits_iff.1 h).1 r _ hr shift_zero.symm j f hj hf hr

include hs

/-- Families that stand for one atom have the same indices. -/
theorem hasIdx_same {i j : Nat} {f f' : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (hN : NestedAt E B i f ls Ds B₀ g)
    (hj : B.own.length ≤ j) (hf : B.fams[j]? = some f') (e : (f'.at B f'.name).nf = (f.at B f.name).nf) :
    B.Instance B₀ ls Ds f' g ∧ (HasIdx B I v ρ j → HasIdx B I v ρ i) := by
  obtain ⟨ls', Ds', B₁, g₁, hN'⟩ := nestedAt hs.ok hs.nodup hs.own hj hf
  have e' := e
  rw [hN'.nf, hN.nf] at e'
  obtain ⟨e1, e2, e3⟩ := const_apps_inj e'
  have h1 : g₁.name = g.name := hN'.ok.inst.name.symm.trans (e1.trans hN.ok.inst.name)
  cases hN.container hs.nodup hN' (e1 ▸ hN.ok.inst.name.symm ▸ own_declNames hN.ok.outer.2)
  cases own_unique (env_nodup' hs.nodup) hN.ok.outer.1 hN'.ok.outer.2 hN.ok.outer.2 h1
  have hI := instance_congr hN'.ok.inst e2 e3
  refine ⟨hI, fun ⟨f₂, h2, xs, hx⟩ => ⟨f, hN.get, xs, ?_⟩⟩
  cases hf.symm.trans h2
  have h3 := (famAt hI).indices.trans (Setup.famAt hN).indices.symm
  refine (tele_congr (by simpa using congrArg List.length h3) fun i A A' ys hA hA' _ => ?_).2.2 xs |>.1 hx
  have := congrArg (·[i]?) h3
  simp only [List.getElem?_map, hA, hA', Option.map_some, Option.some.injEq] at this
  exact val_of_nf this

/-- What the induction over the created families gives. -/
def Claimed (E : Env) (B : Block) (I : Itp M) (v : Nat → Nat) (ρ : Nat → M.V) (m : Nat) : Prop :=
  ∀ {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family}, NestedAt E B m f ls Ds B₀ g → HasIdx B I v ρ m →
    (∀ D ∈ Ds, Lits (Atom B) (Good₁ B I v ρ) 0 D.nf) → ∀ g' ∈ B₀.fams, ∀ (j : Nat) (f' : Family), B.own.length ≤ j → B.fams[j]? = some f' →
      B.Instance B₀ ls Ds f' g' → Real B I v ρ j

theorem good_of_claimed {i : Nat} {a : Term} (ha : Atom B i a) (hin : Inner (Atom B) (Good₁ B I v ρ) 0 a) (h : HasIdx B I v ρ i → Claimed E B I v ρ i) :
    Good₁ B I v ρ i := by
  intro j f' hj hf' ha'
  obtain ⟨hi, f, hf, rfl, _⟩ := id ha
  obtain ⟨ls, Ds, B₀, g, hN⟩ := nestedAt hs.ok hs.nodup hs.own hi hf
  obtain ⟨h1, h2⟩ := hasIdx_same hs hN hj hf' (atom_eq ha' ha)
  by_cases hl : HasIdx B I v ρ j
  · rw [hN.nf] at hin
    exact h (h2 hl) hN (h2 hl) (fun D hD => inner_apps hin _ (List.mem_map_of_mem hD)) g (List.mem_append_left _ hN.ok.outer.2) j f' hj hf' h1
  · exact real_empty hs hl

variable {m : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (hN : NestedAt E B m f ls Ds B₀ g)
  (hD : ∀ D ∈ Ds, Lits (Atom B) (Good₁ B I v ρ) 0 D.nf)
include hN hD

theorem mates_lits {p i : Nat} : Lits (Atom B) (fun i => Good₁ B I v ρ i ∨ Contains (Atom B) (Mates B₀ ls Ds) i) p (upn p (argSub (groupNf B₀ ls Ds)) i) := by
  rw [upn_eq]
  split
  · exact lits_var hs.atoms
  have h1 := (lits_shift0 (At := Atom B) (P := fun i => Good₁ B I v ρ i ∨ Contains (Atom B) (Mates B₀ ls Ds) i)
    (k := 0) (m := p) (t := argSub (groupNf B₀ ls Ds) (i - p))).2
  rw [Nat.zero_add] at h1
  refine h1 ?_
  have hD' : ∀ D ∈ Ds.map Term.nf, Lits (Atom B) (fun i => Good₁ B I v ρ i ∨ Contains (Atom B) (Mates B₀ ls Ds) i) 0 D := fun _ h => by
    obtain ⟨D, hm, rfl⟩ := List.mem_map.1 h
    exact (hD D hm).mono fun _ => .inl
  rcases argσ_mem (As := groupNf B₀ ls Ds) (i := i - p) with h2 | ⟨q, h2⟩
  · rcases List.mem_append.1 h2 with h2 | h2
    · exact hD' _ h2
    · obtain ⟨g', hg', e⟩ := List.mem_map.1 h2
      rw [← e]
      refine lits_const_apps (fun pre ⟨suf, e1⟩ i' ha => ?_) hD'
      obtain ⟨hi, f', hf', e2, _⟩ := id ha
      obtain ⟨ls', Ds', B₁, g₁, hN'⟩ := nestedAt hs.ok hs.nodup hs.own hi hf'
      rw [hN'.nf] at e2
      obtain ⟨e3, _, e4⟩ := const_apps_inj e2
      cases hN.container hs.nodup hN' (e3 ▸ own_declNames hg')
      have h3 := congrArg List.length e1
      rw [List.length_append, List.length_map, e4, List.length_map, hN.args, hN'.args] at h3
      cases List.length_eq_zero_iff.1 (show suf.length = 0 by omega)
      rw [List.append_nil] at e1
      subst e1
      exact .inr ⟨_, _, ha, ⟨g', hg', by rw [nf_apps]; rfl⟩, part_self shift_zero.symm⟩
  · rw [h2]; exact lits_var hs.atoms

/-- An atom in a field type of the container contains a type of the container, or its families are what they stand for. -/
theorem field_lits (ih : ∀ i, Under' E B I v ρ i m → Claimed E B I v ρ i) {p : Nat} {a₀ : Field} (ha : FieldOf B₀ p a₀) :
    Lits (Atom B) (fun i => Good₁ B I v ρ i ∨ Contains (Atom B) (Mates B₀ ls Ds) i) p (instAt ls Ds p (B₀.close p a₀.type)).nf := by
  obtain ⟨E₁, E₀, O, hE, hF⟩ := (hs.cont hN).frame
  rw [instAt_tmpl hF.opened hF.own hF.nested hN.univs hN.args, atσ, nf_subst, nf_upn, groupArgs_nf]
  have hQ : TLits (Atom B) (fun i => ¬ HasIdx B I v ρ i ∨ Under' E B I v ρ i m) p (upn p (argSub (groupNf B₀ ls Ds)))
      ((tmpl B₀ O p a₀.type).instL ls).nf := by
    refine tlits_of_ne fun i hi => Classical.byContradiction fun h => ?_
    have h1 := not_or.1 hi
    exact h1.2 ⟨Classical.not_not.1 h1.1, f, ls, Ds, B₀, g, hN, E₁, E₀, O, hE, hF, p, a₀, ha, h⟩
  have hσ := fun i => mates_lits hs hN hD (p := p) (i := i)
  refine lits_subst hs.atoms (tlits_induct hs.atoms hQ hσ fun i a ha hq hin => ?_) hσ
  by_cases hh : Contains (Atom B) (Mates B₀ ls Ds) i
  · exact .inr hh
  exact .inl (good_of_claimed hs ha (inner_without (At := Atom B) (fun _ _ _ => atom_eq) hin fun m hm h => hh ⟨a, m, ha, hm, h⟩) fun hl => ih i (hq.resolve_left fun h => h hl))
end

section
variable {M : Model.{u}} {E : Env} {B : Block} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} (hs : Setup E B I v ρ)
include hs

/-- A recursive field that leads to a type with its real value has the value that the rules use. -/
theorem field_real {j k p : Nat} {f : Family} {c : Ctor} {a : Field} {γ : Tele} {j' : Nat} {is : List Term} (hf : B.fams[j]? = some f)
    (hc : f.ctors[k]? = some c) (ha : c.fields[p]? = some a) (hr : a.recur = some (γ, j', is)) (h : Real B I v ρ j') {fs : List M.V}
    (h1 : FieldsSat I v ρ (reals B I v ρ) c p fs) (h2 : FieldsSat I v ρ (famVals I v B ρ (Ind I v B ρ)) c p fs) :
    val I v a.type (ext (ext ρ (reals B I v ρ)) fs) = val I v a.type (ext (ext ρ (famVals I v B ρ (Ind I v B ρ))) fs) := by
  obtain ⟨hj, h3⟩ := hs.sem.fieldSome hf hc ha hr
  have hf' := List.getElem?_eq_getElem hj
  rw [h3 (reals_ok hs) h1 (reals_vals.2 _ _ hf') (.inl rfl), h3 (famOK_famVals hs.sem (good_ind hs.sem)) h2 (famVals_get hf') (.inl rfl), h _ hf']
  rfl

omit hs in
theorem fieldsSat_mix (h : BlockSem I v B ρ) {F₁ F₂ Fs : List M.V} (h1 : FamOK I v B ρ F₁) (h2 : FamOK I v B ρ F₂) (h3 : FamOK I v B ρ Fs)
    (hF : ∀ j : Nat, Fs[j]? = F₁[j]? ∨ Fs[j]? = F₂[j]?) {j k p : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
    (hp : p ≤ c.fields.length) {fs : List M.V} (hs₁ : FieldsSat I v ρ F₁ c p fs) (hs₂ : FieldsSat I v ρ F₂ c p fs) : FieldsSat I v ρ Fs c p fs := by
  induction p generalizing fs with
  | zero => exact hs₁
  | succ p ih =>
    refine (fieldsSat_iff hp).2 ⟨((fieldsSat_iff hp).1 hs₁).1, fun q a x hq ha hx => ?_⟩
    have ih := (ih (by omega) (hs₁.take (Nat.le_succ p)) (hs₂.take (Nat.le_succ p)))
    have h4 := FieldsSat.take ih (show q ≤ p by omega)
    rw [List.take_take, Nat.min_eq_left (by omega)] at h4
    have h5 := ((fieldsSat_iff hp).1 hs₁).2 q a x hq ha hx
    have h6 := ((fieldsSat_iff hp).1 hs₂).2 q a x hq ha hx
    have hs₁ := hs₁.take (show q ≤ p + 1 by omega)
    have hs₂ := hs₂.take (show q ≤ p + 1 by omega)
    match hr : a.recur with
    | none =>
      obtain ⟨A, h7⟩ := h.fieldNone hf hc ha hr
      rwa [h7 h3 h4, ← h7 h1 hs₁]
    | some (γ, j', is) =>
      obtain ⟨hj, h7⟩ := h.fieldSome hf hc ha hr
      have e {G : List M.V} (hG : FamOK I v B ρ G) := List.getElem?_eq_getElem (hG.1.symm ▸ hj)
      rcases hF j' with h8 | h8
      · rwa [h7 h3 h4 (h8.trans (e h1)) (.inl rfl), ← h7 h1 hs₁ (e h1) (.inl rfl)]
      · rwa [h7 h3 h4 (h8.trans (e h2)) (.inl rfl), ← h7 h2 hs₂ (e h2) (.inl rfl)]

/-- So has a recursive field in which the variable of its type does not occur. -/
theorem field_unused {j k p : Nat} {f : Family} {c : Ctor} {a : Field} {γ : Tele} {j' : Nat} {is : List Term} (hf : B.fams[j]? = some f)
    (hc : f.ctors[k]? = some c) (ha : c.fields[p]? = some a) (hr : a.recur = some (γ, j', is))
    (hu : ¬ Uses (p + (B.fams.length - 1 - j')) a.type.nf) {fs : List M.V}
    (h1 : FieldsSat I v ρ (reals B I v ρ) c p fs) (h2 : FieldsSat I v ρ (famVals I v B ρ (Ind I v B ρ)) c p fs) :
    val I v a.type (ext (ext ρ (reals B I v ρ)) fs) = val I v a.type (ext (ext ρ (famVals I v B ρ (Ind I v B ρ))) fs) := by
  obtain ⟨hj, h3⟩ := hs.sem.fieldSome hf hc ha hr
  have hf' := List.getElem?_eq_getElem hj
  have hR := reals_ok hs
  have hI := famOK_famVals hs.sem (good_ind hs.sem)
  have h4 := famVals_get (I := I) (v := v) (ρ := ρ) (P := Ind I v B ρ) hf'
  generalize famVals I v B ρ (Ind I v B ρ) = F₂ at h2 h4 hI ⊢
  generalize reals B I v ρ = F₁ at h1 hR ⊢
  generalize lamT I v ρ _ _ = F at h4
  have h5 (i : Nat) : (F₁.set j' F)[i]? = if j' = i then F₂[i]? else F₁[i]? := by
    rw [List.getElem?_set]
    split
    · rename_i e; rw [← e, ite_eq_left (hR.1.symm ▸ hj), h4]
    · rfl
  have hG : FamOK I v B ρ (F₁.set j' F) := ⟨by rw [List.length_set]; exact hR.1, fun i f' F' hf' hF' => by
    rw [h5] at hF'; split at hF'
    · exact hI.2 i f' F' hf' hF'
    · exact hR.2 i f' F' hf' hF'⟩
  have hp : p ≤ c.fields.length := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1
  have h6 := fieldsSat_mix hs.sem hR hI hG (fun i => by rw [h5]; split <;> simp) hf hc hp h1 h2
  have h7 : (F₁.set j' F)[j']? = some F := by rw [h5, ite_eq_left rfl, h4]
  rw [h3 hI h2 h4 (.inl rfl), ← h3 hG h6 h7 (.inl rfl), ← val_nf, ← val_nf (t := a.type)]
  refine val_uses fun i hi => ?_
  have hl := ((fieldsSat_iff hp).1 h1).1
  by_cases hi1 : i < fs.length
  · exact ext_lt hi1
  obtain ⟨q, rfl⟩ : ∃ q, i = q + fs.length := ⟨i - fs.length, by omega⟩
  rw [ext_ge, ext_ge]
  by_cases hi2 : q < F₁.length
  · obtain ⟨m, rfl⟩ : ∃ m, q = F₁.length - 1 - m := ⟨F₁.length - 1 - q, by omega⟩
    have hlt := hR.1
    generalize e : F₁.length - 1 - (F₁.length - 1 - m) = m' at *
    have hm : m' < F₁.length := by omega
    have hm2 : m' < (F₁.set j' F).length := by rw [List.length_set]; exact hm
    have hne : j' ≠ m' := fun h => hu (by rw [show p + (B.fams.length - 1 - j') = F₁.length - 1 - m + fs.length by omega]; exact hi)
    have g1 := ext_get (ρ := ρ) hm
    have g2 := ext_get (ρ := ρ) hm2
    rw [List.length_set] at g2
    rw [show F₁.length - 1 - m = F₁.length - 1 - m' by omega, g1, g2, List.getElem_set_ne hne]
  · have g1 := ext_ge (ρ := ρ) (xs := F₁) (i := q - F₁.length)
    have g2 := ext_ge (ρ := ρ) (xs := F₁.set j' F) (i := q - F₁.length)
    rw [List.length_set] at g2
    rw [Nat.sub_add_cancel (by omega)] at g1 g2
    rw [g1, g2]

omit hs in
theorem inst_tele {f g : Family} {B₀ : Block} {ls : List Level} {Ds : List Term} (hI : B.Instance B₀ ls Ds f g) :
    (∀ C, lamT I v ρ f.indices C = lamT I (levelVal v ls) (ext ρ (Ds.map (val I v · ρ))) g.indices C) ∧
    ∀ xs, TelSat I v ρ f.indices xs ↔ TelSat I (levelVal v ls) (ext ρ (Ds.map (val I v · ρ))) g.indices xs := by
  have h1 := (famAt hI).indices
  refine (tele_congr (by simpa using congrArg List.length h1) fun i A A' ys hA hA' hy => ?_).2
  have h4 := congrArg (·[i]?) h1
  simp only [List.getElem?_map, List.getElem?_mapIdx, hA, hA', Option.map_some, Option.some.injEq] at h4
  rw [val_of_nf h4]
  exact val_instAt hy.symm

theorem claim {m : Nat} (hacc : Acc (Under' E B I v ρ) m) : Claimed E B I v ρ m := by
  induction hacc with
  | intro m _ ih =>
  intro f ls Ds B₀ g hN hl hD g₁ hg₁ j₁ f₁ hj₁ hf₁ hI₁
  obtain ⟨hlv, hBS, hAO⟩ := (hs.cont hN).real.live (by obtain ⟨f', hf', h⟩ := hl; cases hN.get.symm.trans hf'; exact h)
  have hGB := good_ind hs.sem
  have hG₀ := good_ind hBS
  have hat {k j : Nat} {g' f' : Family} (hg' : B₀.fams[k]? = some g') (hf' : B.fams[j]? = some f') (hI : B.Instance B₀ ls Ds f' g') :
      val I v (f'.at B f'.name) ρ = famVal I (levelVal v ls) B₀ (ext ρ (Ds.map (val I v · ρ))) k g' := by
    have h1 := (famAt hI).inst f'.name
    rw [← hAO.fam k g' hg', val_of_nf h1, (famAt hI).name]
    exact val_instAt (ys := []) rfl
  obtain ⟨k₁, hk₁⟩ := List.getElem?_of_mem hg₁
  refine real_of_sub hs hf₁ fun xs t _ ht => ?_
  rw [hat hk₁ hf₁ hI₁] at ht
  refine ind_induction hBS (Q := fun k xs t => ∀ (j : Nat) (f' g' : Family), B₀.fams[k]? = some g' → B.own.length ≤ j → B.fams[j]? = some f' →
    B.Instance B₀ ls Ds f' g' → Ind I v B ρ j xs t) (fun {k i g' c₀ fs xs t} hr hrec j f' g'' hg'' hj hf' hI => ?_) (mem_fam hBS hG₀ hk₁ ht).2 j₁ f₁ g₁ hk₁ hj₁ hf₁ hI₁
  cases hr.1.symm.trans hg''
  have hFA := famAt hI
  obtain ⟨c, hc⟩ : ∃ c, f'.ctors[i]? = some c := ⟨_, List.getElem?_eq_getElem (hFA.ctors.symm ▸ (List.getElem?_eq_some_iff.1 hr.2).1)⟩
  obtain ⟨_, h3, h4, h5⟩ := hFA.ctor i c c₀ hc hr.2
  have hlen : fs.length = c.fields.length := h4 ▸ rule_length hr
  have hR := (real_fields reals_vals hFA hAO hc hr.2).2 hr.3
  have hsB : ∀ p, p ≤ c.fields.length → FieldsSat I v ρ (famVals I v B ρ (Ind I v B ρ)) c p (fs.take p) := by
    intro p hp
    induction p with
    | zero => exact rfl
    | succ q ihp =>
      have ihp := ihp (by omega)
      refine (fieldsSat_iff hp).2 ⟨by simp only [List.length_take]; omega, fun q' a x hq ha hx => ?_⟩
      rw [List.getElem?_take, ite_eq_left hq] at hx
      rw [List.take_take, Nat.min_eq_left (by omega)]
      by_cases hqp : q' < q
      · have := ((fieldsSat_iff (by omega)).1 ihp).2 q' a x hqp ha (by rw [List.getElem?_take, ite_eq_left hqp]; exact hx)
        rwa [List.take_take, Nat.min_eq_left (by omega)] at this
      obtain rfl : q' = q := by omega
      have hRq := FieldsSat.take hR (Nat.le_of_lt hp)
      have h6 := ((fieldsSat_iff (Nat.le_refl _)).1 hR).2 q' a x hp ha hx
      match hrec' : a.recur with
      | none =>
        obtain ⟨A, h7⟩ := hs.sem.fieldNone hf' hc ha hrec'
        rwa [h7 (famOK_famVals hs.sem hGB) ihp, ← h7 (reals_ok hs) hRq]
      | some (γ, j', is) =>
        have ha₀ := List.getElem?_eq_getElem (h4 ▸ hp : q' < c₀.fields.length)
        obtain ⟨hj', h8⟩ := hs.sem.fieldSome hf' hc ha hrec'
        have hh := List.getElem?_eq_getElem hj'
        rcases Nat.lt_or_ge j' B.own.length with ho | ho
        · refine field_real hs hf' hc ha hrec' (fun f₂ hf₂ => ?_) hRq ihp ▸ h6
          exact hs.ownv j' f₂ (by rwa [Block.fams, List.getElem?_append_left ho] at hf₂)
        by_cases h9 : Block.HasOwn B₀ ls Ds ((B.fams[j']).at B (B.fams[j']).name)
        case neg =>
          by_cases h7 : Uses (q' + (B.fams.length - 1 - j')) a.type.nf
          case neg => exact field_unused hs hf' hc ha hrec' h7 hRq ihp ▸ h6
          refine field_real hs hf' hc ha hrec' ?_ hRq ihp ▸ h6
          have h10 := field_lits hs hN hD ih (p := q') ⟨g', List.mem_of_getElem? hr.1, c₀, List.mem_of_getElem? hr.2, ha₀⟩
          rw [← h5 q' a _ ha ha₀, close_atσ, atσ, nf_subst, nf_upn] at h10
          have h11 := h10.var h7
          rw [upn_eq, ite_eq_right (by omega), Nat.add_sub_cancel_left, argSub, List.getElem?_reverse (by simp only [List.length_map]; omega),
            List.length_map, List.length_map, show B.fams.length - 1 - (B.fams.length - 1 - j') = j' by omega, List.getElem?_map, List.getElem?_map, hh] at h11
          have h12 := (lits_shift0 (k := 0) (m := q')).1 (by rw [Nat.zero_add]; exact h11)
          exact good_real ho hh (lits_without (At := Atom B) (fun _ _ _ => atom_eq) h12 (not_has h9))
        have hfn : f' ∈ B.nested := by rw [Block.fams, List.getElem?_append_right hj] at hf'; exact List.mem_of_getElem? hf'
        obtain ⟨γ₀, j₀, is₀, g₂, hr₀, hg₂, hI₂, h9⟩ := (hs.cont hN).follows f' hfn g' (List.mem_of_getElem? hr.1) hI i c hc c₀ hr.2 q' a ha _ ha₀
          _ hrec' _ hh h9
        have hS₀ := FieldsSat.take hr.3 (h4 ▸ Nat.le_of_lt hp : q' ≤ c₀.fields.length)
        obtain ⟨_, hg₂', h10⟩ := rec_field hBS hr.1 hr.2 ha₀ hr₀
        cases hg₂.symm.trans hg₂'
        obtain ⟨h11, h12, h13⟩ := h10 hG₀ hS₀ (.inl rfl) (((fieldsSat_iff (Nat.le_refl _)).1 hr.3).2 q' _ x (h4 ▸ hp) ha₀ hx)
        have hfB := famOK_famVals hs.sem hGB
        have hq : (fs.take q').length = q' := by rw [List.length_take]; omega
        rw [h9 _ (ctorCtx_sat hs.sem hs.sat hf' hc hfB (Nat.le_of_lt hp) ihp), occ_val hfB.1 hq (famVals_get hh), (tele_congr (I' := I) (v' := levelVal v ls) (Δ' := γ₀) (ρ' := ext (ext ρ (Ds.map (val I v · ρ))) (fs.take q')) (by simp) ?_).1, ← h12]
        · refine lamT_mem h11 (fun ys hy => ?_) fun ys hy => ?_ <;>
            (have e : (is₀.map (instAt ls Ds (q' + γ₀.length))).map (val I v · (ext (ext ρ (fs.take q')) ys)) =
                is₀.map (val I (levelVal v ls) · (ext (ext (ext ρ (Ds.map (val I v · ρ))) (fs.take q')) ys)) := by
              rw [List.map_map]
              refine List.map_congr_left fun i _ => ?_
              show val I v (instAt _ _ _ i) _ = _
              rw [← ext_append, val_instAt (by rw [List.length_append, hq, hy.length]), ext_append]
             have hT := ((inst_tele hI₂).2 _).2 (h13 ys hy).1
             rw [e, aps_fam hs.sem hGB hh hT])
          · exact U_Ty hs.sem.lvl_le (hGB _ _ hh _ hT).1
          · exact ((hGB _ _ hh _ hT).2 _).2 (hrec q' _ γ₀ j₀ is₀ x ha₀ hr₀ hx ys hy j' _ g₂ hg₂ ho hh hI₂)
        · intro i A A' ys hA hA' hi
          rw [List.getElem?_mapIdx, hA'] at hA
          cases hA
          rw [← ext_append, val_instAt (by rw [List.length_append, hq, hi]), ext_append]
  have hsB := hsB _ (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq hlen)] at hsB
  have h9 := ind_intro hs.sem (mk_rule hs.sem hf' hc hsB).1
  rw [link_idx h3 hlen.symm, ← hr.4] at h9
  rw [hr.5, ctorVal, hlv]
  exact h9
end
end OwnTheory
