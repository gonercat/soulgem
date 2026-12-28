module

public import Soulgem.Rules.Truth.Template

/-! The nested families of a block: containers, groups, and which families a group creates. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)

universe u

theorem unique_of_nodup {E : Env} (hn : (envNames E).Nodup) : UniqueNames E := by
  intro k hk k' hk' e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
  have h2 := List.pairwise_iff_getElem.1 hn
  simp only [envNames, List.length_map, List.getElem_map] at h2
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (h2 i j hi hj h e).elim
  · subst h; rfl
  · exact (h2 j i hj hi h e.symm).elim

theorem unique_types {E : Env} {B : Block} (hn : (envNames (.induct B :: E)).Nodup) : UniqueNames (Block.typesEnv E B) := by
  refine unique_of_nodup ?_
  rw [envNames_cons, List.nodup_append] at hn
  rw [envNames, typesEnv_consts, List.map_append, List.nodup_append]
  have h1 : declNames (.induct B) = B.typeConsts.map (·.name) ++ ((B.ctorConsts ++ B.recConsts).map (·.name)) := by
    simp only [declNames, Decl.consts, List.map_append, List.append_assoc]
  rw [h1, List.nodup_append] at hn
  exact ⟨hn.1.1, hn.2.1, fun a ha b hb => hn.2.2 a (List.mem_append_left _ ha) b hb⟩

/-- Family `i` of `B` is `g.{ls} Ds` for a type `g` of the block `B₀`. -/
structure NestedAt (E : Env) (B : Block) (i : Nat) (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) (g : Family) : Prop where
  le : B.own.length ≤ i
  get : B.fams[i]? = some f
  outer : f.outer = some (ls, Ds)
  ok : Block.NestedOK E B i f ls Ds B₀ g
  own : ∀ g ∈ B₀.own, g.outer = none

theorem NestedAt.univs {E : Env} {B : Block} {i : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family}
    (h : NestedAt E B i f ls Ds B₀ g) : ls.length = B₀.univs := (instance_lengths h.ok.inst h.outer (h.own g h.ok.outer.2)).1

theorem NestedAt.args {E : Env} {B : Block} {i : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family}
    (h : NestedAt E B i f ls Ds B₀ g) : Ds.length = B₀.params.length := (instance_lengths h.ok.inst h.outer (h.own g h.ok.outer.2)).2

/-- What is used of an earlier block, with its field types over parameters and own types. -/
structure Frame (E₀ : Env) (B₀ : Block) (O : List Term) : Prop where
  opened : Opened E₀ B₀ O
  own : ∀ g ∈ B₀.own, g.outer = none
  nested : ∀ (k : Nat) (f : Family), B₀.own.length ≤ k → B₀.fams[k]? = some f → ∃ ls Ds, f.outer = some (ls, Ds)
  field : ∀ f ∈ B₀.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, Consts (· ∈ envNames E₀) a.type

section
variable {E : Env} {B : Block}

theorem names_mem {c : Name} {m : Nat} (h : Names E c m) : c ∈ envNames E :=
  let ⟨_, hk, e, _⟩ := h; e ▸ List.mem_map_of_mem hk

theorem exists_frame (hE : LocEnv.{u} E) {o : Bool} (hB : B.OK o E) (hn : (envNames (.induct B :: E)).Nodup) : ∃ O, Frame E B O := by
  have hL := block_loc hE hB hn
  have hnest : ∀ (k : Nat) (f : Family), B.own.length ≤ k → B.fams[k]? = some f → ∃ ls Ds B₀ g, f.outer = some (ls, Ds) ∧ f ∈ B.nested ∧
      Block.NestedOK E B (B.own.length + (k - B.own.length)) f ls Ds B₀ g := fun k f hk hf => by
    rw [Block.fams, List.getElem?_append_right hk] at hf
    obtain ⟨ls, Ds, B₀, g, h1, h2⟩ := hB.nested _ f hf
    exact ⟨ls, Ds, B₀, g, h1, List.mem_of_getElem? hf, h2⟩
  let P : Nat → Term → Prop := fun k A => (k < B.own.length → A = .var (B.own.length - 1 - k)) ∧
    (∀ (f : Family) ls Ds, B.own.length ≤ k → B.fams[k]? = some f → f.outer = some (ls, Ds) →
      ∃ Ds', A = apps (const f.name ls) Ds' ∧ Ds = Ds'.map (·.subst (argSub B.ownTypes))) ∧
    Consts (· ∈ envNames E) A
  obtain ⟨O, h1, h2⟩ : ∃ O : List Term, O.length = B.fams.length ∧ ∀ k A, O[k]? = some A → P k A := by
    refine exists_list fun k hk => ?_
    rcases Nat.lt_or_ge k B.own.length with h | h
    · exact ⟨_, fun _ => rfl, fun _ _ _ h' => by omega, trivial⟩
    · have hf := List.getElem?_eq_getElem hk
      obtain ⟨ls, Ds, B₀, g, h1, hm, h2⟩ := hnest k _ h hf
      obtain ⟨Ds', h3, h4⟩ := h2.uniform
      refine ⟨apps (const B.fams[k].name ls) Ds', fun h' => by omega, fun f ls' Ds₁ _ hf' h1' => ?_, all_apps.2 ⟨?_, fun D hD => ?_⟩⟩
      · cases hf.symm.trans hf'; cases h1.symm.trans h1'; exact ⟨Ds', rfl, h4⟩
      · exact mem_envNames h2.outer.1 (h2.inst.name.symm ▸ own_declNames h2.outer.2)
      · obtain ⟨ls', Ds₁, h5, _, _, h6, _⟩ := hL.nested _ hm
        cases h1.symm.trans h5
        have h7 := h6 (D.instMany B.ownTypes) (h4 ▸ List.mem_map_of_mem hD)
        refine All.mono (consts_not_mentions (All.of_subst (loc_consts h7)) (h3 D hD).1) (hc := fun c _ hc => ?_)
        obtain ⟨⟨m, hm⟩, h8⟩ := hc
        obtain ⟨k', hk', rfl, _⟩ := typesEnv_names hm
        rcases List.mem_append.1 hk' with h | h
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
          exact (h8 (List.mem_map_of_mem hf)).elim
        · exact List.mem_map_of_mem h
  have hget {k : Nat} (hk : k < B.fams.length) : O[k]? = some (O[k]'(h1 ▸ hk)) := List.getElem?_eq_getElem _
  refine ⟨O, ⟨h1, fun k hk => ?_, fun k f ls Ds hk hf ho => ?_, fun A hA => ?_⟩, hB.own, fun k f hk hf => ?_, fun f hf c hc a ha => ?_⟩
  · have h3 := hget (k := k) (by simp only [Block.fams, List.length_append]; omega)
    rw [h3, (h2 k _ h3).1 hk]
  · have h3 := hget (List.getElem?_eq_some_iff.1 hf).1
    obtain ⟨Ds', h4, h5⟩ := (h2 k _ h3).2.1 f ls Ds hk hf ho
    exact ⟨Ds', by rw [h3, h4], h5⟩
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hA
    exact (h2 k A hk).2.2
  · obtain ⟨ls, Ds, _, _, h, _⟩ := hnest k f hk hf; exact ⟨ls, Ds, h⟩
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem ha
    exact (loc_consts (hL.field f hf c hc p a hp)).mono (hc := fun c _ ⟨m, h⟩ => names_mem h)

/-- No nested family before `i` stands for the same type as `f`. -/
def First (B : Block) (i : Nat) (f : Family) : Prop := ∀ (j : Nat) (f' : Family), B.own.length ≤ j → j < i → B.fams[j]? = some f' →
  (f'.at B f'.name).nf ≠ (f.at B f.name).nf

/-- The nested families of `B`, without repetition, as closed terms over its parameters. -/
def Atom (B : Block) (i : Nat) (a : Term) : Prop := B.own.length ≤ i ∧ ∃ f, B.fams[i]? = some f ∧ a = (f.at B f.name).nf ∧ First B i f

theorem Atom.first {i : Nat} {a : Term} (h : Atom B i a) {f : Family} (hf : B.fams[i]? = some f) : a = (f.at B f.name).nf ∧ First B i f := by
  obtain ⟨_, f', hf', h⟩ := h; cases hf.symm.trans hf'; exact h

theorem exists_atom {i : Nat} {f : Family} (hi : B.own.length ≤ i) (hf : B.fams[i]? = some f) : ∃ r, Atom B r (f.at B f.name).nf := by
  induction i using Nat.strongRecOn generalizing f with
  | ind i ih =>
    by_cases h : First B i f
    · exact ⟨i, hi, f, hf, rfl, h⟩
    · simp only [First, Classical.not_forall] at h
      obtain ⟨j, f', hj, hlt, hf', e⟩ := h
      obtain ⟨r, hr⟩ := ih j hlt hj hf'
      exact ⟨r, Classical.not_not.1 e ▸ hr⟩

variable {o : Bool} (hB : B.OK o E) (hn : (envNames (.induct B :: E)).Nodup) (hown : ∀ B₀, .induct B₀ ∈ E → ∀ g ∈ B₀.own, g.outer = none)
include hB hn hown

theorem nestedAt {i : Nat} {f : Family} (hi : B.own.length ≤ i) (hf : B.fams[i]? = some f) : ∃ ls Ds B₀ g, NestedAt E B i f ls Ds B₀ g := by
  have hf' : B.nested[i - B.own.length]? = some f := by rw [Block.fams, List.getElem?_append_right hi] at hf; exact hf
  obtain ⟨ls, Ds, B₀, g, h1, h2⟩ := hB.nested _ f hf'
  rw [show B.own.length + (i - B.own.length) = i by omega] at h2
  exact ⟨ls, Ds, B₀, g, hi, hf, h1, h2, hown B₀ h2.outer.1⟩

omit hB hown in
theorem env_nodup' : (envNames E).Nodup := by rw [envNames_cons, List.nodup_append] at hn; exact hn.2.1

omit hB hn hown in
theorem NestedAt.at {i : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (h : NestedAt E B i f ls Ds B₀ g) (c : Name) :
    f.at B c = apps (const c ls) Ds := by rw [Family.at, h.outer]

omit hB hn hown in
theorem NestedAt.nf {i : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (h : NestedAt E B i f ls Ds B₀ g) (c : Name) :
    (f.at B c).nf = apps (const c (ls.map Level.nf)) (Ds.map Term.nf) := by rw [h.at, nf_apps]; rfl

omit hB hown in
/-- A name of a container has one container. -/
theorem NestedAt.container {i i' : Nat} {f f' : Family} {ls ls' : List Level} {Ds Ds' : List Term} {B₀ B₀' : Block} {g g' : Family}
    (h : NestedAt E B i f ls Ds B₀ g) (h' : NestedAt E B i' f' ls' Ds' B₀' g') (hf : f'.name ∈ declNames (.induct B₀)) : B₀ = B₀' := by
  have := decl_unique (env_nodup' hn) h.ok.outer.1 h'.ok.outer.1 hf (h'.ok.inst.name.symm ▸ own_declNames h'.ok.outer.2)
  exact Decl.induct.inj this

theorem atoms : Atoms (Atom B) := by
  refine ⟨fun {i a} ha => ?_⟩
  obtain ⟨hi, f, hf, rfl, _⟩ := ha
  obtain ⟨ls, Ds, B₀, g, h⟩ := nestedAt hB hn hown hi hf
  exact ⟨_, _, _, h.nf _⟩

end

/-- A constructor field of a family of `B₀`. -/
def FieldOf (B₀ : Block) (p : Nat) (a : Field) : Prop := ∃ g ∈ B₀.fams, ∃ c ∈ g.ctors, c.fields[p]? = some a

/-- The arguments of a template in normal form. -/
noncomputable def groupNf (B₀ : Block) (ls : List Level) (Ds : List Term) : List Term := groupArgs B₀ (ls.map Level.nf) (Ds.map Term.nf)

/-- The families of `B₀` at `ls`, `Ds` have a field whose type contains the nested family `i` of `B`, not only through `Ds`. -/
def Creates (E : Env) (B : Block) (B₀ : Block) (ls : List Level) (Ds : List Term) (i : Nat) : Prop :=
  ∃ E₁ E₀ O, E = E₁ ++ .induct B₀ :: E₀ ∧ Frame E₀ B₀ O ∧ ∃ p a, FieldOf B₀ p a ∧
    ¬ TLits (Atom B) (· ≠ i) p (upn p (argSub (groupNf B₀ ls Ds))) ((tmpl B₀ O p a.type).instL ls).nf

def Created (E : Env) (B : Block) (Live : Nat → Prop) (j i : Nat) : Prop :=
  Live i ∧ ∃ f ls Ds B₀ g, NestedAt E B j f ls Ds B₀ g ∧ Creates E B B₀ ls Ds i

theorem tmpl_consts {E₀ : Env} {B₀ : Block} {O : List Term} (h : Frame E₀ B₀ O) {p : Nat} {a : Field} (ha : FieldOf B₀ p a) :
    Consts (· ∈ envNames E₀) (tmpl B₀ O p a.type) := by
  obtain ⟨g, hg, c, hc, ha⟩ := ha
  refine All.subst (All.shift (h.field g hg c hc a (List.mem_of_getElem? ha))) fun i => ?_
  rw [upn_eq]
  split
  · trivial
  · refine All.shift ?_
    rcases argσ_mem (As := O) (i := i - p) with h1 | ⟨j, h1⟩
    · exact h.opened.consts _ h1
    · rw [h1]; trivial

theorem consts_nf {P : Name → Prop} {t : Term} (h : Consts P t) : Consts P t.nf := by
  induction t with
  | var | sort | lit => trivial
  | const => exact h
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ⟨trivial, ih h.2⟩

theorem creation {E : Env} {B : Block} {o : Bool} (hB : B.OK o E) (hn : (envNames (.induct B :: E)).Nodup)
    (hown : ∀ B₀, .induct B₀ ∈ E → ∀ g ∈ B₀.own, g.outer = none) (Live : Nat → Prop) :
    Creation (Atom B) Live (fun i => match B.fams[i]? with | some f => ordN E f.name | none => 0) (Created E B Live) := by
  refine ⟨fun h => h.1, fun {j i g₁ ls₁ Ds₁} ha h => ?_⟩
  obtain ⟨_, f, ls, Ds, B₀, g, hj, E₁, E₀, O, hE, hF, p, a, hfl, h1⟩ := h
  obtain ⟨_, f', hf', e, _⟩ := ha
  cases hj.get.symm.trans hf'
  rw [hj.nf] at e
  obtain ⟨rfl, rfl, rfl⟩ := const_apps_inj e
  refine ⟨p, _, _, h1, fun A hA => ?_, (consts_nf (all_instL.2 (tmpl_consts hF hfl))).mono (hc := fun c _ hc i ls Ds ha => ?_)⟩
  · rcases List.mem_append.1 hA with h | h
    · exact .inl h
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 h
      refine .inr fun i us ha => ?_
      rw [← apps_append] at ha
      obtain ⟨hi, f', hf', e, _⟩ := ha
      obtain ⟨_, _, B₀', _, h'⟩ := nestedAt hB hn hown hi hf'
      rw [h'.nf] at e
      obtain ⟨e1, _, e3⟩ := const_apps_inj e
      cases hj.container hn h' (e1 ▸ own_declNames hg')
      have h2 := congrArg List.length e3
      rw [List.length_append, List.length_map, List.length_map, hj.args, h'.args] at h2
      exact List.length_eq_zero_iff.1 (by omega)
  · obtain ⟨hi, f', hf', e, _⟩ := ha
    obtain ⟨_, _, B₀', _, h'⟩ := nestedAt hB hn hown hi hf'
    rw [h'.nf] at e
    obtain ⟨rfl, _, _⟩ := const_apps_inj e
    simp only [hf', hj.get]
    have hnE := env_nodup' hn
    subst hE
    have e1 : f.name ∈ declNames (.induct B₀) := hj.ok.inst.name.symm ▸ own_declNames hj.ok.outer.2
    rw [ordN_append (c := f.name) hnE (by rw [envNames_cons]; exact List.mem_append_left _ e1),
      show ordN (.induct B₀ :: E₀) f.name = E₀.length + 1 from ite_eq_left e1]
    have hc' : f'.name ∈ envNames (.induct B₀ :: E₀) := by rw [envNames_cons]; exact List.mem_append_right _ hc
    rw [ordN_append hnE hc']
    have hn2 : (envNames (.induct B₀ :: E₀)).Nodup := by
      rw [envNames, Env.consts, List.flatMap_append, List.map_append, List.nodup_append] at hnE; exact hnE.2.1
    rw [envNames_cons, List.nodup_append] at hn2
    rw [ordN, ite_eq_right fun h => hn2.2.2 _ h _ hc rfl]
    exact Nat.lt_succ_of_le ordN_le
end OwnTheory
