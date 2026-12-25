module

public import Soulgem.Checker.Blocks.SkelOf
public import Soulgem.Checker.Blocks.PutOwn
public import Soulgem.Theory.Blocks.Join

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ps : List Name} {us : List RawLevel} {r : Nat → Nat}

theorem newVars_cons (Γ : List Tree) (A : Tree) (As : List Tree) :
    newVars ps us r Γ (A :: As) = (r Γ.length, A.inVars ps us r Γ) :: newVars ps us r (Γ ++ [A]) As := by
  refine List.ext_getElem? fun i => ?_
  cases i with
  | zero => simpa using newVars_get (ps := ps) (ls := us) (r := r) Γ (A :: As) (f := 0) (A := A) rfl
  | succ i =>
    rw [List.getElem?_cons_succ]
    cases h : As[i]? with
    | none =>
      have h := List.getElem?_eq_none_iff.mp h
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    | some D =>
      rw [newVars_get Γ (A :: As) (f := i + 1) (A := D) (by simpa using h), newVars_get (Γ ++ [A]) As h]
      simp [Nat.add_right_comm, Nat.add_assoc]

theorem newVars_nil_reverse (Γ : List Tree) : (newVars ps us r ([]) Γ).reverse = cxtVars ps us r Γ := by
  have := vars_append (ps := ps) (ls := us) (r := r) ([]) Γ
  simpa [cxtVars, cxtVars.go] using this.symm

theorem newVars_append' (Γ As Bs : List Tree) : newVars ps us r Γ (As ++ Bs) = newVars ps us r Γ As ++ newVars ps us r (Γ ++ As) Bs := by
  induction As generalizing Γ with
  | nil => simp [newVars]
  | cons A As ih => rw [List.cons_append, newVars_cons, ih, newVars_cons]; simp

theorem vars_nodup (hr : Function.Injective r) (Γ : List Tree) : (cxtVars ps us r Γ).Nodup := by
  induction Γ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton Γ A ih =>
    rw [vars_snoc]
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih⟩
    have := vars_fresh (A := []) hr h (A.inVars ps us r Γ)
    simp at this

namespace Tree

theorem put_bvar {t : Tree} : ∀ {d : Nat}, t.put (fun i => .bvar i) d = t := by
  induction t with
  | bvar i =>
    intro d
    by_cases h : i < d
    · simp [put, h]
    · simp only [put, h, lift, Nat.not_lt_zero, ite_false]; congr 1; omega
  | _ => intros; simp_all [put]

theorem put_ownAtom_zero (t : Tree) (d : Nat) : t.put (ownAtom 0) d = t := by
  have : ownAtom 0 = fun i => .bvar i := by funext i; simp [ownAtom]
  rw [this, put_bvar]

theorem put_below (W : Nat → Tree) (k : Nat) (t : Tree) (d : Nat) : t.put W (d + k) = t.put (fun i => if i < k then .bvar i else (W (i - k)).lift k 0) d := by
  induction t generalizing d with
  | bvar i =>
    simp only [put]
    by_cases h : i < d
    · simp [h, show i < d + k by omega]
    · by_cases h2 : i < d + k
      · simp only [h, h2, show i - d < k by omega, ite_true, ite_false, lift, Nat.not_lt_zero]; congr 1; omega
      · simp only [h, h2, show ¬ i - d < k by omega, ite_false, lift_lift, show i - (d + k) = i - d - k by omega, Nat.add_comm k d]
  | atom | sort | const | lit => rfl
  | app a b h1 h2 => simp only [put, h1, h2]
  | lam a b h1 h2 | pi a b h1 h2 => simp only [put, h1, ← h2, Nat.add_right_comm]
  | letE a v b h1 h2 h3 => simp only [put, h1, h2, ← h3, Nat.add_right_comm]
  | proj S i e ih => simp only [put, ih]

theorem opens_put {t : Tree} (ht : t.atoms = ∅) {own S σ : List (Nat × Tree)} (hr : ∀ i, t.reads i → i < S.length + own.length + σ.length) :
    (t.put (ownAtom own.length) S.length).opens ps us own (S ++ σ) 0 = t.within ps us (S ++ own.reverse ++ σ) := by
  have h := put_below (ownAtom own.length) S.length t 0
  rw [Nat.zero_add] at h
  rw [h, opens]
  refine fill_put ht fun i hi e => ?_
  have hi := hr i (by rwa [Nat.zero_add] at hi)
  by_cases h1 : i < S.length
  · simp only [h1, ite_true, lift, Nat.not_lt_zero, ite_false, fill, show ¬ i + e < e by omega, Nat.add_sub_cancel, List.map_append, atomAt]
    rw [List.getElem?_append_left (by simpa using h1), List.append_assoc, List.getElem?_append_left h1]
    simp [h1]
  · simp only [h1, ite_false, ownAtom, atomAt]
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    by_cases h2 : i - S.length < own.length
    · simp only [h2, ite_true, lift, fill]
      rw [List.getElem?_append_left (by simpa using h2), List.getElem?_reverse h2]
      simp [show own.length - 1 - (i - S.length) < own.length by omega]
    · simp only [h2, ite_false, lift, Nat.not_lt_zero, fill, show ¬ i - S.length - own.length + S.length + e < e by omega, Nat.add_sub_cancel, List.map_append]
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_reverse, Nat.add_sub_cancel]
      have h3 : i - S.length - own.length < σ.length := by omega
      simp [h3]

theorem opens_vars_eq {t : Tree} (ht : t.atoms = ∅) {Γ : List Tree} (hr : ∀ i, t.reads i → i < Γ.length) :
    t.opens ps us ([]) (cxtVars ps us r Γ) 0 = t.inVars ps us r Γ := by
  have := opens_put (ps := ps) (us := us) ht (own := []) (S := []) (σ := cxtVars ps us r Γ) (by simpa using hr)
  simpa [put_ownAtom_zero, inVars] using this

theorem unbind_put (hi : Function.Injective r) (P Os : List Tree) (u : Tree) : ∀ (Fs F : List Tree), Scoped (P ++ Os ++ F ++ Fs) → u.atoms = ∅ →
    (∀ i, u.reads i → i < (P ++ Os ++ F ++ Fs).length) →
    ((Fs.foldr .pi u).put (ownAtom Os.length) F.length).unbind ps us (newVars ps us r P Os) ((newVars ps us r (P ++ Os) F).reverse ++ cxtVars ps us r P)
      (newVars ps us r (P ++ Os ++ F) Fs) = some (u.inVars ps us r (P ++ Os ++ F ++ Fs)) := by
  have all (F : List Tree) : (newVars ps us r (P ++ Os) F).reverse ++ (newVars ps us r P Os).reverse ++ cxtVars ps us r P = cxtVars ps us r (P ++ Os ++ F) := by
    rw [vars_append (P ++ Os), vars_append P, List.append_assoc]
  have step (F : List Tree) {t : Tree} (ht : t.atoms = ∅) (hr : ∀ i, t.reads i → i < (P ++ Os ++ F).length) :
      (t.put (ownAtom Os.length) F.length).opens ps us (newVars ps us r P Os) ((newVars ps us r (P ++ Os) F).reverse ++ cxtVars ps us r P) 0 =
        t.inVars ps us r (P ++ Os ++ F) := by
    have := opens_put (ps := ps) (us := us) ht (own := newVars ps us r P Os) (S := (newVars ps us r (P ++ Os) F).reverse) (σ := cxtVars ps us r P)
      fun i hi => by have := hr i hi; simp only [List.length_append] at this; simp; omega
    simp only [newVars_length, List.length_reverse] at this
    rw [this, all]; rfl
  intro Fs
  induction Fs with
  | nil =>
    intro F _ hu hr
    rw [List.append_nil] at hr ⊢
    simp only [List.foldr_nil, newVars, List.length_nil, List.take_zero, List.reverse_nil, unbind]
    exact congrArg some (step F hu hr)
  | cons A Fs ih =>
    intro F hs hu hr
    have e : P ++ Os ++ F ++ A :: Fs = P ++ Os ++ (F ++ [A]) ++ Fs := by simp
    have hA := hs (P ++ Os ++ F).length A (by simp)
    have hx : (r (P ++ Os ++ F).length, A.inVars ps us r (P ++ Os ++ F)) ∉ newVars ps us r P Os ++ ((newVars ps us r (P ++ Os) F).reverse ++ cxtVars ps us r P) := by
      intro h
      have : (r (P ++ Os ++ F).length, A.inVars ps us r (P ++ Os ++ F)) ∈ cxtVars ps us r (P ++ Os ++ F) := by
        rw [← all]; simp only [List.mem_append, List.mem_reverse] at h ⊢; tauto
      exact vars_fresh (A := []) hi this (A.inVars ps us r (P ++ Os ++ F)) (by simp)
    have := ih (F ++ [A]) (e ▸ hs) hu (e ▸ hr)
    rw [newVars_append (P ++ Os) F A, List.reverse_append, List.reverse_singleton, List.length_append (as := F), List.append_assoc, List.singleton_append, ← List.append_assoc (P ++ Os) F ([A])] at this
    rw [newVars_cons, e, ← List.append_assoc (P ++ Os) F ([A]), ← this]
    simp only [List.foldr_cons, put, unbind]
    rw [ite_eq_left (And.intro (step F hA.1 hA.2) hx)]; rfl

theorem own_levels {Ss qs ps : List Name} {np : Nat} (t : Tree) : ∀ d : Nat, t.levelsIn qs → (t.own Ss ps np d).levelsIn qs := by
  induction t with
  | bvar | sort | const | lit | atom => intro d h; unfold own; split <;> first | rfl | exact h
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 =>
    intro d h
    unfold own; split
    · rfl
    · simp only [levelsIn, Bool.and_eq_true] at h ⊢; exact ⟨h1 _ h.1, h2 _ h.2⟩
  | letE a v b h1 h2 h3 =>
    intro d h
    unfold own; split
    · rfl
    · simp only [levelsIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h1 _ h.1.1, h2 _ h.1.2⟩, h3 _ h.2⟩
  | proj S i e ih =>
    intro d h
    unfold own; split
    · rfl
    · exact ih d h

end Tree

theorem cut_pis (Ds : List Tree) (R : Tree) : (Ds.foldr Tree.pi R).cut Ds.length = some (Ds.foldr .pi (.sort .zero), R) := by
  induction Ds with
  | nil => rfl
  | cons A Ds ih => simp [Tree.cut, ih]

def ParsAt (B : Blocks Φ) (c : Name) (ps : List Name) (us : List RawLevel) (P : List Tree) (t rest : Tree) : Prop :=
  ∃ Ds : List Tree, t = Ds.foldr .pi rest ∧ Ds.length = P.length ∧ ∀ (i : Nat) E A, Ds[i]? = some E → P[i]? = some A → c ∉ E.consts Φ ∧
    (E = A ∨ E.atoms = ∅ ∧ (∀ j, E.reads j → j < i) ∧ ∃ l, SortIn B ps us (P.take i) E l ∧ EqIn B ps us (P.take i) E A)

theorem ParsAt.rest {b : RawBlock} {c : Name} {P : List Tree} {t R : Tree} (h : ParsAt B c ps us P t R) (hn : b.nparams = P.length) : b.rest t = R := by
  obtain ⟨Ds, rfl, h2, _⟩ := h
  rw [RawBlock.rest, hn, ← h2, cut_pis]; rfl

theorem binds_of (hi : Function.Injective r) : ∀ (As Ds Γ : List Tree), Scoped (Γ ++ As) → Ds.length = As.length →
    (∀ (i : Nat) E A, Ds[i]? = some E → As[i]? = some A → E = A ∨ E.atoms = ∅ ∧ (∀ j, E.reads j → j < Γ.length + i) ∧
      ∃ l, SortIn B ps us (Γ ++ As.take i) E l ∧ EqIn B ps us (Γ ++ As.take i) E A) →
    Binds B ps us (cxtVars ps us r Γ) (Ds.foldr .pi (.sort .zero)) (newVars ps us r Γ As)
  | [], [], Γ, _, _, _ => by simpa [newVars] using Binds.nil
  | A :: As, E :: Ds, Γ, hs, hl, h => by
    have e : Γ ++ A :: As = Γ ++ [A] ++ As := by simp
    have hA := hs Γ.length A (by simp)
    have h0 := h 0 E A rfl rfl
    have sc : Scoped Γ := hs.left
    simp only [List.take_zero, List.append_nil, Nat.add_zero] at h0
    rw [newVars_cons, List.foldr_cons]
    refine .cons ?_ (fun h => vars_fresh (A := []) hi h (A.inVars ps us r Γ) (by simp)) ?_
    · rcases h0 with rfl | ⟨h1, h2, l, h3, h4⟩
      · exact .inl (Tree.opens_vars_eq hA.1 hA.2)
      · rw [Tree.opens_vars_eq h1 h2]
        exact .inr ⟨_, h3.inVars sc h1, h4.inVars sc h1 hA.1⟩
    · have hv := vars_snoc (ps := ps) (ls := us) (r := r) Γ A
      rw [vars_length] at hv
      rw [← hv]
      refine binds_of hi As Ds (Γ ++ [A]) (e ▸ hs) (by simpa using hl) fun i E' A' h1 h2 => ?_
      have := h (i + 1) E' A' (by simpa using h1) (by simpa using h2)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

namespace DSkel

variable {S : DSkel} {D : Set Name} {qs : List Name} {c : Name} {b : RawBlock} {E : Tree}

structure Record (S : DSkel) (Φ : Table) (c : Name) (ps : List Name) (us : List RawLevel) (b : RawBlock) : Prop where
  nparams : b.nparams = S.params.length
  ntypes : b.types.length = S.own.length
  first : ∃ t R, b.types[0]? = some t ∧ t.name = c ∧ t.type = (S.params.map Prod.fst).foldr .pi R
  type : ∀ (s : Nat) t, b.types[s]? = some t → t.params = ps ∧ ∃ R, ParsAt (theBlocks Φ) c ps us (S.params.map Prod.fst) t.type R ∧ c ∉ R.consts Φ ∧
    (S.own[s]? = some R ∨ ∃ A ix l, S.own[s]? = some A ∧ S.indices[s]? = some ix ∧ R.atoms = ∅ ∧ (∀ i, R.reads i → i < S.params.length) ∧
      SortIn (theBlocks Φ) ps us (S.params.map Prod.fst) R l ∧ EqIn (theBlocks Φ) ps us (S.params.map Prod.fst) R A ∧
      ∀ g l, R.cut ix.length ≠ some (g, .sort l))
  nctors : ∀ (s : Nat) t, b.types[s]? = some t → ∃ Cs, S.ctors[s]? = some Cs ∧ (b.ctorsOf t.name).length = Cs.length
  owner : ∀ k ∈ b.ctors, ∃ t ∈ b.types, k.induct = t.name
  ctor : ∀ (s : Nat) t (i : Nat) k, b.types[s]? = some t → (b.ctorsOf t.name)[i]? = some k → k.params = ps ∧
    ParsAt (theBlocks Φ) c ps us (S.params.map Prod.fst) k.type (b.rest k.type) ∧ ∃ C, DGroup.ctor ⟨S.own, S.ctors⟩ s i = some C ∧
      b.Splits k.params k.type (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets))

theorem lvls_skel : (S.skel ps us qs).lvls = qs.map .param := rfl

theorem pars_skel : (S.skel ps us qs).pars = newVars ps us (2 * ·) ([]) (S.params.map Prod.fst) := by
  rw [← paramCxt_trees]; exact params_fst

theorem ixOf_skel {s : Nat} {ix} (h : S.indices[s]? = some ix) (hl : S.indices.length = S.ctors.length) :
    (S.skel ps us qs).ixOf s = newVars ps us (2 * ·) (S.params.map Prod.fst) (ix.map Prod.fst) := by
  obtain ⟨Cs, hC⟩ : ∃ Cs, S.ctors[s]? = some Cs := ⟨_, List.getElem?_eq_getElem (hl ▸ (List.getElem?_eq_some_iff.mp h).1)⟩
  rw [Skel.ixOf, types_get', hC]
  simp only [Option.map_some, Option.getD_some, withLevels_fst, List.getD_eq_getElem?_getD, h, paramCxt_trees]

theorem Groups.pars (hG : S.Groups Φ D ps us) : S.paramCxt.Good Φ D := fun p x hx => by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hx)
  exact hG.params p y.1 (by simp [hy])

theorem samePars {t E : Tree} (hu : us = qs.map .param) (hP : Scoped (S.params.map Prod.fst))
    (h : ParsAt (theBlocks Φ) c ps us (S.params.map Prod.fst) t E) : (S.skel ps us qs).SamePars Φ c ps t := by
  obtain ⟨Ds, rfl, h2, h3⟩ := h
  have hl : (S.skel ps us qs).params.length = Ds.length := by rw [h2]; simp [skel, withLevels]
  refine ⟨_, _, hl ▸ cut_pis Ds E, ?_, ?_⟩
  · have : ∀ Es : List Tree, (∀ E ∈ Es, c ∉ E.consts Φ) → c ∉ (Es.foldr Tree.pi (.sort .zero)).consts Φ := fun Es => by
      induction Es with
      | nil => exact fun _ h => h
      | cons E Es ih => exact fun h hc => hc.elim (h E (.head _)) (ih (fun E hE => h E (.tail _ hE)))
    refine this Ds fun E hE => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hE
    exact (h3 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (h2 ▸ hi))).1
  · rw [lvls_skel, ← hu, pars_skel]
    refine binds_of (Γ := ([])) double_inj _ Ds (by simpa using hP) h2 fun i E A h4 h5 => ?_
    simpa using (h3 i E A h4 h5).2

theorem spellsType_of {t : IndType} {R : Tree} {ix : List (Tree × RawLevel)} (hu : us = qs.map .param) (ht : t.params = ps)
    (hs : Scoped (S.params.map Prod.fst ++ ix.map Prod.fst)) (hc : t.type.cut S.params.length = some (E, R)) (hl : t.type.levelsIn ps)
    (h : R = (ix.map Prod.fst).foldr .pi (.sort S.level) ∨ ∀ g l, R.cut ix.length ≠ some (g, .sort l)) :
    (S.skel ps us qs).spellsType t (newVars ps us (2 * ·) (S.params.map Prod.fst) (ix.map Prod.fst)) = true := by
  have hp : (S.skel ps us qs).params.length = S.params.length := by simp [skel, withLevels]
  simp only [Skel.spellsType, hp, hc, Option.bind_some, newVars_length, List.length_map]
  rcases h with rfl | h
  · have h1 := cut_pis (ix.map Prod.fst) (.sort S.level)
    rw [List.length_map] at h1
    have h2 := Tree.unbind_put (ps := ps) (us := us) (r := (2 * ·)) double_inj (S.params.map Prod.fst) ([]) (.sort .zero) (ix.map Prod.fst) ([])
      (by simpa using hs) rfl fun i hi => hi.elim
    simp only [List.append_nil, List.length_nil, Tree.put_ownAtom_zero] at h2
    have e : newVars ps us (2 * ·) (S.params.map Prod.fst) ([]) = [] := by simp [newVars]
    rw [e, List.reverse_nil, List.nil_append] at h2
    have h3 : (S.skel ps us qs).pars.reverse = cxtVars ps us (2 * ·) (S.params.map Prod.fst) := by rw [pars_skel, newVars_nil_reverse]
    simp only [h1, h3, lvls_skel, ← hu, ht, h2, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨Tree.cut_levelsIn' h1 (Tree.cut_levelsIn hc hl), rfl⟩, rfl⟩
  · split
    · next g l h1 => exact absurd h1 (h g l)
    · rfl

theorem spellsParams_of {t : IndType} {R : Tree} (hu : us = qs.map .param) (ht : t.params = ps) (hs : Scoped (S.params.map Prod.fst))
    (h : t.type = (S.params.map Prod.fst).foldr .pi R) (hl : t.type.levelsIn ps) : (S.skel ps us qs).spellsParams t = true := by
  have hp : (S.skel ps us qs).params.length = (S.params.map Prod.fst).length := by simp [skel, withLevels]
  have h1 := cut_pis (S.params.map Prod.fst) R
  have h2 := Tree.unbind_put (ps := ps) (us := us) (r := (2 * ·)) double_inj ([]) ([]) (.sort .zero) (S.params.map Prod.fst) ([])
    (by simpa using hs) rfl fun i hi => hi.elim
  simp only [List.append_nil, List.length_nil, Tree.put_ownAtom_zero, List.nil_append] at h2
  have e : newVars ps us (2 * ·) ([]) ([]) = [] := by simp [newVars]
  rw [e, List.reverse_nil, List.nil_append] at h2
  rw [← h] at h1
  simp only [Skel.spellsParams, hp, h1, pars_skel, lvls_skel, ← hu, ht, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Tree.cut_levelsIn' h1 hl, h2⟩

theorem ctor_unbind {s : Nat} {C : DCtor} {x : Nat × Tree} (hs : s < S.own.length) (hB : Scoped (S.base.trees ++ C.fields))
    (hC : ∀ t ∈ C.targets, t.atoms = ∅ ∧ ∀ i, t.reads i → i < (S.base.trees ++ C.fields).length) (hx : (S.skel ps us qs).own[s]? = some x) :
    ((C.fields.foldr .pi ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets)).put (ownAtom S.own.length) 0).unbind ps us
      (S.skel ps us qs).own (S.skel ps us qs).pars.reverse (newVars ps us (2 * ·) S.base.trees C.fields) =
      some ((toAtom x).apps (C.targets.map (·.inVars ps us (2 * ·) (S.base.trees ++ C.fields)))) := by
  have eB : S.base.trees = S.params.map Prod.fst ++ (Cxt.types 0 S.own).trees := base_trees S
  have eO : (Cxt.types 0 S.own).trees.length = S.own.length := by simp [Cxt.types]
  have eu : ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets).inVars ps us (2 * ·) (S.base.trees ++ C.fields) =
      (toAtom x).apps (C.targets.map (·.inVars ps us (2 * ·) (S.base.trees ++ C.fields))) := by
    rw [Tree.inVars_apps]
    congr 1
    obtain ⟨A, hA⟩ : ∃ A, (Cxt.types 0 S.own).trees[s]? = some A := ⟨_, List.getElem?_eq_getElem (eO ▸ hs)⟩
    have g1 := newVars_get (ps := ps) (ls := us) (r := (2 * ·)) (S.params.map Prod.fst) _ hA
    rw [own_skel, paramCxt_trees, g1] at hx
    cases hx
    have g2 := vars_get (ps := ps) (ls := us) (r := (2 * ·)) (S.base.trees ++ C.fields) (d := S.params.length + s) (A := A) (by
      rw [eB, List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa [eO] using hs)]; simpa using hA)
    have g3 : (S.base.trees ++ C.fields).length - 1 - (S.params.length + s) = C.fields.length + (S.own.length - 1 - s) := by
      rw [eB]; simp only [List.length_append, List.length_map, eO]; omega
    rw [g3] at g2
    simp only [Tree.inVars, Tree.within, Tree.instL, Tree.close, Nat.not_lt_zero, ite_false, Nat.sub_zero, atomAt, g2]
    simp [eB, List.append_assoc, List.take_append, eO, Nat.le_of_lt hs, List.take_of_length_le (by simp :
      (S.params.map Prod.fst).length ≤ S.params.length + s)]
  have h4 := Tree.unbind_put (ps := ps) (us := us) (r := (2 * ·)) double_inj (S.params.map Prod.fst) (Cxt.types 0 S.own).trees
    ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets) C.fields ([]) (by simpa [eB] using hB) (by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      rw [Tree.atoms_apps] at hy
      rcases hy with hy | ⟨a, ha, hy⟩
      · exact hy
      · rw [(hC a ha).1] at hy; exact hy) (fun i hi => by
      have : ∀ (as : List Tree) (f : Tree), (f.apps as).reads i → f.reads i ∨ ∃ a ∈ as, a.reads i := fun as => by
        induction as with
        | nil => exact fun _ h => .inl h
        | cons a as ih =>
          intro f h
          rcases ih _ h with (h | h) | ⟨a', h', h⟩
          · exact .inl h
          · exact .inr ⟨a, .head _, h⟩
          · exact .inr ⟨a', .tail _ h', h⟩
      rcases this _ _ hi with h | ⟨a, ha, h⟩
      · have h : _ = i := h
        simp only [List.append_nil, List.length_append, List.length_map, eO]; omega
      · have := (hC a ha).2 i h
        simpa [eB] using this)
  have e : ∀ Γ, newVars ps us (2 * ·) Γ ([]) = [] := fun Γ => by simp [newVars]
  rw [e, List.reverse_nil, List.nil_append, eO, List.append_nil, ← eB, eu] at h4
  have h5 : (S.skel ps us qs).pars.reverse = cxtVars ps us (2 * ·) (S.params.map Prod.fst) := by rw [pars_skel, newVars_nil_reverse]
  have h6 : (S.skel ps us qs).own = newVars ps us (2 * ·) (S.params.map Prod.fst) (Cxt.types 0 S.own).trees := by rw [own_skel, paramCxt_trees]
  rw [h5, h6]; exact h4

theorem own_fresh {As : List Tree} {y : Nat × Tree} (hy : y ∈ (S.skel ps us qs).own) (hy' : y ∈ newVars ps us (2 * ·) S.base.trees As) : False := by
  have h7 := vars_nodup (ps := ps) (us := us) (r := (2 * ·)) double_inj (S.base.trees ++ As)
  rw [vars_append, base_trees, vars_append] at h7
  rw [base_trees] at hy'
  rw [own_skel, paramCxt_trees] at hy
  exact (List.nodup_append.mp h7).2.2 y (List.mem_reverse.mpr hy') y (List.mem_append_left _ (List.mem_reverse.mpr hy)) rfl

theorem spellsCtor_of {k : Ctor} {s : Nat} {C : DCtor} {φs : List DForm} {ls : List RawLevel} {x : Nat × Tree} (hu : us = qs.map .param) (hk : k.params = ps)
    (hn : b.nparams = S.params.length) (hty : b.types.length = S.own.length) (hs : s < S.own.length)
    (hB : Scoped (S.base.trees ++ C.fields)) (hC : ∀ t ∈ C.targets, t.atoms = ∅ ∧ ∀ i, t.reads i → i < (S.base.trees ++ C.fields).length)
    (hc : k.type.cut S.params.length = some (E, b.rest k.type)) (hl : k.type.levelsIn ps) (hx : (S.skel ps us qs).own[s]? = some x)
    (h : b.Splits k.params k.type (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets))) :
    (S.skel ps us qs).spellsCtor b k x ⟨withLevels ps us (C.inVars ps us S.base.trees φs).fields ls, (C.inVars ps us S.base.trees φs).targets,
      (C.inVars ps us S.base.trees φs).forms⟩ = true := by
  have hp : (S.skel ps us qs).params.length = S.params.length := by simp [skel, withLevels]
  obtain ⟨h1, h2, h3⟩ := h
  have eB : S.base.trees = S.params.map Prod.fst ++ (Cxt.types 0 S.own).trees := base_trees S
  have eO : (Cxt.types 0 S.own).trees.length = S.own.length := by simp [Cxt.types]
  have eA : (fun i => if i < b.types.length then Tree.atom (b.types.length - 1 - i) (.sort .zero) else .bvar (i - b.types.length)) = ownAtom S.own.length := by
    funext i; rw [hty]; rfl
  rw [hk, hn, eA] at h3
  have h4 := S.ctor_unbind (ps := ps) (us := us) (qs := qs) hs hB hC hx
  simp only [Skel.spellsCtor, hp, hc, hk, h3, withLevels_fst, DCtor.inVars, lvls_skel, ← hu, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, h4⟩, fun y hy hy' => ?_⟩
  · rw [← h3]; exact Tree.own_levels _ _ (Tree.cut_levelsIn hc hl)
  · exact S.own_fresh hy hy'

theorem _root_.Soulgem.DForm.rec_inVars {ls : List RawLevel} {r : Nat → Nat} : ∀ {φ : DForm} {Γ : List Tree}, (φ.inVars ps ls r Γ).Rec ↔ φ.Rec
  | .const, _ => by simp only [DForm.inVars, RForm.Rec, DForm.Rec]
  | .pi _ φ, _ => by simp only [DForm.inVars, RForm.Rec, DForm.Rec]; exact DForm.rec_inVars
  | .recur .., _ => by simp only [DForm.inVars, RForm.Rec, DForm.Rec]

theorem plain_skel (h : S.Plain) : ∀ T ∈ (S.skel ps us qs).types, ∀ C ∈ T.ctors, ∀ φ ∈ C.forms, φ = .const ∨ φ.Rec := by
  intro T hT C hC φ hφ
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hT
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hC
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hφ
  have hz := List.fst_mem_of_mem_zipIdx hz
  cases h1 : (S.forms[x.2]?).bind (·[y.2]?) with
  | none => rw [h1] at hz; cases hz
  | some φs =>
    rw [h1] at hz
    obtain ⟨g, h2, h3⟩ := Option.bind_eq_some_iff.mp h1
    rcases h g (List.mem_of_getElem? h2) φs (List.mem_of_getElem? h3) z.1 hz with h4 | h4
    · rw [h4]; exact .inl rfl
    · exact .inr (DForm.rec_inVars.mpr h4)

theorem Record.matches (R : S.Record Φ c ps us b) (hG : S.Groups Φ D ps us) (hT : S.Typing Φ D ps us) (hu : us = qs.map .param) (hq : qs.Nodup)
    (hn : ps.length = qs.length) (hL : b.LevelsOK) (ha : ∀ m ∈ b.members, m.type.atoms = ∅) (he : Φ.home `Eq = c → c = `Eq ∨ b.types.length ≠ 1)
    (hi : S.Plain) : (S.skel ps us qs).Matches Φ c b := by
  have hP : Scoped (S.params.map Prod.fst) := paramCxt_trees S ▸ hG.pars.scoped
  have hp : (S.skel ps us qs).params.length = S.params.length := by simp [skel, withLevels]
  obtain ⟨l1, l2⟩ := hT.lengths
  have nT : (S.skel ps us qs).types.length = S.own.length := by simp [skel, l1]
  have nO : (S.skel ps us qs).own.length = S.own.length := by rw [own_skel, newVars_length]; simp [Cxt.types]
  have mt {t : IndType} (h : t ∈ b.types) : t.toConst ∈ b.members := List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have mk {k : Ctor} (h : k ∈ b.ctors) : k.toConst ∈ b.members := List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
  have cut {t R : Tree} (h : ParsAt (theBlocks Φ) c ps us (S.params.map Prod.fst) t R) : ∃ E, t.cut S.params.length = some (E, R) := by
    obtain ⟨Ds, rfl, h2, _⟩ := h
    rw [List.length_map] at h2
    exact ⟨_, h2 ▸ cut_pis Ds R⟩
  have sG (s : Nat) (hs : s < b.types.length) : ∃ A ix Cs, S.own[s]? = some A ∧ S.indices[s]? = some ix ∧ S.ctors[s]? = some Cs := by
    have hs := R.ntypes ▸ hs
    exact ⟨_, _, _, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (l2 ▸ l1 ▸ hs), List.getElem?_eq_getElem (l1 ▸ hs)⟩
  have hix {s : Nat} {ix} (h : S.indices[s]? = some ix) : Scoped (S.params.map Prod.fst ++ ix.map Prod.fst) := by
    have : Cxt.Good Φ D (S.paramCxt ++ ix.map fun x => (x.1, RRole.plain)) := hG.pars.append fun i x hx => by
      rw [List.getElem?_map] at hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hT.indices s ix i y.1 y.2 h hy).2
    have := this.scoped
    rw [Cxt.trees, List.map_append] at this
    change Scoped (S.paramCxt.trees ++ _) at this
    rw [paramCxt_trees, List.map_map] at this
    exact this
  obtain ⟨depth, hown⟩ := hG.own
  have hf := hown.fine hG.pars hG.types
  have hfs {s i : Nat} {C} (h : DGroup.ctor ⟨S.own, S.ctors⟩ s i = some C) : Scoped (S.base.trees ++ C.fields) ∧
      ∀ t ∈ C.targets, t.atoms = ∅ ∧ ∀ i, t.reads i → i < (S.base.trees ++ C.fields).length := by
    obtain ⟨φ, _, h2, _, h3, h4⟩ := hf.ctor s i C h
    have e : Cxt.trees (S.paramCxt ++ Cxt.types 0 S.own ++ Cxt.fields C φ C.fields.length) = S.base.trees ++ C.fields := by
      rw [Cxt.trees, List.map_append]
      exact congrArg₂ _ rfl ((DCtor.fields_trees h2 _).trans (List.take_length ..))
    refine ⟨e ▸ h3.scoped, fun t ht => ⟨(h4 t ht).atoms, fun i hi => ?_⟩⟩
    rw [← e, Cxt.trees, List.length_map]; exact (h4 t ht).reads i hi
  have kt {k : Ctor} (hk : k ∈ b.ctors) : ∃ (s : Nat) (t : IndType) (i : Nat), b.types[s]? = some t ∧ (b.ctorsOf t.name)[i]? = some k := by
    obtain ⟨t, ht, e⟩ := R.owner k hk
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨i, hi, e'⟩ := List.getElem_of_mem (List.mem_filter.mpr ⟨hk, by simpa using e⟩ : k ∈ b.ctorsOf (b.types[s]).name)
    exact ⟨s, _, i, List.getElem?_eq_getElem hs, e' ▸ List.getElem?_eq_getElem hi⟩
  have tp {t : IndType} (h : t ∈ b.types) : t.params = ps := by
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem h
    exact (R.type s _ (List.getElem?_eq_getElem hs)).1
  have kp {k : Ctor} (h : k ∈ b.ctors) : k.params = ps := by
    obtain ⟨s, t, i, h1, h2⟩ := kt h
    exact (R.ctor s t i k h1 h2).1
  obtain ⟨t₀, R₀, f1, f2, f3⟩ := R.first
  have tl {t : IndType} (h : t ∈ b.types) : t.type.levelsIn ps := tp h ▸ (hL _ (mt h)).2
  have kl {k : Ctor} (h : k ∈ b.ctors) : k.type.levelsIn ps := kp h ▸ (hL _ (mk h)).2
  refine {
    spells := ?_, levels := hL, closed := ha, eqName := he, plain := S.plain_skel hi
    nctors := fun s t T ht hT' => ?_
    pars := ⟨fun t ht => ?_, fun k hk => ?_⟩
    types := fun s t ht => ?_
    head := by rw [f1, Option.map_some, f2] }
  · simp only [Skel.spells, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hq, R.ntypes.trans nT.symm, nO.trans nT.symm, ?_⟩, fun t ht => ⟨(hL _ (mt ht)).1, ?_⟩⟩, fun k hk => ⟨(hL _ (mk hk)).1, ?_⟩⟩, ?_⟩, ?_⟩
    · rw [pars_skel, own_skel, paramCxt_trees]
      have := newVars_append' (ps := ps) (us := us) (r := (2 * ·)) ([]) (S.params.map Prod.fst) (Cxt.types 0 S.own).trees
      rw [List.nil_append] at this
      rw [← this, ← List.nodup_reverse, newVars_nil_reverse]
      exact vars_nodup double_inj _
    · exact (congrArg List.length (tp ht)).trans hn
    · exact (congrArg List.length (kp hk)).trans hn
    · rw [List.head?_eq_getElem?, f1]
      have := List.mem_of_getElem? f1
      exact spellsParams_of hu (tp this) hP f3 (tl this)
    · intro s hs
      have hs := List.mem_range.mp hs
      obtain ⟨A, ix, Cs, e1, e2, e3⟩ := sG s hs
      have ht := List.getElem?_eq_getElem hs
      generalize b.types[s] = t at ht
      have hm := List.mem_of_getElem? ht
      obtain ⟨hps, Q, h1, h2, h3⟩ := R.type s t ht
      obtain ⟨E, h4⟩ := cut h1
      obtain ⟨x, hx⟩ : ∃ x, (S.skel ps us qs).own[s]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [nO, ← R.ntypes]; exact hs)⟩
      have h6 := ixOf_skel (ps := ps) (us := us) (qs := qs) e2 l2
      rw [Skel.ixOf] at h6
      have h7 := types_get' (S := S) (ps := ps) (ls := us) (qs := qs) s
      rw [e3, Option.map_some] at h7
      rw [ht, hx, h7]
      rw [h7, Option.map_some, Option.getD_some] at h6
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [h6]
        refine spellsType_of hu hps (hix e2) h4 (tl hm) (h3.imp (fun h => ?_) fun ⟨A', ix', l, _, g2, _, _, _, _, g⟩ => ?_)
        · exact hT.own s _ ix h e2
        · cases e2.symm.trans g2; exact g
      · obtain ⟨Cs', g1, g2⟩ := R.nctors s t ht
        cases e3.symm.trans g1
        have hi : i < Cs.length := by simpa using hi
        have hk := List.getElem?_eq_getElem (g2 ▸ hi)
        generalize (b.ctorsOf t.name)[i] = k at hk
        obtain ⟨g3, g4, C, g5, g6⟩ := R.ctor s t i k ht hk
        have hkm : k ∈ b.ctors := (List.mem_filter.mp (List.mem_of_getElem? hk)).1
        have g7 : Cs[i]? = some C := by simpa [DGroup.ctor, e3] using g5
        obtain ⟨E', g8⟩ := cut g4
        obtain ⟨g9, g10⟩ := hfs g5
        rw [hk]
        simp only [List.getElem?_map, List.getElem?_zipIdx, g7, Option.map_some]
        exact spellsCtor_of hu g3 R.nparams R.ntypes (R.ntypes ▸ hs) g9 g10 g8 (kl hkm) hx g6
  · obtain ⟨Cs, g1, g2⟩ := R.nctors s t ht
    rw [types_get', g1] at hT'
    cases hT'
    simpa using g2
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨hps, Q, h1, _⟩ := R.type s _ (List.getElem?_eq_getElem hs)
    rw [hps]; exact samePars hu hP h1
  · obtain ⟨s, t, i, h1, h2⟩ := kt hk
    obtain ⟨g1, g2, _⟩ := R.ctor s t i k h1 h2
    rw [g1]; exact samePars hu hP g2
  · obtain ⟨hps, Q, h1, h2, h3⟩ := R.type s t ht
    obtain ⟨E, h4⟩ := cut h1
    refine ⟨E, Q, hp ▸ h4, h2, ?_⟩
    obtain ⟨A, ix, Cs, e1, e2, e3⟩ := sG s (List.getElem?_eq_some_iff.mp ht).1
    have eix := ixOf_skel (ps := ps) (us := us) (qs := qs) e2 l2
    rw [eix]
    rcases h3 with h3 | ⟨A', ix', l, g1, g2, g3, g4, g5, g6, _⟩
    · refine .inl ⟨((ix.map Prod.fst).foldr .pi (.sort .zero)), S.level, ?_⟩
      rw [hT.own s Q ix h3 e2, newVars_length]; exact cut_pis _ _
    · cases e1.symm.trans g1
      cases e2.symm.trans g2
      have hA := hG.types A (List.mem_of_getElem? e1)
      have ev : (S.skel ps us qs).pars.reverse = cxtVars ps us (2 * ·) (S.params.map Prod.fst) := by rw [pars_skel, newVars_nil_reverse]
      have eo : Q.opens ps us ([]) (cxtVars ps us (2 * ·) (S.params.map Prod.fst)) 0 = _ := Tree.opens_vars_eq g3 (by simpa using g4)
      refine .inr ⟨l.subst ps us, _, own_skel (S := S) (ps := ps) (ls := us) (qs := qs) ▸ Cxt.own_get e1, ?_, ?_, ?_⟩
      · rw [paramCxt_trees, hT.own s A ix e1 e2]
        exact opens_vars double_inj (hix e2) rfl
      · rw [ev, hps, lvls_skel, ← hu, eo]; exact g5.inVars hP g3
      · rw [ev, hps, lvls_skel, ← hu, eo, paramCxt_trees]; exact g6.inVars hP g3 hA.atoms

end DSkel

end Soulgem
