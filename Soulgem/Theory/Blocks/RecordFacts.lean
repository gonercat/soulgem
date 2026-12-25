module

public import Soulgem.Theory.Blocks.PlacedRecord
public import Soulgem.Theory.Typing.Close
public import Soulgem.Checker.Blocks.RecPos

/-! What a proved program has to show about a record so that it is checked. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

namespace Tree

def npis : Tree → Nat
  | pi _ b => b.npis + 1
  | _ => 0

def EndsAtom : Tree → Prop
  | pi _ b => b.EndsAtom
  | t => ∃ k A, t.head = .atom k A

variable {Ss ps qs : List Name} {us : List RawLevel} {np : Nat}

theorem EndsAtom.of_head {t : Tree} {k A} (h : t.head = .atom k A) : t.EndsAtom := by
  cases t <;> first | exact ⟨k, A, h⟩ | cases h

theorem pis_apps : ∀ {as : List Tree} {f : Tree}, f.npis = 0 → (f.apps as).npis = 0
  | [], _, h => h
  | a :: as, f, _ => pis_apps (as := as) (f := .app f a) rfl

theorem pis_foldr (As : List Tree) (R : Tree) : (As.foldr .pi R).npis = As.length + R.npis := by
  induction As with
  | nil => simp
  | cons A As ih => simp only [List.foldr_cons, npis, ih, List.length_cons]; omega

theorem pis_cut {k : Nat} {t f r : Tree} (h : t.cut k = some (f, r)) : t.npis = k + r.npis := by
  obtain ⟨ds, rfl, rfl, -⟩ := cut_foldr h
  exact pis_foldr ds r

theorem pis_instL (t : Tree) : (t.instL qs us).npis = t.npis := by
  induction t with
  | pi A b _ ih => exact congrArg (· + 1) ih
  | _ => rfl

theorem _root_.Soulgem.Spelt.npis {t u : Tree} (h : Spelt t u) : t.npis = u.npis := by
  induction h with
  | pi _ _ _ ih => exact congrArg (· + 1) ih
  | _ => rfl

theorem ownApp_pis (S : Name) (d : Nat) : (ownApp S ps np d).npis = 0 := pis_apps rfl

theorem pis_own (t : Tree) : ∀ d, (t.own Ss ps np d).npis = t.npis := by
  have root {t : Tree} {d : Nat} (h : t.npis = (t.ownStep Ss ps np d).npis) : (t.own Ss ps np d).npis = t.npis := by
    rcases own_cases (Ss := Ss) (ps := ps) (np := np) t d with ⟨_, _, h1, h2⟩ | h1
    · rw [h2]; exact ((congrArg npis h1).trans (ownApp_pis _ d)).symm
    · rw [h1, h]
  induction t with
  | pi A b _ ih => exact fun d => root (congrArg (· + 1) (ih (d + 1)).symm)
  | _ => exact fun d => root rfl

theorem own_ownApp {T : Name} (h : T ∈ Ss) (d : Nat) : ∃ i, (ownApp T ps np d).own Ss ps np d = .atom i (.sort .zero) := by
  cases h1 : (List.range Ss.length).find? fun i => decide (ownApp T ps np d = ownApp (Ss.getD i .anonymous) ps np d) with
  | some i => exact ⟨i, by unfold own; rw [h1]⟩
  | none =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact absurd (by simp [hi]) (List.find?_eq_none.mp h1 i (List.mem_range.mpr hi))

theorem own_head {T : Name} (h : T ∈ Ss) (d : Nat) (as : List Tree) : ∃ k A, (((ownApp T ps np d).apps as).own Ss ps np d).head = .atom k A := by
  induction as using List.reverseRecOn with
  | nil => obtain ⟨i, h1⟩ := own_ownApp (ps := ps) (np := np) h d; exact ⟨i, _, by rw [show (ownApp T ps np d).apps [] = ownApp T ps np d from rfl, h1]; rfl⟩
  | append_singleton as a ih =>
    have e : (ownApp T ps np d).apps (as ++ [a]) = .app ((ownApp T ps np d).apps as) a := by simp [apps]
    rw [e]
    rcases own_cases (Ss := Ss) (ps := ps) (np := np) (.app ((ownApp T ps np d).apps as) a) d with ⟨_, _, _, h1⟩ | h1
    · exact ⟨_, _, by rw [h1]; rfl⟩
    · rw [h1]; exact ih

theorem own_endsAtom {T : Name} (h : T ∈ Ss) {as : List Tree} : ∀ {k d : Nat} {t f : Tree}, t.cut k = some (f, (ownApp T ps np (d + k)).apps as) →
    (t.own Ss ps np d).EndsAtom
  | 0, d, t, f, hc => by
    simp only [cut, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    obtain ⟨_, _, h1⟩ := own_head (ps := ps) (np := np) h d as
    exact .of_head h1
  | k + 1, d, .pi A b, f, hc => by
    obtain ⟨x, h2, h3⟩ := Option.map_eq_some_iff.mp hc
    have h4 := congrArg Prod.snd h3
    rcases own_cases (Ss := Ss) (ps := ps) (np := np) (.pi A b) d with ⟨_, _, _, h1⟩ | h1
    · rw [h1]; exact ⟨_, _, rfl⟩
    · rw [h1]
      refine own_endsAtom (k := k) (d := d + 1) (f := x.1) (as := as) h (h2.trans (congrArg some (Prod.ext rfl (h4.trans ?_))))
      rw [Nat.add_right_comm d 1 k, Nat.add_assoc]

theorem pis_put {n : Nat} {W' : Nat → Tree} (hW : ∀ i < n, ∃ j, W' i = .bvar j) : ∀ {G : Tree} {d : Nat}, G.atoms = ∅ →
    (G.put (ownAtom n) d).EndsAtom → ((G.instL qs us).put W' d).npis = (G.put (ownAtom n) d).npis
  | .pi A b, d, ha, h => congrArg (· + 1) (pis_put hW (G := b) (d := d + 1) (Set.union_empty_iff.mp ha).2 h)
  | .bvar i, d, _, h => by
    simp only [instL, put] at h ⊢
    by_cases hi : i < d
    · simp [hi, npis]
    · rw [ite_eq_right hi] at h
      rw [ite_eq_right hi, ite_eq_right hi]
      by_cases hj : i - d < n
      · obtain ⟨j, e⟩ := hW _ hj
        rw [e]; simp only [ownAtom, ite_eq_left hj, lift, Nat.not_lt_zero, ite_false, npis]
      · simp [ownAtom, hj, lift, EndsAtom, head] at h
  | .atom k A, _, ha, _ => absurd ha (Set.Nonempty.ne_empty ⟨_, .inl rfl⟩)
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .lit _, _, _, _ => rfl
  | .app _ _, _, _, _ => rfl
  | .lam _ _, _, _, _ => rfl
  | .letE _ _ _, _, _, _ => rfl
  | .proj _ _ _, _, _, _ => rfl

end Tree

theorem DForm.Clean.readsIn {D : Set Name} {P : Nat → Prop} : ∀ {ψ : DForm} {Δ : Cxt} {e : Nat}, ψ.Clean Φ D Δ →
    (∀ i ρ, Δ.role i = some ρ → ρ.Fixed → i < e ∨ P (i - e)) → ψ.ReadsIn P e
  | .const, _, _, _, _ => trivial
  | .pi A φ, Δ, e, ⟨h1, h2, h3⟩, h => ⟨h1.atoms, fun i hi => have ⟨ρ, a, b⟩ := h2 i hi; h i ρ a b, h3.readsIn fun i ρ a b => by
      cases i with
      | zero => exact .inl (Nat.succ_pos e)
      | succ i =>
        have : Δ.role i = some ρ := by simpa [Cxt.role] using a
        rcases h i ρ this b with h | h
        · exact .inl (Nat.succ_lt_succ h)
        · exact .inr (by rwa [Nat.add_sub_add_right])⟩
  | .recur _ _, _, _, h1, h => fun t ht => ⟨(h1 t ht).1.atoms, fun i hi => have ⟨ρ, a, b⟩ := (h1 t ht).2 i hi; h i ρ a b⟩

theorem DForm.Arity.classIn {ar : Nat × Nat → Option Nat} {U : Nat × Nat → Prop} (h : ∀ k n, ar k = some n → U k) : ∀ {ψ : DForm}, ψ.Arity ar → ψ.ClassIn U
  | .const, _ => trivial
  | .pi _ φ, h1 => DForm.Arity.classIn h (ψ := φ) h1
  | .recur _ _, h1 => h _ _ h1

theorem DSkel.formReads (S : DSkel) {Ts Fs : Cxt} {T f i : Nat} {ρ : RRole} (hT : Ts.length = T) (hF : Fs.length = f) (hr : ∀ x ∈ Ts, ∃ k, x.2 = .type k)
    (h : Cxt.role (S.paramCxt ++ Ts ++ Fs) i = some ρ) (hρ : ρ.Fixed) : FormReads S T f i := by
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  have h2 : i < S.np + T + f := by
    have := (List.getElem?_eq_some_iff.mp h1).1
    simp [DSkel.paramCxt, hT, hF] at this; dsimp only [DSkel.np]; omega
  by_cases h3 : i < f
  · exact .inl h3
  refine .inr ⟨?_, by omega⟩
  by_contra h4
  rw [List.reverse_append, List.getElem?_append_right (by simp; omega), List.reverse_append, List.getElem?_append_left (by simp; omega)] at h1
  obtain ⟨k, hk⟩ := hr x (List.mem_reverse.mp (List.mem_of_getElem? h1))
  rw [hk] at hρ
  exact hρ

theorem Cxt.types_role {g : Nat} {own : List Tree} : ∀ x ∈ Cxt.types g own, ∃ k, x.2 = .type k := fun x hx => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, rfl⟩

structure DSkel.Facts (S : DSkel) (Φ : Table) (D : Set Name) (c : Name) (b : RawBlock) : Prop where
  groups : S.Groups Φ D b.params (selfLevels b.params)
  typing : S.Typing Φ D b.params (selfLevels b.params)
  record : S.Record Φ c b.params (selfLevels b.params) b
  names : b.params.Nodup
  recs : RecordsOK S Φ b → FormsOK S Φ b → RecsOK S Φ b (Annot Φ) ∧ b.LevelsOK
  forms : ∀ φs ∈ S.forms :: S.insts.map (·.forms), ∀ Φs ∈ φs, ∀ φ ∈ Φs, ∀ ψ ∈ φ, (ψ = .const ∨ ψ.Rec) ∧ ψ.LevelsIn b.params
  nindices : ∀ (s : Nat) t ix, b.types[s]? = some t → S.indices[s]? = some ix → t.nindices = ix.length
  nfields : ∀ (s : Nat) t (i : Nat) k C, b.types[s]? = some t → (b.ctorsOf t.name)[i]? = some k → DGroup.ctor ⟨S.own, S.ctors⟩ s i = some C →
    k.nfields = C.fields.length
  nested : b.types.length + b.nnested = (S.classes Φ b).length
  flags : ∀ (s : Nat) t T, b.types[s]? = some t → (S.open_ (b := b)).types[s]? = some T → FlagsSyn (S.open_ (b := b)) Φ b s t
    ((S.open_ (b := b)).level.eval (levelAt b.params : Name → Level b.params.length) = .zero ∧ ∃ C, T.ctors = [C] ∧ C.fields = [])
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  ownLevels : ∀ A ∈ S.own, A.levelsIn b.params
  instLevels : ∀ J ∈ S.insts, (∀ t ∈ J.params, t.levelsIn b.params) ∧ ∀ l ∈ J.levels, l.levelsIn b.params
  closed : ∀ m ∈ b.members, m.type.atoms = ∅
  eqName : Φ.home `Eq = c → c = `Eq ∨ b.types.length ≠ 1

theorem Skel.rights_good {S : Skel} {D : Set Name} {b : RawBlock} (hG : S.Good Φ D) {ζ : Sigs} {E : Env ζ} {pl : Place}
    (hE : Builds (theBlocks Φ) E pl) (hD : ∀ c ∈ D, (pl c).isSome) : ∃ x, S.Reads Φ E pl x ∧ InductiveWF E x.2 ∧ x.1.RightsOK b := by
  let proj (s : Fin S.types.length) : Bool := match (b.types[s.val]?.map fun t => t.flags : Option Flags) with
    | some (.v320 _ _ p _ _) => p
    | _ => decide (S.types[s].ctors.length = 1 ∧ S.types[s].indices.length = 0)
  obtain ⟨κ, I, h1, h2⟩ := hG.good proj (b.isLarge.getD true) hE hD
  refine ⟨⟨_, I⟩, h1, h2, rfl, fun s t ht => ?_⟩
  have h4 : (S.sig proj (b.isLarge.getD true) κ).proj s = match some t.flags with
    | some (.v320 _ _ p _ _) => p
    | _ => decide (S.types[s].ctors.length = 1 ∧ S.types[s].indices.length = 0) := by
    show proj s = _
    simp only [proj, ht, Option.map_some]
  split
  · next e => rw [e] at h4; rw [h4]; exact decide_eq_true_iff
  · next e => rw [e] at h4; exact h4

namespace DSkel.Facts

variable {S : DSkel} {D : Set Name} {c : Name} {b : RawBlock} (F : S.Facts Φ D c b)
include F

theorem matches_ (hL : b.LevelsOK) : (S.open_ (b := b)).Matches Φ c b :=
  F.record.matches F.groups F.typing rfl F.names rfl hL F.closed F.eqName fun g hg φs hs φ hφ => (F.forms _ (.head _) g hg φs hs φ hφ).1

theorem np_eq : b.nparams = S.np := F.record.nparams

theorem own_low {A : Tree} (h : A ∈ S.own) : A.atoms = ∅ ∧ ∀ i, A.reads i → i < S.np := by
  have := F.groups.types A h
  exact ⟨this.atoms, fun i hi => by simpa [DSkel.paramCxt] using this.reads i hi⟩

theorem type_low {s : Nat} {t : IndType} (ht : b.types[s]? = some t) :
    (b.rest t.type).atoms = ∅ ∧ ∀ i, (b.rest t.type).reads i → i < S.np := by
  obtain ⟨-, R, h1, -, h2⟩ := F.record.type s t ht
  rw [h1.rest (by rw [F.record.nparams, List.length_map])]
  rcases h2 with h2 | ⟨_, _, _, _, _, h3, h4, _⟩
  · exact F.own_low (List.mem_of_getElem? h2)
  · exact ⟨h3, h4⟩

theorem lengths {s : Nat} {t : IndType} (ht : b.types[s]? = some t) : s < S.own.length ∧ s < S.indices.length ∧ s < S.ctors.length := by
  have h1 := (List.getElem?_eq_some_iff.mp ht).1
  have h2 := F.record.ntypes
  have ⟨h3, h4⟩ := F.typing.lengths
  omega

theorem inst {g : Nat} {J : DInst} (h : S.insts[g]? = some J) : ∃ b', Φ.decl J.head = some (.block b') ∧ recordOf Φ b J.head = b' ∧ S.record Φ b (g + 1) = b' ∧
    b'.nparams = J.params.length ∧ b'.types.length = J.group.own.length := by
  obtain ⟨b', h1, h2, h3, -⟩ := (F.groups.insts g J h).2.1.block
  have h4 : recordOf Φ b J.head = b' := by simp [recordOf, h1]
  exact ⟨b', h1, h4, by simp [DSkel.record, h, h4], h2, h3⟩

theorem mem_classes {k : Nat × Nat} {n : Nat} (h : S.arity Φ k = some n) : k ∈ S.classes Φ b := by
  obtain ⟨_ | g, s⟩ := k
  · obtain ⟨ix, h1, -⟩ := Option.map_eq_some_iff.mp h
    have h2 := (List.getElem?_eq_some_iff.mp h1).1
    have ⟨h3, h4⟩ := F.typing.lengths
    exact DSkel.mem_classes.mpr ⟨Nat.zero_le _, show s < b.types.length by have := F.record.ntypes; omega⟩
  · obtain ⟨J, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h3, -, h4, -⟩ := F.inst h1
    rw [h3] at h2
    obtain ⟨t, h5, -⟩ := Option.map_eq_some_iff.mp h2
    exact DSkel.mem_classes.mpr ⟨(List.getElem?_eq_some_iff.mp h1).1, by rw [h4]; exact (List.getElem?_eq_some_iff.mp h5).1⟩

theorem head (hL : b.LevelsOK) : HeadOK S Φ b where
  names := F.names
  params := by
    obtain ⟨t, R, h, -, h1⟩ := F.record.first
    have hc := Tree.foldr_cut (S.params.map Prod.fst) R
    rw [← h1, List.length_map] at hc
    refine ⟨t, _, h, hc, fun i hi => ?_⟩
    rw [h1] at hi
    rcases Tree.reads_foldr hi with ⟨k, A, h2, h3⟩ | h2
    · have := (F.groups.params k A h2).reads _ h3
      simp only [List.length_take] at this; omega
    · have h3 := (F.type_low h).2
      rw [RawBlock.rest, F.np_eq, hc] at h3
      have := h3 _ h2
      simp only [List.length_map, DSkel.np] at this; omega
  blocks J hJ := by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hJ
    obtain ⟨b', h, -⟩ := F.inst (List.getElem?_eq_getElem hg)
    exact ⟨b', h⟩
  instLevels := F.instLevels
  ownLevels := F.ownLevels
  levels := hL
  closed := F.closed
  nested := F.nested
  isRec := F.isRec
  indices s t ht := by
    have h := List.getElem?_eq_getElem (F.lengths ht).2.1
    exact ⟨_, h, F.nindices s t _ ht h⟩
  ctors := by
    refine ⟨F.typing.lengths.1.symm.trans F.record.ntypes.symm, fun s t Cs ht hC => ?_⟩
    obtain ⟨Cs', h1, h2⟩ := F.record.nctors s t ht
    cases hC.symm.trans h1
    exact h2
  induct := F.record.owner
  flags := F.flags

theorem own_record : RecordOK b := by
  refine ⟨fun t ht => ?_, fun t ht q hq => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ht
    rw [F.np_eq]
    exact F.type_low (List.getElem?_eq_getElem hs)
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have ht' := List.getElem?_eq_getElem hs
  have hq' := List.getElem?_eq_getElem hi
  obtain ⟨hp, -, C, hC, G0, h1, h2⟩ := F.record.ctor s _ i _ ht' hq'
  have hn := F.nfields s _ i _ C ht' hq' hC
  have hso := (F.lengths ht').1
  have hix := List.getElem?_eq_getElem (F.lengths ht').2.1
  have hnt := F.record.ntypes
  have hG := Tree.put_of_own (Ss := b.types.map (·.name)) (d := 0) G0 h1 (by rw [Nat.add_zero, h2, List.length_map]; rfl)
  obtain ⟨depth, H⟩ := F.groups.own
  obtain ⟨φ, -, hφ, -, hg, htar⟩ := (H.fine F.groups.pars F.groups.types).ctor s i C hC
  have hL : (S.paramCxt ++ Cxt.types 0 S.own ++ Cxt.fields C φ C.fields.length).length = S.np + b.types.length + C.fields.length := by
    simp [DSkel.paramCxt, Cxt.types, DCtor.fields_length hφ, hnt, DSkel.np, Nat.add_assoc]
  have low {j : Nat} (h : (C.fields.foldr Tree.pi ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets)).reads j) : j < S.np + b.types.length := by
    rcases Tree.reads_foldr h with ⟨k, A, h3, h4⟩ | h3
    · have hk := (List.getElem?_eq_some_iff.mp h3).1
      have h5 := (DCtor.fields_get hk h3 (List.getElem?_eq_getElem (hφ.symm ▸ hk)))
      have h6 := hg (S.np + b.types.length + k) _ ((List.getElem?_append_right (by simp [DSkel.paramCxt, Cxt.types, hnt])).trans (by
        rw [show S.np + b.types.length + k - (S.paramCxt ++ Cxt.types 0 S.own).length = k by simp [DSkel.paramCxt, Cxt.types, hnt]]
        exact h5))
      have := h6.reads _ h4
      simp only [List.length_take] at this; omega
    · rcases Tree.reads_apps _ _ h3 with h3 | ⟨a, ha, h3⟩
      · have : _ = j + C.fields.length := h3
        omega
      · have := (htar a ha).reads _ h3
        rw [hL] at this; omega
  refine ⟨h1, fun j hj => ?_, congrArg List.length hp, hp ▸ F.names, ?_⟩
  · rw [hG] at hj
    rcases Tree.put_reads hj with ⟨h3, -⟩ | ⟨-, j', h3, h4⟩
    · omega
    · have h5 := low h3
      unfold ownPut at h4
      split at h4
      · rcases Tree.reads_apps _ _ h4 with h4 | ⟨a, ha, h4⟩
        · exact h4.elim
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          have : _ = j - 0 := h4
          have := List.mem_range.mp hx
          omega
      · next h6 =>
        have : _ = j - 0 := h4
        rw [List.length_map] at h6 this
        have := F.np_eq
        omega
  · have hc := Tree.foldr_cut C.fields ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets)
    have hc' := Tree.cut_put (ownPut (b.types.map (·.name)) ((b.ctorsOf b.types[s].name)[i]).params b.nparams) (d := 0) hc
    refine ⟨(C.fields.foldr Tree.pi (.sort .zero)).put (ownPut (b.types.map (·.name)) ((b.ctorsOf b.types[s].name)[i]).params b.nparams) 0, C.targets.map (·.put (ownPut (b.types.map (·.name)) ((b.ctorsOf b.types[s].name)[i]).params b.nparams) (0 + C.fields.length)), ?_, ?_⟩
    · rw [List.length_map, (F.typing.targets s i C _ hC hix).1, F.nindices s _ _ ht' hix]
    · rw [hG, hn, hc', Tree.put_apps]
      have e : (Tree.bvar (C.fields.length + (S.own.length - 1 - s))).put (ownPut (b.types.map (·.name)) ((b.ctorsOf b.types[s].name)[i]).params b.nparams)
          (0 + C.fields.length) = Tree.ownApp b.types[s].name ((b.ctorsOf b.types[s].name)[i]).params b.nparams (b.nparams + C.fields.length) := by
        rw [Tree.put, ite_eq_right (by omega), Nat.zero_add, Nat.add_sub_cancel_left, ownPut, List.length_map, ite_eq_left (by omega), Tree.ownApp_lift]
        congr 1
        rw [show b.types.length - 1 - (S.own.length - 1 - s) = s by omega]
        simp [hs]
      rw [e, Tree.ownApp_eq]
      simp [Tree.apps]

section
variable {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds (theBlocks Φ) E pl) (hp : ∀ J ∈ S.insts, (pl J.head).isSome)
include hE hp

theorem records : RecordsOK S Φ b where
  own := F.record.ntypes.symm
  params J hJ t ht := by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hJ
    have := (F.groups.insts g _ (List.getElem?_eq_getElem hg)).2.1.has t ht
    exact ⟨this.atoms, fun i hi => by simpa [DSkel.base, DSkel.paramCxt, Cxt.types] using this.reads i hi⟩
  record g := by
    cases g with
    | zero => exact F.own_record
    | succ g =>
      cases h : S.insts[g]? with
      | none => simp only [DSkel.record, h]; exact F.own_record
      | some J =>
        obtain ⟨b', h1, -, h2, -⟩ := F.inst h
        rw [h2]
        exact hE.recordOK h1 (hp J (List.mem_of_getElem? h))
  nparams := F.np_eq
  ownReads A hA := F.own_low hA
  indices k hk t ht := by
    obtain ⟨g, s⟩ := k
    obtain ⟨h1, h2⟩ := DSkel.mem_classes.mp hk
    cases g with
    | zero =>
      have ht : b.types[s]? = some t := ht
      have hA := List.getElem?_eq_getElem (F.lengths ht).1
      have hi := List.getElem?_eq_getElem (F.lengths ht).2.1
      have h3 := F.typing.own s _ _ hA hi
      refine ⟨(((S.indices[s]'(F.lengths ht).2.1).map Prod.fst).foldr .pi (.sort .zero), .sort S.level), ?_⟩
      rw [DSkel.typeRest, ite_eq_left rfl, List.getD_eq_getElem?_getD, hA, Option.getD_some, h3, F.nindices s t _ ht hi, ← List.length_map (f := Prod.fst)]
      exact Tree.foldr_cut _ _
    | succ g =>
      have hg := List.getElem?_eq_getElem h1
      obtain ⟨b', h3, -, h4, -⟩ := F.inst hg
      obtain ⟨b'', h5, -, -, h6, -⟩ := (F.groups.insts g _ hg).2.1.block
      cases h3.symm.trans h5
      dsimp only at ht
      rw [h4] at ht
      obtain ⟨r, l, h7⟩ := h6 t (List.mem_of_getElem? ht)
      obtain ⟨x, h8, h9⟩ := Option.bind_eq_some_iff.mp h7
      refine ⟨(r, .sort l), ?_⟩
      rw [DSkel.typeRest, ite_eq_right (Nat.succ_ne_zero g), h4, RawBlock.rest, h8]
      exact h9
  inst g J h := by
    obtain ⟨b', h1, h2, -, h3, -⟩ := F.inst h
    rw [h2]
    exact ⟨h3.symm, ((F.groups.insts g J h).2.2.2 b' h1).1.symm⟩

end

theorem forms_end {Ts : Cxt} {g gg T : Nat} {o : DGroup} {φs : List (List (List DForm))} (hφs : φs ∈ S.forms :: S.insts.map (·.forms))
    (h : Fine Φ D (S.paramCxt ++ Ts) gg o φs) (hr : ∀ x ∈ Ts, ∃ k, x.2 = .type k) (hT : Ts.length + o.own.length = T) (hN : S.ntypes Φ b g = T)
    {s c : Nat} {C : DCtor} (hC : o.ctor s c = some C) (hf : S.formsAt (g, s) c = (_root_.Soulgem.formsAt φs s c).getD ([])) :
    (S.formsAt (g, s) c).length = C.fields.length ∧ ∀ (f : Nat) φ, (S.formsAt (g, s) c)[f]? = some φ → (φ = .const ∨ φ.Rec) ∧
      φ.ReadsIn (FormReads S (S.ntypes Φ b g) f) 0 ∧ φ.LevelsIn b.params ∧ φ.ClassIn (· ∈ S.classes Φ b) := by
  obtain ⟨φ, h1, h2, h3, -⟩ := h.ctor s c C hC
  rw [hf, h1, Option.getD_some]
  refine ⟨h2, fun f ψ hψ => ?_⟩
  obtain ⟨φ1, h4, h5⟩ := Option.bind_eq_some_iff.mp h1
  have h6 := F.forms φs hφs φ1 (List.mem_of_getElem? h4) φ (List.mem_of_getElem? h5) ψ (List.mem_of_getElem? hψ)
  have h7 := F.groups.arity φs hφs φ1 (List.mem_of_getElem? h4) φ (List.mem_of_getElem? h5) ψ (List.mem_of_getElem? hψ)
  have hlt := (List.getElem?_eq_some_iff.mp hψ).1
  refine ⟨h6.1, (h3 f ψ hψ).readsIn fun i ρ a b => .inr ?_, h6.2, h7.classIn fun k n => F.mem_classes⟩
  refine S.formReads (Ts := Ts ++ Cxt.types gg o.own) (Fs := Cxt.fields C φ f) (by simp [Cxt.types, hN, hT]) (by rw [DCtor.fields_length h2]; omega)
    (fun x hx => ?_) (by simpa using a) b
  rcases List.mem_append.mp hx with hx | hx
  · exact hr x hx
  · exact Cxt.types_role x hx

section
variable {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds (theBlocks Φ) E pl) (hp : ∀ J ∈ S.insts, (pl J.head).isSome)
include hE hp

theorem formsOK : FormsOK S Φ b where
  own g J h := by
    obtain ⟨b', -, h2, -, -, h3⟩ := F.inst h
    rw [h2, h3]
  ctor k hk c q hq := by
    obtain ⟨g, s⟩ := k
    obtain ⟨h1, h2⟩ := DSkel.mem_classes.mp hk
    cases g with
    | zero =>
      have h2 : s < b.types.length := h2
      have ht := List.getElem?_eq_getElem h2
      have hq : (b.ctorsOf b.types[s].name)[c]? = some q := by
        simpa [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht] using hq
      obtain ⟨-, -, C, hC, -⟩ := F.record.ctor s _ c q ht hq
      obtain ⟨depth, H⟩ := F.groups.own
      have := F.forms_end (g := 0) (Ts := ([])) (T := b.types.length) (φs := S.forms) (.head _)
        (by rw [List.append_nil]; exact H.fine F.groups.pars F.groups.types) (by simp) (by simp [F.record.ntypes]) (by simp [DSkel.ntypes, DSkel.record]) hC rfl
      have hn := F.nfields s _ c q C ht hq hC
      exact ⟨C, hC, hn.symm, hn ▸ this.1, this.2⟩
    | succ g =>
      have hg := List.getElem?_eq_getElem h1
      obtain ⟨b', h3, h3', h4, h4', h4''⟩ := F.inst hg
      obtain ⟨hJD, P, ⟨depth, H⟩, -⟩ := F.groups.insts g _ hg
      obtain ⟨b'', h5, -, -, -, -, h6⟩ := P.block
      cases h3.symm.trans h5
      rw [h4] at h2
      have ht := List.getElem?_eq_getElem h2
      have hq : (b'.ctorsOf b'.types[s].name)[c]? = some q := by
        simpa [DSkel.ctorsAt, DSkel.typeAt, h4, ht] using hq
      obtain ⟨G, C, ⟨g1, g2, g3⟩, hC, -, h8⟩ := h6 s _ c q ht hq
      have this := F.forms_end (g := g + 1) (Ts := Cxt.types 0 S.own) (T := S.own.length + (S.insts[g]).group.own.length) (φs := (S.insts[g]).forms)
        (.tail _ (List.mem_map_of_mem (List.getElem_mem h1))) (H.fine (F.groups.pars.types F.groups.types) fun A hA => (P.fixed A hA).1) Cxt.types_role
        (by simp [Cxt.types]) (by simp [DSkel.ntypes, h4, h4'', F.record.ntypes]; omega) hC (by simp [DSkel.formsAt, _root_.Soulgem.formsAt, hg])
      have R := (hE.recordOK h3 (hp _ (List.getElem_mem h1))).ctor _ (List.getElem_mem h2) q (List.mem_of_getElem? hq)
      obtain ⟨-, -, -, -, f, as, -, h9⟩ := R
      have hn : C.fields.length = q.nfields := by
        have e : (Tree.const b'.types[s].name (q.params.map .param)).apps (varsAt (b'.nparams + q.nfields) 0 b'.nparams ++ as) =
            (Tree.ownApp b'.types[s].name q.params b'.nparams (b'.nparams + q.nfields)).apps as := by rw [Tree.ownApp_eq]; simp [Tree.apps]
        rw [e] at h9
        have g4 := Tree.own_endsAtom (Ss := b'.types.map (·.name)) (List.mem_map_of_mem (List.getElem_mem h2)) h9
        have g5 := Tree.pis_own (Ss := b'.types.map (·.name)) (ps := q.params) (np := b'.nparams) (b'.rest q.type) b'.nparams
        rw [Tree.pis_cut h9, Tree.pis_apps (Tree.ownApp_pis _ _)] at g5
        have g3 : (b'.rest q.type).own (b'.types.map (·.name)) q.params b'.nparams b'.nparams = G.put (ownAtom (S.insts[g]).group.own.length) 0 := by
          rw [← h4'']; exact g3
        rw [g3] at g4 g5
        have g6 := h8.npis
        rw [Tree.pis_instL, Tree.pis_foldr, Tree.pis_apps rfl] at g6
        refine Eq.trans g6.symm (Eq.trans (Tree.pis_put (fun i hi => ?_) g1 g4) g5)
        obtain ⟨x, hx⟩ : ∃ x, ((List.range (S.insts[g]).group.own.length).map fun j => Tree.bvar ((S.insts[g]).group.own.length - 1 - j)).reverse[i]? = some x :=
          ⟨_, List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, rfl⟩⟩
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hx))
        refine ⟨(S.insts[g]).group.own.length - 1 - j, ?_⟩
        rw [argsAt, List.reverse_append, List.getElem?_append_left (by simpa using hi), hx]
        rfl
      exact ⟨C, by simp only [DSkel.ctorIn, hg, Option.bind_some]; exact hC, hn, hn ▸ this.1, this.2⟩

end

theorem checked (hd : Φ.decl c = some (.block b)) (hD : ∀ a ∈ D, ∀ {ζ : Sigs} (E : Env ζ) (pl : Place), Builds (theBlocks Φ) E pl → (∀ x ∈ ext Φ c none, (pl x).isSome) → (pl a).isSome)
    (unnested : ∀ {ζ : Sigs} (E : Env ζ) (pl : Place) (x : Σ ι, Inductive ζ ι), Builds (theBlocks Φ) E pl → pl c = none →
      (∀ a ∈ ext Φ c none, (pl a).isSome) → (S.open_ (b := b)).Reads Φ E pl x → InductiveWF E x.2 → Exact Φ E pl b x.2 →
      Unnested (Metalean.typing E) E (readAt Φ E pl b.params noVal) b (Φ.recordAt pl) x.2) : Checked (theBlocks Φ) c none :=
  fun {_} E pl hE hc hp => by
    have hi : ∀ J ∈ S.insts, (pl J.head).isSome := fun J hJ => by
      obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hJ
      exact hD _ (F.groups.insts g J hg).1 E pl hE hp
    have hr := F.records hE hi
    have hf := F.formsOK hE hi
    obtain ⟨hR, hL⟩ := F.recs hr hf
    exact (F.matches_ hL).checked hd (fun _ _ hE hp => Skel.rights_good (DSkel.good F.groups F.typing) hE fun a ha => hD a ha _ _ hE hp)
      (fun E pl _ hE hc hp ⟨_, _, h⟩ hI hr' hx hPt hPk => (S.atSyn (S.sizes h hE (F.head hL) hr hf) (F.head hL) hr hf hR).readsAt hd hE hc h hI hr' hx hPt hPk
        fun lv => Annot.annots hE hc hd lv) unnested E pl hE hc hp

end DSkel.Facts

end Soulgem
