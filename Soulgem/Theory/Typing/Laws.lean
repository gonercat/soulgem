module

public import Soulgem.Theory.Typing.Facts
public import Metalean.SubjectReduction
public import Metalean.Coherence

/-! Laws of the facts for the concrete translation. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {ℓ n : Nat}

namespace Tree

theorem consts_instL (Φ : Table) (ps ls) (t : Tree) (h : t.atoms = ∅) :
    (t.instL ps ls).consts Φ = t.consts Φ := by
  induction t <;> simp_all [instL, consts, atoms]

theorem atoms_instL (ps ls) (t : Tree) (h : t.atoms = ∅) : (t.instL ps ls).atoms = ∅ := by
  induction t <;> simp_all [instL, atoms]

theorem consts_sub_instAt (Φ : Table) (a t : Tree) (k : Nat) :
    t.consts Φ ⊆ (instAt a k t).consts Φ := by
  induction t generalizing k with
  | bvar => simp [consts]
  | atom | sort | const | lit => exact subset_rfl
  | app f x hf hx => exact Set.union_subset_union (hf k) (hx k)
  | lam A b hA hb | pi A b hA hb => exact Set.union_subset_union (hA k) (hb _)
  | letE A v b hA hv hb =>
    exact Set.union_subset_union (Set.union_subset_union (hA k) (hv k)) (hb _)
  | proj S i e he => exact Set.union_subset_union subset_rfl (he k)

theorem atoms_sub_instAt (a t : Tree) (k : Nat) : t.atoms ⊆ (instAt a k t).atoms := by
  induction t generalizing k with
  | bvar => simp [atoms]
  | atom | sort | const | lit => exact subset_rfl
  | app f x hf hx => exact Set.union_subset_union (hf k) (hx k)
  | lam A b hA hb | pi A b hA hb => exact Set.union_subset_union (hA k) (hb _)
  | letE A v b hA hv hb =>
    exact Set.union_subset_union (Set.union_subset_union (hA k) (hv k)) (hb _)
  | proj S i e he => exact he k

theorem atoms_trans {t : Tree} {x : Nat × Tree} (h : x ∈ t.atoms) : x.2.atoms ⊆ t.atoms := by
  induction t with
  | atom k A ih =>
    rcases h with rfl | h
    · exact Set.subset_union_right
    · exact (ih h).trans Set.subset_union_right
  | bvar | sort | const | lit => cases h
  | app f a hf ha =>
    rcases h with h | h
    · exact (hf h).trans Set.subset_union_left
    · exact (ha h).trans Set.subset_union_right
  | lam A b hA hb | pi A b hA hb =>
    rcases h with h | h
    · exact (hA h).trans Set.subset_union_left
    · exact (hb h).trans Set.subset_union_right
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · exact (hA h).trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact (hv h).trans (Set.subset_union_right.trans Set.subset_union_left)
    · exact (hb h).trans Set.subset_union_right
  | proj S i e he => exact he h

theorem sizeOf_atom {t : Tree} {x : Nat × Tree} (h : x ∈ t.atoms) : sizeOf x.2 < sizeOf t := by
  induction t with
  | atom k A ih =>
    rcases h with rfl | h
    · simp; omega
    · have := ih h; simp; omega
  | bvar | sort | const | lit => cases h
  | app f a hf ha =>
    rcases h with h | h
    · have := hf h; simp; omega
    · have := ha h; simp; omega
  | lam A b hA hb | pi A b hA hb =>
    rcases h with h | h
    · have := hA h; simp; omega
    · have := hb h; simp; omega
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · have := hA h; simp; omega
    · have := hv h; simp; omega
    · have := hb h; simp; omega
  | proj S i e he => have := he h; simp; omega

theorem not_mem_own (k : Nat) (A : Tree) : (k, A) ∉ A.atoms :=
  fun h => Nat.lt_irrefl _ (sizeOf_atom (x := (k, A)) h)

theorem consts_eq_names (Φ : Table) (t : Tree) (h : t.lits = ∅) :
    t.consts Φ = {c | ∃ a ∈ t.names, Φ.home a = c} := by
  induction t with
  | bvar | sort => ext; simp [consts, names]
  | lit => simp [lits] at h
  | atom k A ih => simp_all [consts, names, lits]
  | const c ls => ext x; simp [consts, names, eq_comm]
  | app f a hf ha | lam A b hf ha | pi A b hf ha =>
    simp only [lits, Set.union_empty_iff] at h
    ext x
    simp only [consts, names, hf h.1, ha h.2, Set.mem_union, Set.mem_ofPred_eq, or_and_right,
      exists_or]
  | letE A v b hA hv hb =>
    simp only [lits, Set.union_empty_iff] at h
    ext x
    simp only [consts, names, hA h.1.1, hv h.1.2, hb h.2, Set.mem_union, Set.mem_ofPred_eq,
      or_and_right, exists_or]
  | proj S i e he =>
    ext x
    simp only [consts, names, he h, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      or_and_right, exists_or, exists_eq_left', eq_comm]

end Tree

theorem go_isSome {ℓ₁ ℓ₂ m : Nat} {I₁ : Interp ζ ℓ₁} {I₂ : Interp ζ ℓ₂}
    (hc : ∀ c us₁ us₂, us₁.length = us₂.length → (I₁.const c us₁).isSome →
      (I₂.const c us₂).isSome) (hp : I₁.proj = I₂.proj) (t : Tree)
    (hl : ∀ l ∈ t.lits, (I₁.lit l).isSome → (I₂.lit l).isSome) (v₁ : Val ζ ℓ₁ n) (v₂ : Val ζ ℓ₂ m)
    (hv : ∀ x ∈ t.atoms, (v₁ x).isSome → (v₂ x).isSome) (bv₁ : List (Expr ζ ℓ₁ n))
    (bv₂ : List (Expr ζ ℓ₂ m)) (hb : bv₁.length = bv₂.length) (h : (go I₁ v₁ bv₁ t).isSome) :
    (go I₂ v₂ bv₂ t).isSome := by
  have up : ∀ {n m} {v₁ : Val ζ ℓ₁ n} {v₂ : Val ζ ℓ₂ m} {S : Set (Nat × Tree)},
      (∀ x ∈ S, (v₁ x).isSome → (v₂ x).isSome) → ∀ x ∈ S, (v₁.up x).isSome → (v₂.up x).isSome := by
    intro n m v₁ v₂ S h x hx
    simpa [Val.up] using h x hx
  have len : ∀ {n m} {bv₁ : List (Expr ζ ℓ₁ n)} {bv₂ : List (Expr ζ ℓ₂ m)},
      bv₁.length = bv₂.length → (upBv bv₁).length = (upBv bv₂).length := by
    intro n m bv₁ bv₂ h; simp [upBv, h]
  induction t generalizing n m with
  | atom k A => exact hv _ (.inl rfl) h
  | bvar i => simpa [go, hb] using h
  | sort => rfl
  | const c ls =>
    simp only [go, Option.isSome_map] at h ⊢
    exact hc c _ _ (by simp) h
  | lit l =>
    simp only [go, Option.isSome_map] at h ⊢
    exact hl l rfl h
  | app f a hf ha =>
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, -⟩ := h
    obtain ⟨f₂, e1⟩ := Option.isSome_iff_exists.mp (hf (fun l h => hl l (.inl h)) v₁ v₂
      (fun x h => hv x (.inl h)) _ _ hb (by simp [h1]))
    obtain ⟨a₂, e2⟩ := Option.isSome_iff_exists.mp (ha (fun l h => hl l (.inr h)) v₁ v₂
      (fun x h => hv x (.inr h)) _ _ hb (by simp [h2]))
    simp [go, e1, e2]
  | lam A b hA hb' | pi A b hA hb' =>
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, b', h2, -⟩ := h
    obtain ⟨A₂, e1⟩ := Option.isSome_iff_exists.mp (hA (fun l h => hl l (.inl h)) v₁ v₂
      (fun x h => hv x (.inl h)) _ _ hb (by simp [h1]))
    obtain ⟨b₂, e2⟩ := Option.isSome_iff_exists.mp (hb' (fun l h => hl l (.inr h)) _ _
      (up fun x h => hv x (.inr h)) _ _ (len hb) (by simp [h2]))
    simp [go, e1, e2]
  | letE A v b hA hv' hb' =>
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, b', h3, -⟩ := h
    obtain ⟨A₂, e1⟩ := Option.isSome_iff_exists.mp (hA (fun l h => hl l (.inl (.inl h))) v₁ v₂
      (fun x h => hv x (.inl (.inl h))) _ _ hb (by simp [h1]))
    obtain ⟨w₂, e2⟩ := Option.isSome_iff_exists.mp (hv' (fun l h => hl l (.inl (.inr h))) v₁ v₂
      (fun x h => hv x (.inl (.inr h))) _ _ hb (by simp [h2]))
    obtain ⟨b₂, e3⟩ := Option.isSome_iff_exists.mp (hb' (fun l h => hl l (.inr h)) _ _
      (up fun x h => hv x (.inr h)) _ _ (len hb) (by simp [h3]))
    simp [go, e1, e2, e3]
  | proj S i e he =>
    obtain ⟨e₀, h⟩ := Option.isSome_iff_exists.mp h
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, e', h2, -⟩ := h
    obtain ⟨e₂, h3⟩ := Option.isSome_iff_exists.mp (he hl v₁ v₂ hv _ _ hb (by simp [h2]))
    simp [go, ← hp, h1, h3]

theorem trConst_isSome {ℓ₁ ℓ₂ : Nat} (E : Env ζ) (pl : Place) (c : Name) (us₁ : List (Level ℓ₁))
    (us₂ : List (Level ℓ₂)) (hl : us₁.length = us₂.length) (h : (trConst B E pl c us₁).isSome) :
    (trConst B E pl c us₂).isSome := by
  obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
  simp only [trConst, Option.bind_eq_some_iff] at h
  obtain ⟨i, h1, x, h2, y, h3, h4⟩ := h
  unfold atLevels at h4
  split at h4
  · next hy => simp [trConst, h1, h2, h3, atLevels, ← hl, hy]
  · cases h4

theorem World.tr_lit (hB : B.Lawful) (w : World B) (l : Literal) (h1 : (Φ.expand l).levelsIn [])
    (h2 : (Φ.expand l).lits = ∅) (h3 : (Φ.expand l).atoms = ∅) :
    w.tr (.lit l) = w.tr (Φ.expand l) := by
  have T : Transport (Sigs.Prefix.refl : Sigs.Prefix w.ζ w.ζ) [] []
      (fun p => p.elim0 : Param 0 → Level w.ℓ)
      (bareInterp B w.env w.place fun _ => .zero) (interp B w.env w.place w.lv) := by
    refine ⟨fun l h => ?_, fun c us e h => ?_, fun l e h => by simp [bareInterp] at h,
      fun S h => h⟩
    · have := eval_subst (ps := []) (ls := []) rfl w.lv l h
      refine this.trans ?_
      have e1 : (ownLevel [] : Name → Level 0) = fun _ => .zero := by funext u; simp [ownLevel]
      have e2 : (rawLevels w.lv [] rfl : Param 0 → Level w.ℓ) =
        fun p => p.elim0 := funext fun p => p.elim0
      simp only [bareInterp]
      rw [e1, e2]
    · exact trConst_transport hB (.refl : w.env.Prefix w.env) (fun _ _ h => h) _ c us e h
  have e0 : w.tr (.lit l) = ((trLit B w.env w.place l).map
      fun e => e{(fun p => p.elim0 : Param 0 → Level w.ℓ)}).map (·.wkClosed) := rfl
  rw [e0, trLit, ite_eq_left h1, World.tr]
  cases h : go (bareInterp B w.env w.place fun _ => .zero) noVal [] (Φ.expand l) with
  | some e =>
    have := go_closed _ _ w.val _ (go_transport T (Φ.expand l) [] e h1 h)
    rw [Tree.instL_nil] at this
    simpa using this.symm
  | none =>
    cases h' : go (interp B w.env w.place w.lv) w.val [] (Φ.expand l) with
    | none => rfl
    | some e =>
      have := go_isSome (I₁ := interp B w.env w.place w.lv) (I₂ := bareInterp B w.env w.place fun _ => (.zero : Level 0))
        (fun c us₁ us₂ hl h => trConst_isSome w.env w.place c us₁ us₂ hl h) rfl (Φ.expand l)
        (by simp [h2]) w.val (noVal : Val w.ζ 0 0) (by simp [h3]) [] [] rfl (by simp [h'])
      rw [h] at this
      cases this

theorem lit_consts (Φ : Table) (l : Literal) (h : (Φ.expand l).lits = ∅) :
    (Tree.lit l).consts Φ = (Φ.expand l).consts Φ :=
  (Tree.consts_eq_names Φ _ h).symm

theorem lit_red (hB : B.Lawful) (l : Literal) (h1 : (Φ.expand l).levelsIn [])
    (h2 : (Φ.expand l).lits = ∅) (h3 : (Φ.expand l).atoms = ∅) : Red B (.lit l) (Φ.expand l) :=
  ⟨⟨by simp [h3], fun w h => by rwa [lit_consts Φ l h2] at h⟩, fun w _ a' _ ha hty =>
    ⟨a', by rw [← w.tr_lit hB l h1 h2 h3, ha], hty⟩⟩

theorem Typed.check {t A : Tree} (h : Typed B t A) : Check B t A :=
  fun w hs _ _ => h.2 w hs

theorem Red.refl (t : Tree) : Red B t t := ⟨.refl t, fun _ _ a' _ h hA => ⟨a', h, hA⟩⟩

theorem nat_typed (hB : B.Lawful) (hz : Typed B (.const `Nat.zero []) (.const `Nat []))
    (hs : Typed B (.const `Nat.succ []) (.pi (.const `Nat []) (.const `Nat []))) (k : Nat) :
    Typed B (.lit (.nat k)) (.const `Nat []) := by
  have h : Typed B (natTree k) (.const `Nat []) := by
    induction k with
    | zero => exact hz
    | succ k ih => exact app_check hs (.refl _) ih.check
  have h1 : (natTree k).levelsIn [] := by
    clear h; induction k <;> simp_all [natTree, Tree.levelsIn]
  have h2 : (natTree k).lits = ∅ := by
    clear h h1; induction k <;> simp_all [natTree, Tree.lits]
  have h3 : (natTree k).atoms = ∅ := by
    clear h h1 h2; induction k <;> simp_all [natTree, Tree.atoms]
  have hc := lit_consts Φ (.nat k) h2
  refine ⟨⟨by simp [Tree.atoms], fun w hw => h.1.consts w (by rwa [hc] at hw)⟩, fun w hw => ?_⟩
  have := h.2 w ⟨hc ▸ hw.1, by simp [h3]⟩
  obtain ⟨t', A', e1, e2, e3⟩ := this
  exact ⟨t', A', (w.tr_lit hB (.nat k) h1 h2 h3).trans e1, e2, e3⟩

theorem Builds.get {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds B E pl) {c : Name} {i : Nat}
    (hc : pl c = some i) : ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pl₀ : Place) (pre : E₀.Prefix E)
      (d : RawDecl) (sig : Sig) (e : Entry ζ₀ sig) (η : Head ζ sig), Φ.decl c = some d ∧
      trEntry B E₀ pl₀ c d = some ⟨sig, e⟩ ∧ ζ.lookup i = some ⟨sig, η⟩ ∧
      E.get η = e.map pre.sigs ∧ ∀ a j, pl₀ a = some j → pl a = some j := by
  induction hE with
  | nil => cases hc
  | @snoc ζ E pl c₀ d₀ sig₀ e₀ _ hn hd he _ ih =>
    have mono : ∀ a j, pl a = some j → Function.update pl c₀ (some E.size) a = some j := by
      intro a j h
      rwa [Function.update_of_ne]
      rintro rfl
      rw [hn] at h; cases h
    by_cases h : c = c₀
    · subst h
      rw [Function.update_self] at hc
      cases hc
      exact ⟨ζ, E, pl, .step .refl, d₀, sig₀, e₀, .here, hd, he, by simp [Sigs.lookup, E.size_eq],
        Env.get_here E e₀, mono⟩
    · rw [Function.update_of_ne h] at hc
      obtain ⟨ζ₀, E₀, pl₀, pre, d, sig, e, η, h1, h2, h3, h4, h5⟩ := ih hc
      refine ⟨ζ₀, E₀, pl₀, .step pre, d, sig, e, .there η, h1, h2, ?_, ?_,
        fun a j h => mono a j (h5 a j h)⟩
      · have hi : i ≠ ζ.length := by
          have := η.position_lt
          rw [Sigs.position_of_lookup h3] at this
          omega
        simp [Sigs.lookup, hi, h3]
      · rw [Env.get_there, h4, Entry.map_map]; rfl

theorem trEntry_statement {E : Env ζ} {pl : Place} {c : Name} {d : RawDecl} {ps A x}
    (hd : d.statement = some (ps, A)) (h : trEntry B E pl c d = some x) :
    ∃ (kind : ConstKind) (e : Entry ζ (.const kind ps.length)), x = ⟨_, e⟩ ∧
      trClosed B E pl ps A = some e.constType := by
  cases d with
  | «axiom» ps' A' | «opaque» ps' A' | thm ps' A' =>
    cases hd
    simp only [trEntry, Option.map_eq_some_iff] at h
    obtain ⟨A₁, h1, rfl⟩ := h
    exact ⟨_, _, rfl, h1⟩
  | «def» ps' A' v =>
    cases hd
    simp only [trEntry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A₁, h1, v₁, h2, rfl⟩ := h
    exact ⟨_, _, rfl, h1⟩
  | block | quot => cases hd

theorem World.tr_const (hB : B.Lawful) (w : World B) {c : Name} {d : RawDecl} {ps A ls}
    (hd : Φ.decl c = some d) (hs : d.statement = some (ps, A))
    (hl : ls.length = ps.length) (hc : (w.place c).isSome) :
    ∃ (kind : ConstKind) (η : Head w.ζ (.const kind ps.length)),
      w.tr (.const c ls) = some (.const η (rawLevels w.lv ls hl)) ∧
      w.tr (A.instL ps ls) = some ((w.env.get η).constType{rawLevels w.lv ls hl}).wkClosed ∧
      (∀ a ∈ A.consts Φ, (w.place a).isSome) ∧
      ∀ v, d = .def ps A v → ∃ hk : kind = .def,
        w.tr (v.instL ps ls) =
          some ((w.env.get (hk ▸ η)).defValue{rawLevels w.lv ls hl}).wkClosed ∧
        ∀ a ∈ v.consts Φ, (w.place a).isSome := by
  have hh := Φ.home_eq hd hs
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨ζ₀, E₀, pl₀, pre, d', sig, e, η, h1, h2, h3, h4, h5⟩ := w.builds.get hi
  rw [hd] at h1; cases h1
  have up : ∀ {t : Tree} {x}, trClosed B E₀ pl₀ ps t = some x → ∀ a ∈ t.consts Φ,
      (w.place a).isSome := by
    intro t x hx a ha
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (trClosed_declared hx a ha)
    simp [h5 a j hj]
  obtain ⟨kind, e', he, hA⟩ := trEntry_statement hs h2
  cases he
  refine ⟨kind, η, ?_, ?_, up hA, ?_⟩
  · have h6 : (ls.map (·.eval w.lv)).length = ps.length := by simpa using hl
    simp only [World.tr, go, interp, trConst, hh, hi, h3, headTerm, ite_true, Option.bind_some,
      atLevels, dite_eq_left h6, argLevels_map w.lv ls hl, Option.map_some]
    simp
  · rw [World.tr, trClosed_use hB pre h5 hl w.lv w.val A _ hA, h4, Entry.constType_map]
  · rintro v rfl
    simp only [trEntry, hA, Option.bind_some, Option.map_eq_some_iff] at h2
    obtain ⟨v', h6, h7⟩ := h2
    obtain ⟨h8, h9⟩ := Sigma.mk.inj h7
    cases h8
    have h10 := congrArg Entry.defValue (eq_of_heq h9)
    exact ⟨rfl, by rw [World.tr, trClosed_use hB pre h5 hl w.lv w.val v _ h6, h4,
      Entry.defValue_map, ← h10]; rfl, up h6⟩

theorem const_typed (hB : B.Lawful) {c : Name} {d : RawDecl} {ps A ls} (hd : Φ.decl c = some d)
    (hs : d.statement = some (ps, A)) (hA : A.atoms = ∅)
    (hl : ls.length = ps.length) : Typed B (.const c ls) (A.instL ps ls) := by
  have hh := Φ.home_eq hd hs
  refine ⟨⟨by simp [Tree.atoms_instL _ _ _ hA], fun w h => ?_⟩, fun w h => ?_⟩
  · have hc : (w.place c).isSome := h c hh.symm
    obtain ⟨_, _, _, _, h1, _⟩ := w.tr_const hB hd hs hl hc
    rwa [Tree.consts_instL Φ _ _ _ hA]
  · have hc : (w.place c).isSome := h.1 c hh.symm
    obtain ⟨kind, η, h1, h2, _⟩ := w.tr_const hB hd hs hl hc
    obtain ⟨u, hu⟩ := (w.builds.envWF.entryWF η).constType (Γ := w.Γ) (rawLevels w.lv ls hl)
    exact ⟨_, _, h1, h2, .constDF hu⟩

theorem delta_red (hB : B.Lawful) {c : Name} {ps A v ls} (hd : Φ.decl c = some (.def ps A v))
    (hv : v.atoms = ∅) (hl : ls.length = ps.length) :
    Red B (.const c ls) (v.instL ps ls) := by
  have hh := Φ.home_eq hd rfl
  refine ⟨⟨by simp [Tree.atoms_instL _ _ _ hv], fun w h => ?_⟩, fun w h a' T ha hT => ?_⟩
  · have hc : (w.place c).isSome := h c hh.symm
    obtain ⟨_, _, _, _, _, h1⟩ := w.tr_const hB hd rfl hl hc
    obtain ⟨_, _, h2⟩ := h1 v rfl
    rwa [Tree.consts_instL Φ _ _ _ hv]
  · have hc : (w.place c).isSome := h.1 c hh.symm
    obtain ⟨kind, η, h1, _, _, h2⟩ := w.tr_const hB hd rfl hl hc
    obtain ⟨rfl, h3, _⟩ := h2 v rfl
    rw [h1] at ha; cases ha
    exact ⟨_, h3, WHRed.delta_defeq w.builds.envWF hT⟩

open Classical in
noncomputable def pushVal (k : Nat) (A : Tree) (v : Val ζ ℓ n) : Val ζ ℓ (n + 1) :=
  fun x => if x = (k, A) then some (.var (Fin.last n)) else v.up x

theorem pushVal_eq {k : Nat} {A t : Tree} (v : Val ζ ℓ n) (h : (k, A) ∉ t.atoms) :
    ∀ x ∈ t.atoms, pushVal k A v x = v.up x := by
  intro x hx
  rw [pushVal, ite_eq_right]
  rintro rfl
  exact h hx

theorem go_open (I : Interp ζ ℓ) {k : Nat} {A b : Tree} (v : Val ζ ℓ n) (h : (k, A) ∉ b.atoms) :
    go I (pushVal k A v) [] (b.inst (.atom k A)) = go I v.up (upBv []) b := by
  have h1 := go_instAt I (.atom k A) b (pushVal k A v) (.var (Fin.last n)) [] []
    (by simp [go, pushVal])
  rw [← go_congr I b _ _ _ (pushVal_eq v h)]
  exact h1

namespace World

variable (w : World B) (k : Nat) {A t : Tree} {A' : Expr w.ζ w.ℓ w.n}

noncomputable def push (A : Tree) (hA : w.env[w.Γ] ⊢ A' typ) : World B where
  env := w.env
  place := w.place
  builds := w.builds
  Γ := w.Γ.snoc A'
  ctxWF := w.ctxWF.snoc hA
  lv := w.lv
  val := pushVal k A w.val

variable {k} (hA : w.env[w.Γ] ⊢ A' typ)

theorem push_tr (h : (k, A) ∉ t.atoms) : (w.push k A hA).tr t = (w.tr t).map Expr.wk :=
  (go_congr _ t _ _ [] (pushVal_eq w.val h)).trans (go_wk _ t w.val [])

theorem push_hasType {C : Tree} (h1 : (k, A) ∉ t.atoms) (h2 : (k, A) ∉ C.atoms)
    (h : w.HasType t C) : (w.push k A hA).HasType t C := by
  obtain ⟨t', C', e1, e2, e3⟩ := h
  exact ⟨t'.wk, C'.wk, by rw [push_tr _ _ h1, e1]; rfl, by rw [push_tr _ _ h2, e2]; rfl, e3.wk A'⟩

theorem push_sat {b : Tree} (hAt : w.tr A = some A') (hsA : w.Sat A) (hsb : w.Sat b)
    (hf : (k, A) ∉ b.atoms) : (w.push k A hA).Sat (b.inst (.atom k A)) := by
  have old : ∀ {t : Tree}, w.Sat t → (k, A) ∉ t.atoms → ∀ x ∈ t.atoms,
      (w.push k A hA).HasType (.atom x.1 x.2) x.2 := by
    intro t hs ht x hx
    have hx2 : (k, A) ∉ x.2.atoms := fun h => ht (Tree.atoms_trans hx h)
    refine w.push_hasType hA ?_ hx2 (hs.2 x hx)
    rintro (h | h)
    · exact ht (h ▸ hx)
    · exact hx2 h
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · rcases Tree.consts_instAt Φ _ b 0 hc with h | h
    · exact hsb.1 c h
    · exact hsA.1 c h
  · rcases Tree.atoms_instAt _ b 0 hx with h | rfl | h
    · exact old hsb hf x h
    · refine ⟨.var (Fin.last w.n), A'.wk, by simp [World.tr, go, push, pushVal], ?_,
        CtxWF.varLast (w.ctxWF.snoc hA)⟩
      rw [push_tr _ _ (Tree.not_mem_own k A), hAt]; rfl
    · exact old hsA (Tree.not_mem_own k A) x h

end World

theorem atom_typed (k : Nat) (A : Tree) : Typed B (.atom k A) A :=
  ⟨.of_sub subset_rfl Set.subset_union_right, fun _ h => h.2 (k, A) (.inl rfl)⟩

theorem sort_typed (l : RawLevel) : Typed B (.sort l) (.sort l.succ) :=
  ⟨.of_sub subset_rfl subset_rfl, fun _ _ => ⟨_, _, rfl, rfl, .sortDF⟩⟩

theorem supp_left {A b t : Tree} (hc : t.consts Φ = A.consts Φ ∪ b.consts Φ)
    (ha : t.atoms = A.atoms ∪ b.atoms) : Supp B t A ∧ Supp B t b :=
  ⟨.of_sub (hc ▸ Set.subset_union_left) (ha ▸ Set.subset_union_left),
    .of_sub (hc ▸ Set.subset_union_right) (ha ▸ Set.subset_union_right)⟩

theorem lam_typed {k : Nat} {A b C : Tree} {l : RawLevel} (h1 : Typed B A (.sort l))
    (h2 : Typed B (b.inst (.atom k A)) (C.inst (.atom k A))) (hb : (k, A) ∉ b.atoms)
    (hC : (k, A) ∉ C.atoms) : Typed B (.lam A b) (.pi A C) := by
  refine ⟨⟨?_, fun w h => ?_⟩, fun w h => ?_⟩
  · rintro x (hx | hx)
    · exact .inl hx
    · rcases Tree.atoms_instAt _ b 0 (h2.1.atoms (Tree.atoms_sub_instAt _ C 0 hx)) with h | rfl | h
      · exact .inr h
      · exact absurd hx hC
      · exact .inl h
  · rintro c (hc | hc)
    · exact h c (.inl hc)
    · refine h2.1.consts w (fun d hd => ?_) c (Tree.consts_sub_instAt Φ _ C 0 hc)
      rcases Tree.consts_instAt Φ _ b 0 hd with hd | hd
      · exact h d (.inr hd)
      · exact h d (.inl hd)
  · have ⟨s1, s2⟩ := supp_left (B := B) (t := .lam A b) rfl rfl
    obtain ⟨A', S, e1, e2, hA⟩ := h1.2 w (s1.sat h)
    simp only [World.tr, go, Option.some.injEq] at e2
    subst e2
    obtain ⟨b', C', e3, e4, hbC⟩ :=
      h2.2 (w.push k A ⟨_, hA⟩) (w.push_sat ⟨_, hA⟩ e1 (s1.sat h) (s2.sat h) hb)
    rw [World.tr] at e3 e4
    have e5 := (go_open (interp B w.env w.place w.lv) w.val hb).symm.trans e3
    have e6 := (go_open (interp B w.env w.place w.lv) w.val hC).symm.trans e4
    obtain ⟨_, hCs⟩ := hbC.regular
    simp only [World.tr] at e1
    exact ⟨.lam A' b', .forallE A' C', by simp only [World.tr, go, e1, e5]; rfl,
      by simp only [World.tr, go, e1, e6]; rfl, .lamDF hA hCs hCs hbC hbC⟩

theorem pi_typed {k : Nat} {A C : Tree} {l₁ l₂ : RawLevel} (h1 : Typed B A (.sort l₁))
    (h2 : Typed B (C.inst (.atom k A)) (.sort l₂)) (hC : (k, A) ∉ C.atoms) :
    Typed B (.pi A C) (.sort (.imax l₁ l₂)) := by
  refine ⟨.of_sub (Set.empty_subset _) (Set.empty_subset _), fun w h => ?_⟩
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .pi A C) rfl rfl
  obtain ⟨A', S, e1, e2, hA⟩ := h1.2 w (s1.sat h)
  simp only [World.tr, go, Option.some.injEq] at e2
  subst e2
  obtain ⟨C', S, e3, e4, hCs⟩ :=
    h2.2 (w.push k A ⟨_, hA⟩) (w.push_sat ⟨_, hA⟩ e1 (s1.sat h) (s2.sat h) hC)
  simp only [World.tr, go, Option.some.injEq] at e4
  subst e4
  rw [World.tr] at e3
  have e5 := (go_open (interp B w.env w.place w.lv) w.val hC).symm.trans e3
  simp only [World.tr] at e1
  exact ⟨.forallE A' C', _, by simp only [World.tr, go, e1, e5]; rfl, rfl, .forallEDF hA hCs hCs⟩

theorem World.tr_inst {w : World B} {a b : Tree} {a' e} (ha : w.tr a = some a')
    (h : w.tr (b.inst a) = some e) :
    ∃ b', go (interp B w.env w.place w.lv) (Val.up w.val) (upBv []) b = some b' ∧
      e = b'.inst a' := by
  have h1 := go_instAt (interp B w.env w.place w.lv) a b w.val a' [] [] ha
  have h2 := go_isSome (I₂ := interp B w.env w.place w.lv)
    (fun c us₁ us₂ hl h => trConst_isSome w.env w.place c us₁ us₂ hl h) rfl b (fun _ _ h => h)
    w.val (Val.up w.val) (fun x _ h => by simpa [Val.up] using h) [a'] (upBv []) rfl
    (Option.isSome_iff_exists.mpr ⟨e, h1.symm.trans h⟩)
  obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp h2
  exact ⟨b', hb, Option.some.inj (h.symm.trans (go_inst _ a b w.val a' b' ha hb))⟩

theorem beta_red (A b a : Tree) : Red B (.app (.lam A b) a) (b.inst a) := by
  refine ⟨.of_sub (fun _ h => (Tree.consts_instAt Φ a b 0 h).elim (fun h => .inl (.inr h)) .inr)
    (fun _ h => (Tree.atoms_instAt a b 0 h).elim (fun h => .inl (.inr h)) .inr),
    fun w _ e T he hT => ?_⟩
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨_, ⟨A', _, b', e2, rfl⟩, a', e3, rfl⟩ := he
  exact ⟨_, go_inst _ a b w.val a' b' e3 e2, WHRed.beta_defeq w.builds.envWF w.ctxWF hT⟩

theorem zeta_red (A v b : Tree) : Red B (.letE A v b) (b.inst v) := by
  refine ⟨.of_sub (fun _ h => (Tree.consts_instAt Φ v b 0 h).elim .inr fun h => .inl (.inr h))
    (fun _ h => (Tree.atoms_instAt v b 0 h).elim .inr fun h => .inl (.inr h)),
    fun w _ e T he hT => ?_⟩
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨A', _, v', e2, b', e3, rfl⟩ := he
  exact ⟨_, go_inst _ v b w.val v' b' e2 e3, WHRed.zeta_defeq hT⟩

theorem eq_app {f g a b : Tree} (h1 : EqF B f g) (h2 : EqF B a b) :
    EqF B (.app f a) (.app g b) := by
  intro w hs ht e₁ e₂ T₁ T₂ he₁ he₂
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  have ⟨s3, s4⟩ := supp_left (B := B) (t := .app g b) rfl rfl
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁ he₂
  obtain ⟨f', e1, a', e2, rfl⟩ := he₁
  obtain ⟨g', e3, b', e4, rfl⟩ := he₂
  exact fun x y => EqWhenTyped.app w.builds.envWF w.ctxWF
    (fun _ _ => h1 w (s1.sat hs) (s3.sat ht) f' g' _ _ e1 e3)
    (fun _ _ => h2 w (s2.sat hs) (s4.sat ht) a' b' _ _ e2 e4) x y

theorem eq_pi {k : Nat} {A₁ A₂ C₁ C₂ : Tree} (h1 : EqF B A₁ A₂)
    (h2 : EqF B (C₁.inst (.atom k A₁)) (C₂.inst (.atom k A₁))) (f1 : (k, A₁) ∉ C₁.atoms)
    (f2 : (k, A₁) ∉ C₂.atoms) : EqF B (.pi A₁ C₁) (.pi A₂ C₂) := by
  intro w hs ht e₁ e₂ T₁ T₂ he₁ he₂ ty₁ ty₂
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .pi A₁ C₁) rfl rfl
  have ⟨s3, s4⟩ := supp_left (B := B) (t := .pi A₂ C₂) rfl rfl
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁ he₂
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
  obtain ⟨a₂, e3, c₂, e4, rfl⟩ := he₂
  obtain ⟨_, _, ha₁, hc₁, _⟩ := ty₁.forallE_ty_inv
  obtain ⟨_, _, ha₂, hc₂, _⟩ := ty₂.forallE_ty_inv
  have hA := h1 w (s1.sat hs) (s3.sat ht) a₁ a₂ _ _ e1 e3 ha₁ ha₂
  have hC := h2 (w.push k A₁ ⟨_, ha₁⟩) (w.push_sat ⟨_, ha₁⟩ e1 (s1.sat hs) (s2.sat hs) f1)
    (w.push_sat ⟨_, ha₁⟩ e1 (s1.sat hs) (s4.sat ht) f2) c₁ c₂ _ _
    ((go_open _ w.val f1).trans e2) ((go_open _ w.val f2).trans e4) hc₁
    (Defeq.snocConvTy (TypeEq.ofDefEq hA).symm hc₂)
  exact Defeq.retype w.builds.envWF w.ctxWF
    (.forallEDF hA hC (Defeq.snocConvTy (TypeEq.ofDefEq hA) hC)) ty₁

/-- Without `levelsIn`, an undeclared level is checked as 0 but used as what the reader names. -/
theorem undeclared_level_captured (E : Env ζ) (pl : Place) : ∃ lv : Name → Level 0,
    go (n := 0) (interp B E pl (ownLevel [])) noVal [] (.sort (.param `u)) = some (.sort .zero) ∧
    go (n := 0) (interp B E pl lv) noVal [] ((Tree.sort (.param `u)).instL [] []) =
      some (.sort .one) :=
  ⟨fun _ => .one, by simp [go, interp, RawLevel.eval, ownLevel],
    by simp [go, interp, RawLevel.eval, Tree.instL, RawLevel.subst]⟩

end Soulgem
