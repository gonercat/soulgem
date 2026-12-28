module

public import Soulgem.Checker.Blocks.Vocab
public import Soulgem.Checker.Infer.Forms

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m : Mem} {G : Ghost} {I : Nat} {ps : List Name} {us : List RawLevel}

theorem atomAt_closed (σ : List (Nat × Tree)) (i : Nat) : (atomAt σ i).Closed := by
  unfold atomAt; split
  · exact closed_atom _ _
  · exact fun _ h => h

inductive Pushed (B : Judge Φ) (m : Mem) (G : Ghost) (I : Nat) : List Tree → (Nat → Nat) → (Nat → Nat) → Prop
  | nil {E τ} : Pushed B m G I ([]) E τ
  | push {A As E τ y D} : Pushed B m G I As E τ → A.atoms = ∅ → (∀ i, A.reads i → i < As.length) → VarV m y D As.length →
    Ok (B := B) m G (Cl m G A E I) D → Pushed B m G I (A :: As) (pushN y E) (pushN D τ)

def vars (ps : List Name) (us : List RawLevel) : List Tree → List (Nat × Tree)
  | [] => []
  | A :: As => (As.length, A.within ps us (vars ps us As)) :: vars ps us As

theorem vars_length : ∀ As, (vars ps us As).length = As.length
  | [] => rfl
  | _ :: As => congrArg (· + 1) (vars_length As)

theorem vars_reverse (Γ As : List Tree) : binders ps us (vars ps us As) Γ = vars ps us (Γ.reverse ++ As) := by
  induction Γ generalizing As with
  | nil => rfl
  | cons A Γ ih =>
    rw [binders, vars_length, show (As.length, A.within ps us (vars ps us As)) :: vars ps us As = vars ps us (A :: As) from rfl,
      ih, List.reverse_cons, List.append_assoc]; rfl

theorem sat_atomAt {w : World B} {t : Tree} {σ : List (Nat × Tree)} (h : w.Sat (t.within ps us σ)) {i : Nat} (hi : t.reads i) :
    w.Sat (atomAt σ i) := by
  have hr := (Tree.reads_instL ps us t i).mpr hi
  refine ⟨fun c hc => h.1 c ((Tree.consts_close_iff _ 0 c).mpr (.inr ⟨i, by simpa using hr, hc⟩)), fun x hx => h.2 x ?_⟩
  exact Tree.close_sub _ 0 i (by simpa using hr) hx

theorem Pushed.entry {W : Named B} {As E τ} (h : Pushed B m G I As E τ) (hi : G.inst I = some (ps, us))
    (hn : ∀ x ∈ vars ps us As, W.nm x.1 = some x.2) {i : Nat} (hl : i < As.length) (hs : W.Sat (atomAt (vars ps us As) i)) :
    EntryOk m G W As.length (E i) (τ i) (atomAt (vars ps us As) i) := by
  induction h generalizing i with
  | nil => exact absurd hl (Nat.not_lt_zero _)
  | @push A As E τ y D _ ha hr hy hD ih =>
    have ih := fun {i} => ih (i := i) fun x hx => hn x (List.mem_cons_of_mem _ hx)
    cases i with
    | succ i => exact (ih (Nat.lt_of_succ_lt_succ hl) hs).mono (Nat.le_succ _)
    | zero =>
      have hs : W.Sat (.atom As.length (A.within ps us (vars ps us As))) := hs
      have ht := hs.2 _ (.inl rfl)
      have hA : W.Sat (A.within ps us (vars ps us As)) := ⟨fun c hc => hs.1 c hc, fun x hx => hs.2 x (.inr hx)⟩
      have he : EnvOk m G W As.length E τ A.reads (atomAt (vars ps us As)) :=
        ⟨atomAt_closed _, fun i hi => ih (hr i hi) (sat_atomAt hA hi)⟩
      obtain ⟨u, h1, h2⟩ := he.eval hi hD (World.IsType.good (Judge.Lawful.regular ht) hA)
      have hb := he.below (ps := ps) (us := us) ha
      refine ⟨?_, hs, ⟨_, ?_, .refl _⟩, u, h1, World.HasType.red ht hA h2, h2.1.sat hA, (hb.supp h2.1).mono (Nat.le_succ _)⟩
      · rintro j C (h | h)
        · cases h; exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hb j C h)
      · obtain ⟨y1, y2, y3⟩ := hy
        have := Fill.var (m := m) (G := G) (w := W) (v := y) (A := A.within ps us (vars ps us As)) (u := u) y1
          (by rw [y3]; exact hn _ List.mem_cons_self) h2 (y2 ▸ h1)
        rwa [y3] at this

def nameVar (σ : List (Nat × Tree)) (k : Nat) : Option Tree := (σ.find? fun x => x.1 = k).map (·.2)

theorem nameVar_mem {σ : List (Nat × Tree)} (h : Deep σ) {x} (hx : x ∈ σ) : nameVar σ x.1 = some x.2 := by
  have : σ.find? (fun y => decide (y.1 = x.1)) = some x := by
    cases e : σ.find? (fun y => decide (y.1 = x.1)) with
    | none => exact absurd (List.find?_eq_none.mp e x hx) (by simp)
    | some y =>
      have h1 : y.1 = x.1 := by simpa using List.find?_some e
      obtain ⟨i, hi, e1⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some e)
      obtain ⟨j, hj, e2⟩ := List.getElem_of_mem hx
      have h2 := h i y (by rw [List.getElem?_eq_getElem hi, e1])
      have h3 := h j x (by rw [List.getElem?_eq_getElem hj, e2])
      obtain rfl : i = j := by omega
      rw [← e1, e2]
  simp [nameVar, this]

theorem vars_deep : ∀ As, Deep (vars ps us As)
  | [] => Deep.nil
  | A :: As => by
    have := (vars_deep As).cons (A.within ps us (vars ps us As))
    rwa [vars_length] at this

theorem Pushed.fact {At : World B → Prop} {As E τ tt} {P : Named B → Tree → Prop} (h : Pushed B m G I As E τ) (hi : G.inst I = some (ps, us))
    (o : Owed m G B) (hj : Jd m G B As.length E τ I tt P) (hr : ∀ i, tt.reads i → i < As.length)
    (hf : ∀ w : World B, At w → w.Sat (tt.instL ps us) → w.Fits (tt.instL ps us)) (w : World B) (ha : At w)
    (hs : w.Sat (tt.within ps us (vars ps us As))) :
    P ⟨w, nameVar (vars ps us As)⟩ (tt.within ps us (vars ps us As)) :=
  hj o ps us hi ⟨w, nameVar (vars ps us As)⟩ _ ⟨atomAt_closed _, fun i hi' =>
    h.entry hi (fun _ hx => nameVar_mem (vars_deep _) hx) (hr i hi') (sat_atomAt hs hi')⟩
    (hf w ha ⟨fun c hc => hs.1 c ((Tree.consts_close_iff _ 0 c).mpr (.inl hc)), fun x hx => hs.2 x ((Tree.atoms_close_iff _ 0 x).mpr (.inl hx))⟩) hs

theorem Pushed.sort {At : World B → Prop} {Γ : List Tree} {E τ g r} {l l' : RawLevel} (h : Pushed B m G I Γ.reverse E τ) (hi : G.inst I = some (ps, us))
    (o : Owed m G B) (hj : Jd m G B Γ.length E τ I g (HasSort m G r)) (hr : ∀ i, g.reads i → i < Γ.length)
    (hf : ∀ w : World B, At w → w.Sat (g.instL ps us) → w.Fits (g.instL ps us)) (lg : g.levelsIn ps = true) (ll : l.levelsIn ps = true) (hl : SortV m G r l') (he : LevelEq l' (l.subst ps us)) : SortIn ⟨B, At⟩ ps us Γ g l := by
  have hv := vars_reverse (ps := ps) (us := us) Γ ([])
  rw [List.append_nil] at hv
  refine ⟨⟨lg, ll⟩, fun w ha hs => ?_⟩
  change w.Sat (g.within ps us (binders ps us (vars ps us ([])) Γ)) at hs
  change w.HasType (g.within ps us (binders ps us (vars ps us ([])) Γ)) _
  rw [hv] at hs ⊢
  obtain ⟨l₁, h1, h2⟩ := h.fact hi o (by rwa [List.length_reverse]) (by simpa using hr) hf w ha hs
  obtain rfl : l₁ = l' := by have := h1.2.symm.trans hl.2; simpa using this
  exact sort_conv h2 he

theorem Pushed.typed {At : World B → Prop} {Γ : List Tree} {E τ g r} (h : Pushed B m G I Γ.reverse E τ) (hi : G.inst I = some (ps, us))
    (o : Owed m G B) (hj : Jd m G B Γ.length E τ I g (HasTy m G Γ.length r)) (hr : ∀ i, g.reads i → i < Γ.length)
    (hf : ∀ w : World B, At w → w.Sat (g.instL ps us) → w.Fits (g.instL ps us)) (lg : g.levelsIn ps = true) : TypedIn ⟨B, At⟩ ps us Γ g := by
  have hv := vars_reverse (ps := ps) (us := us) Γ ([])
  rw [List.append_nil] at hv
  refine ⟨lg, fun w ha hs => ?_⟩
  change w.Sat (g.within ps us (binders ps us (vars ps us ([])) Γ)) at hs
  change w.IsTyped (g.within ps us (binders ps us (vars ps us ([])) Γ))
  rw [hv] at hs ⊢
  exact .inl (HasTy.typed (h.fact (P := HasTy m G Γ.length r) hi o (by rwa [List.length_reverse]) (by simpa using hr) hf w ha hs))

theorem Pushed.eq {At : World B → Prop} {Γ : List Tree} {E τ g h a b} {l l' : RawLevel} (H : Pushed B m G I Γ.reverse E τ) (hi : G.inst I = some (ps, us))
    (hg : SortIn ⟨B, At⟩ ps us Γ g l) (hh : SortIn ⟨B, At⟩ ps us Γ h l') (ga : g.atoms = ∅) (gb : h.atoms = ∅)
    (rg : ∀ i, g.reads i → i < Γ.length) (rh : ∀ i, h.reads i → i < Γ.length)
    (va : Ok (B := B) m G (Cl m G g E I) a) (vb : Ok (B := B) m G (Cl m G h E I) b) (hp : PairOk m G B a b) :
    EqIn ⟨B, At⟩ ps us Γ g h := by
  have hv := vars_reverse (ps := ps) (us := us) Γ ([])
  rw [List.append_nil] at hv
  rintro w ha ⟨sg, -⟩ ⟨sh, -⟩
  have ty : ∀ {t : Tree} {l}, SortIn ⟨B, At⟩ ps us Γ t l → w.Sat (t.within ps us (binders ps us ([]) Γ)) →
      w.HasType (t.within ps us (binders ps us ([]) Γ)) (.sort (l.subst ps us)) := fun h hs => h.2 w ha hs
  have t1 := ty hg sg
  have t2 := ty hh sh
  let W : Named B := ⟨w, nameVar (vars ps us Γ.reverse)⟩
  have fill : ∀ {t : Tree} {l v}, w.HasType (t.within ps us (binders ps us ([]) Γ)) (.sort l) → w.Sat (t.within ps us (binders ps us ([]) Γ)) →
      t.atoms = ∅ → (∀ i, t.reads i → i < Γ.length) → Ok (B := B) m G (Cl m G t E I) v → ∃ u, Fill m G W v u ∧
        W.Red (t.within ps us (binders ps us ([]) Γ)) u ∧ (t.within ps us (binders ps us ([]) Γ)).Below Γ.length := by
    intro t l v h1 h2 h3 h4 h5
    change w.HasType (t.within ps us (binders ps us (vars ps us ([])) Γ)) _ at h1
    change w.Sat (t.within ps us (binders ps us (vars ps us ([])) Γ)) at h2
    change ∃ u, _ ∧ W.Red (t.within ps us (binders ps us (vars ps us ([])) Γ)) u ∧ (t.within ps us (binders ps us (vars ps us ([])) Γ)).Below _
    rw [hv] at h1 h2 ⊢
    have he : EnvOk m G W Γ.reverse.length E τ t.reads (atomAt (vars ps us Γ.reverse)) := ⟨atomAt_closed _, fun i hi' =>
      H.entry hi (fun _ hx => nameVar_mem (vars_deep _) hx) (by simpa using h4 i hi') (sat_atomAt h2 hi')⟩
    obtain ⟨u, h7, h8⟩ := he.eval hi h5 ⟨h2, .inl ⟨_, h1⟩⟩
    exact ⟨u, h7, h8, List.length_reverse (as := Γ) ▸ he.below h3⟩
  obtain ⟨u, f1, r1, -⟩ := fill t1 sg ga rg va
  obtain ⟨v, f2, r2, b2⟩ := fill t2 sh gb rh vb
  have q := (hp W Γ.length v f2 (r2.1.sat sh) (b2.supp r2.1) (World.IsType.red (Judge.Lawful.ty_sort t2) sh r2)).1 u f1 (r1.1.sat sg)
    ((fill t1 sg ga rg va).choose_spec.2.2.supp r1.1)
  exact TyEq.of_red sg sh r1 r2 q (Judge.Lawful.ty_sort t1) (Judge.Lawful.ty_sort t2)

end Soulgem.R.Blk
