module

public import Soulgem.Whole.Accepts
public import Soulgem.Theory.Gate.Derived
public import Soulgem.Checker.Evaluate.Mods
public import Soulgem.Checker.Evaluate.Again
public import Soulgem.Checker.File.Grown

@[expose] public section

namespace Soulgem

open R

/-- Scratch cells of the first process. -/
def R.earlyGls : List Nat := [60, 61, 62, 63, 100]

/-- The meaning of the tables beside values and marks, and what the cells of the file and of the run say. The latter
holds at a refusal too. -/
structure Tables where
  tabs : ∀ {Φ : Table} (C : R.Fixed Φ), R.Tabs C.B
  file : ∀ {Φ : Table}, R.Fixed Φ → R.Mem → Prop

@[reducible] noncomputable def allTabs (ts : Tables) {Φ : Table} (C : R.Fixed Φ) : R.Tabs C.B := (marks C).and (ts.tabs C)

def Owes (P : Fn → R.Stmt) (ts : Tables) {Φ : Table} (C : R.Fixed Φ) (f : Fn) : Prop :=
  @OpOk Φ P C (allTabs ts C) f

structure Tables.Back (ts : Tables) : Prop where
  fine : ∀ {Φ : Table} {C : R.Fixed Φ} {m}, ts.file C m → Fine m
  cells : ∀ {Φ : Table} {C : R.Fixed Φ} {m}, ts.file C m → OfFile m
  inv : ∀ {Φ : Table} {C : R.Fixed Φ} {m}, ts.file C m → Rest C m → Anew m → ∃ G, @R.Inv _ m G C.B (allTabs ts C)
  grown : ∀ {Φ : Table} {C : R.Fixed Φ} {m m'}, ts.file C m → Grown m m' → ts.file C m'

structure Stands (ts : Tables) {Φ : Table} (C : R.Fixed Φ) (m : R.Mem) : Prop where
  inv : ∃ G, @R.Inv _ m G C.B (allTabs ts C)
  sure : Sure m
  file : ts.file C m

noncomputable def rStore (P : Fn → R.Stmt) (ops : List Fn) (ts : Tables) : Store where
  Mem := R.Mem
  Ctx := R.Fixed
  Good C := C.Ok
  pf C := C.pf
  rank C := C.rank
  out C := C.out
  record C := C.record
  Inv C m := Stands ts C m
  Marked m r := rd m .cm r ≠ 0
  Reach := Calls P ops

structure Restarts (P : Fn → R.Stmt) (ops S T N : List Fn) : Prop where
  again : P .again = againP
  reset : P .reset = resetP
  mem : .again ∈ S ∧ ∀ f ∈ ops, f ∈ S
  sure : AllSure P S givers
  file : Spares P T fileCols fileGls
  rest : .again ∈ T ∧ ∀ f ∈ ops, f ∈ T ∨ f = .nodes
  nodes : P .nodes = nodesP ∧ P .more = Reader.moreP ∧ P .morelev = Reader.moreLevP
  marks : Spares P N ([.cm]) ([])
  late : ∀ f ∈ ops, (P f).ends (·.spares ([.cm]) ([])) = true ∧ ∀ g ∈ (P f).calls, g ∈ N

variable {ts : Tables} {Φ : Table} {C : R.Fixed Φ} {m m' : R.Mem}

section
variable {P : Fn → R.Stmt} {ops S T N : List Fn} (hP : Restarts P ops S T N)
include hP

theorem Restarts.grown {f : Fn} (hf : f ∈ ops) (h : Fine m) {n : Nat} {l : Loc} : ∀ m' ∈ ((P f).exec P n m l).mem, Grown m m' := by
  rcases hP.rest.2 f hf with hf | rfl
  · exact fun m' e => SameFile.grown (spares_fn hP.file hf m' e)
  · rw [hP.nodes.1]; exact nodes_grown hP.nodes.2.1 hP.nodes.2.2 h

theorem calls_stand (hT : ts.Back) (h : ∀ {Φ : Table} (C : R.Fixed Φ), ∀ f ∈ ops, Owes P ts C f) (hr : Calls P ops m m') (hI : Stands ts C m) :
    Stands ts C m' ∧ Grown m m' := by
  have sure : ∀ f ∈ S, ∀ {m m' as n}, m' ∈ ((P f).exec P n m (args as)).mem → Sure m → Sure m' := fun f hf m m' as n h hs =>
    sure_exec hP.sure givers_sure n _ (hP.sure f hf).1 (hP.sure f hf).2 m _ hs m' h
  refine calls_ok (I := fun m' => Stands ts C m' ∧ Grown m m') (fun f hf {m m' as n l} hI e => ?_) (fun f hf {m m₁ m' as n k l} hI e e' => ?_)
    (fun {m m'} hI e => ?_) hr ⟨hI, .refl _⟩
  · obtain ⟨⟨⟨G, h1⟩, h2, h3⟩, g⟩ := hI
    have a := @h Φ C f hf m G as n h1
    unfold Runs wp at a; rw [e] at a
    have c := hP.grown hf (hT.fine h3) m' (by rw [e]; rfl)
    exact ⟨⟨a, sure f (hP.mem.2 f hf) (by rw [e]; rfl) h2, hT.grown h3 c⟩, g.trans c⟩
  · obtain ⟨⟨⟨G, h1⟩, h2, h3⟩, g⟩ := hI
    have b := sure f (hP.mem.2 f hf) (m' := m₁) (by rw [e]; rfl) h2
    have c := hP.grown hf (hT.fine h3) m₁ (by rw [e]; rfl)
    have b' := sure .again hP.mem.1 (m' := m') (by rw [e']; rfl) b
    have c' : Grown m₁ m' := SameFile.grown (spares_fn hP.file hP.rest.1 m' (by rw [e']; rfl))
    have hm := ends_stop .trans (spares_exec hP.marks) (hP.late f hf).1 (hP.late f hf).2 e
    have mk := (@Inv.tabs Φ m G C.B (allTabs ts C) h1).1
    have f₁ := hT.grown h3 c
    have a := again_rest G (C := C) (P := P) (n := k) (l := args []) hP.reset b (hT.cells f₁)
      fun r x hr hx => mk r x hr (by rwa [hm.1 .cm (by simp) (by decide)] at hx)
    rw [← hP.again] at a
    unfold wp at a; rw [e'] at a
    have f' := hT.grown f₁ c'
    exact ⟨⟨hT.inv f' a.1 a.2, b', f'⟩, (g.trans c).trans c'⟩
  · obtain ⟨⟨⟨G, h1⟩, h2, h3⟩, g⟩ := hI
    have q : ∀ c, c ∉ scratch → ∀ i, rd m' c i = rd m c i := fun c hc i => by simp only [rd, e c hc]
    have c : Grown m m' := SameFile.grown ⟨fun c hc _ => q c (by revert c; decide), fun i _ _ => q .gl (by decide) i⟩
    refine ⟨⟨⟨G, let _ := allTabs ts C; Inv.other h1 q⟩, h2.congr fun d hd => q d ?_, hT.grown h3 c⟩, g.trans c⟩
    clear c; rcases hd with rfl | hd | hd
    · decide
    all_goals revert d; decide

theorem rStore_ok (hT : ts.Back) (h : ∀ {Φ : Table} (C : R.Fixed Φ), ∀ f ∈ ops, Owes P ts C f) : (rStore P ops ts).Ok where
  keeps _ _ _ hI hr := (calls_stand hP hT h hr hI).1
  mark {Φ} C _ r c hI hc hm := let ⟨_, hG⟩ := hI.inv; (@Inv.tabs Φ _ _ C.B (allTabs ts C) hG).1 r c hc hm

end

def fileOf (tabs : ∀ {Φ : Table} (C : R.Fixed Φ), R.Tabs C.B) {Φ : Table} (C : R.Fixed Φ) (m : R.Mem) : Prop :=
  Fine m ∧ OfFile m ∧ ∀ m', Grown m m' → Rest C m' → Anew m' → ∃ G, @R.Inv _ m' G C.B ((marks C).and (tabs C))

theorem R.OfFile.grown (h : OfFile m) (e : Grown m m') (f : Fine m) : OfFile m' := by
  have g2 : lastName m' = lastName m := e.gl 144 (by decide +kernel) (by decide)
  have g3 : rd m' .gl 145 = rd m .gl 145 := e.gl 145 (by decide +kernel) (by decide)
  exact {
    levels := fileOk (e.fine f).1.levels
    none := (e.cols .dw (by decide) (by decide) 0).trans h.none
    rows := g3 ▸ h.rows
    name := by simpa only [g2, g3, e.cols .ci (by decide) (by decide)] using h.name }

theorem fileOf_back (tabs : ∀ {Φ : Table} (C : R.Fixed Φ), R.Tabs C.B) : (Tables.mk tabs (fileOf tabs)).Back where
  fine h := h.1
  cells h := h.2.1
  inv h hr h1 := h.2.2 _ (.refl _) hr h1
  grown h e := ⟨(e.fine h.1).1, h.2.1.grown e h.1, fun m'' e' => h.2.2 m'' (e.trans e')⟩

end Soulgem
