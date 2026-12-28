module

public import Soulgem.Checker.Blocks.CmpProg
public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table}

def cmpCols : List Col := [.xg, .xe, .we, .rp, .bs, .rn]

def Ann (Φ : Table) (c : Name) (k : Nat) : Prop := ∃ ps T A D,
  k = 1 ∧ Φ.decl c = some (.def ps T (.lam A (.bvar 0))) ∨ k = 2 ∧ Φ.decl c = some (.def ps T (.lam A (.lam D (.bvar 1))))

def _root_.Soulgem.Frm.Names (f : Frm) (s : Nat) (g t : Tree) : Prop :=
  f.w.levelsIn f.ps₀ → g.levelsIn (f.lps s).1 → t.levelsIn f.ps₀

abbrev _root_.Soulgem.Frm.Row (A : Name → Nat → Prop) (f : Frm) (x s d : Nat) (g t : Tree) : Prop :=
  f.Says A x s d g t ∧ f.Names s g t

structure Naming where
  at_ : Mem → Nat → List Name
  own : List Name → List RawLevel → Prop
  same : ∀ {m m' : Mem} (o : Nat), (∀ i, rd m' .dw i = rd m .dw i) → at_ m' o = at_ m o

section
variable (N : Naming) (m : Mem) (G : Ghost)

abbrev fcell (e i : Nat) : Nat := rd m .we (8 * e + i)

structure FrmAt (e : Nat) (f : Frm) : Prop where
  w : G.term (fcell m e 0) = some f.w
  k : fcell m e 1 = f.k
  sh : fcell m e 2 = f.sh
  inst : G.inst (fcell m e 3) = some (f.ps, f.us)
  inst₀ : G.inst (fcell m e 4) = some (f.ps₀, f.us₀)
  mv : fcell m e 7 = f.mv

def FrmOk (e : Nat) : Prop := ∃ f, FrmAt m G e f ∧ f.ps₀ = N.at_ m (fcell m e 6) ∧ N.own f.ps₀ f.us₀ ∧
  (fcell m e 5 = 2 ^ 31 ∧ f.ps = f.ps₀ ∧ f.us = f.us₀ ∨ fcell m e 5 ≠ 2 ^ 31 ∧
    rd m .ci (idxOf (rd m .nd (fcell m e 5))) ≠ 0 ∧ ∃ c ls, G.term (fcell m e 5) = some (.const c ls) ∧
    f.ps = N.at_ m (rd m .cl (rd m .ci (idxOf (rd m .nd (fcell m e 5))))) ∧ f.us.length = f.ps.length ∧
    List.Forall₂ LevelEq (ls.map (·.subst f.ps₀ f.us₀)) f.us)

def RowSays (Φ : Table) (a b : Nat) : Prop := b / 2 ^ 32 < rd m .gl 161 ∧ ∃ gg tt f,
  G.term (a / 2 ^ 32) = some gg ∧ G.term (a % 2 ^ 32) = some tt ∧ FrmAt m G (b / 2 ^ 32) f ∧
  f.Row (Ann Φ) (b % 4) (b / 4 % 2 ^ 15) (b / 2 ^ 17 % 2 ^ 15) gg tt

structure CmpOk (Φ : Table) : Prop where
  size : rd m .gl 160 < 2 ^ 32 ∧ rd m .gl 161 ≤ 2 ^ 28
  row : ∀ p < rd m .gl 160, RowSays m G Φ (rd m .xg p) (rd m .xe p)
  frm : ∀ e < rd m .gl 161, FrmOk N m G e

end

variable {N : Naming} {B : Judge Φ} [B.Lawful] {m m' m'' : Mem} {G G' : Ghost}

theorem FrmAt.inj {e : Nat} {f f' : Frm} (h : FrmAt m G e f) (h' : FrmAt m G e f') : f = f' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  cases f; cases f'
  simp_all

structure Still (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop where
  we : ∀ i, rd m' .we i = rd m .we i
  xg : ∀ i, rd m' .xg i = rd m .xg i
  xe : ∀ i, rd m' .xe i = rd m .xe i
  dw : ∀ i, rd m' .dw i = rd m .dw i
  nd : ∀ i, rd m' .nd i = rd m .nd i
  cl : ∀ i, rd m' .cl i = rd m .cl i
  ci : ∀ i, rd m' .ci i = rd m .ci i
  gl : ∀ i, 160 ≤ i → i < 176 → rd m' .gl i = rd m .gl i
  term : G'.term = G.term
  inst : ∀ {k x}, G.inst k = some x → G'.inst k = some x

theorem FrmAt.still {e : Nat} {f : Frm} (h : FrmAt m G e f) (hw : ∀ i, rd m' .we (8 * e + i) = rd m .we (8 * e + i))
    (ht : G'.term = G.term) (hi : ∀ {k x}, G.inst k = some x → G'.inst k = some x) : FrmAt m' G' e f := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  constructor <;> simp only [fcell, hw, ht]
  · exact a1
  · exact a2
  · exact a3
  · exact hi a4
  · exact hi a5
  · exact a6

theorem CmpOk.still (h : CmpOk N m G Φ) (s : Still m G m' G') : CmpOk N m' G' Φ where
  size := by rw [s.gl 160 (by decide) (by decide), s.gl 161 (by decide) (by decide)]; exact h.size
  row p hp := by
    rw [s.gl 160 (by decide) (by decide)] at hp
    obtain ⟨h0, gg, tt, f, h1, h2, h3, h4⟩ := h.row p hp
    rw [s.xg, s.xe]
    exact ⟨by rw [s.gl 161 (by decide) (by decide)]; exact h0, gg, tt, f, by rw [s.term]; exact h1,
      by rw [s.term]; exact h2, h3.still (fun _ => s.we _) s.term s.inst, h4⟩
  frm e he := by
    rw [s.gl 161 (by decide) (by decide)] at he
    obtain ⟨f, h1, h2, h3, h4⟩ := h.frm e he
    refine ⟨f, h1.still (fun _ => s.we _) s.term s.inst, ?_, h3, ?_⟩
    · rw [N.same _ s.dw]; simp only [fcell, s.we]; exact h2
    · simp only [fcell, s.we, s.term, s.nd, s.ci, s.cl, N.same _ s.dw]; exact h4

@[reducible] def cmpTabs (N : Naming) (B : Judge Φ) : Tabs B where
  holds m G := CmpOk N m G Φ
  keep _ _ K _ s q _ h := h.still ⟨q.1 _ (by decide), q.1 _ (by decide), q.1 _ (by decide), q.1 _ (by decide),
    K.fixed _ (by decide), K.fixed _ (by decide), K.fixed _ (by decide), fun i h1 h2 => q.2.1 i (by omega) (by omega),
    K.ghost.term, K.ghost.inst⟩
  drop _ _ D h := by
    refine h.still ⟨D.same _ (by decide) (by decide), D.same _ (by decide) (by decide), D.same _ (by decide) (by decide),
      D.same _ (by decide) (by decide), D.same _ (by decide) (by decide), D.same _ (by decide) (by decide),
      D.same _ (by decide) (by decide), fun i h1 h2 => D.gl i (by omega) (by omega) (by omega), ?_, ?_⟩ <;> rw [D.ghost]
    · rfl
    · exact id

def Mine (m m' : Mem) : Prop := (∀ c, c ∉ .gl :: cmpCols → ∀ i, rd m' c i = rd m c i) ∧
  ∀ i < 2 ^ 32, i < 160 ∨ 176 ≤ i → rd m' .gl i = rd m .gl i

class CmpHost (N : Naming) (B : Judge Φ) [Tabs B] : Prop where
  rows : ∀ {m G}, Tabs.holds B m G → CmpOk N m G Φ
  put : ∀ {m m' G}, Core m G B → Tabs.holds B m G → Mine m m' → CmpOk N m' G Φ → Tabs.holds B m' G
  used : ∀ {m G t}, Tabs.holds B m G → t < 2 ^ 31 → Kept m t → rd m .nd t ≠ 0 → ∃ tt, G.term t = some tt
  dom : ∀ {m G t A b}, Tabs.holds B m G → G.term t = some (.lam A b) ∨ G.term t = some (.pi A b) →
    G.term (fnOf (rd m .nd t)) = some A
  letE : ∀ {m G t A v b}, Tabs.holds B m G → G.term t = some (.letE A v b) → G.term (part m t 0) = some A
  sort : ∀ {m G t t' l l'}, Tabs.holds B m G → G.term t = some (.sort l) → G.term t' = some (.sort l') →
    idxOf (rd m .nd t) = idxOf (rd m .nd t') → l = l'
  defn : ∀ {m G a c}, Tabs.holds B m G → G.name a = some c → rd m .ck (rd m .ci a) = 4 → rd m .cp (rd m .ci a) ≠ 0 →
    ∃ ps T v, Φ.decl c = some (.def ps T v) ∧ G.term (rd m .cp (rd m .ci a) - 1) = some v

variable [Tabs B] [CmpHost N B]

theorem Mine.refl (m : Mem) : Mine m m := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Mine.wr {c : Col} {i x : Nat} (h : Mine m m') (hc : c ∈ cmpCols ∨ c = .gl ∧ 160 ≤ i ∧ i < 176) :
    Mine m (wr m' c i x) := by
  refine ⟨fun c' hc' j => (rd_wr_col ?_ m' i x j).trans (h.1 c' hc' j), fun j h1 h2 => Eq.trans ?_ (h.2 j h1 h2)⟩
  · rintro rfl
    rcases hc with h | ⟨rfl, -⟩
    · exact hc' (.tail _ h)
    · exact hc' (.head _)
  · rcases hc with h | ⟨rfl, h3, h4⟩
    · exact rd_wr_col (by rintro rfl; revert h; decide) m' i x j
    · exact rd_wr_ne m' .gl x (by omega)

theorem Mine.grow (h : Mine m m') : Grow m G m' G :=
  .of_seen (fun c hc => h.1 c (by revert c; decide)) fun i hi => h.2 i (by omega) (by omega)

theorem _root_.Soulgem.R.Inv.mine (h : Inv m G B) (w : Mine m m') (hE : CmpOk N m' G Φ) (F : Nat) : Step m G B m' G F :=
  h.of_seen (fun c hc => w.1 c (by revert c; decide)) (fun i hi => w.2 i (by omega) (by omega)) (CmpHost.put h.toCore h.tabs w hE) F

structure Cells (m m' : Mem) : Prop where
  col : ∀ c ∈ [Col.xg, .xe, .we, .dw], ∀ i, rd m' c i = rd m c i
  gl : ∀ i, 160 ≤ i → i < 176 → rd m' .gl i = rd m .gl i

theorem Cells.refl (m : Mem) : Cells m m := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Cells.trans (h : Cells m m') (h' : Cells m' m'') : Cells m m'' :=
  ⟨fun c hc i => (h'.col c hc i).trans (h.col c hc i), fun i h1 h2 => (h'.gl i h1 h2).trans (h.gl i h1 h2)⟩

theorem Cells.frm {e : Nat} {f : Frm} (h : Cells m m') (K : Grow m G m' G') (hf : FrmAt m G e f) : FrmAt m' G' e f :=
  hf.still (fun _ => h.col .we (by decide) _) K.ghost.term K.ghost.inst

structure Went (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop where
  step : ∀ F, Step m G B m' G' F
  cells : Cells m m'

omit [CmpHost N B] in
theorem Went.refl (h : Inv m G B) : Went B m G m G := ⟨.refl h, .refl m⟩

omit [CmpHost N B] in
theorem Went.trans {G'' : Ghost} (h : Went B m G m' G') (h' : Went B m' G' m'' G'') : Went B m G m'' G'' :=
  ⟨fun F => (h.step F).trans (h'.step F) (Nat.le_refl _), h.cells.trans h'.cells⟩

structure Levs (N : Naming) (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop where
  linst : ∀ m G t l I ps us, Inv m G B → G.term t = some (.sort l) → rd m .nd t / 2 ^ 58 = 49 → G.inst I = some (ps, us) →
    Runs P n .linst [idxOf (rd m .nd t), I] m fun m' r => ∃ G' v, Went B m G m' G' ∧
      G'.leaf 1 r 0 = some (.sort v) ∧ LevelEq (l.subst ps us) v ∧ l.levelsIn ps
  levels : ∀ m G l I us ps ls, Inv m G B → G.list l = some us → G.inst I = some (ps, ls) →
    Runs P n .levels [l, I] m fun m' r => ∃ G' vs, Went B m G m' G' ∧ r < 2 ^ 32 ∧ us.all (·.levelsIn ps) ∧
      List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs ∧ ∀ a c, G.name a = some c → G'.con a r = some (c, vs)
  self : ∀ m G o, Inv m G B → o < 2 ^ 32 → Runs P n .self [o] m fun m' I => ∃ G' us, Went B m G m' G' ∧ I < 2 ^ 32 ∧
    G'.inst I = some (N.at_ m o, us) ∧ N.own (N.at_ m o) us
  inst : ∀ m G a l c us o, Inv m G B → G.con a l = some (c, us) → o < 2 ^ 32 →
    Runs P n .inst [o, l] m fun m' I => ∃ G', Went B m G m' G' ∧ I < 2 ^ 32 ∧ us.length = (N.at_ m o).length ∧
      G'.inst I = some (N.at_ m o, us)

end Soulgem.R.Blk
