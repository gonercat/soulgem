module

public import Soulgem.Checker.Infer.InferappOk
public import Soulgem.Checker.Infer.InferOk
public import Soulgem.Checker.Infer.ProjtyOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k n I D sp t : Nat} {m : Mem} {G : Ghost}
  {E τ : Nat → Nat} {tt A : Tree} {ps : List Name} {us : List RawLevel}

variable (O : Outs0 B X)
include O

theorem infers (k : Nat) : Infers B (IP X) k := by
  have O := O.outs
  induction k using Nat.strong_induction_on with
  | _ k ih => exact {
      infer := infer_ok O ih
      typed := typed_ok O ih
      inferapp := inferapp_ok O ih
      check := check_ok O ih
      checkin := checkin_ok O ih
      lamok := lamok_ok O ih
      sort := sort_ok O ih
      letv := letv_ok O ih
      pushvar := pushvar_ok O ih
      push := push_ok O.hosts O.spares fun j _ => (O.inside j).scope
      owe := owe_ok O.hosts }

theorem check_law (hI : Inv m G B) (c : CtxOk m G 0 E τ I) (hme : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    (ht : G.term t = some tt) (hr : ∀ i, ¬ tt.reads i) (hA : A.atoms = ∅) (hrA : ∀ i, ¬ A.reads i)
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) :
    Runs (IP X) k .check [t, 1, D, sp] m fun m' _ => ∃ G', SI m G B m' G' 1 sp ∧ Stat.seen B m' G' I tt ∧
      (Owed m' G' B → Check B (tt.instL ps us) (A.instL ps us)) := by
  refine wp_mono ((infers O k).check m G t tt 0 E τ I D sp hI ht (fun i h => absurd h (hr i)) hme c hD.1 hs hsp) ?_
  rintro m' l ⟨G', S, g⟩
  refine ⟨G', S, g.1, fun o w st sA ty => ?_⟩
  have none (t : Tree) (h : ∀ i, ¬ t.reads i) (ρ) : (t.instL ps us).close ρ 0 = t.instL ps us :=
    close_none _ _ fun j hj => h j ((Tree.reads_instL _ _ _ _).mp hj)
  have p := g.2 0 (Nat.le_refl 0) o ps us (S.step.grow.ghost.inst hi) ⟨w, fun _ => .none⟩ (fun _ => .sort .zero)
    ⟨fun _ _ h => h, fun i h => absurd h (hr i)⟩ (by rw [none _ hr]; exact st)
  rw [none _ hr] at p
  have q : HasAll 0 (Cl m G A E I) ⟨w, fun _ => .none⟩ (tt.instL ps us) := p.red fun T h1 h2 => by
    obtain ⟨T', h3, h4⟩ := hD.2 _ T h1 h2
    exact ⟨T', h3.fwd S.step.grow hI.vals hD.1, h4⟩
  refine q _ ⟨ps, us, fun _ => .sort .zero, hi, fun _ _ h => h, fun i h => absurd h (hrA i), (none _ hrA _).symm⟩ sA ?_ ty
  exact below_of_atoms (Tree.atoms_instL _ _ _ hA)

end Soulgem.R
