module

public import Soulgem.Theory.Native.Cond
public import Soulgem.Theory.Native.NamesOk
public import Soulgem.Theory.Native.ShutOk
public import Soulgem.Checker.Evaluate.ApplyOk
public import Soulgem.Checker.Equality.World

/-! What the values of the two sides of a row say about the sides, and why a condition of the row holds of values. -/

@[expose] public section

namespace Soulgem.R

open Metalean Soulgem.Tree

variable {Φ : Table} {B : Blocks Φ} {m : Mem} {G : Ghost} {W : Named B}

def The (t : Tree) (_ : Named B) (s : Tree) : Prop := s = t

theorem row_same {L L' : Tree} {vs : List Nat} {as : List Tree} {a c b : Nat} (h1 : Ok (B := B) m G (Ap m G (The L) vs) a)
    (h2 : Ok (B := B) m G (Of m G a) c) (h3 : Ok (B := B) m G (Ap m G (The L') vs) b) (he : EqV m G B c b)
    (ha : List.Forall₂ (Arg m G W) vs as) (g : W.Good (L.apps as)) (g' : W.Good (L'.apps as)) : W.Same (L.apps as) (L'.apps as) := by
  obtain ⟨u, f1, r1⟩ := h1.2 W _ ⟨L, as, rfl, ha, rfl⟩ g
  obtain ⟨x, f2, r2⟩ := h2.2 W _ f1 (r1.good g)
  obtain ⟨y, f3, r3⟩ := h3.2 W _ ⟨L', as, rfl, ha, rfl⟩ g'
  exact (he.fill f2 f3 ((r1.trans r2).good g) (r3.good g')).unred₂ (r1.trans r2) r3 g g'

abbrev nums (ns : List Nat) : List Tree := ns.map Tree.num

theorem nums_closed (ns : List Nat) : ∀ a ∈ nums ns, a.Closed := by
  intro a ha; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact fun _ h => h

theorem side_at {t C : Tree} {ns vs : List Nat} {v : Nat} (ht : t.Closed ∧ t.Upto ns.length) (hC : C.Closed ∧ C.atoms = ∅)
    (hf : W.HasType (lams 0 (ns.map fun _ => nat) t) (pis 0 (ns.map fun _ => nat) C)) (hn : ∀ k, W.HasType (Tree.num k) nat)
    (hs : W.Sat (lams 0 (ns.map fun _ => nat) t))
    (hv : Ok (B := B) m G (Ap m G (The (lams 0 (ns.map fun _ => nat) t)) vs) v) (ha : List.Forall₂ (Arg m G W) vs (nums ns)) :
    ∃ s x y A, Fill m G W v s ∧ W.Sat s ∧ W.Sat (t.sub (at_ (nums ns))) ∧ W.tr s = some x ∧ W.tr (t.sub (at_ (nums ns))) = some y ∧ W.env[W.Γ] ⊢ x ≡ y : A := by
  have n0 : ∀ x ∈ ([] : List Tree), x.Closed := by simp
  have shut0 {t : Tree} (ht : t.Closed) (ρ) : t.close ρ 0 = t := close_closed ρ t 0 fun j hj => absurd hj (ht j)
  have hl : (nums ns).length = (ns.map fun _ => nat).length := by simp
  have cl := W.closed_of_tr hf.choose_spec.choose_spec.1
  have cT := W.closed_of_tr hf.choose_spec.choose_spec.2.1
  have r := lams_red (w := W.toWorld) (ns.map fun _ => nat) (us := nums ns) t [] hl n0 (nums_closed ns)
  have ty := lams_type (w := W.toWorld) (C := C) (ns.map fun _ => nat) (us := nums ns) (f := lams 0 (ns.map fun _ => nat) t) [] hl n0
    (nums_closed ns) (fun i hi => by simp [Tree.Closed, Tree.reads, Tree.Upto, Tree.atoms])
    (fun i hi => by simpa [Tree.sub] using hn _) (by rw [List.length_nil, shut0 cT]; exact hf)
  simp only [List.nil_append, List.length_nil, shut0 cl] at r ty
  rw [abs_close t 0 (by simpa using ht.2) fun j hj => absurd hj (ht.1 j)] at r
  have g : W.Good ((lams 0 (ns.map fun _ => nat) t).apps (nums ns)) := by
    obtain ⟨x, A, e1, -, h1⟩ := ty
    refine ⟨sat_apps hs fun a ha => ?_, x, A, e1, h1⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hn k).declares (by simp [Tree.atoms]), by simp [Tree.atoms]⟩
  obtain ⟨s, f, r'⟩ := hv.2 W _ ⟨_, _, rfl, ha, rfl⟩ g
  obtain ⟨z, A, e1, -, h1⟩ := ty
  obtain ⟨x, e2, h2⟩ := r'.here g.1 z A e1 h1
  obtain ⟨y, e3, h3⟩ := r.here g.1 z A e1 h1
  exact ⟨s, x, y, A, f, (r'.good g).1, (r.good g).1, e2, e3, h2.symm.trans h3⟩

theorem cond_of_row {op x y o : Nat} {c : Name} {a b C D T out : Tree} {ns vs : List Nat} (hc : G.con op 0 = some (c, []))
    (ha : a.Closed ∧ a.Upto ns.length) (hb : b.Closed ∧ b.Upto ns.length) (hC : C.Closed ∧ C.atoms = ∅) (hD : D.Closed ∧ D.atoms = ∅)
    (h1 : Shut B {Φ.home c} (lams 0 (ns.map fun _ => nat) a) (pis 0 (ns.map fun _ => nat) C))
    (h2 : Shut B {Φ.home c} (lams 0 (ns.map fun _ => nat) b) (pis 0 (ns.map fun _ => nat) D))
    (h3 : Shut B {Φ.home c} out T) (hn : ∀ k, Shut B {Φ.home c} (Tree.num k) nat)
    (hx : Ok (B := B) m G (Ap m G (The (lams 0 (ns.map fun _ => nat) a)) vs) x)
    (hy : Ok (B := B) m G (Ap m G (The (lams 0 (ns.map fun _ => nat) b)) vs) y)
    (ho : Ok (B := B) m G (The out) o) (h0 : out.atoms = ∅) (hvs : ∀ W : Named B, List.Forall₂ (Arg m G W) vs (nums ns))
    (he : Cv B ((call₂ c (a.sub (at_ (nums ns))) (b.sub (at_ (nums ns)))).consts Φ) [] (call₂ c (a.sub (at_ (nums ns))) (b.sub (at_ (nums ns)))) out) :
    Cond m G B op x y o := by
  refine ⟨hx.1, hy.1, ho.1, c, out, hc, h0, fun W hW => ?_⟩
  have dc {t A : Tree} (h : Shut B {Φ.home c} t A) : W.Sat t := h.sat hW
  have g : W.Good out := ⟨dc h3, by obtain ⟨e, A, a1, -, a2⟩ := h3 W.toWorld hW; exact ⟨e, A, a1, a2⟩⟩
  refine ⟨⟨g, ho.2 W out rfl g⟩, ?_⟩
  obtain ⟨sa, xa, ya, A, f1, s1, t1, e1, e1', r1⟩ := side_at ha hC (h1 W.toWorld hW) (fun k => hn k W.toWorld hW) (dc h1) hx (hvs W)
  obtain ⟨sb, xb, yb, D, f2, s2, t2, e2, e2', r2⟩ := side_at hb hD (h2 W.toWorld hW) (fun k => hn k W.toWorld hW) (dc h2) hy (hvs W)
  obtain ⟨A', p, q, e3, e4, r3⟩ := he W.toWorld ⟨fun z hz => hz.elim (fun hz => hz.elim (fun hz => hW z hz) (t1.1 z)) (t2.1 z), by simp⟩
  obtain ⟨k, y1, y2, k1, k2, k3, rfl⟩ := tr_call₂ e3
  cases e1'.symm.trans k2
  cases e2'.symm.trans k3
  have hE := W.builds.envWF
  have hΓ := W.ctxWF
  obtain ⟨_, _, j1, j2, -⟩ := r3.left.app_inv
  obtain ⟨_, _, j3, j4, -⟩ := j1.app_inv
  have a1 := (j3.app (r1.symm.retype hE hΓ j4)).retype hE hΓ j1
  have a2 := (a1.app (r2.symm.retype hE hΓ j2)).retype hE hΓ r3.left
  refine ⟨sa, sb, .app (.app k xa) xb, q, A', ⟨f1, s1⟩, ⟨f2, s2⟩, ?_, e4, a2.symm.trans r3⟩
  have app {f a : Tree} {f' a'} (h : W.tr f = some f') (h' : W.tr a = some a') : W.tr (.app f a) = some (.app f' a') := by
    simp only [World.tr] at h h'
    simp only [World.tr, go, h, h', Option.bind_some, Option.map_some]
  exact app (app k1 e1) e2

end Soulgem.R
