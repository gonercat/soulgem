module

public import Soulgem.Checker.Blocks.RecMajor
public import Soulgem.Checker.Blocks.BlkBlock
public import Soulgem.Checker.Blocks.BlkPart

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

section
variable {T : Nat → Option Tree} {b : Nat → Nat}

def formDoms (T : Nat → Option Tree) (b : Nat → Nat) (f : Nat) : List Tree := (List.range (b f)).map fun j => piDom (tmAt T (b (b (f + 1) + 4 * j)))
def formClass (b : Nat → Nat) (r f : Nat) : Nat × Nat := if b (f + 4) = 1 then classOf (b (r + b (f + 5))) else (b (f + 5) + 1, b (f + 6))

theorem formAt_rec {r f : Nat} (h : b (f + 4) ≠ 0) :
    formAt T b r f = (formDoms T b f).foldr DForm.pi (.recur (formClass b r f) (argsOf (b (f + 7)) (tmAt T (b (f + 2))))) := by
  simp only [formAt, formDoms, formClass, List.foldr_map, piAt]
  congr 1
  split
  · exact absurd ‹_› h
  · rename_i h1; rw [ite_eq_left h1]
  · rw [ite_eq_right (by assumption)]

end

theorem form_fit {S : DSkel} {T i : Nat} {qs : List Name} {k : Nat × Nat} {is : List Tree} : ∀ (As : List Tree) (d : Nat),
    (As.foldr DForm.pi (.recur k is)).ReadsIn (FormReads S T i) d → (As.foldr DForm.pi (.recur k is)).LevelsIn qs →
    (∀ (j : Nat) A, As[j]? = some A → FitIn qs (i + T + S.np + (d + j)) A) ∧ ∀ x ∈ is, FitIn qs (i + T + S.np + (d + As.length)) x
  | [], d, h, h' => ⟨nofun, fun x hx => ⟨h' x hx, fun y hy => by
      rcases (h x hx).2 y hy with h | h
      · simp only [List.length_nil]; omega
      · simp only [FormReads] at h; simp only [List.length_nil]; omega⟩⟩
  | A :: As, d, h, h' => by
    obtain ⟨h1, h2⟩ := form_fit As (d + 1) h.2.2 h'.2
    refine ⟨fun j B hB => ?_, fun x hx => by rw [List.length_cons, show d + (As.length + 1) = d + 1 + As.length by omega]; exact h2 x hx⟩
    cases j with
    | zero =>
      cases hB
      refine ⟨h'.1, fun y hy => ?_⟩
      rcases h.2.1 y hy with h | h
      · omega
      · simp only [FormReads] at h; omega
    | succ j => rw [show d + (j + 1) = d + 1 + j by omega]; exact h1 j B hB

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

/-- The head is left in the local `x + 5` when `s` begins. -/
def hypP (x cd : Nat) (f t e V : Exp) (s : Stmt) : Stmt :=
  formP x cd (at' f 1) t e (L .bs f) ;; need (L .nd &(x + 1) ≺ #(2 ^ 62)) ;; varArgsP (x + 2) (argE (L .nd &(x + 1))) #0 (L .bs f) ;;
  need (.shr 58 (L .nd &(x + 3)) ≐ #48 ⋏ idxE (L .nd &(x + 3)) ≐ V ⊞ L .bs f) ;; termP (at' f 2) ;;
  args2P (x + 4) (at' f 2) (fnE (L .nd &(x + 1))) e (L .bs f) (at' f 7) ;; s

theorem bndOf_binder {cd : Nat} (h : cd = 1 ∨ cd = 2) : IsBinder (bndOf cd) := by
  rcases h with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

omit [Stat B] [Need B] in
theorem Shows.hyp (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ls : List RawLevel} {ps : List Name}
    {x cd f ev v r i a gr D : Nat} {ef et ee eV : Exp} {T : Tree} {H : Nat → Nat × Nat → List Tree → Tree → Tree} {Hd : Nat → Tree} (hk : k ≤ x) (hx : x + 7 ≤ 99)
    (hcd : cd = 1 ∨ cd = 2) (hT : G.term (et.eval m l) = some T) (hf : Val m x l ef f) (f32 : f < 2 ^ 32) (he : Val m x l ee ev) (e32 : ev < 2 ^ 32)
    (hV : Val m x l eV v) (hv : v + (a + i) + 1 = D) (hD : D < 2 ^ 40) (h4 : b (f + 4) ≠ 0)
    (hR : (formAt G.term b r f).ReadsIn (FormReads S (S.ntypes Φ rb gr) i) 0) (hL : (formAt G.term b r f).LevelsIn rb.params)
    (hF : ∃ W, Gives Φ m G ps ev rb.params ls (i + S.ntypes Φ rb gr + S.np) W ∧ ∀ {d : Nat} {t : Tree}, (∀ j, t.reads (d + j) → FormReads S (S.ntypes Φ rb gr) i j) →
      (t.instL rb.params ls).put (S.formVar Φ rb D a gr i) d = (t.instL rb.params ls).put W d)
    (hH : ∀ D is x, H D (formClass b r f) is x = .app ((Hd D).apps is) x)
    (h : ∀ l' hd, Below x l l' → G.term (l' (x + 5)) = some hd → (Written (Ann Φ) ps (Hd (D + b f)) hd →
      Written (Ann Φ) ps (S.hypAt Φ rb ls (bndOf cd) H D a gr i 0 (formAt G.term b r f)) T) → Shows P m (x + 7) s l' F) :
    Shows P m k (hypP x cd ef et ee eV s) l F := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨W, hW, hW'⟩ := hF
  rw [formAt_rec h4] at hR hL h
  obtain ⟨fa, fi⟩ := form_fit _ 0 hR hL
  have ln : (formDoms G.term b f).length = b f := by simp [formDoms]
  have vn : Val m x l (L .bs ef) (b f) := hf.cell hb
  refine .form N hI hk (by omega) hcd hT (hf.at_ hb (by omega) 1) he e32 vn (Nat.lt_trans (b32 _) (by decide)) fun l1 ds' t L1 h1 n1 e1 R => ?_
  refine .need' fun g1 => ?_
  obtain ⟨t', y, rfl, a1, a2⟩ := app_of hI h1 g1
  refine .varArgs hI (Nat.le_refl _) (T := y) (b := 0) (n := b f) (by simp only [argE, Exp.eval]; exact a2) (fun _ _ => rfl) (vn.on L1 (by omega) |>.up (by omega))
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _)) (Nat.lt_trans (b32 _) (by decide))) fun l2 y' L2 h2 e2 => ?_
  have L12 := L1.trans (L2.mono (show x ≤ x + 2 by omega))
  refine .need' fun ⟨g2, g3⟩ => .term N hI fun u hu => ?_
  obtain rfl := var_of hI h2 g2
  have q1 : l2 (x + 1) = l1 (x + 1) := L2 _ (by omega)
  have bf := b32 f
  have g3 : idxOf (rd m .nd (l2 (x + 3))) = v + b f := by
    have g3 : idxOf (rd m .nd (l2 (x + 3))) = (eV.eval m l2 + (L .bs ef).eval m l2) % 2 ^ 64 := g3
    rw [hV l2 L12, vn l2 L12] at g3; omega
  have v2 : ∀ {e : Exp} {w : Nat}, Val m x l e w → Val m (x + 4) l2 e w := fun h => (h.on L12 (Nat.le_refl _)).up (by omega)
  refine .args2 N hI (Nat.le_refl _) (by omega) (T := t') (Tg := u) (n := b (f + 7)) (dv := b f) (by simp only [fnE, Exp.eval, q1]; exact a1)
    (fun l' L => ?_) (v2 he) e32 (v2 vn) (v2 (hf.at_ hb (by omega) 7)) (Nat.lt_trans (b32 _) (by decide)) fun l3 as as' g hd L3 h5 h6 n5 e5 e6 R' => ?_
  · have w := v2 (hf.at_ hb (by omega) 2)
    rw [w l' (L.mono (by omega)), ← w l2 (.refl _ _)]; exact hu
  refine (h l3 hd (L12.trans (L3.mono (by omega))) h6 fun hh => ?_).lower (by omega)
  have eu : tmAt G.term (b (f + 2)) = u := by rw [tmAt, ← v2 (hf.at_ hb (by omega) 2) l2 (.refl _ _), hu]; rfl
  have ea : argsOf (b (f + 7)) (tmAt G.term (b (f + 2))) = as := by rw [eu, e5, ← n5, argsOf_apps]
  rw [ea] at fi hR ⊢
  simp only [Nat.zero_add] at fa fi
  have := hyp_meets (a := a) (H := H) (Hd := Hd) (bndOf_binder hcd) hH hW hW' hR fa fi (by simpa only [formDoms, hb] using R) (ln.trans n1.symm) (ln.symm ▸ R') (ln.symm ▸ hh)
  rw [e1, e6, e2, g3]
  rwa [ln, show D + b f - 1 - (a + i) = v + b f by omega] at this

end Soulgem.R.Blk
