module

public import Soulgem.Checker.Blocks.RecHyp

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

def fieldP (x cd : Nat) (cf t f gap sh W O : Exp) (s : Stmt) : Stmt :=
  need (gap ≺ #(2 ^ 16)) ;; hint x ;; need (frameIs (&x) W #0 sh (.shl 16 f ⊞ gap) #(2 ^ 31) O) ;; hypP (x + 1) cd cf t (&x) (gap ⊟ #1) s

structure FormKnown (S : DSkel) (Φ : Table) (rb : RawBlock) (gr i : Nat) (φ : DForm) : Prop where
  reads : φ.ReadsIn (FormReads S (S.ntypes Φ rb gr) i) 0
  levels : φ.LevelsIn rb.params

omit [Stat B] [Need B] in
theorem Shows.field (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name}
    {x cd f i r a gr D wv ov sv : Nat} {ef et ei eg es eW eO : Exp} {T tw : Tree} {H : Nat → Nat × Nat → List Tree → Tree → Tree} {Hd : Nat → Tree}
    (hk : k ≤ x) (hx : x + 8 ≤ 99) (hcd : cd = 1 ∨ cd = 2) (hT : G.term (et.eval m l) = some T) (ht : ∀ l', Below x l l' → et.eval m l' = et.eval m l)
    (hf : Val m x l ef f) (f32 : f < 2 ^ 32) (hi : Val m x l ei i) (i32 : i < 2 ^ 32) (hg : Val m x l eg (D - (a + i))) (hD : D < 2 ^ 40) (hai : a + i < D)
    (hs : Val m x l es sv) (hsv : sv + S.ntypes Φ rb gr = D - S.np) (hn : S.np ≤ D) (hW : Val m x l eW wv) (tW : G.term wv = some tw) (lW : tw.levelsIn ps)
    (hO : Val m x l eO ov) (hps : N.at_ m ov = ps) (hN : ∀ {us}, N.own ps us → Whole ps us) (hp : rb.params ⊆ ps)
    (h4 : b (f + 4) ≠ 0) (K : FormKnown S Φ rb gr i (formAt G.term b r f)) (hH : ∀ D is x, H D (formClass b r f) is x = .app ((Hd D).apps is) x)
    (h : ∀ l' hd, Below x l l' → G.term (l' (x + 6)) = some hd → Shows P m (x + 8) s l' (Written (Ann Φ) ps (Hd (D + b f)) hd)) :
    Shows P m k (fieldP x cd ef et ei eg es eW eO s) l
      (Written (Ann Φ) ps (S.hypAt Φ rb (selfLevels rb.params) (bndOf cd) H D a gr i 0 (formAt G.term b r f)) T) := by
  refine Shows.lower (k := x) ?_ hk
  refine .need' fun g0 => .hint (Nat.le_refl _) (by omega) fun v v32 l1 L1 e1 => .need' fun g1 => ?_
  have g0 : D - (a + i) < 2 ^ 16 := hg.now ▸ g0
  have up : ∀ {e : Exp} {w : Nat}, Val m x l e w → Val m (x + 1) l1 e w := fun h => (h.on L1 (Nat.le_refl _)).up (Nat.le_succ _)
  obtain ⟨f', Fr⟩ := frame_of N hI (ev := v) (vv := i * 2 ^ 16 + (D - (a + i))) (cv := 2 ^ 31) (kv := 0) (show (&x).eval m l1 = v from e1) (hW l1 L1) rfl (hs l1 L1)
    (by simp only [Exp.eval, hi l1 L1, hg l1 L1]; omega) rfl (hO l1 L1) tW g1
  rw [hps] at Fr
  refine .hyp (S := S) (rb := rb) (ls := selfLevels rb.params) (ps := ps) (H := H) (Hd := Hd) (a := a) (i := i) (gr := gr) (D := D) (r := r) (v := D - (a + i) - 1)
    N hI hb (Nat.le_refl _) (by omega) hcd (ht l1 L1 ▸ hT) (up hf) f32 (.loc e1 (Nat.lt_succ_self _)) v32 (fun l' L => ?_) (by omega) hD h4 K.reads K.levels
    (Fr.form hN lW hp (by omega) g0 hn hsv _) hH fun l' hd L h6 imp => (h l' hd (L1.trans (L.mono (Nat.le_succ _))) h6).weaken imp
  simp only [Exp.eval, up hg l' L]; omega

def _root_.Soulgem.DForm.recurs : DForm → Bool
  | .const => false
  | _ => true

def recsTo (φs : List DForm) (j : Nat) : List (DForm × Nat) := (φs.take j).zipIdx.filter fun x => DForm.recurs x.1
def recsFrom (φs : List DForm) (j : Nat) : List (DForm × Nat) := (φs.zipIdx.drop j).filter fun x => DForm.recurs x.1

theorem recs_eq {S : DSkel} {k : Nat × Nat} {c : Nat} : S.recFields k c = (S.formsAt k c).zipIdx.filter fun x => DForm.recurs x.1 := by
  rw [DSkel.recFields]; refine List.filter_congr fun x _ => ?_
  rcases x with ⟨_ | _ | _, _⟩ <;> rfl

theorem recsTo_succ {φs : List DForm} {j : Nat} {φ : DForm} (h : φs[j]? = some φ) :
    recsTo φs (j + 1) = recsTo φs j ++ if DForm.recurs φ then [(φ, j)] else [] := by
  have hj := (List.getElem?_eq_some_iff.mp h).1
  have e : φs.take (j + 1) = φs.take j ++ [φ] := by rw [List.take_add_one, h]; rfl
  rw [recsTo, e, List.zipIdx_append, List.filter_append]
  congr 1
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), List.zipIdx_singleton, Nat.zero_add, List.filter_cons, List.filter_nil]

theorem recsFrom_eq {φs : List DForm} {j : Nat} {φ : DForm} (h : φs[j]? = some φ) :
    recsFrom φs j = (if DForm.recurs φ then [(φ, j)] else []) ++ recsFrom φs (j + 1) := by
  have h1 : φs.zipIdx[j]? = some (φ, j) := by rw [List.getElem?_zipIdx, h]; simp
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
  rw [recsFrom, recsFrom, List.drop_eq_getElem_cons h2, h3, List.filter_cons]
  split <;> rfl

theorem recurs_formAt {T : Nat → Option Tree} {r f : Nat} (h : formAt T b r f = .const ∨ (formAt T b r f).Rec) :
    DForm.recurs (formAt T b r f) = true ↔ b (f + 4) ≠ 0 := by
  by_cases h4 : b (f + 4) = 0
  · have e : formAt T b r f = (formDoms T b f).foldr DForm.pi .const := by simp only [formAt, formDoms, List.foldr_map, piAt, h4]
    have : ∀ As : List Tree, As.foldr DForm.pi .const = .const ∨ (As.foldr DForm.pi .const).Rec → As.foldr DForm.pi .const = .const := by
      rintro As (h | h)
      · exact h
      · exfalso; revert h; induction As with
        | nil => exact id
        | cons A As ih => exact ih
    rw [e] at h ⊢
    rw [this _ h]; simp [DForm.recurs, h4]
  · rw [formAt_rec h4]
    refine ⟨fun _ => h4, fun _ => ?_⟩
    cases formDoms T b f <;> rfl

def HypsAre (Φ : Table) (S : DSkel) (rb : RawBlock) (ps : List Name) (c : Tree → Tree → Tree) (H : Nat → Nat × Nat → List Tree → Tree → Tree) (a gr : Nat)
    (D : Nat → Nat) (L : List (DForm × Nat)) (hs : List Tree) : Prop :=
  hs.length = L.length ∧ ∀ (j : Nat) x y, L[j]? = some x → hs[j]? = some y → Written (Ann Φ) ps (S.hypAt Φ rb (selfLevels rb.params) c H (D j) a gr x.2 0 x.1) y

theorem HypsAre.snoc {S : DSkel} {rb : RawBlock} {ps : List Name} {c H a gr D L hs x y} (h : HypsAre Φ S rb ps c H a gr D L hs)
    (h' : Written (Ann Φ) ps (S.hypAt Φ rb (selfLevels rb.params) c H (D hs.length) a gr x.2 0 x.1) y) : HypsAre Φ S rb ps c H a gr D (L ++ [x]) (hs ++ [y]) := by
  refine ⟨by simp [h.1], fun j x' y' h1 h2 => ?_⟩
  rcases getElem?_snoc h1 with h1 | ⟨h1, rfl⟩
  · rcases getElem?_snoc h2 with h2 | ⟨h2, rfl⟩
    · exact h.2 j x' y' h1 h2
    · have := (List.getElem?_eq_some_iff.mp h1).1; have := h.1; omega
  · rcases getElem?_snoc h2 with h2 | ⟨h3, h4⟩
    · have := (List.getElem?_eq_some_iff.mp h2).1; have := h.1; omega
    · subst h3 h4; exact h'

theorem HypsAre.cons {S : DSkel} {rb : RawBlock} {ps : List Name} {c H a gr E L hs x y} (h : HypsAre Φ S rb ps c H a gr (fun _ => E) L hs)
    (h' : Written (Ann Φ) ps (S.hypAt Φ rb (selfLevels rb.params) c H E a gr x.2 0 x.1) y) : HypsAre Φ S rb ps c H a gr (fun _ => E) (x :: L) (y :: hs) := by
  refine ⟨by simp [h.1], fun j x' y' h1 h2 => ?_⟩
  cases j with
  | zero => cases h1; cases h2; exact h'
  | succ j => exact h.2 j x' y' h1 h2

/-- The next term is left in `x + 1`, the number of binders in `x + 2`. -/
def hypsUpP (x : Nat) (c t nf sh W O : Exp) (s : Stmt) : Stmt :=
  x + 1 ≔ t ;; x + 2 ≔ #0 ;; upto x nf (x + 3 ≔ L .bs (at' c 2 ⊞ &x) ;; when (.not (at' (&(x + 3)) 4 ≐ #0)) (
    need (.shr 62 (L .nd &(x + 1)) ≐ #2) ;; fieldP (x + 4) 2 (&(x + 3)) (fnE (L .nd &(x + 1))) (&x) (nf ⊞ &(x + 2) ⊟ &x) (sh ⊞ &(x + 2)) W O s ;;
    x + 1 ≔ argE (L .nd &(x + 1)) ;; x + 2 ≔ &(x + 2) ⊞ #1))

/-- What is left is in `x + 1`. -/
def hypsDownP (x : Nat) (c t nf sh W O : Exp) (s : Stmt) : Stmt :=
  x + 1 ≔ t ;; x ≔ nf ;; .loop (.not (&x ≐ #0)) (x ≔ &x ⊟ #1 ;; x + 3 ≔ L .bs (at' c 2 ⊞ &x) ;; when (.not (at' (&(x + 3)) 4 ≐ #0)) (
    need (L .nd &(x + 1) ≺ #(2 ^ 62)) ;; fieldP (x + 4) 1 (&(x + 3)) (argE (L .nd &(x + 1))) (&x) (nf ⊟ &x) sh W O s ;; x + 1 ≔ fnE (L .nd &(x + 1))))

structure FieldsKnown (S : DSkel) (Φ : Table) (rb : RawBlock) (T : Nat → Option Tree) (b : Nat → Nat) (kk : Nat × Nat) (ci c : Nat) : Prop where
  forms : S.formsAt kk ci = ctorForms T b c
  kind : ∀ i < b c, let φ := formAt T b (b (c + 4)) (b (b (c + 2) + i)); φ = .const ∨ φ.Rec
  known : ∀ i < b c, FormKnown S Φ rb kk.1 i (formAt T b (b (c + 4)) (b (b (c + 2) + i)))

theorem FieldsKnown.at_ {S : DSkel} {rb : RawBlock} {T : Nat → Option Tree} {kk : Nat × Nat} {ci c i : Nat} (h : FieldsKnown S Φ rb T b kk ci c) (hi : i < b c) :
    (S.formsAt kk ci)[i]? = some (formAt T b (b (c + 4)) (b (b (c + 2) + i))) := by
  rw [h.forms, ctorForms, List.getElem?_map, List.getElem?_range hi]; rfl

section
variable (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name}
    {x c a wv ov sv ci : Nat} {kk : Nat × Nat} {ec et en es eW eO : Exp} {T tw : Tree} {H : Nat → Nat × Nat → List Tree → Tree → Tree}
    {Hd : Nat → Nat × Nat → Tree} (hx : x + 12 ≤ 99) (hT : G.term (et.eval m l) = some T) (K : FieldsKnown S Φ rb G.term b kk ci c)
    (hc : Val m x l ec c) (c32 : c < 2 ^ 41) (hn : Val m x l en (b c)) (ha : a < 2 ^ 38) (hs : Val m x l es sv)
    (hsv : sv + S.ntypes Φ rb kk.1 = a + b c - S.np) (hnp : S.np ≤ a)
    (hW : Val m x l eW wv) (tW : G.term wv = some tw) (lW : tw.levelsIn ps) (hO : Val m x l eO ov) (hps : N.at_ m ov = ps)
    (hN : ∀ {us}, N.own ps us → Whole ps us) (hp : rb.params ⊆ ps) (hH : ∀ D k is x, H D k is x = .app ((Hd D k).apps is) x)
include N hI hb hx hT K hc c32 hn ha hs hsv hnp hW tW lW hO hps hN hp hH

omit [Stat B] [Need B] in
theorem Shows.hypsUp {s' : Stmt} (hk : k ≤ x)
    (hh : ∀ i < b c, ∀ j ≤ i, ∀ l' hd, Below x l l' → l' (x + 2) = j → l' (x + 3) = b (b (c + 2) + i) → b (b (b (c + 2) + i) + 4) ≠ 0 →
      G.term (l' (x + 10)) = some hd → Shows P m (x + 12) s l' (Written (Ann Φ) ps
        (Hd (a + b c + j + b (b (b (c + 2) + i))) (formClass b (b (c + 4)) (b (b (c + 2) + i)))) hd))
    (h : ∀ l' e hs', Below x l l' → G.term (l' (x + 1)) = some e → l' (x + 2) = hs'.length → T = chain .pi hs' e →
      HypsAre Φ S rb ps .pi H a kk.1 (fun j => a + b c + j) (S.recFields kk ci) hs' → Shows P m (x + 3) s' l' F) :
    Shows P m k (hypsUpP x ec et en es eW eO s ;; s') l F := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have nf32 := b32 c
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_upto (k := b c) (fun j l' => Below x l l' ∧ ∃ hs' e, G.term (l' (x + 1)) = some e ∧ l' (x + 2) = hs'.length ∧
    hs'.length ≤ j ∧ T = chain .pi hs' e ∧ HypsAre Φ S rb ps .pi H a kk.1 (fun j => a + b c + j) (recsTo (S.formsAt kk ci) j) hs') ?_ (by omega)
    (fun j l' h _ => hn l' h.1) ?_ ?_)))))
  · exact ⟨.trans (.set (by omega)) (.trans (.set (by omega)) (.set (Nat.le_refl _))), [], T, by simpa [set] using hT, by simp [set, Exp.eval], Nat.le_refl _, rfl,
      by simp [recsTo], nofun⟩
  · rintro fu' - i hi l1 ⟨L1, hs', e, h1, h2, h3, h4, h5⟩ hi'
    have fi := K.at_ hi
    have kd := recurs_formAt (K.kind i hi)
    obtain ⟨f, hf⟩ : ∃ f, f = b (b (c + 2) + i) := ⟨_, rfl⟩
    have f32 : f < 2 ^ 32 := hf ▸ b32 _
    have b2 := b32 (c + 2)
    refine wp_seq (wp_set ?_)
    have ef : (L .bs (at' ec 2 ⊞ &x) : Exp).eval m l1 = f := by
      have := (hc.at_ hb (by omega) 2) l1 L1
      simp only [Exp.eval, hi'] at this ⊢; rw [this, hb, Nat.mod_eq_of_lt (by omega), hf]
    rw [ef]; rw [← hf] at fi kd
    generalize hl2 : set l1 (x + 3) f = l2
    have L2 : Below (x + 3) l1 l2 := hl2 ▸ .set (Nat.le_refl _)
    have e3 : l2 (x + 3) = f := by rw [← hl2]; simp [set]
    have L02 : Below x l l2 := L1.trans (L2.mono (by omega))
    have v3 : Val m (x + 4) l2 (&(x + 3)) f := .loc e3 (by omega)
    have c4 : (at' (&(x + 3)) 4 : Exp).eval m l2 = b (f + 4) := (v3.at_ hb (by omega) 4).now
    refine wp_when (fun g => ?_) fun g => ?_
    · have g2 : ¬ (at' (&(x + 3)) 4 : Exp).eval m l2 = 0 := g
      rw [c4] at g2
      refine wp_seq (wp_need fun g1 => wp_seq ?_)
      have q1 : l2 (x + 1) = l1 (x + 1) := L2 _ (by omega)
      have q2 : l2 (x + 2) = hs'.length := (L2 _ (by omega)).trans h2
      have q0 : l2 x = i := (L2 _ (by omega)).trans hi'
      rw [← q1] at h1
      obtain ⟨A, e', rfl, a1, a2⟩ := binder_of N hI h1 (.inr rfl) g1
      have up : ∀ {e : Exp} {w : Nat}, Val m x l e w → Val m (x + 4) l2 e w := fun h => (h.on L02 (Nat.le_refl _)).up (by omega)
      refine wp_mono (Shows.field (k := x + 4) (S := S) (rb := rb) (ps := ps) (H := H) (Hd := fun D => Hd D (formClass b (b (c + 4)) f)) (a := a) (gr := kk.1)
        (D := a + b c + hs'.length) (sv := sv + hs'.length) (cd := 2) N hI hb (Nat.le_refl _) (by omega) (.inr rfl) (T := A) (show G.term ((fnE (L .nd &(x + 1))).eval m l2) = some A from a1)
        (fun l' L => by simp only [fnE, Exp.eval, L (x + 1) (by omega)]) v3 f32 (.loc q0 (by omega)) (by omega)
        (fun l' L => ?_) (by omega) (by omega) (fun l' L => ?_) (by omega) (by omega) (up hW) tW lW (up hO) hps hN hp g2 (hf ▸ K.known i hi)
        (fun _ _ _ => hH ..) (fun l3 hd L3 h6 => ?_) fu') ?_
      · simp only [Exp.eval, up hn l' L, L (x + 2) (by omega), L x (by omega), q2, q0]; omega
      · simp only [Exp.eval, up hs l' L, L (x + 2) (by omega), q2]; omega
      · subst hf; exact hh i hi _ h3 l3 hd (L02.trans (L3.mono (by omega))) ((L3 _ (by omega)).trans q2) ((L3 _ (by omega)).trans e3) g2 h6
      rintro m l3 ⟨rfl, L3, w⟩
      have p1 : l3 (x + 1) = l2 (x + 1) := L3 _ (by omega)
      have p2 : l3 (x + 2) = hs'.length := (L3 _ (by omega)).trans q2
      refine wp_seq (wp_set (wp_set ⟨rfl, ?_, ?_, hs' ++ [A], e', ?_, ?_, ?_, ?_, ?_⟩))
      · simp only [set, show x ≠ x + 1 by omega, show x ≠ x + 2 by omega, ite_false]; exact (L3 _ (by omega)).trans q0
      · exact L02.trans ((L3.mono (by omega)).trans (.trans (.set (by omega)) (.trans (.set (by omega)) (.set (Nat.le_refl _)))))
      · simp only [set, show x + 1 ≠ x by omega, show x + 1 ≠ x + 2 by omega, ite_false, ite_true, argE, Exp.eval, p1]; exact a2
      · simp only [set, show x + 2 ≠ x by omega, show x + 2 ≠ x + 1 by omega, ite_false, ite_true, Exp.eval, p2, List.length_append, List.length_singleton]; omega
      · simp; omega
      · rw [h4]; exact chain_snoc
      · rw [recsTo_succ fi, ite_eq_left (kd.mpr g2)]; exact h5.snoc w
    · have g2 : (at' (&(x + 3)) 4 : Exp).eval m l2 = 0 := Classical.not_not.mp g
      rw [c4] at g2
      refine ⟨rfl, (L2 _ (by omega)).trans hi', L02.trans (.set (Nat.le_refl _)), hs', e, ?_, ?_, Nat.le_succ_of_le h3, h4, ?_⟩
      · simp only [set, show x + 1 ≠ x by omega, ite_false]; rw [L2 _ (by omega)]; exact h1
      · simp only [set, show x + 2 ≠ x by omega, ite_false]; exact (L2 _ (by omega)).trans h2
      · rw [recsTo_succ fi, ite_eq_right (fun h => kd.mp h g2), List.append_nil]; exact h5
  · rintro l1 ⟨L1, hs', e, h1, h2, h3, h4, h5⟩ -
    have el : (S.formsAt kk ci).length = b c := by rw [K.forms]; simp [ctorForms]
    rw [recsTo, List.take_of_length_le (Nat.le_of_eq el), ← recs_eq] at h5
    refine wp_mono (h l1 e hs' L1 h1 h2 h4 h5 fu) ?_
    rintro _ l2 ⟨rfl, L2, w⟩
    exact ⟨rfl, (L1.mono hk).trans (L2.mono (by omega)), w⟩

omit [Stat B] [Need B] in
theorem Shows.hypsDown {s' : Stmt} (hk : k ≤ x)
    (hh : ∀ i < b c, ∀ l' hd, Below x l l' → l' (x + 3) = b (b (c + 2) + i) → b (b (b (c + 2) + i) + 4) ≠ 0 →
      G.term (l' (x + 10)) = some hd → Shows P m (x + 12) s l' (Written (Ann Φ) ps
        (Hd (a + b c + b (b (b (c + 2) + i))) (formClass b (b (c + 4)) (b (b (c + 2) + i)))) hd))
    (h : ∀ l' e hs', Below x l l' → G.term (l' (x + 1)) = some e → T = e.apps hs' →
      HypsAre Φ S rb ps .lam H a kk.1 (fun _ => a + b c) (S.recFields kk ci) hs' → Shows P m (x + 3) s' l' F) :
    Shows P m k (hypsDownP x ec et en es eW eO s ;; s') l F := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have nf32 := b32 c
  have el : (S.formsAt kk ci).length = b c := by rw [K.forms]; simp [ctorForms]
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Below x l l' ∧ l' x ≤ b c ∧ ∃ hs' e, G.term (l' (x + 1)) = some e ∧
    T = e.apps hs' ∧ HypsAre Φ S rb ps .lam H a kk.1 (fun _ => a + b c) (recsFrom (S.formsAt kk ci) (l' x)) hs') ?_ ?_ ?_)))))
  · have q : en.eval m (set l (x + 1) (et.eval m l)) = b c := hn _ (.set (by omega))
    rw [q]
    refine ⟨rfl, .trans (.set (by omega)) (.set (Nat.le_refl _)), by simp [set], [], T, by simpa [set] using hT, rfl, ?_, nofun⟩
    simp [set, recsFrom, List.drop_eq_nil_of_le, el]
  · rintro fu' - m l1 ⟨rfl, L1, le, hs', e, h1, h4, h5⟩ g0
    have g0 : ¬ l1 x = 0 := g0
    obtain ⟨i, hi'⟩ : ∃ i, l1 x = i + 1 := ⟨l1 x - 1, by omega⟩
    rw [hi'] at h5 le
    have hi : i < b c := le
    have fi := K.at_ hi
    have kd := recurs_formAt (K.kind i hi)
    obtain ⟨f, hf⟩ : ∃ f, f = b (b (c + 2) + i) := ⟨_, rfl⟩
    have f32 : f < 2 ^ 32 := hf ▸ b32 _
    have b2 := b32 (c + 2)
    refine wp_seq (wp_set (wp_seq (wp_set ?_)))
    have e0 : (&x ⊟ #1 : Exp).eval m l1 = i := by simp only [Exp.eval, hi']; omega
    rw [e0]
    have L1' : Below x l (set l1 x i) := L1.trans (.set (Nat.le_refl _))
    have ef : (L .bs (at' ec 2 ⊞ &x) : Exp).eval m (set l1 x i) = f := by
      have := (hc.at_ hb (by omega) 2) _ L1'
      simp only [Exp.eval] at this ⊢; rw [this, hb, show set l1 x i x = i by simp [set], Nat.mod_eq_of_lt (by omega), hf]
    rw [ef]
    rw [← hf] at fi kd
    generalize hl2 : set (set l1 x i) (x + 3) f = l2
    have e3 : l2 (x + 3) = f := by rw [← hl2]; simp [set]
    have q0 : l2 x = i := by rw [← hl2]; simp [set]
    have q1 : l2 (x + 1) = l1 (x + 1) := by rw [← hl2]; simp [set]
    have L02 : Below x l l2 := hl2 ▸ L1'.trans (.set (by omega))
    have v3 : Val m (x + 4) l2 (&(x + 3)) f := .loc e3 (by omega)
    have c4 : (at' (&(x + 3)) 4 : Exp).eval m l2 = b (f + 4) := (v3.at_ hb (by omega) 4).now
    rw [← q1] at h1
    refine wp_when (fun g => ?_) fun g => ?_
    · have g2 : ¬ (at' (&(x + 3)) 4 : Exp).eval m l2 = 0 := g
      rw [c4] at g2
      refine wp_seq (wp_need fun g1 => wp_seq ?_)
      obtain ⟨e', A, rfl, a1, a2⟩ := app_of hI h1 g1
      have up : ∀ {e : Exp} {w : Nat}, Val m x l e w → Val m (x + 4) l2 e w := fun h => (h.on L02 (Nat.le_refl _)).up (by omega)
      refine wp_mono (Shows.field (k := x + 4) (S := S) (rb := rb) (ps := ps) (H := H) (Hd := fun D => Hd D (formClass b (b (c + 4)) f)) (a := a) (gr := kk.1)
        (D := a + b c) (cd := 1) N hI hb (Nat.le_refl _) (by omega) (.inl rfl) (T := A) (show G.term ((argE (L .nd &(x + 1))).eval m l2) = some A from a2)
        (fun l' L => by simp only [argE, Exp.eval, L (x + 1) (by omega)]) v3 f32 (.loc q0 (by omega)) (by omega)
        (fun l' L => ?_) (by omega) (by omega) (up hs) hsv (by omega) (up hW) tW lW (up hO) hps hN hp g2 (hf ▸ K.known i hi)
        (fun _ _ _ => hH ..) (fun l3 hd L3 h6 => ?_) fu') ?_
      · simp only [Exp.eval, up hn l' L, L x (by omega), q0]; omega
      · subst hf; exact hh i hi l3 hd (L02.trans (L3.mono (by omega))) ((L3 _ (by omega)).trans e3) g2 h6
      rintro m l3 ⟨rfl, L3, w⟩
      have p1 : l3 (x + 1) = l2 (x + 1) := L3 _ (by omega)
      have p0 : l3 x = i := (L3 _ (by omega)).trans q0
      refine wp_set ⟨rfl, L02.trans ((L3.mono (by omega)).trans (.set (by omega))), ?_, A :: hs', e', ?_, h4, ?_⟩
      · simp only [set, show x ≠ x + 1 by omega, ite_false, p0]; omega
      · simp only [set, ite_true, fnE, Exp.eval, p1]; exact a1
      · simp only [set, show x ≠ x + 1 by omega, ite_false, p0]
        rw [recsFrom_eq fi, ite_eq_left (kd.mpr g2)]; exact h5.cons w
    · have g2 : (at' (&(x + 3)) 4 : Exp).eval m l2 = 0 := Classical.not_not.mp g
      rw [c4] at g2
      refine ⟨rfl, L02, by omega, hs', e, h1, h4, ?_⟩
      rw [q0, recsFrom_eq fi, ite_eq_right (fun h => kd.mp h g2), List.nil_append]; exact h5
  · rintro _ l1 ⟨rfl, L1, -, hs', e, h1, h4, h5⟩ g
    have g : l1 x = 0 := Classical.not_not.mp g
    rw [g, recsFrom, List.drop_zero, ← recs_eq] at h5
    refine wp_mono (h l1 e hs' L1 h1 h4 h5 fu) ?_
    rintro _ l2 ⟨rfl, L2, w⟩
    exact ⟨rfl, (L1.mono hk).trans (L2.mono (by omega)), w⟩

end

end Soulgem.R.Blk
