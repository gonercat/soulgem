module

public import Soulgem.Checker.Blocks.RecGroup
public import Soulgem.Theory.Blocks.Stored

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

/-- Locals 1 to 17 for one class: 1 parameters, 2 classes, 3 binders before the indices, 4 recursor level names, 8
classes before each group, 12 13 constant of the group with and without its 14 parameters, 15 types before the fields,
16 indices, 17 class number. -/
structure Env (N : Naming) (Φ : Table) (m : Mem) (G : Ghost) (S : DSkel) (rb : RawBlock) (ps : List Name) (b : Nat → Nat) (kk : Nat × Nat) (l : Loc) : Prop where
  np : l 1 = S.np
  nc : l 2 = (S.classes Φ rb).length
  nb : l 3 = S.nbefore Φ rb
  names : N.at_ m (l 4) = ps
  off : ∀ k ∈ S.classes Φ rb, b (l 8 + k.1) + k.2 = (S.classes Φ rb).idxOf k ∧ b (l 8 + k.1) < 2 ^ 32
  off32 : l 8 < 2 ^ 32
  group : GroupKnown Φ G S rb ps kk.1 (l 12) (l 13) (l 14)
  ntypes : l 15 = S.ntypes Φ rb kk.1
  nidx : l 16 = (S.typeAt Φ rb kk).nindices
  idx : l 17 = (S.classes Φ rb).idxOf kk
  mem : kk ∈ S.classes Φ rb
  few : S.nbefore Φ rb < 2 ^ 34 ∧ S.ntypes Φ rb kk.1 ≤ (S.classes Φ rb).length ∧ (S.typeAt Φ rb kk).nindices < 2 ^ 32 ∧ l 14 < 2 ^ 32
  insts : S.InstsOK Φ rb
  own : ∀ {us}, N.own ps us → Whole ps us
  sub : rb.params ⊆ ps

theorem Env.below {N : Naming} {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat} (h : Env N Φ m G S rb ps b kk l) (L : Below 18 l l') :
    Env N Φ m G S rb ps b kk l' := by
  have e : ∀ i < 18, l' i = l i := L
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  constructor <;> (try simp only [e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 8 (by decide), e 12 (by decide), e 13 (by decide), e 14 (by decide),
    e 15 (by decide), e 16 (by decide), e 17 (by decide)]) <;> assumption

structure CtorKnown (Φ : Table) (m : Mem) (G : Ghost) (S : DSkel) (rb : RawBlock) (b : Nat → Nat) (n : Nat) (kk : Nat × Nat) (ci c : Nat) (q : Ctor) : Prop where
  get : (S.ctorsAt Φ rb kk).getD ci default = q
  name : G.name (gcAt m (b (c + 12)) 0) = some q.name
  type : G.term (gcAt m (b (c + 12)) 6) = some q.type
  nf : q.nfields = b c
  params : q.params = (S.record Φ rb kk.1).params
  nparams : (S.record Φ rb kk.1).nparams = n
  fit : FitIn q.params n ((S.record Φ rb kk.1).rest q.type)
  fields : FieldsKnown S Φ rb G.term b kk ci c

section
variable (N : Naming) [CmpHost N B] [NameHost N B] {S : DSkel} {rb : RawBlock} {ps qs : List Name} {kk : Nat × Nat} {D e x : Nat} {es : Exp}

omit [Stat B] [Need B] in
theorem Env.count {N : Naming} (E : Env N Φ m G S rb ps b kk l) (hD : S.np ≤ D) : (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params.length = l 14 := by
  have e1 := S.groupAt_lift (Φ := Φ) (b := rb) (ls := selfLevels rb.params) E.insts (Nat.le_refl _) (D - S.np) kk.1
  rw [Nat.add_sub_cancel' hD] at e1
  rw [e1, List.length_map]; exact E.group.count

variable (hI : Inv m G B) (E : Env N Φ m G S rb ps b kk l) (L : Below 18 l l')
include hI E L

omit [Stat B] [Need B] in
theorem Env.rest (hD : S.np ≤ D) (hq : qs = (S.record Φ rb kk.1).params) (he : l' x = e) (hs : es.eval m l' = D - S.np)
    (h : (frameIs (&x) (&12) (&14) es #0 (&13) (&4)).holds m l') : Gives Φ m G ps e qs (S.groupAt Φ rb (selfLevels rb.params) D kk.1).levels
      (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params.length (argsAt (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params) := by
  have C := E.group
  obtain ⟨a, ha⟩ := C.head
  obtain ⟨c, T, cv1, cv2⟩ := C.const
  have lv := (DSkel.groupAt_levels (S := S) (Φ := Φ) (b := rb) (ls := selfLevels rb.params) D S.np kk.1).1
  obtain ⟨f, F⟩ := frame_of N hI (e := &x) (w := &12) (kk := &14) (c := &13) (o := &4) (vv := 0) he (L 12 (by decide)) (L 14 (by decide)) hs rfl (L 13 (by decide)) (L 4 (by decide)) ha h
  rw [E.names, ← C.count] at F
  exact F.rest E.own E.insts hD C.ne (lv ▸ cv1) (hq ▸ cv2) (C.level D) (C.levels_at a)

omit [Stat B] [Need B] in
theorem Env.target {nf h' : Nat} {em : Exp} (hD : S.np ≤ D) (hq : qs = (S.record Φ rb kk.1).params) (h16 : h' < 2 ^ 16) (he : l' x = e)
    (hs : es.eval m l' = D - S.np + (nf + h')) (hm : em.eval m l' = nf * 2 ^ 16 + h') (h : (frameIs (&x) (&12) (&14) es em (&13) (&4)).holds m l') :
    Gives Φ m G ps e qs (S.groupAt Φ rb (selfLevels rb.params) D kk.1).levels ((S.groupAt Φ rb (selfLevels rb.params) D kk.1).params.length + nf)
      fun i => if i < nf then .bvar (i + h') else (argsAt (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params (i - nf)).lift (nf + h') 0 := by
  have C := E.group
  obtain ⟨a, ha⟩ := C.head
  obtain ⟨c, T, cv1, cv2⟩ := C.const
  have lv := (DSkel.groupAt_levels (S := S) (Φ := Φ) (b := rb) (ls := selfLevels rb.params) D S.np kk.1).1
  obtain ⟨f, F⟩ := frame_of N hI (e := &x) (w := &12) (kk := &14) (c := &13) (o := &4) he (L 12 (by decide)) (L 14 (by decide)) hs hm (L 13 (by decide)) (L 4 (by decide)) ha h
  rw [E.names, ← C.count] at F
  exact F.target h16 E.own E.insts hD C.ne (lv ▸ cv1) (hq ▸ cv2) (C.level D) (C.levels_at a)

omit [Stat B] [Need B] in
theorem Env.lifted {c : Name} {t : Tree} (D' : Nat) (hD : S.np ≤ D) (he : l' x = e) (hs : es.eval m l' = D - S.np)
    (h : (frameIs (&x) (&12) #0 es #0 #(2 ^ 31) (&4)).holds m l') (r : RowIs Φ m G e 0 (atGroup S Φ rb kk.1 c) t) : Written (Ann Φ) ps
      ((Tree.const c (S.groupAt Φ rb (selfLevels rb.params) D' kk.1).levels).apps (S.groupAt Φ rb (selfLevels rb.params) D kk.1).params) t := by
  have C := E.group
  obtain ⟨a, ha⟩ := C.head
  obtain ⟨f, F⟩ := frame_of N hI (e := &x) (w := &12) (kk := #0) (mv := #0) (c := #(2 ^ 31)) (o := &4) (kv := 0) (vv := 0) (cv := 2 ^ 31) he (L 12 (by decide)) rfl hs rfl rfl (L 4 (by decide)) ha h
  rw [E.names] at F
  rw [(DSkel.groupAt_levels (S := S) (Φ := Φ) (b := rb) (ls := selfLevels rb.params) D' D kk.1).1]
  exact C.lifted F E.own (C.levels_at a) E.insts (by omega) r

end

def alongP (x cd : Nat) (t D N : Exp) : Stmt :=
  x + 1 ≔ t ;; upto x N (need (.shr 62 (L .nd &(x + 1)) ≐ #cd ⋏ fnE (L .nd &(x + 1)) ≐ L .bs (D ⊞ &x)) ;; x + 1 ≔ argE (L .nd &(x + 1)))

omit [Stat B] [Need B] in
theorem Shows.along (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {x cd D n : Nat} {et eD eN : Exp} {T : Tree} (hk : k ≤ x)
    (hcd : cd = 1 ∨ cd = 2) (hT : G.term (et.eval m l) = some T) (hD : Val m x l eD D) (hN : Val m x l eN n) (hn : D + n < 2 ^ 62)
    (h : ∀ l' e, Below x l l' → G.term (l' (x + 1)) = some e → T = chain (bndOf cd) (termsAt G.term b D n) e → Shows P m (x + 2) s l' F) :
    Shows P m k (alongP x cd et eD eN ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_upto (k := n) (fun j l' => Below x l l' ∧ ∃ e, G.term (l' (x + 1)) = some e ∧
    T = chain (bndOf cd) (termsAt G.term b D j) e) ?_ (by omega) (fun j l' h _ => hN l' h.1) ?_ ?_)))
  · exact ⟨.trans (.set (by omega)) (.set (Nat.le_refl _)), T, by simpa [set] using hT, rfl⟩
  · rintro _ - j hj l' ⟨L, e, h1, h2⟩ hi
    refine wp_seq (wp_need fun ⟨g1, g2⟩ => ?_)
    obtain ⟨A, e', rfl, a1, a2⟩ := binder_of N hI h1 hcd g1
    have g2 : fnOf (rd m .nd (l' (x + 1))) = rd m .bs ((eD.eval m l' + l' x) % 2 ^ 64) := g2
    rw [hD l' L, hi, Nat.mod_eq_of_lt (by omega), hb] at g2
    refine wp_set ⟨rfl, ?_, L.trans (.trans (.set (by omega)) (.set (Nat.le_refl _))), e', ?_, ?_⟩
    · simp only [set, show x ≠ x + 1 by omega, ite_false]; exact hi
    · simp only [set, show x + 1 ≠ x by omega, ite_false, ite_true, argE, Exp.eval]; exact a2
    · rw [h2, termsAt_succ, ← g2, a1]; exact chain_snoc
  · rintro l' ⟨L, e, h1, h2⟩ -
    refine wp_mono (h l' e L h1 h2 fu) ?_
    rintro _ l2 ⟨rfl, L2, w⟩
    exact ⟨rfl, (L.mono hk).trans (L2.mono (by omega)), w⟩

def formClassP (y : Nat) (c f : Exp) : Stmt :=
  .ite (at' f 4 ≐ #1) (y ≔ L .bs (at' c 4 ⊞ at' f 5) ;; need (.not (&y ≺ #(2 ^ 16))) ;; y ≔ L .bs (&8 ⊞ (.shr 16 &y ⊟ #1)) ⊞ .low 16 &y)
    (y ≔ L .bs (&8 ⊞ at' f 5 ⊞ #1) ⊞ at' f 6)

omit [Stat B] [Need B] in
theorem Shows.formClass {N : Naming} {S : DSkel} {rb : RawBlock} {ps : List Name} {kk : Nat × Nat} (E : Env N Φ m G S rb ps b kk l) (hb : ∀ i, rd m .bs i = b i)
    {y c f : Nat} {ec ef : Exp} (hy : 18 ≤ y) (hc : Val m y l ec c) (c32 : c < 2 ^ 41) (hf : Val m y l ef f) (f32 : f < 2 ^ 41)
    (hm : Blk.formClass b (b (c + 4)) f ∈ S.classes Φ rb)
    (h : ∀ l', Below y l l' → l' y = (S.classes Φ rb).idxOf (Blk.formClass b (b (c + 4)) f) → Shows P m (y + 1) s l' F) :
    Shows P m y (formClassP y ec ef ;; s) l F := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨o1, o2⟩ := E.off _ hm
  have h8 := E.off32
  have v8 : Val m y l (&8) (l 8) := .loc rfl (by omega)
  have fin : ∀ {l1 : Loc} {e : Exp} {fu : Nat}, Below y l l1 → e.eval m l1 = (S.classes Φ rb).idxOf (Blk.formClass b (b (c + 4)) f) →
      wp P (fun _ => True) fu (y ≔ e) (wp P (fun _ => True) fu s (fun m' l' => m' = m ∧ Below y l l' ∧ F)) m l1 := by
    intro l1 e fu L1 e1
    refine wp_set (wp_mono (h _ (L1.trans (.set (Nat.le_refl _))) (by simpa [set] using e1) fu) ?_)
    rintro m' l' ⟨rfl, L', w⟩
    exact ⟨rfl, (L1.trans (.set (Nat.le_refl _))).trans (L'.mono (Nat.le_succ _)), w⟩
  refine fun fu => wp_seq (wp_ite (fun g => wp_seq (wp_set (wp_seq (wp_need fun g1 => ?_)))) fun g => ?_)
  · have g : b (f + 4) = 1 := (hf.at_ hb f32 4).now.symm.trans g
    have e1 := (((hc.at_ hb c32 4).add (hf.at_ hb f32 5) (by have := b32 (c + 4); have := b32 (f + 5); omega)).cell hb).now
    rw [e1] at g1 ⊢
    generalize hcd : b (b (c + 4) + b (f + 5)) = cd at *
    have ek : Blk.formClass b (b (c + 4)) f = classOf cd := by rw [Blk.formClass, ite_eq_left g, hcd]
    rw [ek] at o1 o2 fin
    have cd32 : cd < 2 ^ 32 := hcd ▸ b32 _
    have g1 : ¬ cd < 2 ^ 16 := by simpa [Cnd.holds, Exp.eval, set] using g1
    simp only [classOf] at o1 o2 fin
    refine fin (.set (Nat.le_refl _)) ?_
    simp only [Exp.eval, set, ite_true, show 8 ≠ y by omega, ite_false]
    rw [show (l 8 + (cd / 2 ^ 16 + 2 ^ 64 - 1) % 2 ^ 64) % 2 ^ 64 = l 8 + (cd / 2 ^ 16 - 1) by omega, hb, ← o1]
    omega
  · have g : ¬ b (f + 4) = 1 := fun e => g ((hf.at_ hb f32 4).now.trans e)
    have ek : Blk.formClass b (b (c + 4)) f = (b (f + 5) + 1, b (f + 6)) := by rw [Blk.formClass, ite_eq_right g]
    rw [ek] at o1 o2 fin
    dsimp only at o1 o2 fin
    have h5 := b32 (f + 5); have h6 := b32 (f + 6)
    refine fin (.refl _ _) ?_
    have e1 := (((v8.add (hf.at_ hb f32 5) (by omega)).add (.lit (v := 1)) (by omega)).cell hb).now
    have e2 := (hf.at_ hb f32 6).now
    simp only [Exp.eval] at e1 e2 ⊢
    rw [e1, e2, show l 8 + b (f + 5) + 1 = l 8 + (b (f + 5) + 1) by omega, ← o1]
    exact Nat.mod_eq_of_lt (by omega)

theorem classIn_foldr {U : Nat × Nat → Prop} {k : Nat × Nat} {is : List Tree} : ∀ {As : List Tree}, (As.foldr DForm.pi (.recur k is)).ClassIn U → U k
  | [], h => h
  | _ :: As, h => classIn_foldr (As := As) h

end Soulgem.R.Blk
