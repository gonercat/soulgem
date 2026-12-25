module

public import Soulgem.Checker.Blocks.RecTable
public import Soulgem.Checker.Blocks.RecFacts
public import Soulgem.Checker.Blocks.SelfNames

@[expose] public section

namespace Soulgem

open Metalean

theorem Sim.mono {A A' : Name → Nat → Prop} (h : ∀ c k, A c k → A' c k) {t u : Tree} (s : Sim A t u) : Sim A' t u := by
  induction s with
  | refl t => exact .refl t
  | app _ _ h1 h2 => exact .app h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | sort h => exact .sort h
  | const h => exact .const h
  | proj _ h => exact .proj h
  | letE _ s _ h1 h2 => exact .letE h1 s h2
  | ann1 a _ h1 => exact .ann1 (h _ _ a) h1
  | ann2 a _ h1 => exact .ann2 (h _ _ a) h1

namespace R

def Stmt.quiet (k : Nat) : Stmt → Bool
  | .set x _ => k ≤ x
  | .store .. | .call .. => false
  | .seq s t | .ite _ s t => s.quiet k && t.quiet k
  | .loop _ s => s.quiet k
  | _ => true

namespace Blk

theorem Shows.quiet {P : Fn → Stmt} {m : Mem} {k : Nat} {s : Stmt} {l : Loc} (h : s.quiet k = true) : Shows P m k s l True := by
  intro n
  induction n generalizing s l with
  | zero => simp [wp, Stmt.exec]
  | succ n ih =>
    simp only [wp, Stmt.exec]
    induction s generalizing l with
    | skip | refuse => simp [Stmt.step, Below.refl]
    | set x e => exact ⟨rfl, .set (by simpa [Stmt.quiet] using h), trivial⟩
    | store | call => simp [Stmt.quiet] at h
    | seq s t hs ht =>
      simp only [Stmt.quiet, Bool.and_eq_true] at h
      have hs := hs h.1 (l := l)
      simp only [Stmt.step]
      cases e : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ =>
        rw [e] at hs
        obtain ⟨rfl, L, -⟩ := hs
        have ht := ht h.2 (l := l₁)
        dsimp only
        cases e' : t.step P (Stmt.exec P n) m₁ l₁ with
        | go m₂ l₂ => rw [e'] at ht; exact ⟨ht.1, L.trans ht.2.1, trivial⟩
        | stop | none => trivial
      | stop | none => trivial
    | ite c s t hs ht =>
      simp only [Stmt.quiet, Bool.and_eq_true] at h
      by_cases hc : c.holds m l
      · simp only [Stmt.step, hc, if_true]; exact hs h.1
      · simp only [Stmt.step, hc, if_false]; exact ht h.2
    | loop c s hs =>
      have hs := hs h (l := l)
      by_cases hc : c.holds m l
      · simp only [Stmt.step, hc, if_true]
        cases e : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ =>
          rw [e] at hs
          obtain ⟨rfl, L, -⟩ := hs
          have ht := ih (s := .loop c s) h (l := l₁)
          simp only [wp] at ht ⊢
          cases e' : (Stmt.loop c s).exec P n m₁ l₁ with
          | go m₂ l₂ => rw [e'] at ht; exact ⟨ht.1, L.trans ht.2.1, trivial⟩
          | stop | none => trivial
        | stop | none => trivial
      · simp [Stmt.step, hc, Below.refl]

variable {Φ : Table} {B : Blocks Φ} [Tabs B] [Stat B] [Need B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {b : Nat → Nat} {q : Nat} {r : RawBlock}

theorem annot_of {c : Name} {k : Nat} (h : Ann Φ c k) : Annot Φ c k := by
  obtain ⟨ps, T, A, D, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · exact .one h
  · exact .two h

theorem table_before {ps : List Name} {u : RawLevel} (hL : Linked Φ M G.term b q r) (hH : HeadSays M b q)
    (hp : ∀ {c : Tree → Tree → Tree}, IsBinder c → ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps
      (((r.types.getD 0 default).type.instL (r.types.getD 0 default).params (selfLevels r.params)).atEnd c (b (q + 1)) fun _ => g)
        (chain c ((termsAt G.term b (b (b (q + 19))) ((skelAt G.term b q).nbefore Φ r)).take (b (q + 1))) t))
    (h : ∀ kk ∈ (skelAt G.term b q).classes Φ r, TableAt Φ G b q r ps u kk) {c : Tree → Tree → Tree} (hc : IsBinder c) {g t : Tree} (w : Written (Ann Φ) ps g t) :
    Written (Ann Φ) ps ((skelAt G.term b q).before Φ r (selfLevels r.params) u c g) (chain c (termsAt G.term b (b (b (q + 19))) ((skelAt G.term b q).nbefore Φ r)) t) := by
  have np : (skelAt G.term b q).np = b (q + 1) := by simp [DSkel.np, skelAt, teleAt]
  have cn := counts hL hH
  have at_ : ∀ {i : Nat} {a : Tree}, (termsAt G.term b (b (b (q + 19))) ((skelAt G.term b q).nbefore Φ r))[i]? = some a → tabAt G b q i = a := fun {i a} ha => by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp ha
    rw [← h2]; simp [termsAt, tabAt]
  refine DSkel.before_meets hc termsAt_length (fun w' => by rw [np]; exact hp hc w') (fun j k a h1 h2 => ?_) (fun mi k i a h1 h2 => ?_) w
  · have := (h k (List.mem_of_getElem? h1)).1
    rwa [nodup_idx DSkel.classes_nodup h1, at_ h2] at this
  · obtain ⟨hk, hi⟩ : k ∈ (skelAt G.term b q).classes Φ r ∧ i < ((skelAt G.term b q).ctorsAt Φ r k).length := by
      obtain ⟨k', h3, h4⟩ := List.mem_flatMap.mp (List.mem_of_getElem? h1)
      obtain ⟨i', h5, h6⟩ := List.mem_map.mp h4
      cases h6; exact ⟨h3, List.mem_range.mp h5⟩
    obtain ⟨g1, g2⟩ := hL.mem_classes hk
    have g1 : k.1 ≤ (skelAt G.term b q).insts.length := by simpa [skelAt] using g1
    rw [cn.ctors k.1 g1 k.2 g2] at hi
    have := (h k hk).2 i hi
    have e : moAt b q (((skelAt G.term b q).classes Φ r).idxOf k) + i = mi := by
      rw [cn.class_idx g1 g2, ← cn.minor_idx g1 g2 hi]; exact nodup_idx DSkel.minors_nodup h1
    simp only [e] at this
    rwa [at_ h2] at this

variable {fl : File} [H : FileHost B M fl] [CH : ContHost B M]
include H

omit [Stat B] [Need B] in
theorem nodupP_ok (N : Naming) [CmpHost N B] [NameHost N B] [TH : TermsHost N B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (hL : Linked Φ M G.term b q r) (q32 : q < 2 ^ 32)
    {ps : List Name} (h0 : l 0 = q) (h1 : l 1 = b (q + 1)) (h4 : N.at_ m (l 4) = ps) : Shows P m 5 recStartP l ps.Nodup := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have hR : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := hL.record (g := 0) (Nat.zero_le _)
  have v0 : Val m 18 l (&0) q := .loc h0 (by decide)
  have v1 : Val m 18 l (&1) (b (q + 1)) := .loc h1 (by decide)
  have v19 : Val m 18 l (at' (&0) 19) (b (q + 19)) := (v0.add .lit (by omega)).cell hb
  refine Shows.lower (k := 18) (.seq (ownHeadP_ok (CH := CH) N hI hb v0 (by omega) ((v19.at_ hb (Nat.lt_trans (b32 _) (by decide)) 1).cell hb) hR) fun l1 L1 O =>
    .seq (Shows.quiet rfl) fun l2 L2 _ => .hint (Nat.le_refl _) (by decide) fun e e32 l3 L3 r3 => .need' fun g => ?_) (by decide)
  have L13 := L1.trans (L2.trans L3)
  have := b32 (q + 14); have := b32 (q + 1)
  obtain ⟨f, Fr⟩ := frame_of N hI (ev := e) (kv := 0) (sv := 0) (vv := 0) (cv := 0) (show (&18 : Exp).eval m l3 = e from r3)
    ((((v0.at_ hb (by omega) 14).add v1 (by omega)).cell hb) l3 L13) rfl rfl rfl rfl (show (&4 : Exp).eval m l3 = l 4 from L13 4 (by decide)) O.first g
  rw [h4] at Fr
  exact (Shows.quiet rfl).weaken fun _ => (TH.own Fr.own).nodup

theorem termsP_ok (N : Naming) [CmpHost N B] [NameHost N B] [TH : TermsHost N B M] {us : List RawLevel} (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    (hL : Linked Φ M G.term b q r) (hH : HeadSays M b q) (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) (q32 : q < 2 ^ 32) (h0 : l 0 = q)
    (hC : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r')
    (hlv : ∀ g < b (q + 6), let J := instAt G.term b (b (q + 7) + 16 * g); ((Tree.const .anonymous J.levels).apps J.params).levelsIn r.params)
    (facts : RecordsOK (skelAt G.term b q) Φ r → FormsOK (skelAt G.term b q) Φ r → (∀ g, ((skelAt G.term b q).record Φ r g).MembersOK) →
      ∀ kk ∈ (skelAt G.term b q).classes Φ r, ClassFacts Φ m G b q r kk) : Shows P m 0 termsP l (RecTerms Φ M G.term b q r) := by
  have hT := hI.tabs
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have np : (skelAt G.term b q).np = b (q + 1) := by simp [DSkel.np, skelAt, teleAt]
  have nb : (skelAt G.term b q).nbefore Φ r = b (q + 1) + b (q + 9) + moAt b q (b (q + 9)) := by
    rw [DSkel.nbefore, np, classes_length hL hH, minors_length hL hH]
  have hR : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := hL.record (g := 0) (Nat.zero_le _)
  have N0 : 0 < b (q + 9) := by
    rw [← classes_length hL hH]; exact List.length_pos_of_mem ((counts hL hH).mem.mpr ⟨Nat.zero_le _, hR.pos⟩ : (0, 0) ∈ _)
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have m32 : moAt b q (b (q + 9)) < 2 ^ 32 := b32 _
  have p32 := b32 (q + 1); have c32 := b32 (q + 9); have o32 := b32 (q + 16)
  have v0 : ∀ {l' : Loc} {k : Nat}, 1 ≤ k → Below k l l' → Val m k l' (&0) q := fun hk L => .loc ((L 0 (by omega)).trans h0) (by omega)
  refine Shows.lower (k := 1) (.let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 =>
    .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_) (by decide)
  have a1 : l1 1 = b (q + 1) := e1.trans ((v0 (Nat.le_refl 1) (.refl _ _)).at_ hb (by omega) 1).now
  have a2 : l2 2 = b (q + 9) := e2.trans ((v0 (Nat.le_refl 1) L1).at_ hb (by omega) 9).now
  have L02 : Below 1 l l2 := L1.trans (L2.mono (by decide))
  have a3 : l3 3 = (skelAt G.term b q).nbefore Φ r := by
    have w0 : Val m 3 l2 (&0) q := .loc ((L02 0 (by decide)).trans h0) (by decide)
    have w1 : Val m 3 l2 (&1) (b (q + 1)) := .loc ((L2 1 (by decide)).trans a1) (by decide)
    have w2 : Val m 3 l2 (&2) (b (q + 9)) := .loc a2 (by decide)
    exact (e3.trans ((w1.add w2 (by omega)).add (((w0.far hb (by omega) 16 (by decide)).add w2 (by omega)).cell hb) (by have := b32 (b (q + 16) + b (q + 9)); omega)).now).trans nb.symm
  have q0 : l4 0 = q := by rw [L4 0 (by decide), L3 0 (by decide), L02 0 (by decide), h0]
  have q1 : l4 1 = b (q + 1) := by rw [L4 1 (by decide), L3 1 (by decide), L2 1 (by decide), a1]
  have q2 : l4 2 = b (q + 9) := by rw [L4 2 (by decide), L3 2 (by decide), a2]
  have q3 : l4 3 = (skelAt G.term b q).nbefore Φ r := (L4 3 (by decide)).trans a3
  have q4 : l4 4 = gcAt m (recRow b (b (q + 10)) 0) 5 := e4.trans ((Val.recE (x := 1) hb (v0 (Nat.le_refl 1) (L02.trans (L3.mono (by decide)))) q32 .lit (by decide)).gc 5).now
  have nm : N.at_ m (l4 4) = elimNames M b q ++ r.params := by
    rw [q4, gc, TH.names hT (hr.wf 0 N0).params, ← first_levels hL hH]; rfl
  have sub : r.params ⊆ elimNames M b q ++ r.params := List.subset_append_right _ _
  refine Shows.lower (k := 5) ?_ (by decide)
  by_cases hp : RecordsOK (skelAt G.term b q) Φ r ∧ FormsOK (skelAt G.term b q) Φ r ∧ ∀ g, ((skelAt G.term b q).record Φ r g).MembersOK
  · obtain ⟨p1, p2, p3⟩ := hp
    refine .seq (recStartP_ok (CH := CH) N hI hb hL hH hr (p3 0) (n := (skelAt G.term b q).nbefore Φ r) (by omega) (by omega) q32 q0 q1 q3 q4) fun l5 L5 St => ?_
    have loop : ∀ {l' : Loc} {s : Stmt} {F : Nat × Nat → Prop}, Below 5 l4 l' → (∀ kk ∈ (skelAt G.term b q).classes Φ r, ∀ l'', l'' 0 = q →
        Env N Φ m G (skelAt G.term b q) r (elimNames M b q ++ r.params) b kk l'' → l'' 5 = kk.1 → l'' 9 = groupTypes b q kk.1 + 16 * kk.2 → Shows P m 18 s l'' (F kk)) →
        Shows P m 5 (classesP s) l' (∀ kk ∈ (skelAt G.term b q).classes Φ r, F kk) := fun L h =>
      .classes N hI hb q32 hL hH p1 hC hlv (fun h => (TH.own h).whole) sub ((L 0 (by decide)).trans q0) ((L 1 (by decide)).trans q1) ((L 2 (by decide)).trans q2)
        ((L 3 (by decide)).trans (q3.trans nb)) ((congrArg (N.at_ m) (L 4 (by decide))).trans nm) St.own
        fun kk hk l'' L' E e5 e9 => h kk hk l'' ((L' 0 (by decide)).trans ((L 0 (by decide)).trans q0)) E e5 e9
    have F := facts p1 p2 p3
    have lu : (Tree.sort (elimSort (elimNames M b q))).levelsIn (elimNames M b q ++ r.params) := by
      cases elimNames M b q <;> simp [elimSort, Tree.levelsIn, RawLevel.levelsIn]
    refine .seq (loop L5 fun kk hk l'' h0 E e5 e9 => classTableP_ok N hI hb hL hH p1 q32 E h0 e5 e9 (F kk hk) St.sort lu) fun l6 L6 Tb => ?_
    refine (loop (L5.trans L6) fun kk hk l'' h0 E e5 e9 => classRecP_ok N hI hb hL hH p1 q32 E h0 e5 e9 (F kk hk) hr St.list
      fun {c} hc {g t} w => table_before hL hH (fun hc => St.params hc) Tb hc w).weaken fun W => ⟨St.nodup, fun _ _ _ kk hk => ?_, fun _ _ _ kk hk c ρ hρ => ?_⟩
    · exact ⟨(W kk hk).1.2, .mono (fun _ _ => annot_of) (W kk hk).1.1⟩
    · exact ⟨((W kk hk).2 c ρ hρ).2, .mono (fun _ _ => annot_of) ((W kk hk).2 c ρ hρ).1⟩
  · exact .seq (nodupP_ok (CH := CH) N hI hb hL q32 q0 q1 nm) fun l5 _ hn =>
      (Shows.quiet rfl).weaken fun _ => ⟨hn, fun a b c => absurd ⟨a, b, c⟩ hp, fun a b c => absurd ⟨a, b, c⟩ hp⟩

theorem terms_spec (N : Naming) [CmpHost N B] [NameHost N B] [TermsHost N B M] {n : Nat} : TermsSpec B P n M termsP := by
  intro us I b m G l q h r hV i _ h6 h0 Pa hC hL _ hB hD
  refine wp_mono (termsP_ok (CH := CH) N i.inv i.bs hL hD.head Pa.recs (by rw [← h6, ← i.bs]; exact rd_lt m .bs _) h0 hC (fun g hg => ?_) (fun p1 p2 p3 => ?_) n)
    fun m' l' ⟨e, _, R⟩ => ?_
  · obtain ⟨_, hP⟩ := hB.insts g hg
    obtain ⟨h1, h2⟩ := PlaceSays.fine (hV i) hP
    exact Tree.levelsIn_apps (by simpa [Tree.levelsIn] using h1) h2
  · exact fun kk hk => ⟨typeKnown i.inv hL p1 p3 hk hB (hV i) hC, fun ci k h => ctorKnown i.inv hL Pa.nums p1 p2 p3 hk h⟩
  · subst e; exact ⟨G, SI.refl i.inv _ _, i, R⟩

end Blk

end R

end Soulgem
