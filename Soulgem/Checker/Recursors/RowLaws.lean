module

public import Soulgem.Checker.Recursors.RecLaws
public import Soulgem.Checker.Recursors.RedState

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {m : Mem} {G : Ghost} {S r : Name} {b : RawBlock} {t : IndType} {k : Ctor} {R : Recursor}
  {P D X : Tree} {u : Rule} {a x n : Nat}

structure RecRow (m : Mem) (Φ : Table) (r : Name) (R : Recursor) (P D X : Tree) (n a : Nat) : Prop where
  is : IsRec Φ r R n P D X
  count : rr m a 1 = R.nparams + R.nmotives + R.nminors
  sum : n = rr m a 1 + R.nindices
  major : rr m a 0 = n + 1

structure RuleRow (m : Mem) (G : Ghost) (Φ : Table) (r : Name) (R : Recursor) (k : Name) (u : Rule) (x : Nat) : Prop where
  rule : Φ.rule r k = some (R, u)
  name : G.name (ru m x 1) = some k
  fields : ru m x 2 = u.nfields
  side : ru m x 3 ≠ 0
  term : G.term (ru m x 3 - 1) = some u.rhs
  closed : ∀ i, ¬ u.rhs.reads i

theorem RecRow.at (H : RecRow m Φ r R P D X n a) {before mid : List Tree} (h : Places m a before mid) :
    before.length = R.nparams + R.nmotives + R.nminors ∧ mid.length = R.nindices ∧
      IsRec Φ r R (before ++ mid).length P D X := by
  obtain ⟨h1, h2, -⟩ := h
  have := H.count; have := H.sum; have := H.major
  have e : (before ++ mid).length = n := by omega
  rw [List.length_append] at e
  exact ⟨by omega, by omega, by rw [List.length_append, e]; exact H.is⟩

theorem RuleRow.right {k : Name} (H : RuleRow m G Φ r R k u x) (hR : IsRec Φ r R n P D X) {ls before fs f}
    (h : Right m G Φ r x ls before fs f) : f = (u.rhs.instL R.params ls).apps (before ++ fs) := by
  cases h with
  | arg _ h => exact absurd h H.side
  | term _ i =>
    obtain ⟨i1, i2⟩ := i
    cases i1.symm.trans hR.type; cases i2.symm.trans H.term; rfl

theorem RuleRow.closes {k : Name} (H : RuleRow m G Φ r R k u x) (hR : IsRec Φ r R n P D X) : Closes G Φ r (ru m x 3 - 1) :=
  ⟨_, _, hR.type, H.term, H.closed⟩

theorem ruleOk_block {k : Name} (hB : B.Elim) (H : RecRow m Φ r R P D X n (ru m x 0))
    (U : RuleRow m G Φ r R k u x) : RuleOk m G B x r where
  low := by have := H.sum; have := H.major; omega
  side := by rw [ite_eq_right U.side]; exact U.closes H.is
  rule k' hk ls lk before mid pf fs f p cl len _ hr w hg := by
    cases hk.symm.trans U.name
    obtain ⟨h1, h2, hR⟩ := H.at p
    rw [U.right hR hr]
    exact (hB.laws.iota r k R u ls lk before mid pf fs U.rule (Good.levels hB hR hg) h1 h2 (len.trans U.fields)).at w

theorem etaOk_block (hB : B.Elim) (hC : IsCtor Φ S b t k) (hf : t.HasEta b) (H : RecRow m Φ r R P D X n a)
    (U : RuleRow m G Φ r R k.name u x) (hk : k.nfields = u.nfields) (hS : G.name (rr m a 3 / 4) = some S)
    {us as} (hD : D = .apps (.const S us) as) : EtaOk m G B a x r :=
  ⟨S, hS, fun ls before mid e f p _ hr w hg => by
    obtain ⟨h1, h2, hR⟩ := H.at p
    rw [U.right hR hr, U.fields]
    exact eta_red hB hC hR hf p.2.2 hD U.rule hk h1 h2 hg⟩

theorem strip_reads : ∀ {n : Nat} {T Q : Tree}, T.strip n = some Q → ∀ {d}, (∀ i, T.reads i → i < d) → ∀ i, Q.reads i → i < d + n
  | 0, _, _, h, _, hT, i, hi => by cases h; exact hT i hi
  | n + 1, .pi A c, _, h, d, hT, i, hi => by
    have := strip_reads (n := n) (T := c) h (d := d + 1) (fun j hj => by
      cases j with
      | zero => omega
      | succ j => have := hT j (.inr hj); omega) i hi
    omega

theorem kOk_block (hB : B.Elim) (hC : IsCtor Φ S b t k) (hf : t.KLike b) (H : RecRow m Φ r R P D X n a)
    (U : RuleRow m G Φ r R k.name u x) (hn : u.nfields = 0) (hD : G.term (rr m a 3 / 4) = some D) {kps kA V}
    (hk : Φ.typeOf k.name = some (kps, kA)) (ck : kA.Closed) (hV : kA.strip b.nparams = some V)
    (hs : G.name (ru m x 6) = some S) (h4 : ru m x 7 = b.nparams) (h5 : G.term (ru m x 5) = some V) : KOk m G B a x r := by
  refine ⟨R.params, P, D, k.name, kps, kA, S, V, H.is.type, hD, fun i hi => ?_, U.name, hk, hs, h5, ?_⟩
  · have := strip_reads H.is.major (d := 0) (fun j hj => absurd hj (H.is.closed j)) i (.inl hi)
    have := H.major; omega
  rw [h4]
  refine ⟨fun i hi => ?_, fun w ls before mid e f p _ hg hr => ?_⟩
  · have := strip_reads hV (d := 0) (fun j hj => absurd hj (ck j)) i hi; omega
  obtain ⟨p1, p2, hR⟩ := H.at p
  have hl := Good.levels hB hR hg
  refine ⟨(major_type hB hR p.2.2 hg).good ((major_supp hB hR hl).sat hg.1), fun ls' as c1 c2 c3 =>
    (k_ctor hB hC hR hf p.2.2 hg c3 c1 c2 hk ck hV).2.1, fun h => ?_⟩
  rw [U.right hR hr, List.append_nil]
  refine k_red' hB hC hR hf p.2.2 U.rule hn p1 p2 hg fun w' l hg' => ?_
  obtain ⟨ls', as, M, q1, q2, q3, q4, q5⟩ := h w' l hg'
  exact ⟨ls', as, kps, kA, V, M, q1, q2, q3, hk, ck, hV, q4, q5⟩

theorem structOk_block (hB : B.Elim) (hC : IsCtor Φ S b t k) (hk : G.name (rr m a 1 - 1) = some k.name)
    (hp : rr m a 2 = b.nparams) : StructOk m G B a S := by
  intro k' hk' ls as i _ h w _
  cases hk'.symm.trans hk
  have h := hB.laws.proj S b k.name i ls (as.take b.nparams) (as.drop b.nparams) (by rw [List.length_drop]; omega) hC.decl
    ⟨k, hC.ctor, rfl, hC.induct⟩ (by rw [List.length_take]; omega)
  simp only [List.take_append_drop, List.getElem_drop, ← hp] at h
  exact h.at w

theorem sizes_block (hB : B.Elim) (hC : IsCtor Φ S b t k) (hf : t.HasEta b) (hn : rr m a 3 / 2 = k.nfields + 1)
    (w : World B) (ls : List RawLevel) (as : List Tree) (hg : w.Good ((Tree.const S ls).apps as)) :
    w.StructAt S (rr m a 3 / 2 - 1) ((Tree.const S ls).apps as) := by
  rw [hn]; exact hB.struct hC hf w hg.1

theorem levels_plain {w : World B} {c : Name} {d : RawDecl} {ps A ls} (hd : Φ.decl c = some d)
    (hs : d.statement = some (ps, A)) (hg : w.Good (.const c ls)) : ls.length = ps.length := by
  have hh := Φ.home_eq hd hs
  obtain ⟨e, T, he, -⟩ := hg.2
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hg.1.1 c hh.symm)
  obtain ⟨ζ₀, E₀, pl₀, pre, d', sig, e, η, h1, h2, h3, h4, h5⟩ := w.builds.get hi
  rw [hd] at h1; cases h1
  obtain ⟨kind, e', he', hA⟩ := trEntry_statement hs h2
  cases he'
  simp only [World.tr, go, interp, trConst, hh, hi, h3, headTerm, ite_true, Option.bind_some] at he
  obtain ⟨_, h2, -⟩ := Option.map_eq_some_iff.mp he
  simpa using atLevels_length h2

theorem defOk_def (hB : B.Lawful) {c : Name} {ps A v} (hd : Φ.decl c = some (.def ps A v)) (hv : v.atoms = ∅)
    (cv : ∀ i, ¬ v.reads i) (ht : G.term (rd m .cp (rd m .ci a) - 1) = some v) : DefOk m G B a c := by
  have hs : Φ.typeOf c = some (ps, A) := by rw [Table.typeOf, Φ.home_eq hd rfl, hd]; rfl
  refine ⟨⟨_, _, hs, ht, cv⟩, fun us f hf w hg => ?_⟩
  obtain ⟨h1, h2⟩ := hf
  cases h1.symm.trans hs; cases h2.symm.trans ht
  exact (delta_red hB hd hv (levels_plain hd rfl hg)).at w

theorem ruleOk_quot {c : Name} {n : Nat} (h0 : rr m (ru m x 0) 0 = n + 1) (h1 : rr m (ru m x 0) 1 = n) (hn : 3 < n)
    (hk : G.name (ru m x 1) = some `Quot.mk) (h2 : ru m x 2 = 1) (h3 : ru m x 3 = 0) (h4 : rr m (ru m x 1) 3 / 2 = 3)
    (red : ∀ (ls lk : List RawLevel) (before : List Tree) (h : before.length = n) (α r a : Tree),
      Red B ((Tree.const c ls).apps (before ++ [(Tree.const `Quot.mk lk).apps [α, r, a]])) (.app before[3] a)) : RuleOk m G B x c where
  low := by omega
  side := by rw [ite_eq_left h3]; omega
  rule k' hk' ls lk before mid pf fs f p _ len all hr w _ := by
    cases hk'.symm.trans hk
    obtain ⟨p1, p2, -⟩ := p
    rw [List.length_append] at p2 all
    rw [h2] at len; rw [h4] at all
    match mid, pf, fs, (by omega : mid.length = 0), (by omega : pf.length = 2), len with
    | [], [α, r], [a], _, _, _ =>
      cases hr with
      | term h => exact absurd h3 h
      | arg => rw [List.append_nil]; exact (red ls lk before (p1.trans h1) α r a).at w

theorem ruleOk_lift {q : Name} (hq : Φ.decl q = some .quot) (h0 : rr m (ru m x 0) 0 = 6) (h1 : rr m (ru m x 0) 1 = 5)
    (hk : G.name (ru m x 1) = some `Quot.mk) (h2 : ru m x 2 = 1) (h3 : ru m x 3 = 0) (h4 : rr m (ru m x 1) 3 / 2 = 3) :
    RuleOk m G B x `Quot.lift :=
  ruleOk_quot h0 h1 (by decide) hk h2 h3 h4 fun ls lk before h α' r' a => match before, h with
    | [α, r, β, f, h], _ => quot_lift_red hq ls lk α r β f h α' r' a

theorem ruleOk_ind {q : Name} (hq : Φ.decl q = some .quot) (h0 : rr m (ru m x 0) 0 = 5) (h1 : rr m (ru m x 0) 1 = 4)
    (hk : G.name (ru m x 1) = some `Quot.mk) (h2 : ru m x 2 = 1) (h3 : ru m x 3 = 0) (h4 : rr m (ru m x 1) 3 / 2 = 3) :
    RuleOk m G B x `Quot.ind :=
  ruleOk_quot h0 h1 (by decide) hk h2 h3 h4 fun ls lk before h α' r' a => match before, h with
    | [α, r, β, f], _ => quot_ind_red hq ls lk α r β f α' r' a

end Soulgem.R
