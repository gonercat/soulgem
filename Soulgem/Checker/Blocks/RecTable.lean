module

public import Soulgem.Checker.Blocks.RecStart
public import Soulgem.Checker.Blocks.RecLoop

@[expose] public section

namespace Soulgem

open Metalean

theorem DSkel.group_count {S : DSkel} {Φ : Table} {b : RawBlock} (h : RecordsOK S Φ b) (ls : List RawLevel) (D : Nat) {g : Nat} (hg : g ≤ S.insts.length) :
    (S.groupAt Φ b ls D g).params.length = (S.record Φ b g).nparams := by
  cases g with
  | zero => simp [groupAt, varsAt, record, h.nparams]
  | succ g =>
    have e : S.insts[g]? = some S.insts[g] := List.getElem?_eq_getElem hg
    simp only [groupAt, record, e, List.length_map]
    exact (h.inst g _ e).1

namespace R.Blk

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {b : Nat → Nat} {q : Nat} {r : RawBlock}

structure ClassFacts (Φ : Table) (m : Mem) (G : Ghost) (b : Nat → Nat) (q : Nat) (r : RawBlock) (kk : Nat × Nat) : Prop where
  type : ∃ Tg, TypeKnown Φ m G (skelAt G.term b q) r b kk (groupTypes b q kk.1 + 16 * kk.2) Tg
  ctor : ∀ ci k, ((skelAt G.term b q).ctorsAt Φ r kk)[ci]? = some k → let c := b (groupTypes b q kk.1 + 16 * kk.2 + 4) + 16 * ci
    CtorKnown Φ m G (skelAt G.term b q) r b ((skelAt G.term b q).record Φ r kk.1).nparams kk ci c k ∧
      ∀ i < b c, (formAt G.term b (b (c + 4)) (b (b (c + 2) + i))).ClassIn (· ∈ (skelAt G.term b q).classes Φ r)

def tabAt (G : Ghost) (b : Nat → Nat) (q i : Nat) : Tree := (G.term (b (b (b (q + 19)) + i))).getD (.sort .zero)

def TableAt (Φ : Table) (G : Ghost) (b : Nat → Nat) (q : Nat) (r : RawBlock) (ps : List Name) (u : RawLevel) (kk : Nat × Nat) : Prop :=
  let S := skelAt G.term b q
  Written (Ann Φ) ps (S.motiveAt Φ r (selfLevels r.params) u ((S.classes Φ r).idxOf kk) kk) (tabAt G b q (S.np + (S.classes Φ r).idxOf kk)) ∧
    ∀ ci < ctorCount b (groupTypes b q kk.1) kk.2, let mi := moAt b q ((S.classes Φ r).idxOf kk) + ci
      Written (Ann Φ) ps (S.minorAt Φ r (selfLevels r.params) mi kk ci) (tabAt G b q (S.np + (S.classes Φ r).length + mi))

section
variable {ps : List Name} {kk : Nat × Nat} {u : RawLevel} (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
  (hL : Linked Φ M G.term b q r) (hH : HeadSays M b q) (hR : RecordsOK (skelAt G.term b q) Φ r) (q32 : q < 2 ^ 32)
  (E : Env N Φ m G (skelAt G.term b q) r ps b kk l) (h0 : l 0 = q) (h5 : l 5 = kk.1) (h9 : l 9 = groupTypes b q kk.1 + 16 * kk.2) (K : ClassFacts Φ m G b q r kk)
include hI hb hL hH hR q32 E h0 h5 h9 K

omit [Stat B] [Need B] in
theorem classTableP_ok (hs : G.term (b (b (q + 19) + 3)) = some (.sort u)) (hu : (Tree.sort u).levelsIn ps) :
    Shows P m 18 classTableP l (TableAt Φ G b q r ps u kk) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨g1, g2⟩ := hL.mem_classes E.mem
  have g1' : kk.1 ≤ (skelAt G.term b q).insts.length := by simpa [skelAt] using g1
  have cn := counts hL hH
  have hi := cn.class_idx g1' g2
  have hil := List.idxOf_lt_length_of_mem E.mem
  have hcl := classes_length hL hH
  have nb : (skelAt G.term b q).nbefore Φ r = (skelAt G.term b q).np + ((skelAt G.term b q).classes Φ r).length + ((skelAt G.term b q).minors Φ r).length := rfl
  obtain ⟨f1, f2, f3, f4⟩ := E.few
  have k32 : kk.2 < 2 ^ 32 := Nat.lt_trans g2 (by cases kk.1 <;> exact b32 _)
  have y40 : groupTypes b q kk.1 + 16 * kk.2 < 2 ^ 40 := by
    have : groupTypes b q kk.1 < 2 ^ 32 := by cases kk.1 <;> exact b32 _
    omega
  have hnp : ((skelAt G.term b q).record Φ r kk.1).nparams = l 14 := (DSkel.group_count hR _ _ g1').symm.trans E.group.count
  have v0 : Val m 18 l (&0) q := .loc h0 (by decide)
  have v9 : Val m 18 l (&9) (groupTypes b q kk.1 + 16 * kk.2) := .loc h9 (by decide)
  have v1 : Val m 18 l (&1) (skelAt G.term b q).np := .loc E.np (by decide)
  have v2 : Val m 18 l (&2) ((skelAt G.term b q).classes Φ r).length := .loc E.nc (by decide)
  have v16 : Val m 18 l (&16) _ := .loc E.nidx (by decide)
  have v17 : Val m 18 l (&17) _ := .loc E.idx (by decide)
  have v19 : Val m 18 l (at' (&0) 19) (b (q + 19)) := (v0.add .lit (by omega)).cell hb
  have vtab : Val m 18 l tabE (b (b (q + 19))) := v19.cell hb
  have vsort : Val m 18 l sortE (b (b (q + 19) + 3)) := v19.at_ hb (Nat.lt_trans (b32 _) (by decide)) 3
  have z32 := b32 (b (q + 19))
  obtain ⟨Tg, KT⟩ := K.type
  have vm := ((vtab.add v1 (by omega)).add v17 (by omega)).cell hb
  refine .term N hI fun T hT => ?_
  rw [vm.now] at hT
  refine .seq (F := Written (Ann Φ) ps ((skelAt G.term b q).motiveAt Φ r (selfLevels r.params) u (((skelAt G.term b q).classes Φ r).idxOf kk) kk)
      (tabAt G b q ((skelAt G.term b q).np + ((skelAt G.term b q).classes Φ r).idxOf kk)))
    (.class_ N hI hb E h5 h9 (Nat.lt_trans y40 (by decide)) KT hnp (Nat.le_refl _) (by decide) v17 (by omega) fun l' C L k1 k2 k3 k4 k5 => ?_) fun l1 L1 W1 => ?_
  · have up : ∀ {e : Exp} {v : Nat}, Val m 18 l e v → Val m 22 l' e v := fun h => (h.on L (Nat.le_refl _)).up (by decide)
    have e := (Shows.motive (P := P) N E.insts hI (by decide) k5 (by rw [(up vm).now]; exact hT) (eg := &18) (fun l2 L2 => by simp only [Exp.eval, L2 18 (by decide)]; exact k1)
      (.loc rfl (by decide)) k2 (up v16) f3 (.loc rfl (by decide)) k4 (.loc rfl (by decide)) k3 rfl (up vsort) hs hu)
    have ht : tabAt G b q ((skelAt G.term b q).np + ((skelAt G.term b q).classes Φ r).idxOf kk) = T := by
      rw [tabAt, ← Nat.add_assoc, hT]; rfl
    rw [ht]; exact e
  · refine (Shows.all (i := 18) (N := ctorCount b (groupTypes b q kk.1) kk.2) (Nat.le_refl _) (fun l' L => (v9.at_ hb (Nat.lt_trans y40 (by decide)) 3) l' (L1.trans L))
      (Nat.lt_trans (b32 _) (by decide)) fun ci hci l2 L2 e2 => ?_).weaken fun W2 => ⟨W1, W2⟩
    have hget : ((skelAt G.term b q).ctorsAt Φ r kk)[ci]? = some (((skelAt G.term b q).ctorsAt Φ r kk).getD ci default) := by
      have : ci < ((skelAt G.term b q).ctorsAt Φ r kk).length := by rw [cn.ctors kk.1 g1' kk.2 g2]; exact hci
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
    obtain ⟨KC, KF⟩ := K.ctor ci _ hget
    have hma := cn.minor_at g1' g2 hci
    have hmi := cn.minor_idx g1' g2 hci
    rw [← hi] at hma hmi
    have hml := (List.getElem?_eq_some_iff.mp hma).1
    have mo32 : moAt b q (((skelAt G.term b q).classes Φ r).idxOf kk) < 2 ^ 32 := b32 _
    have c32 : ci < 2 ^ 32 := Nat.lt_trans hci (b32 _)
    have L12 := L1.trans L2
    have y4 := b32 (groupTypes b q kk.1 + 16 * kk.2 + 4)
    refine .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
    have L04 : Below 18 l l4 := L12.trans ((L3.mono (by decide)).trans (L4.mono (by decide)))
    have q19 : l4 19 = b (groupTypes b q kk.1 + 16 * kk.2 + 4) + 16 * ci := by
      rw [L4 19 (by decide), e3]
      have := (v9.at_ hb (Nat.lt_trans y40 (by decide)) 4) l2 L12
      have key : ∀ e : Exp, e.eval m l2 = b (groupTypes b q kk.1 + 16 * kk.2 + 4) → (e ⊞ .shl 4 (&18)).eval m l2 = b (groupTypes b q kk.1 + 16 * kk.2 + 4) + 16 * ci := fun e h => by
        simp only [Exp.eval, h, e2]; omega
      exact key _ this
    have q20 : l4 20 = moAt b q (((skelAt G.term b q).classes Φ r).idxOf kk) + ci := by
      rw [e4]
      have := (((v0.far hb (by omega) 16 (by decide)).add v17 (by have := b32 (q + 16); omega)).cell hb) l3 (L12.trans (L3.mono (by decide)))
      have key : ∀ e : Exp, e.eval m l3 = moAt b q (((skelAt G.term b q).classes Φ r).idxOf kk) → (e ⊞ &18).eval m l3 = moAt b q (((skelAt G.term b q).classes Φ r).idxOf kk) + ci := fun e h => by
        simp only [Exp.eval, h, L3 18 (by decide), e2]; omega
      exact key _ this
    have up : ∀ {e : Exp} {v : Nat}, Val m 18 l e v → Val m 21 l4 e v := fun h => (h.on L04 (Nat.le_refl _)).up (by decide)
    have vt := (((up (vtab.add v1 (by omega))).add (up v2) (by omega)).add (.loc q20 (by decide)) (by omega)).cell hb
    refine .term N hI fun X hX => ?_
    rw [vt.now] at hX
    have e := minorP_ok (P := P) N hI hb (E.below L04) (by rw [L04 14 (by decide), ← hnp]; exact KC) q19 (by omega) q20 hml KF (vt.up (by decide)) hX
    have ht : tabAt G b q ((skelAt G.term b q).np + ((skelAt G.term b q).classes Φ r).length + (moAt b q (((skelAt G.term b q).classes Φ r).idxOf kk) + ci)) = X := by
      rw [tabAt, show ∀ z n c d : Nat, z + (n + c + d) = z + n + c + d from fun _ _ _ _ => by omega, hX]; rfl
    simp only [ht]
    exact e.lower (by decide)

theorem classRecP_ok {fl : File} [H : FileHost B M fl] (hr : RecsAt b M r (b (q + 9)) (b (q + 10)))
    (hlv : b (b (q + 19) + 2) < 2 ^ 27 → ∀ us, G.list (b (b (q + 19) + 2)) = some us → us = ps.map .param)
    (hB : ∀ {c : Tree → Tree → Tree}, IsBinder c → ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps
      ((skelAt G.term b q).before Φ r (selfLevels r.params) u c g) (chain c (termsAt G.term b (b (b (q + 19))) ((skelAt G.term b q).nbefore Φ r)) t)) :
    Shows P m 18 classRecP l (Written (Ann Φ) ps ((skelAt G.term b q).recType Φ r (selfLevels r.params) u kk) (recAt M b q kk).type ∧
      ∀ (c : Nat) ρ, (recAt M b q kk).rules[c]? = some ρ → Written (Ann Φ) ps
        ((skelAt G.term b q).ruleTerm Φ r (selfLevels r.params) u ((skelAt G.term b q).recNameAt Φ r) (ps.map .param) kk c) ρ.rhs) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨g1, g2⟩ := hL.mem_classes E.mem
  have g1' : kk.1 ≤ (skelAt G.term b q).insts.length := by simpa [skelAt] using g1
  have cn := counts hL hH
  have hi : ((skelAt G.term b q).classes Φ r).idxOf kk = offAt b q kk.1 + kk.2 := cn.class_idx g1' g2
  have hil := List.idxOf_lt_length_of_mem E.mem
  have hcl := classes_length hL hH
  have nb : (skelAt G.term b q).nbefore Φ r = (skelAt G.term b q).np + ((skelAt G.term b q).classes Φ r).length + ((skelAt G.term b q).minors Φ r).length := rfl
  obtain ⟨f1, f2, f3, f4⟩ := E.few
  have k32 : kk.2 < 2 ^ 32 := Nat.lt_trans g2 (by cases kk.1 <;> exact b32 _)
  have y40 : groupTypes b q kk.1 + 16 * kk.2 < 2 ^ 40 := by
    have : groupTypes b q kk.1 < 2 ^ 32 := by cases kk.1 <;> exact b32 _
    omega
  have hnp : ((skelAt G.term b q).record Φ r kk.1).nparams = l 14 := (DSkel.group_count hR _ _ g1').symm.trans E.group.count
  have v0 : Val m 18 l (&0) q := .loc h0 (by decide)
  have v9 : Val m 18 l (&9) (groupTypes b q kk.1 + 16 * kk.2) := .loc h9 (by decide)
  have v16 : Val m 18 l (&16) _ := .loc E.nidx (by decide)
  have v17 : Val m 18 l (&17) _ := .loc E.idx (by decide)
  have v19 : Val m 18 l (at' (&0) 19) (b (q + 19)) := (v0.add .lit (by omega)).cell hb
  have vtab : Val m 18 l tabE (b (b (q + 19))) := v19.cell hb
  have vlv : Val m 18 l lvlsE (b (b (q + 19) + 2)) := v19.at_ hb (Nat.lt_trans (b32 _) (by decide)) 2
  have z32 := b32 (b (q + 19))
  have hW := hr.wf (offAt b q kk.1 + kk.2) (by rw [← hi, ← hcl]; exact hil)
  have vrec : Val m 18 l (recE (&17)) (recRow b (b (q + 10)) (offAt b q kk.1 + kk.2)) := hi ▸ .recE hb v0 q32 v17 (by have := b32 (q + 9); omega)
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  have tR : G.term (gcAt m (recRow b (b (q + 10)) (offAt b q kk.1 + kk.2)) 6) = some (recAt M b q kk).type := by rw [gc]; exact H.term hI.tabs hW.type
  obtain ⟨Tg, KT⟩ := K.type
  have v31 : Val m 18 l (&3 ⊟ &1) ((skelAt G.term b q).nbefore Φ r - (skelAt G.term b q).np) := fun l' L => by
    simp only [Exp.eval, L 3 (by decide), L 1 (by decide), E.nb, E.np]; omega
  have vM : Val m 18 l (&3 ⊞ &16 ⊟ (&1 ⊞ &17)) ((skelAt G.term b q).nbefore Φ r + ((skelAt G.term b q).typeAt Φ r kk).nindices -
      ((skelAt G.term b q).np + ((skelAt G.term b q).classes Φ r).idxOf kk)) := fun l' L => by
    simp only [Exp.eval, L 3 (by decide), L 1 (by decide), L 16 (by decide), L 17 (by decide), E.nb, E.np, E.nidx, E.idx]; omega
  refine .both (.along N hI hb (Nat.le_refl _) (.inr rfl) (by rw [(vrec.gc 6).now]; exact tR) vtab (.loc E.nb (by decide)) (by omega) fun l1 e L1 h1 e1 => ?_) fun l2 L02 _ => ?_
  · have up1 : ∀ {e : Exp} {v : Nat}, Val m 18 l e v → Val m 20 l1 e v := fun h => (h.on L1 (Nat.le_refl _)).up (by decide)
    refine .lower (k := 20) (.class_ N hI hb (E.below L1) ((L1 5 (by decide)).trans h5) ((L1 9 (by decide)).trans h9) (Nat.lt_trans y40 (by decide)) KT
    (hnp.trans (L1 14 (by decide)).symm) (by decide) (by decide) (up1 v31) (by omega) fun l' C L k1 k2 k3 k4 k5 => ?_) (by decide)
    have up : ∀ {e : Exp} {v : Nat}, Val m 18 l e v → Val m 24 l' e v := fun h => ((up1 h).on L (Nat.le_refl _)).up (by decide)
    rw [show (skelAt G.term b q).np + ((skelAt G.term b q).nbefore Φ r - (skelAt G.term b q).np) = (skelAt G.term b q).nbefore Φ r by omega] at k5
    rw [e1]
    exact Shows.end_ (P := P) N E.insts hI (by decide) k5 (et := &19) (by simp only [Exp.eval, L 19 (by decide)]; exact h1) (eg := &20)
      (fun l3 L3 => by simp only [Exp.eval, L3 20 (by decide)]; exact k1) (.loc rfl (by decide)) k2 (up v16) f3 (.loc rfl (by decide)) k4 (.loc rfl (by decide)) k3 rfl (up vM)
      (hB (.inl rfl))
  · have on : ∀ {e : Exp} {v : Nat}, Val m 18 l e v → Val m 18 l2 e v := fun h => h.on L02 (Nat.le_refl _)
    refine rulesP_says (f := fl) hI hL hH hr N hb (E.below L02) (cq := fun ci => ((skelAt G.term b q).ctorsAt Φ r kk).getD ci default) (on vrec)
      (on (v9.at_ hb (Nat.lt_trans y40 (by decide)) 4)) (on (hi ▸ ((v0.far hb (by omega) 16 (by decide)).add v17 (by have := b32 (q + 16); omega)).cell hb)) (fun ci hci => ?_)
      (on vtab) z32 (on (v0.at_ hb (by omega) 10)) (on vlv) hlv (hB (.inr rfl))
    have hget : ((skelAt G.term b q).ctorsAt Φ r kk)[ci]? = some (((skelAt G.term b q).ctorsAt Φ r kk).getD ci default) := by
      have : ci < ((skelAt G.term b q).ctorsAt Φ r kk).length := by rw [cn.ctors kk.1 g1' kk.2 g2]; exact hci
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
    obtain ⟨KC, KF⟩ := K.ctor ci _ hget
    exact ⟨by rw [L02 14 (by decide), ← hnp]; exact KC, KF⟩

end

end R.Blk

end Soulgem
