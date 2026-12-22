module

public meta import Sgcheck.U.TrWeakK
public import Reach.Chain
public import Sgcheck.U.GenAdm
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level
public import Sgcheck.U.WhnfLift

@[expose] public section

/-! # Where the tables' closedness comes from -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- Every loose bound variable of a Spec term is below `k` (`ClosedN` as a `Bool`). -/
def vclosed : VExpr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .sort _, _ | .const .., _ => true
  | .app f a, k => vclosed f k && vclosed a k
  | .lam t b, k | .forallE t b, k => vclosed t k && vclosed b (k + 1)

theorem vclosed_sound : ∀ (v : VExpr) (k : Nat), vclosed v k = true → v.ClosedN k
  | .bvar i, k, h => by simpa [vclosed, VExpr.ClosedN] using h
  | .sort _, _, _ | .const .., _, _ => trivial
  | .app f a, k, h => by
    simp only [vclosed, Bool.and_eq_true] at h; exact ⟨vclosed_sound f k h.1, vclosed_sound a k h.2⟩
  | .lam t b, k, h => by
    simp only [vclosed, Bool.and_eq_true] at h; exact ⟨vclosed_sound t k h.1, vclosed_sound b (k + 1) h.2⟩
  | .forallE t b, k, h => by
    simp only [vclosed, Bool.and_eq_true] at h; exact ⟨vclosed_sound t k h.1, vclosed_sound b (k + 1) h.2⟩

def recClB (kp : Soulgem.Spec.KProfile) (r : RBlock) : Bool :=
  ((List.range r.b.ntypes).all fun d => (List.range (r.b.types[d]!).ctors.length).all fun q =>
    vclosed (r.b.ruleRhs kp d q) 0) &&
  ((nestedRecs kp r.tr r.b r.nuser).all fun o => o.rules.all fun x => vclosed x.2 0) &&
  r.b.types.all fun t =>
    (match siteOfBlock kp t.name r with
      | some st => (List.range st.nfields).all fun i => vclosed (st.fn kp i) 0
      | none => true) &&
    (match msiteOfBlock kp t.name r with
      | some s => (List.range s.nfields).all fun i => vclosed (s.fn kp i) 0
      | none => true)

theorem closedE_of_instE_go (v : Expr) : ∀ (b : Expr) (k m : Nat), closedE (instE.go v b k) m = true → k ≤ m →
    closedE b (m + 1) = true
  | .bvar i, k, m, h, hk => by
    simp only [instE.go] at h
    simp only [closedE, decide_eq_true_eq]
    split at h
    · simp only [closedE, decide_eq_true_eq] at h; omega
    · split at h
      · omega
      · simp only [closedE, decide_eq_true_eq] at h; omega
  | .app f a, k, m, h, hk => by
    simp only [instE.go, closedE, Bool.and_eq_true] at h ⊢
    exact ⟨closedE_of_instE_go v f k m h.1 hk, closedE_of_instE_go v a k m h.2 hk⟩
  | .lam _ t b _, k, m, h, hk => by
    simp only [instE.go, closedE, Bool.and_eq_true] at h ⊢
    exact ⟨closedE_of_instE_go v t k m h.1 hk, closedE_of_instE_go v b (k + 1) (m + 1) h.2 (by omega)⟩
  | .forallE _ t b _, k, m, h, hk => by
    simp only [instE.go, closedE, Bool.and_eq_true] at h ⊢
    exact ⟨closedE_of_instE_go v t k m h.1 hk, closedE_of_instE_go v b (k + 1) (m + 1) h.2 (by omega)⟩
  | .letE _ t w b _, k, m, h, hk => by
    simp only [instE.go, closedE, Bool.and_eq_true] at h ⊢
    exact ⟨⟨closedE_of_instE_go v t k m h.1.1 hk, closedE_of_instE_go v w k m h.1.2 hk⟩,
      closedE_of_instE_go v b (k + 1) (m + 1) h.2 (by omega)⟩
  | .mdata _ e, k, m, h, hk => by
    simp only [instE.go, closedE] at h ⊢; exact closedE_of_instE_go v e k m h hk
  | .proj _ _ e, k, m, h, hk => by
    simp only [instE.go, closedE] at h ⊢; exact closedE_of_instE_go v e k m h hk
  | .fvar _, _, _, _, _ | .mvar _, _, _, _, _ | .sort _, _, _, _, _ | .const .., _, _, _, _
  | .lit _, _, _, _, _ => by simp only [closedE]

theorem trK_closedE {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} {Γk : List Expr} {Γ : List VExpr} {e : Expr} {img : VExpr}
    (h : TrK kp look kv env rec Us U Γk Γ e img) : closedE e Γ.length = true := by
  induction h with
  | bvar hi => simp only [closedE, decide_eq_true_eq]; exact (List.getElem?_eq_some_iff.1 hi).1
  | sort | const | litNat | litStr | litStrQ | litStrV => simp only [closedE]
  | app _ _ _ _ ihf iha => simp only [closedE, ihf, iha, Bool.and_self]
  | lam _ _ _ iht ihb => simp only [closedE, iht, Bool.true_and]; simpa using ihb
  | forallE _ _ _ _ iht ihb => simp only [closedE, iht, Bool.true_and]; simpa using ihb
  | letE _ _ _ _ _ iht ihv ihb =>
    simp only [closedE, iht, ihv, Bool.true_and]
    exact closedE_of_instE_go _ _ 0 _ ihb (Nat.zero_le _)
  | mdata _ ih => simp only [closedE]; exact ih
  | proj _ _ _ _ _ _ _ _ _ _ _ _ ihe _ => simp only [closedE]; exact ihe
  | projM _ _ _ _ _ _ _ _ _ _ _ _ ihe _ => simp only [closedE]; exact ihe
  | projPi _ _ _ _ _ _ _ _ _ _ _ ihe _ => simp only [closedE]; exact ihe

theorem lookClosed_of_admitsK {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (h : AdmitsK km base E env rec) : LookClosed (defValOf E) := by
  induction h with
  | base => intro c p hp; simp [defValOf] at hp
  | @core E env rec k n _ hcm _ _ _ ih =>
    intro c p hp
    have hcl := Soulgem.SpecK.Transfer.CoreMatches.coreLike hcm
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    rcases hcl with hd | ⟨v, hd⟩ | ⟨lps, nps, t, hd, -⟩ <;> rw [hd] at hp <;> exact ih c p hp
  | @defn E envP env env' envQ rec dv ci _ _ hdi _ _ _ _ _ _ ih =>
    intro c p hp
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    split at hp
    · cases hp; exact trK_closedE hdi.2.2.2
    · exact ih c p hp
  | @thm E envP env env' envQ rec tv ci _ hdi _ _ _ _ _ _ ih =>
    intro c p hp
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    split at hp
    · cases hp; exact trK_closedE hdi.2.2.2
    · exact ih c p hp
  | opaq | plain | nested | quotU | quotAgain =>
    rename_i ih
    intro c p hp
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    exact ih c p hp

theorem lookClosed_of_admitsKT {ax : List Name} {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (h : AdmitsKT km ax base E env rec) : LookClosed (defValOf E) := by
  induction h with
  | base => intro c p hp; simp [defValOf] at hp
  | @core E env rec k n _ hcm _ _ _ ih =>
    intro c p hp
    have hcl := Soulgem.SpecK.Transfer.CoreMatches.coreLike hcm
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    rcases hcl with hd | ⟨v, hd⟩ | ⟨lps, nps, t, hd, -⟩ <;> rw [hd] at hp <;> exact ih c p hp
  | @defn E envP env env' envQ rec dv ci _ _ hdi _ _ _ _ _ _ ih =>
    intro c p hp
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    split at hp
    · cases hp; exact trK_closedE hdi.2.2.2
    · exact ih c p hp
  | @thm E envP env env' envQ rec tv ci _ hdi _ _ _ _ _ _ ih =>
    intro c p hp
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    split at hp
    · cases hp; exact trK_closedE hdi.2.2.2
    · exact ih c p hp
  | opaq | plain | nested | quotU | quotAgain =>
    rename_i ih
    intro c p hp
    unfold defValOf at hp
    rw [List.map_append, List.foldl_append] at hp
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hp
    exact ih c p hp

/-! ## The records' terms -/

theorem recClB_plain {kp : Soulgem.Spec.KProfile} {r : RBlock} (h : recClB kp r = true) {d q : Nat} (hd : d < r.b.ntypes)
    (hq : q < (r.b.types[d]!).ctors.length) : (r.b.ruleRhs kp d q).ClosedN := by
  unfold recClB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact vclosed_sound _ _ (h.1.1 d hd q hq)

theorem recClB_nested {kp : Soulgem.Spec.KProfile} {r : RBlock} (h : recClB kp r = true) {o : RecOut} (ho : o ∈ nestedRecs kp r.tr r.b r.nuser)
    {x : Name × VExpr} (hx : x ∈ o.rules) : x.2.ClosedN := by
  unfold recClB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact vclosed_sound _ _ (h.1.2 o ho x hx)

theorem siteOfBlock_name {kp : Soulgem.Spec.KProfile} {S : Name} {r : RBlock} {st : PSite} (h : siteOfBlock kp S r = some st) :
    ∃ t ∈ r.b.types, t.name = S := by
  unfold siteOfBlock at h
  split at h
  · split at h
    · rename_i t ht
      split at h
      · rename_i hn
        exact ⟨t, by rw [ht]; exact List.mem_singleton_self t, beq_iff_eq.1 (Bool.and_eq_true_iff.1 hn).1⟩
      · cases h
    · cases h
  · cases h

theorem msiteOfBlock_name {kp : Soulgem.Spec.KProfile} {S : Name} {r : RBlock} {s : MSite} (h : msiteOfBlock kp S r = some s) :
    ∃ t ∈ r.b.types, t.name = S := by
  unfold msiteOfBlock at h
  split at h
  · cases h
  split at h
  · rename_i j hj
    have hp := List.find?_some hj
    cases ht : r.b.types[j]? with
    | none => rw [ht] at hp; cases hp
    | some t =>
      rw [ht] at hp
      exact ⟨t, List.mem_of_getElem? ht, by simpa using hp⟩
  · cases h

theorem recClB_site {kp : Soulgem.Spec.KProfile} {r : RBlock} (h : recClB kp r = true) {S : Name} {st : PSite} (hs : siteOfBlock kp S r = some st) :
    ∀ i, i < st.nfields → (st.fn kp i).ClosedN := by
  obtain ⟨t, ht, hn⟩ := siteOfBlock_name hs
  unfold recClB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h3 := (h.2 t ht).1
  rw [hn, hs] at h3
  simp only [List.all_eq_true, List.mem_range] at h3
  exact fun i hi => vclosed_sound _ _ (h3 i hi)

theorem recClB_msite {kp : Soulgem.Spec.KProfile} {r : RBlock} (h : recClB kp r = true) {S : Name} {s : MSite} (hs : msiteOfBlock kp S r = some s) :
    ∀ i, i < s.nfields → (s.fn kp i).ClosedN := by
  obtain ⟨t, ht, hn⟩ := msiteOfBlock_name hs
  unfold recClB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h4 := (h.2 t ht).2
  rw [hn, hs] at h4
  simp only [List.all_eq_true, List.mem_range] at h4
  exact fun i hi => vclosed_sound _ _ (h4 i hi)

theorem iotaPlain_closed {kp : Soulgem.Spec.KProfile} {small isRec : Name → Bool} {rec : List RBlock} {c : Name} {I : IotaK}
    (hr : ∀ r ∈ rec, recClB kp r = true) (h : iotaOfPlain kp small isRec rec c = some I) :
    ∀ x ∈ I.rules, closedE x.2.2 0 = true := by
  unfold iotaOfPlain at h
  obtain ⟨r, hmem, hf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hf
  split at hf
  · cases hf
  · obtain ⟨d, hd, hg⟩ := List.exists_of_findSome?_eq_some hf
    split at hg
    · cases hg
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      apply closedE_toExprK
      rw [List.mem_range] at hd
      have hc := recClB_plain (hr r hmem) hd hq
      split
      · exact hc.instL
      · exact hc
    · cases hg

theorem nestedRules_closed {kp : Soulgem.Spec.KProfile} {small : Name → Bool} {r : RBlock} (hr : recClB kp r = true) {o : RecOut}
    (ho : o ∈ nestedRecs kp r.tr r.b r.nuser) {t : SType} (sm : Bool) :
    ∀ x ∈ (List.range t.ctors.length).filterMap (fun q => do
        let (cn, rhs) ← o.rules[q]?
        let sc ← t.ctors[q]?
        some (cn, sc.fields.length, toExprK small (if sm then rhs.instL (.zero :: ownLevels r.b.uvars) else rhs))),
      closedE x.2.2 0 = true := by
  intro x hx
  simp only [List.mem_filterMap] at hx
  obtain ⟨q, -, hq⟩ := hx
  obtain ⟨⟨cn, rhs⟩, hrq, hq⟩ := obind_eq_some.mp hq
  obtain ⟨sc, -, hq⟩ := obind_eq_some.mp hq
  cases hq
  apply closedE_toExprK
  have hc := recClB_nested hr ho (List.mem_of_getElem? hrq)
  split
  · exact hc.instL
  · exact hc

theorem iotaNested_closed {kp : Soulgem.Spec.KProfile} {small isRec : Name → Bool} {rec : List RBlock} {c : Name} {I : IotaK}
    (hr : ∀ r ∈ rec, recClB kp r = true) (h : iotaOfNested kp small isRec rec c = some I) :
    ∀ x ∈ I.rules, closedE x.2.2 0 = true := by
  unfold iotaOfNested at h
  obtain ⟨r, hmem, hf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hf
  split at hf
  · cases hf
  split at hf
  · cases hf
  obtain ⟨d, -, hg⟩ := List.exists_of_findSome?_eq_some hf
  obtain ⟨o, ho, hg⟩ := obind_eq_some.mp hg
  obtain ⟨_, -, hg⟩ := obind_eq_some.mp hg
  obtain ⟨t, -, hg⟩ := obind_eq_some.mp hg
  have hR := nestedRules_closed (small := small) (hr r hmem) (List.mem_of_getElem? ho) (t := t) (kp.statedFlags && small c)
  split at hg
  · cases hg; exact hR
  · obtain ⟨a, -, hg⟩ := obind_eq_some.mp hg
    split at hg
    · obtain ⟨_, -, hg⟩ := obind_eq_some.mp hg
      cases hg; exact hR
    · cases hg

theorem coreRecRule_closed {n cn : Name} {nf : Nat} {rhs : VExpr} (h : coreRecRule n = some (cn, nf, rhs)) :
    rhs.ClosedN := by
  unfold coreRecRule at h
  split at h <;> (try cases h) <;> exact vclosed_sound _ _ (by rfl)

theorem coreIota_closed {core : Name → Bool} {E : List KDecl} {c : Name} {I : IotaK} (h : coreIota core E c = some I) :
    ∀ x ∈ I.rules, closedE x.2.2 0 = true := by
  unfold coreIota at h
  split at h
  · split at h
    · unfold coreIotaOf at h
      obtain ⟨⟨n, uv, np, npre, nidx, k, sl⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at hf
      split at hf
      · obtain ⟨⟨cn, nf, rhs⟩, hr, rfl⟩ := omap_eq_some.mp hf
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact closedE_toExprK _ _ 0 (coreRecRule_closed hr)
      · cases hf
    · cases h
  · cases h

theorem iotaClosed_of_recs {core : Name → Bool} {E : List KDecl} {rec : List RBlock}
    (hr : ∀ r ∈ rec, recClB km.prof r = true) : IotaClosed (recViewG km core E rec) := by
  intro c I hI
  simp only [recViewG, iotaOf] at hI
  cases h1 : iotaOfPlain km.prof (smallRec km E rec) (isRecK E) rec c with
  | some I1 => rw [h1] at hI; simp only [Option.orElse] at hI; cases hI; exact iotaPlain_closed hr h1
  | none =>
    rw [h1] at hI; simp only [Option.orElse] at hI
    cases h2 : iotaOfNested km.prof (smallRec km E rec) (isRecK E) rec c with
    | some I2 => rw [h2] at hI; simp only at hI; cases hI; exact iotaNested_closed hr h2
    | none => rw [h2] at hI; simp only at hI; exact coreIota_closed hI

theorem siteOf_closed {kp : Soulgem.Spec.KProfile} {core : Name → Bool} {rec : List RBlock} (hr : ∀ r ∈ rec, recClB kp r = true) {S : Name}
    {st : PSite} (h : siteOf kp core rec S = some st) : ∀ i, i < st.nfields → (st.fn kp i).ClosedN := by
  unfold siteOf at h
  split at h
  · cases h; intro i hi; simp only [PSite.nfields] at hi
    rcases i with _ | _ | i
    · exact vclosed_sound _ _ (by rfl)
    · exact vclosed_sound _ _ (by rfl)
    · omega
  · split at h
    · cases h; intro i hi; simp only [PSite.nfields] at hi
      rcases i with _ | i
      · exact vclosed_sound _ _ (by rfl)
      · omega
    · obtain ⟨r, hmem, hs⟩ := List.exists_of_findSome?_eq_some h
      exact recClB_site (hr r hmem) hs

theorem msite_closed {kp : Soulgem.Spec.KProfile} {core : Name → Bool} {rec : List RBlock} (hr : ∀ r ∈ rec, recClB kp r = true) {S : Name}
    {s : MSite} (h : siteOfAll kp core rec S = some (.inr s)) : ∀ i, i < s.nfields → (s.fn kp i).ClosedN := by
  unfold siteOfAll at h
  split at h
  · cases h
  · obtain ⟨s', hs', he⟩ := omap_eq_some.mp h
    cases he
    obtain ⟨r, hmem, hm⟩ := List.exists_of_findSome?_eq_some hs'
    exact recClB_msite (hr r hmem) hm

theorem siteClosed_of_recs {kp : Soulgem.Spec.KProfile} {core : Name → Bool} {rec : List RBlock} (hr : ∀ r ∈ rec, recClB kp r = true) :
    SiteClosed kp core rec :=
  ⟨fun _ _ h i hi => siteOf_closed hr h i hi, fun _ _ h i hi => msite_closed hr h i hi⟩

theorem tabs_closed {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} {core : Name → Bool}
    {look : Name → Option (List Name × Expr)} {kv : RecView} (hA : AdmitsK km base E env rec)
    (hlook : look = defValOf E) (hkv : kv = recViewG km core E rec) (hr : ∀ r ∈ rec, recClB km.prof r = true) :
    LookClosed look ∧ IotaClosed kv ∧ SiteClosed km.prof kv.core rec := by
  subst hlook hkv
  exact ⟨lookClosed_of_admitsK hA, iotaClosed_of_recs hr, siteClosed_of_recs hr⟩

end Sgcheck.U
