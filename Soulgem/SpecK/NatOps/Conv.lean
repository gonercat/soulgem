import Soulgem.SpecK.NatOps.Infer
import Soulgem.SpecK.NatOps.Fast
import Soulgem.SpecK.NatOps.Num2
import Lean4Lean.Theory.Typing.Lemmas
import Soulgem.Spec.WF
import Soulgem.SpecK.NatOps.Weaken
import Soulgem.SpecK.NatOps.FMap

/-!
# Certified conversion

`inferF` is `infer` with a conversion step at each place the typing rules compare types: an
application's function type with a Π, its argument's type with the domain, and a binder's type
with a sort. Where the two are not syntactically equal, an untrusted search (`Conv.whnf`,
`Conv.eq`) proposes a target and a certificate, and `checkEq` checks the certificate against
lean4lean's rules: congruence, level equivalence, β, δ by a named definitional equation of the
environment, retyping, proof irrelevance, function eta, and native steps on numerals (`NatStep`).
`conv_sound` proves that every answer is a derivation, whatever the search returned; the only
hypothesis is `Conv.Sound`: the equations `Conv.ds` names belong to the environment, and a native
step's family is on only when its facts hold (`NumCert.lean` certifies them). The typings each rule needs are built forward by `inferF` itself
, so no lemma inverts a typing.

Fuel bounds the mutual recursion; `Conv.empty` has none, and with it every checker built on this
file answers exactly as the conversion-free one does.
-/

namespace Soulgem.SpecK.NatOps
open Lean4Lean Soulgem.Spec

/-- A conversion certificate: the rule `checkEq` applies at each node. -/
inductive Cert where
  | refl
  | symm (c : Cert)
  | trans (m : VExpr) (c₁ c₂ : Cert)
  | sort
  | const
  | app (cf ca : Cert)
  | lam (cA cb : Cert)
  | pi (cA cB : Cert)
  /-- `(λ A. e) e' ≡ e[e']`, with typing certificates for `e` and `e'`. -/
  | beta (cb ca : Cert)
  /-- `lhs ≡ rhs` of the equation named `c`, at levels `ls`. -/
  | delta (c : Name) (ls : List VLevel)
  /-- Retype: the pair at type `T`, through a certificate that its inferred type is `T`. -/
  | conv (T : VExpr) (cT c : Cert)
  /-- Proof irrelevance: two proofs of one proposition. -/
  | pirr
  /-- Function eta: `λ A. e↑ #0 ≡ e`, at `e`'s type `Π A B` (its domain retyped to the binder's). -/
  | eta
  /-- A native step on numerals (`NatStep`), at its type (`Nat` or `Bool`). -/
  | nat (q : NatStep)
  /-- The same step at Spec_K's literal images `natB` (`NatStep.lhsB`/`rhsB`), when the `lit` family holds (the
  environment has the Nat block): `trF` translates a literal to `natB n`, so steps on translated terms use these. -/
  | natB (q : NatStep)
  deriving Inhabited

/-- Cache misses one top-level check may spend, by default. -/
def workBudget : Nat := 1000000

/-- Entries a typing-cache generation holds by default (`Conv.cap`) before it clears: the caches keep every
intermediate term the search produced alive. -/
def cacheMax : Nat := 100000

/-- A typing-cache entry `(Γ, a, b) ↦ T` written as a question: the inference of `a` when
`a = b`, else the retype of `a` to `b` through `c` (`Fact.run`). Untrusted data: a fact enters a check's cache
only as a seed (`Conv.seeds`), and `Conv.Sound` asks every seed to hold (`Fact.Sound`). -/
structure Fact where
  Γ : List VExpr
  a : VExpr
  b : VExpr
  c : Cert
  T : VExpr
  deriving Inhabited

/-- The derivation a fact's entry stands for, at level bound 0 (the bound of `runLeaf`). -/
def Fact.Sound (env : VEnv) (f : Fact) : Prop := env.IsDefEq 0 f.Γ f.a f.b f.T

/-- The untrusted search and the equations certificates may unfold. -/
structure Conv where
  fuel : Nat
  whnf : List VExpr → VExpr → VExpr × Cert
  eq : List VExpr → VExpr → VExpr → Cert
  ds : Name → Option VDefEq
  /-- Cache misses one top-level check may spend. -/
  work : Nat := workBudget
  /-- Families of native numeral steps certified in the environment (`NumFam`). -/
  fams : List NumFam := []
  /-- Division's template holes (untrusted; read only behind checked equations). -/
  holes : DivModHoles := default
  /-- Bitwise's template holes (untrusted; read only behind checked rows). -/
  bitsHoles : BitsHoles := default
  /-- gcd's template holes (untrusted; read only behind checked equations). -/
  gcdHoles : GcdHoles := default
  /-- Ask a question whose terms use none of the innermost binders in the outer context, on the
  lowered terms, and weaken the answer back: the same question
  under different inner binders is then one cache entry. Sound when the environment is `Closed`
  (`Conv.Sound`'s third conjunct), which weakening needs. -/
  lower : Bool := false
  /-- Substitute through the memoized walks `instM`/`instLM`, so a term
  shared in the DAG is walked once and the result keeps its sharing. A per-item hint, off by default: the
  checker is then the tree-walking one, unchanged. -/
  share : Bool := false
  /-- Infer a closed compound term in `[]`, so its type is one cache entry
  whatever the context. A [] typing holds in every context when the environment is `Closed` (`HasType.weak0C`),
  `Conv.Sound`'s fourth conjunct; the closedness test is search, read by no proof. -/
  closedKey : Bool := false
  /-- The typing cache keeps its previous generation when it clears (`TCache.keep`). Any value is
  sound; it sets the fold's fresh caches (`Conv.cache`). -/
  keep : Bool := false
  /-- Entries one typing-cache generation holds before it clears (`TCache.cap`). Any value is
  sound: the cache's answers are checked derivations whatever its size. It bounds the fold's memory. -/
  cap : Nat := cacheMax
  /-- Facts a link check `runLeaf` of `Γ ⊢ l ≡ r` starts with in its typing cache
  (`seedCache`), proved by earlier checks (`batchOk`). None by default. Sound when every seed holds
  (`Conv.Sound`'s fifth conjunct). -/
  seeds : List VExpr → VExpr → VExpr → List Fact := fun _ _ _ => []

/-- No conversion. -/
def Conv.empty : Conv := { fuel := 0, whnf := fun _ T => (T, .refl), eq := fun _ _ _ => .refl, ds := fun _ => none }

/-- `cv` without lowering and without the closed key, the two that need `Closed`: sound in every larger
environment (`Conv.Sound.mono`). -/
def Conv.unlowered (cv : Conv) : Conv := { cv with lower := false, closedKey := false }

/-- Every equation `ds` names is one of the environment's, every certified family's facts hold,
the environment is closed if `cv` lowers questions or asks closed ones in `[]`, and every seed holds. -/
def Conv.Sound (cv : Conv) (env : VEnv) : Prop :=
  (∀ c df, cv.ds c = some df → env.defeqs df) ∧ (∀ f ∈ cv.fams, f.Facts env) ∧
    (cv.lower = true → Closed env) ∧ (cv.closedKey = true → Closed env) ∧
    (∀ Γ a b, ∀ f ∈ cv.seeds Γ a b, f.Sound env)

theorem Conv.empty_sound (env : VEnv) : Conv.empty.Sound env :=
  ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
    fun _ _ _ _ h => nomatch h⟩

/-- `Closed` does not pass to a larger environment, so the conversion that does is the unlowered one. -/
theorem Conv.Sound.mono {cv : Conv} {env env' : VEnv} (h : cv.Sound env) (le : env ≤ env') :
    cv.unlowered.Sound env' :=
  ⟨fun c df hd => le.defeqs (h.1 c df hd), (fun f hf => NumFam.Facts.mono le (h.2.1 f hf)), (fun h => nomatch h),
    (fun h => nomatch h), fun Γ a b f hf => (h.2.2.2.2 Γ a b f hf).mono le⟩

def levelsEqB (U : Nat) : List VLevel → List VLevel → Bool
  | [], [] => true
  | l :: ls, l' :: ls' => wfB U l' && levelEqB l l' && levelsEqB U ls ls'
  | _, _ => false

theorem levelsEqB_sound {U : Nat} : ∀ {ls ls' : List VLevel}, levelsEqB U ls ls' = true →
    (∀ l ∈ ls', l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ls'
  | [], [], _ => ⟨by simp, .nil⟩
  | _ :: _, _ :: _, h => by
    simp only [levelsEqB, Bool.and_eq_true] at h
    obtain ⟨⟨w, e⟩, h⟩ := h
    obtain ⟨hw, hf⟩ := levelsEqB_sound h
    exact ⟨fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ wfB_sound w) (hw l),
      .cons (levelEqB_sound e) hf⟩


/-- A cache key with its hash stored. `Hashable` returns `h`, so a lookup and the insert
after it hash the key once, and a resize moves keys without rehashing them (Std.HashMap stores no hashes: the
rehash was 16.9% of an omega item, 12.7% of Char.toLower._proof_1). `BEq` compares `h` first, then the key, so both
instances are lawful whatever `h` holds: `h` is in no soundness statement, and a wrong `h` can only miss. -/
structure HKey (κ : Type) where
  h : UInt64
  k : κ

instance {κ} [BEq κ] : BEq (HKey κ) := ⟨fun x y => x.h == y.h && x.k == y.k⟩
instance {κ} : Hashable (HKey κ) := ⟨HKey.h⟩

/-- `k` with its hash, computed here once. -/
@[inline] def HKey.of {κ} [KHash κ] (k : κ) : HKey κ := ⟨(KHash.kh k).toUInt64, k⟩

theorem HKey.beq_iff {κ} [BEq κ] {x y : HKey κ} : (x == y) = true ↔ (x.h == y.h) = true ∧ (x.k == y.k) = true := by
  show (x.h == y.h && x.k == y.k) = true ↔ _
  rw [Bool.and_eq_true]

instance {κ} [BEq κ] [EquivBEq κ] : EquivBEq (HKey κ) where
  rfl := HKey.beq_iff.mpr ⟨BEq.rfl, BEq.rfl⟩
  symm h := HKey.beq_iff.mpr ⟨BEq.symm (HKey.beq_iff.mp h).1, BEq.symm (HKey.beq_iff.mp h).2⟩
  trans h₁ h₂ := HKey.beq_iff.mpr
    ⟨BEq.trans (HKey.beq_iff.mp h₁).1 (HKey.beq_iff.mp h₂).1,
      BEq.trans (HKey.beq_iff.mp h₁).2 (HKey.beq_iff.mp h₂).2⟩

instance {κ} [BEq κ] : LawfulHashable (HKey κ) where
  hash_eq _ _ h := eq_of_beq (HKey.beq_iff.mp h).1

theorem HKey.eq_of_beq {κ} [BEq κ] [LawfulBEq κ] {x y : HKey κ} (h : (x == y) = true) : x.h = y.h ∧ x.k = y.k :=
  ⟨LawfulBEq.eq_of_beq (HKey.beq_iff.mp h).1, LawfulBEq.eq_of_beq (HKey.beq_iff.mp h).2⟩

/-- Derivations already made: `(Γ, a, b) ↦ T` records `Γ ⊢ a ≡ b : T`, an inferred type as
`(Γ, e, e) ↦ T` and a checked retype as `(Γ, X, Y) ↦ sort u` (`TCache.Sound`). A hit answers as a
fresh check would: without the cache the checker re-infers the same subterms and re-checks the same
retypes at every certificate node (80 repeats per distinct inference, 87 per conversion). -/
structure TCache where
  m : CMap (HKey (List VExpr × VExpr × VExpr)) VExpr := {}
  /-- The generation `m` held when it last filled, read after `m`. Empty unless
  `keep`. -/
  m0 : CMap (HKey (List VExpr × VExpr × VExpr)) VExpr := {}
  /-- Whether a full `m` moves to `m0` or is dropped (`Conv.keep`; any value is sound). -/
  keep : Bool := false
  /-- Entries `m` holds before it clears (`Conv.cap`; any value is sound). -/
  cap : Nat := cacheMax
  /-- Cache misses left: a check that runs out fails (checker incompleteness, never a
  wrong answer), so every check ends after at most `work` typing and substitution misses; the walk memos'
  misses do not spend, the walks being bounded by the term (structural recursion), not by `work`. -/
  work : Nat := 0
  /-- `(e, d) ↦ lowestLoose e d`: memoized so a term shared in the DAG is walked once (FA-6). -/
  lo : CMap (HKey (VExpr × Nat)) (Option Nat) := {}
  /-- `(false, e, k, d) ↦ lowerN k e d` and `(true, e, k, d) ↦ e.liftN k d`, memoized so the
  results keep the input's sharing. -/
  sh : CMap (HKey (Bool × VExpr × Nat × Nat)) VExpr := {}
  /-- `(b, a, k) ↦ b.inst a k`, memoized (`Conv.share`). -/
  ins : CMap (HKey (VExpr × VExpr × Nat)) VExpr := {}
  /-- `(ls, e) ↦ e.instL ls`, memoized (`Conv.share`). -/
  inl : CMap (HKey (List VLevel × VExpr)) VExpr := {}
  /-- Moved retypes checked through a lowered certificate, and those checked unmoved because the
  certificate did not lower (FA3-1; counts only, outside `TCache.Sound`). -/
  nLowered : Nat := 0
  nFallback : Nat := 0
  /-- `e ↦ looseRange e`, the closed key's closedness test: memoized so a term shared in
  the DAG is walked once; unmetered, and outside `TCache.Sound`, since no proof reads it. -/
  cl : CMap (HKey VExpr) Nat := {}

/-! Setters. `{ C with f := v }` builds
`⟨C.m, C.m0, ..⟩`, so in the kernel's evaluation of a check a field that no update writes (`cap`; `m0` with `keep`
off) becomes a chain of one projection per earlier update, re-walked at each read. A setter rebuilds the state by
`match`, which passes each field's value on. Each is `{ C with f := v }` by structure eta (`TCache.setM_eq` and the
rest, `rfl`). -/

@[inline] def TCache.setM (C : TCache) (x : CMap (HKey (List VExpr × VExpr × VExpr)) VExpr) : TCache :=
  match C with | ⟨_, m0, kp, cap, w, lo, sh, ins, inl, nl, nf, cl⟩ => ⟨x, m0, kp, cap, w, lo, sh, ins, inl, nl, nf, cl⟩
@[inline] def TCache.setM0M (C : TCache) (x0 x : CMap (HKey (List VExpr × VExpr × VExpr)) VExpr) : TCache :=
  match C with | ⟨_, _, kp, cap, w, lo, sh, ins, inl, nl, nf, cl⟩ => ⟨x, x0, kp, cap, w, lo, sh, ins, inl, nl, nf, cl⟩
@[inline] def TCache.setWork (C : TCache) (x : Nat) : TCache :=
  match C with | ⟨m, m0, kp, cap, _, lo, sh, ins, inl, nl, nf, cl⟩ => ⟨m, m0, kp, cap, x, lo, sh, ins, inl, nl, nf, cl⟩
@[inline] def TCache.setLo (C : TCache) (x : CMap (HKey (VExpr × Nat)) (Option Nat)) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, _, sh, ins, inl, nl, nf, cl⟩ => ⟨m, m0, kp, cap, w, x, sh, ins, inl, nl, nf, cl⟩
@[inline] def TCache.setSh (C : TCache) (x : CMap (HKey (Bool × VExpr × Nat × Nat)) VExpr) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, lo, _, ins, inl, nl, nf, cl⟩ => ⟨m, m0, kp, cap, w, lo, x, ins, inl, nl, nf, cl⟩
@[inline] def TCache.setIns (C : TCache) (x : CMap (HKey (VExpr × VExpr × Nat)) VExpr) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, lo, sh, _, inl, nl, nf, cl⟩ => ⟨m, m0, kp, cap, w, lo, sh, x, inl, nl, nf, cl⟩
@[inline] def TCache.setInl (C : TCache) (x : CMap (HKey (List VLevel × VExpr)) VExpr) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, lo, sh, ins, _, nl, nf, cl⟩ => ⟨m, m0, kp, cap, w, lo, sh, ins, x, nl, nf, cl⟩
@[inline] def TCache.setCl (C : TCache) (x : CMap (HKey VExpr) Nat) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, lo, sh, ins, inl, nl, nf, _⟩ => ⟨m, m0, kp, cap, w, lo, sh, ins, inl, nl, nf, x⟩
@[inline] def TCache.setNLowered (C : TCache) (x : Nat) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, lo, sh, ins, inl, _, nf, cl⟩ => ⟨m, m0, kp, cap, w, lo, sh, ins, inl, x, nf, cl⟩
@[inline] def TCache.setNFallback (C : TCache) (x : Nat) : TCache :=
  match C with | ⟨m, m0, kp, cap, w, lo, sh, ins, inl, nl, _, cl⟩ => ⟨m, m0, kp, cap, w, lo, sh, ins, inl, nl, x, cl⟩

theorem TCache.setM_eq {C : TCache} {x} : C.setM x = { C with m := x } := rfl
theorem TCache.setM0M_eq {C : TCache} {x0 x} : C.setM0M x0 x = { C with m0 := x0, m := x } := rfl
theorem TCache.setWork_eq {C : TCache} {x} : C.setWork x = { C with work := x } := rfl
theorem TCache.setLo_eq {C : TCache} {x} : C.setLo x = { C with lo := x } := rfl
theorem TCache.setSh_eq {C : TCache} {x} : C.setSh x = { C with sh := x } := rfl
theorem TCache.setIns_eq {C : TCache} {x} : C.setIns x = { C with ins := x } := rfl
theorem TCache.setInl_eq {C : TCache} {x} : C.setInl x = { C with inl := x } := rfl
theorem TCache.setCl_eq {C : TCache} {x} : C.setCl x = { C with cl := x } := rfl
theorem TCache.setNLowered_eq {C : TCache} {x} : C.setNLowered x = { C with nLowered := x } := rfl
theorem TCache.setNFallback_eq {C : TCache} {x} : C.setNFallback x = { C with nFallback := x } := rfl

/-- Why a check failed: a certificate refused, or the work budget or the fuel ran out. Only the
answer `.ok` carries a proof; the reason only labels a refusal. -/
inductive Fail | refuse | budget | fuel
  deriving Repr, BEq

instance : Alternative (Except Fail) where
  failure := .error .refuse
  orElse x y := match x with | .ok a => .ok a | .error _ => y ()

/-- The state with one cache miss spent, or `budget` when the budget is gone. -/
def TCache.spend (C : TCache) : Except Fail TCache :=
  if C.work = 0 then .error .budget else .ok (C.setWork (C.work - 1))

/-- Entries a walk memo (`lo`, `sh`) holds before it is cleared. Walk misses spend no budget, so this clear, not the
budget, bounds the memo, and a check at the default budget can clear it. -/
def walkMax : Nat := workBudget

/-- `m` with `k ↦ v`, cleared first when full at `walkMax`. -/
def bInsertW {κ ν} [BEq κ] [Hashable κ] (m : CMap κ ν) (k : κ) (v : ν) : CMap κ ν :=
  (if m.size < walkMax then m else {}).insert k v

/-- The typing cache with `k ↦ v`. A full `m` (at `C.cap`) is replaced by an empty map. Under `keep` the full map
becomes `m0` instead of being dropped: a key from the last generation still hits. Each map holds at most `C.cap`
entries, at least one (`TCache.insertM_size`). -/
def TCache.insertM (C : TCache) (k : HKey (List VExpr × VExpr × VExpr)) (v : VExpr) : TCache :=
  if C.m.size < C.cap then C.setM (C.m.insert k v)
  else if C.keep then C.setM0M C.m (({} : CMap _ _).insert k v)
  else C.setM (({} : CMap _ _).insert k v)

/-- The memory bound: an insert keeps the cap and each generation at `C.cap` entries
or fewer (`C.cap ≥ 1`), so the typing cache holds at most `2 * C.cap`. -/
theorem TCache.insertM_size {C : TCache} {k v} (h1 : 1 ≤ C.cap) (h : C.m.size ≤ C.cap ∧ C.m0.size ≤ C.cap) :
    (C.insertM k v).cap = C.cap ∧ (C.insertM k v).m.size ≤ C.cap ∧ (C.insertM k v).m0.size ≤ C.cap := by
  unfold TCache.insertM
  split
  · exact ⟨rfl, Nat.le_trans (CMap.size_insert_le _ _ _) (by omega), h.2⟩
  · split
    · exact ⟨rfl, Nat.le_trans (CMap.size_insert_le _ _ _) (by simpa using h1), h.1⟩
    · exact ⟨rfl, Nat.le_trans (CMap.size_insert_le _ _ _) (by simpa using h1), h.2⟩

/-- (S), with `keep` off an insert never writes `m0` and keeps `keep` off. -/
theorem TCache.insertM_of_keep_false {C : TCache} {k v} (h : C.keep = false) :
    (C.insertM k v).m0 = C.m0 ∧ (C.insertM k v).keep = false := by
  unfold TCache.insertM
  split
  · exact ⟨rfl, h⟩
  · rw [if_neg (by simp [h])]; exact ⟨rfl, h⟩

/-- (S): with `keep` off, `insertM` is the earlier `bInsert` on `m`. -/
theorem TCache.insertM_eq_of_keep_false {C : TCache} {k v} (h : C.keep = false) :
    C.insertM k v = { C with m := (if C.m.size < C.cap then C.m else
      ({} : CMap _ _)).insert k v } := by
  unfold TCache.insertM
  by_cases hs : C.m.size < C.cap <;> simp [hs, h, TCache.setM_eq]

/-- The typing cache's answer for `key`: the current generation, then the previous one. -/
@[inline] def TCache.find? (C : TCache) (key : HKey (List VExpr × VExpr × VExpr)) : Option VExpr :=
  match C.m[key]? with
  | some T => some T
  | none => C.m0[key]?

/-- (S), with `m0` empty a lookup is the one-generation lookup. -/
theorem TCache.find?_of_m0_empty {C : TCache} {key} (h : C.m0 = {}) : C.find? key = C.m[key]? := by
  unfold TCache.find?
  split
  · rename_i hm; exact hm.symm
  · rename_i hm; rw [h, CMap.getElem?_empty, hm]

/-- Promote on hit: `find?`, and a key found in `m0` alone is also inserted into
`m` through `insertM`, so an entry asked at least once per generation survives every rotation instead of being
dropped with `m0` at the next one. The cache's bound stays `insertM`'s (`TCache.findP_size`), so this is an
eviction policy, not a larger cache. The answer is `find?`'s (`TCache.findP_fst`); with `m0` empty, which is every
state when `keep` is off, the state is unchanged too (`TCache.findP_of_m0_empty`). -/
@[inline] def TCache.findP (C : TCache) (key : HKey (List VExpr × VExpr × VExpr)) : Option VExpr × TCache :=
  match C.m[key]? with
  | some T => (some T, C)
  | none =>
    match C.m0[key]? with
    | some T => (some T, C.insertM key T)
    | none => (none, C)

/-- Promotion changes which entries the cache keeps, never an answer. -/
theorem TCache.findP_fst {C : TCache} {key} : (C.findP key).1 = C.find? key := by
  unfold TCache.findP TCache.find?
  split
  · rfl
  · split <;> rename_i hm0 <;> simp [hm0]

/-- (S) for promotion: with `m0` empty a promoting lookup is the one-generation lookup and leaves the state alone. With
`keep` off `m0` stays empty: it starts empty in every checker state (`{ work, keep, cap }` at the Conv and Fold
entry points, `{ work }` with `keep` off at the numeral sites NumCert, NumDiv and NumEntry), the only write to it is
`insertM`'s `keep` branch (`TCache.insertM_of_keep_false`), and no other update names it. -/
theorem TCache.findP_of_m0_empty {C : TCache} {key} (h : C.m0 = {}) : C.findP key = (C.m[key]?, C) := by
  unfold TCache.findP
  split
  · rename_i hm; rw [hm]
  · rename_i hm; rw [h, CMap.getElem?_empty, hm]

/-- The memory bound holds through a promoting lookup: its state is the cache or one `insertM` of it. -/
theorem TCache.findP_size {C : TCache} {key} (h1 : 1 ≤ C.cap) (h : C.m.size ≤ C.cap ∧ C.m0.size ≤ C.cap) :
    (C.findP key).2.cap = C.cap ∧ (C.findP key).2.m.size ≤ C.cap ∧ (C.findP key).2.m0.size ≤ C.cap := by
  unfold TCache.findP
  split
  · exact ⟨rfl, h⟩
  · split
    · exact TCache.insertM_size h1 h
    · exact ⟨rfl, h⟩

/-- The checker's monad: failure, and the typing cache. -/
abbrev CM := StateT TCache (Except Fail)

/-- The derivation of `a ≡ b` in `Γ` from the cache, or `x` run with one cache miss spent and its
answer stored. A hit, promoted or not (`TCache.findP`), spends nothing: the budget counts misses
(typing misses here, substitution misses in `instR`; a miss runs `x`), and a promotion is no miss,
it re-files an answer already derived. Each promotion is one map insert done by a lookup the
checker makes anyway, so promotions add no step the budget must bound. -/
def cached (Γ : List VExpr) (a b : VExpr) (x : CM VExpr) : CM VExpr :=
  fun C => let key := HKey.of (Γ, a, b); match C.findP key with
  | (some T, C) => .ok (T, C)
  | (none, C) => C.spend.bind fun C =>
    (do let T ← x; modify fun (C : TCache) => C.insertM key T; pure T).run C

/-! ## Lowering

A question whose terms use none of the innermost `k` binders of `Γ` is asked in `Γ.drop k` on the
terms lowered by `k`, and its answer weakened back (`IsDefEq.weakNC`). The walks that find `k` and
lower and lift terms are memoized in the cache, so a term shared in the DAG is walked once; memo misses are
free (u3w): the walks recurse on the term, and `walkMax`'s clear bounds the memos. -/

/-- The smaller of two optional indices (`none`: no index). -/
def minO : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The smallest loose bound variable of `e` under `d` binders, relative to the outside (`none`: none). -/
def lowestLoose : VExpr → Nat → Option Nat
  | .bvar i, d => if d ≤ i then some (i - d) else none
  | .app f a, d => minO (lowestLoose f d) (lowestLoose a d)
  | .lam A b, d => minO (lowestLoose A d) (lowestLoose b (d + 1))
  | .forallE A b, d => minO (lowestLoose A d) (lowestLoose b (d + 1))
  | .sort _, _ => none
  | .const .., _ => none

/-- `e` with every loose bound variable under `d` binders lowered by `k`. -/
def lowerN (k : Nat) : VExpr → Nat → VExpr
  | .bvar i, d => if d ≤ i then .bvar (i - k) else .bvar i
  | .app f a, d => .app (lowerN k f d) (lowerN k a d)
  | .lam A b, d => .lam (lowerN k A d) (lowerN k b (d + 1))
  | .forallE A b, d => .forallE (lowerN k A d) (lowerN k b (d + 1))
  | .sort u, _ => .sort u
  | .const c ls, _ => .const c ls

/-- `(e, d)`'s answer from the memo, or `x` run (no budget spent) and its answer remembered. -/
def memoLo (e : VExpr) (d : Nat) (x : CM (Option Nat)) : CM (Option Nat) :=
  fun C => let key := HKey.of (e, d); match C.lo[key]? with
  | some r => .ok (r, C)
  | none =>  -- a walk miss spends no budget; walks recurse on the term only
    (do let r ← x; modify fun (C : TCache) => C.setLo (bInsertW C.lo key r); pure r).run C

/-- `(t, e, k, d)`'s answer from the memo, or `x` run (no budget spent) and its answer remembered. -/
def memoSh (t : Bool) (e : VExpr) (k d : Nat) (x : CM VExpr) : CM VExpr :=
  fun C => let key := HKey.of (t, e, k, d); match C.sh[key]? with
  | some r => .ok (r, C)
  | none =>  -- a walk miss spends no budget; walks recurse on the term only
    (do let r ← x; modify fun (C : TCache) => C.setSh (bInsertW C.sh key r); pure r).run C

/-- `lowestLoose e d`, memoized. -/
def loM : VExpr → Nat → CM (Option Nat)
  | .bvar i, d => pure (if d ≤ i then some (i - d) else none)
  | .app f a, d => memoLo (.app f a) d do return minO (← loM f d) (← loM a d)
  | .lam A b, d => memoLo (.lam A b) d do return minO (← loM A d) (← loM b (d + 1))
  | .forallE A b, d => memoLo (.forallE A b) d do return minO (← loM A d) (← loM b (d + 1))
  | .sort _, _ => pure none
  | .const .., _ => pure none

/-- `lowerN k e d`, memoized (the result keeps the input's sharing). -/
def lowerM (k : Nat) : VExpr → Nat → CM VExpr
  | .bvar i, d => pure (if d ≤ i then .bvar (i - k) else .bvar i)
  | .app f a, d => memoSh false (.app f a) k d do return .app (← lowerM k f d) (← lowerM k a d)
  | .lam A b, d => memoSh false (.lam A b) k d do return .lam (← lowerM k A d) (← lowerM k b (d + 1))
  | .forallE A b, d => memoSh false (.forallE A b) k d do
      return .forallE (← lowerM k A d) (← lowerM k b (d + 1))
  | .sort u, _ => pure (.sort u)
  | .const c ls, _ => pure (.const c ls)

/-- `e.liftN k d`, memoized. -/
def liftM (k : Nat) : VExpr → Nat → CM VExpr
  | .bvar i, d => pure (.bvar (liftVar k i d))
  | .app f a, d => memoSh true (.app f a) k d do return .app (← liftM k f d) (← liftM k a d)
  | .lam A b, d => memoSh true (.lam A b) k d do return .lam (← liftM k A d) (← liftM k b (d + 1))
  | .forallE A b, d => memoSh true (.forallE A b) k d do
      return .forallE (← liftM k A d) (← liftM k b (d + 1))
  | .sort u, _ => pure (.sort u)
  | .const c ls, _ => pure (.const c ls)

/-! ## Memoized substitution -/

/-- `(b, a, k)`'s answer from the memo, or `x` run with one miss spent and its answer remembered. -/
def memoIns (b a : VExpr) (k : Nat) (x : CM VExpr) : CM VExpr :=
  fun C => let key := HKey.of (b, a, k); match C.ins[key]? with
  | some r => .ok (r, C)
  | none => C.spend.bind fun C =>
    (do let r ← x; modify fun (C : TCache) => C.setIns (bInsertW C.ins key r); pure r).run C

/-- `(ls, e)`'s answer from the memo, or `x` run with one miss spent and its answer remembered. -/
def memoInl (ls : List VLevel) (e : VExpr) (x : CM VExpr) : CM VExpr :=
  fun C => let key := HKey.of (ls, e); match C.inl[key]? with
  | some r => .ok (r, C)
  | none => C.spend.bind fun C =>
    (do let r ← x; modify fun (C : TCache) => C.setInl (bInsertW C.inl key r); pure r).run C

/-- `b.inst a k`, memoized. A subterm with no loose variable at or above `k` (`loM`, memoized) is returned
itself (the matched object, by the `b@` patterns), so the result shares every such subterm with `b` by pointer;
the argument's lift is `liftM`'s, memoized too. -/
def instM (a : VExpr) : VExpr → Nat → CM VExpr
  | .bvar i, k => if i < k then pure (.bvar i) else if i = k then liftM k a 0 else pure (.bvar (i - 1))
  | b@(.app f x), k => do
    if (← loM b k).isNone then return b
    memoIns b a k do return .app (← instM a f k) (← instM a x k)
  | b@(.lam A x), k => do
    if (← loM b k).isNone then return b
    memoIns b a k do return .lam (← instM a A k) (← instM a x (k + 1))
  | b@(.forallE A x), k => do
    if (← loM b k).isNone then return b
    memoIns b a k do return .forallE (← instM a A k) (← instM a x (k + 1))
  | .sort u, _ => pure (.sort u)
  | .const c ls, _ => pure (.const c ls)

/-- `e.instL ls`, memoized. -/
def instLM (ls : List VLevel) : VExpr → CM VExpr
  | .bvar i => pure (.bvar i)
  | .sort u => pure (.sort (u.inst ls))
  | .const c us => pure (.const c (us.map (VLevel.inst ls)))
  | .app f a => memoInl ls (.app f a) do return .app (← instLM ls f) (← instLM ls a)
  | .lam A b => memoInl ls (.lam A b) do return .lam (← instLM ls A) (← instLM ls b)
  | .forallE A b => memoInl ls (.forallE A b) do return .forallE (← instLM ls A) (← instLM ls b)

/-- `b.inst a`: memoized under the `share` hint, else the tree walk. -/
def instR (cv : Conv) (b a : VExpr) : CM VExpr :=
  if cv.share then instM a b 0 else pure (b.inst a)

/-- `e.instL ls`: memoized under the `share` hint, else the tree walk. -/
def instLR (cv : Conv) (ls : List VLevel) (e : VExpr) : CM VExpr :=
  if cv.share then instLM ls e else pure (e.instL ls)

/-- `n`, lowered to the index in `o` if there is one. -/
def kOf (n : Nat) : Option Nat → Nat
  | some j => min n j
  | none => n

/-- `m` lowered by `k` at depth `d`, or `none` when it uses one of the `k` dropped binders. -/
def lowerTmM (k : Nat) (m : VExpr) (d : Nat) : CM (Option VExpr) := do
  match ← loM m d with
  | some j => if j < k then pure none else some <$> lowerM k m d
  | none => some <$> lowerM k m d

/-- `c` with every term inside lowered by `k` at its binder depth (as `checkEq` reads it), or `none` when a term
uses a dropped binder. A moved retype checks it in the outer context; any certificate is sound, so this is a choice
of certificate, not an obligation. -/
def lowerCertM (k : Nat) : Cert → Nat → CM (Option Cert)
  | .trans m c₁ c₂, d => do
      let some m' ← lowerTmM k m d | pure none
      let some c₁' ← lowerCertM k c₁ d | pure none
      let some c₂' ← lowerCertM k c₂ d | pure none
      pure (some (.trans m' c₁' c₂'))
  | .conv T cT c, d => do
      let some T' ← lowerTmM k T d | pure none
      let some cT' ← lowerCertM k cT d | pure none
      let some c' ← lowerCertM k c d | pure none
      pure (some (.conv T' cT' c'))
  | .symm c, d => do
      let some c' ← lowerCertM k c d | pure none
      pure (some (.symm c'))
  | .app cf ca, d => do
      let some cf' ← lowerCertM k cf d | pure none
      let some ca' ← lowerCertM k ca d | pure none
      pure (some (.app cf' ca'))
  | .lam cA cb, d => do
      let some cA' ← lowerCertM k cA d | pure none
      let some cb' ← lowerCertM k cb (d + 1) | pure none
      pure (some (.lam cA' cb'))
  | .pi cA cB, d => do
      let some cA' ← lowerCertM k cA d | pure none
      let some cB' ← lowerCertM k cB (d + 1) | pure none
      pure (some (.pi cA' cB'))
  | .beta cb ca, d => do
      let some cb' ← lowerCertM k cb (d + 1) | pure none
      let some ca' ← lowerCertM k ca d | pure none
      pure (some (.beta cb' ca'))
  | .refl, _ => pure (some .refl)
  | .sort, _ => pure (some .sort)
  | .const, _ => pure (some .const)
  | .delta c ls, _ => pure (some (.delta c ls))
  | .pirr, _ => pure (some .pirr)
  | .eta, _ => pure (some .eta)
  | .nat q, _ => pure (some (.nat q))
  | .natB q, _ => pure (some (.natB q))

/-- How many innermost binders of `Γ` the compound term `e` leaves unused, when `cv` lowers (else 0). -/
def lowerK (cv : Conv) (Γ : List VExpr) (e : VExpr) : CM Nat :=
  if cv.lower then
    match e with
    | .app .. | .lam .. | .forallE .. => do return kOf Γ.length (← loM e 0)
    | _ => pure 0
  else pure 0

/-- How many innermost binders of `Γ` both `X` and `Y` leave unused, when `cv` lowers (else 0). -/
def lowerK2 (cv : Conv) (Γ : List VExpr) (X Y : VExpr) : CM Nat :=
  if cv.lower then do return kOf (kOf Γ.length (← loM X 0)) (← loM Y 0) else pure 0

/-- The sort `S` is: syntactically, or through the search's head normal form and the certificate
check `chk` (a type such as `(fun _ => Prop) x` is a sort only after β). -/
def toSort (cv : Conv) (Γ : List VExpr) (S : VExpr) (chk : VExpr → VExpr → Cert → CM VExpr) :
    CM VLevel :=
  match S with
  | .sort u => pure u
  | _ =>
    match cv.whnf Γ S with
    | (.sort u, c) => do
      match ← chk S (.sort u) c with
      | .sort _ => pure u
      | _ => failure
    | _ => failure

/-- The cache's answer for `a ≡ b` in `Γ`, if any (spends nothing; an `m0` hit is promoted, `TCache.findP`). -/
def lookupM (Γ : List VExpr) (a b : VExpr) : CM (Option VExpr) :=
  fun C => .ok (C.findP (HKey.of (Γ, a, b)))

/-! ## The closed key

A closed compound term's type is inferred in `[]`, whatever the context: the same term under different binders is
then one cache entry. Lowering asks the same question at `k = |Γ|`, through metered walks; the closed key tests
closedness through `cl`, unmetered, and only after the `(Γ, e, e)` lookup misses. The test is search: `[] ⊢ e : T`
weakens to `Γ ⊢ e : T` (`HasType.weak0C`) whatever it answered, and an open term asked in `[]` only fails. -/

/-- The least `n` such that `e` has no loose bound variable at or above `n` (`0`: closed). -/
def looseRange : VExpr → Nat
  | .bvar i => i + 1
  | .app f a => max (looseRange f) (looseRange a)
  | .lam A b | .forallE A b => max (looseRange A) (looseRange b - 1)
  | .sort _ | .const .. => 0

/-- `e`'s answer from `cl`, or `x` run and its answer remembered (no miss spent). -/
def memoCl (e : VExpr) (x : CM Nat) : CM Nat :=
  fun C => let key := HKey.of e; match C.cl[key]? with
  | some r => .ok (r, C)
  | none => (do let r ← x; modify fun (C : TCache) => C.setCl (bInsertW C.cl key r); pure r).run C

/-- `looseRange e`, memoized in `cl`. -/
def rangeM : VExpr → CM Nat
  | .bvar i => pure (i + 1)
  | .app f a => memoCl (.app f a) do return max (← rangeM f) (← rangeM a)
  | .lam A b => memoCl (.lam A b) do return max (← rangeM A) ((← rangeM b) - 1)
  | .forallE A b => memoCl (.forallE A b) do return max (← rangeM A) ((← rangeM b) - 1)
  | .sort _ | .const .. => pure 0

/-- The closed key's question for `inferF` on `e` in `Γ`. -/
inductive ClosedQ
  /-- `(Γ, e, e)` is cached: its type. -/
  | hit (T : VExpr)
  /-- Not cached and closed: ask in `[]`. -/
  | closed
  /-- Neither, or the closed key does not apply: the path without it. -/
  | other

/-- The cached type of `e` in `Γ`, else whether `e` is closed. -/
def closedQC (Γ : List VExpr) (e : VExpr) : CM ClosedQ := do
  match ← lookupM Γ e e with
  | some T => pure (.hit T)
  | none => return if (← rangeM e) = 0 then .closed else .other

/-- Under `cv.closedKey`, for a compound `e` in a nonempty `Γ`: `closedQC`. -/
def closedQ (cv : Conv) (Γ : List VExpr) (e : VExpr) : CM ClosedQ :=
  if cv.closedKey && !Γ.isEmpty then
    match e with
    | .app .. | .lam .. | .forallE .. => closedQC Γ e
    | _ => pure .other
  else pure .other

/-- (S), with the key off, the closed key's question touches no state and takes the plain path. -/
theorem closedQ_of_off {cv : Conv} {Γ : List VExpr} {e : VExpr} (h : cv.closedKey = false) :
    closedQ cv Γ e = pure .other := by
  simp [closedQ, h]

/-- Count a moved retype checked through its lowered certificate (diagnostic, read by Gen's FOLD_EQCOST). -/
def tallyLowered : CM Unit := modify fun C => C.setNLowered (C.nLowered + 1)

/-- Count a moved retype whose certificate did not lower, checked unmoved instead. -/
def tallyFallback : CM Unit := modify fun C => C.setNFallback (C.nFallback + 1)

/-- `X ≡ Y` at a sort in `Γ` through `c`, from the cache or checked with `chk` (the answer is cached).
`c` is a `Thunk`: the certificate, often a call into the search, is built on the first cache miss that needs it
and cached in the thunk, so a fallback that reads it again (`movedQ` then `retyAt`) does not search twice. -/
def retyQ (cv : Conv) (Γ : List VExpr) (X Y : VExpr) (c : Thunk Cert)
    (chk : List VExpr → VExpr → VExpr → Cert → CM VExpr) : CM VExpr :=
  cached Γ X Y (do pure (.sort (← toSort cv Γ (← chk Γ X Y c.get) (chk Γ))))

/-- `X ≡ Y` at a sort in `Γ` itself, through `c` (no lowering). -/
def retyAt (cv : Conv) (Γ : List VExpr) (X Y : VExpr) (c : Thunk Cert)
    (chk : List VExpr → VExpr → VExpr → Cert → CM VExpr) : CM Unit := do
  match ← retyQ cv Γ X Y c chk with
  | .sort _ => pure ()
  | _ => failure

/-- The moved retype `X' ≡ Y'` in `Γ'`: from the cache, else through `c` lowered by `k`; `none` when `c` does not
lower (the caller then checks `c` unmoved). The certificate is walked only on a
miss. -/
def movedQ (cv : Conv) (k : Nat) (Γ' : List VExpr) (X' Y' : VExpr) (c : Thunk Cert)
    (chk : List VExpr → VExpr → VExpr → Cert → CM VExpr) : CM (Option VExpr) := do
  match ← lookupM Γ' X' Y' with
  | some T => pure (some T)
  | none =>
    match ← lowerCertM k c.get 0 with
    | some c' =>
      tallyLowered
      let T ← retyQ cv Γ' X' Y' (Thunk.pure c') chk
      pure (some T)
    | none =>
      tallyFallback
      pure none

/-- `X ≡ Y` at a sort in `Γ`: syntactically, from the cache, or by checking the certificate `c`
with `chk` (remembered with the sort). A pair that leaves `k` innermost binders unused is asked in
`Γ.drop k` with `c` lowered (re-searching there can cycle to the step budget); a certificate
that does not lower is checked in `Γ`. `c` is a thunk (see `retyQ`): a syntactic or cached answer never runs the
search that builds it. -/
def retyM (cv : Conv) (Γ : List VExpr) (X Y : VExpr) (c : Thunk Cert)
    (chk : List VExpr → VExpr → VExpr → Cert → CM VExpr) : CM Unit :=
  if X = Y then pure () else do
    let k ← lowerK2 cv Γ X Y
    if 0 < k then
      let X' ← lowerM k X 0
      let Y' ← lowerM k Y 0
      match ← movedQ cv k (Γ.drop k) X' Y' c chk with
      | some (.sort _) => pure ()
      | some _ => failure
      | none => retyAt cv Γ X Y c chk
    else retyAt cv Γ X Y c chk

variable (env : VEnv) (U : Nat) (cv : Conv)

mutual
def inferF : Nat → List VExpr → VExpr → CM VExpr
  | 0, _, _ => throw .fuel
  | n + 1, Γ, e => do
      match ← closedQ cv Γ e with
      | .hit T => pure T
      | .closed => inferF n [] e
      | .other =>
        let k ← lowerK cv Γ e
        if 0 < k then
          -- in `Γ.drop k`, on the lowered term; the type weakened back
          let T ← inferF n (Γ.drop k) (← lowerM k e 0)
          liftM k T 0
        else
        match e with
        | .bvar i => match lookupTy Γ i with | some T => pure T | none => failure
        | .sort _ => checkEq n Γ e e .sort
        | .const .. => checkEq n Γ e e .const
        | .app f a => cached Γ e e do
          let Tf ← inferF n Γ f
          match Tf with
          | .forallE A B =>
            -- already a Π: no search, and no retype of `Tf` to itself (a full term compare under the kernel)
            let Ta ← inferF n Γ a
            retyM cv Γ Ta A (Thunk.mk fun _ => cv.eq Γ Ta A) (checkEq n)
            instR cv B a
          | _ =>
          match cv.whnf Γ Tf with
          | (.forallE A B, c) =>
            retyM cv Γ Tf (.forallE A B) (Thunk.pure c) (checkEq n)
            let Ta ← inferF n Γ a
            retyM cv Γ Ta A (Thunk.mk fun _ => cv.eq Γ Ta A) (checkEq n)
            instR cv B a
          | _ => failure
        | .lam A body => cached Γ e e do
          let TA ← inferF n Γ A
          match TA with
          | .sort _ =>
            let B ← inferF n (A :: Γ) body
            pure (.forallE A B)
          | _ =>
          match cv.whnf Γ TA with
          | (.sort u, c) =>
            retyM cv Γ TA (.sort u) (Thunk.pure c) (checkEq n)
            let B ← inferF n (A :: Γ) body
            pure (.forallE A B)
          | _ => failure
        | .forallE A B => cached Γ e e do
          let TA ← inferF n Γ A
          let TB ← inferF n (A :: Γ) B
          match TA, TB with
          | .sort u, .sort v => pure (.sort (.imax u v))
          | _, _ =>
          match cv.whnf Γ TA, cv.whnf (A :: Γ) TB with
          | (.sort u, c), (.sort v, c') =>
            retyM cv Γ TA (.sort u) (Thunk.pure c) (checkEq n)
            retyM cv (A :: Γ) TB (.sort v) (Thunk.pure c') (checkEq n)
            pure (.sort (.imax u v))
          | _, _ => failure

def checkEq : Nat → List VExpr → VExpr → VExpr → Cert → CM VExpr
  | 0, _, _, _, _ => throw .fuel
  | n + 1, Γ, e₁, e₂, c =>
    match c with
    | .refl => if e₁ = e₂ then inferF n Γ e₁ else failure
    | .symm c => checkEq n Γ e₂ e₁ c
    | .trans m c₁ c₂ => do
      let T₁ ← checkEq n Γ e₁ m c₁
      let T₂ ← checkEq n Γ m e₂ c₂
      retyM cv Γ T₂ T₁ (Thunk.mk fun _ => cv.eq Γ T₂ T₁) (checkEq n)
      pure T₁
    | .sort =>
      match e₁, e₂ with
      | .sort l, .sort l' =>
        if wfB U l && wfB U l' && levelEqB l l' then pure (.sort l.succ) else failure
      | _, _ => failure
    | .const =>
      match e₁, e₂ with
      | .const c ls, .const c' ls' =>
        if c = c' then
          match env.constants c with
          | some ci =>
            if ls.length = ci.uvars ∧ ls.all (wfB U) ∧ levelsEqB U ls ls' then
              instLR cv ls ci.type else failure
          | none => failure
        else failure
      | _, _ => failure
    | .app cf ca =>
      match e₁, e₂ with
      | .app f a, .app f' a' => do
        let Tf ← checkEq n Γ f f' cf
        let A' ← checkEq n Γ a a' ca
        match Tf with
        | .forallE A B =>
          retyM cv Γ A' A (Thunk.mk fun _ => cv.eq Γ A' A) (checkEq n)
          instR cv B a
        | _ =>
        match cv.whnf Γ Tf with
        | (.forallE A B, cT) =>
          retyM cv Γ Tf (.forallE A B) (Thunk.pure cT) (checkEq n)
          retyM cv Γ A' A (Thunk.mk fun _ => cv.eq Γ A' A) (checkEq n)
          instR cv B a
        | _ => failure
      | _, _ => failure
    | .lam cA cb =>
      match e₁, e₂ with
      | .lam A b, .lam A' b' => do
        let S ← checkEq n Γ A A' cA
        let B ← checkEq n (A :: Γ) b b' cb
        let _ ← toSort cv Γ S (checkEq n Γ)
        pure (.forallE A B)
      | _, _ => failure
    | .pi cA cB =>
      match e₁, e₂ with
      | .forallE A B, .forallE A' B' => do
        let S ← checkEq n Γ A A' cA
        let S' ← checkEq n (A :: Γ) B B' cB
        let u ← toSort cv Γ S (checkEq n Γ)
        let v ← toSort cv (A :: Γ) S' (checkEq n (A :: Γ))
        pure (.sort (.imax u v))
      | _, _ => failure
    | .beta cb ca =>
      match e₁ with
      | .app (.lam A e) e' => do
        let r ← instR cv e e'
        if e₂ = r then do
          let B ← checkEq n (A :: Γ) e e cb
          let A' ← checkEq n Γ e' e' ca
          retyM cv Γ A' A (Thunk.mk fun _ => cv.eq Γ A' A) (checkEq n)
          instR cv B e'
        else failure
      | _ => failure
    | .delta c ls =>
      match cv.ds c with
      | some df => do
        -- the right side is substituted only when the left side matched, as the tree-walking `∧` did
        let L ← instLR cv ls df.lhs
        if e₁ = L then
          let R ← instLR cv ls df.rhs
          if e₂ = R ∧ ls.length = df.uvars ∧ ls.all (wfB U) then
            instLR cv ls df.type else failure
        else failure
      | none => failure
    | .conv T cT c => do
      let T₁ ← checkEq n Γ e₁ e₂ c
      let S ← checkEq n Γ T₁ T cT
      let _ ← toSort cv Γ S (checkEq n Γ)
      pure T
    | .pirr => do
      let P ← inferF n Γ e₁
      let P' ← inferF n Γ e₂
      retyM cv Γ P' P (Thunk.mk fun _ => cv.eq Γ P' P) (checkEq n)
      let S ← inferF n Γ P
      let u ← toSort cv Γ S (checkEq n Γ)
      if wfB U u && levelEqB u .zero then pure P else failure
    | .eta =>
      match e₁ with
      | .lam A (.app f (.bvar 0)) =>
        if f = e₂.lift then do
          let T ← inferF n Γ e₂
          match cv.whnf Γ T with
          | (.forallE A' B, cT) =>
            retyM cv Γ T (.forallE A' B) (Thunk.pure cT) (checkEq n)
            retyM cv Γ (.forallE A' B) (.forallE A B) (Thunk.mk fun _ => cv.eq Γ (.forallE A' B) (.forallE A B))
              (checkEq n)
            pure (.forallE A B)
          | _ => failure
        else failure
      | _ => failure
    | .nat q => if certified cv.fams q ∧ e₁ = q.lhs ∧ e₂ = q.rhs then pure q.ty else failure
    | .natB q =>
      if certified cv.fams q ∧ cv.fams.contains .lit ∧ e₁ = q.lhsB ∧ e₂ = q.rhsB then pure q.ty else failure
end

/-! ## Soundness -/

/-- Every cached type is a typing and every cached conversion a derivation; every memoized walk
answers as the function it memoizes. -/
structure TCache.Sound (C : TCache) : Prop where
  m : ∀ {h Γ a b T}, C.m[(⟨h, ((Γ : List VExpr), (a : VExpr), (b : VExpr))⟩ : HKey _)]? = some T →
    env.IsDefEq U Γ a b T
  m0 : ∀ {h Γ a b T}, C.m0[(⟨h, ((Γ : List VExpr), (a : VExpr), (b : VExpr))⟩ : HKey _)]? = some T →
    env.IsDefEq U Γ a b T
  lo : ∀ {h e d r}, C.lo[(⟨h, ((e : VExpr), (d : Nat))⟩ : HKey _)]? = some r → r = lowestLoose e d
  sh : ∀ {h t e k d r}, C.sh[(⟨h, ((t : Bool), (e : VExpr), (k : Nat), (d : Nat))⟩ : HKey _)]? = some r →
    r = if t then e.liftN k d else lowerN k e d
  ins : ∀ {h b a k r}, C.ins[(⟨h, ((b : VExpr), (a : VExpr), (k : Nat))⟩ : HKey _)]? = some r → r = b.inst a k
  inl : ∀ {h ls e r}, C.inl[(⟨h, ((ls : List VLevel), (e : VExpr))⟩ : HKey _)]? = some r → r = e.instL ls

/-- `x` keeps the cache sound, and every answer satisfies `P`. -/
def Ok {α} (P : α → Prop) (x : CM α) : Prop :=
  ∀ C a C', TCache.Sound env U C → x.run C = .ok (a, C') → TCache.Sound env U C' ∧ P a

variable {env U cv}

theorem TCache.Sound.fresh (w : Nat) (g : Bool := false) (c : Nat := cacheMax) :
    TCache.Sound env U { work := w, keep := g, cap := c } :=
  ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
    fun h => by simp at h, fun h => by simp at h⟩

theorem TCache.Sound.spend {C C' : TCache} (hC : TCache.Sound env U C) (h : C.spend = .ok C') :
    TCache.Sound env U C' := by
  unfold TCache.spend at h; split at h <;> cases h; exact ⟨hC.m, hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩

/-- `m` with `k ↦ T` keeps it sound when the derivation holds. -/
theorem TCache.Sound.insertMap {m : CMap (HKey (List VExpr × VExpr × VExpr)) VExpr} {Γ a b T hk}
    (hm : ∀ {h Γ a b T}, m[(⟨h, ((Γ : List VExpr), (a : VExpr), (b : VExpr))⟩ : HKey _)]? = some T →
      env.IsDefEq U Γ a b T)
    (h : env.IsDefEq U Γ a b T) :
    ∀ {h' Γ' a' b' T'}, (m.insert ⟨hk, (Γ, a, b)⟩ T)[(⟨h', ((Γ' : List VExpr), (a' : VExpr), (b' : VExpr))⟩ :
      HKey _)]? = some T' → env.IsDefEq U Γ' a' b' T' := by
  intro h' Γ' a' b' T' h''
  simp only [CMap.getElem?_insert] at h''
  split at h''
  · rename_i hk'; cases h''
    obtain ⟨-, h1⟩ := HKey.eq_of_beq hk'
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact h
  · exact hm h''

theorem TCache.Sound.insert {C : TCache} {Γ a b T hk} (hC : TCache.Sound env U C)
    (h : env.IsDefEq U Γ a b T) : TCache.Sound env U (C.insertM ⟨hk, (Γ, a, b)⟩ T) := by
  have he : ∀ {h Γ a b T}, ({} :
      CMap (HKey (List VExpr × VExpr × VExpr)) VExpr)[(⟨h, ((Γ : List VExpr), (a : VExpr), (b : VExpr))⟩ :
      HKey _)]? = some T → env.IsDefEq U Γ a b T := fun h => by simp at h
  unfold TCache.insertM
  split
  · exact ⟨TCache.Sound.insertMap hC.m h, hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩
  · split
    · exact ⟨TCache.Sound.insertMap he h, hC.m, hC.lo, hC.sh, hC.ins, hC.inl⟩
    · exact ⟨TCache.Sound.insertMap he h, hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩

/-- Promotion keeps the cache sound: a promoted entry is an `m0` entry, a derivation by `Sound.m0`, re-inserted by
`Sound.insert`; and every answer is a derivation. -/
theorem TCache.Sound.findP {C : TCache} {Γ a b hk} (hC : TCache.Sound env U C) :
    TCache.Sound env U (C.findP ⟨hk, (Γ, a, b)⟩).2 ∧
      ∀ T, (C.findP ⟨hk, (Γ, a, b)⟩).1 = some T → env.IsDefEq U Γ a b T := by
  unfold TCache.findP
  split
  · rename_i T hm; exact ⟨hC, fun T' h => by cases h; exact hC.m hm⟩
  · split
    · rename_i T hm0; exact ⟨hC.insert (hC.m0 hm0), fun T' h => by cases h; exact hC.m0 hm0⟩
    · exact ⟨hC, fun T' h => by cases h⟩

theorem TCache.Sound.insertLo {C : TCache} {e d r hk} (hC : TCache.Sound env U C)
    (h : r = lowestLoose e d) : TCache.Sound env U { C with lo := bInsertW C.lo ⟨hk, (e, d)⟩ r } := by
  refine ⟨hC.m, hC.m0, fun {h' e' d' r'} h'' => ?_, hC.sh, hC.ins, hC.inl⟩
  simp only [bInsertW, CMap.getElem?_insert] at h''
  split at h''
  · rename_i hk'; cases h''
    obtain ⟨-, h1⟩ := HKey.eq_of_beq hk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact h
  · split at h''
    · exact hC.lo h''
    · simp at h''

theorem TCache.Sound.insertSh {C : TCache} {t e k d r hk} (hC : TCache.Sound env U C)
    (h : r = if t then e.liftN k d else lowerN k e d) :
    TCache.Sound env U { C with sh := bInsertW C.sh ⟨hk, (t, e, k, d)⟩ r } := by
  refine ⟨hC.m, hC.m0, hC.lo, fun {h' t' e' k' d' r'} h'' => ?_, hC.ins, hC.inl⟩
  simp only [bInsertW, CMap.getElem?_insert] at h''
  split at h''
  · rename_i hk'; cases h''
    obtain ⟨-, h1⟩ := HKey.eq_of_beq hk'
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; exact h
  · split at h''
    · exact hC.sh h''
    · simp at h''

theorem TCache.Sound.insertIns {C : TCache} {b a k r hk} (hC : TCache.Sound env U C)
    (h : r = b.inst a k) : TCache.Sound env U { C with ins := bInsertW C.ins ⟨hk, (b, a, k)⟩ r } := by
  refine ⟨hC.m, hC.m0, hC.lo, hC.sh, fun {h' b' a' k' r'} h'' => ?_, hC.inl⟩
  simp only [bInsertW, CMap.getElem?_insert] at h''
  split at h''
  · rename_i hk'; cases h''
    obtain ⟨-, h1⟩ := HKey.eq_of_beq hk'
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact h
  · split at h''
    · exact hC.ins h''
    · simp at h''

theorem TCache.Sound.insertInl {C : TCache} {ls e r hk} (hC : TCache.Sound env U C)
    (h : r = e.instL ls) : TCache.Sound env U { C with inl := bInsertW C.inl ⟨hk, (ls, e)⟩ r } := by
  refine ⟨hC.m, hC.m0, hC.lo, hC.sh, hC.ins, fun {h' ls' e' r'} h'' => ?_⟩
  simp only [bInsertW, CMap.getElem?_insert] at h''
  split at h''
  · rename_i hk'; cases h''
    obtain ⟨-, h1⟩ := HKey.eq_of_beq hk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact h
  · split at h''
    · exact hC.inl h''
    · simp at h''

theorem Ok.pure' {α} {P : α → Prop} {a : α} (h : P a) : Ok env U P (pure a) := by
  intro C a' C' hC hx; simp [StateT.run, pure, StateT.pure] at hx
  obtain ⟨rfl, rfl⟩ := hx; exact ⟨hC, h⟩

theorem Ok.throw' {α} {P : α → Prop} {f : Fail} : Ok env U P (throw f : CM α) := by
  intro C a C' _ hx; simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at hx
  cases hx

theorem Ok.failure' {α} {P : α → Prop} : Ok env U P (failure : CM α) := by
  intro C a C' _ hx; simp [StateT.run, failure, StateT.failure] at hx

theorem Ok.bind' {α β} {P : α → Prop} {Q : β → Prop} {x : CM α} {f : α → CM β}
    (hx : Ok env U P x) (hf : ∀ a, P a → Ok env U Q (f a)) : Ok env U Q (x >>= f) := by
  intro C b C' hC h
  simp only [StateT.run, bind, StateT.bind] at h
  cases hr : x C with
  | error => simp [hr] at h; cases h
  | ok p =>
    obtain ⟨a, C₁⟩ := p
    simp only [hr] at h
    obtain ⟨hC₁, ha⟩ := hx C a C₁ hC hr
    exact hf a ha C₁ b C' hC₁ h

theorem Ok.ite' {α} {P : α → Prop} {p : Prop} [Decidable p] {x : CM α}
    (h : p → Ok env U P x) : Ok env U P (if p then x else failure) := by
  split
  · exact h ‹_›
  · exact Ok.failure'

/-- A sort the checker accepted retypes. -/
theorem Ok.toSort' {Γ : List VExpr} {S : VExpr} {chk : VExpr → VExpr → Cert → CM VExpr}
    (hk : ∀ A B c, Ok env U (fun T => env.IsDefEq U Γ A B T) (chk A B c)) :
    Ok env U (fun u => ∀ {e e'}, env.IsDefEq U Γ e e' S → env.IsDefEq U Γ e e' (.sort u))
      (toSort cv Γ S chk) := by
  unfold toSort
  split
  · exact Ok.pure' fun h => h
  · split
    · rename_i u c _
      refine Ok.bind' (hk _ _ _) fun S' hS' => ?_
      split
      · exact Ok.pure' fun he => .defeqDF hS' he
      · exact Ok.failure'
    · exact Ok.failure'

/-- A cached derivation is a derivation. -/
theorem Ok.cached' {Γ : List VExpr} {a b : VExpr} {x : CM VExpr}
    (hx : Ok env U (env.IsDefEq U Γ a b) x) : Ok env U (env.IsDefEq U Γ a b) (cached Γ a b x) := by
  intro C T C' hC h
  simp only [cached, StateT.run] at h
  have hP := hC.findP (Γ := Γ) (a := a) (b := b) (hk := (KHash.kh (Γ, a, b)).toUInt64)
  split at h
  · rename_i T₁ C₁ hk; unfold HKey.of at hk; rw [hk] at hP; cases h; exact ⟨hP.1, hP.2 _ rfl⟩
  · rename_i C₁ hk; unfold HKey.of at hk; rw [hk] at hP
    cases hs₀ : C₁.spend with
    | error => simp [hs₀] at h; cases h
    | ok C₀ =>
      simp only [hs₀] at h
      refine (Ok.bind' hx fun T hT => ?_) C₀ _ C' (hP.1.spend hs₀) h
      intro C T' C' hC h
      simp only [StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, StateT.pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
      exact ⟨hC.insert hT, hT⟩

theorem Ok.imp' {α} {P Q : α → Prop} {x : CM α} (hx : Ok env U P x) (h : ∀ a, P a → Q a) :
    Ok env U Q x :=
  fun C a C' hC hr => (hx C a C' hC hr).imp id (h a)

theorem Ok.memoLo' {e : VExpr} {d : Nat} {x : CM (Option Nat)}
    (hx : Ok env U (· = lowestLoose e d) x) : Ok env U (· = lowestLoose e d) (memoLo e d x) := by
  intro C a C' hC h
  simp only [memoLo, StateT.run] at h
  split at h
  · rename_i hk; cases h; exact ⟨hC, hC.lo hk⟩
  · refine (Ok.bind' (Q := (· = lowestLoose e d)) hx fun r hr => ?_) C a C' hC h
    intro C r' C' hC h
    simp only [StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
    exact ⟨hC.insertLo hr, hr⟩

theorem Ok.memoSh' {t : Bool} {e : VExpr} {k d : Nat} {x : CM VExpr}
    (hx : Ok env U (· = if t then e.liftN k d else lowerN k e d) x) :
    Ok env U (· = if t then e.liftN k d else lowerN k e d) (memoSh t e k d x) := by
  intro C a C' hC h
  simp only [memoSh, StateT.run] at h
  split at h
  · rename_i hk; cases h; exact ⟨hC, hC.sh hk⟩
  · refine (Ok.bind' (Q := (· = if t then e.liftN k d else lowerN k e d)) hx fun r hr => ?_) C a C' hC h
    intro C r' C' hC h
    simp only [StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
    exact ⟨hC.insertSh hr, hr⟩

theorem loM_ok : ∀ (e : VExpr) (d : Nat), Ok env U (· = lowestLoose e d) (loM e d)
  | .bvar i, d => by rw [loM]; exact Ok.pure' rfl
  | .app f a, d => by
    rw [loM]
    exact Ok.memoLo' (Ok.bind' (loM_ok f d) fun x hx => Ok.bind' (loM_ok a d) fun y hy =>
      Ok.pure' (by subst hx hy; rfl))
  | .lam A b, d => by
    rw [loM]
    exact Ok.memoLo' (Ok.bind' (loM_ok A d) fun x hx => Ok.bind' (loM_ok b (d + 1)) fun y hy =>
      Ok.pure' (by subst hx hy; rfl))
  | .forallE A b, d => by
    rw [loM]
    exact Ok.memoLo' (Ok.bind' (loM_ok A d) fun x hx => Ok.bind' (loM_ok b (d + 1)) fun y hy =>
      Ok.pure' (by subst hx hy; rfl))
  | .sort _, _ => by rw [loM]; exact Ok.pure' rfl
  | .const .., _ => by rw [loM]; exact Ok.pure' rfl

theorem lowerM_ok (k : Nat) : ∀ (e : VExpr) (d : Nat), Ok env U (· = lowerN k e d) (lowerM k e d)
  | .bvar i, d => by rw [lowerM]; exact Ok.pure' (by simp only [lowerN])
  | .app f a, d => by
    rw [lowerM]
    refine Ok.imp' (Ok.memoSh' (t := false) ?_) fun r hr => by simpa using hr
    exact Ok.bind' (lowerM_ok k f d) fun x hx => Ok.bind' (lowerM_ok k a d) fun y hy =>
      Ok.pure' (by subst hx hy; simp [lowerN])
  | .lam A b, d => by
    rw [lowerM]
    refine Ok.imp' (Ok.memoSh' (t := false) ?_) fun r hr => by simpa using hr
    exact Ok.bind' (lowerM_ok k A d) fun x hx => Ok.bind' (lowerM_ok k b (d + 1)) fun y hy =>
      Ok.pure' (by subst hx hy; simp [lowerN])
  | .forallE A b, d => by
    rw [lowerM]
    refine Ok.imp' (Ok.memoSh' (t := false) ?_) fun r hr => by simpa using hr
    exact Ok.bind' (lowerM_ok k A d) fun x hx => Ok.bind' (lowerM_ok k b (d + 1)) fun y hy =>
      Ok.pure' (by subst hx hy; simp [lowerN])
  | .sort _, _ => by rw [lowerM]; exact Ok.pure' rfl
  | .const .., _ => by rw [lowerM]; exact Ok.pure' rfl

theorem lowerTmM_ok (k : Nat) (m : VExpr) (d : Nat) : Ok env U (fun _ => True) (lowerTmM k m d) := by
  unfold lowerTmM
  refine Ok.bind' (loM_ok m d) fun o _ => ?_
  split
  · split
    · exact Ok.pure' trivial
    · exact Ok.bind' (lowerM_ok k m d) fun _ _ => Ok.pure' trivial
  · exact Ok.bind' (lowerM_ok k m d) fun _ _ => Ok.pure' trivial

/-- Lowering a certificate keeps the cache sound (its result needs no property: any certificate is sound). -/
theorem lowerCertM_ok (k : Nat) : ∀ (c : Cert) (d : Nat), Ok env U (fun _ => True) (lowerCertM k c d)
  | .trans m c₁ c₂, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerTmM_ok k m d) fun o _ => ?_
    cases o with
    | none => exact Ok.pure' trivial
    | some _ =>
      refine Ok.bind' (lowerCertM_ok k c₁ d) fun o₁ _ => ?_
      cases o₁ with
      | none => exact Ok.pure' trivial
      | some _ =>
        refine Ok.bind' (lowerCertM_ok k c₂ d) fun o₂ _ => ?_
        cases o₂ <;> exact Ok.pure' trivial
  | .conv T cT c, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerTmM_ok k T d) fun o _ => ?_
    cases o with
    | none => exact Ok.pure' trivial
    | some _ =>
      refine Ok.bind' (lowerCertM_ok k cT d) fun o₁ _ => ?_
      cases o₁ with
      | none => exact Ok.pure' trivial
      | some _ =>
        refine Ok.bind' (lowerCertM_ok k c d) fun o₂ _ => ?_
        cases o₂ <;> exact Ok.pure' trivial
  | .symm c, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerCertM_ok k c d) fun o _ => ?_
    cases o <;> exact Ok.pure' trivial
  | .app cf ca, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerCertM_ok k cf d) fun o _ => ?_
    cases o with
    | none => exact Ok.pure' trivial
    | some _ =>
      refine Ok.bind' (lowerCertM_ok k ca d) fun o₂ _ => ?_
      cases o₂ <;> exact Ok.pure' trivial
  | .lam cA cb, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerCertM_ok k cA d) fun o _ => ?_
    cases o with
    | none => exact Ok.pure' trivial
    | some _ =>
      refine Ok.bind' (lowerCertM_ok k cb (d + 1)) fun o₂ _ => ?_
      cases o₂ <;> exact Ok.pure' trivial
  | .pi cA cB, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerCertM_ok k cA d) fun o _ => ?_
    cases o with
    | none => exact Ok.pure' trivial
    | some _ =>
      refine Ok.bind' (lowerCertM_ok k cB (d + 1)) fun o₂ _ => ?_
      cases o₂ <;> exact Ok.pure' trivial
  | .beta cb ca, d => by
    rw [lowerCertM]
    refine Ok.bind' (lowerCertM_ok k cb (d + 1)) fun o _ => ?_
    cases o with
    | none => exact Ok.pure' trivial
    | some _ =>
      refine Ok.bind' (lowerCertM_ok k ca d) fun o₂ _ => ?_
      cases o₂ <;> exact Ok.pure' trivial
  | .refl, _ | .sort, _ | .const, _ | .delta .., _ | .pirr, _ | .eta, _ | .nat _, _ | .natB _, _ => by
    rw [lowerCertM]; exact Ok.pure' trivial

theorem liftM_ok (k : Nat) : ∀ (e : VExpr) (d : Nat), Ok env U (· = e.liftN k d) (liftM k e d)
  | .bvar i, d => by rw [liftM]; exact Ok.pure' rfl
  | .app f a, d => by
    rw [liftM]
    refine Ok.imp' (Ok.memoSh' (t := true) ?_) fun r hr => by simpa using hr
    exact Ok.bind' (liftM_ok k f d) fun x hx => Ok.bind' (liftM_ok k a d) fun y hy =>
      Ok.pure' (by subst hx hy; simp [VExpr.liftN])
  | .lam A b, d => by
    rw [liftM]
    refine Ok.imp' (Ok.memoSh' (t := true) ?_) fun r hr => by simpa using hr
    exact Ok.bind' (liftM_ok k A d) fun x hx => Ok.bind' (liftM_ok k b (d + 1)) fun y hy =>
      Ok.pure' (by subst hx hy; simp [VExpr.liftN])
  | .forallE A b, d => by
    rw [liftM]
    refine Ok.imp' (Ok.memoSh' (t := true) ?_) fun r hr => by simpa using hr
    exact Ok.bind' (liftM_ok k A d) fun x hx => Ok.bind' (liftM_ok k b (d + 1)) fun y hy =>
      Ok.pure' (by subst hx hy; simp [VExpr.liftN])
  | .sort _, _ => by rw [liftM]; exact Ok.pure' rfl
  | .const .., _ => by rw [liftM]; exact Ok.pure' rfl

/-! ### Route A v2's leaf lemmas -/

theorem Ok.memoIns' {b a : VExpr} {k : Nat} {x : CM VExpr} (hx : Ok env U (· = b.inst a k) x) :
    Ok env U (· = b.inst a k) (memoIns b a k x) := by
  intro C r C' hC h
  simp only [memoIns, StateT.run] at h
  split at h
  · rename_i hk; cases h; exact ⟨hC, hC.ins hk⟩
  · cases hs₀ : C.spend with
    | error => simp [hs₀] at h; cases h
    | ok C₀ =>
      simp only [hs₀] at h
      refine (Ok.bind' (Q := (· = b.inst a k)) hx fun r hr => ?_) C₀ r C' (hC.spend hs₀) h
      intro C r' C' hC h
      simp only [StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, StateT.pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
      exact ⟨hC.insertIns hr, hr⟩

theorem Ok.memoInl' {ls : List VLevel} {e : VExpr} {x : CM VExpr} (hx : Ok env U (· = e.instL ls) x) :
    Ok env U (· = e.instL ls) (memoInl ls e x) := by
  intro C r C' hC h
  simp only [memoInl, StateT.run] at h
  split at h
  · rename_i hk; cases h; exact ⟨hC, hC.inl hk⟩
  · cases hs₀ : C.spend with
    | error => simp [hs₀] at h; cases h
    | ok C₀ =>
      simp only [hs₀] at h
      refine (Ok.bind' (Q := (· = e.instL ls)) hx fun r hr => ?_) C₀ r C' (hC.spend hs₀) h
      intro C r' C' hC h
      simp only [StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, StateT.pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
      exact ⟨hC.insertInl hr, hr⟩

theorem minO_eq_none {x y : Option Nat} (h : minO x y = none) : x = none ∧ y = none := by
  cases x <;> cases y <;> simp_all [minO]

/-- A term with no loose variable at or above `k` is its own substitution. -/
theorem inst_of_lowestLoose_none {e : VExpr} {k : Nat} (h : lowestLoose e k = none) (a : VExpr) :
    e.inst a k = e := by
  induction e generalizing k with
  | bvar i =>
    simp only [lowestLoose] at h
    split at h
    · cases h
    · rename_i hi; simp [VExpr.inst, VExpr.instVar, Nat.lt_of_not_le hi]
  | app f x ihf ihx =>
    obtain ⟨h1, h2⟩ := minO_eq_none (by simpa only [lowestLoose] using h)
    simp [VExpr.inst, ihf h1, ihx h2]
  | lam A b ihA ihb =>
    obtain ⟨h1, h2⟩ := minO_eq_none (by simpa only [lowestLoose] using h)
    simp [VExpr.inst, ihA h1, ihb h2]
  | forallE A b ihA ihb =>
    obtain ⟨h1, h2⟩ := minO_eq_none (by simpa only [lowestLoose] using h)
    simp [VExpr.inst, ihA h1, ihb h2]
  | sort => rfl
  | const => rfl

theorem instM_ok (a : VExpr) : ∀ (b : VExpr) (k : Nat), Ok env U (· = b.inst a k) (instM a b k)
  | .bvar i, k => by
    rw [instM]
    by_cases h1 : i < k
    · simp only [h1, ↓reduceIte]; exact Ok.pure' (by simp [VExpr.inst, VExpr.instVar, h1])
    · by_cases h2 : i = k
      · subst h2; simp only [h1, ↓reduceIte]
        exact Ok.imp' (liftM_ok i a 0) fun r hr => by simp [hr, VExpr.inst, VExpr.instVar]
      · simp only [h1, h2, ↓reduceIte]; exact Ok.pure' (by simp [VExpr.inst, VExpr.instVar, h1, h2])
  | .app f x, k => by
    rw [instM]
    refine Ok.bind' (loM_ok _ _) fun o ho => ?_
    split
    · rename_i hn
      exact Ok.pure' (inst_of_lowestLoose_none (ho ▸ Option.isNone_iff_eq_none.mp hn) a).symm
    · exact Ok.memoIns' (Ok.bind' (instM_ok a f k) fun y hy => Ok.bind' (instM_ok a x k) fun z hz =>
        Ok.pure' (by subst hy hz; simp [VExpr.inst]))
  | .lam A x, k => by
    rw [instM]
    refine Ok.bind' (loM_ok _ _) fun o ho => ?_
    split
    · rename_i hn
      exact Ok.pure' (inst_of_lowestLoose_none (ho ▸ Option.isNone_iff_eq_none.mp hn) a).symm
    · exact Ok.memoIns' (Ok.bind' (instM_ok a A k) fun y hy => Ok.bind' (instM_ok a x (k + 1)) fun z hz =>
        Ok.pure' (by subst hy hz; simp [VExpr.inst]))
  | .forallE A x, k => by
    rw [instM]
    refine Ok.bind' (loM_ok _ _) fun o ho => ?_
    split
    · rename_i hn
      exact Ok.pure' (inst_of_lowestLoose_none (ho ▸ Option.isNone_iff_eq_none.mp hn) a).symm
    · exact Ok.memoIns' (Ok.bind' (instM_ok a A k) fun y hy => Ok.bind' (instM_ok a x (k + 1)) fun z hz =>
        Ok.pure' (by subst hy hz; simp [VExpr.inst]))
  | .sort _, _ => by rw [instM]; exact Ok.pure' rfl
  | .const .., _ => by rw [instM]; exact Ok.pure' rfl

theorem instLM_ok (ls : List VLevel) : ∀ e : VExpr, Ok env U (· = e.instL ls) (instLM ls e)
  | .bvar _ => by rw [instLM]; exact Ok.pure' rfl
  | .sort _ => by rw [instLM]; exact Ok.pure' rfl
  | .const .. => by rw [instLM]; exact Ok.pure' rfl
  | .app f a => by
    rw [instLM]
    exact Ok.memoInl' (Ok.bind' (instLM_ok ls f) fun x hx => Ok.bind' (instLM_ok ls a) fun y hy =>
      Ok.pure' (by subst hx hy; simp [VExpr.instL]))
  | .lam A b => by
    rw [instLM]
    exact Ok.memoInl' (Ok.bind' (instLM_ok ls A) fun x hx => Ok.bind' (instLM_ok ls b) fun y hy =>
      Ok.pure' (by subst hx hy; simp [VExpr.instL]))
  | .forallE A b => by
    rw [instLM]
    exact Ok.memoInl' (Ok.bind' (instLM_ok ls A) fun x hx => Ok.bind' (instLM_ok ls b) fun y hy =>
      Ok.pure' (by subst hx hy; simp [VExpr.instL]))

theorem instR_ok {cv : Conv} {b a : VExpr} : Ok env U (· = b.inst a) (instR cv b a) := by
  unfold instR; split
  · exact instM_ok a b 0
  · exact Ok.pure' rfl

theorem instLR_ok {cv : Conv} {ls : List VLevel} {e : VExpr} :
    Ok env U (· = e.instL ls) (instLR cv ls e) := by
  unfold instLR; split
  · exact instLM_ok ls e
  · exact Ok.pure' rfl

/-- No loose bound variable of `e` under `d` binders is among the innermost `k`. -/
def LooseGe (e : VExpr) (d k : Nat) : Prop := ∀ j, lowestLoose e d = some j → k ≤ j

theorem minO_ge {x y : Option Nat} {k : Nat} (h : ∀ j, minO x y = some j → k ≤ j) :
    (∀ j, x = some j → k ≤ j) ∧ (∀ j, y = some j → k ≤ j) := by
  constructor
  · intro j hx; subst hx
    cases y with
    | none => exact h j rfl
    | some b => exact Nat.le_trans (h _ rfl) (Nat.min_le_left _ _)
  · intro j hy; subst hy
    cases x with
    | none => exact h j rfl
    | some a => exact Nat.le_trans (h _ rfl) (Nat.min_le_right _ _)

/-- Lowering then lifting by `k` is the identity when the innermost `k` binders are unused. -/
theorem lift_lowerN : ∀ {e : VExpr} {d k : Nat}, LooseGe e d k → (lowerN k e d).liftN k d = e
  | .bvar i, d, k, h => by
    simp only [LooseGe, lowestLoose] at h
    by_cases hi : d ≤ i
    · have hk := h _ (if_pos hi)
      simp only [lowerN, if_pos hi, VExpr.liftN, liftVar]
      rw [if_neg (by omega)]; congr 1; omega
    · simp only [lowerN, if_neg hi, VExpr.liftN, liftVar]
      rw [if_pos (by omega)]
  | .app f a, d, k, h => by
    have ⟨hf, ha⟩ := minO_ge h
    simp only [lowerN, VExpr.liftN, lift_lowerN hf, lift_lowerN ha]
  | .lam A b, d, k, h => by
    have ⟨hA, hb⟩ := minO_ge h
    simp only [lowerN, VExpr.liftN, lift_lowerN hA, lift_lowerN hb]
  | .forallE A b, d, k, h => by
    have ⟨hA, hb⟩ := minO_ge h
    simp only [lowerN, VExpr.liftN, lift_lowerN hA, lift_lowerN hb]
  | .sort _, _, _, _ => rfl
  | .const .., _, _, _ => rfl

/-- The context without its innermost `k` binders lifts to it. -/
theorem liftN_drop {Γ : List VExpr} {k : Nat} (h : k ≤ Γ.length) : Ctx.LiftN k 0 (Γ.drop k) Γ := by
  have := Ctx.LiftN.zero (n := k) (Γ := Γ.drop k) (Γ.take k) (by simp [List.length_take]; omega)
  rwa [List.take_append_drop] at this

theorem kOf_le (n : Nat) : ∀ o, kOf n o ≤ n
  | some _ => Nat.min_le_left _ _
  | none => Nat.le_refl _

theorem kOf_ge {n : Nat} : ∀ {o : Option Nat} {j : Nat}, o = some j → kOf n o ≤ j
  | some _, _, rfl => Nat.min_le_right _ _

theorem looseGe_kOf {e : VExpr} {d : Nat} (n : Nat) : LooseGe e d (kOf n (lowestLoose e d)) :=
  fun _ hj => kOf_ge hj

theorem LooseGe.anti {e : VExpr} {d k k' : Nat} (h : LooseGe e d k) (le : k' ≤ k) : LooseGe e d k' :=
  fun j hj => Nat.le_trans le (h j hj)

theorem lowerK_ok {cv : Conv} {Γ : List VExpr} {e : VExpr} :
    Ok env U (fun k => k ≤ Γ.length ∧ LooseGe e 0 k ∧ (0 < k → cv.lower = true)) (lowerK cv Γ e) := by
  unfold lowerK
  split
  · rename_i hl
    split
    all_goals first
      | exact Ok.pure' ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _, fun h => absurd h (Nat.lt_irrefl 0)⟩
      | exact Ok.bind' (loM_ok _ _) fun o ho => Ok.pure' (by
          subst ho; exact ⟨kOf_le _ _, looseGe_kOf _, fun _ => hl⟩)
  · exact Ok.pure' ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _, fun h => absurd h (Nat.lt_irrefl 0)⟩

theorem lowerK2_ok {cv : Conv} {Γ : List VExpr} {X Y : VExpr} :
    Ok env U (fun k => k ≤ Γ.length ∧ LooseGe X 0 k ∧ LooseGe Y 0 k ∧ (0 < k → cv.lower = true))
      (lowerK2 cv Γ X Y) := by
  unfold lowerK2
  split
  · rename_i hl
    exact Ok.bind' (loM_ok _ _) fun o ho => Ok.bind' (loM_ok _ _) fun o' ho' => Ok.pure' (by
      subst ho ho'
      exact ⟨Nat.le_trans (kOf_le _ _) (kOf_le _ _),
        (looseGe_kOf _).anti (kOf_le _ _), looseGe_kOf _, fun _ => hl⟩)
  · exact Ok.pure' ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun h => absurd h (Nat.lt_irrefl 0)⟩

theorem lookupM_ok {Γ : List VExpr} {a b : VExpr} :
    Ok env U (fun o => ∀ T, o = some T → env.IsDefEq U Γ a b T) (lookupM Γ a b) := by
  intro C o C' hC h
  simp only [lookupM, StateT.run] at h
  have hP := hC.findP (Γ := Γ) (a := a) (b := b) (hk := (KHash.kh (Γ, a, b)).toUInt64)
  have hr : C.findP ⟨(KHash.kh (Γ, a, b)).toUInt64, (Γ, a, b)⟩ = (o, C') := Except.ok.inj h
  rw [hr] at hP
  exact hP

/-- A walk memoized in `cl` keeps the cache sound: `TCache.Sound` does not read `cl`. -/
theorem Ok.memoCl' {e : VExpr} {x : CM Nat} (hx : Ok env U (fun _ => True) x) :
    Ok env U (fun _ => True) (memoCl e x) := by
  intro C a C' hC h
  simp only [memoCl, StateT.run] at h
  split at h
  · cases h; exact ⟨hC, trivial⟩
  · refine (Ok.bind' (Q := fun _ => True) hx fun r _ => ?_) C a C' hC h
    intro C r' C' hC h
    simp only [StateT.run, bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
    exact ⟨⟨hC.m, hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩, trivial⟩

theorem rangeM_ok : ∀ (e : VExpr), Ok env U (fun _ => True) (rangeM e)
  | .bvar _ => by rw [rangeM]; exact Ok.pure' trivial
  | .app f a => by
    rw [rangeM]
    exact Ok.memoCl' (Ok.bind' (rangeM_ok f) fun _ _ => Ok.bind' (rangeM_ok a) fun _ _ => Ok.pure' trivial)
  | .lam A b => by
    rw [rangeM]
    exact Ok.memoCl' (Ok.bind' (rangeM_ok A) fun _ _ => Ok.bind' (rangeM_ok b) fun _ _ => Ok.pure' trivial)
  | .forallE A b => by
    rw [rangeM]
    exact Ok.memoCl' (Ok.bind' (rangeM_ok A) fun _ _ => Ok.bind' (rangeM_ok b) fun _ _ => Ok.pure' trivial)
  | .sort _ => by rw [rangeM]; exact Ok.pure' trivial
  | .const .. => by rw [rangeM]; exact Ok.pure' trivial

theorem closedQC_ok {cv : Conv} {Γ : List VExpr} {e : VExpr} (hk : cv.closedKey = true) :
    Ok env U (fun q => (∀ T, q = .hit T → env.HasType U Γ e T) ∧ (q = .closed → cv.closedKey = true))
      (closedQC Γ e) := by
  unfold closedQC
  refine Ok.bind' lookupM_ok fun o ho => ?_
  cases o with
  | some T => exact Ok.pure' ⟨(fun T' h => by cases h; exact ho T rfl), fun h => nomatch h⟩
  | none =>
    refine Ok.bind' (rangeM_ok _) fun r _ => ?_
    exact Ok.pure' ⟨(fun T h => by split at h <;> cases h), fun _ => hk⟩

/-- The closed key's answer: a hit is a typing in `Γ`; `closed` only under `cv.closedKey`. Closedness itself is
not claimed. -/
theorem closedQ_ok {cv : Conv} {Γ : List VExpr} {e : VExpr} :
    Ok env U (fun q => (∀ T, q = .hit T → env.HasType U Γ e T) ∧ (q = .closed → cv.closedKey = true))
      (closedQ cv Γ e) := by
  unfold closedQ
  split
  · rename_i hk
    have hk : cv.closedKey = true := (Bool.and_eq_true _ _ ▸ hk).1
    split
    all_goals first
      | exact Ok.pure' ⟨(fun _ h => nomatch h), fun h => nomatch h⟩
      | exact closedQC_ok hk
  · exact Ok.pure' ⟨(fun _ h => nomatch h), fun h => nomatch h⟩

theorem tallyLowered_ok : Ok env U (fun _ => True) tallyLowered := by
  intro C a C' hC h
  simp only [tallyLowered, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
  exact ⟨⟨hC.m, hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩, trivial⟩

theorem tallyFallback_ok : Ok env U (fun _ => True) tallyFallback := by
  intro C a C' hC h
  simp only [tallyFallback, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
  exact ⟨⟨hC.m, hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩, trivial⟩

section
variable {chk : List VExpr → VExpr → VExpr → Cert → CM VExpr}
  (hk : ∀ Γ A B c, Ok env U (fun T => env.IsDefEq U Γ A B T) (chk Γ A B c))
include hk

theorem Ok.retyQ' {Γ : List VExpr} {X Y : VExpr} {c : Thunk Cert} :
    Ok env U (env.IsDefEq U Γ X Y) (retyQ cv Γ X Y c chk) :=
  Ok.cached' (Ok.bind' (hk Γ X Y c.get) fun S hS => Ok.bind' (Ok.toSort' (hk Γ)) fun u hu =>
    Ok.pure' (hu hS))

theorem Ok.retyAt' {Γ : List VExpr} {X Y : VExpr} {c : Thunk Cert} :
    Ok env U (fun _ => ∀ {e e'}, env.IsDefEq U Γ e e' X → env.IsDefEq U Γ e e' Y)
      (retyAt cv Γ X Y c chk) := by
  unfold retyAt
  refine Ok.bind' (Ok.retyQ' hk) fun T hT => ?_
  split
  · exact Ok.pure' fun he => .defeqDF hT he
  · exact Ok.failure'

theorem Ok.movedQ' {k : Nat} {Γ' : List VExpr} {X' Y' : VExpr} {c : Thunk Cert} :
    Ok env U (fun r => ∀ T, r = some T → env.IsDefEq U Γ' X' Y' T) (movedQ cv k Γ' X' Y' c chk) := by
  unfold movedQ
  refine Ok.bind' lookupM_ok fun o ho => ?_
  cases o with
  | some T => exact Ok.pure' fun T' h => by cases h; exact ho T rfl
  | none =>
    refine Ok.bind' (lowerCertM_ok k c.get 0) fun o' _ => ?_
    cases o' with
    | some c' =>
      exact Ok.bind' tallyLowered_ok fun _ _ => Ok.bind' (Ok.retyQ' hk) fun T hT =>
        Ok.pure' fun T' h => by cases h; exact hT
    | none => exact Ok.bind' tallyFallback_ok fun _ _ => Ok.pure' fun T' h => by cases h
end

/-- A retype the checker accepted retypes. -/
theorem Ok.retyM' {Γ : List VExpr} {X Y : VExpr} {c : Thunk Cert}
    {chk : List VExpr → VExpr → VExpr → Cert → CM VExpr}
    (hc : cv.lower = true → Closed env)
    (hk : ∀ Γ A B c, Ok env U (fun T => env.IsDefEq U Γ A B T) (chk Γ A B c)) :
    Ok env U (fun _ => ∀ {e e'}, env.IsDefEq U Γ e e' X → env.IsDefEq U Γ e e' Y)
      (retyM cv Γ X Y c chk) := by
  unfold retyM
  split
  · rename_i h; subst h; exact Ok.pure' fun h => h
  · refine Ok.bind' lowerK2_ok fun k ⟨hkΓ, hX, hY, hkl⟩ => ?_
    split
    · rename_i hk0
      refine Ok.bind' (lowerM_ok _ _ _) fun X' hX' => Ok.bind' (lowerM_ok _ _ _) fun Y' hY' => ?_
      subst hX' hY'
      refine Ok.bind' (Ok.movedQ' hk) fun r hr => ?_
      split
      · have hw := IsDefEq.weakNC (hc (hkl hk0)) (liftN_drop hkΓ) (hr _ rfl)
        rw [lift_lowerN hX, lift_lowerN hY] at hw
        exact Ok.pure' fun he => .defeqDF hw he
      · exact Ok.failure'
      · exact Ok.retyAt' hk
    · exact Ok.retyAt' hk

theorem conv_sound (hcv : cv.Sound env) : ∀ n,
    (∀ Γ e, Ok env U (fun T => env.HasType U Γ e T) (inferF env U cv n Γ e)) ∧
    (∀ Γ e₁ e₂ c, Ok env U (fun T => env.IsDefEq U Γ e₁ e₂ T) (checkEq env U cv n Γ e₁ e₂ c))
  | 0 => ⟨fun _ _ => Ok.throw', fun _ _ _ _ => Ok.throw'⟩
  | n + 1 => by
    obtain ⟨ihI, ihE⟩ := conv_sound hcv n
    refine ⟨fun Γ e => ?_, fun Γ e₁ e₂ c => ?_⟩
    · rw [inferF.eq_def]; dsimp only
      refine Ok.bind' closedQ_ok fun q ⟨hq₁, hq₂⟩ => ?_
      cases q with
      | hit T => exact Ok.pure' (hq₁ T rfl)
      | closed => exact Ok.imp' (ihI [] e) fun T hT => HasType.weak0C (hcv.2.2.2.1 (hq₂ rfl)) hT
      | other =>
        refine Ok.bind' lowerK_ok fun k ⟨hkΓ, hkL, hkl⟩ => ?_
        split
        · rename_i hk0
          refine Ok.bind' (lowerM_ok _ _ _) fun e' he' => Ok.bind' (ihI _ _) fun T hT => ?_
          subst he'
          refine Ok.imp' (liftM_ok _ _ _) fun r hr => ?_
          subst hr
          have hw := IsDefEq.weakNC (hcv.2.2.1 (hkl hk0)) (liftN_drop hkΓ) hT
          rwa [lift_lowerN hkL] at hw
        cases e with
          | bvar i => dsimp only; split; exact Ok.pure' (VEnv.IsDefEq.bvar (lookupTy_sound ‹_›)); exact Ok.failure'
          | sort | const => dsimp only; exact ihE _ _ _ _
          | app f a =>
            dsimp only; refine Ok.cached' (Ok.bind' (ihI Γ f) fun Tf hTf => ?_)
            split
            · exact Ok.bind' (ihI Γ a) fun Ta hTa => Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₂ =>
                Ok.imp' instR_ok fun r hr => by subst hr; exact .appDF hTf (h₂ hTa)
            split
            · rename_i A B c _
              exact Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₁ => Ok.bind' (ihI Γ a) fun Ta hTa =>
                Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₂ => Ok.imp' instR_ok fun r hr => by
                  subst hr; exact .appDF (h₁ hTf) (h₂ hTa)
            · exact Ok.failure'
          | lam A body =>
            dsimp only; refine Ok.cached' (Ok.bind' (ihI Γ A) fun TA hTA => ?_)
            split
            · exact Ok.bind' (ihI (A :: Γ) body) fun B hB => Ok.pure' (.lamDF hTA hB)
            split
            · rename_i u c _
              exact Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₁ => Ok.bind' (ihI (A :: Γ) body) fun B hB =>
                Ok.pure' (.lamDF (h₁ hTA) hB)
            · exact Ok.failure'
          | forallE A B =>
            dsimp only; refine Ok.cached' (Ok.bind' (ihI Γ A) fun TA hTA => Ok.bind' (ihI (A :: Γ) B) fun TB hTB => ?_)
            split
            · exact Ok.pure' (.forallEDF hTA hTB)
            split
            · rename_i u c v c' _ _
              exact Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₁ => Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₂ =>
                Ok.pure' (.forallEDF (h₁ hTA) (h₂ hTB))
            · exact Ok.failure'
    · cases c with
      | refl =>
        simp only [checkEq]
        exact Ok.ite' fun he => he ▸ ihI Γ e₁
      | symm c => exact fun C a C' hC h => (ihE Γ e₂ e₁ c C a C' hC h).imp id .symm
      | trans m c₁ c₂ =>
        simp only [checkEq]
        exact Ok.bind' (ihE _ _ _ _) fun T₁ h₁ => Ok.bind' (ihE _ _ _ _) fun T₂ h₂ =>
          Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ hr => Ok.pure' (.trans h₁ (hr h₂))
      | sort =>
        simp only [checkEq]; split
        · rename_i l l'
          exact Ok.ite' fun hw => by
            simp only [Bool.and_eq_true] at hw
            exact Ok.pure' (.sortDF (wfB_sound hw.1.1) (wfB_sound hw.1.2) (levelEqB_sound hw.2))
        · exact Ok.failure'
      | const =>
        simp only [checkEq]; split
        · rename_i c ls c' ls'
          refine Ok.ite' fun hc => ?_
          subst hc; split
          · rename_i ci hci
            exact Ok.ite' fun hl =>
              have hw : ∀ l ∈ ls, l.WF U := fun l hl' => wfB_sound (List.all_eq_true.mp hl.2.1 l hl')
              have hf := levelsEqB_sound hl.2.2
              Ok.imp' instLR_ok fun r hr => by subst hr; exact .constDF hci hw hf.1 hl.1 hf.2
          · exact Ok.failure'
        · exact Ok.failure'
      | app cf ca =>
        simp only [checkEq]; split
        · rename_i f a f' a'
          refine Ok.bind' (ihE _ _ _ _) fun Tf hf => Ok.bind' (ihE _ _ _ _) fun A' ha => ?_
          split
          · exact Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ hr => Ok.imp' instR_ok fun r hr' => by
              subst hr'; exact .appDF hf (hr ha)
          split
          · exact Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₀ =>
              Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ hr => Ok.imp' instR_ok fun r hr' => by
                subst hr'; exact .appDF (h₀ hf) (hr ha)
          · exact Ok.failure'
        · exact Ok.failure'
      | lam cA cb =>
        simp only [checkEq]; split
        · rename_i A b A' b'
          exact Ok.bind' (ihE _ _ _ _) fun S hA => Ok.bind' (ihE _ _ _ _) fun B hb =>
            Ok.bind' (Ok.toSort' (ihE _)) fun u hu => Ok.pure' (.lamDF (hu hA) hb)
        · exact Ok.failure'
      | pi cA cB =>
        simp only [checkEq]; split
        · rename_i A B A' B'
          exact Ok.bind' (ihE _ _ _ _) fun S hA => Ok.bind' (ihE _ _ _ _) fun S' hB =>
            Ok.bind' (Ok.toSort' (ihE _)) fun u hu =>
            Ok.bind' (Ok.toSort' (ihE _)) fun v hv =>
            Ok.pure' (.forallEDF (hu hA) (hv hB))
        · exact Ok.failure'
      | beta cb ca =>
        simp only [checkEq]; split
        · rename_i A e e'
          refine Ok.bind' instR_ok fun r hr₀ => Ok.ite' fun he₂ => ?_
          subst he₂ hr₀
          exact Ok.bind' (ihE _ _ _ _) fun B hb => Ok.bind' (ihE _ _ _ _) fun A' ha =>
            Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ hr => Ok.imp' instR_ok fun T hT => by
              subst hT; exact .beta hb (hr ha)
        · exact Ok.failure'
      | delta c ls =>
        simp only [checkEq]; split
        · rename_i df hdf
          refine Ok.bind' instLR_ok fun L hL => Ok.ite' fun h₁ => Ok.bind' instLR_ok fun R hR =>
            Ok.ite' fun hc => ?_
          obtain ⟨h₂, hlen, hall⟩ := hc
          subst h₁ h₂ hL hR
          exact Ok.imp' instLR_ok fun T hT => by
            subst hT
            exact .extra (hcv.1 c df hdf) (fun l hl => wfB_sound (List.all_eq_true.mp hall l hl)) hlen
        · exact Ok.failure'
      | conv T cT c =>
        simp only [checkEq]
        exact Ok.bind' (ihE _ _ _ _) fun T₁ h₁ => Ok.bind' (ihE _ _ _ _) fun S hS =>
          Ok.bind' (Ok.toSort' (ihE _)) fun u hu => Ok.pure' (.defeqDF (hu hS) h₁)
      | pirr =>
        simp only [checkEq]
        exact Ok.bind' (ihI _ _) fun P hP => Ok.bind' (ihI _ _) fun P' hP' =>
          Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ hr => Ok.bind' (ihI _ _) fun S hS =>
          Ok.bind' (Ok.toSort' (ihE _)) fun u hu => Ok.ite' fun hw => by
            simp only [Bool.and_eq_true] at hw
            exact Ok.pure' (.proofIrrel (.defeqDF (.sortDF (wfB_sound hw.1)
              (wfB_sound (l := .zero) rfl) (levelEqB_sound hw.2)) (hu hS)) hP (hr hP'))
      | nat q =>
        simp only [checkEq]
        exact Ok.ite' fun ⟨hn, h₁, h₂⟩ => h₁ ▸ h₂ ▸ Ok.pure' (certified_sound hcv.2.1 hn)
      | natB q =>
        simp only [checkEq]
        exact Ok.ite' fun ⟨hn, hl, h₁, h₂⟩ => h₁ ▸ h₂ ▸
          Ok.pure' (certified_soundL (hcv.2.1 .lit (by simpa using hl)) hcv.2.1 hn)
      | eta =>
        simp only [checkEq]; split
        · rename_i A f
          refine Ok.ite' fun hf => ?_
          subst hf
          refine Ok.bind' (ihI _ _) fun T hT => ?_
          split
          · exact Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₀ => Ok.bind' (Ok.retyM' hcv.2.2.1 ihE) fun _ h₁ =>
              Ok.pure' (.eta (h₁ (h₀ hT)))
          · exact Ok.failure'
        · exact Ok.failure'

/-- A run of `x` from a fresh cache that answers `a` satisfies `P`. -/
theorem Ok.run_empty {α} {P : α → Prop} {x : CM α} {a : α} {w : Nat} {g : Bool} {c : Nat} (hx : Ok env U P x)
    (h : x.run' { work := w, keep := g, cap := c } = .ok a) : P a := by
  cases hr : x.run { work := w, keep := g, cap := c } with
  | error => simp only [StateT.run', StateT.run] at h hr; rw [hr] at h; cases h
  | ok p =>
    obtain ⟨a', C'⟩ := p
    have hr' := hr; simp only [StateT.run', StateT.run] at h hr'; rw [hr'] at h; cases h
    exact (hx _ _ C' (TCache.Sound.fresh w g c) hr).2

/-! ## The interface the checkers use -/

variable (env U cv)

/-- Inference: the conversion-free `infer` first, then the certified one; on failure, the
checker's reason. -/
def inferE (Γ : List VExpr) (e : VExpr) : Except Fail VExpr :=
  match infer env U Γ e with
  | some T => .ok T
  | none => (inferF env U cv cv.fuel Γ e).run' { work := cv.work, keep := cv.keep, cap := cv.cap }

def inferC (Γ : List VExpr) (e : VExpr) : Option VExpr := (inferE env U cv Γ e).toOption

/-- `A ≡ B` at a sort, by the search's certificate; on failure, the checker's reason. -/
def convE (Γ : List VExpr) (A B : VExpr) : Except Fail Unit :=
  match (checkEq env U cv cv.fuel Γ A B (cv.eq Γ A B)).run' { work := cv.work, keep := cv.keep, cap := cv.cap } with
  | .ok (.sort _) => .ok ()
  | .ok _ => .error .refuse
  | .error f => .error f

def convTyB (Γ : List VExpr) (A B : VExpr) : Bool :=
  match convE env U cv Γ A B with
  | .ok _ => true
  | .error _ => false

/-- The sort `T` is, syntactically or through the search's certificate. -/
def sortOfC (Γ : List VExpr) (T : VExpr) : Option VLevel :=
  ((toSort cv Γ T (checkEq env U cv cv.fuel Γ)).run' { work := cv.work, keep := cv.keep, cap := cv.cap }).toOption

variable {env U cv}

theorem ok_of_toOption {α} {x : Except Fail α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x <;> simp [Except.toOption] at h ⊢; exact h

theorem inferC_sound (hcv : cv.Sound env) {Γ : List VExpr} {e T : VExpr}
    (h : inferC env U cv Γ e = some T) : env.HasType U Γ e T := by
  have h := ok_of_toOption h
  unfold inferE at h; split at h
  · rename_i hi; cases h; exact infer_sound env U hi
  · exact Ok.run_empty ((conv_sound hcv _).1 Γ e) h

theorem convTyB_sound (hcv : cv.Sound env) {Γ : List VExpr} {A B : VExpr}
    (h : convTyB env U cv Γ A B = true) : DefEqTy env U Γ A B := by
  unfold convTyB at h; split at h
  · rename_i hc; unfold convE at hc; split at hc
    · exact ⟨_, Ok.run_empty ((conv_sound hcv _).2 Γ A B _) ‹_›⟩
    · cases hc
    · cases hc
  · cases h

theorem sortOfC_sound (hcv : cv.Sound env) {Γ : List VExpr} {e T : VExpr} {u : VLevel}
    (h : sortOfC env U cv Γ T = some u) (he : env.HasType U Γ e T) :
    env.HasType U Γ e (.sort u) :=
  Ok.run_empty (Ok.toSort' ((conv_sound hcv _).2 Γ)) (ok_of_toOption h) he

end Soulgem.SpecK.NatOps
