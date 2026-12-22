module

public import Sgcheck.U.SweepEntry
public import Sgcheck.U.DecEids
import all Init.Control.State
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The whole-log induction over the sweep's entries -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

/-- The sweep's state after the first `k` entries of the log. -/
def stAtE (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : Nat → SwSt
  | 0 => st0
  | k + 1 => match log[k]? with
    | some x => (entryRow cfg (stAtE cfg log st0 k) x.1 x.2).2.1
    | none => stAtE cfg log st0 k

/-- Every entry's row passes. -/
def AllPassE (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : Prop :=
  ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → (entryRow cfg (stAtE cfg log st0 k) x.1 x.2).1 = true

def EntryLemmaP (cfg : Cfg) (d : Dec) (kL : Nat) (P : SwSt → KDecl → Array Nat → Prop) : Prop :=
  ∀ (E : List KDecl) (rec : List RBlock) (st : SwSt) (env : VEnv) (e : KDecl) (eid : Array Nat),
    P st e eid → ((valTV e.decl).isSome = true → e.recs = []) →
    Rr cfg d E st env rec → AdmitsKT cfg.km cfg.axs cfg.base E env rec → Frame kL E env →
    (st.litOn = true ↔ kL < E.length) → (E.length < kL → declLits e.decl = []) → (E.length = kL → declLits e.decl ≠ []) →
    (∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size) →
    (entryRow cfg st e eid).1 = true →
    ∃ env' rec', Rr cfg d (E ++ [e]) (entryRow cfg st e eid).2.1 env' rec' ∧
      ((entryRow cfg st e eid).2.1.litOn = true ↔ kL < (E ++ [e]).length) ∧
      ((E.length + 1 = kL → TemplAny env') → AdmitsKT cfg.km cfg.axs cfg.base (E ++ [e]) env' rec' ∧ Frame kL (E ++ [e]) env')

/-- The lemma for every entry. -/
abbrev EntryLemma (cfg : Cfg) (d : Dec) (kL : Nat) : Prop := EntryLemmaP cfg d kL fun _ _ _ => True

theorem take_succ_log (log : List (KDecl × Array Nat)) {k : Nat} {x : KDecl × Array Nat} (h : log[k]? = some x) :
    (log.map Prod.fst).take (k + 1) = (log.map Prod.fst).take k ++ [x.1] := by
  rw [List.take_add_one]
  have : (log.map Prod.fst)[k]? = some x.1 := by simp [h]
  rw [this]; rfl

theorem fold_admits {cfg : Cfg} {d : Dec} {kL : Nat} {log : List (KDecl × Array Nat)} {st0 : SwSt}
    (hbase : cfg.base = Core.coreEnvK cfg.km.prof) (hlit0 : LitInvK cfg.base)
    (h0 : Rr cfg d [] st0 cfg.base []) (hon0 : st0.litOn = true ↔ kL < 0)
    (hk0 : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k < kL → declLits x.1.decl = [])
    (hk1 : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k = kL → declLits x.1.decl ≠ [])
    (hEidS : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → ∀ S : SStore, SStore.Ext (srcOf d) S →
      ∀ a b ty val, x.2[0]? = some a → x.2[1]? = some b → valTV x.1.decl = some (ty, val) →
        S.tm a = ty ∧ S.tm b = val ∧ a < S.size ∧ b < S.size)
    (hlogQ : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → (valTV x.1.decl).isSome = true → x.1.recs = [])
    (hkn : log.length ≠ kL) (hentry : EntryLemma cfg d kL) (hall : AllPassE cfg log st0) :
    ∃ env rec, AdmitsKT cfg.km cfg.axs cfg.base (log.map Prod.fst) env rec := by
  have key : ∀ k, k ≤ log.length → ∃ env rec, Rr cfg d ((log.map Prod.fst).take k) (stAtE cfg log st0 k) env rec ∧
      ((stAtE cfg log st0 k).litOn = true ↔ kL < k) ∧
      ((k = kL → TemplAny env) → AdmitsKT cfg.km cfg.axs cfg.base ((log.map Prod.fst).take k) env rec ∧
        Frame kL ((log.map Prod.fst).take k) env) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨cfg.base, [], h0, hon0, fun hT => ⟨AdmitsKT.base, hlit0, fun _ => by simp, fun hk => hT (by simp at hk; omega)⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨env, rec, hR, hon, hQ⟩ := ih (by omega)
      obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
      have hrow := hall k x hx
      have hlen : ((log.map Prod.fst).take k).length = k := by simp; omega
      have hEid' : ∀ a b ty val, x.2[0]? = some a → x.2[1]? = some b → valTV x.1.decl = some (ty, val) →
          (stAtE cfg log st0 k).ts.src.tm a = ty ∧ (stAtE cfg log st0 k).ts.src.tm b = val ∧
            a < (stAtE cfg log st0 k).ts.src.size ∧ b < (stAtE cfg log st0 k).ts.src.size :=
        hEidS k x hx _ hR.src.1
      have hmem : ∀ y, y ∈ declLitsS (stAtE cfg log st0 k).ts.src x.1.decl x.2 ↔ y ∈ declLits x.1.decl :=
        declLitsS_mem hR.inv.src (fun a b ty val h0 h1 hv => hEid' a b ty val h0 h1 hv)
      have hk1' : ((log.map Prod.fst).take k).length = kL → declLits x.1.decl ≠ [] := fun h => hk1 k x hx (by omega)
      have hk0' : ((log.map Prod.fst).take k).length < kL → declLits x.1.decl = [] := fun h => hk0 k x hx (by omega)
      have hQ' : AdmitsKT cfg.km cfg.axs cfg.base ((log.map Prod.fst).take k) env rec ∧ Frame kL ((log.map Prod.fst).take k) env :=
        hQ (fun hkk => entry_templ hbase hR.inv hR.base (by rw [hlen]; exact hon) (by rw [hlen] at hk1' ⊢; exact hk1' ) hmem
          hrow (by rw [hlen]; exact hkk.symm ▸ rfl))
      obtain ⟨env', rec', hR', hon', hstep⟩ :=
        hentry _ rec _ env x.1 x.2 trivial (hlogQ k x hx) hR hQ'.1 hQ'.2 (by rw [hlen]; exact hon) hk0' hk1' hEid' hrow
      refine ⟨env', rec', ?_, ?_, ?_⟩
      · have := hR'; simpa only [stAtE, hx, take_succ_log log hx] using hR'
      · have := hon'; simpa only [stAtE, hx, take_succ_log log hx, List.length_append, List.length_singleton, hlen] using hon'
      · intro hT
        have := hstep (by rw [hlen]; exact hT)
        simpa only [take_succ_log log hx] using this
  obtain ⟨env, rec, -, -, hQ⟩ := key log.length (Nat.le_refl _)
  have := (hQ fun h => absurd h hkn).1
  rw [List.take_of_length_le (by simp)] at this
  exact ⟨env, rec, this⟩
theorem entryLemma_value {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK cfg.km) (hbase : cfg.base = Core.coreEnvK cfg.km.prof)
    {E : List KDecl} {rec : List RBlock} {st : SwSt} {env : VEnv} {e : KDecl} {eid : Array Nat} {nm : Name}
    {lps : List Name} {tyS valS : Nat} (hcore : coreLikeB cfg.base e.decl = false)
    (hvp : valParts e eid = some (nm, lps, tyS, valS)) (hrecs : e.recs = [])
    (hR : Rr cfg d E st env rec) (hA : AdmitsKT cfg.km cfg.axs cfg.base E env rec) (hF : Frame kL E env)
    (hon : st.litOn = true ↔ kL < E.length) (hk0 : E.length < kL → declLits e.decl = [])
    (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hEid : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size)
    (hrow : (entryRow cfg st e eid).1 = true) :
    ∃ env' rec', Rr cfg d (E ++ [e]) (entryRow cfg st e eid).2.1 env' rec' ∧
      ((entryRow cfg st e eid).2.1.litOn = true ↔ kL < (E ++ [e]).length) ∧
      ((E.length + 1 = kL → TemplAny env') → AdmitsKT cfg.km cfg.axs cfg.base (E ++ [e]) env' rec' ∧ Frame kL (E ++ [e]) env') := by
  obtain ⟨hv1, hv2⟩ := entryRow_value cfg st e eid hcore hvp
  obtain ⟨-, env', h1, h2, h3⟩ := value_entry hP hbase hR hA hF hvp hrecs hEid hon hk0 hk1 hv1 hv2 (valueRow_pass _ _ _ _ _ _ _ _) hrow
  exact ⟨env', rec, h1, h2, h3⟩

theorem foldRows_take (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : ∀ k, k ≤ log.length →
    (((log.take k).foldl (fun (p : Bool × SwSt) x => let r := entryRow cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st0)).2 =
      stAtE cfg log st0 k) ∧
    (((log.take k).foldl (fun (p : Bool × SwSt) x => let r := entryRow cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st0)).1 = true →
      ∀ j (x : KDecl × Array Nat), j < k → log[j]? = some x → (entryRow cfg (stAtE cfg log st0 j) x.1 x.2).1 = true) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun _ j x hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
    have ht : log.take (k + 1) = log.take k ++ [x] := by
      rw [List.take_add_one, hx]; rfl
    rw [ht, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun hall j y hj hy => ?_⟩
    · simp only [stAtE, hx, ih1]
    · simp only [Bool.and_eq_true] at hall
      by_cases hjk : j < k
      · exact ih2 hall.1 j y hjk hy
      · have : j = k := by omega
        subst this
        rw [hx] at hy; cases hy
        rw [← ih1]; exact hall.2

theorem eidFacts {d : Dec} (hE : Sgcheck.EidInv d) (hD : DecInv d) {x : KDecl × Array Nat}
    (hx : ∃ n : Nat, d.out[n]? = some x.1 ∧ d.eids[n]? = some x.2) :
    ∀ S : SStore, SStore.Ext (srcOf d) S → ∀ a b ty val, x.2[0]? = some a → x.2[1]? = some b →
      valTV x.1.decl = some (ty, val) → S.tm a = ty ∧ S.tm b = val ∧ a < S.size ∧ b < S.size := by
  intro S hS a b ty val h0 h1 hv
  obtain ⟨n, h1', h2'⟩ := hx
  have hl := Sgcheck.srcOf_link hE h1' h2'
  have hlt : ∀ i, i < d.exprs.size → i < (srcOf d).size := fun i hi => by
    simp only [SStore.size, srcOf_nodes, NTab.size, KTab.size, Dec.snodes, Array.size_empty, Nat.add_zero, hD.sz]
    exact hi
  have key : ∀ i, i < d.exprs.size → S.tm i = tmOfE d.exprs i := fun i hi => by
    rw [hS.tm (hlt i hi)]; simp only [SStore.tm, srcOf_v]; simp only [tmOfE, GTab.getElem?_def]
    rw [if_pos (by rw [hD.sz]; exact hi)]; simp only [Option.getD_some]
  unfold Sgcheck.EidLink at hl
  obtain ⟨k, c⟩ := x
  simp only at h0 h1 hv hl
  rcases hd : k.decl with v | v | v | v | v | v | v <;> rw [hd] at hv hl <;> dsimp only at hl <;> simp only [valTV] at hv <;>
    first
    | (obtain ⟨i, j, hc, hi, hj, ht, hvv⟩ := hl
       subst hc
       simp at h0 h1
       subst h0; subst h1
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
       refine ⟨by rw [key _ hi]; exact ht.symm, by rw [key _ hj]; exact hvv.symm, ?_, ?_⟩
       · exact Nat.lt_of_lt_of_le (hlt _ hi) hS.size
       · exact Nat.lt_of_lt_of_le (hlt _ hj) hS.size)
    | (cases hv)

end Sgcheck.U.Sweep
