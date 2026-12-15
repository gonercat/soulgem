import Reach.Tab

/-!
# Inductive, core and quotient steps over the static table

`Tab.lean` serves the definition, theorem and opaque steps. Here the other `AdmitsK` constructors read the prefix
through the same table. `TInv` states the prefix's environment equals `T.envT base k` and its record view is read
from the inductive sublog `T.indOf k`, so a premise at the table is the step's premise at the prefix by rewriting.

What a step adds to the environment is stated once per operation as `Adds env env' cs ds` (the constants `cs`
shadowing `env`'s, the equations `ds`), so the next bound's rows and equations are compared with computed lists.
-/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK
open Soulgem.SpecK.NatOps hiding natTy

/-! ## Environment deltas -/

/-- The constant a list of additions gives `c`, the first match winning. -/
def lookC (cs : List (Name × VConstant)) (c : Name) : Option VConstant :=
  (cs.find? fun x => decide (x.1 = c)).map (·.2)

theorem lookC_append (cs cs' : List (Name × VConstant)) (c : Name) :
    lookC (cs ++ cs') c = (lookC cs c).or (lookC cs' c) := by
  unfold lookC; rw [List.find?_append]; cases cs.find? fun x => decide (x.1 = c) <;> rfl

theorem lookC_none {cs : List (Name × VConstant)} {c : Name} (h : c ∉ cs.map (·.1)) : lookC cs c = none := by
  unfold lookC
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx hd
  exact h (List.mem_map.mpr ⟨x, hx, of_decide_eq_true hd⟩)

/-- `env'` is `env` with the constants `cs` (shadowing) and the equations `ds` added. -/
structure Adds (env env' : VEnv) (cs : List (Name × VConstant)) (ds : List VDefEq) : Prop where
  consts : ∀ c, env'.constants c = (lookC cs c).or (env.constants c)
  defeqs : ∀ d, env'.defeqs d ↔ env.defeqs d ∨ d ∈ ds

theorem Adds.refl (env : VEnv) : Adds env env [] [] :=
  ⟨fun c => by simp [lookC], fun d => by simp⟩

theorem Adds.trans {e₁ e₂ e₃ : VEnv} {cs cs' : List (Name × VConstant)} {ds ds' : List VDefEq}
    (h₁ : Adds e₁ e₂ cs ds) (h₂ : Adds e₂ e₃ cs' ds') : Adds e₁ e₃ (cs' ++ cs) (ds ++ ds') := by
  refine ⟨fun c => ?_, fun d => ?_⟩
  · rw [h₂.consts, h₁.consts, lookC_append, Option.or_assoc]
  · rw [h₂.defeqs, h₁.defeqs, List.mem_append, or_assoc]

theorem adds_addConst {env env' : VEnv} {n : Name} {ci : VConstant} (h : env.addConst n ci = some env') :
    Adds env env' [(n, ci)] [] := by
  refine ⟨fun c => ?_, fun d => ?_⟩
  · rw [addConst_const h c]
    by_cases hn : n = c
    · simp [hn, lookC]
    · simp [hn, lookC]
  · rw [addConst_defeqs h]; simp

theorem adds_addDefEq (env : VEnv) (d : VDefEq) : Adds env (env.addDefEq d) [] [d] :=
  ⟨fun c => by simp [lookC, VEnv.addDefEq], fun x => by simp [VEnv.addDefEq, or_comm]⟩

theorem adds_foldl_addDefEq : ∀ (ds : List VDefEq) (env : VEnv), Adds env (ds.foldl VEnv.addDefEq env) [] ds
  | [], env => Adds.refl env
  | d :: ds, env => by
    have h := (adds_addDefEq env d).trans (adds_foldl_addDefEq ds (env.addDefEq d))
    simpa using h

/-- A monadic fold whose every step adds a known batch adds their concatenation (later batches shadow). -/
theorem adds_foldlM {α : Type} (g : α → List (Name × VConstant) × List VDefEq) (f : VEnv → α → Option VEnv)
    (hf : ∀ e j e', f e j = some e' → Adds e e' (g j).1 (g j).2) :
    ∀ (l : List α) (env env' : VEnv), l.foldlM f env = some env' →
      Adds env env' (l.reverse.flatMap fun j => (g j).1) (l.flatMap fun j => (g j).2)
  | [], env, env', h => by cases h; exact Adds.refl env
  | j :: l, env, env', h => by
    rw [List.foldlM_cons] at h
    cases he : f env j with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have := (hf env j e he).trans (adds_foldlM g f hf l e env' h)
      simpa [List.reverse_cons, List.flatMap_append] using this

theorem flatMap_nil_fn {α β : Type} : ∀ l : List α, (l.flatMap fun _ => ([] : List β)) = []
  | [] => rfl
  | _ :: l => by rw [List.flatMap_cons, flatMap_nil_fn l]; rfl

theorem adds_addFold {env env' : VEnv} {cs : List (Name × VConstant)} (h : addFold env cs = some env') :
    Adds env env' cs.reverse [] := by
  have := adds_foldlM (fun x => ([x], [])) (fun e x => e.addConst x.1 x.2)
    (fun e x e' hx => adds_addConst hx) cs env env' h
  simpa [flatMap_nil_fn] using this

/-- What a plain block adds (`SBlock.add`): its types, constructors and recursors, then its iota rules. -/
def blockCs (b : SBlock) : List (Name × VConstant) :=
  (BlockModel.recConsts b).reverse ++ (BlockModel.ctorConsts b).reverse ++ (BlockModel.typeConsts b).reverse

def blockDs (b : SBlock) : List VDefEq :=
  (List.range b.ntypes).flatMap fun d => (List.range (b.types[d]!).ctors.length).map (b.iota d)

theorem adds_add {b : SBlock} {env env' : VEnv} (h : b.add env = some env') : Adds env env' (blockCs b) (blockDs b) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec h
  rw [BlockModel.withTypes_eq] at h1
  have := (((adds_addFold h1).trans (adds_addFold h2)).trans (adds_addFold h3)).trans
    (adds_foldl_addDefEq (blockDs b) e₃)
  rw [BlockModel.iotaFold_eq]
  simpa [blockCs, blockDs, List.append_assoc] using this

theorem adds_plainEnvK (tys : List InductiveType) (b : SBlock) (env : VEnv) :
    Adds env (plainEnvK tys b env) [] (if isRecTys tys then [] else b.etaRules) := by
  unfold plainEnvK
  split
  · exact Adds.refl env
  · exact adds_foldl_addDefEq _ env

/-- What `piEnvK` adds for member `j`: its hidden projections, their iota rules, and its eta rule when it has one. -/
def piStep (tys : List InductiveType) (r : RBlock) (j : Nat) : List (Name × VConstant) × List VDefEq :=
  match r.b.piCtor? j with
  | none => ([], [])
  | some c => ((r.piConsts (piNames r j) j c).reverse,
      (List.range c.fields.length).map (r.piIota (piNames r j) c) ++
        (if !isRecTys tys && r.b.nonRec && (r.b.types[j]!).indices.isEmpty then
          [r.b.etaRulePM (piNames r j) j c] else []))

def piCs (tys : List InductiveType) (r : RBlock) : List (Name × VConstant) :=
  (List.range r.nuser).reverse.flatMap fun j => (piStep tys r j).1

def piDs (tys : List InductiveType) (r : RBlock) : List VDefEq :=
  (List.range r.nuser).flatMap fun j => (piStep tys r j).2

/-- No template name is a `.num` name, so every hidden projection name (`piName`, a `.num` of a `.num`) is
template-free, and so is every name `piCs` adds: tab_plain's `hlit` needs only the block's own names checked. -/
theorem templFreeB_num_num (J : Name) (k i : Nat) : templFreeB (.num (.num J k) i) = true := by
  have h : templNames.all (fun m => match m with | .num _ _ => false | _ => true) = true := by decide
  cases hm : templNames.contains (.num (.num J k) i)
  · simp only [templFreeB, hm, Bool.not_false, Bool.true_and]
    rfl
  · have := List.all_eq_true.mp h _ (List.contains_iff_mem.mp hm)
    simp at this

theorem piCs_templFree (tys : List InductiveType) (r : RBlock) : ∀ x ∈ piCs tys r, templFreeB x.1 = true := by
  intro x hx
  simp only [piCs, List.mem_flatMap, List.mem_reverse, List.mem_range] at hx
  obtain ⟨j, -, hx⟩ := hx
  unfold piStep at hx
  split at hx
  · cases hx
  · simp only [RBlock.piConsts, List.mem_reverse, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact templFreeB_num_num _ _ _

theorem adds_piEnvK {tys : List InductiveType} {r : RBlock} {env env' : VEnv} (h : piEnvK tys r env = some env') :
    Adds env env' (piCs tys r) (piDs tys r) := by
  unfold piEnvK at h
  refine adds_foldlM (piStep tys r) _ (fun e j e' hs => ?_) _ env env' h
  unfold piStep
  split at hs
  · rename_i hc; simp only [hc]; cases hs; exact Adds.refl e
  · rename_i c hc
    simp only [hc]
    split at hs
    · cases hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨e₁, h₁, h₂⟩ := hs
    obtain ⟨e₂, he₂, rfl⟩ := Nested.addPiProj_spec h₁
    have hp := (adds_addFold he₂).trans
      (adds_foldl_addDefEq ((List.range c.fields.length).map (r.piIota (piNames r j) c)) e₂)
    split at h₂
    · rename_i hcond
      cases h₂
      have := hp.trans (adds_addDefEq _ (r.b.etaRulePM (piNames r j) j c))
      rw [if_pos hcond]
      simpa using this
    · rename_i hcond
      cases h₂
      rw [if_neg hcond, List.append_nil]
      exact hp

/-! ## The plain inductive step

The step's premises at the table: `buildK`, the nesting test, `WF`, the recursor pin and `LetTyped` read the table's
definitions, record view (the sublog with the block added, for the pin) and environment. What the block adds
(`blockCs`, `piCs`; `blockDs`, eta, `piDs`) is compared with the rows and equations at `k`. -/

theorem tab_plain {T : Tab} {base : VEnv} {E : List KDecl} {kL k : Nat} (hS : TabSound T)
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock}
    (hk : E[k]? = some ⟨.inductDecl lps nps tys false, recs⟩)
    (hb : buildK n (T.lookT k) (T.kvOf base k) (typeOfEnvV (T.kvOf base k).small (T.envL base k)) (T.recOf k)
      lps nps tys = some b)
    (hnn : notNestedP (indParamsOf ((T.indOf k).map KDecl.decl)) nps tys = true)
    (hwf : b.WF (T.envL base k))
    (hπ : ((b.add (T.envL base k)).bind fun e => piEnvK tys (RBlock.plain b) (plainEnvK tys b e)).isSome = true)
    (hpin : recPinB (fun Us x => trF (T.lookT k)
        (recViewG (coreAt base) (T.indOf k ++ [⟨.inductDecl lps nps tys false, recs⟩]) (T.recOf k ++ [RBlock.plain b]))
        (typeOfEnvV (recViewG (coreAt base) (T.indOf k ++ [⟨.inductDecl lps nps tys false, recs⟩])
          (T.recOf k ++ [RBlock.plain b])).small (T.envL base k)) (T.recOf k) Us n [] x) tys nps b recs = true)
    (hlet : LetTyped (T.lookT k) (T.kvOf base k) (T.envL base k) (T.recOf k) lps b tys)
    (hu : uniformK lps nps tys = true)
    (hst : stagesKP (T.declT k) (.inductDecl lps nps tys false) = true)
    (hnG : ∀ x ∈ (BlockModel.typeConsts b ++ BlockModel.ctorConsts b ++ BlockModel.recConsts b).map (·.1),
      IsLitNameG x = false)
    (hv : ((BlockModel.typeConsts b ++ BlockModel.ctorConsts b ++ BlockModel.recConsts b).map (·.1)).all
      (!isLitVB ·) = true)
    (hlit : k < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ k ∧ (blockCs b).all (fun x => templFreeB x.1) = true)
    (hcsG : ∀ x ∈ piCs tys (RBlock.plain b) ++ blockCs b, IsLitNameG x.1 = false)
    (hnamesL : ∀ c ∈ T.namesAt k, IsLitNameG c = true →
      ∃ s ∈ declLits (.inductDecl lps nps tys false), c = litName s)
    (hlrows : ∀ s ∈ declLits (.inductDecl lps nps tys false), ∃ rs, T.find (litName s) = some rs ∧
      rs.const = some ⟨0, strTy⟩ ∧ rs.dval = none ∧ rs.decl = false ∧
      (rs.pos < k ∨ rs.pos = k ∧ base.constants (litName s) = none))
    (hcs : ∀ x ∈ piCs tys (RBlock.plain b) ++ blockCs b, x.1 ∈ T.namesAt k)
    (hdk : ∀ c ∈ declNamesK ⟨.inductDecl lps nps tys false, recs⟩, c ∈ T.namesAt k)
    (hrows : ∀ c ∈ T.namesAt k, ∃ r, T.find c = some r ∧ r.pos = k ∧ r.dval = none ∧
      r.decl = (declNamesK ⟨.inductDecl lps nps tys false, recs⟩).contains c ∧
      (IsLitNameG c = false → r.const = lookC (piCs tys (RBlock.plain b) ++ blockCs b) c ∧ r.const ≠ none))
    (hdqk : T.dqAt k = blockDs b ++ (if isRecTys tys then [] else b.etaRules) ++ piDs tys (RBlock.plain b))
    (hldq : T.ldqAt k = (declLits (.inductDecl lps nps tys false)).filterMap (T.newLit k))
    (hio : T.indOf (k + 1) = T.indOf k ++ [⟨.inductDecl lps nps tys false, recs⟩])
    (hrec : T.recOf (k + 1) = T.recOf k ++ [RBlock.plain b])
    (hTk : k + 1 = kL → Soulgem.Core.coreEnv ≤ base ∧
      (natCoreConsts ++ templConsts).all (Soulgem.SpecK.constB (T.envT base (k + 1))) = true ∧
      ∀ p ∈ natCoreDefs ++ templDefs, (T.envT base (k + 1)).defeqs p.2) :
    PK (TI T base E kL) base E k → PK (TI T base E kL) base E (k + 1) := by
  rintro ⟨env, rec, hA, hI, hTI⟩
  have hT := hTI.tinv
  have htk := take_succ_of hk
  obtain rfl := hT.env
  obtain rfl := hT.recEq
  -- the literal phase
  have hlitrow : ∀ c rc, T.find c = some rc → rc.pos = k → IsLitNameG c = true →
      ∃ s ∈ declLits (.inductDecl lps nps tys false), c = litName s :=
    fun c rc hf hp hl => hnamesL c (hp ▸ hS c rc hf) hl
  obtain ⟨hP, hleL, hcL⟩ := lit_phase hTI hI (hlit.imp id And.left) hlitrow hlrows hldq
  have hold : ∀ s ∈ declLits (.inductDecl lps nps tys false), ∀ rs, T.find (litName s) = some rs →
      rs.pos < k → (T.envT base k).constants (litName s) = rs.const := by
    intro s _ rs hf hp; simp [Tab.envT, Tab.constT, hf, hp]
  obtain ⟨env₁, h1⟩ : ∃ env₁, b.add (T.envL base k) = some env₁ := by
    cases h : b.add (T.envL base k) with
    | none => rw [h] at hπ; cases hπ
    | some e => exact ⟨e, rfl⟩
  rw [h1] at hπ
  obtain ⟨envπ, h2⟩ := Option.isSome_iff_exists.mp hπ
  have h2' : piEnvK tys (RBlock.plain b) (plainEnvK tys b env₁) = some envπ := h2
  have hAd := ((adds_add h1).trans (adds_plainEnvK tys b env₁)).trans (adds_piEnvK h2')
  simp only [List.nil_append] at hAd
  have hle : T.envL base k ≤ envπ :=
    (Nested.add_le h1).trans ((plainEnvK_le tys b env₁).trans (piEnvK_le h2'))
  -- no literal made ready by the block
  have hnil : litsNew (E.take k) (.inductDecl lps nps tys false) (T.envL base k) envπ = [] := by
    rcases hlit with ⟨hkL, hl⟩ | ⟨-, hfr⟩
    · unfold litsNew; rw [hTI.nolit (Nat.le_of_lt hkL), hl]; rfl
    · refine litsNew_nil_of_ready fun s => litReadyG_congr (fun c hcf => ?_) s
      rw [hAd.consts c, lookC_none]
      · rfl
      · intro hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        rw [(List.mem_append.mp hx).elim (piCs_templFree _ _ x) (List.all_eq_true.mp hfr x)] at hcf; cases hcf
  have hQ : LitsEq envπ (litsNew (E.take k) (.inductDecl lps nps tys false) (T.envL base k) envπ) envπ := by
    rw [hnil]; exact .nil
  -- the premises at the prefix
  have hl' : defValOf (E.take k) = T.lookT k := funext hT.look
  have hv' := hT.view
  have hbE : buildE (coreAt base) n (E.take k) (T.envL base k) (T.recOf k) lps nps tys = some b := by
    unfold buildE; rw [hl', hv']; exact hb
  have hnnE : notNested (E.take k) nps tys = true := by
    unfold notNested; rw [← indParamsOf_indSub, hT.ind]; exact hnn
  have hview' : recViewG (coreAt base) (E.take k ++ [⟨.inductDecl lps nps tys false, recs⟩])
      (T.recOf k ++ [RBlock.plain b]) = recViewG (coreAt base) (T.indOf k ++ [⟨.inductDecl lps nps tys false, recs⟩])
      (T.recOf k ++ [RBlock.plain b]) := by
    rw [← recViewG_indSub, indSub_append, indSub_single_of rfl, hT.ind]
  have hdv : defValOf (E.take k ++ [⟨.inductDecl lps nps tys false, recs⟩]) = defValOf (E.take k) := by
    funext x; rw [defValOf_append]
  have hpinE : plainPin (coreAt base) n (E.take k) (T.envL base k) (T.recOf k) lps nps tys recs b = true := by
    unfold plainPin trClosed; rw [hview', hl']; exact hpin
  have hletE : LetTyped (defValOf (E.take k)) (recViewG (coreAt base) (E.take k) (T.recOf k)) (T.envL base k)
      (T.recOf k) lps b tys := by
    rw [hl', hv']; exact hlet
  have hA' : AdmitsK base (E.take k ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ (T.recOf k ++ [RBlock.plain b]) :=
    AdmitsK.plain hA hbE hnnE hwf h1 hpinE hletE hu (stagesK_of_tinv hT hst) hP hnG h2' hQ
  have hTW : declLits (.inductDecl lps nps tys false) = [] ∨ ∀ s, DefWF (T.envT base k) (litVal s) := by
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact Or.inl hl
    · exact Or.inr (litVal_typed_of_templ (hTI.templ hkL).core0)
  have hI' : LitInvK envπ := LitInvK.plainStep hI hP hTW h1 hnG hv h2' hQ
  -- the invariant one entry further
  have hT' : TInv T base E (k + 1) envπ (T.recOf k ++ [RBlock.plain b]) := by
    refine tinv_succ hk (fun c => ∃ rc, T.find c = some rc ∧ rc.pos = k) (fun c rc hf hp => ⟨rc, hf, hp⟩) hT
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrec.symm
    · rintro c ⟨rc, hf, hp⟩
      rw [hdv, hT.look, (lookT_at hf hp).1, (lookT_at hf hp).2]
      obtain ⟨r', hf', -, hdv', -⟩ := hrows c (hp ▸ hS c rc hf)
      rw [hf] at hf'; cases hf'; exact hdv'.symm
    · intro c _; rw [hdv]
    · rintro c ⟨rc, hf, hp⟩
      rw [(declT_at hf hp).1]
      have h1 := hT.decl c
      simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false] at h1 ⊢
      rw [h1, (declT_at hf hp).2, Bool.false_or]
      obtain ⟨r', hf', -, -, hdc, -⟩ := hrows c (hp ▸ hS c rc hf)
      rw [hf] at hf'; cases hf'; exact hdc.symm
    · intro c hc
      simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      have hno : (declNamesK ⟨.inductDecl lps nps tys false, recs⟩).contains c = false := by
        cases hcon : (declNamesK ⟨.inductDecl lps nps tys false, recs⟩).contains c
        · rfl
        · exfalso; apply hc
          obtain ⟨r, hf, hp, -⟩ := hrows c (hdk c (List.contains_iff_mem.mp hcon))
          exact ⟨r, hf, hp⟩
      rw [hno, Bool.or_false]
    · rintro c ⟨rc, hf, hp⟩
      rw [(constT_at hf hp).1, hAd.consts c]
      obtain ⟨r', hf', -, -, -, hcst⟩ := hrows c (hp ▸ hS c rc hf)
      rw [hf] at hf'; cases hf'
      cases hG : IsLitNameG c with
      | false =>
        obtain ⟨hcst, hne⟩ := hcst hG
        rw [hcst] at hne ⊢
        cases hlk : lookC (piCs tys (RBlock.plain b) ++ blockCs b) c with
        | none => exact absurd hlk hne
        | some y => rfl
      | true =>
        rw [lookC_none]
        · simp [Tab.envL, Tab.constL, hf, hp, hG]
        · intro hm
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
          rw [hcsG x hx] at hG; cases hG
    · intro c hc
      rw [hAd.consts c, lookC_none]
      · show (T.envL base k).constants c = _
        by_cases hl : ∃ s ∈ declLits (.inductDecl lps nps tys false), c = litName s
        · obtain ⟨s, hs, rfl⟩ := hl
          obtain ⟨rs, hf, hcst, -, -, hp⟩ := hlrows s hs
          rcases hp with hp | ⟨hp, -⟩
          · have he := (hold s hs rs hf hp).trans hcst
            rw [hleL.1 he, he]
          · exact absurd ⟨rs, hf, hp⟩ hc
        · exact hcL c fun s hs h => hl ⟨s, hs, h⟩
      · intro hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        obtain ⟨r, hf, hp, -⟩ := hrows x.1 (hcs x hx)
        exact hc ⟨r, hf, hp⟩
    · intro d
      rw [hAd.defeqs, hdqk]
      simp only [Tab.envL, Tab.envT, or_assoc]
    · rw [indSub_append, indSub_single_of rfl, hT.ind, hio]
  refine ⟨envπ, T.recOf k ++ [RBlock.plain b], htk ▸ hA', hI', ⟨hT', fun hk1 => ?_, fun hk1 => ?_⟩⟩
  · rw [htk, List.map_append, List.flatMap_append, hTI.nolit (by omega)]
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · simp [hl]
    · omega
  · by_cases hkk : kL ≤ k
    · exact TemplCore.mono (hTI.templ hkk) (hleL.trans hle)
    · obtain ⟨hcore, hc, hd⟩ := hTk (by omega)
      exact templCore_of_tinv hT' (htk ▸ hA') hcore hc hd

/-- A core entry's declaration is an inductive, a quotient or an axiom: never a definition or theorem. -/
theorem coreMatches_kind {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {base : VEnv} {d : Declaration} (h : CoreMatches look kv env rec base d) :
    ∀ E : List KDecl, ∀ rs, ∀ x, defValOf (E ++ [⟨d, rs⟩]) x = defValOf E x := by
  intro E rs x
  rw [defValOf_append]
  rcases h with ⟨rfl, -⟩ | ⟨-, -, hm⟩
  · rfl
  · cases d <;> first | rfl | exact absurd hm id

/-- A core entry at position `k` that brings its names (a core inductive, the first `.quotDecl`, or a core axiom of
`base`): the environment is unchanged, its names' rows carry `base`'s constants. A repeated `.quotDecl` brings no
name and goes through `tab_coreAgain`. The log facts `coreLogK` read are decided on the prefix. -/
theorem tab_core {T : Tab} {base : VEnv} {E : List KDecl} {kL k : Nat} (hS : TabSound T) {e : KDecl} {n : Nat}
    (hk : E[k]? = some e)
    (hcm : CoreMatches (T.lookT k) (T.kvOf base k) (T.envT base k) (T.recOf k) base e.decl)
    (hpin : coreRecPinB (fun Us x => trF (T.lookT k) (T.kvOf base k)
      (typeOfEnvV (T.kvOf base k).small (T.envT base k)) (T.recOf k) Us n [] x) base e.decl e.recs = true)
    (hlog : coreLogK (E.take k) e = true)
    (hne : isNonemptyDecl e.decl = true → Core.NonemptyIn base ∧ recNamedK (T.recOf k) `Nonempty = false)
    (hl : declLits e.decl = []) (hkL : k + 1 < kL)
    (hdk : ∀ c ∈ declNamesK e, c ∈ T.namesAt k)
    (hrows : ∀ c ∈ T.namesAt k, ∃ r, T.find c = some r ∧ r.pos = k ∧ r.dval = none ∧
      r.decl = (declNamesK e).contains c ∧ r.const = base.constants c)
    (hdqk : T.dqAt k = []) (hldq : T.ldqAt k = [])
    (hio : T.indOf (k + 1) = T.indOf k ++ indSub [e]) (hrec : T.recOf (k + 1) = coreRecK e.decl (T.recOf k)) :
    PK (TI T base E kL) base E k → PK (TI T base E kL) base E (k + 1) := by
  rintro ⟨env, rec, hA, hI, hTI⟩
  have hT := hTI.tinv
  have htk := take_succ_of hk
  obtain rfl := hT.env
  obtain rfl := hT.recEq
  have hl' : defValOf (E.take k) = T.lookT k := funext hT.look
  have hv' := hT.view
  have hdv : ∀ x, defValOf (E.take k ++ [e]) x = defValOf (E.take k) x := by
    rcases e with ⟨d, rs⟩; exact coreMatches_kind hcm _ rs
  have hcmE : CoreMatches (defValOf (E.take k)) (recViewG (coreAt base) (E.take k) (T.recOf k)) (T.envT base k)
      (T.recOf k) base e.decl := by rw [hl', hv']; exact hcm
  have hpinE : coreRecPinB (trClosed n (E.take k) (recViewG (coreAt base) (E.take k) (T.recOf k)) (T.envT base k)
      (T.recOf k)) base e.decl e.recs = true := by unfold trClosed; rw [hl', hv']; exact hpin
  have hA' : AdmitsK base (E.take k ++ [e]) (T.envT base k) (coreRecK e.decl (T.recOf k)) :=
    AdmitsK.core hA hcmE hpinE hlog hne
  have hT' : TInv T base E (k + 1) (T.envT base k) (coreRecK e.decl (T.recOf k)) := by
    refine tinv_succ hk (fun c => ∃ rc, T.find c = some rc ∧ rc.pos = k) (fun c rc hf hp => ⟨rc, hf, hp⟩) hT
      ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) ?_ ?_ hrec.symm
    · rintro c ⟨rc, hf, hp⟩
      rw [hdv, hT.look, (lookT_at hf hp).1, (lookT_at hf hp).2]
      obtain ⟨r', hf', -, hdv', -⟩ := hrows c (hp ▸ hS c rc hf)
      rw [hf] at hf'; cases hf'; exact hdv'.symm
    · intro c _; rw [hdv]
    · rintro c ⟨rc, hf, hp⟩
      rw [(declT_at hf hp).1]
      have h1 := hT.decl c
      simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false] at h1 ⊢
      rw [h1, (declT_at hf hp).2, Bool.false_or]
      obtain ⟨r', hf', -, -, hdc, -⟩ := hrows c (hp ▸ hS c rc hf)
      rw [hf] at hf'; cases hf'; exact hdc.symm
    · intro c hc
      simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      have hno : (declNamesK e).contains c = false := by
        cases hcon : (declNamesK e).contains c
        · rfl
        · exfalso; apply hc
          obtain ⟨r, hf, hp, -⟩ := hrows c (hdk c (List.contains_iff_mem.mp hcon))
          exact ⟨r, hf, hp⟩
      rw [hno, Bool.or_false]
    · rintro c ⟨rc, hf, hp⟩
      rw [(constT_at hf hp).1]
      show T.constT base k c = _
      rw [(constT_at hf hp).2]
      obtain ⟨r', hf', -, -, -, hcst⟩ := hrows c (hp ▸ hS c rc hf)
      rw [hf] at hf'; cases hf'; exact hcst.symm
    · intro d; rw [hldq, hdqk]; simp
    · rw [indSub_append, hT.ind, hio]
  refine ⟨T.envT base k, coreRecK e.decl (T.recOf k), htk ▸ hA', hI, ⟨hT', fun _ => ?_, fun h => absurd h (by omega)⟩⟩
  rw [htk, List.map_append, List.flatMap_append, hTI.nolit (by omega)]; simp [hl]

/-- A core entry that brings no name (a repeated `.quotDecl` over a base holding the quotient, which `core` admits by
`quotK`'s `quotInK`): every name it declares is declared already, no row sits at `k`, the environment is unchanged. -/
theorem tab_coreAgain {T : Tab} {base : VEnv} {E : List KDecl} {kL k : Nat} {e : KDecl} {n : Nat}
    (hk : E[k]? = some e)
    (hcm : CoreMatches (T.lookT k) (T.kvOf base k) (T.envT base k) (T.recOf k) base e.decl)
    (hpin : coreRecPinB (fun Us x => trF (T.lookT k) (T.kvOf base k)
      (typeOfEnvV (T.kvOf base k).small (T.envT base k)) (T.recOf k) Us n [] x) base e.decl e.recs = true)
    (hlog : coreLogK (E.take k) e = true)
    (hne : isNonemptyDecl e.decl = true → Core.NonemptyIn base ∧ recNamedK (T.recOf k) `Nonempty = false)
    (hl : declLits e.decl = []) (hkL : k + 1 < kL)
    (hold : ∀ c ∈ declNamesK e, T.declT k c = true)
    (hnone : ∀ c r, T.find c = some r → r.pos ≠ k)
    (hdqk : T.dqAt k = []) (hldq : T.ldqAt k = [])
    (hio : T.indOf (k + 1) = T.indOf k ++ indSub [e]) (hrec : T.recOf (k + 1) = coreRecK e.decl (T.recOf k)) :
    PK (TI T base E kL) base E k → PK (TI T base E kL) base E (k + 1) := by
  rintro ⟨env, rec, hA, hI, hTI⟩
  have hT := hTI.tinv
  have htk := take_succ_of hk
  obtain rfl := hT.env
  obtain rfl := hT.recEq
  have hl' : defValOf (E.take k) = T.lookT k := funext hT.look
  have hv' := hT.view
  have hdv : ∀ x, defValOf (E.take k ++ [e]) x = defValOf (E.take k) x := by
    rcases e with ⟨d, rs⟩; exact coreMatches_kind hcm _ rs
  have hcmE : CoreMatches (defValOf (E.take k)) (recViewG (coreAt base) (E.take k) (T.recOf k)) (T.envT base k)
      (T.recOf k) base e.decl := by rw [hl', hv']; exact hcm
  have hpinE : coreRecPinB (trClosed n (E.take k) (recViewG (coreAt base) (E.take k) (T.recOf k)) (T.envT base k)
      (T.recOf k)) base e.decl e.recs = true := by unfold trClosed; rw [hl', hv']; exact hpin
  have hA' : AdmitsK base (E.take k ++ [e]) (T.envT base k) (coreRecK e.decl (T.recOf k)) :=
    AdmitsK.core hA hcmE hpinE hlog hne
  have hT' : TInv T base E (k + 1) (T.envT base k) (coreRecK e.decl (T.recOf k)) := by
    refine tinv_succ hk (fun _ => False) (fun c r hf hp => hnone c r hf hp) hT
      (fun _ h => h.elim) (fun c _ => hdv c) (fun _ h => h.elim) ?_ (fun _ h => h.elim) (fun _ _ => rfl) ?_ ?_
      hrec.symm
    · intro c _
      cases hcon : (declNamesK e).contains c
      · simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hcon]
      · have h2 : declaredK (E.take k) c = true := by
          rw [hT.decl c]; exact hold c (List.contains_iff_mem.mp hcon)
        simp only [declaredK] at h2
        simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hcon, h2,
          Bool.or_true]
    · intro d; rw [hldq, hdqk]; simp
    · rw [indSub_append, hT.ind, hio]
  refine ⟨T.envT base k, coreRecK e.decl (T.recOf k), htk ▸ hA', hI, ⟨hT', fun _ => ?_, fun h => absurd h (by omega)⟩⟩
  rw [htk, List.map_append, List.flatMap_append, hTI.nolit (by omega)]; simp [hl]

/-! ## A block's `WF` moves to a larger environment

A block refused by the conversion-free decider is decided at its closure (`checkWFWith` with judgments emitted there) and moved to the prefix by `SBlock.WF.mono`: every judgment of `WF` is monotone, and the constructors'
environment is `withTypes` of each, ordered by `addConst_mono` whenever the larger one exists. -/

theorem foldlM_addConst_mono {α} (g : α → Name × VConstant) : ∀ (ts : List α) {e f e' f' : VEnv}, e ≤ f →
    ts.foldlM (fun x t => x.addConst (g t).1 (g t).2) e = some e' →
    ts.foldlM (fun x t => x.addConst (g t).1 (g t).2) f = some f' → e' ≤ f'
  | [], _, _, _, _, hle, he, hf => by
    simp only [List.foldlM_nil] at he hf
    cases he; cases hf; exact hle
  | t :: ts, e, f, e', f', hle, he, hf => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at he hf
    obtain ⟨e₁, he₁, he'⟩ := he
    obtain ⟨f₁, hf₁, hf'⟩ := hf
    exact foldlM_addConst_mono g ts (addConst_mono hle he₁ hf₁) he' hf'

theorem SBlock.withTypes_mono {b : SBlock} {e f e' f' : VEnv} (hle : e ≤ f) (he : b.withTypes e = some e')
    (hf : b.withTypes f = some f') : e' ≤ f' :=
  foldlM_addConst_mono (fun t : SType => (t.name, { uvars := b.uvars, type := t.type })) b.types hle he hf

theorem DefEqTy.mono {env env' : VEnv} (hle : env ≤ env') {U : Nat} {Γ : List VExpr} {A B : VExpr}
    (h : DefEqTy env U Γ A B) : DefEqTy env' U Γ A B :=
  h.imp fun _ h => h.mono hle

theorem SBlock.FieldOK.mono {b : SBlock} {env env' : VEnv} (hle : env ≤ env') {Γ : List VExpr} {d : Nat}
    {f : SField} (h : b.FieldOK env Γ d f) : b.FieldOK env' Γ d f := by
  unfold SBlock.FieldOK at h ⊢
  split at h
  · exact DefEqTy.mono hle h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨DefEqTy.mono hle h1, fun e he => DefEqTy.mono hle (h2 e he), fun l hl => (h3 l hl).mono hle,
      fun e he => (h4 e he).imp fun _ ⟨hs, hl⟩ => ⟨hs.mono hle, hl⟩⟩

theorem SBlock.WF.mono {b : SBlock} {env env' : VEnv} (h : b.WF env) (hle : env ≤ env')
    (hw : (b.withTypes env').isSome) : b.WF env' := by
  obtain ⟨hs, hl, hp, ht, ⟨env₁, hw₁, hc⟩⟩ := h
  obtain ⟨env₁', hw₁'⟩ := Option.isSome_iff_exists.mp hw
  have hle₁ := SBlock.withTypes_mono hle hw₁ hw₁'
  refine ⟨hs, hl, fun i hi => ?_, fun t ht' => ?_, env₁', hw₁', fun j hj c hc' => ?_⟩
  · exact ⟨(hp i hi).1.mono hle, DefEqTy.mono hle (hp i hi).2⟩
  · exact ⟨fun a ha => ⟨((ht t ht').1 a ha).1.mono hle, DefEqTy.mono hle ((ht t ht').1 a ha).2⟩,
      DefEqTy.mono hle (ht t ht').2⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hc j hj c hc'
    exact ⟨c1.mono hle₁, fun i hi => DefEqTy.mono hle₁ (c2 i hi), fun l hl => (c3 l hl).mono hle₁,
      fun a ha => ⟨(c4 a ha).1.mono hle₁, DefEqTy.mono hle₁ (c4 a ha).2.1, (c4 a ha).2.2.1,
        SBlock.FieldOK.mono hle₁ (c4 a ha).2.2.2⟩⟩

end Soulgem.SpecK.Transfer
