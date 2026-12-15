import Sgcheck.U.GluedCtor
import Sgcheck.U.GluedIota
import Soulgem.Model.EtaProjCore

/-! # The block's rows are rows of the oracle (backward ι)

The type former of a member observes its head token `ind` at every entry list of its parameter-then-index
telescope, and each constructor observes its chain at every entry list of its own telescope. Each lemma shows the
row passes `rowStep`'s realizability filter, so the token is in `rowO`. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec

/-! ## Helpers -/

theorem inst_ne_zero {l : VLevel} (h : l.isNeverZero = true) (ls : List VLevel) : ¬l.inst ls ≈ .zero := by
  intro e
  have := VLevel.equiv_def.1 e []
  rw [VLevel.eval_inst] at this
  exact VLevel.eval_ne_zero_of_isNeverZero h this

theorem instL_subst (ls : List VLevel) {e : VExpr} :
    ∀ {σ : Subst}, (e.subst σ).instL ls = (e.instL ls).subst (fun i => (σ i).instL ls) := by
  induction e with
  | bvar i => intro σ; rfl
  | sort => intro σ; rfl
  | const => intro σ; rfl
  | app f a ihf iha => intro σ; simp only [VExpr.subst, VExpr.instL, ihf, iha]
  | lam A B ihA ihB =>
    intro σ; simp only [VExpr.subst, VExpr.instL, ihA, ihB]
    congr 2; funext i; cases i <;> simp [Subst.lift, VExpr.instL]
  | forallE A B ihA ihB =>
    intro σ; simp only [VExpr.subst, VExpr.instL, ihA, ihB]
    congr 2; funext i; cases i <;> simp [Subst.lift, VExpr.instL]

theorem instL_subst_subst (ls : List VLevel) (e : VExpr) (f σ : Subst) :
    ((e.subst f).instL ls).subst σ = (e.instL ls).subst (fun i => ((f i).instL ls).subst σ) := by
  rw [instL_subst]; exact VExpr.subst_subst

theorem spine_appN : ∀ (as : List VExpr) (f : VExpr), spine (appN f as) = ((spine f).1, (spine f).2 ++ as)
  | [], f => by simp [appN]
  | a :: as, f => by
    show spine (appN (.app f a) as) = _
    rw [spine_appN as]; simp [spine]

theorem piArity_appN : ∀ (as : List VExpr) (f : VExpr), piArity f = 0 → piArity (appN f as) = 0
  | [], _, h => h
  | a :: as, f, _ => piArity_appN as (.app f a) rfl

theorem piArity_forallTel : ∀ (tel : List VExpr) (res : VExpr), piArity (Soulgem.forallTel tel res) = tel.length + piArity res
  | [], _ => by simp [Soulgem.forallTel]
  | A :: tel, res => by simp only [Soulgem.forallTel, piArity, piArity_forallTel tel res, List.length_cons]; omega

theorem piInst_forallTel : ∀ (tel : List VExpr) (res : VExpr) (σ : Subst) (es : List (VExpr × VExpr × List Tok)),
    es.length = tel.length → piInst (Soulgem.forallTel tel res) σ (entArgs es) = some (res.subst (entσ σ es))
  | [], res, σ, [], _ => by simp [piInst, entArgs, entσ, Soulgem.forallTel]
  | A :: tel, res, σ, e :: es, h => by
    simp only [Soulgem.forallTel, entArgs, List.map_cons, piInst]
    exact piInst_forallTel tel res _ es (by simpa using h)
  | [], _, _, _ :: _, h => nomatch h
  | _ :: _, _, _, [], h => nomatch h

/-- Peeling a prefix of a telescope's binders leaves the rest of the telescope under the entries. -/
theorem piInst_forallTel_append : ∀ (tel1 tel2 : List VExpr) (res : VExpr) (σ : Subst)
    (es : List (VExpr × VExpr × List Tok)), es.length = tel1.length →
    piInst (Soulgem.forallTel (tel1 ++ tel2) res) σ (entArgs es) =
      some ((Soulgem.forallTel tel2 res).subst (entσ σ es))
  | [], tel2, res, σ, [], _ => by simp [piInst, entArgs, entσ]
  | A :: tel, tel2, res, σ, e :: es, h => by
    simp only [List.cons_append, Soulgem.forallTel, entArgs, List.map_cons, piInst]
    exact piInst_forallTel_append tel tel2 res _ es (by simpa using h)
  | [], _, _, _, _ :: _, h => nomatch h
  | _ :: _, _, _, _, [], h => nomatch h

theorem subst_appN (σ : Subst) : ∀ (as : List VExpr) (f : VExpr),
    (appN f as).subst σ = appN (f.subst σ) (as.map (VExpr.subst · σ))
  | [], _ => rfl
  | a :: as, f => subst_appN σ as (.app f a)

/-- The substitution a list of terms reaches from `σ`. -/
def tσ (σ : Subst) (ts : List VExpr) : Subst := ts.foldl (fun σ t => σ.cons t) σ

theorem entσ_eq_tσ : ∀ (σ : Subst) (es : List (VExpr × VExpr × List Tok)), entσ σ es = tσ σ (entArgs es)
  | _, [] => rfl
  | σ, e :: es => entσ_eq_tσ (σ.cons e.2.1) es

/-- Entries with empty token lists for terms typed at a telescope's binders. -/
theorem telRaw_of_types {K : Base} {O : Oracle} : ∀ (tel ts : List VExpr) (σ : Subst) (ρ : SEnv),
    ts.length = tel.length →
    (∀ k (h1 : k < tel.length) (h2 : k < ts.length),
      K.env.HasType K.U K.Γ (ts[k]'h2) ((tel[k]'h1).subst (tσ σ (ts.take k)))) →
    ∃ es ρ', TelRaw K O tel σ ρ es (tσ σ ts) ρ' ∧ entArgs es = ts ∧ ∀ e ∈ es, e.2.2 = []
  | [], [], σ, ρ, _, _ => ⟨[], ρ, .nil, rfl, by simp⟩
  | A :: tel, t :: ts, σ, ρ, hl, H => by
    obtain ⟨es, ρ', h, h1, h2⟩ := telRaw_of_types tel ts (σ.cons t) (ρ.cons (· ∈ ([] : List Tok)))
      (by simpa using hl) fun k h1 h2 => H (k + 1) (by simp; omega) (by simp; omega)
    refine ⟨(A.subst σ, t, []) :: es, ρ', .cons (H 0 (by simp) (by simp)) trivial h, by simp [entArgs, ← h1], ?_⟩
    simpa using h2
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h

theorem TelRaw.split {K : Base} {O : Oracle} : ∀ {tel1 tel2 : List VExpr} {σ σ'' : Subst} {ρ ρ'' : SEnv}
    {es : List (VExpr × VExpr × List Tok)}, TelRaw K O (tel1 ++ tel2) σ ρ es σ'' ρ'' →
    ∃ σ' ρ', TelRaw K O tel1 σ ρ (es.take tel1.length) σ' ρ' ∧ TelRaw K O tel2 σ' ρ' (es.drop tel1.length) σ'' ρ''
  | [], _, _, _, _, _, _, h => ⟨_, _, .nil, by simpa using h⟩
  | A :: tel1, tel2, _, _, _, _, _, .cons ht hx h => by
    obtain ⟨σ', ρ', h1, h2⟩ := TelRaw.split h
    exact ⟨σ', ρ', .cons ht hx (by simpa using h1), by simpa using h2⟩

theorem ent_congr : ∀ {es es' : List (VExpr × VExpr × List Tok)}, es.map (·.2) = es'.map (·.2) →
    ∀ (σ : Subst) (ρ : SEnv), entσ σ es = entσ σ es' ∧ entρ ρ es = entρ ρ es'
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | e :: es, e' :: es', h, σ, ρ => by
    simp only [List.map_cons, List.cons.injEq] at h
    show entσ (σ.cons e.2.1) es = entσ (σ.cons e'.2.1) es' ∧ entρ (ρ.cons (· ∈ e.2.2)) es = entρ (ρ.cons (· ∈ e'.2.2)) es'
    rw [show e.2.1 = e'.2.1 from congrArg Prod.fst h.1, show e.2.2 = e'.2.2 from congrArg Prod.snd h.1]
    exact ent_congr h.2 _ _
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

theorem tσ_apply : ∀ (σ : Subst) (ts : List VExpr) (i : Nat),
    tσ σ ts i = if h : i < ts.length then ts.reverse[i]'(by simpa using h) else σ (i - ts.length) := by
  intro σ ts i
  have e := entσ_apply σ (ts.map fun t => (t, t, ([] : List Tok))) i
  rw [entσ_eq_tσ] at e
  have ha : entArgs (ts.map fun t => (t, t, ([] : List Tok))) = ts := by simp [entArgs, Function.comp_def]
  rw [ha] at e
  rw [e]; simp [List.getElem_reverse]

/-- A telescope typed binder by binder is a typed λ-telescope with body `Sort 0`. -/
theorem telTyped_of_get {E : VEnv} {U : Nat} : ∀ {Γ tel : List VExpr},
    (∀ i (hi : i < tel.length), E.IsType U ((tel.take i).reverse ++ Γ) tel[i]) →
    Infer.TelTyped E U Γ tel (.sort .zero) (.sort (.succ .zero))
  | _, [], _ => .sortDF trivial trivial lv_refl
  | Γ, A :: tel, H => ⟨by
      have := H 0 (by simp)
      simp only [List.take_zero, List.reverse_nil, List.nil_append, List.getElem_cons_zero] at this
      exact this, telTyped_of_get fun i hi => by
      have := H (i + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using this⟩

section Ty
variable {E : VEnv} {b : SBlock} {d q : Nat}

/-- Member `d`'s parameters then indices. -/
def tyTel (b : SBlock) (d : Nat) : List VExpr := b.params ++ (b.types[d]!).indices

theorem CtorFacts.tyOK (hF : CtorFacts E b d q) :
    ∀ i (hi : i < (tyTel b d).length), E.IsType b.uvars (((tyTel b d).take i).reverse ++ []) (tyTel b d)[i] := by
  intro i hi
  rw [List.append_nil]
  unfold tyTel at hi ⊢
  by_cases hin : i < b.params.length
  · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hin, ← getElem!_pos b.params i hin]
    exact (hF.params i hin).1
  · obtain ⟨a, rfl⟩ : ∃ a, i = b.params.length + a := ⟨i - b.params.length, by omega⟩
    have ha : a < (b.types[d]!).indices.length := by simp only [List.length_append] at hi; omega
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    have := hF.indices a ha
    rwa [getElem!_pos _ a ha] at this

theorem CtorFacts.idx_closed (hE : E.Ordered) (hF : CtorFacts E b d q) {a : Nat}
    (ha : a < (b.types[d]!).indices.length) : ((b.types[d]!).indices[a]!).ClosedN (b.nparams + a) := by
  have hlen : b.nparams + a < (tyTel b d).length := by
    simp only [tyTel, List.length_append, SBlock.nparams]; omega
  have := BlockModel.tel_entry_closed hE.closed (Γ0 := []) trivial hF.tyOK hlen
  simp only [List.length_nil, Nat.zero_add] at this
  have e : (tyTel b d)[b.nparams + a]'hlen = (b.types[d]!).indices[a]! := by
    simp only [tyTel, SBlock.nparams]
    rw [List.getElem_append_right (by omega), getElem!_pos _ a ha]
    simp
  rwa [e] at this

end Ty

/-- `Spec.subst f · k` as a substitution: variables below `k` kept, the rest read from `f` and lifted. -/
def liftSN (f : Nat → VExpr) (k : Nat) : Subst := fun i => if i < k then .bvar i else (f (i - k)).liftN k

theorem liftSN_lift (f : Nat → VExpr) (k : Nat) : (liftSN f k).lift = liftSN f (k + 1) := by
  funext i
  cases i with
  | zero => simp [Subst.lift, liftSN]
  | succ i =>
    simp only [Subst.lift, liftSN]
    by_cases h : i < k
    · rw [if_pos h, if_pos (by omega)]
      simp [VExpr.lift, VExpr.liftN]
    · rw [if_neg h, if_neg (by omega), VExpr.liftN_succ]
      congr 3; omega

theorem spec_subst (f : Nat → VExpr) : ∀ (e : VExpr) (k : Nat), Spec.subst f e k = e.subst (liftSN f k)
  | .bvar i, k => by simp only [Spec.subst, VExpr.subst, liftSN]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app g a, k => by simp only [Spec.subst, VExpr.subst, spec_subst f g k, spec_subst f a k]
  | .lam A B, k => by
    simp only [Spec.subst, VExpr.subst, spec_subst f A k, spec_subst f B (k + 1), liftSN_lift]
  | .forallE A B, k => by
    simp only [Spec.subst, VExpr.subst, spec_subst f A k, spec_subst f B (k + 1), liftSN_lift]

theorem spec_subst0 (f : Nat → VExpr) (e : VExpr) : Spec.subst f e = e.subst f := by
  rw [spec_subst]; congr 1; funext i; simp [liftSN]

theorem forall₂_of_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, l.length = l'.length →
    (∀ i (h : i < l.length) (h' : i < l'.length), R l[i] l'[i]) → List.Forall₂ R l l'
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, h, H => .cons (H 0 (by simp) (by simp))
      (forall₂_of_get (by simpa using h) fun i h h' => H (i + 1) (by simp; omega) (by simp; omega))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

section TyTel
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- From entries of the block's parameters-then-fields telescope, entries of member `d`'s
parameters-then-indices telescope: the parameter entries kept, each index entry the constructor's index argument
with no tokens. The entries are the type's arguments in the constructor's result type. -/
theorem tyTel_of_mid {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {b : SBlock} {d q : Nat}
    (hF : CtorFacts E b d q) (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    {L : List VLevel} (hls : ∀ l ∈ L, l.WF K.U)
    {esM : List (VExpr × VExpr × List Tok)} {σM : Subst} {ρM : SEnv}
    (hM : TelRaw K O ((b.params ++ (iCtor b d q).fields.map (·.ty)).map (VExpr.instL L)) .id ρnil esM σM ρM) :
    ∃ esT σT ρT, TelRaw K O ((tyTel b d).map (VExpr.instL L)) .id ρnil esT σT ρT ∧
      List.Forall₂ (fun e a => e.2.1 = a.subst σM ∧ ∀ x ∈ e.2.2, Down K (Raw K O a σM ρM) x) esT
        ((Spec.vars (b.nparams + (iCtor b d q).fields.length) 0 b.nparams ++ (iCtor b d q).idx).map
          (VExpr.instL L)) ∧
      esT.take b.nparams = esM.take b.nparams := by
  have hMl : esM.length = b.nparams + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq hM]; simp [SBlock.nparams]
  obtain ⟨hσM, hρM⟩ := TelRaw.ent hM
  have hrefl : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b) esM esM :=
    forall₂_of_get rfl fun i _ _ => ⟨.inl rfl, fun _ hb => Down.self hb⟩
  have hTT := (telTyped_of_get hF.midOK).instL hls
  have hfit := (TelRaw.fits2 henv hΓ₀ hE hv (Γ0 := []) hM hM hrefl trivial (TelTyped.isType hE hTT trivial)
    (fits_nil _ _ _) (fun _ _ h => Down.self h)).1
  rw [List.append_nil, ← List.map_reverse] at hfit
  have hM0 := hM
  rw [List.map_append] at hM0
  obtain ⟨σP, ρP, hMP, -⟩ := TelRaw.split hM0
  have hPl : (b.params.map (VExpr.instL L)).length = b.nparams := by simp [SBlock.nparams]
  rw [hPl] at hMP
  obtain ⟨hσP, -⟩ := TelRaw.ent hMP
  have htl : (((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM)).length = ((b.types[d]!).indices.map (VExpr.instL L)).length := by simp [hidx]
  have H : ∀ k (h1 : k < ((b.types[d]!).indices.map (VExpr.instL L)).length) (h2 : k < (((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM)).length),
      K.env.HasType K.U K.Γ ((((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM))[k]'h2)
        ((((b.types[d]!).indices.map (VExpr.instL L))[k]'h1).subst (tσ σP ((((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM)).take k))) := by
    intro k h1 h2
    have hk : k < (iCtor b d q).idx.length := by simpa using h2
    have hk' : k < (b.types[d]!).indices.length := by simpa using h1
    have t1 := hF.idx_typed k hk
    have t2 := subst_defeq henv hΓ₀ hfit ((t1.instL hls).mono hv.le)
    have e1 : (((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM))[k]'h2 = ((iCtor b d q).idx[k]!.instL L).subst σM := by
      simp only [List.getElem_map]; rw [getElem!_pos _ k hk]
    rw [e1]
    have eqT : ((b.idxType d (iCtor b d q).fields.length (iCtor b d q).idx k).instL L).subst σM =
        ((((b.types[d]!).indices.map (VExpr.instL L))[k]'h1).subst (tσ σP ((((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM)).take k))) := by
      simp only [List.getElem_map]
      rw [← getElem!_pos _ k hk']
      unfold SBlock.idxType
      rw [spec_subst0, instL_subst_subst L _ (fun i => if i < k then (iCtor b d q).idx[k - 1 - i]! else
        .bvar ((iCtor b d q).fields.length + (i - k))) σM]
      refine subst_congr_closed ((hF.idx_closed hE hk').instL) fun i hi => ?_
      simp only [tσ_apply, List.length_take, Nat.min_def, if_pos (Nat.le_of_lt h2)]
      by_cases hik : i < k
      · rw [dif_pos hik, if_pos hik]
        simp only [List.getElem_reverse, List.getElem_take, List.length_take, List.getElem_map]
        rw [getElem!_pos _ (k - 1 - i) (by omega)]
        congr 3; omega
      · rw [dif_neg hik, if_neg hik]
        show (VExpr.bvar ((iCtor b d q).fields.length + (i - k))).subst σM = σP (i - k)
        rw [VExpr.subst_bvar, hσM, hσP, entσ_apply, entσ_apply, dif_pos (by omega),
          dif_pos (by simp; omega)]
        simp only [List.getElem_reverse, List.getElem_take, List.length_take, hMl]
        congr 2
        simp only [Nat.min_eq_left (Nat.le_add_right _ _)]
        congr 1
        omega
    rw [← eqT]; exact t2
  obtain ⟨esI, ρT, hI, hIa, hIx⟩ := telRaw_of_types (K := K) (O := O) _ (((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM)) σP ρP htl H
  have hT := TelRaw.append hMP hI
  rw [← List.map_append] at hT
  refine ⟨_, _, _, hT, ?_, by simp [hMl]⟩
  rw [List.map_append]
  refine forall₂_append_intro ?_ ?_
  · refine forall₂_of_get (by simp [hMl, Spec.vars]) fun i h h' => ?_
    have hi : i < b.nparams := by simp [hMl] at h; omega
    have hi2 : i < esM.length := by omega
    rw [List.getElem_take]
    have ev : ((Spec.vars (b.nparams + (iCtor b d q).fields.length) 0 b.nparams).map (VExpr.instL L))[i]'h' =
        Spec.var esM.length i := by
      simp [Spec.vars, Spec.var, hMl, VExpr.instL]
    rw [ev, hσM, var_entσ hi2]
    refine ⟨rfl, fun x hx => Down.self ?_⟩
    show ρM (esM.length - 1 - i) x
    rw [hρM, var_entρ hi2]; exact hx
  · refine forall₂_of_get (by have := congrArg List.length hIa; simpa [entArgs] using this) fun i h h' => ?_
    have hx := hIx _ (List.getElem_mem h)
    have ht : (esI[i]'h).2.1 = (((iCtor b d q).idx.map (VExpr.instL L)).map (VExpr.subst · σM))[i]'(by
        rw [← hIa]; simpa [entArgs] using h) := by
      simp only [← hIa, entArgs, List.getElem_map]
    refine ⟨by rw [ht]; simp, fun x hx' => by rw [hx] at hx'; cases hx'⟩

end TyTel

section TypeRow
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Member `d`'s type former at `ls` observes its head with its arguments at any entries of its telescope. -/
theorem typeRow_ind (hP : P.Mono) {b : SBlock} {d : Nat}
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hc : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    {E : VEnv} (hE : E.Ordered) (hv : Valid K (rowO K P) E)
    (htys : DefEqTy E b.uvars [] (b.types[d]!).type
      (Spec.forallTel (b.params ++ (b.types[d]!).indices) (.sort b.level)))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) ((b.params ++ (b.types[d]!).indices).map (VExpr.instL ls)) .id ρnil
      es σ' ρ') :
    rowO K P (b.types[d]!).name ls
      (lamN es (.ind (b.types[d]!).name (b.level.inst ls) (es.map fun e => (e.1, e.2.1)))) := by
  have hesl : es.length = b.nparams + (b.types[d]!).indices.length := by
    rw [TelRaw.length_eq htel]; simp [SBlock.nparams]
  rw [rowO_fix hP]
  refine ⟨⟨ls, hls, lvs_refl ls, ?_⟩, _, hc, ?_⟩
  · rw [hT]
    refine ⟨es.take b.nparams, es.drop b.nparams, _, by rw [List.take_append_drop],
      by simp [hesl], by simp [hesl], ⟨σ', ρ', by rw [List.take_append_drop]; exact htel⟩, .inl ?_⟩
    rw [List.take_append_drop]
  · obtain ⟨u, h⟩ := htys
    have h' := (h.instL hls).symm
    rw [spec_forallTel_eq, instL_forallTel] at h'
    refine real_lamN_closed henv hΓ₀ hE hv h' (.constDF hc hls hls hlen (lvs_refl ls)) htel ?_
    show ∃ l', _ ∧ _
    exact ⟨_, (obs_sort ..).2 ⟨_, rfl, lv_refl⟩, lv_refl⟩

end TypeRow

end Glued
end VEnv
end Lean4Lean
