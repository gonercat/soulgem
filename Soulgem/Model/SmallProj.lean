import Soulgem.Model.EtaProjCore
import Soulgem.Model.BlockEtaM
import Soulgem.Model.BlockUniq
import Soulgem.Model.BlockSize

/-! # Hidden projection constants of a small block: the model

On a block whose level is not always zero, the decoder
`dec` inverts the carrier's encoding at every valuation (section 1), so `Admits.smallProj`'s constants,
read as `dec`, satisfy their iota rules and, through `carrier_eta`, structure eta. Section 0 holds the member
telescope lemmas, which live here because `Model/Admits.lean` cannot import SpecK/ProjM.lean. -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

/-! ## 0. Member telescopes (moved from SpecK/ProjM.lean) -/

/-- The binders a member projection is read under: the parameters, member `j`'s indices, the major
(`MSite.tel`, by `rfl`). -/
def _root_.Soulgem.Spec.SBlock.memberTel (b : SBlock) (j : Nat) : List VExpr :=
  let n := b.nparams
  let Ij := b.types[j]!
  let m := Ij.indices.length
  b.params ++ (List.range m).map (fun a => b.place' (n + a) n (n + a) Ij.indices[a]!) ++
    [appN (.const Ij.name (ownLevels b.uvars)) (vars (n + m) 0 n ++ vars (n + m) n m)]

namespace BlockModel
open BlockSem
namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

/-- Member `k`'s `a`-th index, placed under `ps ++ mid`, is its index read at the parameters and the earlier
indices (the binder step of `interp_motiveJ`). -/
theorem idx_place_val {k : Nat} (hk : k < b.ntypes) {ls : List Nat} {ps zs ys : List V}
    (hps : Ext M ls b.params [] ps) {d : Nat} (hd : b.nparams + zs.length = d) {a : Nat}
    (ha' : a < (b.types[k]!).indices.length) (hya : ys.length = a) :
    interp (M₃ M b) ls (b.place' (b.nparams + a) d (d + a) (b.types[k]!).indices[a]!)
        (ys.reverse ++ (ps ++ zs).reverse) =
      interp M ls (b.types[k]!).indices[a]! (ys.reverse ++ ps.reverse) := by
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hcl := S.indices_closed hk ha'
  rw [show ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse by simp, SBlock.place',
    interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
      (fun L hL => by unfold SBlock.σ1; split <;> omega),
    pull_σ1 b hplen (by omega) a hya, List.reverse_append]
  have e : (b.types[k]!).indices[a]! = (b.types[k]!).indices[a] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']; rfl
  have hci := S.indices_consts hk _ (List.getElem_mem ha')
  have hcongr : ConstsIn (fun x => M₃ M b x = M x) (b.types[k]!).indices[a] :=
    (hci.and (S.free₀ hci)).mono fun x ⟨h1, h2⟩ => (hag x (Dom.mono S.le₁ h1)).trans h2
  rw [e, interp_congr hcongr]

/-- Member `k`'s type applied to the parameters and indices `ys` is the carrier at `ys` (the `hmaj` step of
`interp_motiveJ`). -/
theorem maj_val {k : Nat} (hk : k < b.ntypes) {ls : List Nat} (hl : ls.length = b.uvars) {ps zs ys : List V}
    (hps : Ext M ls b.params [] ps) (hys : Ext M ls (b.types[k]!).indices ps.reverse ys) {d : Nat}
    (hd : b.nparams + zs.length = d) :
    interp (M₃ M b) ls (appN (.const (b.types[k]!).name (ownLevels b.uvars))
        (vars (d + (b.types[k]!).indices.length) 0 b.nparams ++
          vars (d + (b.types[k]!).indices.length) d (b.types[k]!).indices.length))
        (ys.reverse ++ (ps ++ zs).reverse) =
      app (carrier M ls b ps.reverse k) (mkTower ys) := by
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hm : ys.length = (b.types[k]!).indices.length := Ext.length_eq M _ hys
  have hown := ownLevels_eval (b := b) hl
  have hrev : ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse := by simp
  rw [hrev, interp_appN, List.map_append,
    interp_vars _ _ (by simp [hplen, hm]; omega) (by omega),
    interp_vars _ _ (by simp [hplen, hm]; omega) (by simp)]
  simp only [interp, hown]
  rw [hag _ (S.type_dom hk)]
  unfold Setting.Mc
  have e : (b.types[k]!).name = (b.types[k]'hk).name := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [e, M₁_type S.nodup hk]
  have e1 : ((ps ++ zs ++ ys).drop 0).take b.nparams = ps := by simp [hplen]
  have e2 : ((ps ++ zs ++ ys).drop d).take (b.types[k]!).indices.length = ys := by
    rw [← hm, show d = (ps ++ zs).length by simp [hplen]; omega, List.drop_left, List.take_length]
  rw [e1, e2, apps_former hps hys]

/-- A value of member `j`'s telescope in the block's model, member `j` having the one constructor `c`: parameters
that fit, and a major that is the encoding of fields that fit, at indices read off those fields (the first half of
`body_val_mem`; no `large`). -/
theorem major_inv {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) {L : List Nat} (hL : L.length = b.uvars)
    {ps ivv : List V} {x : V} (hpl : ps.length = b.nparams) (hiv : ivv.length = (b.types[j]!).indices.length)
    (hws : Ext (M₃ M b) L (b.memberTel j) [] (ps ++ ivv ++ [x])) :
    Ext M L b.params [] ps ∧ ∃ fs, FFit M L (carrier M L b ps.reverse) c.fields ps.reverse fs ∧
      x = enc L b 0 fs ∧ ivv = c.idx.map (interp M L · (fs.reverse ++ ps.reverse)) := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  unfold SBlock.memberTel at hws
  have hsp := BlockModel.Ext.split (As := b.params ++ (List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!))
    (Bs := [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars (b.nparams + (b.types[j]!).indices.length) 0 b.nparams ++
        vars (b.nparams + (b.types[j]!).indices.length) b.nparams (b.types[j]!).indices.length)]) hws
  have hn : (b.params ++ (List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!)).length =
      (ps ++ ivv).length := by simp [hpl, hiv, SBlock.nparams]
  rw [hn, List.take_left, List.drop_left] at hsp
  obtain ⟨hA, hX⟩ := hsp
  have hsp2 := BlockModel.Ext.split (As := b.params) (Bs := (List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!)) hA
  have hpn : b.params.length = ps.length := by simp [hpl, SBlock.nparams]
  rw [hpn, List.take_left' rfl, List.drop_left' rfl] at hsp2
  obtain ⟨hP, hI⟩ := hsp2
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hps : Ext M L b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mpr hP
  have hidx : Ext M L (b.types[j]!).indices ps.reverse ivv := by
    simp only [List.append_nil] at hI
    refine (ext_transfer (M₁ := M₃ M b) (M₂ := M) (ls₁ := L) (ls₂ := L)
      (ρ₁ := ps.reverse) (ρ₂ := ps.reverse) (by simp) (fun a ha ha' ys hys => ?_)).mp hI
    have hya : ys.length = a := by
      rw [Ext.length_eq M _ hys, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt ha')
    simp only [List.getElem_map, List.getElem_range]
    have := S.idx_place_val h2 h3 hj hps (zs := []) (d := b.nparams) (ys := ys) (by simp)
      (a := a) ha' hya
    have e : (b.types[j]!).indices[a]! = (b.types[j]!).indices[a] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']; rfl
    rw [← e]
    simpa using this
  have hmaj := S.maj_val h2 h3 hj hL hps hidx (zs := []) (d := b.nparams) (by simp)
  have hxS : x ∈ˢ app (carrier M L b ps.reverse j) (mkTower ivv) := by
    cases hX with
    | cons hx _ =>
      rw [show (ps ++ ivv).reverse ++ [] = ivv.reverse ++ (ps ++ []).reverse by simp, hmaj] at hx
      exact hx
  have hi0 : mkTower ivv ∈ˢ Is M L b ps.reverse j := mkTower_mem_extSet M _ hidx
  obtain ⟨q, c', fs, hq, hfit, hci, hxe⟩ := S.mem_carrier_inv hL hps hj hi0 hxS
  have hq0 : q = 0 ∧ c' = c := by
    rw [hcs] at hq
    cases q with
    | zero => simp at hq; exact ⟨rfl, hq.symm⟩
    | succ q => simp at hq
  obtain ⟨rfl, hc2⟩ := hq0
  rw [hc2] at hfit hci
  have hlen := Ext.length_eq M _ (S.ctor_result hL hcq hps hfit)
  exact ⟨hps, fs, hfit, hxe, mkTower_inj_of_length hci.symm (by rw [hlen]; exact hiv)⟩

/-- The converse of `major_inv`: fitting parameters and fields give a value of member `j`'s telescope, the
constructor's encoding at the indices its fields give. -/
theorem major_mk {j q : Nat} {c : SCtor} (hcq : (ctorsOf b j)[q]? = some c) {L : List Nat}
    (hL : L.length = b.uvars) {ps fs : List V} (hps : Ext M L b.params [] ps)
    (hfit : FFit M L (carrier M L b ps.reverse) c.fields ps.reverse fs) :
    Ext (M₃ M b) L (b.memberTel j) []
      (ps ++ c.idx.map (interp M L · (fs.reverse ++ ps.reverse)) ++ [enc L b q fs]) := by
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hiv := S.ctor_result hL hcq hps hfit
  have henc := enc_mem S.hK (S.hSmall hL hps) (S.hBound hL hps) hj hcq hfit (mkTower_mem_extSet M L hiv)
  have hmaj := S.maj_val h2 h3 hj hL hps hiv (zs := []) (d := b.nparams) (by simp)
  have hI : Ext (M₃ M b) L ((List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!))
      ps.reverse (c.idx.map (interp M L · (fs.reverse ++ ps.reverse))) := by
    refine (ext_transfer (M₁ := M₃ M b) (M₂ := M) (ls₁ := L) (ls₂ := L)
      (ρ₁ := ps.reverse) (ρ₂ := ps.reverse) (by simp) (fun a ha ha' ys hys => ?_)).mpr hiv
    have hya : ys.length = a := by
      rw [Ext.length_eq M _ hys, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt ha')
    simp only [List.getElem_map, List.getElem_range]
    have := S.idx_place_val h2 h3 hj hps (zs := []) (d := b.nparams) (ys := ys) (by simp)
      (a := a) ha' hya
    have e : (b.types[j]!).indices[a]! = (b.types[j]!).indices[a] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']; rfl
    rw [← e]
    simpa using this
  unfold SBlock.memberTel
  refine Ext.append (Ext.append (S.ext_params₃ h2 h3 hps) (by simpa using hI)) (.cons ?_ .nil)
  rw [show ((ps ++ c.idx.map (interp M L · (fs.reverse ++ ps.reverse))).reverse ++ []) =
    (c.idx.map (interp M L · (fs.reverse ++ ps.reverse))).reverse ++ (ps ++ []).reverse by simp, hmaj]
  exact henc

end Setting
end BlockModel

namespace SpecK
open BlockSem BlockModel

/-- The member telescope names only constants of the block's `env₁` (its types and what precedes them). -/
theorem memberTel_consts {M : CInterp V} {env env₁ : VEnv} {b : SBlock}
    (S : Setting M env env₁ b) {P : Name → Prop} (hle1 : ∀ x, Dom env₁ x → P x) {j : Nat} (hj : j < b.ntypes) :
    ∀ A ∈ b.memberTel j, ConstsIn P A := by
  have hle : ∀ x, Dom env x → P x := fun x hx => hle1 x (Dom.mono S.le₁ hx)
  intro A hA
  unfold SBlock.memberTel at hA
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hA
  rcases hA with (hA | ⟨a, ha, rfl⟩) | rfl
  · exact (S.params_consts' A hA).mono hle
  · simp only [SBlock.place']
    exact (Scoped.place (σ := b.σ1 b.nparams) (d := b.nparams + a)
      (S.index_scoped (P := P) hle1 hj ha) (fun L hL => by unfold SBlock.σ1; split <;> omega)).2
  · exact (Scoped.appN (Scoped.const (hle1 _ (S.type_dom hj))) (k := b.nparams + (b.types[j]!).indices.length)
      fun a ha => (List.mem_append.mp ha).elim (Scoped.vars (by omega) a) (Scoped.vars (by omega) a)).2

/-- `etaFields_scoped` over any `P` holding on `env₁`: the field telescope names no constructor or recursor. -/
theorem etaFields_scopedP {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {P : Name → Prop} (hP : ∀ x, Dom env₁ x → P x) {j : Nat} (hj : j < b.ntypes) {c : SCtor}
    (hc' : c ∈ (b.types[j]!).ctors) {d : Nat} (hd : b.nparams ≤ d) :
    ∀ i (h : i < (b.etaFields c d).length), Scoped P (d + i) (b.etaFields c d)[i] := by
  intro i hi
  have hi' : i < c.fields.length := by simpa [SBlock.etaFields] using hi
  simp only [SBlock.etaFields, List.getElem_map, List.getElem_range, SBlock.place']
  have := Scoped.place (σ := b.σ1 d) (d := d + i) (S.field_scoped (P := P) hP hj hc' hi')
    (fun L hL => by unfold SBlock.σ1; split <;> omega)
  exact ⟨closedN_consumeAnn _ this.1, constsIn_consumeAnn _ this.2⟩

/-- `telS_scoped` over any `P` holding on `env₁`. -/
theorem telS_scopedP {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {P : Name → Prop} (hP : ∀ x, Dom env₁ x → P x) {j : Nat} (hj : j < b.ntypes) :
    ∀ i (h : i < (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars b.nparams 0 b.nparams)]).length), Scoped P (0 + i)
      (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
        (vars b.nparams 0 b.nparams)])[i] := by
  intro i hi
  have hpl : b.params.length = b.nparams := rfl
  by_cases hin : i < b.nparams
  · rw [List.getElem_append_left (by omega)]
    have := S.params_scoped (P := P) hP hin
    have e : b.params[i]! = b.params[i] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [e] at this; rw [Nat.zero_add]; exact this
  · have hi' : i = b.nparams := by simp at hi; omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simp only [hpl, Nat.sub_self, List.getElem_cons_zero, Nat.zero_add]
    exact Scoped.appN (Scoped.const (hP _ (S.type_dom hj))) (Scoped.vars (by omega))

end SpecK

end Soulgem

namespace Soulgem.SmallProj
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel Nested
open BlockModel.Setting (fctx Mc ctorVal)

universe u
variable {V : Type u} [SetTheory V]

/-! ## 1. The decoder (proved) -/

/-- Field `a` of a carrier element: `pt` at a valuation where the block's level is zero (every field is then a
proof), else component `a` of the tower under the constructor tag (`enc`, `inj`). No choice. -/
noncomputable def dec (ls : List Nat) (b : SBlock) (a : Nat) (x : V) : V :=
  if lev ls b = 0 then pt else projS a (ssnd x)

theorem dec_enc_pos {ls : List Nat} {b : SBlock} {q a : Nat} {fs : List V} (h0 : lev ls b ≠ 0)
    (ha : a < fs.length) : dec ls b a (enc ls b q fs) = fs[a] := by
  unfold dec enc
  rw [ite_eq_right h0, ite_eq_right h0]
  unfold inj
  rw [ssnd_spair]
  exact projS_mkTower a fs ha

namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S

/-- At a valuation where the level is zero, every field of a constructor of a block whose level is not always
zero is `pt`: WF bounds the field's sort by the level (`CtorOK.fields`, the kernel's field-universe check). -/
theorem field_pt {ls : List Nat} (hl : ls.length = b.uvars) {ps : List V}
    (hps : Ext M ls b.params [] ps) (h0 : lev ls b = 0) (hnz : b.level.isAlwaysZero = false)
    {m : Nat} (hm : m < b.ntypes) {c : SCtor} (hc : c ∈ (b.types[m]!).ctors) {fs : List V}
    (hfit : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs) (a : Nat)
    (ha : a < fs.length) : fs[a] = pt := by
  have hfl := hfit.length_eq
  have haf : a < c.fields.length := by rw [← hfl]; exact ha
  have hpre : FFit M ls (carrier M ls b ps.reverse) (c.fields.take a) ps.reverse (fs.take a) := by
    have e1 : c.fields = c.fields.take a ++ c.fields.drop a := (List.take_append_drop a _).symm
    have e2 : fs = fs.take a ++ fs.drop a := (List.take_append_drop a _).symm
    rw [e1, e2] at hfit
    exact ((FFit.append (by simp; omega)).mp hfit).1
  have hdom := S.fdom_mem hl hps carrier_mem hm hc haf (by simp; omega) hpre
  have hle : (c.fields[a]!).sort.eval ls = 0 := by
    have hb := ((S.ctorOK m hm c hc).fields a haf).2.2.1
    rcases hb with hz | hLE
    · rw [hnz] at hz; exact absurd hz Bool.false_ne_true
    · have := hLE ls
      have h0' : b.level.eval ls = 0 := h0
      omega
  rw [hle, BlockModel.Setting.getElem!_fields haf] at hdom
  exact mem_univ_zero hdom (hfit.get a haf ha)

/-- Iota, pointwise: `dec` reads field `a` back from a constructor's encoding. -/
theorem dec_enc {ls : List Nat} (hl : ls.length = b.uvars) {ps : List V}
    (hps : Ext M ls b.params [] ps) (hnz : b.level.isAlwaysZero = false)
    {m : Nat} (hm : m < b.ntypes) {c : SCtor} (hc : c ∈ (b.types[m]!).ctors) {q : Nat} {fs : List V}
    (hfit : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs) (a : Nat)
    (ha : a < fs.length) : dec ls b a (enc ls b q fs) = fs[a] := by
  by_cases h0 : lev ls b = 0
  · unfold dec; rw [ite_eq_left h0]; exact (field_pt S hl hps h0 hnz hm hc hfit a ha).symm
  · exact dec_enc_pos h0 ha

/-- Eta, pointwise: every element of member `m`'s carrier is the encoding of its decoded fields. Any member of any
plain block (mutual, recursive, indexed): no `large`, no one-constructor premise. -/
theorem carrier_eta {ls : List Nat} (hl : ls.length = b.uvars) {ps : List V}
    (hps : Ext M ls b.params [] ps) (hnz : b.level.isAlwaysZero = false) {m : Nat}
    (hm : m < b.ntypes) {i x : V} (hi : i ∈ˢ Is M ls b ps.reverse m)
    (hx : x ∈ˢ app (carrier M ls b ps.reverse m) i) :
    ∃ q c fs, (ctorsOf b m)[q]? = some c ∧
      FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs ∧
      cidx M ls ps.reverse c fs = i ∧
      x = enc ls b q ((List.range c.fields.length).map fun a => dec ls b a x) := by
  obtain ⟨q, c, fs, hcq, hfit, hidx, rfl⟩ := S.mem_carrier_inv hl hps hm hi hx
  have hc : c ∈ (b.types[m]!).ctors := List.mem_of_getElem? hcq
  have hfl := hfit.length_eq
  refine ⟨q, c, fs, hcq, hfit, hidx, ?_⟩
  congr 1
  apply List.ext_getElem (by simp [hfl])
  intro a h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (dec_enc S hl hps hnz hm hc hfit a h1).symm

end Setting

/-! ## 2. Obligation T: each hidden projection lies in its type -/

theorem spec_forallTel_eq : ∀ (As : List VExpr) (R : VExpr), Spec.forallTel As R = Soulgem.forallTel As R
  | [], _ => rfl
  | A :: As, R => by simp only [Spec.forallTel, Soulgem.forallTel, spec_forallTel_eq As R]

theorem projTelM_eq_memberTel (b : SBlock) (j : Nat) : b.projTelM j = b.memberTel j := rfl

/-- A value of member `j`'s telescope is parameters, indices and a major. -/
theorem ext_memberTel_split {M : CInterp V} {ls : List Nat} {b : SBlock} {j : Nat} {xs : List V}
    (h : Ext M ls (b.memberTel j) [] xs) :
    ∃ ps ivv x, xs = ps ++ ivv ++ [x] ∧ ps.length = b.nparams ∧
      ivv.length = (b.types[j]!).indices.length := by
  have hlen := Ext.length_eq M ls h
  have hml : (b.memberTel j).length = b.nparams + (b.types[j]!).indices.length + 1 := by
    simp [SBlock.memberTel, SBlock.nparams]; omega
  rw [hml] at hlen
  rcases List.eq_nil_or_concat xs with rfl | ⟨l, x, rfl⟩
  · simp at hlen
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hlen ⊢
    exact ⟨l.take b.nparams, l.drop b.nparams, x, by simp, by simp only [List.length_take]; omega,
      by simp only [List.length_drop]; omega⟩

/-- A hidden projection applied to the parameters, indices and major of its telescope. -/
theorem interp_projAppM {M : CInterp V} {ls : List Nat} {b : SBlock} (hl : ls.length = b.uvars)
    (nm : Nat → Name) {m k : Nat} {ps ivv : List V} {x : V} (hpl : ps.length = b.nparams)
    (hiv : ivv.length = m) :
    interp M ls (b.projAppM nm m (b.nparams + m + 1) (b.nparams + m) k) (x :: (ps ++ ivv).reverse) =
      (ps ++ ivv ++ [x]).foldl app (M (nm k) ls) := by
  have hxs : x :: (ps ++ ivv).reverse = (ps ++ ivv ++ [x]).reverse := by simp
  have hd : (ps ++ ivv ++ [x]).length = b.nparams + m + 1 := by simp [hpl, hiv]; omega
  rw [hxs, SBlock.projAppM, interp_appN, List.map_append, List.map_append,
    interp_vars M ls hd (by omega), interp_vars M ls hd (by omega), List.map_singleton,
    interp_var M ls hd (by omega)]
  simp only [interp, ownLevels_eval hl]
  have e1 : ((ps ++ ivv ++ [x]).drop 0).take b.nparams = ps := by simp [hpl]
  have e2 : ((ps ++ ivv ++ [x]).drop b.nparams).take m = ivv := by
    rw [List.append_assoc, ← hpl, List.drop_left, List.take_left' hiv]
  have e3 : (ps ++ ivv ++ [x]).getD (b.nparams + m) pt = x := by
    rw [show b.nparams + m = (ps ++ ivv).length by simp [hpl, hiv]]
    simp [List.getD_eq_getElem?_getD]
  rw [e1, e2, e3]

/-- Field `i`'s type over a major, earlier fields read through the projections, is the field's type at the
values `ys` those projections take. -/
theorem interp_fieldTyPM {M : CInterp V} {ls : List Nat} {b : SBlock} {c : SCtor} {nm : Nat → Name}
    {m i : Nat} {ps ivv ys : List V} {x : V} (hl : ls.length = b.uvars) (hpl : ps.length = b.nparams)
    (hiv : ivv.length = m) (hys : i ≤ ys.length)
    (hcl : (c.fields[i]!).ty.ClosedN (b.nparams + i))
    (hval : ∀ k < i, (ps ++ ivv ++ [x]).foldl app (M (nm k) ls) = ys.getD k pt) :
    interp M ls (b.fieldTyPM nm m c (b.nparams + m + 1) (b.nparams + m) i) (x :: (ps ++ ivv).reverse) =
      interp M ls (c.fields[i]!).ty ((ys.take i).reverse ++ ps.reverse) := by
  unfold SBlock.fieldTyPM
  split
  · next hnd =>
    have := interp_place_nodep (M' := M) (ls' := ls) (b := b) (c := c) (i := i)
      (by simpa using hnd) hcl hpl (zs := ivv) (d := b.nparams + m) (by omega) x (ys.take i)
      (by simp; omega)
    simpa using this
  · have := interp_subst M ls (fun k => if k < i then
        b.projAppM nm m (b.nparams + m + 1) (b.nparams + m) (i - 1 - k)
        else var (b.nparams + m + 1) (b.nparams - 1 - (k - i)))
      (c.fields[i]!).ty 0 (b.nparams + i) [] (x :: (ps ++ ivv).reverse)
      ((ys.take i).reverse ++ ps.reverse) (by simpa using hcl) rfl ?_
    · simpa using this
    intro k hk
    split
    · next hki =>
      rw [interp_projAppM hl nm hpl hiv, hval _ (by omega), getD_append_lt (by simp; omega),
        getD_reverse (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left hys, List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [if_pos (by omega)]
    · next hki =>
      have hd : (ps ++ ivv ++ [x]).length = b.nparams + m + 1 := by simp [hpl, hiv]; omega
      rw [show x :: (ps ++ ivv).reverse = (ps ++ ivv ++ [x]).reverse by simp,
        interp_var M ls hd (by omega), getD_append_right' (by simp; omega),
        getD_reverse (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left hys, List.length_reverse, hpl]
      simp only [List.getD_eq_getElem?_getD, List.append_assoc]
      rw [List.getElem?_append_left (by omega)]

/-- Projection `i` of member `j`, read as the decoder at the major (the telescope's last value). -/
noncomputable def piVal (M : CInterp V) (ls : List Nat) (b : SBlock) (j i : Nat) : V :=
  Soulgem.lamTel M ls (b.memberTel j) (fun ρ => dec ls b i (ρ.headD pt)) []

namespace Setting
variable {MJ : CInterp V} {envJ envJ₁ e₂ e₃ : VEnv} {b : SBlock} (S : Setting MJ envJ envJ₁ b)
  (h2 : addFold envJ₁ (ctorConsts b) = some e₂) (h3 : addFold e₂ (recConsts b) = some e₃)
include S h2 h3

/-- Obligation T. In a model `M` that reads the block's constants as its own model does (`hall`, from
`CanonR.agreeAll`) and each hidden projection as `piVal`, projection `i` lies in its type: the major is a
constructor's encoding (`major_inv`), `dec` reads its fields back (`dec_enc`), and the fields fit their types
(`ffit_extAt`). -/
theorem piVal_mem {M : CInterp V} (hall : ∀ c, Dom e₂ c → M c = M₃ MJ b c)
    (hnz : b.level.isAlwaysZero = false) {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c])
    {nm : Nat → Name} (hpi : ∀ k < c.fields.length, ∀ ls, M (nm k) ls = piVal M ls b j k)
    {ls : List Nat} (hl : ls.length = b.uvars) {i : Nat} (hi : i < c.fields.length) :
    piVal M ls b j i ∈ˢ interp M ls (b.projTyPM nm j c i) [] := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  unfold SBlock.projTyPM piVal
  dsimp only
  rw [projTelM_eq_memberTel, Nat.add_sub_cancel, spec_forallTel_eq]
  refine Soulgem.lamTel_mem (M := M) (ls := ls) ?_
  intro xs hxs
  obtain ⟨ps, ivv, x, rfl, hpl, hiv⟩ := ext_memberTel_split hxs
  have hws3 := (Ext.congrM hall (SpecK.memberTel_consts S hle1 hj)).mp hxs
  obtain ⟨hps, fs, hfit, hxe, -⟩ := S.major_inv h2 h3 hcs hl hpl hiv hws3
  have hfl : fs.length = c.fields.length := FFit.length_eq (M := MJ) (ls := ls) hfit
  have hdec : ∀ k < c.fields.length, dec ls b k x = fs.getD k pt := fun k hk => by
    rw [hxe, dec_enc S hl hps hnz hj hc' hfit k (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < fs.length by omega)]
  have hx : ((ps ++ ivv ++ [x]).reverse ++ []).headD pt = x := by simp
  have e : (ps ++ ivv ++ [x]).reverse ++ [] = x :: (ps ++ ivv).reverse := by simp
  rw [hx, hdec i hi, e, interp_fieldTyPM hl hpl hiv (ys := fs) (by omega)
    (S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hj hc' hi).1 (fun k hk => ?_)]
  · have hE := S.ffit_extAt h2 h3 hj hc' hl hps hfit
    have hg := hE.get i (by simpa using hi) (by omega)
    simp only [List.getElem_map] at hg
    have hct : ConstsIn (Dom e₂) (c.fields[i]!).ty := (S.field_scoped (P := Dom e₂) hle1 hj hc' hi).2
    rw [interp_congr (hct.mono hall)]
    have hfi : c.fields[i]! = c.fields[i] := by simp [hi]
    rw [hfi]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < fs.length by omega)] using hg
  · rw [hpi k (by omega), piVal, apps_lamTel hxs]
    simpa using hdec k (by omega)

/-! ## 3. Obligation I: the projection-iota rule -/

/-- The rule names the block's constants and projection `i`, and is closed. -/
theorem projIotaPM_scoped {P : Name → Prop} (hP : ∀ x, Dom e₂ x → P x) {j : Nat} {c : SCtor}
    (hcs : ctorsOf b j = [c]) {nm : Nat → Name} {i : Nat} (hi : i < c.fields.length) (hnm : P (nm i)) :
    Scoped P 0 (b.projIotaPM nm c i).lhs ∧ Scoped P 0 (b.projIotaPM nm c i).rhs ∧
      Scoped P 0 (b.projIotaPM nm c i).type := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle1 : ∀ x, Dom envJ₁ x → P x := fun x hx =>
    hP x (Dom.mono (addFold_spec h2).2.2.1 hx)
  have hpl : b.params.length = b.nparams := rfl
  have hel : (b.etaFields c b.nparams).length = c.fields.length := by simp [SBlock.etaFields]
  have hE : ∀ a (h : a < (b.etaFields c b.nparams).length),
      Scoped P (b.nparams + a) (b.etaFields c b.nparams)[a] := fun a h => by
    exact SpecK.etaFields_scopedP S hle1 hj hc' (Nat.le_refl _) a h
  have hD : ∀ a (h : a < (b.params ++ b.etaFields c b.nparams).length),
      Scoped P (0 + a) (b.params ++ b.etaFields c b.nparams)[a] :=
    Scoped.tel_append (fun a h => by
      have := S.params_scoped hle1 (show a < b.nparams from h)
      rw [Nat.zero_add]
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h] using this)
      (fun a h => by rw [Nat.zero_add, hpl]; exact hE a h)
  have hDl : (b.params ++ b.etaFields c b.nparams).length = b.nparams + c.fields.length := by
    simp only [List.length_append, hel]; rfl
  have hC : P c.name := hP _ (BlockModel.Setting.ctor_dom h2 (mem_ctors_name hcq))
  simp only [SBlock.projIotaPM]
  refine ⟨Scoped.lamTel hD ?_, Scoped.lamTel hD ?_, Scoped.forallTel hD ?_⟩ <;> rw [hDl, Nat.zero_add]
  · refine Scoped.appN (Scoped.const hnm) fun a ha => ?_
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with (ha | ⟨t, ht, rfl⟩) | rfl
    · exact Scoped.vars (by omega) a ha
    · obtain ⟨-, hidx⟩ := S.ctor_idx hj hc'
      obtain ⟨htc, htd, -⟩ := hidx t ht
      exact Scoped.place (σ := b.σ1 b.nparams) ⟨htc, htd.mono hle1⟩
        (fun L hL => by unfold SBlock.σ1; split <;> omega)
    · exact Scoped.appN (Scoped.const hC) fun a ha => (List.mem_append.mp ha).elim
        (Scoped.vars (by omega) a) (Scoped.vars (by omega) a)
  · exact Scoped.var (by omega)
  · have hi' : i < (b.etaFields c b.nparams).length := by rw [hel]; exact hi
    have h := hE i hi'
    have e : (b.etaFields c b.nparams)[i]! = (b.etaFields c b.nparams)[i] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    rw [e]
    refine ⟨?_, constsIn_liftN.mpr h.2⟩
    have := h.1.liftN (n := c.fields.length - i) (j := 0)
    rwa [show b.nparams + i + (c.fields.length - i) = b.nparams + c.fields.length by omega] at this

/-- The constructor applied to fitting parameters and fields is their encoding, in a model that reads the block's
constants as the block's own model does. -/
theorem interp_mk {M : CInterp V} (hall : ∀ c, Dom e₂ c → M c = M₃ MJ b c) {j : Nat} {c : SCtor}
    (hcs : ctorsOf b j = [c]) {ls : List Nat} (hl : ls.length = b.uvars) {ps fs : List V}
    (hplen : ps.length = b.nparams) (hfl : fs.length = c.fields.length)
    (hps : Ext MJ ls b.params [] ps) (hfE : Ext (M₃ MJ b) ls (c.fields.map (·.ty)) ps.reverse fs) :
    interp M ls (appN (.const c.name (ownLevels b.uvars))
      (vars (b.nparams + c.fields.length) 0 b.nparams ++
        vars (b.nparams + c.fields.length) b.nparams c.fields.length)) (ps ++ fs).reverse =
      enc ls b 0 fs := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hag := BlockModel.Setting.hag₃₁ (M := MJ) h2 h3
  have hW : (ps ++ fs).length = b.nparams + c.fields.length := by simp [hplen, hfl]
  have hpsc : Ext (Mc MJ b) ls b.params [] ps :=
    (Ext.congrM (M := MJ) (M' := Mc MJ b) (fun _ h => h) fun A hA =>
      (S.free₀ (S.params_consts' A hA)).mono fun _ h => h.symm).mp hps
  have hfsc : Ext (Mc MJ b) ls (c.fields.map (·.ty)) ps.reverse fs := by
    refine (Ext.congrM (M := M₃ MJ b) (M' := Mc MJ b) (fun x hx => hag x hx) fun A hA => ?_).mp hfE
    exact S.fctx_consts hj hc' c.fields.length (Nat.le_refl _) A
      (by simp only [fctx, List.take_length, List.mem_reverse, List.mem_append]; exact .inr hA)
  rw [interp_appN, List.map_append, interp_vars _ _ hW (by omega), interp_vars _ _ hW (by omega)]
  have e1 : ((ps ++ fs).drop 0).take b.nparams = ps := by simp [hplen]
  have e2 : ((ps ++ fs).drop b.nparams).take c.fields.length = fs := by
    rw [← hplen, List.drop_left, List.take_of_length_le (by omega)]
  rw [e1, e2]
  simp only [interp, ownLevels_eval hl]
  rw [hall _ (BlockModel.Setting.ctor_dom h2 (mem_ctors_name hcq)),
    BlockModel.Setting.hctor₃ h2 h3 j hj 0 c hcq]
  show (ps ++ fs).foldl app (ctorVal b (Mc MJ b) ls 0 c) = enc ls b 0 fs
  unfold ctorVal
  rw [List.foldl_append, apps_lamTel hpsc]
  simp only [List.append_nil]
  rw [apps_lamTel hfsc]
  have htk : (fs.reverse ++ ps.reverse).take c.fields.length = fs.reverse :=
    (List.take_append_of_le_length (by simp [hfl])).trans (List.take_of_length_le (by simp [hfl]))
  rw [htk, List.reverse_reverse]

/-- Obligation I. In a model as `piVal_mem`'s, projection `i` of the constructor applied to fields that fit is
field `i`: the application is the encoding at its indices (`major_mk`), and `dec` reads the field back. -/
theorem piIota_law {M : CInterp V} (hall : ∀ c, Dom e₂ c → M c = M₃ MJ b c)
    (hnz : b.level.isAlwaysZero = false) {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c])
    {nm : Nat → Name} (hpi : ∀ k < c.fields.length, ∀ ls, M (nm k) ls = piVal M ls b j k)
    {ls : List Nat} (hl : ls.length = b.uvars) {i : Nat} (hi : i < c.fields.length) (ρ : List V) :
    interp M ls (b.projIotaPM nm c i).lhs ρ = interp M ls (b.projIotaPM nm c i).rhs ρ ∧
      interp M ls (b.projIotaPM nm c i).lhs ρ ∈ˢ interp M ls (b.projIotaPM nm c i).type ρ := by
  obtain ⟨hlS, hrS, htS⟩ := projIotaPM_scoped S h2 h3 (P := fun _ => True) (fun _ _ => trivial) hcs hi trivial
  rw [interp_closed _ _ hlS.1 ρ, interp_closed _ _ hrS.1 ρ, interp_closed _ _ htS.1 ρ]
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  have hag := BlockModel.Setting.hag₃₁ (M := MJ) h2 h3
  have key : ∀ ws, Ext M ls (b.params ++ b.etaFields c b.nparams) [] ws →
      ∃ ps fs, ws = ps ++ fs ∧ ps.length = b.nparams ∧ fs.length = c.fields.length ∧
        interp M ls (appN (.const (nm i) (ownLevels b.uvars))
          (vars (b.nparams + c.fields.length) 0 b.nparams ++
            c.idx.map (fun t => b.place' (b.nparams + c.fields.length) b.nparams
              (b.nparams + c.fields.length) t) ++
            [appN (.const c.name (ownLevels b.uvars))
              (vars (b.nparams + c.fields.length) 0 b.nparams ++
                vars (b.nparams + c.fields.length) b.nparams c.fields.length)])) ws.reverse =
          fs.getD i pt ∧
        fs.getD i pt ∈ˢ interp M ls (b.etaFields c b.nparams)[i]! ((fs.take i).reverse ++ ps.reverse) := by
    intro ws hws
    obtain ⟨ps, fs, rfl, hP, hF⟩ := Ext.append_inv hws
    have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hP]; rfl
    have hP3 : Ext (M₃ MJ b) ls b.params [] ps := (Ext.congrM hall fun A hA =>
      (S.params_consts' A hA).mono fun x h => hle1 x (Dom.mono S.le₁ h)).mp hP
    have hps : Ext MJ ls b.params [] ps :=
      (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier MJ ls b ρp)
        (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
          fun x ⟨e1, e2⟩ => e1.symm.trans (hag x e2).symm).mpr hP3
    have hEc : ∀ A ∈ b.etaFields c b.nparams, ConstsIn (Dom e₂) A := fun A hA => by
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hA
      exact (SpecK.etaFields_scopedP S (fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx) hj hc' (Nat.le_refl _) a ha).2
    have hF3 := (Ext.congrM hall hEc).mp hF
    have hfE : Ext (M₃ MJ b) ls (c.fields.map (·.ty)) ps.reverse fs :=
      (S.ext_etaFields h2 h3 hj hc' hl hps (mid := []) (d := b.nparams) (by simp [hplen]) fs).mp
        (by simpa using hF3)
    have hfl : fs.length = c.fields.length := by rw [Ext.length_eq _ _ hfE]; simp
    have hpS : Sat (M₃ MJ b) ls b.params.reverse ps.reverse := by
      simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hP3
    have hsat3 : Sat (M₃ MJ b) ls (fctx b c c.fields.length) (fs.reverse ++ ps.reverse) := by
      have := Sat.of_ext hpS hfE; simpa [fctx] using this
    have hsatc := (Sat.congrM' (M' := Mc MJ b) (fun x hx => hag x hx)
      (S.fctx_consts hj hc' c.fields.length (Nat.le_refl _))).mp hsat3
    have hfit : FFit MJ ls (carrier MJ ls b ps.reverse) c.fields ps.reverse fs := by
      have := (S.ffit_iff_sat (carrier_tupleFn MJ b) hl hj hc' hps c.fields.length (Nat.le_refl _) fs
        hfl).mpr hsatc
      simpa using this
    refine ⟨ps, fs, rfl, hplen, hfl, ?_, ?_⟩
    · -- the indices
      obtain ⟨-, hidx⟩ := S.ctor_idx hj hc'
      have hW : (ps ++ fs).length = b.nparams + c.fields.length := by simp [hplen, hfl]
      have hidxv : (c.idx.map fun t => b.place' (b.nparams + c.fields.length) b.nparams
          (b.nparams + c.fields.length) t).map (interp M ls · (ps ++ fs).reverse) =
          c.idx.map (interp MJ ls · (fs.reverse ++ ps.reverse)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro t ht
        obtain ⟨htc, htd, htm⟩ := hidx t ht
        simp only [Function.comp, SBlock.place']
        rw [interp_place M ls _ _ _ t _ htc hW (fun L hL => by unfold SBlock.σ1; split <;> omega),
          show ps ++ fs = ps ++ [] ++ fs by simp, pull_σ1 b hplen (by simp [hplen]) c.fields.length hfl,
          List.reverse_append]
        exact interp_congr (S.free' (M' := M) (fun x hx => (hall x (hle1 x hx)).trans (hag x hx)) htd htm) _
      have hmk := interp_mk S h2 h3 hall hcs hl hplen hfl hps hfE
      -- the projection
      have hmT := S.major_mk h2 h3 hcq hl hps hfit
      have hmT' := (Ext.congrM hall (SpecK.memberTel_consts S hle1 hj)).mpr hmT
      rw [interp_appN, List.map_append, List.map_append, interp_vars _ _ hW (by omega), hidxv,
        List.map_singleton, hmk]
      simp only [interp, ownLevels_eval hl]
      have e1 : ((ps ++ fs).drop 0).take b.nparams = ps := by simp [hplen]
      rw [e1, hpi i hi, piVal, apps_lamTel hmT']
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.append_nil,
        List.headD_cons]
      rw [dec_enc S hl hps hnz hj hc' hfit i (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < fs.length by omega)]
    · have hg := (S.ext_etaFields h2 h3 hj hc' hl hps (mid := []) (d := b.nparams) (by simp [hplen]) fs).mpr
        hfE
      have hi' : i < (b.etaFields c b.nparams).length := by simp [SBlock.etaFields]; exact hi
      have hgi := (Ext.congrM hall hEc).mpr hg |>.get i hi' (by omega)
      have e : (b.etaFields c b.nparams)[i]! = (b.etaFields c b.nparams)[i] := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
      rw [e]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < fs.length by omega)] using hgi
  simp only [SBlock.projIotaPM, interp_lamTel', interp_forallTel]
  refine ⟨lamTel_congr fun ws hws => ?_, lamTel_mem_piTel fun ws hws => ?_⟩
  · obtain ⟨ps, fs, rfl, hplen, hfl, hv, -⟩ := key ws (by simpa using hws)
    have hW : (ps ++ fs).length = b.nparams + c.fields.length := by simp [hplen, hfl]
    rw [List.append_nil, hv, interp_var M ls hW (by omega), getD_append_right' (by omega),
      show b.nparams + i - ps.length = i by omega]
  · obtain ⟨ps, fs, rfl, hplen, hfl, hv, hm⟩ := key ws (by simpa using hws)
    rw [List.append_nil, hv]
    have hsplit : (ps ++ fs).reverse = (fs.drop i).reverse ++ ((fs.take i).reverse ++ ps.reverse) := by
      have e : fs = fs.take i ++ fs.drop i := (List.take_append_drop i fs).symm
      conv => lhs; rw [e]
      simp only [List.reverse_append, List.append_assoc]
    rw [hsplit, ← List.nil_append ((fs.drop i).reverse ++ _),
      interp_liftN M ls _ _ 0 [] _ _ rfl (by simp; omega)]
    simpa using hm

/-! ## 4. Scoping of the projections' types (obligation G) -/

/-- Member `j`'s telescope is scoped. -/
theorem memberTel_scoped {P : Name → Prop} (hP : ∀ x, Dom e₂ x → P x) {j : Nat} (hj : j < b.ntypes) :
    ∀ a (h : a < (b.memberTel j).length), Scoped P (0 + a) (b.memberTel j)[a] := by
  have hle1 : ∀ x, Dom envJ₁ x → P x := fun x hx =>
    hP x (Dom.mono (addFold_spec h2).2.2.1 hx)
  have hpl : b.params.length = b.nparams := rfl
  unfold SBlock.memberTel
  refine Scoped.tel_append (Scoped.tel_append (fun a h => ?_) (fun a h => ?_)) (fun a h => ?_)
  · have := S.params_scoped hle1 (show a < b.nparams from h)
    rw [Nat.zero_add]
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h] using this
  · have ha : a < (b.types[j]!).indices.length := by simpa using h
    simp only [List.getElem_map, List.getElem_range, SBlock.place', Nat.zero_add, hpl]
    exact Scoped.place (σ := b.σ1 b.nparams) (S.index_scoped hle1 hj ha)
      (fun L hL => by unfold SBlock.σ1; split <;> omega)
  · have ha : a = 0 := by simpa using h
    subst ha
    simp only [List.getElem_cons_zero, List.length_append, List.length_map, List.length_range, hpl,
      Nat.zero_add, Nat.add_zero]
    exact Scoped.appN (Scoped.const (hle1 _ (S.type_dom hj))) fun a ha =>
      (List.mem_append.mp ha).elim (Scoped.vars (by omega) a) (Scoped.vars (by omega) a)

/-- Field `i`'s type over the major, earlier fields through `nm`, is scoped when those projections are. -/
theorem fieldTyPM_scoped {P : Name → Prop} (hP : ∀ x, Dom e₂ x → P x) {j : Nat} (hj : j < b.ntypes)
    {c : SCtor} (hc' : c ∈ (b.types[j]!).ctors) {nm : Nat → Name} {i : Nat} (hi : i < c.fields.length)
    (hnm : ∀ k < i, P (nm k)) {m D L : Nat} (hD : b.nparams + m ≤ D) (hL : L < D) :
    Scoped P D (b.fieldTyPM nm m c D L i) := by
  have hle1 : ∀ x, Dom envJ₁ x → P x := fun x hx =>
    hP x (Dom.mono (addFold_spec h2).2.2.1 hx)
  have hf := S.field_scoped (P := P) hle1 hj hc' hi
  unfold SBlock.fieldTyPM
  split
  · exact scoped_place_any hf (by omega)
  · let g : Nat → VExpr := fun k => if k < i then b.projAppM nm m D L (i - 1 - k)
      else var D (b.nparams - 1 - (k - i))
    have hg : ∀ k, Scoped P D (g k) := fun k => by
      simp only [g]
      split
      · unfold SBlock.projAppM
        refine Scoped.appN (Scoped.const (hnm _ (by omega))) fun a ha => ?_
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | ha) | rfl
        · exact Scoped.vars (by omega) a ha
        · exact Scoped.vars (by omega) a ha
        · exact Scoped.var hL
      · exact Scoped.var (by omega)
    refine ⟨?_, Nested.constsIn_subst (fun k => (hg k).2) hf.2⟩
    have := Nested.closedN_subst (f := g) (N := b.nparams + i) (n := D) (fun k _ => (hg k).1)
      (e := (c.fields[i]!).ty) (k := 0) (by rw [Nat.zero_add]; exact hf.1)
    simpa using this

/-- Projection `i`'s type is closed and names the block's constants and the earlier projections. -/
theorem projTyPM_scoped {P : Name → Prop} (hP : ∀ x, Dom e₂ x → P x) {j : Nat} {c : SCtor}
    (hcs : ctorsOf b j = [c]) {nm : Nat → Name} {i : Nat} (hi : i < c.fields.length)
    (hnm : ∀ k < i, P (nm k)) : Scoped P 0 (b.projTyPM nm j c i) := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hml : (b.memberTel j).length = b.nparams + (b.types[j]!).indices.length + 1 := by
    simp [SBlock.memberTel, SBlock.nparams]; omega
  unfold SBlock.projTyPM
  dsimp only
  rw [projTelM_eq_memberTel]
  refine Scoped.forallTel (memberTel_scoped S h2 h3 hP hj) ?_
  rw [Nat.zero_add, hml, Nat.add_sub_cancel]
  exact fieldTyPM_scoped S h2 h3 hP hj hc' hi hnm (by omega) (by omega)

end Setting

/-! ## 5. The step: hidden projections of a plain record -/

theorem smallCtor_spec {b : SBlock} {j : Nat} {c : SCtor} (h : b.smallCtor? j = some c) :
    b.large = false ∧ b.level.isAlwaysZero = false ∧ j < b.ntypes ∧ ctorsOf b j = [c] := by
  unfold SBlock.smallCtor? at h
  by_cases hl : (b.large || b.level.isAlwaysZero) = true
  · rw [if_pos hl] at h; cases h
  · rw [if_neg hl] at h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hl
    cases ht : b.types[j]? with
    | none => simp [ht] at h
    | some t =>
      simp only [ht] at h
      split at h
      · next c' hc =>
        cases h
        refine ⟨hl.1, hl.2, (List.getElem?_eq_some_iff.mp ht).1, ?_⟩
        unfold ctorsOf
        rw [List.getElem!_eq_getElem?_getD, ht]; exact hc
      · cases h

/-- The model after `addPiProj` on member `j`'s `k` fields: projection `i` read as `piVal`. -/
noncomputable def piModel (M : CInterp V) (b : SBlock) (nm : Nat → Name) (j k : Nat) : CInterp V :=
  fun x => match (List.range k).find? (fun i => decide (nm i = x)) with
    | some i => fun ls => piVal M ls b j i
    | none => M x

theorem piModel_other {M : CInterp V} {b : SBlock} {nm : Nat → Name} {j k : Nat} {x : Name}
    (h : ∀ i < k, nm i ≠ x) : piModel M b nm j k x = M x := by
  unfold piModel
  rw [List.find?_eq_none.mpr fun i hi => by simpa using h i (List.mem_range.mp hi)]

theorem piModel_nm {M : CInterp V} {b : SBlock} {nm : Nat → Name} {j k : Nat}
    (hnd : ((List.range k).map nm).Nodup) {i : Nat} (hi : i < k) :
    piModel M b nm j k (nm i) = fun ls => piVal M ls b j i := by
  unfold piModel
  cases hf : (List.range k).find? (fun i' => decide (nm i' = nm i)) with
  | none => exact absurd (List.find?_eq_none.mp hf i (List.mem_range.mpr hi)) (by simp)
  | some i' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    rw [eq_of_nodup_map nm hnd (List.mem_range.mpr hi) h2 h1]

namespace Setting
variable {MJ : CInterp V} {envJ envJ₁ e₂ e₃ : VEnv} {b : SBlock} (S : Setting MJ envJ envJ₁ b)
  (h2 : addFold envJ₁ (ctorConsts b) = some e₂) (h3 : addFold e₂ (recConsts b) = some e₃)
include S h2 h3

/-- Obligations T, I and G together: over a model of `env` that reads the block's constants as the block's own
model does (`CanonR.agreeAll`), `addPiProj` on a record with no auxiliary type has a model extending it, and
adds only the hidden projections. -/
theorem smallProj_model {env env' : VEnv} {M : CInterp V} (hM : IsModel M env) (hG : Good env)
    (hall : ∀ x, Dom e₂ x → Dom env x ∧ M x = M₃ MJ b x) (hnz : b.level.isAlwaysZero = false)
    {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) {nm : Nat → Name} {r : RBlock} (hrb : r.b = b)
    (haux : r.tr.aux = []) (hadd : r.addPiProj nm j c env = some env') :
    ∃ M', IsModel M' env' ∧ Good env' ∧ env ≤ env' ∧ (∀ x, Dom env x → M' x = M x) ∧
      ∀ x, Dom env' x → ¬ Dom env x → ∃ i < c.fields.length, x = nm i := by
  subst hrb
  have hcq : (ctorsOf r.b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < r.b.ntypes := lt_of_ctor hcq
  have hres : ∀ e, r.restoreP e = e := fun e => by simp [RBlock.restoreP, haux]
  obtain ⟨e, he, rfl⟩ := addPiProj_spec hadd
  obtain ⟨hfr, -, hle, -, hnd, -⟩ := addFold_spec he
  have hnd' : ((List.range c.fields.length).map nm).Nodup := by
    simpa [RBlock.piConsts, List.map_map, Function.comp_def] using hnd
  have hfresh : ∀ i < c.fields.length, ¬ Dom env (nm i) := fun i hi h => by
    have := hfr _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact h this
  have hdom : ∀ i < c.fields.length, Dom e (nm i) := fun i hi =>
    addFold_dom he (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  let M' := piModel M r.b nm j c.fields.length
  have hag : ∀ x, Dom env x → M' x = M x := fun x hx =>
    piModel_other fun i hi h => hfresh i hi (h ▸ hx)
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  have hall' : ∀ x, Dom e₂ x → M' x = M₃ MJ r.b x := fun x hx =>
    (hag x (hall x hx).1).trans (hall x hx).2
  have hpi : ∀ k < c.fields.length, ∀ ls, M' (nm k) ls = piVal M' ls r.b j k := fun k hk ls => by
    show piModel M r.b nm j c.fields.length (nm k) ls = _
    rw [piModel_nm hnd' hk]
    exact lamTel_congrM fun A hA => (SpecK.memberTel_consts S hle1 hj A hA).mono fun x hx =>
      (hag x (hall x hx).1).symm
  have hP : ∀ x, Dom e₂ x → Dom e x := fun x hx => Dom.mono hle (hall x hx).1
  have hM₁ : IsModel M' e := by
    refine IsModel.addFold hM hG he hag fun x hx ls hl ρ => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    simp only [hres] at hl ⊢
    have hT := projTyPM_scoped S h2 h3 (P := fun _ => True) (fun _ _ => trivial) hcs (nm := nm) hi'
      fun _ _ => trivial
    rw [interp_closed _ _ hT.1 ρ, hpi i hi' ls]
    exact piVal_mem S h2 h3 hall' hnz hcs hpi hl hi'
  have hG₁ : Good e := by
    refine Good.addFold hG he fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    simp only [hres]
    exact projTyPM_scoped S h2 h3 hP hcs hi' fun k hk => hdom k (by omega)
  have hpiota : ∀ i, r.piIota nm c i = r.b.projIotaPM nm c i := fun i => by
    simp only [RBlock.piIota, hres]
  obtain ⟨hM₂, hG₂⟩ := foldl_addDefEq (M := M')
      (dfs := (List.range c.fields.length).map (r.piIota nm c)) hM₁ hG₁ fun df hdf => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hdf
    have hi' := List.mem_range.mp hi
    rw [hpiota i]
    exact ⟨fun ls hl ρ => piIota_law S h2 h3 hall' hnz hcs hpi hl hi' ρ,
      projIotaPM_scoped S h2 h3 hP hcs hi' (hdom i hi')⟩
  refine ⟨M', hM₂, hG₂, hle.trans (le_foldl_addDefEq _ _), hag, fun x hx hn => ?_⟩
  have hxe : Dom e x := by unfold Dom at hx ⊢; rwa [constants_foldl_addDefEq] at hx
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hxe
  rcases (addFold_spec he).2.2.2.1 x ci hci with ⟨y, hy, rfl, -⟩ | hold
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  · exact absurd (by unfold Dom; rw [hold]; nofun) hn

end Setting


/-! ## 6. Obligation E: structure eta through the hidden projections -/

namespace Setting
variable {MJ : CInterp V} {envJ envJ₁ e₂ e₃ : VEnv} {b : SBlock} (S : Setting MJ envJ envJ₁ b)
  (h2 : addFold envJ₁ (ctorConsts b) = some e₂) (h3 : addFold e₂ (recConsts b) = some e₃)
include S h2 h3

/-- The eta rule's constants: the parameters' (in `envJ`), the member, its constructor and the projections. -/
theorem etaRulePM_scopedG {P : Name → Prop} (hJ : ∀ x, Dom envJ x → P x) {j : Nat} {c : SCtor}
    (hcs : ctorsOf b j = [c]) (hT : P (b.types[j]!).name) (hC : P c.name) {nm : Nat → Name}
    (hnm : ∀ i < c.fields.length, P (nm i)) :
    Scoped P 0 (b.etaRulePM nm j c).lhs ∧ Scoped P 0 (b.etaRulePM nm j c).rhs ∧
      Scoped P 0 (b.etaRulePM nm j c).type := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hpl : b.params.length = b.nparams := rfl
  have hD : ∀ a (h : a < (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars b.nparams 0 b.nparams)]).length), Scoped P (0 + a)
      (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
        (vars b.nparams 0 b.nparams)])[a] := fun a h => by
    refine ⟨(SpecK.telS_scopedP S (P := Dom envJ₁) (fun _ h => h) hj a h).1, ?_⟩
    by_cases hin : a < b.nparams
    · rw [List.getElem_append_left (by omega)]
      exact (S.params_consts' _ (List.getElem_mem _)).mono hJ
    · have ha : a = b.nparams := by simp at h; omega
      subst ha
      rw [List.getElem_append_right (by omega)]
      simp only [hpl, Nat.sub_self, List.getElem_cons_zero]
      exact (Scoped.appN (k := b.nparams) (Scoped.const hT) (Scoped.vars (by omega))).2
  have hDl : (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars b.nparams 0 b.nparams)]).length = b.nparams + 1 := by simp; rfl
  simp only [SBlock.etaRulePM]
  refine ⟨Scoped.lamTel hD ?_, Scoped.lamTel hD ?_, Scoped.forallTel hD ?_⟩ <;> rw [hDl, Nat.zero_add]
  · exact Scoped.var (by omega)
  · refine Scoped.appN (Scoped.const hC) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact Scoped.vars (by omega) a ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      unfold SBlock.projApp
      refine Scoped.appN (Scoped.const (hnm i (List.mem_range.mp hi))) fun a ha => ?_
      rcases List.mem_append.mp ha with ha | ha
      · exact Scoped.vars (by omega) a ha
      · rw [List.mem_singleton.mp ha]; exact Scoped.var (by omega)
  · exact Scoped.appN (Scoped.const hT) (Scoped.vars (by omega))

theorem etaRulePM_scoped {P : Name → Prop} (hP : ∀ x, Dom e₂ x → P x) {j : Nat} {c : SCtor}
    (hcs : ctorsOf b j = [c]) {nm : Nat → Name} (hnm : ∀ i < c.fields.length, P (nm i)) :
    Scoped P 0 (b.etaRulePM nm j c).lhs ∧ Scoped P 0 (b.etaRulePM nm j c).rhs ∧
      Scoped P 0 (b.etaRulePM nm j c).type := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hle : ∀ x, Dom envJ₁ x → P x := fun x hx => hP x (Dom.mono (addFold_spec h2).2.2.1 hx)
  exact etaRulePM_scopedG S h2 h3 (fun x hx => hle x (Dom.mono S.le₁ hx)) hcs (hle _ (S.type_dom hj))
    (hP _ (BlockModel.Setting.ctor_dom h2 (mem_ctors_name hcq))) hnm

/-- Projection `i` of a constructor's encoding is field `i`, in any interpretation satisfying the projection's
iota rule at `ls` (a member with no index). -/
theorem proj_enc {M : CInterp V} (hall : ∀ c, Dom e₂ c → M c = M₃ MJ b c)
    {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) (hidx : (b.types[j]!).indices = []) {nm : Nat → Name}
    {i : Nat} (hi : i < c.fields.length) {ls : List Nat} (hl : ls.length = b.uvars)
    (hlaw : interp M ls (b.projIotaPM nm c i).lhs [] = interp M ls (b.projIotaPM nm c i).rhs [])
    {ps fs : List V} (hps : Ext MJ ls b.params [] ps)
    (hfit : FFit MJ ls (carrier MJ ls b ps.reverse) c.fields ps.reverse fs) :
    (ps ++ [enc ls b 0 fs]).foldl app (M (nm i) ls) = fs.getD i pt := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hcidx : c.idx = [] := by
    have := (S.ctor_idx hj hc').1; rw [hidx] at this; exact List.eq_nil_of_length_eq_zero this
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq MJ _ hps]; rfl
  have hfl : fs.length = c.fields.length := FFit.length_eq (M := MJ) (ls := ls) hfit
  have hfE := S.ffit_extAt h2 h3 hj hc' hl hps hfit
  have hEc : ∀ A ∈ b.etaFields c b.nparams, ConstsIn (Dom e₂) A := fun A hA => by
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hA
    exact (SpecK.etaFields_scopedP S (fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx) hj hc' (Nat.le_refl _) a ha).2
  have hF : Ext M ls (b.etaFields c b.nparams) (ps.reverse ++ []) fs :=
    (Ext.congrM hall hEc).mpr (by simpa using
      (S.ext_etaFields h2 h3 hj hc' hl hps (mid := []) (d := b.nparams) (by simp [hplen]) fs).mpr hfE)
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  have hP : Ext M ls b.params [] ps :=
    (Ext.congrM hall fun A hA => (S.params_consts' A hA).mono fun x h => hle1 x (Dom.mono S.le₁ h)).mpr
      (S.ext_params₃ h2 h3 hps)
  have hws := Ext.append hP hF
  simp only [SBlock.projIotaPM, interp_lamTel'] at hlaw
  have := congrArg (fun f => (ps ++ fs).foldl app f) hlaw
  simp only [apps_lamTel hws, List.append_nil] at this
  have hW : (ps ++ fs).length = b.nparams + c.fields.length := by simp [hplen, hfl]
  rw [interp_var M ls hW (by omega), getD_append_right' (by omega),
    show b.nparams + i - ps.length = i by omega, interp_appN, List.map_append, List.map_append,
    interp_vars _ _ hW (by omega), hcidx, List.map_nil, List.map_nil, List.append_nil,
    List.map_singleton, interp_mk S h2 h3 hall hcs hl hplen hfl hps hfE] at this
  simp only [interp, ownLevels_eval hl] at this
  have e1 : ((ps ++ fs).drop 0).take b.nparams = ps := by simp [hplen]
  rw [e1] at this
  exact this

/-- Obligation E. In an interpretation satisfying member `j`'s projection-iota rules at `ls`, structure eta
through the projections holds: a value of the member is a constructor's encoding (`mem_carrier_inv`), its
projections are its fields (`proj_enc`), and the constructor rebuilds it (`interp_mk`). -/
theorem smallEta_law {M : CInterp V}
    (hall : ∀ c, Dom e₂ c → M c = M₃ MJ b c) {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c])
    (hidx : (b.types[j]!).indices = []) {nm : Nat → Name} {ls : List Nat} (hl : ls.length = b.uvars)
    (hlaw : ∀ i < c.fields.length,
      interp M ls (b.projIotaPM nm c i).lhs [] = interp M ls (b.projIotaPM nm c i).rhs [])
    (ρ : List V) :
    interp M ls (b.etaRulePM nm j c).lhs ρ = interp M ls (b.etaRulePM nm j c).rhs ρ ∧
      interp M ls (b.etaRulePM nm j c).lhs ρ ∈ˢ interp M ls (b.etaRulePM nm j c).type ρ := by
  obtain ⟨hlS, hrS, htS⟩ := etaRulePM_scoped S h2 h3 (P := fun _ => True) (fun _ _ => trivial) hcs
    (nm := nm) fun _ _ => trivial
  rw [interp_closed _ _ hlS.1 ρ, interp_closed _ _ hrS.1 ρ, interp_closed _ _ htS.1 ρ]
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  have hag := BlockModel.Setting.hag₃₁ (M := MJ) h2 h3
  have hTd : Dom e₂ (b.types[j]!).name := hle1 _ (S.type_dom hj)
  have key : ∀ ws, Ext M ls (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars b.nparams 0 b.nparams)]) [] ws → ∃ ps x, ws = ps ++ [x] ∧ ps.length = b.nparams ∧
        x ∈ˢ ps.foldl app (M (b.types[j]!).name ls) ∧
        interp M ls (appN (.const c.name (ownLevels b.uvars)) (vars (b.nparams + 1) 0 b.nparams ++
          (List.range c.fields.length).map (b.projApp nm (b.nparams + 1) b.nparams))) ws.reverse = x := by
    intro ws hws
    obtain ⟨ps, xl, rfl, hP, hX⟩ := Ext.append_inv hws
    obtain ⟨x, rfl⟩ : ∃ x, xl = [x] := by
      have := Ext.length_eq _ _ hX
      match xl, this with
      | [x], _ => exact ⟨x, rfl⟩
    have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hP]; rfl
    have hP3 : Ext (M₃ MJ b) ls b.params [] ps := (Ext.congrM hall fun A hA =>
      (S.params_consts' A hA).mono fun x h => hle1 x (Dom.mono S.le₁ h)).mp hP
    have hps : Ext MJ ls b.params [] ps :=
      (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier MJ ls b ρp)
        (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
          fun x ⟨e1, e2⟩ => e1.symm.trans (hag x e2).symm).mpr hP3
    have hTv : ∀ zs : List V, interp M ls (appN (.const (b.types[j]!).name (ownLevels b.uvars))
        (vars (b.nparams + zs.length) 0 b.nparams)) (ps ++ zs).reverse =
        ps.foldl app (M (b.types[j]!).name ls) := fun zs => by
      have := interp_ownApp (M := M) hl (b.types[j]!).name (zs := zs) hplen []
      simpa using this
    have hx : x ∈ˢ ps.foldl app (M (b.types[j]!).name ls) := by
      cases hX with
      | cons hx _ =>
        have := hTv []
        simp only [List.append_nil, List.length_nil, Nat.add_zero] at this hx
        rw [this] at hx; exact hx
    refine ⟨ps, x, rfl, hplen, hx, ?_⟩
    rw [hall _ hTd, S.type_appsAt h2 h3 hj hidx hps] at hx
    have hi0 : mkTower [] ∈ˢ Is MJ ls b ps.reverse j :=
      mkTower_mem_extSet MJ _ (by rw [hidx]; exact .nil : Ext MJ ls (b.types[j]!).indices ps.reverse [])
    obtain ⟨q, c', fs, hq, hfit, -, rfl⟩ := S.mem_carrier_inv hl hps hj hi0 hx
    have hq0 : q = 0 ∧ c' = c := by
      rw [hcs] at hq
      cases q with
      | zero => simp at hq; exact ⟨rfl, hq.symm⟩
      | succ q => simp at hq
    obtain ⟨rfl, rfl⟩ := hq0
    have hfl : fs.length = c'.fields.length := FFit.length_eq (M := MJ) (ls := ls) hfit
    have hprojs : ((List.range c'.fields.length).map (b.projApp nm (b.nparams + 1) b.nparams)).map
        (interp M ls · (ps ++ [enc ls b 0 fs]).reverse) = fs := by
      apply List.ext_getElem (by simp [hfl])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, SBlock.projApp]
      have hi : i < c'.fields.length := by simpa using hi1
      have := interp_ownApp (M := M) hl (nm i) (zs := [enc ls b 0 fs]) hplen [var (b.nparams + 1) b.nparams]
      simp only [List.length_singleton] at this
      rw [this]
      have hv : interp M ls (var (b.nparams + 1) b.nparams) (ps ++ [enc ls b 0 fs]).reverse = enc ls b 0 fs := by
        rw [interp_var M ls (by simp [hplen]) (by omega)]; simp [List.getD_eq_getElem?_getD, hplen]
      simp only [List.map_cons, List.map_nil, hv]
      rw [proj_enc S h2 h3 hall hcs hidx hi hl (hlaw i hi) hps hfit]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    have := interp_ownApp (M := M) hl c'.name (zs := [enc ls b 0 fs]) hplen
      ((List.range c'.fields.length).map (b.projApp nm (b.nparams + 1) b.nparams))
    simp only [List.length_singleton] at this
    rw [this, hprojs]
    have hfE := S.ffit_extAt h2 h3 hj hc' hl hps hfit
    have hmk := interp_mk S h2 h3 hall hcs hl hplen hfl hps hfE
    have hW : (ps ++ fs).length = b.nparams + c'.fields.length := by simp [hplen, hfl]
    rw [interp_appN, List.map_append, interp_vars _ _ hW (by omega), interp_vars _ _ hW (by omega)] at hmk
    have e1 : ((ps ++ fs).drop 0).take b.nparams = ps := by simp [hplen]
    have e2 : ((ps ++ fs).drop b.nparams).take c'.fields.length = fs := by
      rw [← hplen, List.drop_left, List.take_of_length_le (by omega)]
    rw [e1, e2] at hmk
    simpa [interp, ownLevels_eval hl] using hmk
  simp only [SBlock.etaRulePM, interp_lamTel', interp_forallTel]
  refine ⟨lamTel_congr fun ws hws => ?_, lamTel_mem_piTel fun ws hws => ?_⟩
  · obtain ⟨ps, x, rfl, hplen, -, hv⟩ := key ws (by simpa using hws)
    rw [List.append_nil, hv, interp_var M ls (by simp [hplen]) (by omega)]
    simp [List.getD_eq_getElem?_getD, hplen]
  · obtain ⟨ps, x, rfl, hplen, hx, -⟩ := key ws (by simpa using hws)
    rw [List.append_nil, interp_var M ls (by simp [hplen]) (by omega)]
    have := interp_ownApp (M := M) hl (b.types[j]!).name (zs := [x]) hplen []
    simp only [List.append_nil, List.length_singleton, List.map_nil] at this
    rw [this]
    simpa [List.getD_eq_getElem?_getD, hplen] using hx

end Setting

end Soulgem.SmallProj
