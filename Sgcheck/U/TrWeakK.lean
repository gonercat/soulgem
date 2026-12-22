module

public import Sgcheck.U.WhnfLift
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level
public import Lean.Expr
public import Lean4Lean.Theory.VExpr
public import Lean4Lean.Theory.VLevel
public import Soulgem.Spec.Induct
public import Soulgem.SpecK.Defs

@[expose] public section

/-! # `TrK` under weakening, projections included -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- The projection functions of the sites are closed. -/
def SiteClosed (kp : Soulgem.Spec.KProfile) (core : Name → Bool) (rec : List RBlock) : Prop :=
  (∀ S st, siteOf kp core rec S = some st → ∀ i, i < st.nfields → (st.fn kp i).ClosedN) ∧
  (∀ S s, siteOfAll kp core rec S = some (.inr s) → ∀ i, i < s.nfields → (s.fn kp i).ClosedN)

theorem closedE_toExprK (small : Name → Bool) : ∀ (v : VExpr) (k : Nat), v.ClosedN k → closedE (toExprK small v) k = true
  | .bvar i, k, h => by simp only [toExprK, closedE, decide_eq_true_eq]; exact h
  | .sort _, _, _ => by simp only [toExprK, closedE]
  | .const c us, _, _ => by simp only [toExprK]; split <;> simp only [closedE]
  | .app f a, k, h => by
    simp only [toExprK]
    split
    · simp only [closedE]; exact closedE_toExprK small a k h.2
    · simp only [closedE, closedE_toExprK small f k h.1, closedE_toExprK small a k h.2, Bool.and_self]
  | .lam t b, k, h => by
    simp only [toExprK, closedE, closedE_toExprK small t k h.1, closedE_toExprK small b (k + 1) h.2, Bool.and_self]
  | .forallE t b, k, h => by
    simp only [toExprK, closedE, closedE_toExprK small t k h.1, closedE_toExprK small b (k + 1) h.2, Bool.and_self]

theorem typeClosed_of_ordered {env : VEnv} (hO : env.Ordered) (small : Name → Bool) :
    TypeClosed (typeOfEnvV small env) := by
  intro c p h
  simp only [typeOfEnvV, Option.map_eq_some_iff] at h
  obtain ⟨ci, hc, rfl⟩ := h
  exact closedE_toExprK small _ 0 (hO.closedC hc)

theorem appN_liftN' (n k : Nat) : ∀ (as : List VExpr) (f : VExpr),
    (appN f as).liftN n k = appN (f.liftN n k) (as.map (VExpr.liftN n · k))
  | [], _ => rfl
  | a :: as, f => by simp only [appN, List.foldl_cons, List.map_cons]; exact appN_liftN' n k as (.app f a)

theorem appBeta_liftN (n k : Nat) : ∀ (f : VExpr) (as : List VExpr),
    (appBeta f as).liftN n k = appBeta (f.liftN n k) (as.map (VExpr.liftN n · k))
  | .lam t b, a :: as => by
    simp only [appBeta, VExpr.liftN, List.map_cons, appBeta_liftN n k (b.inst a) as, VExpr.liftN_inst_hi]
  | .lam t b, [] => by simp only [appBeta, VExpr.liftN, List.map_nil]; exact appN_liftN' n k [] _
  | .bvar _, as | .sort _, as | .const .., as | .app .., as | .forallE .., as => by
    simp only [appBeta, VExpr.liftN]; exact appN_liftN' n k as _

theorem spineV_liftN (n : Nat) : ∀ (e : VExpr) (k : Nat),
    spineV (e.liftN n k) = ((spineV e).1.liftN n k, (spineV e).2.map (VExpr.liftN n · k))
  | .app f a, k => by simp only [VExpr.liftN, spineV, spineV_liftN n f k, List.map_append, List.map_cons, List.map_nil]
  | .bvar _, _ | .sort _, _ | .const .., _ | .lam .., _ | .forallE .., _ => by
    simp only [VExpr.liftN, spineV, List.map_nil]

theorem projImage_liftN {kp : Soulgem.Spec.KProfile} {st : PSite} {i : Nat} (hc : (st.fn kp i).ClosedN) (ls : List VLevel) (ps : List VExpr)
    (e : VExpr) (n k : Nat) :
    (projImage kp st i ls ps e).liftN n k = projImage kp st i ls (ps.map (VExpr.liftN n · k)) (e.liftN n k) := by
  simp only [projImage, appBeta_liftN, (hc.instL).liftN_eq (Nat.zero_le _), List.map_append, List.map_cons,
    List.map_nil]

theorem mImage_liftN {kp : Soulgem.Spec.KProfile} {s : MSite} {i : Nat} (hc : (s.fn kp i).ClosedN) (ls : List VLevel) (ps is : List VExpr)
    (e : VExpr) (n k : Nat) :
    (mImage kp s i ls ps is e).liftN n k =
      mImage kp s i ls (ps.map (VExpr.liftN n · k)) (is.map (VExpr.liftN n · k)) (e.liftN n k) := by
  simp only [mImage, appBeta_liftN, (hc.instL).liftN_eq (Nat.zero_le _), List.map_append, List.map_cons,
    List.map_nil]

theorem piImage_liftN (s : MSite) (i : Nat) (ls : List VLevel) (args : List VExpr) (e : VExpr) (n k : Nat) :
    (piImage s i ls args e).liftN n k = piImage s i ls (args.map (VExpr.liftN n · k)) (e.liftN n k) := by
  simp only [piImage, appN_liftN', VExpr.liftN, List.map_append, List.map_cons, List.map_nil]

theorem trK_weakK {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} (hO : env.Ordered) (hL : LookClosed look) (hI : IotaClosed kv)
    (hS : SiteClosed kp kv.core rec) {Γk : List Expr} {Γ : List VExpr} {e : Expr} {img : VExpr}
    (h : TrK kp look kv env rec Us U Γk Γ e img) :
    ∀ {n k : Nat} {Γ' : List VExpr} {Γk' : List Expr}, Ctx.LiftN n k Γ Γ' → KLiftN n k Γk Γk' →
      TrK kp look kv env rec Us U Γk' Γ' (liftE n e k) (img.liftN n k) := by
  have hT := typeClosed_of_ordered hO kv.small
  induction h with
  | @bvar Γk Γ i A hi =>
    intro n k Γ' Γk' W _
    obtain ⟨A', hA'⟩ := getElem?_liftN W hi
    have e : liftE n (.bvar i) k = .bvar (liftVar n i k) := by
      simp only [liftE, liftVar, Expr.bvar.injEq]; split <;> omega
    rw [e]
    exact .bvar hA'
  | sort hu => intro n k Γ' Γk' _ _; simp only [liftE, VExpr.liftN]; exact .sort hu
  | const hc hus hsm => intro n k Γ' Γk' _ _; simp only [liftE, VExpr.liftN]; exact .const hc hus hsm
  | app h1 h2 _ _ ihf iha =>
    intro n k Γ' Γk' W K
    simp only [liftE, VExpr.liftN]
    exact .app (VEnv.HasType.weakN hO W h1) (VEnv.HasType.weakN hO W h2) (ihf W K) (iha W K)
  | lam h1 _ _ iht ihb =>
    intro n k Γ' Γk' W K
    simp only [liftE, VExpr.liftN]
    exact .lam (VEnv.IsType.weakN hO W h1) (iht W K) (ihb W.succ K.succ)
  | forallE h1 h2 _ _ iht ihb =>
    intro n k Γ' Γk' W K
    simp only [liftE, VExpr.liftN]
    exact .forallE (VEnv.IsType.weakN hO W h1) (VEnv.IsType.weakN hO W.succ h2) (iht W K) (ihb W.succ K.succ)
  | @letE Γk Γ x t v b nd t' v' e' h1 h2 _ _ _ iht ihv ihb =>
    intro n k Γ' Γk' W K
    have hb := ihb W K
    simp only [instE] at hb
    rw [liftE_instE_go n k v b 0 k rfl] at hb
    simp only [liftE]
    exact .letE (VEnv.IsType.weakN hO W h1) (VEnv.HasType.weakN hO W h2) (iht W K) (ihv W K) hb
  | litNat hn =>
    intro n k Γ' Γk' _ _
    simp only [liftE, (natB_closed _).liftN_eq (Nat.zero_le _)]
    exact .litNat hn
  | litStr hs => intro n k Γ' Γk' _ _; simp only [liftE, VExpr.liftN]; exact .litStr hs
  | litStrQ h0 h1 => intro n k Γ' Γk' _ _; simp only [liftE, VExpr.liftN]; exact .litStrQ h0 h1
  | litStrV h0 h1 h2 => intro n k Γ' Γk' _ _; simp only [liftE, VExpr.liftN]; exact .litStrV h0 h1 h2
  | mdata _ ih => intro n k Γ' Γk' W K; simp only [liftE]; exact .mdata (ih W K)
  | @proj Γk Γ S i e e' Tk T Timg ls ps A m st _ hinf hwh _ hsp hsite hi hls hps hte hpi hnp ihe ihT =>
    intro n k Γ' Γk' W K
    simp only [liftE]
    rw [projImage_liftN (hS.1 S st hsite i hi)]
    have hsp' : spineV (Timg.liftN n k) = (.const S ls, ps.map (VExpr.liftN n · k)) := by
      rw [spineV_liftN, hsp]; rfl
    have hpi' := VEnv.HasType.weakN hO W hpi
    rw [projImage_liftN (hS.1 S st hsite i hi)] at hpi'
    exact .proj (ihe W K) (inferK_lift hL hI hT m K hinf) (whnfK_lift hL hI hT m K hwh) (ihT W K) hsp' hsite hi
      hls (by rw [List.length_map]; exact hps) (VEnv.HasType.weakN hO W hte) hpi'
      (fun hp => by have := VEnv.HasType.weakN hO W (hnp hp); exact this)
  | @projM Γk Γ S i e e' Tk T Timg ls args A m s _ hinf hwh _ hsp hsite hi hls hargs hte hpi hnp ihe ihT =>
    intro n k Γ' Γk' W K
    simp only [liftE]
    have hc := hS.2 S s hsite i hi
    have e1 : (mImage kp s i ls (args.take s.nparams) (args.drop s.nparams) e').liftN n k =
        mImage kp s i ls ((args.map (VExpr.liftN n · k)).take s.nparams) ((args.map (VExpr.liftN n · k)).drop s.nparams)
          (e'.liftN n k) := by
      rw [mImage_liftN hc, List.map_take, List.map_drop]
    rw [e1]
    have hsp' : spineV (Timg.liftN n k) = (.const S ls, args.map (VExpr.liftN n · k)) := by
      rw [spineV_liftN, hsp]; rfl
    have hpi' := VEnv.HasType.weakN hO W hpi
    rw [e1] at hpi'
    exact .projM (ihe W K) (inferK_lift hL hI hT m K hinf) (whnfK_lift hL hI hT m K hwh) (ihT W K) hsp' hsite hi
      hls (by rw [List.length_map]; exact hargs) (VEnv.HasType.weakN hO W hte) hpi'
      (fun hp => by have := VEnv.HasType.weakN hO W (hnp hp); exact this)
  | @projPi Γk Γ S i e e' Tk T Timg ls args A m s _ hinf hwh _ hsp hsite hi hls hargs hte hpi ihe ihT =>
    intro n k Γ' Γk' W K
    simp only [liftE]
    rw [piImage_liftN]
    have hsp' : spineV (Timg.liftN n k) = (.const S ls, args.map (VExpr.liftN n · k)) := by
      rw [spineV_liftN, hsp]; rfl
    have hpi' := VEnv.HasType.weakN hO W hpi
    rw [piImage_liftN] at hpi'
    exact .projPi (ihe W K) (inferK_lift hL hI hT m K hinf) (whnfK_lift hL hI hT m K hwh) (ihT W K) hsp' hsite hi
      hls (by rw [List.length_map]; exact hargs) (VEnv.HasType.weakN hO W hte) hpi'

end Sgcheck.U
