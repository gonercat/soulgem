module

public import Soulgem.Checker.StoreCheck
public import Soulgem.Theory.Native.NatShares

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name} {P : Fn → Stmt} {S R N : List Fn} {n : Nat} {M : Mem} {l : Loc}

structure TopFns (P : Fn → Stmt) (N : List Fn) : Prop where
  native : P .native = nativeAll noLevels (tabU.append tabA) rowRests
  nall : P .nall = nallP
  nshut : P .nshut = nshutP
  cred : P .cred = credP
  nconv : P .nconv = nconvP
  again : P .again = againP
  top : P .top = topP
  shares : Shares P N
  spares : Spares P N fileCols fileGls
  sure : AllSure P N givers
  mark : Spares P N ([.cm]) ([])
  has : ∀ f ∈ topCalls, f ∈ N

section
variable (h : AllFns P S R) (X : TopFns P N)
include h X

theorem native_calls (inj' : Function.Injective pn) (n : Nat) : @NativeCalls Φ o.nm C (full o pn) P n := by
  let _ := full o pn
  have hT := fits_all (nm := o.nm) (pn := pn) (others_free (o := o))
  have H : RecHost o.nm C := host_levels (nm := o.nm) (pn := pn) others_bears
  have p := parts (C := C) (pn := pn) h o.inj
  have K := marking (C := C) (pn := pn) h o.inj
  have self : ∀ k, SelfSpec o.nm C.B P k := fun _ => selfSpec hT h.link.levels o.inj inj'
  let _ : KinHost C.B := kin_full
  have nall : ∀ k, NallSpec C.B P k := fun k => by
    induction k using Nat.strongRecOn with | _ k ih => exact nall_ok ih X.nall
  let _ : Host C.B := host_eq
  have conv : ∀ k, ConvSpec C.B P k := nconv_ok X.nconv (eqsame_moves (h.infer.eq .eqsame (by decide))) (convOps_ok h.infer.eq (beyond (C := C) (pn := pn) h o.inj))
  have cred : ∀ k, CredSpec C.B P k := fun k => by
    induction k using Nat.strongRecOn with
    | _ k ih =>
      have := cred_ok (Y := P) (B := C.B) (n := k)
      rw [h.own] at this
      exact this (fun j _ => conv j) (fun j _ => (p j).beside.eqsame) (fun j _ => (p j).red.core 3) (fun j _ => (p j).inside.mkcapp) (fun j _ => (p j).inside.apply)
        (fun j _ => (p j).red.field) ih X.cred
  exact {
    nall := nall n
    shut := shut_ok H X.nshut (congrFun h.own .reset).symm (fun k _ => ⟨self k, K.base k, K.sort k, K.eval k, K.check k⟩) (fun k _ => K.same k) (fun k _ => conv k) h.link.outer
    eval := (p n).inside.eval
    apply := (p n).inside.apply
    levels := (p n).outside.levels
    cred := cred n
    conv := conv n
    same := (p n).beside.eqsame
    self := self n
    base := K.base n
    intern := (p n).inside.intern }

theorem top_real (inj' : Function.Injective pn) (hM : Ready o pn M) {m' : Mem} (e : (∃ n l', topP.exec P n M l = .go m' l') ∨
      ∃ m₁ n k l', topP.exec P n M l = .stop m₁ ∧ (P .again).exec P k m₁ (args ([])) = .go m' l') : Rest C m' ∧ Claims C m' ∧ One m' := by
  have := topped (Y := P) (l := l) (m' := m') hM
  rw [h.own] at this
  exact this X.native X.again (host_levels (nm := o.nm) (pn := pn) others_bears) (native_calls h X inj') X.spares X.sure X.mark
    ⟨X.has _ (by decide), X.has _ (by decide)⟩ e

end

theorem top_values (X : TopFns P N) : ∀ m' ∈ (topP.exec P n M l).mem, ∀ i, rd m' .cp i = rd M .cp i ∧ rd m' .ci i = rd M .ci i :=
  frame_exec (R := fun m m' => ∀ i, rd m' .cp i = rd m .cp i ∧ rd m' .ci i = rd m .ci i) (may := fun c _ => c != .cp && c != .ci) (fun _ _ => ⟨rfl, rfl⟩)
    (fun h h' i => ⟨(h' i).1.trans (h i).1, (h' i).2.trans (h i).2⟩)
    (fun _ _ _ hc i => ⟨rd_wr_col (fun e => by subst e; revert hc; decide) .., rd_wr_col (fun e => by subst e; revert hc; decide) ..⟩)
    (fun f hf _ _ _ m' hm i => ⟨(spares_fn X.spares hf m' hm).1 .cp (by decide) (by decide) i, (spares_fn X.spares hf m' hm).1 .ci (by decide) (by decide) i⟩)
    n topP (by decide +kernel) (fun g hg => X.has g (topP_calls g hg)) M l

end Soulgem.R
