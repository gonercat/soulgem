module

public import Soulgem.SpecK.NatOps.Conv
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # Seeded checks (SPECK-NAT section 5) -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

/-- The fresh cache with each fact of `F` in its typing map (budget `w`). -/
def seedCache (F : List Fact) (w : Nat) : TCache :=
  F.foldl (fun C f => C.setM (C.m.insert (HKey.of (f.Γ, f.a, f.b)) f.T)) { work := w }

/-- The question of a fact on the verified checker, at full fuel: an inference when `a = b`, else a retype. -/
def Fact.run (env : VEnv) (cv : Conv) (f : Fact) : CM VExpr :=
  if f.a = f.b then inferF env 0 cv cv.fuel f.Γ f.a
  else retyQ cv f.Γ f.a f.b (Thunk.pure f.c) (checkEq env 0 cv cv.fuel)

def runFacts (env : VEnv) (cv : Conv) : List Fact → CM Unit
  | [] => pure ()
  | f :: G => do
    let T ← f.run env cv
    if T = f.T then runFacts env cv G else failure

def Conv.bare (cv : Conv) : Conv := { cv with fams := [], seeds := fun _ _ _ => [] }

def batchOk (env : VEnv) (cv : Conv) (S G : List Fact) : Bool :=
  match (runFacts env cv.bare G).run' (seedCache S cv.work) with
  | .ok _ => true
  | .error _ => false

def AllSound (env : VEnv) : List Fact → Prop
  | [] => True
  | f :: F => f.Sound env ∧ AllSound env F

theorem allSound_iff {env : VEnv} : ∀ {F : List Fact}, AllSound env F ↔ ∀ f ∈ F, f.Sound env
  | [] => by simp [AllSound]
  | f :: F => by simp [AllSound, allSound_iff]

variable {env : VEnv}

theorem AllSound.nil : AllSound env [] := trivial

theorem AllSound.cons {f : Fact} {F : List Fact} (h : f.Sound env) (hF : AllSound env F) : AllSound env (f :: F) :=
  ⟨h, hF⟩

theorem AllSound.head {f : Fact} {F : List Fact} (h : AllSound env (f :: F)) : f.Sound env := h.1

theorem AllSound.tail {f : Fact} {F : List Fact} (h : AllSound env (f :: F)) : AllSound env F := h.2

theorem AllSound.get : ∀ {F : List Fact}, AllSound env F → ∀ (i : Nat) {f : Fact}, F[i]? = some f → f.Sound env
  | _ :: _, h, 0, _, e => by cases e; exact h.1
  | _ :: _, h, i + 1, _, e => AllSound.get h.2 i e

theorem seedCache_sound {F : List Fact} (hF : ∀ f ∈ F, f.Sound env) (w : Nat) :
    TCache.Sound env 0 (seedCache F w) := by
  unfold seedCache
  suffices ∀ (G : List Fact) (C : TCache), (∀ f ∈ G, f.Sound env) → TCache.Sound env 0 C →
      TCache.Sound env 0 (G.foldl (fun C f => C.setM (C.m.insert (HKey.of (f.Γ, f.a, f.b)) f.T)) C) from
    this F _ hF (TCache.Sound.fresh w)
  intro G
  induction G with
  | nil => intro C _ hC; exact hC
  | cons f G ih =>
    intro C hG hC
    refine ih _ (fun g hg => hG g (List.mem_cons_of_mem _ hg)) ?_
    exact ⟨TCache.Sound.insertMap hC.m (hG f List.mem_cons_self), hC.m0, hC.lo, hC.sh, hC.ins, hC.inl⟩

theorem Conv.bare_sound {cv : Conv} (hcv : cv.Sound env) : cv.bare.Sound env :=
  ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2.1, hcv.2.2.2.1, fun _ _ _ _ h => nomatch h⟩

theorem Fact.run_ok {cv : Conv} (hcv : cv.Sound env) (f : Fact) :
    Ok env 0 (fun T => env.IsDefEq 0 f.Γ f.a f.b T) (f.run env cv) := by
  unfold Fact.run
  split
  · rename_i h; rw [← h]; exact (conv_sound hcv cv.fuel).1 f.Γ f.a
  · exact Ok.retyQ' (conv_sound hcv cv.fuel).2

theorem runFacts_ok {cv : Conv} (hcv : cv.Sound env) :
    ∀ G : List Fact, Ok env 0 (fun _ => ∀ f ∈ G, f.Sound env) (runFacts env cv G)
  | [] => Ok.pure' fun _ h => nomatch h
  | f :: G => by
    unfold runFacts
    refine Ok.bind' (Fact.run_ok hcv f) fun T hT => Ok.ite' fun hTf => ?_
    refine Ok.imp' (runFacts_ok hcv G) fun _ hG g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · unfold Fact.Sound; rw [← hTf]; exact hT
    · exact hG g hg

theorem batchOk_sound {cv : Conv} (hcv : cv.Sound env) {S G : List Fact} (hS : ∀ f ∈ S, f.Sound env)
    (h : batchOk env cv S G = true) : ∀ f ∈ G, f.Sound env := by
  unfold batchOk at h
  split at h
  · rename_i a hr
    cases hrun : (runFacts env cv.bare G).run (seedCache S cv.work) with
    | error => simp only [StateT.run', StateT.run] at hr hrun; rw [hrun] at hr; cases hr
    | ok p =>
      exact (runFacts_ok (Conv.bare_sound hcv) G _ _ p.2 (seedCache_sound hS cv.work) hrun).2
  · cases h

theorem AllSound.of_batch {cv : Conv} (hcv : cv.Sound env) {S G : List Fact} (hS : AllSound env S)
    (h : batchOk env cv S G = true) : AllSound env G :=
  allSound_iff.mpr (batchOk_sound hcv (allSound_iff.mp hS) h)

theorem Ok.run_seed {α} {P : α → Prop} {x : CM α} {a : α} {S : List Fact} {w : Nat} (hx : Ok env 0 P x)
    (hS : ∀ f ∈ S, f.Sound env) (h : x.run' (seedCache S w) = .ok a) : P a := by
  cases hr : x.run (seedCache S w) with
  | error => simp only [StateT.run', StateT.run] at h hr; rw [hr] at h; cases h
  | ok p =>
    obtain ⟨a', C'⟩ := p
    have hr' := hr; simp only [StateT.run', StateT.run] at h hr'; rw [hr'] at h; cases h
    exact (hx _ _ C' (seedCache_sound hS w) hr).2

end Soulgem.SpecK.NatOps
