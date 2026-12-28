module

public import Soulgem.Rules.Own
public import Soulgem.Rules.THts

/-! The rules within a budget meet the laws, for every budget from 1 on. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx LevelsEquiv)
open OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var
open Inj

theorem levels_eq {lv : Lean.Name → Level} {ls ls' : List RawLevel} (h : List.Forall₂ LevelEq ls ls') :
    LevelsEquiv (ls.map (lev lv)) (ls'.map (lev lv)) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons h _ ih =>
    intro v
    have := ih v
    simp only [List.map_cons, lev_eval, List.cons.injEq] at this ⊢
    exact ⟨h _, this⟩

section
variable {Φ : Table} {H : Heights} {w : World (own Φ H)} {k : Nat} {P t b b' : Tree} (h : w.IsType P)

/-- The term of a body under its binder. -/
def Site.under {Φ : Table} {H : Heights} (w : Site Φ H) (b : Tree) : Term := tr w.n w.lv w.val 1 b

abbrev Site.J {Φ : Table} {H : Heights} (w : Site Φ H) : Ctx → Term → Term → Term → Prop := Inj.J w.E w.n

theorem open_tm (f : (k, P) ∉ b.atoms) : (w.push k P h).tm (b.inst (.atom k P)) = w.at_.under b := tr_open f

theorem wk_tm (f : (k, P) ∉ t.atoms) : (w.push k P h).tm t = (w.at_.tm t).shift 1 0 := tr_put1 f

theorem atom_tm : (w.push k P h).tm (.atom k P) = Term.var 0 := by
  change tr w.at_.n w.at_.lv (put1 k P w.at_.val) 0 (.atom k P) = _
  simp [tr, put1, Term.shift]

theorem app_tm (f : (k, P) ∉ t.atoms) : (w.push k P h).tm (.app t (.atom k P)) = Term.app ((w.at_.tm t).shift 1 0) (.var 0) :=
  congr (congrArg Term.app (wk_tm h f)) (atom_tm h)

include h in
theorem under_ctx : CtxOK w.at_.E w.at_.n (w.at_.tm P :: w.at_.Γ) := ⟨h, w.at_.ctx⟩

theorem site_closed {Φ : Table} {H : Heights} {w : Site Φ H} {t : Tree} {T : Term} {Γ : Ctx} (h : J w.E w.n Γ (w.tm t) (w.tm t) T) : t.ClosedAt 0 :=
  closed_of h.levels.1

theorem inst_tm {a : Tree} {T : Term} (h : w.at_.J w.at_.Γ (w.at_.tm a) (w.at_.tm a) T) : w.tm (b.inst a) = (w.at_.under b).inst (w.at_.tm a) :=
  tr_inst (site_closed h)
end

theorem max_of_small {a m : Nat} (h : (if 1 = 0 then 0 else Nat.max a 1) = 1) (hm : m ≠ 0) : Nat.max a m = m := by
  simp only [Nat.succ_ne_zero, ite_false, Nat.max_def] at *
  split at h <;> split <;> omega

theorem prop_ty {E : Sig} {n : Nat} {Γ : Ctx} : IsTy E n Γ (.sort .zero) :=
  ⟨_, .sort trivial trivial (fun _ => rfl) fun _ _ _ => Nat.zero_le _⟩

/-- If one type of `x` is a proposition, so is every other. -/
theorem prop_level {E : Sig} {n : Nat} {Γ : Ctx} {x S P : Term} {l : Level} {Con : TyD → Prop} (R : TE.Ready E Con) (hΓ : CtxOK E n Γ) (h : J E n Γ x x S)
    (h1 : J E n Γ S S (.sort l)) (h' : J E n Γ x x P) (hP : J E n Γ P P (.sort .zero)) : LevelsEquiv [l] [.zero] := by
  rcases h'.uniq R hΓ h with ⟨_, e⟩ | ⟨_, _, rfl, _⟩
  · exact R.inj.level hΓ h1 (self_right R hΓ (at_type R hΓ e hP))
  · exact (sort_not_prop R hΓ hP).elim

/-- The rules within a budget meet the laws. -/
theorem own_lawful {Φ : Table} {H : Heights} : (own Φ H).Lawful where
  refl {w _} h := of_typed w.at_.ready w.at_.ctx h
  symm := fun {w} _ _ ⟨T, h⟩ => ⟨T, swap w.at_.ready w.at_.ctx h⟩
  trans := fun {w} _ _ _ ⟨T, h⟩ ⟨_, h'⟩ =>
    ⟨T, .trans h (at_type w.at_.ready w.at_.ctx h' (self_right w.at_.ready w.at_.ctx h))⟩
  left := fun {w} _ _ ⟨_, h⟩ => typed_of w.at_.ready w.at_.ctx h
  term := fun {w} _ _ _ ⟨_, h⟩ h' => ⟨self_right w.at_.ready w.at_.ctx (at_type w.at_.ready w.at_.ctx h h'.1), h'.2⟩
  conv := fun {w} _ _ _ ⟨h1, _, h2⟩ ⟨_, e⟩ =>
    have e := at_type w.at_.ready w.at_.ctx e h2
    ⟨.conv h1 e, _, self_right w.at_.ready w.at_.ctx e⟩
  uniq := fun {w} _ _ _ h h' => by
    rcases h.1.uniq w.at_.ready w.at_.ctx h'.1 with ⟨_, e⟩ | ⟨l, l', e, e', s, s', hq⟩
    · exact ⟨_, e⟩
    · obtain ⟨-, _, h⟩ := h
      rw [e] at h ⊢; rw [e']
      exact ⟨_, .sort s s' hq (h.sort_inv w.at_.ready.cl w.at_.ctx).2⟩
  regular h := h.2
  ty_eq := fun {w} _ _ ⟨_, e⟩ ⟨l, h⟩ => ⟨l, self_right w.at_.ready w.at_.ctx (at_type w.at_.ready w.at_.ctx e h)⟩
  ty_sort h := ⟨_, h.1⟩
  ty_not_proof := fun {w} _ ⟨_, h⟩ ⟨_, h1, h2⟩ => by
    rcases ty_type w.at_.ready w.at_.ctx h h2.1 with ⟨_, e | ⟨e, _⟩⟩
    · exact sort_not_prop w.at_.ready w.at_.ctx (self_right w.at_.ready w.at_.ctx (at_type w.at_.ready w.at_.ctx e h1.1))
    · have := h1.1; rw [e] at this
      exact sort_not_prop w.at_.ready w.at_.ctx this
  ty_not_fn := fun {w} _ _ _ _ _ ⟨_, h⟩ h' => by
    rcases ty_type w.at_.ready w.at_.ctx h h'.1 with ⟨_, e | ⟨e, _⟩⟩
    · exact w.at_.ready.inj.pi_sort w.at_.ctx e
    · cases e
  irrel h h1 h2 := ⟨_, .proofIrrel h.1 h1.1 h2.1⟩
  room_zero {w} := fun _ _ _ => by have : 2 ≤ (Site.E w.at_).M := w.at_.two; simp only [lev, Level.eval]; omega
  sort {w l} h := by
    have s := lev_scoped w.at_.lvs l
    refine ⟨.sort s s (fun _ => rfl) fun b v hv => Nat.le_of_succ_le (h b v hv), _, .sort (l := .succ _) (l' := .succ _) s s (fun _ => rfl) h⟩
  sort_eq := fun {w l l'} e h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    exact ⟨_, .sort (lev_scoped w.at_.lvs l) (lev_scoped w.at_.lvs l') (equiv_of fun v => by rw [lev_eval, lev_eval]; exact e _) (h.sort_inv w.at_.ready.cl w.at_.ctx).2⟩
  const_eq := fun {w c ls ls'} e h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    exact ⟨_, g.levels w.at_.ready w.at_.ctx (e' := .const c (ls'.map (lev w.at_.lv))) ⟨rfl, levels_eq e⟩ fun l hl => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact lev_scoped w.at_.lvs _⟩
  declared_push _ := Iff.rfl
  tm_push h _ f := wk_tm h f
  wk_has {w _ _} _ _ _ h := ⟨h.1.weaken w.at_.ready.cl, h.2.imp fun _ h => h.weaken w.at_.ready.cl⟩
  wk_eq := fun {w _ _} _ _ _ ⟨_, h⟩ => ⟨_, h.weaken w.at_.ready.cl⟩
  atom {w k P} h := by
    have ⟨_, h1⟩ := h
    have h1 := h1.weaken w.at_.ready.cl (B := w.at_.tm P)
    show In _ _ _ ((w.push k P h).tm (.atom k P)) ((w.push k P h).tm P)
    rw [atom_tm h, wk_tm h (Tree.not_mem_own k P)]
    exact ⟨.var (i := 0) rfl h1, _, h1⟩
  room_push _ _ := Iff.rfl
  declared_up := fun ⟨d, h, e, h1⟩ => ⟨d, h, e, Nat.le_succ_of_le h1⟩
  tm_up _ := rfl
  up_has {w _ _} h := ⟨J.up (E := w.at_.E) h.1, h.2.imp fun _ h => J.up (E := w.at_.E) h⟩
  up_eq := fun {w _ _} ⟨_, h⟩ => ⟨_, J.up (E := w.at_.E) h⟩
  up_push _ _ := rfl
  up_ty := fun {w _} ⟨_, h⟩ => by
    have h1 := h.bounds.2.2
    exact ⟨⟨_, J.up (E := w.at_.E) h, _, .sort h1.1 h1.1 (fun _ => rfl) h1.2⟩, _, J.up (E := w.at_.E) h⟩
  prop_down := fun {w _} ⟨_, h⟩ h' => by
    have e := w.up.at_.ready.inj.level (ctx_up w.at_.ctx) (J.up h) h'.1
    exact ⟨.sortc h trivial e, prop_ty⟩
  sort_down := fun {w T l} ⟨k, h⟩ ⟨X, h1, _, h2⟩ h' => by
    have e := w.up.at_.ready.inj.level (ctx_up w.at_.ctx) (J.up h) h'.1
    have s := lev_scoped w.at_.lvs l
    refine ⟨.sortc h s e, ?_⟩
    obtain ⟨_, hk⟩ : IsTy w.at_.E w.at_.n w.at_.Γ (.sort k) := by
      rcases h.uniq w.at_.ready w.at_.ctx h1 with ⟨_, u⟩ | ⟨a, b, u, u', _, _, q⟩
      · exact ⟨_, self_left w.at_.ready w.at_.ctx u⟩
      · rw [u'] at h2
        cases u; exact ⟨_, .sort h.bounds.2.2.1 h.bounds.2.2.1 (fun _ => rfl) ((h2.sort_inv w.at_.ready.cl w.at_.ctx).2.equiv q.symm)⟩
    exact ⟨_, .sort s s (fun _ => rfl) ((hk.sort_inv w.at_.ready.cl w.at_.ctx).2.equiv e)⟩
  sort_room := fun {w l} ⟨X, h1, _, h2⟩ => by
    have ⟨s, d⟩ := h1.sort_inv w.at_.ready.cl w.at_.ctx
    have h : J w.at_.E w.at_.n w.at_.Γ (.sort (lev w.at_.lv l)) (.sort (lev w.at_.lv l)) (.sort (.succ (lev w.at_.lv l))) := .sort s s (fun _ => rfl) d
    rcases h.uniq w.at_.ready w.at_.ctx h1 with ⟨_, u⟩ | ⟨a, b, u, u', _, _, q⟩
    · exact ((self_left w.at_.ready w.at_.ctx u).sort_inv w.at_.ready.cl w.at_.ctx).2
    · rw [u'] at h2; cases u
      exact (h2.sort_inv w.at_.ready.cl w.at_.ctx).2.equiv q.symm
  base_declared := Iff.rfl
  base_typed := fun {w _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready (Γ := []) trivial h
    exact tr_below (h.free w.at_.ready.cl).1
  closed := fun {w _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    exact Tree.closedAt_zero.mp (site_closed h)
  revalue {w} s := ⟨⟨{ w.at_ with val := fun x => w.at_.tm (s x) }⟩, fun _ => Iff.rfl, fun t A h => by
    have e (u : Tree) (hu : ∀ x ∈ u.atoms, w.IsTyped (s x)) :
        w.at_.tm (u.sub s) = Site.tm { w.at_ with val := fun x => w.at_.tm (s x) } u := tr_sub fun x hx => by
      have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx (hu x hx)
      exact site_closed h
    have e1 := e t fun x hx => h x (.inl hx)
    have e2 := e A fun x hx => h x (.inr hx)
    change (In _ _ _ _ _ ↔ In _ _ _ (w.at_.tm _) (w.at_.tm _)) ∧ ((∃ _, _) ↔ ∃ _, J _ _ _ (w.at_.tm _) (w.at_.tm _) _)
    rw [e1, e2]; exact ⟨Iff.rfl, Iff.rfl⟩⟩
  tm_base h := tr_congr (by simp [h])
  base_has {w _ _} h := ⟨h.1.of_nil w.at_.ready.cl, h.2.imp fun _ h => h.of_nil w.at_.ready.cl⟩
  base_room h := h
  base_base := rfl
  base_push _ := rfl
  lam_dom := fun {w _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | lam _ h _ _ _ _ => exact ⟨_, h⟩
  lam_body := fun {w _ _ _ _} h h1 ⟨_, e⟩ f => by
    have ⟨_, h1⟩ := of_typed w.at_.ready w.at_.ctx h1
    have g := h1.gen w.at_.ready w.at_.ctx
    cases g with | lam _ hA hC hb _ _ =>
      have e := swap w.at_.ready w.at_.ctx (at_type' w.at_.ready w.at_.ctx e hA)
      refine ⟨_, ?_, _, J.ctx w.at_.ready.cl w.at_.ctx e hC⟩
      rw [open_tm h f]; exact J.ctx w.at_.ready.cl w.at_.ctx e hb
  lam := fun {w _ _ _ _} h _ ⟨_, e⟩ f hb => by
    have ⟨_, hP⟩ := h
    have ⟨hb, _, hC⟩ := hb
    rw [open_tm h f] at hb
    exact ⟨self_right w.at_.ready w.at_.ctx (.lam hP (at_type w.at_.ready w.at_.ctx e hP) hC hb), _, .pi hP hP hC⟩
  xi := fun {w _ _ _ _ _ _} h ⟨_, e⟩ ⟨_, e'⟩ f f' ⟨_, hb, _, hC⟩ ⟨_, h3⟩ => by
    have ⟨_, hP⟩ := h
    have h3 := at_type w.at_.ready (under_ctx h) h3 hb
    rw [open_tm h f, open_tm h f'] at h3; rw [open_tm h f] at hb
    have e := J.lam hP (at_type w.at_.ready w.at_.ctx e hP) hC hb
    exact ⟨_, .trans (swap w.at_.ready w.at_.ctx e) (.lam hP (at_type w.at_.ready w.at_.ctx e' hP) hC h3)⟩
  pi_dom := fun {w _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    exact have ⟨_, _, h, _⟩ := h.pi_inv w.at_.ready.cl w.at_.ctx; ⟨_, h⟩
  pi_type := fun {w _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have ⟨_, _, hA, hb⟩ := h.pi_inv w.at_.ready.cl w.at_.ctx
    exact ⟨_, .pi hA hA hb⟩
  pi_body := fun {w _ _ _ _} h h1 ⟨_, e⟩ f => by
    have ⟨_, h1⟩ := of_typed w.at_.ready w.at_.ctx h1
    have ⟨_, _, hA, hb⟩ := h1.pi_inv w.at_.ready.cl w.at_.ctx
    have hb := J.ctx w.at_.ready.cl w.at_.ctx (swap w.at_.ready w.at_.ctx (at_type' w.at_.ready w.at_.ctx e hA)) hb
    show IsTy _ _ _ ((w.push _ _ h).tm _)
    rw [open_tm h f]; exact ⟨_, hb⟩
  pi := fun {w _ _ _ _} h ⟨_, e⟩ f ⟨_, hb⟩ => by
    have ⟨_, hP⟩ := h
    rw [open_tm h f] at hb ⊢
    exact ⟨_, swap w.at_.ready w.at_.ctx (.pi hP (at_type w.at_.ready w.at_.ctx e hP) hb)⟩
  fn_eq := fun {w _ _ h _ _} ⟨_, hC⟩ ⟨_, e⟩ =>
    have ⟨_, hP⟩ := h
    ⟨_, .pi hP hP (at_type w.at_.ready (under_ctx h) e hC)⟩
  fn_prop {w _ _ h _} hC := by
    have ⟨_, hP⟩ := h
    exact ⟨.sortc (.pi hP hP hC.1) trivial (level_zero fun v => by simp [Level.eval, lev]), prop_ty⟩
  fn_sort {w _ _ h _ _ _} h1 h2 := by
    obtain ⟨h1, _, s1⟩ := h1
    obtain ⟨h2, _, s2⟩ := h2
    have s1 := s1.sort_inv w.at_.ready.cl w.at_.ctx
    have s2 := s2.sort_inv w.at_.ready.cl (under_ctx h)
    exact ⟨.pi h1 h1 h2, _, .sort (l := .imax _ _) (l' := .imax _ _) ⟨s1.1, s2.1⟩ ⟨s1.1, s2.1⟩ (fun _ => rfl) (s1.2.imax s2.2)⟩
  fn_small := fun {w _ _ h l _ _} hl ⟨hP, _, sP⟩ ⟨m, hT⟩ ⟨h1, _, h2⟩ => by
    have R := w.at_.ready
    have sP := sP.sort_inv R.cl w.at_.ctx
    have sT := hT.bounds.2.2
    have e : LevelsEquiv [.imax (lev w.at_.lv l) m] [m] := equiv_of fun v => by
      have := hl fun u => (w.at_.lv u).eval v
      rw [← lev_eval, ← lev_eval] at this
      simp only [lev, Level.eval] at this ⊢
      split <;> [omega; exact max_of_small this ‹_›]
    have r := (J.pi hP hP (hT.weaken R.cl)).sortc sT.1 e
    refine ⟨?_, _, h2⟩
    rcases ty_type R w.at_.ctx hT h1 with ⟨_, q | ⟨rfl, q⟩⟩
    · exact r.conv (swap R w.at_.ctx q)
    · exact r.sortc (h2.sort_inv R.cl w.at_.ctx).1 q.symm
  fn_app {w _ _ h _ _} h1 f := by
    rw [World.Has, app_tm h f]
    exact ⟨var_app w.at_.ready (under_ctx h) h1.1, have ⟨_, _, _, h⟩ := in_pi w.at_.ready w.at_.ctx h1.1; ⟨_, h⟩⟩
  ext := fun {w _ _} h _ _ _ h1 h2 f1 f2 ⟨_, e⟩ => by
    rw [app_tm h f1, app_tm h f2] at e
    have R := w.at_.ready
    have ⟨_, ⟨_, hA⟩, _, hC⟩ := in_pi R w.at_.ctx h1.1
    have e := at_type R (under_ctx h) e (var_app R (under_ctx h) h1.1)
    exact ⟨_, .trans (swap R w.at_.ctx (.eta hA hC h1.1)) (.trans (.lam hA hA hC e) (.eta hA hC h2.1))⟩
  app_dom := fun {w _ _} h _ _ _ hf h1 => by
    have ⟨_, h1⟩ := of_typed w.at_.ready w.at_.ctx h1
    have g := h1.gen w.at_.ready w.at_.ctx
    cases g with | app _ hf' _ ha _ =>
      rcases hf'.uniq w.at_.ready w.at_.ctx hf.1 with ⟨_, e⟩ | ⟨_, _, e, _⟩
      · have ⟨⟨_, e⟩, _⟩ := w.at_.ready.inj.pi w.at_.ctx e
        exact ⟨.conv ha e, h⟩
      · cases e
  app_type {w _ _ h} C {a} ha := ⟨C.inst (w.at_.tm a), fun _ hf => by
      have ⟨_, ⟨_, hA⟩, _, hC⟩ := in_pi w.at_.ready w.at_.ctx hf.1
      exact ⟨.app hA hC hf.1 ha.1, _, hC.inst w.at_.ready.cl w.at_.ctx ha.1⟩,
    fun _ fr e => by rw [e, open_tm h fr]; exact (inst_tm ha.1).symm⟩
  app_parts := fun {w _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | app _ hf _ ha _ =>
      have ⟨h1, h2, _⟩ := in_pi w.at_.ready w.at_.ctx hf
      exact ⟨⟨_, hf, h1⟩, _, ha, h2⟩
  app_eq := fun {w _ _ _ _} h ⟨_, e⟩ ⟨_, e'⟩ => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | app _ hf _ ha _ =>
      have ⟨_, ⟨_, hA⟩, _, hC⟩ := in_pi w.at_.ready w.at_.ctx hf
      exact ⟨_, .app hA hC (at_type w.at_.ready w.at_.ctx e hf) (at_type w.at_.ready w.at_.ctx e' ha)⟩
  app_proof := fun {w _ _} h ⟨_, hP, hp⟩ => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | app _ hf _ ha _ =>
      have ⟨⟨_, h0⟩, ⟨_, hA⟩, _, hC⟩ := in_pi w.at_.ready w.at_.ctx hf
      rcases hp.1.uniq w.at_.ready w.at_.ctx hf with ⟨_, e⟩ | ⟨_, _, _, e, _⟩
      · have h1 := self_right w.at_.ready w.at_.ctx (at_type w.at_.ready w.at_.ctx e hP.1)
        have h2 := (cod_prop w.at_.ready w.at_.ctx hA hC h1).inst w.at_.ready.cl w.at_.ctx ha
        exact ⟨_, ⟨h2, prop_ty⟩, .app hA hC hf ha, _, h2⟩
      · cases e
  app_proof_arg := fun {w _ _ _ _} h h' ⟨_, e⟩ ⟨_, hP, hp⟩ _ => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have ⟨_, h'⟩ := of_typed w.at_.ready w.at_.ctx h'
    have g := h.gen w.at_.ready w.at_.ctx
    have g' := h'.gen w.at_.ready w.at_.ctx
    cases g with | app _ hf _ ha _ => cases g' with | app _ hg _ hb _ =>
      have ⟨_, ⟨_, hA⟩, _, hC⟩ := in_pi w.at_.ready w.at_.ctx hf
      have e := at_type w.at_.ready w.at_.ctx e hf
      rcases hg.uniq w.at_.ready w.at_.ctx (self_right w.at_.ready w.at_.ctx e) with ⟨_, i⟩ | ⟨_, _, i, _⟩
      · have ⟨⟨_, i⟩, _⟩ := w.at_.ready.inj.pi w.at_.ctx i
        have hb := J.conv hb i
        rcases hp.1.uniq w.at_.ready w.at_.ctx ha with ⟨_, q⟩ | ⟨_, _, q, _⟩
        · have q := self_right w.at_.ready w.at_.ctx (at_type w.at_.ready w.at_.ctx q hP.1)
          exact ⟨_, .app hA hC e (.proofIrrel q ha hb)⟩
        · have q' := hP.1; rw [q] at q'
          exact (sort_not_prop w.at_.ready w.at_.ctx q').elim
      · cases i
  beta := fun {w _ _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | app _ hf _ ha _ =>
      rw [World.DefEq, inst_tm ha]
      have g := hf.gen w.at_.ready w.at_.ctx
      cases g with | lam _ hA hC hb _ e =>
        rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩
        · have ⟨⟨_, e⟩, _⟩ := w.at_.ready.inj.pi w.at_.ctx e
          exact ⟨_, .beta hA hC hb (.conv ha (.symmS e))⟩
        · cases e
  zeta := fun {w _ _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | letE _ hA _ hv hb =>
      have l := h.levels.1
      rw [World.DefEq, inst_tm hv]; exact ⟨_, .zeta hA hv (gen_self w.at_.ready w.at_.ctx hb (All.inst l.2.2 l.2.1))⟩
  letE_parts := fun {w _ _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | letE _ hA _ hv _ => exact ⟨⟨_, hA⟩, hv, _, hA⟩
  letE := fun {w _ _ _} ⟨_, hA⟩ hv h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    rw [inst_tm hv.1] at h
    exact typed_of w.at_.ready w.at_.ctx (.zeta hA hv.1 h)
  proj_major := fun {w _ _ _} h => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with | proj _ _ _ _ _ _ h1 h2 _ | projP _ _ _ _ _ h1 h2 _ _ => exact ⟨_, h2, _, h1⟩
  proj_eq := fun {w _ _ _ _} h ⟨_, e⟩ => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with
    | proj hp e1 e2 hl hf _ h1 h2 _ =>
      subst e1 e2
      obtain ⟨_, h3⟩ := w.at_.ready.proj_over hp w.at_.ctx hl hf h1
      exact ⟨_, .proj hp hl hf h1 (at_type w.at_.ready w.at_.ctx e h2) h3⟩
    | projP u f0 e1 e2 _ h1 h2 h3 _ =>
      subst e1 e2
      exact ⟨_, .projP u f0 h1 (at_type w.at_.ready w.at_.ctx e h2) h3⟩
  proj_proof := fun {w _ _ _} h ⟨_, hP, ha⟩ => by
    have ⟨_, h⟩ := of_typed w.at_.ready w.at_.ctx h
    have g := h.gen w.at_.ready w.at_.ctx
    cases g with
    | proj hp e1 e2 hl hf _ h1 h2 _ =>
      subst e1 e2
      obtain ⟨_, h3⟩ := w.at_.ready.proj_over hp w.at_.ctx hl hf h1
      have r := w.at_.proj_prop w.at_.ctx hp hl hf h1 (prop_level w.at_.ready w.at_.ctx h2 h1 ha.1 hP.1) h2
      exact ⟨_, ⟨r, prop_ty⟩, .proj hp hl hf h1 h2 h3, _, r⟩
    | projP u f0 e1 e2 _ h1 h2 h3 _ =>
      subst e1 e2
      have r := w.at_.ready.projP_cong u w.at_.ctx f0 h1 h2
      exact ⟨_, ⟨r, prop_ty⟩, .projP u f0 h1 h2 h3, _, r⟩

section
variable {Φ : Table} {H : Heights} (w : World (own Φ H))

/-- A level of value at most 1 fits every budget that the constant itself fits. -/
theorem fits_small {k M : Nat} (h : k ≤ M) {us : List RawLevel} (h1 : ∀ l ∈ us, ∀ v, l.at v ≤ 1) {lv : Lean.Name → Level} : Fits k M (us.map (lev lv)) :=
  ⟨h, fun l hl b v _ => by
    obtain ⟨l₀, h₀, rfl⟩ := List.mem_map.1 hl
    rw [lev_eval]
    have := h1 l₀ h₀ fun u => (lv u).eval v
    omega⟩

/-- A declared constant is typed at levels of value at most 1, whatever the budget of the world. -/
theorem const_small {c : LeanRules.Const} (hc : c ∈ w.at_.V.consts) (h : (own Φ H).Declared w.at_ (Φ.home c.name)) {us : List RawLevel} (hl : us.length = c.univs)
    (h1 : ∀ l ∈ us, ∀ v, l.at v ≤ 1) : w.IsElem (.const c.name us) := by
  obtain ⟨d, -, e, h⟩ := h
  rw [w.at_.file.height e] at h
  have R := w.at_.ready
  have hs : ∀ l ∈ us.map (lev w.at_.lv), l.Scoped w.at_.n := fun l hl => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact lev_scoped w.at_.lvs _
  have hl : (us.map (lev w.at_.lv)).length = c.univs := by rw [List.length_map]; exact hl
  have hf := fits_small h h1 (lv := w.at_.lv)
  have t : J w.at_.E w.at_.n w.at_.Γ _ _ _ := J.cst R.typed.sig hc (R.typed.const _ hc) hl hs hf
  obtain ⟨_, t0⟩ := R.typed.const _ hc
  exact ⟨_, t, _, (J.lv (n := w.at_.n) R.cl R.typed.sig.lev hl hs hs .rfl hf (Γ := []) trivial t0).anywhere R.cl⟩

end

end Soulgem.Rules

#print axioms Soulgem.Rules.own_lawful
#print axioms Soulgem.Rules.const_small
