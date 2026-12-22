module

public import Sgcheck.Decode
public import Sgcheck.V021.Decode

@[expose] public section

namespace Sgcheck.Sim021
open Lean

def toV021 (d : Dec) : V021.Dec :=
  { names := d.names, levels := d.levels, exprs := d.exprs, kids := d.kids, out := d.out, eids := d.eids,
    cur := d.cur, line := d.line, header := d.header }

def upd (s : Dec) (s0 : V021.Dec) : Dec :=
  ⟨s0.names, s0.levels, s0.exprs, s0.kids, s0.out, s0.eids, s0.cur, s0.line, s0.header, s.hdr31, s.iflags⟩

def ofV021 (s0 : V021.Dec) : Dec := { upd {} s0 with hdr31 := s0.header }

@[simp] theorem toV021_upd (s : Dec) (s0 : V021.Dec) : toV021 (upd s s0) = s0 := by
  cases s0; simp [toV021, upd]
@[simp] theorem upd_toV021 (s : Dec) : upd s (toV021 s) = s := by cases s; simp [toV021, upd]
@[simp] theorem upd_upd (s : Dec) (s0 s1 : V021.Dec) : upd (upd s s0) s1 = upd s s1 := by simp [upd]
@[simp] theorem upd_hdr31 (s : Dec) (s0 : V021.Dec) : (upd s s0).hdr31 = s.hdr31 := by simp [upd]
@[simp] theorem upd_iflags (s : Dec) (s0 : V021.Dec) : (upd s s0).iflags = s.iflags := by simp [upd]
@[simp] theorem upd_header (s : Dec) (s0 : V021.Dec) : (upd s s0).header = s0.header := by simp [upd]

def SimAt {α : Type} (s : Dec) (m : DM α) (m0 : V021.DM α) : Prop :=
  ∀ a s0, m0.run (toV021 s) = .ok (a, s0) → m.run s = .ok (a, upd s s0) ∧ s0.header = s.header

theorem SimAt.pure {α : Type} (s : Dec) (a : α) : SimAt s (Pure.pure a) (Pure.pure a) := by
  intro b s0 h
  have h' : (Except.ok (a, toV021 s) : Except String (α × V021.Dec)) = .ok (b, s0) := h
  cases h'; exact ⟨by simp; rfl, by simp [toV021]⟩

theorem SimAt.throw0 {α : Type} (s : Dec) (m : DM α) (e : String) : SimAt s m (throw e) := by
  intro b s0 h; cases h

theorem SimAt.bind {α β : Type} {s : Dec} {m : DM α} {m0 : V021.DM α} {f : α → DM β} {f0 : α → V021.DM β}
    (hm : SimAt s m m0) (hf : ∀ a s0, m0.run (toV021 s) = .ok (a, s0) → SimAt (upd s s0) (f a) (f0 a)) :
    SimAt s (m >>= f) (m0 >>= f0) := by
  intro b s1 h
  simp only [StateT.run_bind] at h ⊢
  cases h0 : m0.run (toV021 s) with
  | error e => rw [h0] at h; cases h
  | ok p =>
    obtain ⟨a, s0⟩ := p
    rw [h0] at h
    change (f0 a).run s0 = .ok (b, s1) at h
    obtain ⟨hr, hh⟩ := hm a s0 h0
    rw [hr]
    have h' : (f0 a).run (toV021 (upd s s0)) = .ok (b, s1) := by simpa using h
    obtain ⟨hr2, hh2⟩ := hf a s0 h0 b s1 h'
    refine ⟨?_, by simp_all⟩
    show (f a).run (upd s s0) = _
    simpa using hr2

theorem SimAt.get {α : Type} {s : Dec} {k : Dec → DM α} {k0 : V021.Dec → V021.DM α}
    (h : SimAt s (k s) (k0 (toV021 s))) : SimAt s (MonadState.get >>= k) (MonadState.get >>= k0) := by
  intro b s1 h1
  exact h b s1 h1

theorem SimAt.modify {s : Dec} {F : Dec → Dec} {F0 : V021.Dec → V021.Dec} (hF : F s = upd s (F0 (toV021 s)))
    (hh : (F0 (toV021 s)).header = s.header) : SimAt s (modify F) (modify F0) := by
  intro b s1 h1
  have h' : (Except.ok ((), F0 (toV021 s)) : Except String (Unit × V021.Dec)) = .ok (b, s1) := h1
  cases h'
  exact ⟨by rw [← hF]; rfl, hh⟩

@[simp] theorem toV021_names (s : Dec) : (toV021 s).names = s.names := rfl
@[simp] theorem toV021_levels (s : Dec) : (toV021 s).levels = s.levels := rfl
@[simp] theorem toV021_exprs (s : Dec) : (toV021 s).exprs = s.exprs := rfl
@[simp] theorem toV021_kids (s : Dec) : (toV021 s).kids = s.kids := rfl
@[simp] theorem toV021_cur (s : Dec) : (toV021 s).cur = s.cur := rfl
@[simp] theorem toV021_header (s : Dec) : (toV021 s).header = s.header := rfl

theorem SimAt.bind' {α β : Type} {s : Dec} {m : DM α} {m0 : V021.DM α} {f : α → DM β} {f0 : α → V021.DM β}
    (hm : SimAt s m m0) (hf : ∀ a s', SimAt s' (f a) (f0 a)) : SimAt s (m >>= f) (m0 >>= f0) :=
  hm.bind fun a s0 _ => hf a _


theorem sim_nat (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.nat j k) (Sgcheck.V021.Rd.nat j k) := by
  cases h : j.getObjValAs? Nat k <;> simp only [Sgcheck.Rd.nat, Sgcheck.V021.Rd.nat, h]
  · exact SimAt.throw0 _ _ _
  · exact SimAt.pure _ _

theorem sim_bool (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.bool j k) (Sgcheck.V021.Rd.bool j k) := by
  cases h : j.getObjValAs? Bool k <;> simp only [Sgcheck.Rd.bool, Sgcheck.V021.Rd.bool, h]
  · exact SimAt.throw0 _ _ _
  · exact SimAt.pure _ _

theorem sim_at! {α : Type} [Inhabited α] (s : Dec) (a : Array α) (i : Nat) (w : String) :
    SimAt s (Sgcheck.Rd.at! a i w) (Sgcheck.V021.Rd.at! a i w) := by
  by_cases h : i < a.size <;> simp only [Sgcheck.Rd.at!, Sgcheck.V021.Rd.at!, h, dite_true, dite_false]
  · exact SimAt.pure _ _
  · exact SimAt.throw0 _ _ _

theorem sim_name (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.name j k) (Sgcheck.V021.Rd.name j k) := by
  unfold Sgcheck.Rd.name Sgcheck.V021.Rd.name
  refine SimAt.get ?_
  simp only [toV021_names]
  exact SimAt.bind' (sim_nat s j k) fun i s' => sim_at! s' _ i _

theorem sim_expr (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.expr j k) (Sgcheck.V021.Rd.expr j k) := by
  unfold Sgcheck.Rd.expr Sgcheck.V021.Rd.expr
  refine SimAt.get ?_
  simp only [toV021_exprs]
  exact SimAt.bind' (sim_nat s j k) fun i s' => sim_at! s' _ i _

theorem SimAt.mapM {α β : Type} {f : α → DM β} {f0 : α → V021.DM β} (hf : ∀ x s', SimAt s' (f x) (f0 x)) :
    ∀ (l : List α) (s : Dec), SimAt s (l.mapM f) (l.mapM f0)
  | [], s => by simp only [List.mapM_nil]; exact SimAt.pure _ _
  | x :: l, s => by
    simp only [List.mapM_cons]
    exact SimAt.bind' (hf x s) fun b s' => SimAt.bind' (SimAt.mapM hf l s') fun bs s'' => SimAt.pure _ _

theorem SimAt.amapM {α β : Type} {f : α → DM β} {f0 : α → V021.DM β} (hf : ∀ x s', SimAt s' (f x) (f0 x))
    (a : Array α) (s : Dec) : SimAt s (a.mapM f) (a.mapM f0) := by
  simp only [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
  exact SimAt.bind' (SimAt.mapM hf a.toList s) fun bs s' => SimAt.pure _ _

theorem sim_eid (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.eid j k) (Sgcheck.V021.Rd.eid j k) := by
  unfold Sgcheck.Rd.eid Sgcheck.V021.Rd.eid
  refine SimAt.bind' (sim_nat s j k) fun i s' => SimAt.get ?_
  simp only [toV021_exprs]
  exact SimAt.bind' (sim_at! s' _ i _) fun e s'' => SimAt.pure _ _

theorem sim_idxs (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.idxs j k) (Sgcheck.V021.Rd.idxs j k) := by
  cases h : j.getObjValAs? (Array Nat) k <;> simp only [Sgcheck.Rd.idxs, Sgcheck.V021.Rd.idxs, h]
  · exact SimAt.throw0 _ _ _
  · exact SimAt.pure _ _

theorem sim_names (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.names j k) (Sgcheck.V021.Rd.names j k) := by
  unfold Sgcheck.Rd.names Sgcheck.V021.Rd.names
  refine SimAt.get ?_
  simp only [toV021_names]
  exact SimAt.bind' (sim_idxs s j k) fun l s' => SimAt.mapM (fun i s'' => sim_at! s'' _ i _) l s'

theorem sim_levelsOf (s : Dec) (j : JV) (k : String) :
    SimAt s (Sgcheck.Rd.levelsOf j k) (Sgcheck.V021.Rd.levelsOf j k) := by
  unfold Sgcheck.Rd.levelsOf Sgcheck.V021.Rd.levelsOf
  refine SimAt.get ?_
  simp only [toV021_levels]
  exact SimAt.bind' (sim_idxs s j k) fun l s' => SimAt.mapM (fun i s'' => sim_at! s'' _ i _) l s'

theorem sim_binfo (s : Dec) (x : String) : SimAt s (Sgcheck.Rd.binfo x) (Sgcheck.V021.Rd.binfo x) := by
  unfold Sgcheck.Rd.binfo Sgcheck.V021.Rd.binfo
  split <;> first | exact SimAt.pure _ _ | exact SimAt.throw0 _ _ _ | (split <;> simp_all <;> exact SimAt.throw0 _ _ _)

theorem sim_binderI (s : Dec) (j : JV) : SimAt s (Sgcheck.Rd.binderI j) (Sgcheck.V021.Rd.binderI j) := by
  unfold Sgcheck.Rd.binderI Sgcheck.V021.Rd.binderI
  exact SimAt.bind' (sim_name s j _) fun n s1 => SimAt.bind' (sim_eid s1 j _) fun t s2 =>
    SimAt.bind' (sim_eid s2 j _) fun b s3 => SimAt.bind' (sim_binfo s3 _) fun i s4 => SimAt.pure _ _

theorem sim_arr (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.arr j k) (Sgcheck.V021.Rd.arr j k) := by
  cases h : j.getObjValAs? (Array JV) k <;> simp only [Sgcheck.Rd.arr, Sgcheck.V021.Rd.arr, h]
  · exact SimAt.throw0 _ _ _
  · exact SimAt.pure _ _

theorem sim_exprD (s : Dec) (j : JV) (k : String) : SimAt s (Sgcheck.Rd.exprD j k) (Sgcheck.V021.Rd.exprD j k) := by
  unfold Sgcheck.Rd.exprD Sgcheck.V021.Rd.exprD
  refine SimAt.bind' (sim_nat s j k) fun i s' => ?_
  refine SimAt.bind (SimAt.modify (F0 := fun t => { t with cur := t.cur.push i }) ?_ ?_) fun _ s0 _ => ?_
  · cases s'; rfl
  · rfl
  · refine SimAt.get ?_
    simp only [toV021_exprs]
    exact sim_at! _ _ i _

theorem SimAt.getL {α : Type} {s : Dec} {k : Dec → DM α} {m0 : V021.DM α} (h : SimAt s (k s) m0) :
    SimAt s (MonadState.get >>= k) m0 := h

@[simp] theorem upd_profile (s : Dec) (s0 : V021.Dec) (h : s0.header = s.header) :
    (upd s s0).profile = s.profile := by simp [Dec.profile, h]

theorem sim_exprOf (s : Dec) (hP : s.profile = .k436) (j : JV) :
    SimAt s (Sgcheck.Rd.exprOf j) (Sgcheck.V021.Rd.exprOf j) := by
  unfold Sgcheck.Rd.exprOf Sgcheck.V021.Rd.exprOf
  cases h1 : j.getObjValAs? Nat "bvar" <;> simp only [h1]
  case ok => exact SimAt.pure _ _
  cases h2 : j.getObjValAs? Nat "sort" <;> simp only [h2]
  case ok v =>
    refine SimAt.get ?_; simp only [toV021_levels]
    exact SimAt.bind' (sim_at! s _ v _) fun u s' => SimAt.pure _ _
  cases h3 : j.getObjValAs? String "natVal" <;> simp only [h3]
  case ok x =>
    refine SimAt.getL ?_
    simp only [hP, Sgcheck.Rd.natRead_k436]
    cases x.toNat? <;> simp only
    · exact SimAt.throw0 _ _ _
    · exact SimAt.pure _ _
  cases h4 : j.getObjValAs? String "strVal" <;> simp only [h4]
  case ok => exact SimAt.pure _ _
  cases h5 : j.getObjVal? "const" <;> simp only [h5]
  case ok c =>
    exact SimAt.bind' (sim_name s c _) fun n s' => SimAt.bind' (sim_levelsOf s' c _) fun us s'' => SimAt.pure _ _
  cases h6 : j.getObjVal? "app" <;> simp only [h6]
  case ok a =>
    exact SimAt.bind' (sim_eid s a _) fun _ s' => SimAt.bind' (sim_eid s' a _) fun _ _ => SimAt.pure _ _
  cases h7 : j.getObjVal? "lam" <;> simp only [h7]
  case ok b => exact SimAt.bind' (sim_binderI s b) fun _ _ => SimAt.pure _ _
  cases h8 : j.getObjVal? "forallE" <;> simp only [h8]
  case ok b => exact SimAt.bind' (sim_binderI s b) fun _ _ => SimAt.pure _ _
  cases h9 : j.getObjVal? "letE" <;> simp only [h9]
  case ok l =>
    exact SimAt.bind' (sim_name s l _) fun _ s1 => SimAt.bind' (sim_bool s1 l _) fun _ s2 =>
      SimAt.bind' (sim_eid s2 l _) fun _ s3 => SimAt.bind' (sim_eid s3 l _) fun _ s4 =>
      SimAt.bind' (sim_eid s4 l _) fun _ _ => SimAt.pure _ _
  cases h10 : j.getObjVal? "proj" <;> simp only [h10]
  case ok p =>
    exact SimAt.bind' (sim_name s p _) fun _ s1 => SimAt.bind' (sim_nat s1 p _) fun _ s2 =>
      SimAt.bind' (sim_eid s2 p _) fun _ _ => SimAt.pure _ _
  exact SimAt.throw0 _ _ _

theorem sim_levelOf (s : Dec) (j : JV) : SimAt s (Sgcheck.Rd.levelOf j) (Sgcheck.V021.Rd.levelOf j) := by
  unfold Sgcheck.Rd.levelOf Sgcheck.V021.Rd.levelOf
  refine SimAt.get ?_
  simp only [toV021_levels, toV021_names]
  cases h1 : j.getObjValAs? Nat "succ" <;> simp only [h1]
  case ok v => exact SimAt.bind' (sim_at! s _ v _) fun _ _ => SimAt.pure _ _
  cases h2 : Sgcheck.Rd.pairOf? j "max" <;> simp only [h2, show Sgcheck.V021.Rd.pairOf? j "max" = _ from h2]
  case some p =>
    exact SimAt.bind' (sim_at! s _ p.1 _) fun _ s' => SimAt.bind' (sim_at! s' _ p.2 _) fun _ _ => SimAt.pure _ _
  cases h3 : Sgcheck.Rd.pairOf? j "imax" <;> simp only [h3, show Sgcheck.V021.Rd.pairOf? j "imax" = _ from h3]
  case some p =>
    exact SimAt.bind' (sim_at! s _ p.1 _) fun _ s' => SimAt.bind' (sim_at! s' _ p.2 _) fun _ _ => SimAt.pure _ _
  cases h4 : j.getObjValAs? Nat "param" <;> simp only [h4]
  case ok v => exact SimAt.bind' (sim_at! s _ v _) fun _ _ => SimAt.pure _ _
  exact SimAt.throw0 _ _ _

theorem sim_nameOf (s : Dec) (j : JV) : SimAt s (Sgcheck.Rd.nameOf j) (Sgcheck.V021.Rd.nameOf j) := by
  unfold Sgcheck.Rd.nameOf Sgcheck.V021.Rd.nameOf
  cases h1 : j.getObjVal? "str" <;> simp only [h1]
  case ok x => exact SimAt.bind' (sim_name s x _) fun _ _ => SimAt.pure _ _
  cases h2 : j.getObjVal? "num" <;> simp only [h2]
  case ok x => exact SimAt.bind' (sim_name s x _) fun _ s' => SimAt.bind' (sim_nat s' x _) fun _ _ => SimAt.pure _ _
  exact SimAt.throw0 _ _ _

theorem sim_cval (s : Dec) (d : JV) : SimAt s (Sgcheck.Rd.cval d) (Sgcheck.V021.Rd.cval d) := by
  unfold Sgcheck.Rd.cval Sgcheck.V021.Rd.cval
  exact SimAt.bind' (sim_name s d _) fun _ s1 => SimAt.bind' (sim_names s1 d _) fun _ s2 =>
    SimAt.bind' (sim_exprD s2 d _) fun _ _ => SimAt.pure _ _

theorem sim_frozenAt {α : Type} {s : Dec} {m : DM α} {m0 : V021.DM α} (hm : SimAt s m m0) :
    SimAt s (Sgcheck.Rd.frozen m) (Sgcheck.V021.Rd.frozen m0) := by
  unfold Sgcheck.Rd.frozen Sgcheck.V021.Rd.frozen
  refine SimAt.get ?_
  refine SimAt.bind' hm fun a s' => SimAt.bind (SimAt.modify ?_ ?_) fun _ _ _ => SimAt.pure _ _
  · cases s'; rfl
  · rfl

theorem sim_frozen {α : Type} {m : DM α} {m0 : V021.DM α} (hm : ∀ s', SimAt s' m m0) (s : Dec) :
    SimAt s (Sgcheck.Rd.frozen m) (Sgcheck.V021.Rd.frozen m0) :=
  sim_frozenAt (hm s)

theorem sim_hintsOf (s : Dec) (d : JV) : SimAt s (Sgcheck.Rd.hintsOf d) (Sgcheck.V021.Rd.hintsOf d) := by
  unfold Sgcheck.Rd.hintsOf Sgcheck.V021.Rd.hintsOf
  cases h1 : d.getObjVal? "hints" <;> simp only [h1]
  case error => exact SimAt.throw0 _ _ _
  case ok h =>
    split <;> split
    all_goals first
      | exact SimAt.pure _ _
      | exact SimAt.bind' (sim_nat s h _) fun _ _ => SimAt.pure _ _
      | simp_all

/-- `m0` leaves the names table unchanged. -/
def NP {α : Type} (m0 : V021.DM α) : Prop := ∀ s a s', m0.run s = .ok (a, s') → s'.names = s.names

theorem NP.pure {α : Type} (a : α) : NP (Pure.pure a : V021.DM α) := by
  intro s b s' h; cases h; rfl

theorem NP.throw {α : Type} (e : String) : NP (throw e : V021.DM α) := by
  intro s b s' h; cases h

theorem NP.bind {α β : Type} {m : V021.DM α} {f : α → V021.DM β} (hm : NP m) (hf : ∀ a, NP (f a)) :
    NP (m >>= f) := by
  intro s b s2 h
  simp only [StateT.run_bind] at h
  cases h0 : m.run s with
  | error e => rw [h0] at h; cases h
  | ok p => rw [h0] at h; exact (hf p.1 _ _ _ h).trans (hm _ _ _ h0)

theorem NP.get {α : Type} {k : V021.Dec → V021.DM α} (h : ∀ s, NP (k s)) : NP (MonadState.get >>= k) :=
  fun s a s' hr => h s s a s' hr

theorem NP.modify {F : V021.Dec → V021.Dec} (h : ∀ t, (F t).names = t.names) : NP (modify F) := by
  intro s a s' hr; cases hr; exact h s

theorem NP.mapM {α β : Type} {f : α → V021.DM β} (hf : ∀ x, NP (f x)) : ∀ l : List α, NP (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact NP.pure _
  | x :: l => by
    simp only [List.mapM_cons]; exact NP.bind (hf x) fun _ => NP.bind (NP.mapM hf l) fun _ => NP.pure _

theorem NP.amapM {α β : Type} {f : α → V021.DM β} (hf : ∀ x, NP (f x)) (a : Array α) : NP (a.mapM f) := by
  simp only [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
  exact NP.bind (NP.mapM hf _) fun _ => NP.pure _

theorem np_nat (j : JV) (k : String) : NP (V021.Rd.nat j k) := by
  cases h : j.getObjValAs? Nat k <;> simp only [V021.Rd.nat, h]
  · exact NP.throw _
  · exact NP.pure _

theorem np_bool (j : JV) (k : String) : NP (V021.Rd.bool j k) := by
  cases h : j.getObjValAs? Bool k <;> simp only [V021.Rd.bool, h]
  · exact NP.throw _
  · exact NP.pure _

theorem np_at! {α : Type} [Inhabited α] (a : Array α) (i : Nat) (w : String) : NP (V021.Rd.at! a i w) := by
  by_cases h : i < a.size <;> simp only [V021.Rd.at!, h, dite_true, dite_false]
  · exact NP.pure _
  · exact NP.throw _

theorem np_name (j : JV) (k : String) : NP (V021.Rd.name j k) :=
  NP.get fun _ => NP.bind (np_nat j k) fun _ => np_at! _ _ _

theorem np_expr (j : JV) (k : String) : NP (V021.Rd.expr j k) :=
  NP.get fun _ => NP.bind (np_nat j k) fun _ => np_at! _ _ _

theorem np_idxs (j : JV) (k : String) : NP (V021.Rd.idxs j k) := by
  cases h : j.getObjValAs? (Array Nat) k <;> simp only [V021.Rd.idxs, h]
  · exact NP.throw _
  · exact NP.pure _

theorem np_names (j : JV) (k : String) : NP (V021.Rd.names j k) :=
  NP.get fun _ => NP.bind (np_idxs j k) fun l => NP.mapM (fun _ => np_at! _ _ _) l

theorem np_arr (j : JV) (k : String) : NP (V021.Rd.arr j k) := by
  cases h : j.getObjValAs? (Array JV) k <;> simp only [V021.Rd.arr, h]
  · exact NP.throw _
  · exact NP.pure _

theorem np_exprD (j : JV) (k : String) : NP (V021.Rd.exprD j k) :=
  NP.bind (np_nat j k) fun _ => NP.bind (NP.modify fun _ => rfl) fun _ => NP.get fun _ => np_at! _ _ _

theorem np_cval (d : JV) : NP (V021.Rd.cval d) :=
  NP.bind (np_name d _) fun _ => NP.bind (np_names d _) fun _ => NP.bind (np_exprD d _) fun _ => NP.pure _

/-- The key `k` of `j` indexes the names table. -/
def NameOK (j : JV) (k : String) (N : Array Name) : Prop := ∃ i, j.getObjValAs? Nat k = .ok i ∧ i < N.size

theorem bind_ok {α β : Type} {m : V021.DM α} {f : α → V021.DM β} {s : V021.Dec} {b : β} {s2 : V021.Dec}
    (h : (m >>= f).run s = .ok (b, s2)) : ∃ a s1, m.run s = .ok (a, s1) := by
  simp only [StateT.run_bind] at h
  cases h0 : m.run s with
  | error e => rw [h0] at h; cases h
  | ok p => exact ⟨p.1, p.2, rfl⟩

theorem run_bind_ok {α β : Type} {m : V021.DM α} {f : α → V021.DM β} {s s1 s2 : V021.Dec} {a : α} {b : β}
    (h : (m >>= f).run s = .ok (b, s2)) (h0 : m.run s = .ok (a, s1)) : (f a).run s1 = .ok (b, s2) := by
  simp only [StateT.run_bind, h0] at h; exact h

theorem at!_lt {α : Type} [Inhabited α] {a : Array α} {i : Nat} {w : String} {s s' : V021.Dec} {x : α}
    (h : (V021.Rd.at! a i w).run s = .ok (x, s')) : i < a.size := by
  unfold V021.Rd.at! at h
  split at h
  · assumption
  · cases h

theorem nameOK_of_name {j : JV} {k : String} {s : V021.Dec} {n : Name} {s' : V021.Dec}
    (h : (V021.Rd.name j k).run s = .ok (n, s')) : NameOK j k s.names := by
  have h' : (V021.Rd.nat j k >>= fun i => V021.Rd.at! s.names i "name").run s = .ok (n, s') := h
  obtain ⟨i, s1, h0⟩ := bind_ok h'
  have h1 := run_bind_ok h' h0
  cases hn : j.getObjValAs? Nat k with
  | error e => simp only [V021.Rd.nat, hn] at h0; cases h0
  | ok i' => simp only [V021.Rd.nat, hn] at h0; cases h0; exact ⟨i, hn, at!_lt h1⟩

theorem nameOK_of_cval {j : JV} {s : V021.Dec} {b : ConstantVal} {s' : V021.Dec}
    (h : (V021.Rd.cval j).run s = .ok (b, s')) : NameOK j "name" s.names := by
  obtain ⟨n, s1, h1⟩ := bind_ok h
  exact nameOK_of_name h1

theorem nameOK_mapM {α β : Type} {g : α → V021.DM β} (P : α → Array Name → Prop) (hNP : ∀ x, NP (g x))
    (hP : ∀ x s b s', (g x).run s = .ok (b, s') → P x s.names) :
    ∀ (l : List α) (s : V021.Dec) (bs : List β) (s' : V021.Dec), (l.mapM g).run s = .ok (bs, s') →
      s'.names = s.names ∧ ∀ x ∈ l, P x s.names
  | [], s, bs, s', h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, by simp⟩
  | x :: l, s, bs, s', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, s1, h0⟩ := bind_ok h
    have h' := run_bind_ok h h0
    obtain ⟨bs', s2, h1⟩ := bind_ok h'
    have hx := hP x s b s1 h0
    have hn := hNP x _ _ _ h0
    have hpq := run_bind_ok h' h1
    simp only [StateT.run_pure] at hpq
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hpq)
    obtain ⟨hq, hl⟩ := nameOK_mapM P hNP hP l s1 bs' s2 h1
    refine ⟨hq.trans hn, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · rw [← hn]; exact hl y hy

theorem SimAt.skipL {α β : Type} {s : Dec} {m : DM α} {a : α} {f : α → DM β} {m0 : V021.DM β}
    (hm : m.run s = .ok (a, s)) (h : SimAt s (f a) m0) : SimAt s (m >>= f) m0 := by
  intro b s0 h0
  obtain ⟨h1, h2⟩ := h b s0 h0
  refine ⟨?_, h2⟩
  simp only [StateT.run_bind, hm]
  exact h1

theorem name_run {j : JV} {k : String} {s : Dec} (h : NameOK j k s.names) :
    ∃ n, (Sgcheck.Rd.name j k).run s = .ok (n, s) := by
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨s.names[i], ?_⟩
  show (Sgcheck.Rd.nat j k >>= fun i => Sgcheck.Rd.at! s.names i "name").run s = _
  simp [Sgcheck.Rd.nat, hi, Sgcheck.Rd.at!, hlt]
  rfl


end Sgcheck.Sim021


namespace Sgcheck.Sim021
theorem SimAt.throwB {α β : Type} (s : Dec) (m : DM β) (e : String) (f : α → V021.DM β) :
    SimAt s m (throw e >>= f) := by
  intro b s0 h; cases h

@[simp] theorem upd_names (s : Dec) (s0 : V021.Dec) : (upd s s0).names = s0.names := by simp [upd]

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem flags_hdr31 (S : Dec) (hH : S.hdr31 = true) (t : JV) :
    (Sgcheck.Rd.flags? t).run S = .ok (none, S) := by
  simp [Sgcheck.Rd.flags?, hH]; rfl

theorem noflags_run (S : Dec) (hH : S.hdr31 = true) :
    ∀ l : List JV, (∀ t ∈ l, NameOK t "name" S.names) →
      ∃ fls : List (Lean.Name × Option IndFlags), (l.mapM fun t => do
          let n ← Sgcheck.Rd.name t "name"
          let f ← Sgcheck.Rd.flags? t
          pure (n, f)).run S = .ok (fls, S) ∧ ∀ p ∈ fls, p.2 = none
  | [], _ => ⟨[], rfl, by simp⟩
  | t :: l, h => by
    obtain ⟨n, hn⟩ := name_run (h t (List.mem_cons_self ..))
    obtain ⟨fls, hr, hnone⟩ := noflags_run S hH l fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    refine ⟨(n, none) :: fls, ?_, ?_⟩
    · simp only [List.mapM_cons, StateT.run_bind, hn, ok_bind, flags_hdr31 S hH, StateT.run_pure]
      show (Except.ok _ >>= _) = _
      simp only [ok_bind, hr]
      rfl
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hnone p hp

theorem sim_inductive (s : Dec) (hH : s.hdr31 = true) (d : JV) :
    SimAt s (Sgcheck.Rd.inductive_ d) (Sgcheck.V021.Rd.inductive_ d) := by
  unfold Sgcheck.Rd.inductive_ Sgcheck.V021.Rd.inductive_
  dsimp only
  refine SimAt.bind (sim_arr s d _) fun A1 sa _ => ?_
  refine SimAt.bind (SimAt.amapM (fun c s' => SimAt.bind' (sim_name s' c _) fun _ s'' =>
    SimAt.bind' (sim_expr s'' c _) fun _ _ => SimAt.pure _ _) A1 _) fun ctors sb _ => ?_
  refine SimAt.bind (sim_arr _ d _) fun A2 s0 hA2 => ?_
  refine SimAt.bind (SimAt.mapM (fun t s' => ?ty) A2.toList _) fun tys s0' htys => ?rest
  case ty =>
    refine SimAt.bind' (sim_cval s' t) fun b s1 => SimAt.bind' (sim_names s1 t _) fun cl s2 => ?_
    refine SimAt.bind' (SimAt.mapM (fun c s'' => ?_) cl s2) fun cs s3 => ?_
    · cases hf : Array.find? (fun x => x.fst == c) ctors with
      | none => simp only [hf]; exact SimAt.throw0 _ _ _
      | some p => obtain ⟨fst, ty⟩ := p; simp only [hf]; exact SimAt.pure _ _
    · exact SimAt.bind' (sim_nat s3 t _) fun _ s4 => SimAt.bind' (sim_bool s4 t _) fun _ s5 =>
        SimAt.bind' (sim_names s5 t _) fun _ _ => SimAt.pure _ _
  case rest =>
    simp only [toV021_upd] at hA2 htys
    have hA : d.getObjValAs? (Array JV) "types" = .ok A2 := by
      cases h : d.getObjValAs? (Array JV) "types" <;> simp [Sgcheck.V021.Rd.arr, h] at hA2
      · cases hA2
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj hA2); rfl
    have hN := nameOK_mapM (fun t N => NameOK t "name" N) (fun t => ?np) (fun t s b s' h => ?nok) _ _ _ _ htys
    case np =>
      refine NP.bind (np_cval t) fun b => NP.bind (np_names t _) fun _ => NP.bind (NP.mapM (fun c => ?_) _)
        fun _ => NP.bind (np_nat t _) fun _ => NP.bind (np_bool t _) fun _ => NP.bind (np_names t _)
        fun _ => NP.pure _
      split
      · exact NP.pure _
      · exact NP.throw _
    case nok =>
      obtain ⟨b', s1, h1⟩ := bind_ok h
      exact nameOK_of_cval h1
    rcases tys with _ | ⟨⟨b0, nps, uns, all0, ty0⟩, tl⟩
    · exact SimAt.throw0 _ _ _
    simp only
    split
    rotate_left
    · exact SimAt.throwB _ _ _ _
    split
    rotate_left
    · exact SimAt.throwB _ _ _ _
    refine SimAt.bind (sim_arr _ d _) fun R sr hR => ?_
    refine SimAt.bind (SimAt.mapM (fun r s' => ?rec) R.toList _) fun recs sr' hrecs => ?tail
    case rec =>
      exact SimAt.bind' (sim_arr s' r _) fun R' _ => SimAt.bind' (SimAt.mapM (fun x _ =>
        SimAt.bind' (sim_name _ x _) fun _ _ => SimAt.bind' (sim_nat _ x _) fun _ _ =>
        SimAt.bind' (sim_expr _ x _) fun _ _ => SimAt.pure _ _) R'.toList _) fun _ _ =>
        SimAt.bind' (sim_cval _ r) fun _ _ => SimAt.pure _ _
    case tail =>
      simp only [toV021_upd] at hR hrecs
      split
      rotate_left
      · exact SimAt.throwB _ _ _ _
      have hrn : sr'.names = sr.names := NP.mapM (fun r => NP.bind (np_arr r _) fun _ =>
        NP.bind (NP.mapM (fun x => NP.bind (np_name x _) fun _ => NP.bind (np_nat x _) fun _ =>
          NP.bind (np_expr x _) fun _ => NP.pure _) _) fun _ => NP.bind (np_cval r) fun _ => NP.pure _) _ _ _ _ hrecs
      have hsn : sr.names = s0'.names := np_arr d _ _ _ _ hR
      simp only [upd_upd]
      obtain ⟨fls, hrun, hnone⟩ := noflags_run (upd s sr') (by simp [hH]) A2.toList fun t ht => by
        rw [upd_names, hrn, hsn, hN.1]; exact hN.2 t ht
      refine SimAt.skipL (a := A2) (by simp [Sgcheck.Rd.arr, hA]; rfl) ?_
      refine SimAt.skipL hrun ?_
      have hf : List.filterMap (fun x => Option.map (fun y => (x.fst, y)) x.snd) fls = [] := by
        rw [List.filterMap_eq_nil_iff]; intro p hp; simp [hnone p hp]
      refine SimAt.skipL (a := ()) ?_ (SimAt.pure _ _)
      simp only [hf]
      rfl


theorem SimAt.map {α β : Type} {s : Dec} {m : DM α} {m0 : V021.DM α} (f : α → β) (hm : SimAt s m m0) :
    SimAt s (f <$> m) (f <$> m0) := by
  simp only [map_eq_pure_bind]; exact SimAt.bind' hm fun _ _ => SimAt.pure _ _

theorem SimAt.unless (s : Dec) (c : Bool) (e e0 : String) :
    SimAt s (unless c do throw e : DM Unit) (unless c do throw e0) := by
  cases c
  · exact SimAt.throw0 _ _ _
  · exact SimAt.pure _ _

theorem sim_declOf (s : Dec) (hH : s.hdr31 = true) (j : JV) :
    SimAt s (Sgcheck.Rd.declOf j) (Sgcheck.V021.Rd.declOf j) := by
  unfold Sgcheck.Rd.declOf Sgcheck.V021.Rd.declOf
  cases h1 : j.getObjVal? "def" <;> simp only [h1]
  case ok d =>
    split <;> split <;> (try simp_all) <;> first
      | exact SimAt.throw0 _ _ _
      | exact SimAt.bind' (sim_cval s d) fun _ s2 => SimAt.bind' (sim_exprD s2 d _) fun _ s3 =>
          SimAt.bind' (sim_hintsOf s3 d) fun _ s4 => SimAt.map _ (sim_names s4 d _)
  cases h2 : j.getObjVal? "thm" <;> simp only [h2]
  case ok d =>
    exact SimAt.bind' (sim_cval s d) fun _ s1 => SimAt.bind' (sim_exprD s1 d _) fun _ s2 =>
      SimAt.bind' (sim_names s2 d _) fun _ _ => SimAt.pure _ _
  cases h3 : j.getObjVal? "opaque" <;> simp only [h3]
  case ok d =>
    exact SimAt.bind' (sim_cval s d) fun _ s1 => SimAt.bind' (sim_exprD s1 d _) fun _ s2 =>
      SimAt.bind' (sim_bool s2 d _) fun _ s3 => SimAt.bind' (sim_names s3 d _) fun _ _ => SimAt.pure _ _
  cases h4 : j.getObjVal? "axiom" <;> simp only [h4]
  case ok d => exact SimAt.bind' (sim_cval s d) fun _ s1 => SimAt.bind' (sim_bool s1 d _) fun _ _ => SimAt.pure _ _
  cases h5 : j.getObjVal? "quot" <;> simp only [h5]
  case ok => exact SimAt.pure _ _
  cases h6 : j.getObjVal? "inductive" <;> simp only [h6]
  case ok d => exact sim_inductive s hH d
  exact SimAt.throw0 _ _ _


theorem SimAt.ite {α : Type} {s : Dec} {c : Prop} [Decidable c] {a b : DM α} {a0 b0 : V021.DM α}
    (h1 : c → SimAt s a a0) (h2 : ¬c → SimAt s b b0) : SimAt s (if c then a else b) (if c then a0 else b0) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h1 hc
  · rw [if_neg hc, if_neg hc]; exact h2 hc

theorem profile_k436 {s : Dec} (hI : s.hdr31 = s.header) : s.profile = .k436 := by
  simp [Dec.profile, hI, Soulgem.Spec.KProfile.ofShape]

theorem sim_record (s : Dec) (hI : s.hdr31 = s.header) (j : JV) (s0 : V021.Dec)
    (h : (Sgcheck.V021.Rd.record j).run (toV021 s) = .ok ((), s0)) :
    (Sgcheck.Rd.record j).run s = .ok ((), { upd s s0 with hdr31 := s0.header }) := by
  have conv : ∀ {m : DM Unit} {m0 : V021.DM Unit}, SimAt s m m0 → m0.run (toV021 s) = .ok ((), s0) →
      m.run s = .ok ((), { upd s s0 with hdr31 := s0.header }) := by
    intro m m0 hm h0
    obtain ⟨h1, h2⟩ := hm () s0 h0
    rw [h1, h2, ← hI]; rfl
  unfold Sgcheck.Rd.record Sgcheck.V021.Rd.record at *
  dsimp only at h ⊢
  cases hin : (j.getObjValAs? Nat "in").toOption <;> simp only [hin] at h ⊢
  case some i =>
    refine conv ?_ h
    refine SimAt.bind' (sim_frozen (sim_nameOf · j) s) fun n s1 => SimAt.get ?_
    simp only [toV021_names]
    exact SimAt.ite (fun _ => SimAt.modify (by cases s1; rfl) rfl) fun _ => SimAt.throwB _ _ _ _
  cases hil : (j.getObjValAs? Nat "il").toOption <;> simp only [hil] at h ⊢
  case some i =>
    refine conv ?_ h
    refine SimAt.bind' (sim_frozen (sim_levelOf · j) s) fun n s1 => SimAt.get ?_
    simp only [toV021_levels]
    exact SimAt.ite (fun _ => SimAt.modify (by cases s1; rfl) rfl) fun _ => SimAt.throwB _ _ _ _
  cases hie : (j.getObjValAs? Nat "ie").toOption <;> simp only [hie] at h ⊢
  case some i =>
    refine conv ?_ h
    refine SimAt.bind' (sim_exprOf s (profile_k436 hI) j) fun p s1 => ?_
    obtain ⟨e, x⟩ := p
    refine SimAt.get ?_
    simp only [toV021_exprs]
    exact SimAt.ite (fun _ => SimAt.modify (by cases s1; rfl) rfl) fun _ => SimAt.throwB _ _ _ _
  cases hm : j.getObjVal? "meta" <;> simp only [hm] at h ⊢
  case ok m =>
    generalize ((m.getObjVal? "format").toOption.bind fun x => (x.getObjValAs? String "version").toOption) = fv at h ⊢
    by_cases hc : (fv == some "3.1.0") = true
    rotate_left
    · rw [if_neg hc] at h; cases h
    have hc2 : (fv == some "3.1.0" || fv == some "3.2.0") = true := by simp [hc]
    rw [if_pos hc] at h; rw [if_pos hc2]
    by_cases hh : s.header = true
    · have h' : (if (toV021 s).header = true then (throw "a second header" : V021.DM Unit) >>= fun _ =>
          modify fun t => { t with header := true } else modify fun t => { t with header := true }).run (toV021 s) =
          .ok ((), s0) := h
      rw [toV021_header, if_pos hh] at h'; cases h'
    · have h' : (if (toV021 s).header = true then (throw "a second header" : V021.DM Unit) >>= fun _ =>
          modify fun t => { t with header := true } else modify fun t => { t with header := true }).run (toV021 s) =
          .ok ((), s0) := h
      rw [toV021_header, if_neg hh] at h'
      have hs0 : s0 = { toV021 s with header := true } := by cases h'; rfl
      subst hs0
      cases s
      simp_all [StateT.run, upd, toV021]
      rfl
  refine conv (SimAt.get ?_) h
  simp only [toV021_header]
  refine SimAt.ite (fun hh => ?_) fun _ => SimAt.throwB _ _ _ _
  have hH : s.hdr31 = true := hI.trans hh
  exact SimAt.bind (SimAt.modify (by cases s; rfl) rfl) fun _ s1 _ =>
    SimAt.bind' (sim_frozenAt (sim_declOf _ (by simp [hH]) j)) fun e s3 => SimAt.modify (by cases s3; rfl) rfl


@[simp] theorem toV021_updH (s : Dec) (s0 : V021.Dec) (b : Bool) : toV021 { upd s s0 with hdr31 := b } = s0 := by
  cases s0; rfl

theorem sim_decodeLine (s : Dec) (hI : s.hdr31 = s.header) (l : ByteArray) (s0 : V021.Dec)
    (h : V021.decodeLine (toV021 s) l = .ok s0) : decodeLine s l = .ok { upd s s0 with hdr31 := s0.header } := by
  have hP : ({ s with line := s.line + 1 } : Dec).profile = .k436 := profile_k436 hI
  unfold V021.decodeLine at h
  unfold decodeLine decodeLineAny
  simp only [hP, Soulgem.Spec.KProfile.k436, Bool.false_and, Bool.false_eq_true, if_false]
  cases hj : JV.parse l <;> simp only [hj] at h ⊢
  case error => cases h
  case ok j =>
    cases hr : (V021.Rd.record j).run { toV021 s with line := (toV021 s).line + 1 } with
    | error e => simp only [hr] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, s1⟩ := p
      simp only [hr] at h; cases h
      have hr' := sim_record { s with line := s.line + 1 } hI j s0 hr
      simp only [hr']
      simp [upd]

theorem foldlM_V021 : ∀ (ls : List ByteArray) (s : Dec) (d : V021.Dec), s.hdr31 = s.header →
    ls.foldlM V021.decodeLine (toV021 s) = .ok d → ls.foldlM decodeLine s = .ok { upd s d with hdr31 := d.header }
  | [], s, d, hI, h => by
    simp only [List.foldlM_nil] at h ⊢; cases h; cases s; simp only at hI; subst hI; rfl
  | l :: ls, s, d, hI, h => by
    simp only [List.foldlM_cons] at h ⊢
    cases h1 : V021.decodeLine (toV021 s) l with
    | error e => rw [h1] at h; cases h
    | ok d1 =>
      rw [h1] at h
      rw [sim_decodeLine s hI l d1 h1]
      have := foldlM_V021 ls { upd s d1 with hdr31 := d1.header } d rfl (by rw [toV021_updH]; exact h)
      exact this.trans (by cases s; rfl)

theorem foldlM_ofV021 {ls : List ByteArray} {d : V021.Dec} (h : ls.foldlM V021.decodeLine {} = .ok d) :
    ls.foldlM decodeLine {} = .ok (ofV021 d) :=
  foldlM_V021 ls {} d rfl h

theorem decodeLines_of_V021 {ls : List ByteArray} {ds : List Soulgem.SpecK.KDecl} (h : V021.decodeLines ls = .ok ds) :
    decodeLines ls = .ok ds := by
  unfold V021.decodeLines at h
  unfold decodeLines
  cases hf : ls.foldlM V021.decodeLine {} with
  | error e => rw [hf] at h; cases h
  | ok d =>
    rw [hf] at h
    rw [foldlM_ofV021 hf]
    exact h

end Sgcheck.Sim021
