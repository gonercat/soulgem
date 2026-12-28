module

public import Soulgem.Rules.Tel

/-! Values for new constants: each is the least fixed point of a finitary function, kept by the retraction onto its type. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)

abbrev Itp := Name → List Level → D

/-! ### Literals -/

section
variable {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (I : Itp) (v : Nat → Nat)

def litN : Nat → D
  | 0 => I `Nat.zero []
  | n + 1 => fun t => ∃ A, S.Eq (.lit (.nat n)) (.lit (.nat n)) A ∧ app (I `Nat.succ []) (litN n) (S.cls A (.lit (.nat n))) t

/-- The value of a literal is the value of its constructor form. -/
noncomputable def litV : Literal → D
  | .nat n => litN S I n
  | l => val S I (fun | .nat n => litN S I n | _ => bot) v l.expand (fun _ => bot) .var
end

theorem list_uses {P : Name → Prop} {Q : Literal → Prop} {α : Term} {xs : List Term} (h1 : P `List.nil) (h2 : P `List.cons) (hα : α.All (Used P Q)) (h : ∀ x ∈ xs, x.All (Used P Q)) :
    (Literal.list α xs).All (Used P Q) := by
  induction xs with
  | nil => exact ⟨h1, hα⟩
  | cons x xs ih => exact ⟨⟨⟨h2, hα⟩, h x (.head _)⟩, ih fun y hy => h y (.tail _ hy)⟩

theorem expand_nat (l : Literal) : l.expand.All (Used (fun _ => True) fun l => ∃ n, l = .nat n) := by
  match l with
  | .nat 0 => trivial
  | .nat (n + 1) => exact ⟨trivial, _, rfl⟩
  | .str s =>
    refine ⟨trivial, list_uses trivial trivial trivial fun x hx => ?_⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact ⟨trivial, _, rfl⟩
  | .bytes bs =>
    refine ⟨trivial, ⟨trivial, trivial⟩, list_uses trivial trivial trivial fun x hx => ?_⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact ⟨trivial, _, rfl⟩

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Itp} {L : Literal → D} {v : Nat → Nat}

/-- The value of a closed term does not depend on the environment. -/
theorem val_closed {t : Term} (h : ∀ σ, t.subst σ = t) {ρ ρ' : Nat → D} {σ σ' : Nat → Term} : val S I L v t ρ σ = val S I L v t ρ' σ' := by
  have e {ρ : Nat → D} {σ : Nat → Term} : val S I L v t ρ σ = val S I L v t (fun _ => srtC 0 (S.θ 1)) fun _ => .sort .zero := by
    have := val_subst (S := S) (I := I) (L := L) (v := v) (t := t) (τ := fun _ => .sort .zero) (ρ := ρ) (σ := σ)
    rw [h] at this; exact this
  rw [e, ← e]

theorem litV_expand (l : Literal) (ρ : Nat → D) (σ : Nat → Term) : litV S I v l = val S I (litV S I v) v l.expand ρ σ := by
  have h (l : Literal) : val S I (fun | .nat n => litN S I n | _ => bot) v l.expand (fun _ => bot) .var = val S I (litV S I v) v l.expand ρ σ :=
    (val_congr (fun _ _ => rfl) (fun l ⟨n, h⟩ => by subst h; rfl) (expand_nat l)).trans (val_closed fun σ => expand_subst)
  match l with
  | .nat 0 => rfl
  | .nat (n + 1) => rfl
  | .str _ | .bytes _ => exact h _

theorem litN_congr {I' : Itp} {P : Name → Prop} (h : ∀ c, P c → I c = I' c) : ∀ n, litNat P (.nat n) → litN S I n = litN S I' n
  | 0, hn => by simp only [litN, h _ hn]
  | n + 1, hn => by
    have := litN_congr h n (by cases n <;> first | exact hn.1 | exact hn)
    simp only [litN, h _ hn.2, this]

theorem litV_congr {I' : Itp} {P : Name → Prop} (h : ∀ c, P c → I c = I' c) (l : Literal) (hl : litUses P l) : litV S I v l = litV S I' v l := by
  have h1 (l : Literal) (hl : l.expand.All (Used P (litNat P))) : val S I (fun | .nat n => litN S I n | _ => bot) v l.expand (fun _ => bot) .var =
      val S I' (fun | .nat n => litN S I' n | _ => bot) v l.expand (fun _ => bot) .var :=
    val_congr h (fun l hl => by cases l <;> first | exact litN_congr h _ hl | rfl) hl
  cases l with
  | nat n => exact litN_congr h n hl
  | str | bytes => exact h1 _ hl

/-- Values of terms that use old constants only. -/
theorem val_old {I' : Itp} {P : Name → Prop} (h : ∀ c, P c → I c = I' c) {t : Term} (ht : Uses P t) {ρ : Nat → D} {σ : Nat → Term} :
    val S I (litV S I v) v t ρ σ = val S I' (litV S I' v) v t ρ σ :=
  val_congr h (litV_congr h) ht

theorem cont_litV {J : D → Itp} (hJ : ∀ c ls, Cont fun X => J X c ls) (l : Literal) : Cont fun X => litV S (J X) v l := by
  have h1 (n : Nat) : Cont fun X => litN S (J X) n := by
    induction n with
    | zero => exact hJ _ _
    | succ n ih => exact cont_exists fun A => cont_and cont_const (cont_app (hJ _ _) ih)
  have h2 (l : Literal) : Cont fun X => val S (J X) (fun | .nat n => litN S (J X) n | _ => bot) v l.expand (fun _ => bot) .var :=
    val_cont_all hJ (fun l => by cases l <;> first | exact h1 _ | exact cont_const) fun _ => cont_const
  cases l with
  | nat n => exact h1 n
  | str | bytes => exact h2 _

/-! ### Signatures -/

/-- The terms of a signature are closed, with declared levels and constants. -/
structure SigOK (E : Sig) : Prop where
  closed : ClosedEnv E
  lev : EnvLev E
  const : ∀ c ∈ E.consts, Uses E.Has c.type
  eqn : ∀ q ∈ E.eqns, Uses E.Has q.lhs ∧ Uses E.Has q.rhs
  proj : ∀ p ∈ E.projections, E.Has p.typeName ∧ Uses E.Has p.type

theorem SigOK.at {E : Sig} (h : SigOK E) {M : Nat} : SigOK (E.at M) := ⟨h.closed.at, ⟨h.lev.1, h.lev.2, h.lev.3⟩, h.const, h.eqn, h.proj⟩
theorem Sig.at_mono {E : Sig} {M M' : Nat} (h : M ≤ M') : (E.at M).Le (E.at M') := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, h⟩

/-- A closed typed term over any context. -/
theorem J.anywhere {E : Sig} {n : Nat} {t t' A : Term} (hE : ClosedEnv E) (h : J E n [] t t' A) {Γ : Ctx} : J E n Γ t t' A := by
  have := h.ren hE (Γ := Γ) (σ := .var) nofun
  rwa [subst_var, subst_var, subst_var] at this

theorem Sig.Le.trans {E E' E'' : Sig} (h : E.Le E') (h' : E'.Le E'') : E.Le E'' :=
  ⟨fun c hc => h'.consts c (h.consts c hc), fun q hq => h'.eqns q (h.eqns q hq), fun p hp => h'.projections p (h.projections p hp), fun p hp => h'.prf p (h.prf p hp), h.ht.trans h'.ht, Nat.le_trans h.bud h'.bud⟩

theorem LvOK.le {E E' : Sig} (hE : E.Le E') {n : Nat} {c : Const} {ls : List Level} (h : LvOK E n c ls) : LvOK E' n c ls := ⟨h.1, h.2, hE.ht ▸ h.3.mono hE.bud⟩

def Sig.add (E : Sig) (cs : List Const) : Sig := { E with consts := E.consts ++ cs }

open Classical in
variable (S I v) in
/-- `I` with the constants `cs`, whose raw values are `G`. -/
noncomputable def over (cs : List Const) (G : Itp) : Itp := fun c ls =>
  if h : ∃ d ∈ cs, d.name = c then
    R S.ops (val S I (litV S I v) v (h.choose.type.instL ls) (fun _ => bot) .var) (G c ls) (S.cls (h.choose.type.instL ls) (.const c ls))
  else I c ls

/-- New constants with types over the old signature. -/
structure New (E : Sig) (cs : List Const) : Prop where
  new : ∀ c ∈ cs, ¬ E.Has c.name
  uniq : ∀ c ∈ cs, ∀ d ∈ cs, c.name = d.name → c = d
  ty : ∀ c ∈ cs, ∃ l, J (E.at (E.H.c c.name)) c.univs [] c.type c.type (.sort l)

variable {cs : List Const} {G : Itp}

theorem over_old (hc : New E cs) {c : Name} (h : E.Has c) : over S I v cs G c = I c := by
  funext ls; exact dite_eq_right fun ⟨d, h1, h2⟩ => hc.new d h1 (h2 ▸ h)

theorem over_new (hc : New E cs) {c : Const} (h : c ∈ cs) {ls : List Level} : over S I v cs G c.name ls =
    R S.ops (val S I (litV S I v) v (c.type.instL ls) (fun _ => bot) .var) (G c.name ls) (S.cls (c.type.instL ls) (.const c.name ls)) := by
  have h1 : ∃ d ∈ cs, d.name = c.name := ⟨c, h, rfl⟩
  have h2 : h1.choose = c := hc.uniq _ h1.choose_spec.1 _ h h1.choose_spec.2
  refine (dite_eq_left h1).trans ?_
  rw [h2]

theorem Sig.le_add : E.Le (E.add cs) := ⟨fun _ h => List.mem_append_left _ h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩

theorem New.facts (hE : SigOK E) (hc : New E cs) {c : Const} (h : c ∈ cs) : (∀ ls σ, (c.type.instL ls).subst σ = c.type.instL ls) ∧ LScoped c.univs c.type ∧ Uses E.Has c.type := by
  obtain ⟨l, h1⟩ := hc.ty c h
  exact ⟨fun ls => (below_instL.2 (h1.free hE.closed.at).1).closed, h1.levels.1, h1.uses.1⟩

theorem SigOK.add (hE : SigOK E) (hc : New E cs) : SigOK (E.add cs) := by
  have hh {c : Name} (h : E.Has c) : (E.add cs).Has c := let ⟨d, h1, h2⟩ := h; ⟨d, List.mem_append_left _ h1, h2⟩
  have up {t : Term} (h : Uses E.Has t) : Uses (E.add cs).Has t := h.mono fun _ => hh
  exact {
    closed := ⟨fun c h => (List.mem_append.1 h).elim (hE.closed.const c) fun h => (hc.facts hE h).1, hE.closed.eqn, hE.closed.proj, hE.closed.prf⟩
    lev := ⟨fun c h => (List.mem_append.1 h).elim (hE.lev.const c) fun h => (hc.facts hE h).2.1, hE.lev.eqn, hE.lev.proj⟩
    const := fun c h => (List.mem_append.1 h).elim (fun h => up (hE.const c h)) fun h => up (hc.facts hE h).2.2
    eqn := fun q h => ⟨up (hE.eqn q h).1, up (hE.eqn q h).2⟩
    proj := fun p h => ⟨hh (hE.proj p h).1, up (hE.proj p h).2⟩ }

theorem EnvOK.nil {ρ : Nat → D} {σ σ' : Nat → Term} : EnvOK S I L v [] ρ σ σ' := ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun⟩

/-- The type of a new constant at equal levels. -/
theorem New.at (hE : SigOK E) (hc : New E cs) {c : Const} (h : c ∈ cs) {ls ls' : List Level} (h1 : LvOK E n c ls) (h2 : LvOK E n c ls') (h3 : LevelsEquiv ls ls') :
    ∃ l, J E n [] (c.type.instL ls) (c.type.instL ls') (.sort l) :=
  let ⟨_, h4⟩ := hc.ty c h; ⟨_, h4.instL hE.closed hE.lev h1.1 h1.2 h2.2 h3 h1.3 trivial nofun⟩

/-- Any coherent raw values give values of the constants. -/
theorem IOK.over (hE : SigOK E) (hc : New E cs) (hS : Closed (E.add cs) S) (hI : IOK E S I (litV S I v) v)
    (h1 : ∀ c ∈ cs, ∀ ls, LvOK E n c ls → Coh (G c.name ls))
    (h2 : ∀ c ∈ cs, ∀ ls ls', LvOK E n c ls → LvOK E n c ls' → LevelsEquiv ls ls' → G c.name ls = G c.name ls') :
    IOK (E.add cs) S (Inj.over S I v cs G) (litV S (Inj.over S I v cs G) v) v := by
  have hS0 : Closed E S := hS.mono Sig.le_add
  have dn {c : Const} {ls : List Level} (h : LvOK (E.add cs) n c ls) : LvOK E n c ls := ⟨h.1, h.2, h.3⟩
  have hold : ∀ c, E.Has c → I c = Inj.over S I v cs G c := fun c h => (over_old hc h).symm
  have vo {t : Term} (h : Uses E.Has t) {ρ : Nat → D} {σ : Nat → Term} : val S I (litV S I v) v t ρ σ = val S (Inj.over S I v cs G) (litV S (Inj.over S I v cs G) v) v t ρ σ := val_old hold h
  have has {c : Const} (h : c ∈ E.consts) : E.Has c.name := ⟨c, h, rfl⟩
  constructor
  · intro c h ls ls' h3 hs' hq; have h3 := dn h3
    have h4 : LvOK E n c ls' := ⟨hq.len ▸ h3.1, hs', h3.3.equiv hq⟩
    rcases List.mem_append.1 h with h | h
    · rw [over_old hc (has h)]; exact hI.const_eq c h ls ls' h3 hs' hq
    · obtain ⟨l, h6⟩ := hc.at hE h h3 h4 hq
      have h7 := sound hS0 hI hE.closed h6 (ρ := fun _ => bot) (σ := .var) (σ' := .var) .nil
      have h8 := hS.sub (h6.mono Sig.le_add) (σ := .var) (σ' := .var) ⟨nofun, nofun, nofun⟩
      have h9 := hS.sub (.const (List.mem_append_right _ h) h3.1 h3.2 hs' hq h3.3 (h6.mono Sig.le_add)) (σ := .var) (σ' := .var) ⟨nofun, nofun, nofun⟩
      simp only [subst_var] at h8 h9
      rw [over_new hc h, over_new hc h, h7.eq, h2 c h ls ls' h3 h4 hq, ← Sys.cls_conv h8, Sys.cls_eq h9]
  · intro c h ls hl; have hl := dn hl
    rcases List.mem_append.1 h with h | h
    · rw [over_old hc (has h)]; exact hI.const_coh c h ls hl
    · obtain ⟨l, h6⟩ := hc.at hE h hl hl .rfl
      rw [over_new hc h]
      exact coh_R (sound hS0 hI hE.closed h6 (EnvOK.nil (σ' := .var))).coh (h1 c h ls hl)
  · intro c h ls hl ρ σ; have hl := dn hl
    rcases List.mem_append.1 h with h | h
    · rw [over_old hc (has h), ← vo (all_instL.2 (hE.const c h))]; exact hI.const_ty c h ls hl ρ σ
    · obtain ⟨l, h6⟩ := hc.at hE h hl hl .rfl
      have hcl := (hc.facts hE h).1 ls
      rw [over_new hc h, ← vo (all_instL.2 (hc.facts hE h).2.2), val_closed hcl (ρ' := fun _ => bot) (σ' := .var), hcl]
      exact R_idem (sound hS0 hI hE.closed h6 (EnvOK.nil (σ' := .var))).coh (h1 c h ls hl)
  · exact litV_expand
  · intro q hq ls hl hs hf ρ σ
    rw [← vo (all_instL.2 (hE.eqn q hq).1), ← vo (all_instL.2 (hE.eqn q hq).2)]
    exact hI.eqn q hq ls hl hs hf ρ σ
  · intro p hp ls as x s ρ σ
    rw [over_old hc (hE.proj p hp).1, ← vo (all_instL.2 (hE.proj p hp).2)]
    exact hI.proj p hp ls as x s ρ σ

/-! ### Least fixed points -/

def code (c : Name) (ls : List Level) (t : Tok) : Tok := .fn [] (fun u => u = .const c ls) t
def dec (X : D) : Itp := fun c ls t => X (code c ls t)
def enc (J : Itp) : D := fun s => ∃ c ls t, s = code c ls t ∧ J c ls t

theorem dec_enc {J : Itp} : dec (enc J) = J := by
  funext c ls; refine D.ext fun t => ⟨?_, fun h => ⟨c, ls, t, rfl, h⟩⟩
  rintro ⟨c', ls', t', h, h1⟩
  have h2 := (Tok.fn.inj h).2
  have h3 := (congrFun h2.1 (.const c ls)).mp rfl
  cases h3; exact h2.2 ▸ h1

theorem cont_chain {f : D → D} (hf : Cont f) {X : Nat → D} (hX : ∀ {i j}, i ≤ j → Sub (X i) (X j)) : f (fun t => ∃ k, X k t) = fun t => ∃ k, f (X k) t := D.ext fun t => by
  constructor
  · intro h
    obtain ⟨bs, h1, h2⟩ := (hf _ _).1 h
    obtain ⟨k, h3⟩ := fin_chain hX h1
    exact ⟨k, hf.mono h3 _ h2⟩
  · exact fun ⟨k, h⟩ => hf.mono (fun t ht => ⟨k, ht⟩) _ h

/-- `F` is finitary in the values of constants. -/
def ContI (F : Itp → D) : Prop := ∀ ⦃J : D → Itp⦄, (∀ c ls, Cont fun X => J X c ls) → Cont fun X => F (J X)

theorem ContI.dec {F : Itp → D} (h : ContI F) : Cont fun X => F (dec X) := h fun c ls => cont_read (g := code c ls)

theorem ContI.mono {F : Itp → D} (h : ContI F) {J J' : Itp} (hJ : ∀ c ls, Sub (J c ls) (J' c ls)) : Sub (F J) (F J') := by
  have := h.dec.mono (X := enc J) (Y := enc J') fun s ⟨c, ls, t, h1, h2⟩ => ⟨c, ls, t, h1, hJ c ls t h2⟩
  simpa only [dec_enc] using this

theorem ContI.chain {F : Itp → D} (h : ContI F) {J : Nat → Itp} (hJ : ∀ {i j}, i ≤ j → ∀ c ls, Sub (J i c ls) (J j c ls)) :
    F (fun c ls t => ∃ k, J k c ls t) = fun t => ∃ k, F (J k) t := by
  have h1 := cont_chain h.dec (X := fun k => enc (J k)) fun hij s ⟨c, ls, t, h1, h2⟩ => ⟨c, ls, t, h1, hJ hij c ls t h2⟩
  have h2 : Inj.dec (fun s => ∃ k, enc (J k) s) = fun c ls t => ∃ k, J k c ls t := by
    funext c ls; refine D.ext fun t => exists_congr fun k => ?_
    exact iff_of_eq (congrFun (congrFun (congrFun (dec_enc (J := J k)) c) ls) t)
  rw [h2] at h1
  rw [h1]
  exact D.ext fun t => exists_congr fun k => by rw [dec_enc]

/-- New constants get the least values with raw values `F`. -/
theorem extend (hE : SigOK E) (hc : New E cs) (hS : Closed (E.add cs) S) (hI : IOK E S I (litV S I v) v) {F : Itp → Itp} (hF : ∀ c ls, ContI fun J => F J c ls)
    (h1 : ∀ J, (∀ c, E.Has c → J c = I c) → IOK (E.add cs) S J (litV S J v) v → ∀ c ∈ cs, ∀ ls, LvOK E n c ls → Coh (F J c.name ls))
    (h2 : ∀ J, (∀ c, E.Has c → J c = I c) → IOK (E.add cs) S J (litV S J v) v → ∀ c ∈ cs, ∀ ls ls', LvOK E n c ls → LvOK E n c ls' → LevelsEquiv ls ls' →
      F J c.name ls = F J c.name ls') :
    ∃ J, (∀ c, E.Has c → J c = I c) ∧ IOK (E.add cs) S J (litV S J v) v ∧ ∀ c ∈ cs, ∀ ls,
      J c.name ls = R S.ops (val S J (litV S J v) v (c.type.instL ls) (fun _ => bot) .var) (F J c.name ls) (S.cls (c.type.instL ls) (.const c.name ls)) := by
  let Y : Nat → Itp := fun k => Nat.rec (Inj.over S I v cs fun _ _ => bot) (fun _ J => Inj.over S I v cs (F J)) k
  have hY (k : Nat) : IOK (E.add cs) S (Y k) (litV S (Y k) v) v := by
    induction k with
    | zero => exact hI.over hE hc hS (fun _ _ _ _ => coh_bot) fun _ _ _ _ _ _ _ => rfl
    | succ k ih =>
      have ho : ∀ c, E.Has c → Y k c = I c := fun c h => by cases k <;> exact over_old hc h
      exact hI.over hE hc hS (h1 _ ho ih) (h2 _ ho ih)
  have ho (k : Nat) : ∀ c, E.Has c → Y k c = I c := fun c h => by cases k <;> exact over_old hc h
  have mo {G G' : Itp} (h : ∀ c ls, Sub (G c ls) (G' c ls)) (c : Name) (ls : List Level) : Sub (Inj.over S I v cs G c ls) (Inj.over S I v cs G' c ls) := by
    unfold Inj.over
    split
    · exact cont_R.mono (fun _ h => h) (h c ls)
    · exact fun _ h => h
  have hs (k : Nat) : ∀ c ls, Sub (Y k c ls) (Y (k + 1) c ls) := by
    induction k with
    | zero => exact mo fun _ _ _ h => h.elim
    | succ k ih => exact mo fun c ls => (hF c ls).mono ih
  have hle {i j : Nat} (h : i ≤ j) : ∀ c ls, Sub (Y i c ls) (Y j c ls) := by
    induction h with
    | refl => exact fun _ _ _ h => h
    | step _ ih => exact fun c ls t h => hs _ c ls t (ih c ls t h)
  let J : Itp := fun c ls t => ∃ k, Y k c ls t
  have hFJ (c : Name) (ls : List Level) : F J c ls = fun t => ∃ k, F (Y k) c ls t := (hF c ls).chain hle
  have hJ : J = Inj.over S I v cs (F J) := by
    funext c ls
    by_cases h : ∃ d ∈ cs, d.name = c
    · obtain ⟨d, hd, rfl⟩ := h
      rw [over_new hc hd, hFJ, cont_chain (f := fun X => R S.ops _ X _) (cont_R cont_const cont_id) fun h => (hF _ _).mono (hle h)]
      refine D.ext fun t => ⟨fun ⟨k, h⟩ => ⟨k, ?_⟩, fun ⟨k, h⟩ => ⟨k + 1, ?_⟩⟩
      · have := hs k _ _ t h
        rwa [show Y (k + 1) = Inj.over S I v cs (F (Y k)) from rfl, over_new hc hd] at this
      · rwa [show Y (k + 1) = Inj.over S I v cs (F (Y k)) from rfl, over_new hc hd]
    · have e (G : Itp) : Inj.over S I v cs G c ls = I c ls := by unfold Inj.over; exact dite_eq_right h
      rw [e]
      refine D.ext fun t => ⟨fun ⟨k, h⟩ => ?_, fun h => ⟨0, ?_⟩⟩
      · cases k <;> exact e _ ▸ h
      · show Inj.over S I v cs (fun _ _ => bot) c ls t
        rw [e]; exact h
  have hJI : ∀ c, E.Has c → J c = I c := fun c h => by rw [hJ]; exact over_old hc h
  have hJ1 : IOK (E.add cs) S J (litV S J v) v := by
    rw [hJ]
    refine hI.over hE hc hS (fun c h ls hl => ?_) fun c h ls ls' hl hl' hq => ?_
    · rw [hFJ]; exact coh_union (fun h => (hF _ _).mono (hle h)) fun k => h1 _ (ho k) (hY k) c h ls hl
    · rw [hFJ, hFJ]; exact D.ext fun t => exists_congr fun k => by rw [h2 _ (ho k) (hY k) c h ls ls' hl hl' hq]
  refine ⟨J, hJI, hJ1, fun c h ls => ?_⟩
  rw [← val_old (fun c h => (hJI c h).symm) (all_instL.2 (hc.facts hE h).2.2)]
  refine Eq.trans ?_ (over_new hc h)
  rw [← hJ]
end
end Inj
