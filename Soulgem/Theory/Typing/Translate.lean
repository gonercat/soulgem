module

public import Soulgem.Theory.Typing.Raw
public import Metalean.Typing.Inversion
public import Metalean.Typing.Context
public import Metalean.Typing.InstLevel

/-! The translation of raw terms to the theory. A constant becomes a closed term. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ₁ ℓ₂ n m : Nat}

structure Interp (ζ : Sigs) (ℓ : Nat) where
  lv : Name → Level ℓ
  const : Name → List (Level ℓ) → Option (Expr ζ ℓ 0)
  lit : Literal → Option (Expr ζ ℓ 0)
  proj : Name → Bool

abbrev Val (ζ : Sigs) (ℓ n : Nat) := Nat × Tree → Option (Expr ζ ℓ n)

def Val.up (v : Val ζ ℓ n) : Val ζ ℓ (n + 1) := fun x => (v x).map Expr.wk

def upBv (bv : List (Expr ζ ℓ n)) : List (Expr ζ ℓ (n + 1)) :=
  .var (Fin.last n) :: bv.map Expr.wk

/-- `val` reads open variables, `bv` bound ones. -/
def go (I : Interp ζ ℓ) : {n : Nat} → Val ζ ℓ n → List (Expr ζ ℓ n) → Tree → Option (Expr ζ ℓ n)
  | _, val, _, .atom k A => val (k, A)
  | _, _, bv, .bvar i => bv[i]?
  | _, _, _, .sort l => some (.sort (l.eval I.lv))
  | _, _, _, .const c ls => (I.const c (ls.map (·.eval I.lv))).map (·.wkClosed)
  | _, _, _, .lit l => (I.lit l).map (·.wkClosed)
  | _, val, bv, .app f a => (go I val bv f).bind fun f' => (go I val bv a).map (.app f')
  | _, val, bv, .lam A b =>
    (go I val bv A).bind fun A' => (go I val.up (upBv bv) b).map (.lam A')
  | _, val, bv, .pi A b =>
    (go I val bv A).bind fun A' => (go I val.up (upBv bv) b).map (.forallE A')
  | _, val, bv, .letE A v b =>
    (go I val bv A).bind fun A' => (go I val bv v).bind fun v' =>
      (go I val.up (upBv bv) b).map (.letE A' v')
  | _, val, bv, .proj S i e => if I.proj S then (go I val bv e).map (.proj i) else none

theorem wkClosed_eq_rename (e : Expr ζ ℓ 0) : ∀ n, e.wkClosed (n := n) = e.rename (fun v => v.elim0)
  | 0 => by
    have : (fun v : Var 0 => (v.elim0 : Var 0)) = Ren.id := funext fun v => v.elim0
    rw [this, Expr.rename_id]; rfl
  | n + 1 => by
    rw [Expr.wkClosed, wkClosed_eq_rename e n, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1
    funext v
    exact v.elim0

theorem wkClosed_subst (e : Expr ζ ℓ 0) (σ : Subst ζ ℓ n m) :
    (e.wkClosed (n := n)).subst σ = e.wkClosed := by
  rw [wkClosed_eq_rename, wkClosed_eq_rename, Expr.rename_subst, ← Expr.subst_vars]
  congr 1
  funext v
  exact v.elim0

def Val.sub (v : Val ζ ℓ n) (σ : Subst ζ ℓ n m) : Val ζ ℓ m := fun x => (v x).map (·.subst σ)

theorem Val.up_sub (v : Val ζ ℓ n) (σ : Subst ζ ℓ n m) : (v.sub σ).up = v.up.sub σ.lift := by
  funext x
  simp [Val.up, Val.sub, Function.comp_def]

theorem upBv_sub (bv : List (Expr ζ ℓ n)) (σ : Subst ζ ℓ n m) :
    upBv (bv.map (·.subst σ)) = (upBv bv).map (·.subst σ.lift) := by
  simp [upBv, Function.comp_def]

theorem upBv_append (bv bv' : List (Expr ζ ℓ n)) :
    upBv (bv ++ bv') = upBv bv ++ bv'.map Expr.wk := by
  simp [upBv]

theorem go_subst (I : Interp ζ ℓ) (t : Tree) (val : Val ζ ℓ n) (bv : List (Expr ζ ℓ n))
    (σ : Subst ζ ℓ n m) :
    go I (val.sub σ) (bv.map (·.subst σ)) t = (go I val bv t).map (·.subst σ) := by
  induction t generalizing n m with
  | atom => rfl
  | bvar i => simp [go]
  | sort => rfl
  | const | lit =>
    simp only [go, Option.map_map]
    congr 1
    funext e
    exact (wkClosed_subst e σ).symm
  | app f a hf ha =>
    simp only [go, hf, ha]
    cases go I val bv f <;> cases go I val bv a <;> simp
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, hA, Val.up_sub, upBv_sub, hb]
    cases go I val bv A <;> cases go I val.up (upBv bv) b <;> simp
  | letE A v b hA hv hb =>
    simp only [go, hA, hv, Val.up_sub, upBv_sub, hb]
    cases go I val bv A <;> cases go I val bv v <;> cases go I val.up (upBv bv) b <;> simp
  | proj S i e he =>
    simp only [go, he]
    cases I.proj S <;> cases go I val bv e <;> simp

theorem go_wk (I : Interp ζ ℓ) (t : Tree) (val : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)) :
    go I val.up (bv.map Expr.wk) t = (go I val bv t).map Expr.wk := by
  have h := go_subst I t val bv Subst.wk
  have e : (fun e : Expr ζ ℓ n => e.subst Subst.wk) = Expr.wk := funext fun e => Expr.subst_wk e
  have hv : val.sub Subst.wk = val.up := by funext x; simp only [Val.sub, Val.up, e]
  rwa [hv, e] at h

theorem go_append (I : Interp ζ ℓ) (t : Tree) (val : Val ζ ℓ n) (bv bv' : List (Expr ζ ℓ n))
    (e : Expr ζ ℓ n) (h : go I val bv t = some e) : go I val (bv ++ bv') t = some e := by
  induction t generalizing n with
  | atom | sort | const | lit => exact h
  | bvar i =>
    simp only [go] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
  | app f a hf ha =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, rfl⟩ := h
    simp [go, hf _ _ _ _ h1, ha _ _ _ _ h2]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, b', h2, rfl⟩ := h
    simp [go, hA _ _ _ _ h1, upBv_append, hb _ _ _ _ h2]
  | letE A v b hA hv hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, b', h3, rfl⟩ := h
    simp [go, hA _ _ _ _ h1, hv _ _ _ _ h2, upBv_append, hb _ _ _ _ h3]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, e', h2, rfl⟩ := h
    simp [go, h1, he _ _ _ _ h2]

theorem go_instAt (I : Interp ζ ℓ) (a B : Tree) (val : Val ζ ℓ n) (a' : Expr ζ ℓ n)
    (bv₁ bv₂ : List (Expr ζ ℓ n)) (ha : go I val [] a = some a') :
    go I val (bv₁ ++ bv₂) (Tree.instAt a bv₁.length B) = go I val (bv₁ ++ a' :: bv₂) B := by
  have len : ∀ {n} (bv : List (Expr ζ ℓ n)), bv.length + 1 = (upBv bv).length := by
    intro n bv; simp [upBv]
  have wk : ∀ {n} (val : Val ζ ℓ n) a', go I val [] a = some a' →
      go I val.up [] a = some a'.wk := by
    intro n val a' h
    simpa [h] using go_wk I a val []
  induction B generalizing n with
  | atom | sort | const | lit => rfl
  | bvar i =>
    simp only [Tree.instAt]
    split
    · next h =>
      subst h
      have := go_append I a val [] (bv₁ ++ bv₂) a' ha
      rw [List.nil_append] at this
      simp [go, this]
    · split
      · next h1 h2 =>
        obtain ⟨j, rfl⟩ : ∃ j, i = bv₁.length + 1 + j := ⟨i - (bv₁.length + 1), by omega⟩
        simp only [go]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have e1 : bv₁.length + 1 + j - 1 - bv₁.length = j := by omega
        have e2 : bv₁.length + 1 + j - bv₁.length = j + 1 := by omega
        rw [e1, e2, List.getElem?_cons_succ]
      · next h1 h2 =>
        simp only [go]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | app f x hf hx => simp only [Tree.instAt, go, hf _ _ _ _ ha, hx _ _ _ _ ha]
  | lam A b hA hb | pi A b hA hb =>
    simp only [Tree.instAt, go, hA _ _ _ _ ha, upBv_append, len, hb _ _ _ _ (wk _ _ ha),
      List.map_cons]
  | letE A v b hA hv hb =>
    simp only [Tree.instAt, go, hA _ _ _ _ ha, hv _ _ _ _ ha, upBv_append, len,
      hb _ _ _ _ (wk _ _ ha), List.map_cons]
  | proj S i e he => simp only [Tree.instAt, go, he _ _ _ _ ha]

theorem go_inst (I : Interp ζ ℓ) (a B : Tree) (val : Val ζ ℓ n) (a' : Expr ζ ℓ n)
    (B' : Expr ζ ℓ (n + 1)) (ha : go I val [] a = some a')
    (hB : go I val.up (upBv []) B = some B') : go I val [] (B.inst a) = some (B'.inst a') := by
  have h1 := go_instAt I a B val a' [] [] ha
  have h2 := go_subst I B val.up (upBv []) (Subst.id.extend a')
  have e : val.up.sub (Subst.id.extend a') = val := by
    funext x
    cases h : val x <;> simp [Val.up, Val.sub, h, Expr.wk_subst_extend]
  rw [e, hB] at h2
  simp only [upBv, List.map_nil, List.map_cons, Expr.subst, Subst.extend_last] at h2
  simpa [Tree.inst, h2, Expr.inst] using h1

theorem Val.up_congr {v₁ v₂ : Val ζ ℓ n} {S : Set (Nat × Tree)} (h : ∀ x ∈ S, v₁ x = v₂ x) :
    ∀ x ∈ S, v₁.up x = v₂.up x := fun x hx => by simp [Val.up, h x hx]

theorem go_congr (I : Interp ζ ℓ) (t : Tree) (v₁ v₂ : Val ζ ℓ n) (bv : List (Expr ζ ℓ n))
    (h : ∀ x ∈ t.atoms, v₁ x = v₂ x) : go I v₁ bv t = go I v₂ bv t := by
  induction t generalizing n with
  | atom k A => exact h _ (by simp [Tree.atoms])
  | bvar | sort | const | lit => rfl
  | app f a hf ha =>
    simp only [go, hf v₁ v₂ bv fun x hx => h x (by simp [Tree.atoms, hx]),
      ha v₁ v₂ bv fun x hx => h x (by simp [Tree.atoms, hx])]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, hA v₁ v₂ bv fun x hx => h x (by simp [Tree.atoms, hx]),
      hb _ _ (upBv bv) (Val.up_congr fun x hx => h x (by simp [Tree.atoms, hx]))]
  | letE A v b hA hv hb =>
    simp only [go, hA v₁ v₂ bv fun x hx => h x (by simp [Tree.atoms, hx]),
      hv v₁ v₂ bv fun x hx => h x (by simp [Tree.atoms, hx]),
      hb _ _ (upBv bv) (Val.up_congr fun x hx => h x (by simp [Tree.atoms, hx]))]
  | proj S i e he => simp only [go, he v₁ v₂ bv h]

abbrev noVal : Val ζ ℓ n := fun _ => none

theorem noVal_up : (noVal : Val ζ ℓ n).up = noVal := rfl

theorem atoms_of_go (I : Interp ζ ℓ) (t : Tree) (bv : List (Expr ζ ℓ n)) (e : Expr ζ ℓ n)
    (h : go I noVal bv t = some e) : t.atoms = ∅ := by
  induction t generalizing n with
  | atom => simp [go] at h
  | bvar | sort | const | lit => rfl
  | app f a hf ha =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, rfl⟩ := h
    simp [Tree.atoms, hf _ _ h1, ha _ _ h2]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, b', h2, rfl⟩ := h
    simp [Tree.atoms, hA _ _ h1, hb _ _ h2]
  | letE A v b hA hv hb =>
    simp only [go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, b', h3, rfl⟩ := h
    simp [Tree.atoms, hA _ _ h1, hv _ _ h2, hb _ _ h3]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, e', h2, rfl⟩ := h
    simp [Tree.atoms, he _ _ h2]

theorem go_closed (I : Interp ζ ℓ) (t : Tree) (val : Val ζ ℓ n) (e : Expr ζ ℓ 0)
    (h : go I noVal [] t = some e) : go I val [] t = some e.wkClosed := by
  let σ : Subst ζ ℓ 0 n := fun v => v.elim0
  have h1 := go_subst I t noVal [] σ
  rw [h] at h1
  rw [go_congr I t val (Val.sub noVal σ) [] (by simp [atoms_of_go I t [] e h])]
  have h2 := wkClosed_subst e σ
  simp only [Expr.wkClosed] at h2
  simpa [h2] using h1

structure Transport (pre : Sigs.Prefix ζ₁ ζ₂) (ps : List Name) (ls : List RawLevel)
    (σ : Param ℓ₁ → Level ℓ₂) (I₁ : Interp ζ₁ ℓ₁) (I₂ : Interp ζ₂ ℓ₂) : Prop where
  lv : ∀ l : RawLevel, l.levelsIn ps → (l.subst ps ls).eval I₂.lv = (l.eval I₁.lv){σ}
  const : ∀ c us e, I₁.const c us = some e →
    I₂.const c (us.map fun u => u{σ}) = some (e.map pre){σ}
  lit : ∀ l e, I₁.lit l = some e → I₂.lit l = some (e.map pre){σ}
  proj : ∀ S, I₁.proj S → I₂.proj S

theorem go_transport {pre : Sigs.Prefix ζ₁ ζ₂} {ps : List Name} {ls : List RawLevel}
    {σ : Param ℓ₁ → Level ℓ₂} {I₁ : Interp ζ₁ ℓ₁} {I₂ : Interp ζ₂ ℓ₂}
    (T : Transport pre ps ls σ I₁ I₂) (t : Tree) (bv : List (Expr ζ₁ ℓ₁ n)) (e : Expr ζ₁ ℓ₁ n)
    (hl : t.levelsIn ps) (h : go I₁ noVal bv t = some e) :
    go I₂ noVal (bv.map fun x => (x.map pre){σ}) (t.instL ps ls) = some (e.map pre){σ} := by
  have ub : ∀ {n} (bv : List (Expr ζ₁ ℓ₁ n)), (upBv bv).map (fun x => (x.map pre){σ}) =
      upBv (bv.map fun x => (x.map pre){σ}) := by
    intro n bv
    simp [upBv, Function.comp_def]
  induction t generalizing n with
  | atom => simp [go] at h
  | bvar i =>
    simp only [go] at h
    simp [Tree.instL, go, h]
  | sort l =>
    simp only [go, Option.some.injEq] at h
    subst h
    simp only [Tree.levelsIn] at hl
    simp [Tree.instL, go, T.lv l hl]
  | const c us =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, rfl⟩ := h
    simp only [Tree.levelsIn, List.all_eq_true] at hl
    have hu : (us.map (·.subst ps ls)).map (·.eval I₂.lv) =
        (us.map (·.eval I₁.lv)).map fun u => u{σ} := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun u hu => T.lv u (hl u hu)
    simp only [Tree.instL, go]
    rw [hu, T.const c _ _ h1]
    simp
  | lit l =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, rfl⟩ := h
    simp [Tree.instL, go, T.lit l _ h1]
  | app f a hf ha =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, rfl⟩ := h
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    simp [Tree.instL, go, hf _ _ hl.1 h1, ha _ _ hl.2 h2]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, b', h2, rfl⟩ := h
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    have h3 := hb _ _ hl.2 h2
    rw [ub] at h3
    simp [Tree.instL, go, noVal_up, hA _ _ hl.1 h1, h3]
  | letE A v b hA hv hb =>
    simp only [go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, b', h3, rfl⟩ := h
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    have h4 := hb _ _ hl.2 h3
    rw [ub] at h4
    simp [Tree.instL, go, noVal_up, hA _ _ hl.1.1 h1, hv _ _ hl.1.2 h2, h4]
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, e', h2, rfl⟩ := h
    simp only [Tree.levelsIn] at hl
    simp [Tree.instL, go, T.proj S h1, he _ _ hl h2]
    rfl

abbrev Place := Name → Option Nat

structure Blocks (Φ : Table) where
  entry : {ζ : Sigs} → Env ζ → Place → Name → RawBlock → Option (Σ ι, Inductive ζ ι)
  term : {ζ : Sigs} → Env ζ → {ι : IndSig} → Head ζ (.inductive ι) → RawBlock → Name →
    Option (Σ nl, Expr ζ nl 0)

structure Blocks.Lawful {Φ : Table} (B : Blocks Φ) : Prop where
  term_map : ∀ {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) b c x, B.term E₁ η b c = some x →
    B.term E₂ (η.map pre.sigs) b c = some ⟨x.1, x.2.map pre.sigs⟩
  entry_consts : ∀ {ζ : Sigs} (E : Env ζ) pl c b r, B.entry E pl c b = some r →
    ∀ a ∈ (RawDecl.block b).consts Φ, a ≠ c → (pl a).isSome

def quotTerm (E : Env ζ) (η : Head ζ .init_quot) (c : Name) : Option (Σ nl, Expr ζ nl 0) :=
  if c = `Quot then
    some ⟨1, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0))
      (.quot η (.param 0) (.var 0) (.var 1)))⟩
  else if c = `Quot.mk then
    some ⟨1, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0)) (.lam (.var 0)
      (.quotMk η (.param 0) (.var 0) (.var 1) (.var 2))))⟩
  else if c = `Quot.lift then
    some ⟨2, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0)) (.lam (.sort (.param 1))
      (.lam (.forallE (.var 0) (.var 2))
        (.lam (Quot.compatType (E.get η).eqHead (.param 1) (.var 0) (.var 1) (.var 2) (.var 3))
          (.lam (.quot η (.param 0) (.var 0) (.var 1))
            (.quotLift η (.param 0) (.param 1) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
              (.var 5)))))))⟩
  else if c = `Quot.ind then
    some ⟨1, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0))
      (.lam (Quot.motiveType η (.param 0) (.var 0) (.var 1))
        (.lam (Quot.minorType η (.param 0) (.var 0) (.var 1) (.var 2))
          (.lam (.quot η (.param 0) (.var 0) (.var 1))
            (.quotInd η (.param 0) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))))))⟩
  else none

theorem quotTerm_map {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) (η : Head ζ₁ .init_quot)
    (c : Name) (x) (h : quotTerm E₁ η c = some x) :
    quotTerm E₂ (η.map pre.sigs) c = some ⟨x.1, x.2.map pre.sigs⟩ := by
  unfold quotTerm at h ⊢
  split at h
  · cases h; simp [*]
  split at h
  · cases h; simp [*]
  split at h
  · cases h
    simp [*, Env.get_map pre, Entry.eqHead_map]
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · exact Fin.cases rfl (fun k => Fin.cases rfl (fun j => j.elim0) k) i
    · exact Fin.cases rfl (fun j => j.elim0) i
  split at h
  · cases h; simp [*]
  · cases h

variable {Φ : Table} (B : Blocks Φ)

def headTerm (E : Env ζ) (c : Name) : (x : Σ sig, Head ζ sig) → Option (Σ nl, Expr ζ nl 0)
  | ⟨.const _ nl, η⟩ => if Φ.home c = c then some ⟨nl, .const η .param⟩ else none
  | ⟨.inductive _, η⟩ =>
    match Φ.decl (Φ.home c) with
    | some (.block b) => B.term E η b c
    | _ => none
  | ⟨.init_quot, η⟩ => quotTerm E η c

def argLevels {k : Nat} (ls : List (Level ℓ)) (h : ls.length = k) : Param k → Level ℓ :=
  fun j => ls[j.val]'(by have := j.isLt; omega)

def rawLevels {k : Nat} (lv : Name → Level ℓ) (ls : List RawLevel) (h : ls.length = k) :
    Param k → Level ℓ :=
  fun j => (ls[j.val]'(by have := j.isLt; omega)).eval lv

theorem argLevels_map {k : Nat} (lv : Name → Level ℓ) (ls : List RawLevel) (h : ls.length = k) :
    argLevels (ls.map (·.eval lv)) (by simpa using h) = rawLevels lv ls h := by
  funext j; simp [argLevels, rawLevels]

def atLevels (ls : List (Level ℓ)) (x : Σ nl, Expr ζ nl 0) : Option (Expr ζ ℓ 0) :=
  if h : ls.length = x.1 then some x.2{argLevels ls h} else none

def trConst (E : Env ζ) (pl : Place) (c : Name) (ls : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  (pl (Φ.home c)).bind fun i => (ζ.lookup i).bind fun x => (headTerm B E c x).bind (atLevels ls)

def canProj (Φ : Table) (pl : Place) (S : Name) : Bool :=
  (pl (Φ.home S)).isSome && Φ.projects S

theorem canProj_declared {Φ : Table} {pl : Place} {S : Name} (h : canProj Φ pl S) :
    (pl (Φ.home S)).isSome :=
  (Bool.and_eq_true_iff.mp h).1

def bareInterp (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) : Interp ζ ℓ where
  lv := lv
  const := trConst B E pl
  lit := fun _ => none
  proj := canProj Φ pl

def trLit (E : Env ζ) (pl : Place) (l : Literal) : Option (Expr ζ 0 0) :=
  if (Φ.expand l).levelsIn [] then
    go (bareInterp B E pl fun _ => .zero) noVal [] (Φ.expand l)
  else none

def interp (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) : Interp ζ ℓ where
  lv := lv
  const := trConst B E pl
  lit := fun l => (trLit B E pl l).map fun e => e{(fun p => p.elim0 : Param 0 → Level ℓ)}
  proj := canProj Φ pl

def ownLevel (ps : List Name) (u : Name) : Level ps.length :=
  if h : ps.idxOf u < ps.length then .param ⟨ps.idxOf u, h⟩ else .zero

/-- A term of a record: no free variable, no loose index, no undeclared or repeated level parameter. -/
def trClosed (E : Env ζ) (pl : Place) (ps : List Name) (t : Tree) : Option (Expr ζ ps.length 0) :=
  if t.levelsIn ps ∧ ps.Nodup then go (interp B E pl (ownLevel ps)) noVal [] t else none

open Classical in
noncomputable def eqEntry (Φ : Table) (pl : Place) : Option (Head ζ (.inductive Eq.sig)) :=
  (pl (Φ.home `Eq)).bind fun i => (ζ.lookup i).bind fun x =>
    if h : x.1 = .inductive Eq.sig then some (h ▸ x.2) else none

open Classical in
noncomputable def trEntry (E : Env ζ) (pl : Place) (c : Name) : RawDecl → Option (Σ sig, Entry ζ sig)
  | .axiom ps A => (trClosed B E pl ps A).map fun A' => ⟨_, .axiom A'⟩
  | .opaque ps A | .thm ps A => (trClosed B E pl ps A).map fun A' => ⟨_, .opaque A'⟩
  | .def ps A v => (trClosed B E pl ps A).bind fun A' =>
      (trClosed B E pl ps v).map fun v' => ⟨_, .def A' v'⟩
  | .block b => if b.LevelsOK then (B.entry E pl c b).map fun x => ⟨_, .inductive x.2⟩ else none
  | .quot => (eqEntry Φ pl).map fun η => ⟨_, .quot η Φ.version.legacy⟩

variable {B}

theorem headTerm_map (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) (c : Name)
    (sig : Sig) (η : Head ζ₁ sig) (y) (h : headTerm B E₁ c ⟨sig, η⟩ = some y) :
    headTerm B E₂ c ⟨sig, η.map pre.sigs⟩ = some ⟨y.1, y.2.map pre.sigs⟩ := by
  cases sig with
  | const kind nl =>
    simp only [headTerm] at h ⊢
    split at h
    · cases h; simp [*]
    · cases h
  | «inductive» ι =>
    simp only [headTerm] at h ⊢
    split at h
    · exact hB.term_map pre η _ c y h
    · cases h
  | «init_quot» => exact quotTerm_map pre η c y h

theorem atLevels_transport (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Param ℓ₁ → Level ℓ₂)
    (us : List (Level ℓ₁)) (y : Σ nl, Expr ζ₁ nl 0) (e) (h : atLevels us y = some e) :
    atLevels (us.map fun u => u{σ}) ⟨y.1, y.2.map pre⟩ = some (e.map pre){σ} := by
  unfold atLevels at h ⊢
  split at h
  · next hl =>
    cases h
    have : (us.map fun u => u{σ}).length = y.1 := by simpa using hl
    rw [dite_eq_left this, Expr.map_instL, Expr.instL_instL]
    congr 2
    funext j
    simp [argLevels]
  · cases h

theorem trConst_transport (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) (σ : Param ℓ₁ → Level ℓ₂)
    (c : Name) (us : List (Level ℓ₁)) (e) (h : trConst B E₁ pl₁ c us = some e) :
    trConst B E₂ pl₂ c (us.map fun u => u{σ}) = some (e.map pre.sigs){σ} := by
  unfold trConst at h ⊢
  simp only [Option.bind_eq_some_iff] at h ⊢
  obtain ⟨i, h1, ⟨sig, η⟩, h2, y, h3, h4⟩ := h
  exact ⟨i, hp _ _ h1, _, Sigs.lookup_map pre.sigs h2, _, headTerm_map hB pre c sig η y h3,
    atLevels_transport pre.sigs σ us y e h4⟩

theorem canProj_mono {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) (S : Name)
    (h : canProj Φ pl₁ S) : canProj Φ pl₂ S := by
  obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  simp [canProj, hp _ _ hk, h']

theorem RawLevel.subst_nil (l : RawLevel) : l.subst [] [] = l := by
  induction l <;> simp_all [RawLevel.subst]

theorem Tree.instL_nil (t : Tree) : t.instL [] [] = t := by
  induction t <;> simp_all [Tree.instL, RawLevel.subst_nil]

theorem trLit_mono (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) (l : Literal) (e)
    (h : trLit B E₁ pl₁ l = some e) : trLit B E₂ pl₂ l = some (e.map pre.sigs) := by
  unfold trLit at h ⊢
  split at h
  · next hl =>
    rw [ite_eq_left hl]
    have T : Transport pre.sigs [] [] (Level.param : Param 0 → Level 0)
        (bareInterp B E₁ pl₁ fun _ => .zero) (bareInterp B E₂ pl₂ fun _ => .zero) :=
      ⟨fun l _ => by simp [RawLevel.subst_nil, bareInterp],
        fun c us e h => trConst_transport hB pre hp _ c us e h,
        fun l e h => by simp [bareInterp] at h, canProj_mono hp⟩
    simpa [Tree.instL_nil] using go_transport T _ [] e hl h
  · cases h

theorem eval_subst {ps : List Name} {ls : List RawLevel} (hl : ls.length = ps.length)
    (lv : Name → Level ℓ) (l : RawLevel) (h : l.levelsIn ps) :
    (l.subst ps ls).eval lv =
      (l.eval (ownLevel ps)){rawLevels lv ls hl} := by
  induction l with
  | zero => simp [RawLevel.subst, RawLevel.eval]
  | succ a ih => simp [RawLevel.subst, RawLevel.eval, ih h]
  | max a b iha ihb | imax a b iha ihb =>
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at h
    simp [RawLevel.subst, RawLevel.eval, iha h.1, ihb h.2]
  | param u =>
    simp only [RawLevel.levelsIn, decide_eq_true_eq] at h
    have h1 := List.idxOf_lt_length_iff.mpr h
    simp [RawLevel.subst, RawLevel.eval, ownLevel, rawLevels, h1, hl]

theorem trClosed_use (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) {ps : List Name}
    {ls : List RawLevel} (hl : ls.length = ps.length) (lv : Name → Level ℓ) (val : Val ζ₂ ℓ n)
    (t : Tree) (e) (h : trClosed B E₁ pl₁ ps t = some e) :
    go (interp B E₂ pl₂ lv) val [] (t.instL ps ls) =
      some ((e.map pre.sigs){rawLevels lv ls hl}).wkClosed := by
  unfold trClosed at h
  split at h
  · next hi =>
    have T : Transport pre.sigs ps ls (rawLevels lv ls hl)
        (interp B E₁ pl₁ (ownLevel ps)) (interp B E₂ pl₂ lv) := by
      refine ⟨fun l h => eval_subst hl lv l h, fun c us e h => trConst_transport hB pre hp _ c us e h,
        fun l e h => ?_, canProj_mono hp⟩
      simp only [interp, Option.map_eq_some_iff] at h ⊢
      obtain ⟨e', h1, rfl⟩ := h
      refine ⟨_, trLit_mono hB pre hp l e' h1, ?_⟩
      rw [Expr.map_instL, Expr.instL_instL]
      congr 1
      funext p
      exact p.elim0
    exact go_closed _ _ val _ (go_transport T t [] e hi.1 h)
  · cases h

theorem trConst_declared {E : Env ζ} {pl : Place} {c : Name} {ls : List (Level ℓ)} {e}
    (h : trConst B E pl c ls = some e) : (pl (Φ.home c)).isSome := by
  unfold trConst at h
  obtain ⟨i, h1, _⟩ := Option.bind_eq_some_iff.mp h
  simp [h1]

theorem consts_of_go {I : Interp ζ ℓ} {S : Tree → Set Name} {P : Name → Prop}
    (hS : ∀ t, S t = match t with
      | .atom _ A => S A
      | .bvar _ | .sort _ => ∅
      | .const c ls => S (.const c ls)
      | .app f a => S f ∪ S a
      | .lam A b | .pi A b => S A ∪ S b
      | .letE A v b => S A ∪ S v ∪ S b
      | .proj T i e => S (.proj T i (.bvar 0)) ∪ S e
      | .lit l => S (.lit l))
    (hc : ∀ c ls us e, I.const c us = some e → ∀ a ∈ S (.const c ls), P a)
    (hl : ∀ l e, I.lit l = some e → ∀ a ∈ S (.lit l), P a)
    (hp : ∀ T i, I.proj T → ∀ a ∈ S (.proj T i (.bvar 0)), P a) (t : Tree)
    (bv : List (Expr ζ ℓ n)) (e) (h : go I noVal bv t = some e) : ∀ a ∈ S t, P a := by
  induction t generalizing n with
  | atom => simp [go] at h
  | bvar | sort => rw [hS]; simp
  | const c ls =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, _⟩ := h
    exact hc c ls _ _ h1
  | lit l =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, _⟩ := h
    exact hl l _ h1
  | app f a hf ha =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, rfl⟩ := h
    rw [hS]
    rintro x (hx | hx)
    · exact hf _ _ h1 x hx
    · exact ha _ _ h2 x hx
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, b', h2, rfl⟩ := h
    rw [hS]
    rintro x (hx | hx)
    · exact hA _ _ h1 x hx
    · exact hb _ _ h2 x hx
  | letE A v b hA hv hb =>
    simp only [go, noVal_up, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, b', h3, rfl⟩ := h
    rw [hS]
    rintro x ((hx | hx) | hx)
    · exact hA _ _ h1 x hx
    · exact hv _ _ h2 x hx
    · exact hb _ _ h3 x hx
  | proj T i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, e', h2, rfl⟩ := h
    rw [hS]
    rintro x (hx | hx)
    · exact hp _ _ h1 x hx
    · exact he _ _ h2 x hx

theorem names_declared (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) (t : Tree)
    (bv : List (Expr ζ ℓ n)) (e) (h : go (bareInterp B E pl lv) noVal bv t = some e) :
    ∀ a ∈ t.names, (pl (Φ.home a)).isSome := by
  refine consts_of_go (fun t => ?_) ?_ ?_ ?_ t bv e h
  · cases t <;> simp [Tree.names]
  · rintro c ls us e h a rfl; exact trConst_declared h
  · intro l e h; simp [bareInterp] at h
  · intro T i h a ha
    simp only [Tree.names, Set.union_empty] at ha
    cases ha; exact canProj_declared h

theorem consts_declared (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) (t : Tree)
    (bv : List (Expr ζ ℓ n)) (e) (h : go (interp B E pl lv) noVal bv t = some e) :
    ∀ a ∈ t.consts Φ, (pl a).isSome := by
  refine consts_of_go (S := Tree.consts Φ) (fun t => ?_) ?_ ?_ ?_ t bv e h
  · cases t <;> simp [Tree.consts]
  · rintro c ls us e h a rfl; exact trConst_declared h
  · rintro l e h a ⟨x, hx, rfl⟩
    simp only [interp, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, _⟩ := h
    unfold trLit at h1
    split at h1
    · exact names_declared E pl _ _ [] e' h1 x hx
    · cases h1
  · intro T i h a ha
    simp only [Tree.consts, Set.union_empty] at ha
    cases ha; exact canProj_declared h

theorem trClosed_declared {E : Env ζ} {pl : Place} {ps : List Name} {t : Tree} {e}
    (h : trClosed B E pl ps t = some e) : ∀ a ∈ t.consts Φ, (pl a).isSome := by
  unfold trClosed at h
  split at h
  · exact consts_declared E pl _ t [] e h
  · cases h

theorem trEntry_consts (hB : B.Lawful) (E : Env ζ) (pl : Place) (c : Name) (d : RawDecl) (r)
    (h : trEntry B E pl c d = some r) : ∀ a ∈ d.consts Φ, a ≠ c → (pl a).isSome := by
  intro a ha hac
  cases d with
  | «axiom» ps A | «opaque» ps A | thm ps A =>
    simp only [trEntry, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, _⟩ := h
    exact trClosed_declared h1 a ha
  | «def» ps A v =>
    simp only [trEntry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h1, v', h2, _⟩ := h
    rcases ha with ha | ha
    · exact trClosed_declared h1 a ha
    · exact trClosed_declared h2 a ha
  | block b =>
    simp only [trEntry] at h
    split at h
    · obtain ⟨x, h1, _⟩ := Option.map_eq_some_iff.mp h
      exact hB.entry_consts E pl c b x h1 a ha hac
    · cases h
  | quot =>
    simp only [trEntry, eqEntry, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨i, h1, _⟩, _⟩ := h
    cases ha
    simp [h1]

end Soulgem
