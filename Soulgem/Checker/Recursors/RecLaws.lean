module

public import Soulgem.Checker.Evaluate.Spine
public import Soulgem.Checker.Equality.Ext
public import Soulgem.Theory.Blocks.TheBlocks
public import Soulgem.Theory.Blocks.BlockStruct
public import Soulgem.Theory.Typing.Quot

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {w : World B}

def Tree.strip : Nat → Tree → Option Tree
  | 0, t => some t
  | n + 1, .pi _ b => b.strip n
  | _ + 1, _ => none

def Tree.env (us : List Tree) (ρ : Nat → Tree) : Nat → Tree := us.foldl (fun ρ u => Tree.push u ρ) ρ

def Tree.none : Nat → Tree := fun _ => .sort .zero

theorem Tree.none_closed (j : Nat) : (Tree.none j).Closed := fun _ h => h

theorem Tree.strip_instL (ps ls) : ∀ {k : Nat} {t r : Tree}, t.strip k = some r →
    (t.instL ps ls).strip k = some (r.instL ps ls)
  | 0, _, _, h => by cases h; rfl
  | k + 1, .pi A b, _, h => Tree.strip_instL (k := k) (t := b) ps ls h

theorem World.HasType.app_of {f a A C : Tree} (h : w.HasType f (.pi A C)) (hg : w.Good (.app f a)) :
    w.HasType a A ∧ w.HasType (.app f a) (C.inst a) := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨f', P, e1, e2, h3⟩ := h
  obtain ⟨e, T, he, hT⟩ := hg.2
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨f₂, e3, a', e4, rfl⟩ := he
  have : some f' = some f₂ := e1.symm.trans e3
  cases this
  obtain ⟨A₁, C', e5, rfl, e6⟩ := World.tr_pi e2
  obtain ⟨D, C₀, hf, ha, _⟩ := hT.app_inv
  have ha' := (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf h3)).1.conv ha
  refine ⟨⟨a', A₁, e4, e5, ha'⟩, .app f' a', C'.inst a', ?_, go_inst _ a C w.val a' C' e4 e6, h3.app ha'⟩
  simp only [World.tr] at e1
  simp [World.tr, go, e1, e4]

theorem World.HasType.spine {ts : List Tree} : ∀ {f P Q : Tree} {ρ : Nat → Tree}, w.HasType f (P.close ρ 0) →
    w.Good (f.apps ts) → P.strip ts.length = some Q → (∀ j, (ρ j).Closed) → (∀ t ∈ ts, t.Closed) →
    w.HasType (f.apps ts) (Q.close (Tree.env ts ρ) 0) := by
  induction ts with
  | nil => intro f P Q ρ h _ e _ _; cases e; exact h
  | cons a ts ih =>
    intro f P Q ρ h hg e c1 c2
    cases P with
    | pi A b =>
      have h1 := (World.HasType.app_of (A := A.close ρ 0) (C := b.close ρ 1) h
        (World.Good.head (f := .app f a) hg)).2
      rw [Tree.inst_close c1] at h1
      exact ih h1 hg e (closed_push (c2 a (.head _)) c1) fun t ht => c2 t (.tail _ ht)
    | _ => cases e

theorem World.HasType.arg {f P D C e : Tree} {ts : List Tree} (h : w.HasType f P) (cP : P.Closed)
    (hg : w.Good (f.apps (ts ++ [e]))) (hs : P.strip ts.length = some (.pi D C)) (c : ∀ t ∈ ts, t.Closed) :
    w.HasType e (D.close (Tree.env ts Tree.none) 0) := by
  have e1 : f.apps (ts ++ [e]) = .app (f.apps ts) e := by simp [Tree.apps]
  rw [e1] at hg
  have h : w.HasType f (P.close Tree.none 0) := by rwa [Tree.close_closed _ P 0 fun j hj => absurd hj (cP j)]
  exact (World.HasType.app_of (h.spine hg.app.1 hs Tree.none_closed c) hg).1

structure IsCtor (Φ : Table) (S : Name) (b : RawBlock) (t : IndType) (k : Ctor) : Prop where
  decl : Φ.decl (Φ.home S) = some (.block b)
  type : t ∈ b.types
  name : t.name = S
  ctor : k ∈ b.ctors
  induct : k.induct = S

structure Blocks.Elim (B : Blocks Φ) : Prop where
  laws : B.Laws
  levels : ∀ (w : World B) c ls ps A b, Φ.decl (Φ.home c) = some (.block b) → Φ.typeOf c = some (ps, A) →
    w.Good (.const c ls) → ls.length = ps.length
  kLike : ∀ {S b t k}, IsCtor Φ S b t k → t.KLike b → ∀ (w : World B) {ls : List RawLevel}
    {as : List Tree}, w.Sat (.apps (.const S ls) as) → ∀ {A}, w.tr (.apps (.const S ls) as) = some A →
    w.env[w.Γ] ⊢ A typ → w.env[w.Γ] ⊢ A : .prop ∧ w.IsTyped (.apps (.const k.name ls) (as.take b.nparams))
  eta : ∀ {S b t k}, IsCtor Φ S b t k → t.HasEta b → ∀ (w : World B) {ls : List RawLevel}
    {ps : List Tree}, w.Sat (.apps (.const S ls) ps) → ∀ {A}, w.tr (.apps (.const S ls) ps) = some A →
    w.env[w.Γ] ⊢ A typ → canProj Φ w.place S ∧ ∃ m, w.tr (.apps (.const k.name ls) ps) = some m ∧
      ∀ a, w.env[w.Γ] ⊢ a : A → w.env[w.Γ] ⊢ a ≡ m.chain a k.nfields : A
  struct : ∀ {S b t k}, IsCtor Φ S b t k → t.HasEta b → ∀ (w : World B) {ls : List RawLevel}
    {as : List Tree}, w.Sat (.apps (.const S ls) as) → w.StructAt S k.nfields (.apps (.const S ls) as)

theorem canProj_of {S : Name} {b : RawBlock} {t : IndType} {k : Ctor} (h : IsCtor Φ S b t k) (hp : t.flags.projects)
    {pl : Place} (hS : (pl (Φ.home S)).isSome) : canProj Φ pl S := by
  simp only [canProj, hS, Table.projects, h.decl, Bool.true_and, List.any_eq_true]
  exact ⟨t, h.type, by simp [h.name, hp]⟩

theorem theBlocks_elim (hP : Φ.NoAtoms) : (theBlocks Φ).Elim where
  laws := theBlocks_laws hP
  levels w c ls ps A b hd ht hg := by
    obtain ⟨m, hm, rfl, rfl, rfl⟩ := typeOf_block hd ht
    obtain ⟨ι, η, hr, hc⟩ := w.at_block hd (hg.1.1 _ rfl)
    obtain ⟨t, A', h1, h2, h3⟩ := hr.typed m hm
    obtain ⟨e, T, he, -⟩ := hg.2
    exact (w.tr_constTerm ((hc m.name rfl).trans h1) e he).1
  kLike h hf w _ _ hw _ hA hty := theBlocks_kLike h.decl h.type h.name h.ctor h.induct hf w hw hA hty
  eta {S _ t _} h hf w ls ps hw A hA hty := by
    have hS := hw.1 (Φ.home S) (by rw [Tree.consts_apps]; exact .inl rfl)
    obtain ⟨ι, η, s, hsh, hfl, -⟩ := w.at_type h.decl h.type h.name hS
    obtain ⟨-, m, h1, -, -, h2⟩ := theBlocks_struct h.decl h.type h.name h.ctor h.induct hf w hw hA hty
    exact ⟨canProj_of h hf.projects hS, m, h1, h2⟩
  struct {S b t k} h hf w ls as hw A hA hty := by
    have hS := hw.1 (Φ.home S) (by rw [Tree.consts_apps]; exact .inl rfl)
    obtain ⟨ι, η, s, -, hfl, -, h1, -, h2⟩ := w.at_type h.decl h.type h.name hS
    obtain ⟨c, h3, -, -⟩ := h2 k h.ctor h.induct
    have hs : IsStructure ι s c := ⟨(hfl.1 hf.small).projectible (hfl.2.1 hf).2 c, (hfl.2.1 hf).1⟩
    obtain ⟨hl, ps, is, h4, h5, -, h6, -⟩ := w.at_former h1 hA hty
    have e : toFn is h5 = hs.indices := funext fun i => (hs.no_indices i).elim
    rw [e] at h6
    exact ⟨ι, ⟨η, rawLevels w.lv ls hl, toFn ps h4⟩, s, c, hs, .ofDefEq h6, Nat.le_of_eq h3.symm, canProj_of h hf.projects hS⟩

theorem World.const_type (hB : B.Elim) {c : Name} {ps A b} {ls : List RawLevel} (hd : Φ.decl (Φ.home c) = some (.block b))
    (ht : Φ.typeOf c = some (ps, A)) (hg : w.Good (.const c ls)) :
    Supp B (.const c ls) (A.instL ps ls) ∧ w.HasType (.const c ls) (A.instL ps ls) :=
  have h := hB.laws.types c _ ps A ls hd ⟨b, rfl⟩ ht (hB.levels w c ls ps A b hd ht hg)
  ⟨h.1, h.2 w hg.1⟩

theorem supp_arg {f : Tree} {as : List Tree} {a : Tree} (h : a ∈ as) : Supp B (f.apps as) a :=
  .of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inr ⟨a, h, hc⟩)
    fun c hc => by rw [Tree.atoms_apps]; exact .inr ⟨a, h, hc⟩

theorem supp_apps_iff {s f : Tree} {as : List Tree} (h : Supp B s f) (h' : ∀ a ∈ as, Supp B s a) : Supp B s (f.apps as) := by
  refine ⟨fun x hx => ?_, fun w hw c hc => ?_⟩
  · rw [Tree.atoms_apps] at hx
    exact hx.elim (fun h1 => h.atoms h1) fun ⟨a, ha, h1⟩ => (h' a ha).atoms h1
  · rw [Tree.consts_apps] at hc
    exact hc.elim (h.consts w hw c) fun ⟨a, ha, h1⟩ => (h' a ha).consts w hw c h1

theorem Supp.of_const {s : Tree} {c d : Name} {ls ls' : List RawLevel} (h : Supp B s (.const c ls)) (e : Φ.home d = Φ.home c) :
    Supp B s (.const d ls') :=
  h.trans (.of_sub (fun x hx => (show x = Φ.home d from hx).trans e) (fun x hx => hx.elim))

theorem env_mem {us : List Tree} : ∀ {ρ : Nat → Tree} (j : Nat), Tree.env us ρ j ∈ us ∨ ∃ i, Tree.env us ρ j = ρ i := by
  induction us with
  | nil => exact fun j => .inr ⟨j, rfl⟩
  | cons u us ih =>
    intro ρ j
    rcases ih (ρ := Tree.push u ρ) j with h | ⟨i, h⟩
    · exact .inl (.tail _ h)
    · cases i with
      | zero => exact .inl (by rw [show Tree.env (u :: us) ρ j = u from h]; exact .head _)
      | succ i => exact .inr ⟨i, h⟩

theorem consts_close {ρ : Nat → Tree} (t : Tree) (d : Nat) (c) (h : c ∈ (t.close ρ d).consts Φ) :
    c ∈ t.consts Φ ∨ ∃ j, c ∈ (ρ j).consts Φ := by
  induction t generalizing d with
  | bvar i =>
    simp only [Tree.close] at h
    split at h
    · exact .inl h
    · exact .inr ⟨_, h⟩
  | atom | sort | const | lit => exact .inl h
  | app f a hf ha => exact h.elim (fun h => (hf d h).imp .inl id) fun h => (ha d h).imp .inr id
  | lam A b hA hb | pi A b hA hb => exact h.elim (fun h => (hA d h).imp .inl id) fun h => (hb _ h).imp .inr id
  | letE A v b hA hv hb =>
    exact h.elim (fun h => h.elim (fun h => (hA d h).imp (.inl ∘ .inl) id) fun h => (hv d h).imp (.inl ∘ .inr) id)
      fun h => (hb _ h).imp .inr id
  | proj S i e he => exact h.elim (fun h => .inl (.inl h)) fun h => (he d h).imp .inr id

theorem supp_strip : ∀ {k : Nat} {t r : Tree}, t.strip k = some r → Supp B t r
  | 0, _, _, h => by cases h; exact .refl _
  | k + 1, .pi A b, _, h =>
    .trans (.of_sub (fun _ h => .inr h) fun _ h => .inr h) (supp_strip (k := k) (t := b) h)

theorem supp_close {s t : Tree} {us : List Tree} (h : Supp B s t) (h' : ∀ u ∈ us, Supp B s u) :
    Supp B s (t.close (Tree.env us Tree.none) 0) := by
  have e : ∀ j, Supp B s (Tree.env us Tree.none j) := fun j => (env_mem (ρ := Tree.none) j).elim (h' _) fun ⟨i, e⟩ => by
    rw [e]; exact .of_sub (fun _ h => h.elim) fun _ h => h.elim
  refine ⟨fun x hx => ?_, fun w hw c hc => ?_⟩
  · exact (Tree.atoms_close t 0 x hx).elim (fun h1 => h.atoms h1) fun ⟨j, h1⟩ => (e j).atoms h1
  · exact (consts_close t 0 c hc).elim (fun h1 => h.consts w hw c h1) fun ⟨j, h1⟩ => (e j).consts w hw c h1

theorem close_instL_apps (ps us) (ρ : Nat → Tree) (as : List Tree) : ∀ h : Tree, ((h.apps as).instL ps us).close ρ 0 =
    ((h.instL ps us).close ρ 0).apps (as.map fun a => (a.instL ps us).close ρ 0) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun h => ih (.app h a)

theorem World.To.trans {a b c : Tree} (h1 : w.To a b) (s : Supp B a b) (h2 : w.To b c) : w.To a c := by
  intro hw a' A ha hA
  obtain ⟨b', hb, e1⟩ := h1 hw a' A ha hA
  obtain ⟨c', hc, e2⟩ := h2 (s.sat hw) b' A hb e1.right
  exact ⟨c', hc, e1.trans e2⟩

theorem apps_last (f e : Tree) (ts : List Tree) : f.apps (ts ++ [e]) = .app (f.apps ts) e := by simp [Tree.apps]

theorem World.To.last {f e m : Tree} {ts : List Tree} (h : w.To e m) : w.To (f.apps (ts ++ [e])) (f.apps (ts ++ [m])) := by
  rw [apps_last, apps_last]; exact (World.Red.refl _).here.app h

structure IsRec (Φ : Table) (r : Name) (R : Recursor) (n : Nat) (P D C : Tree) : Prop where
  block : ∃ b, Φ.decl (Φ.home r) = some (.block b)
  type : Φ.typeOf r = some (R.params, P)
  closed : P.Closed
  major : P.strip n = some (.pi D C)

section
variable {S r : Name} {b : RawBlock} {t : IndType} {k : Ctor} {R : Recursor} {P D X : Tree} {ls : List RawLevel}
  {ts : List Tree} {e : Tree}

def majorType (R : Recursor) (D : Tree) (ls : List RawLevel) (ts : List Tree) : Tree :=
  (D.instL R.params ls).close (Tree.env ts Tree.none) 0

theorem major_type (hB : B.Elim) (hR : IsRec Φ r R ts.length P D X)
    (c : ∀ t ∈ ts, t.Closed) (hg : w.Good (.apps (.const r ls) (ts ++ [e]))) :
    w.HasType e (majorType R D ls ts) := by
  obtain ⟨b, hd⟩ := hR.block
  refine (World.const_type hB hd hR.type hg.head).2.arg (fun j hj => hR.closed j ((Tree.reads_instL _ _ _ _).mp hj)) hg
    (Tree.strip_instL _ _ hR.major) c

theorem major_supp (hB : B.Elim) (hR : IsRec Φ r R ts.length P D X)
    (hl : ls.length = R.params.length) :
    Supp B (.apps (.const r ls) (ts ++ [e])) (majorType R D ls ts) := by
  obtain ⟨b, hd⟩ := hR.block
  have h1 := (hB.laws.types r _ _ _ ls hd ⟨b, rfl⟩ hR.type hl).1
  have h0 : Supp B (.apps (.const r ls) (ts ++ [e])) (.const r ls) :=
    .of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by rw [Tree.atoms_apps]; exact .inl hc
  refine supp_close ((h0.trans h1).trans ((supp_strip (Tree.strip_instL _ _ hR.major)).trans ?_)) fun u hu =>
    supp_arg (List.mem_append_left _ hu)
  exact .of_sub (fun _ h => .inl h) fun _ h => .inl h

theorem ctor_home (hC : IsCtor Φ S b t k) : Φ.home k.name = Φ.home S := ctor_home' hC.decl hC.ctor

theorem World.Red.rule (hB : B.Elim) {before is ps fs : List Tree} {u : Rule} {us : List RawLevel} {k : Name}
    (hu : Φ.rule r k = some (R, u)) (hl : ls.length = R.params.length)
    (hb : before.length = R.nparams + R.nmotives + R.nminors) (hi : is.length = R.nindices) (hf : fs.length = u.nfields)
    (h : w.Red (.apps (.const r ls) (before ++ is ++ [e]))
      (.apps (.const r ls) (before ++ is ++ [.apps (.const k us) (ps ++ fs)]))) :
    w.Red (.apps (.const r ls) (before ++ is ++ [e])) ((u.rhs.instL R.params ls).apps (before ++ fs)) :=
  h.trans ((hB.laws.iota r k R u ls us before is ps fs hu hl hb hi hf).at w)

theorem Good.levels (hB : B.Elim) (hR : IsRec Φ r R ts.length P D X)
    (hg : w.Good (.apps (.const r ls) (ts ++ [e]))) : ls.length = R.params.length :=
  let ⟨b, hd⟩ := hR.block
  hB.levels w r ls _ P b hd hR.type hg.head

theorem World.tr_chain {f e : Tree} {f' e'} (h1 : w.tr f = some f') (h2 : w.tr e = some e') (hS : canProj Φ w.place S) :
    ∀ n, w.tr (f.apps ((List.range n).map fun i => .proj S i e)) = some (f'.chain e' n)
  | 0 => h1
  | n + 1 => by
    have ih := World.tr_chain h1 h2 hS n
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, apps_last]
    simp only [World.tr] at ih h2
    have h3 : go (interp B w.env w.place w.lv) w.val ([]) (.proj S n e) = some (.proj n e') := by
      rw [go, h2]; exact ite_eq_left hS
    simp only [World.tr]
    rw [go, ih, h3]; rfl

def etaMajor (R : Recursor) (S : Name) (k : Ctor) (ls : List RawLevel) (ts : List Tree) (us : List RawLevel)
    (as : List Tree) (e : Tree) : Tree :=
  .apps (.const k.name (us.map (·.subst R.params ls)))
    (as.map (fun a => majorType R a ls ts) ++ (List.range k.nfields).map fun i => .proj S i e)

theorem eta_major (hB : B.Elim) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hf : t.HasEta b) (c : ∀ t ∈ ts, t.Closed) {us : List RawLevel} {as : List Tree}
    (hD : D = .apps (.const S us) as) (hg : w.Good (.apps (.const r ls) (ts ++ [e]))) :
    w.To e (etaMajor R S k ls ts us as e) := by
  have hT := major_type hB hR c hg
  have eT : majorType R D ls ts = .apps (.const S (us.map (·.subst R.params ls))) (as.map fun a => majorType R a ls ts) := by
    rw [hD, majorType, close_instL_apps]; rfl
  have hs := (major_supp hB hR (e := e) (Good.levels hB hR hg)).sat hg.1
  rw [eT] at hT hs
  intro _ a' A ha hA
  obtain ⟨e', T', h1, h2, h3⟩ := hT
  cases ha.symm.trans h1
  obtain ⟨hS, m, h4, h5⟩ := hB.eta hC hf w hs h2 h3.regular
  refine ⟨_, ?_, (h5 _ h3).retype w.builds.envWF w.ctxWF hA⟩
  rw [etaMajor, show ∀ (f : Tree) (xs ys : List Tree), f.apps (xs ++ ys) = (f.apps xs).apps ys from
    fun f xs ys => List.foldl_append]
  exact World.tr_chain h4 ha hS _

theorem eta_supp (hB : B.Elim) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hl : ls.length = R.params.length) {us : List RawLevel} {as : List Tree} (hD : D = .apps (.const S us) as) :
    Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const r ls) (ts ++ [etaMajor R S k ls ts us as e])) := by
  have h1 := major_supp hB hR (e := e) hl
  rw [hD, majorType, close_instL_apps] at h1
  have h0 : Supp B (.apps (.const r ls) (ts ++ [e])) (.const S (us.map (·.subst R.params ls))) :=
    h1.trans (.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by rw [Tree.atoms_apps]; exact .inl hc)
  refine supp_apps_iff (.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by
    rw [Tree.atoms_apps]; exact .inl hc) fun a ha => ?_
  rcases List.mem_append.mp ha with ha | ha
  · exact supp_arg (List.mem_append_left _ ha)
  · cases List.mem_singleton.mp ha
    refine supp_apps_iff (h0.of_const (ctor_home hC)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact h1.trans (supp_arg ha)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      have h2 : Supp B (.apps (.const r ls) (ts ++ [e])) e := supp_arg (by simp)
      exact ⟨h2.atoms, fun w hw c hc => hc.elim (fun h => h0.consts w hw c h) (h2.consts w hw c)⟩

theorem eta_red (hB : B.Elim) (hC : IsCtor Φ S b t k) {before is : List Tree}
    (hR : IsRec Φ r R (before ++ is).length P D X)
    (hf : t.HasEta b) (c : ∀ t ∈ before ++ is, t.Closed) {us : List RawLevel} {as : List Tree}
    (hD : D = .apps (.const S us) as) {u : Rule} (hu : Φ.rule r k.name = some (R, u)) (hn : k.nfields = u.nfields)
    (hb : before.length = R.nparams + R.nmotives + R.nminors) (hi : is.length = R.nindices)
    (hg : w.Good (.apps (.const r ls) (before ++ is ++ [e]))) :
    w.Red (.apps (.const r ls) (before ++ is ++ [e]))
      ((u.rhs.instL R.params ls).apps (before ++ (List.range u.nfields).map fun i => .proj S i e)) := by
  have hl := Good.levels hB hR hg
  have h : w.Red (.apps (.const r ls) (before ++ is ++ [e])) (.apps (.const r ls) (before ++ is ++
      [etaMajor R S k ls (before ++ is) us as e])) :=
    ⟨eta_supp hB hC hR hl hD, fun w' _ hs a' A ha hA =>
      (eta_major hB hC hR hf c hD ⟨hs, a', A, ha, hA⟩).last hs a' A ha hA⟩
  rw [etaMajor, hn] at h
  exact h.rule hB hu hl hb hi (by simp)

def KEvidence (Φ : Table) (S : Name) (b : RawBlock) (k : Ctor) (T : Tree) (w : World B) : Prop :=
  ∃ ls' as kps kA U M, w.Red T (.apps (.const S ls') as) ∧ (∀ a ∈ as, a.Closed) ∧ b.nparams ≤ as.length ∧
    Φ.typeOf k.name = some (kps, kA) ∧ kA.Closed ∧ kA.strip b.nparams = some U ∧
    w.Red ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) M ∧ w.Same (.apps (.const S ls') as) M

theorem k_ctor (hB : B.Elim) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hf : t.KLike b) (c : ∀ t ∈ ts, t.Closed) (hg : w.Good (.apps (.const r ls) (ts ++ [e])))
    {ls' : List RawLevel} {as : List Tree} {kps kA U} (h1 : w.Red (majorType R D ls ts) (.apps (.const S ls') as))
    (h2 : ∀ a ∈ as, a.Closed) (h3 : b.nparams ≤ as.length) (h4 : Φ.typeOf k.name = some (kps, kA)) (h5 : kA.Closed)
    (h6 : kA.strip b.nparams = some U) :
    Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const k.name ls') (as.take b.nparams)) ∧
      w.Good ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) ∧
      w.HasType (.apps (.const k.name ls') (as.take b.nparams))
        ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) := by
  have s0 := major_supp hB hR (e := e) (Good.levels hB hR hg)
  have s1 := s0.trans h1.1
  obtain ⟨e', T', e1, e2, he⟩ := (major_type hB hR c hg).red (s0.sat hg.1) h1
  have hm := (hB.kLike hC hf w (s1.sat hg.1) e2 he.regular).2
  have hs : Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const k.name ls') (as.take b.nparams)) :=
    supp_apps_iff (Supp.of_const (s1.trans (.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by
      rw [Tree.atoms_apps]; exact .inl hc)) (ctor_home hC)) fun a ha => s1.trans (supp_arg (List.mem_of_mem_take ha))
  have gm : w.Good (.apps (.const k.name ls') (as.take b.nparams)) := ⟨hs.sat hg.1, hm⟩
  have hk := World.const_type hB (ctor_home hC ▸ hC.decl) h4 gm.head
  have c0 : (kA.instL kps ls').Closed := fun j hj => h5 j ((Tree.reads_instL _ _ _ _).mp hj)
  have hU : w.HasType (.apps (.const k.name ls') (as.take b.nparams)) _ :=
    World.HasType.spine (P := kA.instL kps ls') (Q := U.instL kps ls') (ρ := Tree.none)
      (by rw [Tree.close_closed _ _ 0 fun j hj => absurd hj (c0 j)]; exact hk.2) gm
      (by rw [List.length_take, Nat.min_eq_left h3]; exact Tree.strip_instL _ _ h6) Tree.none_closed
      fun a ha => h2 a (List.mem_of_mem_take ha)
  have sU : Supp B (.apps (.const k.name ls') (as.take b.nparams))
      ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) :=
    supp_close (((Supp.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by
      rw [Tree.atoms_apps]; exact .inl hc : Supp B _ (Tree.const k.name ls')).trans hk.1).trans
        (supp_strip (Tree.strip_instL _ _ h6))) fun u hu => supp_arg hu
  exact ⟨hs, hU.good (sU.sat gm.1), hU⟩

theorem k_major (hB : B.Elim) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hf : t.KLike b) (c : ∀ t ∈ ts, t.Closed) (hg : w.Good (.apps (.const r ls) (ts ++ [e])))
    (hK : KEvidence Φ S b k (majorType R D ls ts) w) :
    ∃ us ps, Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const r ls) (ts ++ [.apps (.const k.name us) ps])) ∧
      w.To e (.apps (.const k.name us) ps) := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨ls', as, kps, kA, U, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hK
  have s0 := major_supp hB hR (e := e) (Good.levels hB hR hg)
  have s1 := s0.trans h1.1
  have hT := (major_type hB hR c hg).red (s0.sat hg.1) h1
  obtain ⟨e', T', e1, e2, he⟩ := hT
  obtain ⟨hP, -⟩ := hB.kLike hC hf w (s1.sat hg.1) e2 he.regular
  obtain ⟨hs, gU, hU⟩ := k_ctor hB hC hR hf c hg h1 h2 h3 h4 h5 h6
  refine ⟨ls', as.take b.nparams, supp_apps_iff (.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by
    rw [Tree.atoms_apps]; exact .inl hc) fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact supp_arg (List.mem_append_left _ ha)
    · cases List.mem_singleton.mp ha; exact hs
  obtain ⟨m', M', e3, e4, hm⟩ := hU.red gU.1 h7
  obtain ⟨_, hM⟩ := hm.regular
  have hTM := h8.types e2 e4 hP hM
  intro _ a' A ha hA
  cases ha.symm.trans e1
  exact ⟨m', e3, (Defeq.proofIrrel hP he (.defeqDF hTM.symm hm)).retype hE hΓ hA⟩

theorem k_red' (hB : B.Elim) (hC : IsCtor Φ S b t k) {before is : List Tree}
    (hR : IsRec Φ r R (before ++ is).length P D X)
    (hf : t.KLike b) (c : ∀ t ∈ before ++ is, t.Closed) {u : Rule} (hu : Φ.rule r k.name = some (R, u))
    (hn : u.nfields = 0) (hb : before.length = R.nparams + R.nmotives + R.nminors) (hi : is.length = R.nindices)
    (hg : w.Good (.apps (.const r ls) (before ++ is ++ [e])))
    (hK : ∀ w', World.Above (.apps (.const r ls) (before ++ is ++ [e])) w w' →
      w'.Good (.apps (.const r ls) (before ++ is ++ [e])) → KEvidence Φ S b k (majorType R D ls (before ++ is)) w') :
    w.Red (.apps (.const r ls) (before ++ is ++ [e])) ((u.rhs.instL R.params ls).apps before) := by
  have hl := Good.levels hB hR hg
  have one : ∀ us ps, Red B (.apps (.const r ls) (before ++ is ++ [.apps (.const k.name us) ps]))
      ((u.rhs.instL R.params ls).apps before) := fun us ps => by
    have := hB.laws.iota r k.name R u ls us before is ps ([]) hu hl hb hi hn.symm
    simpa only [List.append_nil] using this
  obtain ⟨us, ps, s, -⟩ := k_major hB hC hR hf c hg (hK w .refl hg)
  refine ⟨s.trans (one us ps).1, fun w' l hs a' A ha hA => ?_⟩
  obtain ⟨us, ps, s, h⟩ := k_major hB hC hR hf c ⟨hs, a', A, ha, hA⟩ (hK w' l ⟨hs, a', A, ha, hA⟩)
  exact (h.last.trans s ((one us ps).2 w')) hs a' A ha hA

end

end Soulgem
