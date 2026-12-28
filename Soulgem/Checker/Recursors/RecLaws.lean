module

public import Soulgem.Checker.Evaluate.Spine
public import Soulgem.Checker.Evaluate.SpineOk
public import Soulgem.Checker.Equality.Ext
public import Soulgem.Judge.Facts

@[expose] public section

namespace Soulgem

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {w : World B}

def Tree.env (us : List Tree) (ρ : Nat → Tree) : Nat → Tree := us.foldl (fun ρ u => Tree.push u ρ) ρ

def Tree.none : Nat → Tree := fun _ => .sort .zero

theorem Tree.none_closed (j : Nat) : (Tree.none j).Closed := fun _ h => h

theorem Tree.strip_instL (ps ls) : ∀ {k : Nat} {t r : Tree}, t.strip k = some r →
    (t.instL ps ls).strip k = some (r.instL ps ls)
  | 0, _, _, h => by cases h; rfl
  | k + 1, .pi A b, _, h => Tree.strip_instL (k := k) (t := b) ps ls h

theorem World.HasType.spine {ts : List Tree} : ∀ {f P Q : Tree} {ρ : Nat → Tree}, w.HasType f (P.close ρ 0) →
    w.Good (f.apps ts) → P.strip ts.length = some Q → (∀ j, (ρ j).Closed) → (∀ t ∈ ts, t.Closed) →
    w.HasType (f.apps ts) (Q.close (Tree.env ts ρ) 0) := by
  induction ts with
  | nil => intro f P Q ρ h _ e _ _; cases e; exact h
  | cons a ts ih =>
    intro f P Q ρ h hg e c1 c2
    cases P with
    | pi A b =>
      have h1 := World.HasType.app_of (D := A.close ρ 0) (C := b.close ρ 1) h
        (World.Good.head (f := .app f a) hg).2
      rw [Tree.inst_close c1] at h1
      exact ih h1 hg e (closed_push (c2 a (.head _)) c1) fun t ht => c2 t (.tail _ ht)
    | _ => cases e

theorem World.HasType.last_arg {f P D C e : Tree} {ts : List Tree} (h : w.HasType f P) (cP : P.Closed)
    (hg : w.Good (f.apps (ts ++ [e]))) (hs : P.strip ts.length = some (.pi D C)) (c : ∀ t ∈ ts, t.Closed) :
    w.HasType e (D.close (Tree.env ts Tree.none) 0) := by
  have e1 : f.apps (ts ++ [e]) = .app (f.apps ts) e := by simp [Tree.apps]
  rw [e1] at hg
  have h : w.HasType f (P.close Tree.none 0) := by rwa [Tree.close_closed _ P 0 fun j hj => absurd hj (cP j)]
  exact (h.spine hg.app.1 hs Tree.none_closed c).arg hg.2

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

theorem supp_strip : ∀ {k : Nat} {t r : Tree}, t.strip k = some r → Supp B t r
  | 0, _, _, h => by cases h; exact .refl _
  | k + 1, .pi A b, _, h =>
    .trans (.of_sub (fun _ h => .inr h) fun _ h => .inr h) (supp_strip (k := k) (t := b) h)

theorem supp_close {s t : Tree} {us : List Tree} (h : Supp B s t) (h' : ∀ u ∈ us, Supp B s u) :
    Supp B s (t.close (Tree.env us Tree.none) 0) := by
  have e : ∀ j, Supp B s (Tree.env us Tree.none j) := fun j => (env_mem (ρ := Tree.none) j).elim (h' _) fun ⟨i, e⟩ => by
    rw [e]; exact .of_sub (fun _ h => h.elim) fun _ h => h.elim
  refine ⟨fun x hx => ?_, fun w hw c hc => ?_⟩
  · exact ((Tree.atoms_close_iff t 0 x).mp hx).elim (fun h1 => h.atoms h1) fun ⟨j, _, h1⟩ => (e j).atoms h1
  · exact ((Tree.consts_close_iff t 0 c).mp hc).elim (fun h1 => h.consts w hw c h1) fun ⟨j, _, h1⟩ => (e j).consts w hw c h1

theorem World.To.trans {a b c : Tree} (h1 : w.To a b) (s : Supp B a b) (h2 : w.To b c) : w.To a c := fun hs ht =>
  have e := h1 hs ht
  Judge.Lawful.trans e (h2 (s.sat hs) (World.right e))

theorem apps_last (f e : Tree) (ts : List Tree) : f.apps (ts ++ [e]) = .app (f.apps ts) e := by simp [Tree.apps]

theorem World.To.last {f e m : Tree} {ts : List Tree} (h : w.To e m) : w.To (f.apps (ts ++ [e])) (f.apps (ts ++ [m])) := by
  rw [apps_last, apps_last]; exact (World.Red.refl _).here.app h

structure IsRec (Φ : Table) (r : Name) (R : Recursor) (n : Nat) (P D C : Tree) : Prop where
  type : Φ.typeOf r = some (R.params, P)
  closed : P.Closed
  major : P.strip n = some (.pi D C)

section
variable {S r : Name} {b : RawBlock} {t : IndType} {k : Ctor} {R : Recursor} {P D X : Tree} {ls : List RawLevel}
  {ts : List Tree} {e : Tree}

def majorType (R : Recursor) (D : Tree) (ls : List RawLevel) (ts : List Tree) : Tree :=
  (D.instL R.params ls).close (Tree.env ts Tree.none) 0

theorem major_type (hB : B.Facts) (hR : IsRec Φ r R ts.length P D X)
    (c : ∀ t ∈ ts, t.Closed) (hg : w.Good (.apps (.const r ls) (ts ++ [e]))) :
    w.HasType e (majorType R D ls ts) := by
  have hc := hg.head
  refine ((hB.const r _ _ ls hR.type).2 w hc.1 (World.IsElem.of_apps hg.2 (by simp))).last_arg (fun j hj => hR.closed j ((Tree.reads_instL _ _ _ _).mp hj)) hg
    (Tree.strip_instL _ _ hR.major) c

theorem major_supp (hB : B.Facts) (hR : IsRec Φ r R ts.length P D X) :
    Supp B (.apps (.const r ls) (ts ++ [e])) (majorType R D ls ts) := by
  have h1 := (hB.const r _ _ ls hR.type).1
  have h0 : Supp B (.apps (.const r ls) (ts ++ [e])) (.const r ls) :=
    .of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by rw [Tree.atoms_apps]; exact .inl hc
  refine supp_close ((h0.trans h1).trans ((supp_strip (Tree.strip_instL _ _ hR.major)).trans ?_)) fun u hu =>
    supp_arg (List.mem_append_left _ hu)
  exact .of_sub (fun _ h => .inl h) fun _ h => .inl h

theorem World.Red.rule (hB : B.Facts) {before is ps fs : List Tree} {u : Rule} {us : List RawLevel} {k : Name}
    (hu : Φ.rule r k = some (R, u)) (hl : ls.length = R.params.length)
    (hb : before.length = R.nparams + R.nmotives + R.nminors) (hi : is.length = R.nindices) (hf : fs.length = u.nfields)
    (h : w.Red (.apps (.const r ls) (before ++ is ++ [e]))
      (.apps (.const r ls) (before ++ is ++ [.apps (.const k us) (ps ++ fs)]))) :
    w.Red (.apps (.const r ls) (before ++ is ++ [e])) ((u.rhs.instL R.params ls).apps (before ++ fs)) :=
  h.trans ((hB.iota r k R u ls us before is ps fs hu hl hb hi hf).at w)

theorem Good.levels (hB : B.Facts) (hR : IsRec Φ r R ts.length P D X)
    (hg : w.Good (.apps (.const r ls) (ts ++ [e]))) : ls.length = R.params.length :=
  hB.levels w r _ P ls hR.type hg.head

def etaMajor (R : Recursor) (S : Name) (k : Ctor) (ls : List RawLevel) (ts : List Tree) (us : List RawLevel)
    (as : List Tree) (e : Tree) : Tree :=
  .apps (.const k.name (us.map (·.subst R.params ls)))
    (as.map (fun a => majorType R a ls ts) ++ (List.range k.nfields).map fun i => .proj S i e)

theorem eta_major (hB : B.Facts) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hf : t.HasEta b) (c : ∀ t ∈ ts, t.Closed) {us : List RawLevel} {as : List Tree}
    (hD : D = .apps (.const S us) as) (hg : w.Good (.apps (.const r ls) (ts ++ [e]))) :
    w.To e (etaMajor R S k ls ts us as e) := by
  have hT := major_type hB hR c hg
  have eT : majorType R D ls ts = .apps (.const S (us.map (·.subst R.params ls))) (as.map fun a => majorType R a ls ts) := by
    rw [hD, majorType, _root_.Soulgem.R.close_apps]; rfl
  have hs := (major_supp hB hR (ls := ls) (e := e)).sat hg.1
  rw [eT] at hT hs
  exact fun _ _ => hB.eta hC hf w hs hT

theorem eta_supp (hB : B.Facts) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    {us : List RawLevel} {as : List Tree} (hD : D = .apps (.const S us) as) :
    Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const r ls) (ts ++ [etaMajor R S k ls ts us as e])) := by
  have h1 := major_supp hB hR (ls := ls) (e := e)
  rw [hD, majorType, _root_.Soulgem.R.close_apps] at h1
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

theorem eta_red (hB : B.Facts) (hC : IsCtor Φ S b t k) {before is : List Tree}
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
    ⟨eta_supp hB hC hR hD, fun w' _ hs ht => (eta_major hB hC hR hf c hD ⟨hs, ht⟩).last hs ht⟩
  rw [etaMajor, hn] at h
  exact h.rule hB hu hl hb hi (by simp)

def KEvidence (Φ : Table) (S : Name) (b : RawBlock) (k : Ctor) (T : Tree) (w : World B) : Prop :=
  ∃ ls' as kps kA U M, w.Red T (.apps (.const S ls') as) ∧ (∀ a ∈ as, a.Closed) ∧ b.nparams ≤ as.length ∧
    Φ.typeOf k.name = some (kps, kA) ∧ kA.Closed ∧ kA.strip b.nparams = some U ∧
    w.Red ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) M ∧ w.Same (.apps (.const S ls') as) M

theorem k_ctor (hB : B.Facts) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hf : t.KLike b) (c : ∀ t ∈ ts, t.Closed) (hg : w.Good (.apps (.const r ls) (ts ++ [e])))
    {ls' : List RawLevel} {as : List Tree} {kps kA U} (h1 : w.Red (majorType R D ls ts) (.apps (.const S ls') as))
    (h2 : ∀ a ∈ as, a.Closed) (h3 : b.nparams ≤ as.length) (h4 : Φ.typeOf k.name = some (kps, kA)) (h5 : kA.Closed)
    (h6 : kA.strip b.nparams = some U) :
    Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const k.name ls') (as.take b.nparams)) ∧
      w.Good ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) ∧
      w.HasType (.apps (.const k.name ls') (as.take b.nparams))
        ((U.instL kps ls').close (Tree.env (as.take b.nparams) Tree.none) 0) := by
  have s0 := major_supp hB hR (ls := ls) (e := e)
  have s1 := s0.trans h1.1
  have he := (major_type hB hR c hg).red (s0.sat hg.1) h1
  have hm := (hB.kLike hC hf w (s1.sat hg.1) (Judge.Lawful.regular he)).2
  have hs : Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const k.name ls') (as.take b.nparams)) :=
    supp_apps_iff (Supp.of_const (s1.trans (.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by
      rw [Tree.atoms_apps]; exact .inl hc)) (ctor_home hC)) fun a ha => s1.trans (supp_arg (List.mem_of_mem_take ha))
  have gm : w.Good (.apps (.const k.name ls') (as.take b.nparams)) := ⟨hs.sat hg.1, .inl hm⟩
  have hk0 := hB.const k.name kps kA ls' h4
  have hk := And.intro hk0.1 (hk0.2 w (World.GoodE.head (w := w) ⟨hs.sat hg.1, hm⟩).1 (World.GoodE.head (w := w) ⟨hs.sat hg.1, hm⟩).2)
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
  exact ⟨hs, World.IsType.good (Judge.Lawful.regular hU) (sU.sat gm.1), hU⟩

theorem k_major (hB : B.Facts) (hC : IsCtor Φ S b t k) (hR : IsRec Φ r R ts.length P D X)
    (hf : t.KLike b) (c : ∀ t ∈ ts, t.Closed) (hg : w.Good (.apps (.const r ls) (ts ++ [e])))
    (hK : KEvidence Φ S b k (majorType R D ls ts) w) :
    ∃ us ps, Supp B (.apps (.const r ls) (ts ++ [e])) (.apps (.const r ls) (ts ++ [.apps (.const k.name us) ps])) ∧
      w.To e (.apps (.const k.name us) ps) := by
  obtain ⟨ls', as, kps, kA, U, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hK
  have s0 := major_supp hB hR (ls := ls) (e := e)
  have s1 := s0.trans h1.1
  have hT := (major_type hB hR c hg).red (s0.sat hg.1) h1
  obtain ⟨hP, -⟩ := hB.kLike hC hf w (s1.sat hg.1) (Judge.Lawful.regular hT)
  obtain ⟨hs, gU, hU⟩ := k_ctor hB hC hR hf c hg h1 h2 h3 h4 h5 h6
  refine ⟨ls', as.take b.nparams, supp_apps_iff (.of_sub (fun c hc => by rw [Tree.consts_apps]; exact .inl hc) fun c hc => by
    rw [Tree.atoms_apps]; exact .inl hc) fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact supp_arg (List.mem_append_left _ ha)
    · cases List.mem_singleton.mp ha; exact hs
  have hm := hU.red gU.1 h7
  have hTM := h8.types (Judge.Lawful.regular hT) (Judge.Lawful.regular hm)
  exact fun _ _ => Judge.Lawful.irrel hP hT (Judge.Lawful.conv hm (Judge.Lawful.symm hTM))

theorem k_red' (hB : B.Facts) (hC : IsCtor Φ S b t k) {before is : List Tree}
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
    have := hB.iota r k.name R u ls us before is ps ([]) hu hl hb hi hn.symm
    simpa only [List.append_nil] using this
  obtain ⟨us, ps, s, -⟩ := k_major hB hC hR hf c hg (hK w .refl hg)
  refine ⟨s.trans (one us ps).1, fun w' l hs ht => ?_⟩
  obtain ⟨us, ps, s, h⟩ := k_major hB hC hR hf c ⟨hs, ht⟩ (hK w' l ⟨hs, ht⟩)
  exact h.last.trans s ((one us ps).2 w') hs ht

end

end Soulgem
