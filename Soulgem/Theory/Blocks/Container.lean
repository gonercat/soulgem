module

public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Blocks.Fill
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Agree
public import Soulgem.Theory.Blocks.Placed
public import Metalean.Typing.Inductive.Positive.Check

/-! What the opened group of a container is, whichever block the container has in an environment. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {ℓ n m : Nat} {E : Env ζ} {pl : Place}

inductive ReadsTele (I : Interp ζ ℓ) (v : Val ζ ℓ n) : List (Nat × Tree) → {m : Nat} → Val ζ ℓ m → Ctx ζ ℓ n m → Prop
  | nil : ReadsTele I v ([]) v .nil
  | cons {xs : List (Nat × Tree)} {m : Nat} {v' : Val ζ ℓ m} {Δ : Ctx ζ ℓ n m} {A : Expr ζ ℓ m} (x : Nat × Tree) :
    ReadsTele I v xs v' Δ → go I v' ([]) x.2 = some A → ReadsTele I v (x :: xs) (pushVal x.1 x.2 v') (Δ.snoc A)

structure RGroup where
  own : List (Nat × Tree)
  ctors : List (List Tree)

structure RGroup.Reads (I : Interp ζ ℓ) (v : Val ζ ℓ n) {G : GSig} (T : RGroup) (S : Group ζ ℓ n G)
    (v₁ : Val ζ ℓ (n + G.nsorts)) : Prop where
  own : ReadsTele I v T.own.reverse v₁ S.fams
  ctors : ∀ s c, ∃ ts t, T.ctors[s.val]? = some ts ∧ ts[c.val]? = some t ∧
    go I v₁ ([]) t = some ((S.tele s c _ le_rfl).pi ((Expr.var ((s.natAdd n).castAdd _)).apps (S.target s c)))

def RGroup.ctor (T : RGroup) (s c : Nat) : Option Tree := (T.ctors[s]?).bind (·[c]?)

structure RawBlock.OpenAt (b : RawBlock) (ls : List RawLevel) (Ds : List Tree) (T : RGroup) : Prop where
  length : T.own.length = b.types.length
  nodup : (T.own.map Prod.fst).Nodup
  fresh : ∀ z ∈ T.own, ∀ D ∈ Ds, ∀ x ∈ D.atoms, x.1 ≠ z.1
  own : ∀ (i : Nat) t x, b.types[i]? = some t → T.own[i]? = some x →
    Spelt ((b.rest t.type).fill t.params ls (fun _ => none) Ds.reverse 0) x.2
  ctors : ∀ (s : Nat) t (c : Nat) k, b.types[s]? = some t → (b.ctorsOf t.name)[c]? = some k → ∃ u, T.ctor s c = some u ∧
    Spelt (((b.rest k.type).own (b.types.map (·.name)) k.params b.nparams b.nparams).fill k.params ls
      (fun x => (T.own[x.1]?).map fun y => .atom y.1 y.2) Ds.reverse 0) u

theorem Spelt.atoms_eq {t u : Tree} (h : Spelt t u) : t.atoms = u.atoms := by
  induction h with
  | refl | sort | const => rfl
  | proj _ ih => exact ih
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Tree.atoms, h1, h2]
  | letE _ _ _ h1 h2 h3 => simp only [Tree.atoms, h1, h2, h3]

section

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {pl₀ : Place} (pre : E₀.Prefix E) (hp : ∀ a j, pl₀ a = some j → pl a = some j)
include pre hp

theorem readAt_fill {ℓ₁ k : Nat} {ps : List Name} {ls : List RawLevel} {lv : Name → Level ℓ} {s : Param ℓ₁ → Level ℓ}
    (hs : ls.map (·.eval lv) = List.ofFn s) {f : Nat × Tree → Option Tree} {σ : List Tree} {t : Tree}
    {v₁ : Val ζ₀ ℓ₁ m} {v₂ : Val ζ ℓ k} {bv₁ : List (Expr ζ₀ ℓ₁ m)} {τ : Subst ζ ℓ m k} {e : Expr ζ₀ ℓ₁ m}
    (ha : ∀ (x : Nat × Tree) (a : Expr ζ₀ ℓ₁ m), v₁ x = some a →
      go (interp (theBlocks Φ) E pl lv) v₂ ([]) ((f x).getD (.atom x.1 x.2)) = some (carry pre.sigs s τ a))
    (hσ : ∀ (i : Nat) (a : Expr ζ₀ ℓ₁ m), bv₁[i]? = some a →
      ∃ t' : Tree, σ[i]? = some t' ∧ go (interp (theBlocks Φ) E pl lv) v₂ ([]) t' = some (carry pre.sigs s τ a))
    (h : readAt Φ E₀ pl₀ ps v₁ bv₁ t = some e) :
    go (interp (theBlocks Φ) E pl lv) v₂ ([]) (t.fill ps ls f σ 0) = some (carry pre.sigs s τ e) := by
  unfold readAt at h
  split at h
  · next hi =>
    obtain ⟨hl, hn, rfl⟩ := hi
    have hB := blockTerms_lawful (Φ := Φ)
    have hu : ls.length = ps.length := by simpa using congrArg List.length hs
    have hr : s = rawLevels lv ls hu := by
      funext i
      have h1 := congrArg (fun l => l[i.val]?) hs
      simpa [rawLevels, List.getElem?_eq_getElem (l := ls) (i := i.val) (by omega)] using h1.symm
    subst hr
    have T : Transport pre.sigs ps ls (rawLevels lv ls hu) (interp (blockTerms Φ) E₀ pl₀ (levelAt ps))
        (interp (theBlocks Φ) E pl lv) := by
      refine ⟨fun l h => eval_subst hu lv l h, fun c us e h => trConst_transport hB pre hp _ c us e h,
        fun l e h => ?_, canProj_mono hp⟩
      simp only [interp, Option.map_eq_some_iff] at h ⊢
      obtain ⟨e', h1, rfl⟩ := h
      refine ⟨_, trLit_mono hB pre hp l e' h1, ?_⟩
      rw [Expr.map_instL, Expr.instL_instL]
      congr 1
      funext p
      exact p.elim0
    exact go_fill T t hl (fun x _ => ha x) (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i a _ => hσ i a) h
  · cases h

end

theorem level_fill {ℓ₁ : Nat} {ps : List Name} {ls : List RawLevel} {lv : Name → Level ℓ} {s : Param ℓ₁ → Level ℓ}
    (hs : ls.map (·.eval lv) = List.ofFn s) (h : ps.length = ℓ₁) {l : RawLevel} (hl : l.levelsIn ps) :
    (l.subst ps ls).eval lv = (l.eval (levelAt ps) : Level ℓ₁){s} := by
  subst h
  have hu : ls.length = ps.length := by simpa using congrArg List.length hs
  have hr : s = rawLevels lv ls hu := by
    funext i
    have h1 := congrArg (fun l => l[i.val]?) hs
    simpa [rawLevels, List.getElem?_eq_getElem (l := ls) (i := i.val) (by omega)] using h1.symm
  subst hr
  exact eval_subst hu lv l hl

theorem Tree.fill_atoms (ps : List Name) (ls : List RawLevel) (σ : List Tree) (t : Tree) (k : Nat) :
    ∀ y ∈ (t.fill ps ls (fun _ => none) σ k).atoms, y ∈ t.atoms ∨ ∃ D ∈ σ, y ∈ D.atoms := by
  induction t generalizing k with
  | bvar i =>
    intro y hy
    simp only [Tree.fill] at hy
    split at hy
    · exact .inl hy
    · cases h : σ[i - k]? with
      | none => rw [h] at hy; exact .inl hy
      | some D => rw [h] at hy; exact .inr ⟨D, List.mem_of_getElem? h, hy⟩
  | atom | sort | const | lit => exact fun y hy => .inl hy
  | app a b ha hb | lam a b ha hb | pi a b ha hb =>
    rintro y (hy | hy)
    · exact (ha _ y hy).imp .inl id
    · exact (hb _ y hy).imp .inr id
  | letE A v b hA hv hb =>
    rintro y ((hy | hy) | hy)
    · exact (hA _ y hy).imp (fun h => .inl (.inl h)) id
    · exact (hv _ y hy).imp (fun h => .inl (.inr h)) id
    · exact (hb _ y hy).imp .inr id
  | proj S i e he => exact he k

theorem forall₂_ofFn {α β : Type} {R : α → β → Prop} : ∀ {k : Nat} {l : List α} {f : Fin k → β},
    List.Forall₂ R l (List.ofFn f) → l.length = k ∧ ∀ j : Fin k, ∃ D, l[j.val]? = some D ∧ R D (f j)
  | 0, l, f, h => by cases h; exact ⟨rfl, fun j => j.elim0⟩
  | k + 1, l, f, h => by
    rw [List.ofFn_succ] at h
    cases h with
    | cons h1 h2 =>
      obtain ⟨h3, h4⟩ := forall₂_ofFn h2
      refine ⟨by simp [h3], fun j => ?_⟩
      cases j using Fin.cases with
      | zero => exact ⟨_, rfl, h1⟩
      | succ j => exact h4 j

theorem Ctx.append_pi {a b c : Nat} (Δ : Ctx ζ ℓ a b) (Δ' : Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ ++ Δ').pi e = Δ.pi (Δ'.pi e) := by
  induction Δ' with
  | nil => rfl
  | snoc Δ' A ih => exact ih _

theorem go_cut (I : Interp ζ ℓ) {l : RawLevel} : ∀ {k : Nat} {r g : Tree} {n : Nat} {v : Val ζ ℓ n} {bv : List (Expr ζ ℓ n)}
    {e : Expr ζ ℓ n}, r.cut k = some (g, .sort l) → go I v bv r = some e →
    ∃ Δ : Ctx ζ ℓ n (n + k), go I v bv g = some (Δ.pi .prop) ∧ e = Δ.pi (.sort (l.eval I.lv))
  | 0, r, g, n, v, bv, e, h, hr => by
    cases h
    cases hr
    exact ⟨.nil, rfl, rfl⟩
  | k + 1, r, g, n, v, bv, e, h, hr => by
    cases r with
    | pi A b =>
      obtain ⟨⟨g', u⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨A', h3, b', h4, rfl⟩ := hr
      obtain ⟨Δ, h5, rfl⟩ := go_cut I h1 h4
      have e1 : n + 1 + k = n + (k + 1) := by omega
      have key : ∀ {m : Nat} (e1 : n + 1 + k = m), ∃ Δ' : Ctx ζ ℓ n m, Δ'.pi .prop = .forallE A' (Δ.pi .prop) ∧
          .forallE A' (Δ.pi (.sort (l.eval I.lv))) = Δ'.pi (.sort (l.eval I.lv)) := by
        rintro _ rfl
        exact ⟨(Tele.nil.snoc A' : Ctx ζ ℓ n (n + 1)) ++ Δ, Ctx.append_pi _ _ _, (Ctx.append_pi (Tele.nil.snoc A') Δ _).symm⟩
      obtain ⟨Δ', h6, h7⟩ := key e1
      exact ⟨Δ', by simp [go, h3, h5, h6], h7⟩
    | _ => cases h

theorem go_wkN (I : Interp ζ ℓ) (t : Tree) (v : Val ζ ℓ n) (k : Nat) :
    go I (fun x => (v x).map (·.wkN k)) ([]) t = (go I v ([]) t).map (·.wkN k) := by
  have h := go_subst I t v ([]) (Subst.wkN k)
  have e : (fun e : Expr ζ ℓ n => e.subst (Subst.wkN k)) = (·.wkN k) := funext fun e => (Expr.wkN_eq_subst e k).symm
  have hv : v.sub (Subst.wkN k) = fun x => (v x).map (·.wkN k) := by funext x; simp only [Val.sub, e]
  rwa [hv, e] at h

theorem readsTele_ofTypes (I : Interp ζ ℓ) (v : Val ζ ℓ n) : ∀ {k : Nat} (L : List (Nat × Tree)) (ts : Fin k → Expr ζ ℓ n),
    L.length = k → (L.map Prod.fst).Nodup → (∀ i x, L[i.val]? = some x → go I v ([]) x.2 = some (ts i)) →
    (∀ x ∈ L, ∀ y ∈ x.2.atoms, ∀ z ∈ L, y.1 ≠ z.1) →
    ∃ v₁, ReadsTele I v L.reverse v₁ (Ctx.ofTypes ts) ∧ (∀ (i : Fin k) x, L[i.val]? = some x → v₁ x = some (.var (i.natAdd n))) ∧
      ∀ x, (∀ z ∈ L, x.1 ≠ z.1) → v₁ x = (v x).map (·.wkN k)
  | 0, L, ts, hk, _, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hk
    refine ⟨v, .nil, fun i => i.elim0, fun x _ => ?_⟩
    cases v x <;> rfl
  | k + 1, L, ts, hk, hn, hr, ha => by
    obtain ⟨L, z, rfl⟩ : ∃ L' z, L = L' ++ [z] := ⟨_, _, (List.dropLast_concat_getLast (List.ne_nil_of_length_eq_add_one hk)).symm⟩
    have hk' : L.length = k := by simpa using hk
    rw [List.map_append, List.nodup_append] at hn
    have hz : ∀ x ∈ L, x.1 ≠ z.1 := fun x hx => hn.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
    obtain ⟨v₁, h1, h2, h3⟩ := readsTele_ofTypes I v L (fun i => ts i.castSucc) hk' hn.1
      (fun i x hx => hr i.castSucc x (by
        rw [Fin.val_castSucc, List.getElem?_append_left (by have := i.isLt; omega)]; exact hx))
      (fun x hx y hy w hw => ha x (List.mem_append_left _ hx) y hy w (List.mem_append_left _ hw))
    have hz1 : go I v₁ ([]) z.2 = some ((ts (Fin.last k)).wkN k) := by
      rw [go_congr I z.2 v₁ _ ([]) fun x hx => h3 x fun w hw =>
        ha z (by simp) x hx w (List.mem_append_left _ hw), go_wkN,
        hr (Fin.last k) z (by simp [hk'])]
      rfl
    refine ⟨pushVal z.1 z.2 v₁, ?_, fun i x hx => ?_, fun x hx => ?_⟩
    · rw [List.reverse_append]
      exact .cons z h1 hz1
    · cases i using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, List.getElem?_append_right (Nat.le_of_eq hk'), hk', Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hx
        subst hx
        simp only [pushVal, ite_true]
        rfl
      | cast i =>
        rw [Fin.val_castSucc, List.getElem?_append_left (by have := i.isLt; omega)] at hx
        have hne : x ≠ (z.1, z.2) := fun h => hz x (List.mem_of_getElem? hx) (by rw [h])
        rw [pushVal, ite_eq_right hne, Val.up, h2 i x hx]
        rw [Option.map_some, Expr.var_wk]
        rfl
    · have hne : x ≠ (z.1, z.2) := fun h => hx z (by simp) (by rw [h])
      rw [pushVal, ite_eq_right hne, Val.up, h3 x fun w hw => hx w (List.mem_append_left _ hw), Option.map_map]
      rfl

theorem opened_reads {c : Name} {b : RawBlock} (hE : Builds (theBlocks Φ) E pl) (hd : Φ.decl c = some (.block b))
    {ι : IndSig} {η : Head ζ (.inductive ι)} (hη : pl c = some η.position) {lv : Name → Level ℓ} {ls : List RawLevel}
    {Ds : List Tree} {a : IndArgs ζ ℓ n ι} (ha : a.head = η) (hl : ls.map (·.eval lv) = List.ofFn a.levels)
    {v : Val ζ ℓ n} (hp : List.Forall₂ (fun t p => go (interp (theBlocks Φ) E pl lv) v ([]) t = some p) Ds (List.ofFn a.params))
    (hs : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t →
      ∃ g l, ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l))
    {T : RGroup} (hT : b.OpenAt ls Ds T) :
    Shape b ι ∧ (∃ v₁, T.Reads (interp (theBlocks Φ) E pl lv) v (a.opened E) v₁) ∧
    ∀ (s : Fin ι.nsorts) t g l, b.types[s.val]? = some t →
      ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l) →
      (l.subst t.params ls).eval lv = (a.opened E).level := by
  subst ha
  obtain ⟨ζ₀, E₀, pl₀, pre, ι', I, η', h1, h2, hx, _, hmono⟩ := hE.exact hd hη
  rw [Sigs.lookup_position] at h1
  cases h1
  obtain ⟨ι', η', h1, hr, _⟩ := hE.reads hη hd
  rw [Sigs.lookup_position] at h1
  cases h1
  have hS := hr.shape
  have hop : a.opened E = (I.types.map pre.sigs).inst a.levels a.params := by
    simp only [IndArgs.opened, IndArgs.block, h2]; rfl
  obtain ⟨hDl, hD⟩ := forall₂_ofFn hp
  have hpar (ns : Nat) (v₂ : Val ζ ℓ (n + ns)) (hv : ∀ D ∈ Ds, ∀ x ∈ D.atoms, v₂ x = (v x).map (·.wkN ns)) :
      ∀ (i : Nat) a', (paramVars ι.nparams ns : List (Expr ζ₀ ι.nlevels _))[i]? = some a' → ∃ t' : Tree, Ds.reverse[i]? = some t' ∧
        go (interp (theBlocks Φ) E pl lv) v₂ ([]) t' = some (carry pre.sigs a.levels (a.params.liftN ns) a') := by
    intro i a' h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have hi' : i < ι.nparams := by simpa [paramVars] using hi
    obtain ⟨D, h3, h4⟩ := hD ⟨ι.nparams - 1 - i, by omega⟩
    refine ⟨D, by rw [List.getElem?_reverse (by omega), hDl]; exact h3, ?_⟩
    rw [go_congr _ D _ _ ([]) (hv D (List.mem_of_getElem? h3)), go_wkN, h4]
    simp only [paramVars, List.getElem_ofFn, Option.map_some]
    exact congrArg some (Subst.liftN_castLE (σ := a.params) ⟨ι.nparams - 1 - i, by omega⟩ ns).symm
  have htype (s : Fin ι.nsorts) (t : IndType) (g : Tree) (l : RawLevel) (ht : b.types[s.val]? = some t)
      (hc : ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l)) :
      ∃ f r, t.type.cut ι.nparams = some (f, r) ∧ r.atoms = ∅ ∧
        go (interp (theBlocks Φ) E pl lv) v ([]) (r.fill t.params ls (fun _ => none) Ds.reverse 0) =
          some (((a.opened E).indices s).pi (.sort (a.opened E).level)) ∧
        (l.subst t.params ls).eval lv = (a.opened E).level := by
    obtain ⟨f, r, A, c1, r1, _⟩ := hx.types s t ht
    obtain ⟨q1, q2⟩ := hx.spelled s t g l ht hc
    rw [c1, Option.bind_some] at hc
    have r1' := r1
    unfold readAt at r1' q1
    split at r1'
    · next hi =>
      split at q1
      · obtain ⟨Δ, e1, rfl⟩ := go_cut _ hc r1'
        obtain ⟨rfl, _⟩ := pi_inj (Option.some.inj (e1.symm.trans q1))
        refine ⟨f, r, c1, atoms_of_go _ r _ _ r1', ?_, ?_⟩
        · refine (readAt_fill pre hmono hl (τ := a.params) (fun x a h => by cases h)
            (hpar 0 v fun D _ x _ => by cases v x <;> rfl) r1).trans ?_
          have q3 : l.eval (interp (blockTerms Φ) E₀ pl₀ (levelAt t.params)).lv = I.level := q2
          rw [q3]
          simp [carry, hop, Group.inst, Group.map]
        · rw [level_fill hl hi.2.2 (Tree.cut_levelsIn hc hi.1), q2, hop]
          rfl
      · cases q1
    · cases r1'
  refine ⟨hS, ?_, fun s t g l ht hc => (htype s t g l ht hc).choose_spec.choose_spec.2.2.2⟩
  have hlen : T.own.length = ι.nsorts := hT.length.trans hS.types
  have hread (i : Fin ι.nsorts) (x) (h : T.own[i.val]? = some x) :
      go (interp (theBlocks Φ) E pl lv) v ([]) x.2 = some (((a.opened E).indices i).pi (.sort (a.opened E).level)) ∧
        ∀ y ∈ x.2.atoms, ∃ D ∈ Ds, y ∈ D.atoms := by
    obtain ⟨t, h3⟩ : ∃ t, b.types[i.val]? = some t := ⟨_, List.getElem?_eq_getElem (hS.types.symm ▸ i.isLt)⟩
    have h4 := hT.own i t x h3 h
    obtain ⟨g, l, hc⟩ := hs i t h3
    obtain ⟨f, r, c1, c2, c3, _⟩ := htype i t g l h3 hc
    simp only [RawBlock.rest, hS.nparams, c1, Option.map_some, Option.getD_some] at h4
    refine ⟨(h4.go _ _ _).symm.trans c3, fun y hy => ?_⟩
    rcases Tree.fill_atoms _ _ _ _ _ y (h4.atoms_eq ▸ hy) with h4 | ⟨D, h4, h5⟩
    · rw [c2] at h4; cases h4
    · exact ⟨D, List.mem_reverse.mp h4, h5⟩
  obtain ⟨v₁, k1, k2, k3⟩ := readsTele_ofTypes (interp (theBlocks Φ) E pl lv) v T.own
    (fun s => ((a.opened E).indices s).pi (.sort (a.opened E).level)) hlen hT.nodup
    (fun i x h => (hread i x h).1) (fun x hx y hy z hz => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      have hi' : i < ι.nsorts := hlen ▸ (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨D, h4, h5⟩ := (hread ⟨i, hi'⟩ x hi).2 y hy
      exact hT.fresh z hz D h4 y h5)
  refine ⟨v₁, k1, fun s c => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, b.types[s.val]? = some t :=
    ⟨_, List.getElem?_eq_getElem (hS.types.symm ▸ s.isLt)⟩
  obtain ⟨_, m1, _⟩ := hS.ctors s t ht
  obtain ⟨k, hk⟩ : ∃ k, (b.ctorsOf t.name)[c.val]? = some k :=
    ⟨_, List.getElem?_eq_getElem (m1.symm ▸ c.isLt)⟩
  obtain ⟨f, r, Θ, c1, _, r2⟩ := hx.ctors s c t k ht hk
  obtain ⟨u, m2, m3⟩ := hT.ctors s t c k ht hk
  obtain ⟨ts, m4, m5⟩ := Option.bind_eq_some_iff.mp m2
  refine ⟨ts, u, m4, m5, (m3.go _ _ _).symm.trans ?_⟩
  simp only [RawBlock.rest, hS.nparams, c1, Option.map_some, Option.getD_some]
  refine (readAt_fill pre hmono hl (τ := a.params.liftN ι.nsorts) (v₂ := v₁) (fun x a' h => ?_)
    (hpar ι.nsorts v₁ fun D h3 x h4 => k3 x fun z hz => ?_) r2).trans ?_
  · unfold ownVal at h
    split at h
    · next hi =>
      cases h
      obtain ⟨y, hy⟩ : ∃ y, T.own[x.1]? = some y := ⟨_, List.getElem?_eq_getElem (hlen.symm ▸ hi)⟩
      rw [hy]
      simp only [Option.map_some, Option.getD_some, go]
      rw [k2 ⟨x.1, hi⟩ y hy]
      exact congrArg some (Subst.liftN_var a.params (⟨x.1, hi⟩ : Fin ι.nsorts)).symm
    · cases h
  · exact hT.fresh z hz D h3 x h4
  · rw [hop]
    refine congrArg some ?_
    simp [carry, Group.inst, Group.map, Group.tele, Ctx.ofEntries_substN, Expr.subst]
    rfl

end Soulgem
