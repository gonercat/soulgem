module

public import Soulgem.Theory.Blocks.Unnest

/-! Marks on terms change nothing in the replacement of containers, as long as no two containers are one without them. -/

@[expose] public section

namespace Soulgem

open Metalean

abbrev Spelts := List.Forall₂ Spelt

theorem Spelt.symm {t u : Tree} (h : Spelt t u) : Spelt u t := by
  induction h with
  | refl => exact .refl _
  | app _ _ h1 h2 => exact .app h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | sort h => exact .sort fun lv => (h lv).symm
  | const h => exact .const fun lv => (h lv).symm
  | proj _ h => exact .proj h
  | letE _ _ _ h1 h2 h3 => exact .letE h1 h2 h3

theorem Spelt.trans {t u v : Tree} (h : Spelt t u) : Spelt u v → Spelt t v := by
  induction h generalizing v with
  | refl => exact id
  | app _ _ h1 h2 => intro h; cases h with | refl => exact .app (h1 (.refl _)) (h2 (.refl _)) | app h3 h4 => exact .app (h1 h3) (h2 h4)
  | lam _ _ h1 h2 => intro h; cases h with | refl => exact .lam (h1 (.refl _)) (h2 (.refl _)) | lam h3 h4 => exact .lam (h1 h3) (h2 h4)
  | pi _ _ h1 h2 => intro h; cases h with | refl => exact .pi (h1 (.refl _)) (h2 (.refl _)) | pi h3 h4 => exact .pi (h1 h3) (h2 h4)
  | sort h1 => intro h; cases h with | refl => exact .sort h1 | sort h2 => exact .sort fun lv => (h1 lv).trans (h2 lv)
  | const h1 => intro h; cases h with | refl => exact .const h1 | const h2 => exact .const fun lv => (h1 lv).trans (h2 lv)
  | proj _ h1 => intro h; cases h with | refl => exact .proj (h1 (.refl _)) | proj h2 => exact .proj (h1 h2)
  | letE _ _ _ h1 h2 h3 =>
    intro h
    cases h with
    | refl => exact .letE (h1 (.refl _)) (h2 (.refl _)) (h3 (.refl _))
    | letE h4 h5 h6 => exact .letE (h1 h4) (h2 h5) (h3 h6)

theorem Spelt.names {t u : Tree} (h : Spelt t u) : t.names = u.names := by
  induction h with
  | refl | sort | const => rfl
  | proj _ ih => simp only [Tree.names, ih]
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Tree.names, h1, h2]
  | letE _ _ _ h1 h2 h3 => simp only [Tree.names, h1, h2, h3]

theorem Spelt.lift {s : Nat} {t u : Tree} (h : Spelt t u) : ∀ c, Spelt (t.lift s c) (u.lift s c) := by
  induction h with
  | refl => exact fun _ => .refl _
  | app _ _ h1 h2 => exact fun c => .app (h1 c) (h2 c)
  | lam _ _ h1 h2 => exact fun c => .lam (h1 c) (h2 _)
  | pi _ _ h1 h2 => exact fun c => .pi (h1 c) (h2 _)
  | sort h => exact fun _ => .sort h
  | const h => exact fun _ => .const h
  | proj _ h => exact fun c => .proj (h c)
  | letE _ _ _ h1 h2 h3 => exact fun c => .letE (h1 c) (h2 c) (h3 _)

theorem put_spelt {W W' : Nat → Tree} (hW : ∀ i, Spelt (W i) (W' i)) (t : Tree) : ∀ d, Spelt (t.put W d) (t.put W' d) := by
  induction t with
  | atom | sort | const | lit => exact fun _ => .refl _
  | bvar i =>
    intro d
    simp only [Tree.put]
    split
    · exact .refl _
    · exact (hW _).lift 0
  | app _ _ h1 h2 => exact fun d => .app (h1 d) (h2 d)
  | lam _ _ h1 h2 => exact fun d => .lam (h1 d) (h2 _)
  | pi _ _ h1 h2 => exact fun d => .pi (h1 d) (h2 _)
  | letE _ _ _ h1 h2 h3 => exact fun d => .letE (h1 d) (h2 d) (h3 _)
  | proj _ _ _ h => exact fun d => .proj (h d)

theorem Spelt.puts {W W' : Nat → Tree} (hW : ∀ i, Spelt (W i) (W' i)) {t u : Tree} (h : Spelt t u) : ∀ d, Spelt (t.put W d) (u.put W' d) := by
  induction h with
  | refl t => exact put_spelt hW t
  | app _ _ h1 h2 => exact fun d => .app (h1 d) (h2 d)
  | lam _ _ h1 h2 => exact fun d => .lam (h1 d) (h2 _)
  | pi _ _ h1 h2 => exact fun d => .pi (h1 d) (h2 _)
  | sort h => exact fun _ => .sort h
  | const h => exact fun _ => .const h
  | proj _ h => exact fun d => .proj (h d)
  | letE _ _ _ h1 h2 h3 => exact fun d => .letE (h1 d) (h2 d) (h3 _)

def SameLevels (us vs : List RawLevel) : Prop := ∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), us.map (·.eval lv) = vs.map (·.eval lv)

theorem subst_eval {ps : List Name} {us vs : List RawLevel} (h : SameLevels us vs) {ℓ : Nat} (lv : Name → Metalean.Level ℓ) (l : RawLevel) :
    (l.subst ps us).eval lv = (l.subst ps vs).eval lv := by
  induction l with
  | zero => rfl
  | succ a ih => simp only [RawLevel.subst, RawLevel.eval, ih]
  | max a b h1 h2 | imax a b h1 h2 => simp only [RawLevel.subst, RawLevel.eval, h1, h2]
  | param u =>
    have h1 := congrArg (·[ps.idxOf u]?) (h lv)
    simp only [List.getElem?_map] at h1
    simp only [RawLevel.subst, List.getD_eq_getElem?_getD]
    cases h2 : us[ps.idxOf u]? <;> cases h3 : vs[ps.idxOf u]? <;> simp only [h2, h3, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at h1
    · rfl
    · exact h1

theorem instL_spelt {ps : List Name} {us vs : List RawLevel} (h : SameLevels us vs) (t : Tree) : Spelt (t.instL ps us) (t.instL ps vs) := by
  induction t with
  | atom | bvar | lit => exact .refl _
  | sort l => exact .sort fun lv => subst_eval h lv l
  | const c ls =>
    refine .const fun lv => ?_
    simp only [List.map_map]
    exact List.map_congr_left fun l _ => subst_eval h lv l
  | app _ _ h1 h2 => exact .app h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | letE _ _ _ h1 h2 h3 => exact .letE h1 h2 h3
  | proj _ _ _ h => exact .proj h

theorem Spelt.spine {t u : Tree} (h : Spelt t u) : ∀ {as bs}, Spelts as bs →
    Spelt (t.spine as).1 (u.spine bs).1 ∧ Spelts (t.spine as).2 (u.spine bs).2 := by
  induction h with
  | refl t =>
    induction t with
    | app f a ih => exact fun h => ih (.cons (.refl a) h)
    | _ => exact fun h => ⟨.refl _, h⟩
  | app _ h2 ih _ => exact fun h => ih (.cons h2 h)
  | lam h1 h2 => exact fun h => ⟨.lam h1 h2, h⟩
  | pi h1 h2 => exact fun h => ⟨.pi h1 h2, h⟩
  | sort h1 => exact fun h => ⟨.sort h1, h⟩
  | const h1 => exact fun h => ⟨.const h1, h⟩
  | proj h1 => exact fun h => ⟨.proj h1, h⟩
  | letE h1 h2 h3 => exact fun h => ⟨.letE h1 h2 h3, h⟩

namespace Tree

variable (r : Name)

theorem unmark_lift (s : Nat) (t : Tree) : ∀ d, (t.lift s d).unmark r = (t.unmark r).lift s d := by
  induction t with
  | proj S i e h => intro d; simp only [lift, unmark]; split <;> simp only [h, lift]
  | _ => intro d; simp_all only [lift, unmark]

theorem unmark_put (W : Nat → Tree) (t : Tree) : ∀ d, (t.put W d).unmark r = (t.unmark r).put (fun i => (W i).unmark r) d := by
  induction t with
  | proj S i e h => intro d; simp only [put, unmark]; split <;> simp only [h, put]
  | bvar i =>
    intro d
    simp only [put, unmark]
    split
    · rfl
    · exact unmark_lift r _ _ _
  | _ => intro d; simp_all only [put, unmark]

theorem unmark_apps : ∀ (as : List Tree) (f : Tree), (f.apps as).unmark r = (f.unmark r).apps (as.map (·.unmark r))
  | [], _ => rfl
  | a :: as, f => unmark_apps as (.app f a)

theorem unmark_putL (ps : List Name) (ls : List RawLevel) (t : Tree) : (t.putL ps ls).unmark r = (t.unmark r).putL ps ls := by
  induction t with
  | proj S i e h => simp only [putL, unmark]; split <;> simp only [h, putL]
  | _ => simp_all only [putL, unmark]

theorem mem_unmark {n : Name} (h : n ≠ r) (t : Tree) : n ∈ (t.unmark r).names ↔ n ∈ t.names := by
  induction t with
  | proj S i e h1 =>
    simp only [unmark]
    split
    · next e' => exact h1.trans ⟨.inr, fun h2 => h2.resolve_left fun h3 => h (h3.trans e')⟩
    · exact or_congr Iff.rfl h1
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact or_congr h1 h2
  | letE _ _ _ h1 h2 h3 => exact or_congr (or_congr h1 h2) h3
  | _ => exact Iff.rfl

theorem unmark_self {t : Tree} (h : r ∉ t.names) : t.unmark r = t := by
  induction t with
  | proj S j e ih =>
    have h := not_or.mp h
    rw [unmark, ite_eq_right fun e => h.1 e.symm, ih h.2]
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => have h := not_or.mp h; rw [unmark, h1 h.1, h2 h.2]
  | letE _ _ _ h1 h2 h3 => have h := not_or.mp h; have h' := not_or.mp h.1; rw [unmark, h1 h'.1, h2 h'.2, h3 h.2]
  | _ => rfl

theorem unmarkRest_self : ∀ {n : Nat} {t : Tree}, r ∉ t.names → t.unmarkRest r n = t
  | 0, _, h => unmark_self _ h
  | n + 1, .pi A b, h => by rw [unmarkRest, unmarkRest_self (not_or.mp h).2]
  | _ + 1, .atom .., _ | _ + 1, .bvar _, _ | _ + 1, .sort _, _ | _ + 1, .const .., _ | _ + 1, .app .., _ | _ + 1, .lam .., _ | _ + 1, .letE .., _
  | _ + 1, .lit _, _ | _ + 1, .proj .., _ => rfl

def setRest (u : Tree) : Nat → Tree → Tree
  | 0, _ => u
  | n + 1, .pi A b => .pi A (setRest u n b)
  | _ + 1, t => t

theorem cut_setRest {u : Tree} : ∀ {n : Nat} {t : Tree} {x}, t.cut n = some x → (setRest u n t).cut n = some (x.1, u) ∧
    (x.2 = u.unmark r → (setRest u n t).unmarkRest r n = t)
  | 0, _, _, h => by cases h; exact ⟨rfl, fun h => h.symm⟩
  | n + 1, .pi A b, x, h => by
    obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h2, h3⟩ := cut_setRest (u := u) h1
    exact ⟨by rw [setRest, cut, h2]; rfl, fun h => by rw [setRest, unmarkRest, h3 h]⟩

theorem unmark_not_mark (t : Tree) : (t.unmark r).isMark r = false := by
  induction t with
  | proj S i e h =>
    simp only [unmark]
    split
    · exact h
    · next h => simp [isMark, h]
  | _ => rfl

theorem cut_unmarkRest : ∀ (n : Nat) (t : Tree), (t.unmarkRest r n).cut n = (t.cut n).map fun x => (x.1, x.2.unmark r)
  | 0, _ => rfl
  | n + 1, .pi A b => by simp only [unmarkRest, cut, cut_unmarkRest n b, Option.map_map]; rfl
  | _ + 1, .atom .. | _ + 1, .bvar _ | _ + 1, .sort _ | _ + 1, .const .. | _ + 1, .app .. | _ + 1, .lam .. | _ + 1, .letE .. | _ + 1, .proj ..
  | _ + 1, .lit _ => rfl

theorem apps_spine (t : Tree) : ∀ as, (t.spine as).1.apps (t.spine as).2 = t.apps as := by
  induction t with
  | app f a h _ => exact fun as => h (a :: as)
  | _ => exact fun _ => rfl

theorem spine_eq {f : Tree} {as bs : List Tree} : (f.apps as).spine bs = f.spine (as ++ bs) := by
  induction as generalizing f bs with
  | nil => rfl
  | cons a as ih => exact ih

theorem spine_const' {t : Tree} {c us as} (h : t.spine [] = (.const c us, as)) : (t.unmark r).spine [] = (.const c us, as.map (·.unmark r)) := by
  have h1 := t.apps_spine []
  rw [h] at h1
  rw [show t = (Tree.const c us).apps as from h1.symm, unmark_apps, spine_eq, List.append_nil]
  rfl

end Tree

theorem Nest.unmark_type (r : Name) (K : Nest) (s : Nat) : (K.type s).unmark r = (K.unmark r).type s := Tree.unmark_apps r _ _

theorem RawBlock.unmark_rest (r : Name) (b : RawBlock) (t : Tree) : (b.unmark r).rest (t.unmarkRest r b.nparams) = (b.rest t).unmark r := by
  have e : (b.unmark r).nparams = b.nparams := rfl
  rw [rest, rest, e, Tree.cut_unmarkRest]
  cases t.cut b.nparams <;> rfl

theorem Nest.unmark_rest (r : Name) (K : Nest) (ps : List Name) (t : Tree) :
    (K.unmark r).rest ps (t.unmarkRest r K.block.nparams) = (K.rest ps t).unmark r := by
  have e : (K.unmark r).block = K.block.unmark r := rfl
  rw [rest, rest, Tree.unmark_put, Tree.unmark_putL, e, RawBlock.unmark_rest]
  refine congrArg (fun W => Tree.put W 0 _) (funext fun i => ?_)
  simp only [Nest.unmark, List.getD_eq_getElem?_getD, ← List.map_reverse, List.getElem?_map]
  cases K.args.reverse[i]? <;> rfl

namespace RawBlock

variable (find : Name → Option RawBlock)

def Homes : Prop := ∀ {c k}, find c = some k → c ∈ k.typeNames ∧ ∀ c' ∈ k.typeNames, find c' = some k

def Known (K : Nest) : Prop := ∃ c, find c = some K.block

def ctorTexts (K : Nest) : List (List Tree) :=
  K.block.types.map fun t => (K.block.ctorsOf t.name).map fun k => K.rest k.params k.type

theorem ctorTexts_unmark (r : Name) (K : Nest) : ctorTexts (K.unmark r) = (ctorTexts K).map (·.map (·.unmark r)) := by
  simp only [ctorTexts, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  have e : (K.unmark r).block.ctorsOf t.name = (K.block.ctorsOf t.name).map fun k => { k with type := k.type.unmarkRest r K.block.nparams } := by
    show (K.block.ctors.map _).filter _ = _
    rw [List.filter_map]; rfl
  simp only [e, List.map_map, Function.comp_apply]
  exact List.map_congr_left fun k _ => Nest.unmark_rest r K k.params k.type

variable {find}

theorem nestAt_nil {b : RawBlock} {d : Nat} {t : Tree} (h : ∀ c us as, t.spine [] ≠ (.const c us, as)) : b.nestAt find d t = none := by
  unfold nestAt
  split
  · next c us as e => exact absurd e (h c us as)
  · rfl

theorem unnest_prefix {b : RawBlock} (t : Tree) : ∀ {d L x}, b.unnest find d t L = some x → L <+: x.2 := by
  have key {d t L x} (h : b.unnest find d t L = some x) {y} (e : b.nestAt find d t = some y) : L <+: x.2 := by
    unfold unnest at h
    simp only [e] at h
    split at h
    · cases h
      dsimp only
      split
      · exact List.prefix_append _ _
      · exact List.prefix_refl _
    · cases h
  induction t with
  | app f a h1 h2 =>
    intro d L x h
    cases e : b.nestAt find d (.app f a) with
    | some y => exact key h e
    | none =>
      unfold unnest at h
      simp only [e] at h
      split at h
      · cases h
      obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
      exact (h1 h3).trans (h2 (x := z) h5)
  | lam f a h1 h2 | pi f a h1 h2 =>
    intro d L x h
    unfold unnest at h
    simp only [nestAt, Tree.spine] at h
    obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
    exact (h1 h3).trans (h2 (x := z) h5)
  | letE A v a h1 h2 h3 =>
    intro d L x h
    unfold unnest at h
    simp only [nestAt, Tree.spine] at h
    obtain ⟨y, h4, h5⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h6, h7⟩ := Option.bind_eq_some_iff.mp h5
    obtain ⟨w, h8, rfl⟩ := Option.map_eq_some_iff.mp h7
    exact (h1 h4).trans ((h2 h6).trans (h3 (x := w) h8))
  | proj S i e h1 =>
    intro d L x h
    unfold unnest at h
    simp only [nestAt, Tree.spine] at h
    obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.mp h
    exact h1 (x := y) h4
  | const c us =>
    intro d L x h
    cases e : b.nestAt find d (.const c us) with
    | some y => exact key h e
    | none =>
      unfold unnest at h
      simp only [e] at h
      cases h; exact List.prefix_refl _
  | _ => intro d L x h; unfold unnest at h; simp only [nestAt, Tree.spine] at h; cases h; exact List.prefix_refl _

theorem thread_prefix {α β : Type} {f : α → List Nest → Option (β × List Nest)} (hf : ∀ {a L x}, f a L = some x → L <+: x.2) :
    ∀ {as : List α} {L x}, thread f as L = some x → L <+: x.2
  | [], _, _, h => by cases h; exact List.prefix_refl _
  | a :: as, L, x, h => by
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact (hf h1).trans (thread_prefix (x := z) hf h3)

theorem unnestFrom_prefix {b : RawBlock} : ∀ {n i L x}, b.unnestFrom find n i L = some x → L <+: x.2
  | 0, _, _, _, h => by cases h
  | n + 1, i, L, x, h => by
    rw [unnestFrom] at h
    split at h
    · cases h; exact List.prefix_refl _
    · obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
      exact (thread_prefix (thread_prefix (unnest_prefix _)) h1).trans (unnestFrom_prefix (x := z) h3)

section
variable {find' : Name → Option RawBlock} {b : RawBlock} {r : Name} (hf : ∀ c, (find' c).map (·.unmark r) = find c) (hr : r ∉ b.typeNames)
  {F : List Nest} (hF : F.Pairwise fun K K' => (K.unmark r).type 0 ≠ (K'.unmark r).type 0)

include hf hr in
theorem nestAt_unmark {d : Nat} {t : Tree} (h : ∀ i e as, t.spine [] ≠ (.proj r i e, as)) :
    (b.unmark r).nestAt find d (t.unmark r) = (b.nestAt find' d t).map fun x => (x.1.unmark r, x.2.1, x.2.2.map (·.unmark r)) := by
  rcases e : t.spine [] with ⟨g, as⟩
  by_cases hg : ∃ c us, g = .const c us
  · obtain ⟨c, us, rfl⟩ := hg
    unfold nestAt
    rw [e, Tree.spine_const' r e]
    dsimp only
    rw [← hf c]
    cases find' c with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.bind_some]
      have e1 : (k.unmark r).nparams = k.nparams := rfl
      have e2 : (b.unmark r).typeNames = b.typeNames := rfl
      have e3 : (∃ a ∈ (as.map (·.unmark r)).take k.nparams, ∃ n ∈ b.typeNames, n ∈ a.names) ↔ ∃ a ∈ as.take k.nparams, ∃ n ∈ b.typeNames, n ∈ a.names := by
        constructor
        · rintro ⟨_, h1, n, h2, h3⟩
          rw [← List.map_take] at h1
          obtain ⟨a, h4, rfl⟩ := List.mem_map.mp h1
          exact ⟨a, h4, n, h2, (Tree.mem_unmark r (fun h => hr (h ▸ h2)) a).mp h3⟩
        · rintro ⟨a, h1, n, h2, h3⟩
          exact ⟨a.unmark r, by rw [← List.map_take]; exact List.mem_map_of_mem h1, n, h2, (Tree.mem_unmark r (fun h => hr (h ▸ h2)) a).mpr h3⟩
      simp only [e1, e2, e3, List.length_map]
      split
      · simp only [Option.map_some, Nest.unmark, List.map_drop, ← List.map_take, List.map_map]
        refine congrArg some (Prod.ext (congrArg (Nest.mk _ _) (List.map_congr_left fun a _ => ?_)) rfl)
        exact (Tree.unmark_put r (fun i => .bvar (i - d)) a 0).symm
      · rfl
  · have h1 : ∀ c us as, t.spine [] ≠ (.const c us, as) := fun c us as' h2 => hg ⟨c, us, congrArg Prod.fst (e.symm.trans h2)⟩
    rw [nestAt_nil h1, Option.map_none]
    refine nestAt_nil fun c us as' h2 => ?_
    have h3 := t.apps_spine []
    rw [e] at h3
    have hn : ∀ f a, g ≠ .app f a := by
      have : ∀ (t : Tree) as f a, (t.spine as).1 ≠ .app f a := fun t => by
        induction t with
        | app f a h _ => exact fun as => h (a :: as)
        | _ => exact fun _ _ _ => nofun
      intro f a h4
      exact this t [] f a ((congrArg Prod.fst e).trans h4)
    rw [show t = g.apps as from h3.symm, Tree.unmark_apps, Tree.spine_eq, List.append_nil] at h2
    cases g with
    | app f a => exact hn f a rfl
    | const c us => exact hg ⟨_, _, rfl⟩
    | proj S i e' =>
      by_cases hS : S = r
      · exact h i e' as (hS ▸ e)
      · simp only [Tree.unmark, ite_eq_right hS, Tree.spine] at h2; cases h2
    | _ => simp only [Tree.unmark, Tree.spine] at h2; cases h2

theorem unnest_marked (t : Tree) : ∀ {i e d L}, (t.spine []).1 = .proj b.mark i e → t.isMark b.mark = false → b.unnest find' d t L = none := by
  have fst : ∀ (t : Tree) as, (t.spine as).1 = (t.spine []).1 := fun t => by
    induction t with
    | app f a h _ => exact fun as => (h (a :: as)).trans (h [a]).symm
    | _ => exact fun _ => rfl
  induction t with
  | app f a h1 _ =>
    intro i e d L h _
    have h : (f.spine []).1 = .proj b.mark i e := (fst f [a]).symm.trans h
    have hn : b.nestAt find' d (.app f a) = none := nestAt_nil fun c us as h2 => by
      have := (fst f [a]).symm.trans (congrArg Prod.fst h2)
      rw [h] at this; cases this
    unfold unnest
    simp only [hn]
    split
    · rfl
    · next h2 => rw [h1 h (by simpa using h2)]; rfl
  | proj S j e' _ => intro i e d L h h2; cases h; simp [Tree.isMark] at h2
  | _ => intro i e d L h; cases h

theorem find_unmark (hF : F.Pairwise fun K K' => (K.unmark r).type 0 ≠ (K'.unmark r).type 0) {K : Nest} {L : List Nest}
    (h : (if L.findIdx (fun K' => K'.type 0 = K.type 0) = L.length then L ++ [K] else L) <+: F) :
    (L.map (·.unmark r)).findIdx (fun K' => K'.type 0 = (K.unmark r).type 0) = L.findIdx fun K' => K'.type 0 = K.type 0 := by
  rw [List.findIdx_map]
  have key : ∀ A ∈ L, (A.unmark r).type 0 = (K.unmark r).type 0 → A.type 0 = K.type 0 := by
    intro A hA h1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
    by_cases hL : L.findIdx (fun K' => K'.type 0 = K.type 0) = L.length
    · rw [ite_eq_left hL] at h
      have hi' : i < (L ++ [K]).length := by simp; omega
      have hl : L.length < (L ++ [K]).length := by simp
      have := List.pairwise_iff_getElem.mp (hF.sublist h.sublist) i L.length hi' hl hi
      simp only [List.getElem_append_left hi, List.getElem_concat_length] at this
      exact absurd h1 this
    · rw [ite_eq_right hL] at h
      have hj : L.findIdx (fun K' => K'.type 0 = K.type 0) < L.length := Nat.lt_of_le_of_ne List.findIdx_le_length hL
      have hj' := List.findIdx_getElem (w := hj)
      simp only [decide_eq_true_eq] at hj'
      have hu : (L[i].unmark r).type 0 = (L[L.findIdx fun K' => K'.type 0 = K.type 0].unmark r).type 0 := by
        rw [h1, ← Nest.unmark_type, ← Nest.unmark_type, hj']
      have hp := List.pairwise_iff_getElem.mp (hF.sublist h.sublist)
      rcases Nat.lt_trichotomy i (L.findIdx fun K' => K'.type 0 = K.type 0) with h2 | h2 | h2
      · exact absurd hu (hp _ _ hi hj h2)
      · simp only [h2]; exact hj'
      · exact absurd hu.symm (hp _ _ hj hi h2)
  have : ∀ (M : List Nest), (∀ A ∈ M, A ∈ L) → M.findIdx ((fun K' => decide (K'.type 0 = (K.unmark r).type 0)) ∘ fun x => x.unmark r) =
      M.findIdx fun K' => decide (K'.type 0 = K.type 0) := by
    intro M
    induction M with
    | nil => exact fun _ => rfl
    | cons A M ih =>
      intro hM
      have e : decide ((A.unmark r).type 0 = (K.unmark r).type 0) = decide (A.type 0 = K.type 0) := by
        refine decide_eq_decide.mpr ⟨key A (hM A (.head _)), fun h => ?_⟩
        rw [← Nest.unmark_type, ← Nest.unmark_type, h]
      simp only [List.findIdx_cons, Function.comp_apply, e, ih fun B hB => hM B (.tail _ hB)]
  exact this L fun _ h => h

include hf in
theorem unnest_unmark (hr : b.mark ∉ b.typeNames) (hm : r = b.mark) (hF : F.Pairwise fun K K' => (K.unmark r).type 0 ≠ (K'.unmark r).type 0) (t : Tree) :
    ∀ {d L x}, b.unnest find' d t L = some x → x.2 <+: F →
      (b.unmark r).unnest find d (t.unmark r) (L.map (·.unmark r)) = some (x.1.unmark r, x.2.map (·.unmark r)) := by
  subst hm
  have mk : (b.unmark b.mark).mark = b.mark := rfl
  have key {d t L x y} (h : b.unnest find' d t L = some x) (e : b.nestAt find' d t = some y) (hx : x.2 <+: F) :
      (b.unmark b.mark).unnest find d (t.unmark b.mark) (L.map (·.unmark b.mark)) = some (x.1.unmark b.mark, x.2.map (·.unmark b.mark)) := by
    have h0 : ∀ i e as, t.spine [] ≠ (.proj b.mark i e, as) := by
      intro i e' as h1
      rw [nestAt_nil fun c us as h2 => by rw [h1] at h2; cases h2] at e; cases e
    have h1 := nestAt_unmark hf hr (d := d) h0
    rw [e, Option.map_some] at h1
    obtain ⟨K, s, is⟩ := y
    unfold unnest at h ⊢
    simp only [e] at h
    simp only [h1]
    split at h
    · next h2 =>
      cases h
      have h3 : (((K.unmark b.mark).type s).lift d 0).apps (is.map (·.unmark b.mark)) = t.unmark b.mark := by
        rw [← Nest.unmark_type, ← Tree.unmark_lift, ← Tree.unmark_apps, h2]
      rw [ite_eq_left h3]
      refine congrArg some ?_
      have h4 := find_unmark hF hx
      have h5 : ((if L.findIdx (fun K' => K'.type 0 = K.type 0) = L.length then L ++ [K] else L).map (·.unmark b.mark)) =
          if L.findIdx (fun K' => K'.type 0 = K.type 0) = L.length then L.map (·.unmark b.mark) ++ [K.unmark b.mark] else L.map (·.unmark b.mark) := by
        split <;> simp
      simp only [h4, List.length_map, h5]
      refine Prod.ext ?_ rfl
      dsimp only
      rw [Tree.unmark_apps, ← h5, ← List.map_take, List.map_map]
      refine congrArg (Tree.apps · _) ?_
      rw [Tree.ownApp, Tree.ownApp, Tree.unmark_apps, List.map_map]
      rfl
    · cases h
  have none' {d t} (e : b.nestAt find' d t = none) (h0 : ∀ i e as, t.spine [] ≠ (.proj b.mark i e, as)) :
      (b.unmark b.mark).nestAt find d (t.unmark b.mark) = none := by rw [nestAt_unmark hf hr h0, e]; rfl
  induction t with
  | app f a h1 h2 =>
    intro d L x h hx
    cases e : b.nestAt find' d (.app f a) with
    | some y => exact key h e hx
    | none =>
      have h0 : ∀ i e as, (Tree.app f a).spine [] ≠ (.proj b.mark i e, as) := fun i e' as h3 => by
        rw [unnest_marked _ (congrArg Prod.fst h3) rfl] at h; cases h
      have e' := none' e h0
      unfold unnest at h ⊢
      simp only [Tree.unmark] at e' ⊢
      simp only [e] at h
      simp only [e', mk, Tree.unmark_not_mark]
      split at h
      · cases h
      obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
      rw [h1 h3 ((unnest_prefix _ (x := z) h5).trans hx)]
      simp only [Option.bind_some, h2 (x := z) h5 hx, Option.map_some]
      rfl
  | lam f a h1 h2 | pi f a h1 h2 =>
    intro d L x h hx
    unfold unnest at h ⊢
    simp only [Tree.unmark, nestAt, Tree.spine] at h ⊢
    obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
    rw [h1 h3 ((unnest_prefix _ (x := z) h5).trans hx)]
    simp only [Option.bind_some, h2 (x := z) h5 hx, Option.map_some]
    rfl
  | letE A v a h1 h2 h3 =>
    intro d L x h hx
    unfold unnest at h ⊢
    simp only [Tree.unmark, nestAt, Tree.spine] at h ⊢
    obtain ⟨y, h4, h5⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h6, h7⟩ := Option.bind_eq_some_iff.mp h5
    obtain ⟨w, h8, rfl⟩ := Option.map_eq_some_iff.mp h7
    have p := (unnest_prefix _ (x := w) h8).trans hx
    rw [h1 h4 ((unnest_prefix _ h6).trans p)]
    simp only [Option.bind_some, h2 h6 p, h3 (x := w) h8 hx, Option.map_some]
    rfl
  | proj S i e h1 =>
    intro d L x h hx
    unfold unnest at h
    simp only [nestAt, Tree.spine] at h
    obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.mp h
    have h5 := h1 (x := y) h4 hx
    by_cases hS : S = b.mark
    · simp only [Tree.unmark, ite_eq_left hS]; exact h5
    · simp only [Tree.unmark, ite_eq_right hS]
      unfold unnest
      simp only [nestAt, Tree.spine, h5, Option.map_some]
  | const c us =>
    intro d L x h hx
    cases e : b.nestAt find' d (.const c us) with
    | some y => exact key h e hx
    | none =>
      have e' := none' e (fun _ _ _ => nofun)
      unfold unnest at h ⊢
      simp only [Tree.unmark] at e' ⊢
      simp only [e] at h
      simp only [e']
      cases h; rfl
  | _ => intro d L x h hx; unfold unnest at h ⊢; simp only [nestAt, Tree.spine, Tree.unmark] at h ⊢; cases h; rfl

theorem thread_map {α β α' β' : Type} {f : α → List Nest → Option (β × List Nest)} {g : α' → List Nest → Option (β' × List Nest)} {u : α → α'} {w : β → β'}
    (hp : ∀ {a L x}, f a L = some x → L <+: x.2)
    (hs : ∀ {a L x}, f a L = some x → x.2 <+: F → g (u a) (L.map (·.unmark r)) = some (w x.1, x.2.map (·.unmark r))) :
    ∀ {as : List α} {L x}, thread f as L = some x → x.2 <+: F → thread g (as.map u) (L.map (·.unmark r)) = some (x.1.map w, x.2.map (·.unmark r))
  | [], _, _, h, _ => by cases h; rfl
  | a :: as, L, x, h, hx => by
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    rw [List.map_cons, thread, hs h1 ((thread_prefix (f := f) (x := z) hp h3).trans hx)]
    simp only [Option.bind_some, thread_map (f := f) (g := g) (x := z) hp hs h3 hx, Option.map_some]
    rfl

include hf in
theorem unnestFrom_unmark (hr : b.mark ∉ b.typeNames) (hm : r = b.mark) (hF : F.Pairwise fun K K' => (K.unmark r).type 0 ≠ (K'.unmark r).type 0) : ∀ {n i L x},
    b.unnestFrom find' n i L = some x → x.2 <+: F →
      (b.unmark r).unnestFrom find n i (L.map (·.unmark r)) = some (x.1.map (·.map (·.unmark r)), x.2.map (·.unmark r))
  | 0, _, _, _, h, _ => by cases h
  | n + 1, i, L, x, h, hx => by
    have e : ((b.unmark r).self :: L.map (·.unmark r))[i]? = ((b.self :: L)[i]?).map (·.unmark r) := by
      rw [← List.getElem?_map, List.map_cons]
      refine congrArg (fun K : Nest => (K :: L.map (·.unmark r))[i]?) ?_
      simp only [self, Nest.unmark, List.map_map]
      rfl
    rw [unnestFrom] at h ⊢
    rw [e]
    split at h
    · next h1 => rw [h1]; cases h; rfl
    · next K h1 =>
      rw [h1]
      obtain ⟨y, h2, h3⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
      have p := (unnestFrom_prefix (x := z) h4).trans hx
      have h5 := thread_map (F := F) (r := r) (f := thread (b.unnest find' 0)) (g := thread ((b.unmark r).unnest find 0)) (thread_prefix (unnest_prefix _))
        (fun h hx => thread_map (F := F) (r := r) (f := b.unnest find' 0) (unnest_prefix _) (fun h hx => unnest_unmark hf hr hm hF _ h hx) h hx) h2 p
      have h6 : (K.unmark r).block.types.map (fun t => ((K.unmark r).block.ctorsOf t.name).map fun k => (K.unmark r).rest k.params k.type) =
          (K.block.types.map fun t => (K.block.ctorsOf t.name).map fun k => K.rest k.params k.type).map (·.map (·.unmark r)) := ctorTexts_unmark r K
      simp only [Option.map_some, h6, h5, Option.bind_some, unnestFrom_unmark hr hm hF (x := z) h4 hx]
      simp

include hf in
theorem Unnests.unmark (hr : b.mark ∉ b.typeNames) (hm : r = b.mark) {L : List Nest} {cs : List (List Tree)} (h : b.Unnests find' L cs)
    (hL : L.Pairwise fun K K' => (K.unmark b.mark).type 0 ≠ (K'.unmark b.mark).type 0) :
    (b.unmark r).Unnests find (L.map (·.unmark r)) (cs.map (·.map (·.unmark r))) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, unnestFrom_unmark hf hr hm (hm ▸ hL) h (List.prefix_refl _)⟩

end

structure SameSource (b₁ b₂ : RawBlock) : Prop where
  params : b₁.params = b₂.params
  nparams : b₁.nparams = b₂.nparams
  names : b₁.typeNames = b₂.typeNames
  ctors : (b₁.types.map fun t => (b₁.ctorsOf t.name).map fun k => (k.params, k.type)) = b₂.types.map fun t => (b₂.ctorsOf t.name).map fun k => (k.params, k.type)
  types : (b₁.types.map fun t => (t.params, t.type)) = b₂.types.map fun t => (t.params, t.type)

variable {b₁ b₂ : RawBlock} (h : SameSource b₁ b₂)
include h

theorem unnest_source (t : Tree) : ∀ d L, b₁.unnest find d t L = b₂.unnest find d t L := by
  have e (d t) : b₁.nestAt find d t = b₂.nestAt find d t := by unfold nestAt; rw [h.names]
  have hm : b₁.mark = b₂.mark := by unfold mark; rw [h.names]
  induction t with
  | app f a h1 h2 => intro d L; unfold unnest; simp only [e, auxName, hm, h.names, h.params, h.nparams, h1, h2]
  | lam f a h1 h2 | pi f a h1 h2 => intro d L; unfold unnest; simp only [e, auxName, h.names, h.params, h.nparams, h1, h2]
  | letE A v t h1 h2 h3 => intro d L; unfold unnest; simp only [e, auxName, h.names, h.params, h.nparams, h1, h2, h3]
  | proj S i e' h1 => intro d L; unfold unnest; simp only [e, auxName, h.names, h.params, h.nparams, h1]
  | atom | bvar | sort | const | lit => intro d L; unfold unnest; simp only [e, auxName, h.names, h.params, h.nparams]

theorem self_rest (ps : List Name) (t : Tree) : b₁.self.rest ps t = b₂.self.rest ps t := by
  simp only [self, Nest.rest, RawBlock.rest, h.params, h.nparams]

theorem unnestFrom_source : ∀ n i L, b₁.unnestFrom find n i L = b₂.unnestFrom find n i L := by
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i L
    have e : b₁.unnest find 0 = b₂.unnest find 0 := funext fun t => funext fun L => unnest_source h t 0 L
    have hc := congrArg (List.map (List.map fun x : List Name × Tree => b₂.self.rest x.1 x.2)) h.ctors
    simp only [List.map_map, Function.comp_def] at hc
    rw [unnestFrom, unnestFrom]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, e, ih]
      have hc' : (b₁.self.block.types.map fun t => (b₁.self.block.ctorsOf t.name).map fun k => b₁.self.rest k.params k.type) =
          b₂.self.block.types.map fun t => (b₂.self.block.ctorsOf t.name).map fun k => b₂.self.rest k.params k.type := by
        simp only [self_rest h]; exact hc
      rw [hc']
    | succ i => simp only [List.getElem?_cons_succ, e, ih]

theorem unnests_source {L cs} : b₁.Unnests find L cs ↔ b₂.Unnests find L cs := by
  unfold Unnests
  simp only [unnestFrom_source h]

theorem unnestedTypes_source (L : List Nest) : b₁.unnestedTypes L = b₂.unnestedTypes L := by
  have hc := congrArg (List.map fun x : List Name × Tree => b₂.self.rest x.1 x.2) h.types
  simp only [List.map_map, Function.comp_def] at hc
  have hc' : (b₁.self.block.types.map fun t => b₁.self.rest t.params t.type) = b₂.self.block.types.map fun t => b₂.self.rest t.params t.type := by
    simp only [self_rest h]; exact hc
  have ha : b₁.auxName = b₂.auxName := funext fun p => by unfold auxName; rw [h.names]
  unfold unnestedTypes
  rw [List.flatMap_cons, List.flatMap_cons, hc', h.names, ha]

end RawBlock

end Soulgem
