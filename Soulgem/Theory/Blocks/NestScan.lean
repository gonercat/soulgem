module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Blocks.Nests

/-! A scan of the constructors with a variable for each container shows what `unnest` gives for the constructors as they are written. -/

@[expose] public section

namespace Soulgem

open Metalean

namespace Tree

theorem lift_put_self (d : Nat) (t : Tree) : ∀ e, (t.lift d e).put (fun i => .bvar (i - d)) e = t := by
  induction t with
  | atom | sort | const | lit => exact fun _ => rfl
  | bvar i =>
    intro e
    simp only [lift]
    split
    · next h => simp only [put, ite_eq_left h]
    · next h => simp only [put, ite_eq_right (show ¬ i + d < e by omega), lift, Nat.not_lt_zero, ite_false]; congr 1; omega
  | app _ _ h1 h2 => exact fun e => by simp only [lift, put, h1, h2]
  | lam _ _ h1 h2 => exact fun e => by simp only [lift, put, h1, h2]
  | pi _ _ h1 h2 => exact fun e => by simp only [lift, put, h1, h2]
  | letE _ _ _ h1 h2 h3 => exact fun e => by simp only [lift, put, h1, h2, h3]
  | proj _ _ _ h => exact fun e => by simp only [lift, put, h]

theorem names_lift (d : Nat) (t : Tree) : ∀ e, (t.lift d e).names = t.names := by
  induction t <;> intro e <;> simp_all only [lift, names]

theorem names_put {W : Nat → Tree} {n : Name} {t : Tree} : ∀ {d}, n ∈ (t.put W d).names → n ∈ t.names ∨ ∃ i, t.reads (d + i) ∧ n ∈ (W i).names := by
  induction t with
  | atom | sort | const | lit => exact fun h => .inl h
  | bvar i =>
    intro d h
    simp only [put] at h
    split at h
    · exact .inl h
    · rw [names_lift] at h
      exact .inr ⟨i - d, by simp only [reads]; omega, h⟩
  | app _ _ h1 h2 =>
    rintro d (h | h)
    · exact (h1 h).imp .inl fun ⟨i, h, h'⟩ => ⟨i, .inl h, h'⟩
    · exact (h2 h).imp .inr fun ⟨i, h, h'⟩ => ⟨i, .inr h, h'⟩
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    rintro d (h | h)
    · exact (h1 h).imp .inl fun ⟨i, h, h'⟩ => ⟨i, .inl h, h'⟩
    · exact (h2 h).imp .inr fun ⟨i, h, h'⟩ => ⟨i, .inr (by rwa [Nat.add_right_comm] at h), h'⟩
  | letE _ _ _ h1 h2 h3 =>
    rintro d ((h | h) | h)
    · exact (h1 h).imp (.inl ∘ .inl) fun ⟨i, h, h'⟩ => ⟨i, .inl h, h'⟩
    · exact (h2 h).imp (.inl ∘ .inr) fun ⟨i, h, h'⟩ => ⟨i, .inr (.inl h), h'⟩
    · exact (h3 h).imp .inr fun ⟨i, h, h'⟩ => ⟨i, .inr (.inr (by rwa [Nat.add_right_comm] at h)), h'⟩
  | proj _ _ _ h1 =>
    rintro d (h | h)
    · exact .inl (.inl h)
    · exact (h1 h).imp .inr id

theorem mem_names_apps {n : Name} : ∀ {as : List Tree} {f : Tree}, n ∈ (f.apps as).names ↔ n ∈ f.names ∨ ∃ a ∈ as, n ∈ a.names
  | [], f => by simp [apps]
  | a :: as, f => (mem_names_apps (as := as) (f := .app f a)).trans (by simp only [names, Set.mem_union, List.mem_cons, exists_eq_or_imp, or_assoc])

theorem spine_put (W : Nat → Tree) (d : Nat) (t : Tree) : ∀ as, (t.put W d).spine (as.map (·.put W d)) =
    ((t.spine as).1.put W d).spine ((t.spine as).2.map (·.put W d)) := by
  induction t with
  | app f a h _ => exact fun as => h (a :: as)
  | _ => exact fun _ => rfl

theorem spine_head (t : Tree) : ∀ as f a, (t.spine as).1 ≠ .app f a := by
  induction t with
  | app f a h _ => exact fun as => h (a :: as)
  | _ => exact fun _ _ _ => nofun

theorem lift_apps_map (s d : Nat) : ∀ (as : List Tree) (f : Tree), (f.apps as).lift s d = (f.lift s d).apps (as.map (·.lift s d))
  | [], _ => rfl
  | a :: as, f => lift_apps_map s d as (.app f a)

theorem spine_reads (t : Tree) : ∀ {as a i}, a ∈ (t.spine as).2 → a.reads i → t.reads i ∨ ∃ a ∈ as, a.reads i := by
  induction t with
  | app f x h _ =>
    intro as a i h1 h2
    rcases h (as := x :: as) h1 h2 with h3 | ⟨y, h3, h4⟩
    · exact .inl (.inl h3)
    · rcases List.mem_cons.mp h3 with rfl | h3
      · exact .inl (.inr h4)
      · exact .inr ⟨y, h3, h4⟩
  | _ => exact fun h1 h2 => .inr ⟨_, h1, h2⟩

theorem unmark_reads {r : Name} {i : Nat} {t : Tree} : (t.unmark r).reads i ↔ t.reads i := by
  induction t generalizing i with
  | proj S j e ih => simp only [unmark]; split <;> exact ih
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact or_congr h1 h2
  | letE _ _ _ h1 h2 h3 => exact or_congr h1 (or_congr h2 h3)
  | _ => exact Iff.rfl

theorem lift_ownApp (S : Name) (ps : List Name) (np d : Nat) : (ownApp S ps np np).lift d 0 = ownApp S ps np (np + d) := by
  simp only [ownApp, lift_apps_map, List.map_map, lift]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [Function.comp_apply, lift, Nat.not_lt_zero, ite_false, bvar.injEq]
  omega

theorem names_ownApp {S n : Name} {ps : List Name} {np d : Nat} (h : n ∈ (ownApp S ps np d).names) : n = S := by
  rcases mem_names_apps.mp h with h | ⟨a, h1, h2⟩
  · exact h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    exact h2.elim

theorem put_same {W W' : Nat → Tree} {t : Tree} : ∀ {d}, (∀ i, t.reads (d + i) → W' i = W i) → t.put W d = t.put W' d := by
  induction t with
  | atom | sort | const | lit => exact fun _ => rfl
  | bvar i =>
    intro d h
    simp only [put]
    split
    · rfl
    · rw [h (i - d) (by simp only [reads]; omega)]
  | app _ _ h1 h2 => exact fun h => by simp only [put]; rw [h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr hi)]
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    exact fun h => by simp only [put]; rw [h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (by rwa [Nat.add_right_comm]))]
  | letE _ _ _ h1 h2 h3 =>
    exact fun h => by simp only [put]; rw [h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (.inl hi)), h3 fun i hi => h i (.inr (.inr (by rwa [Nat.add_right_comm])))]
  | proj _ _ _ h1 => exact fun h => by simp only [put]; rw [h1 h]

end Tree

namespace RawBlock

variable (find : Name → Option RawBlock) (κ : Nat → Option (Nat × Nat))

def Free (d : Nat) (t : Tree) : Prop :=
  (∀ i g s, (t.spine []).1 = .bvar (d + i) → κ i ≠ some (g + 1, s)) ∧
    ∀ c us as k, t.spine [] = (.const c us, as) → find c = some k → k.nparams ≤ as.length → ∀ a ∈ as.take k.nparams, ∀ i, a.reads (d + i) → κ i = none

inductive Heads (d : Nat) : Tree → (n n' : Nat) → Prop
  | old {i g s n} : κ i = some (g + 1, s) → g < n → Heads d (.bvar (d + i)) n n
  | new {i s n} : κ i = some (n + 1, s) → Heads d (.bvar (d + i)) n (n + 1)
  | arg {f a n n'} : Heads d f n n' → (∀ i g s, a.reads (d + i) → κ i ≠ some (g + 1, s)) → Heads d (.app f a) n n'

inductive Scans : (d : Nat) → Tree → (n n' : Nat) → Prop
  | bound {d i n} : i < d → Scans d (.bvar i) n n
  | plain {d i n} : κ i = none → Scans d (.bvar (d + i)) n n
  | own {d i s n} : κ i = some (0, s) → Scans d (.bvar (d + i)) n n
  | nest {d t n n'} : Heads κ d t n n' → Scans d t n n'
  | sort {d l n} : Scans d (.sort l) n n
  | const {d c us n} : Scans d (.const c us) n n
  | lit {d l n} : Scans d (.lit l) n n
  | app {d f a n n' n''} : Free find κ d (.app f a) → Scans d f n n' → Scans d a n' n'' → Scans d (.app f a) n n''
  | lam {d A t n n' n''} : Scans d A n n' → Scans (d + 1) t n' n'' → Scans d (.lam A t) n n''
  | pi {d A t n n' n''} : Scans d A n n' → Scans (d + 1) t n' n'' → Scans d (.pi A t) n n''
  | letE {d A v t n n₁ n₂ n'} : Scans d A n n₁ → Scans d v n₁ n₂ → Scans (d + 1) t n₂ n' → Scans d (.letE A v t) n n'
  | proj {d S i e n n'} : Scans d e n n' → Scans d (.proj S i e) n n'

variable (b : RawBlock) (Ks : List Nest) (W V : Nat → Tree)

structure Closers : Prop where
  homes : Homes find
  nodup : ∀ {c k}, find c = some k → k.typeNames.Nodup
  self : ∀ n ∈ b.typeNames, find n = none
  apart : Ks.Pairwise fun K K' => K.type 0 ≠ K'.type 0
  known : ∀ K ∈ Ks, Known find K ∧ K.args.length = K.block.nparams ∧ ∃ a ∈ K.args, ∃ n ∈ b.typeNames, n ∈ a.names
  plain : ∀ i, κ i = none → V i = W i ∧ ∃ j, W i = .bvar j
  own : ∀ i s, κ i = some (0, s) → ∃ S ∈ b.typeNames, V i = W i ∧ W i = .ownApp S b.params b.nparams b.nparams
  nest : ∀ i g s, κ i = some (g + 1, s) → ∃ K, Ks[g]? = some K ∧ s < K.block.types.length ∧ W i = K.type s ∧
    V i = .ownApp (b.auxName (((Ks.take g).map (·.block.types.length)).sum + s)) b.params b.nparams b.nparams

variable {find κ b Ks W V}

theorem nestAt_eq {d : Nat} {t : Tree} {c us as} (h : t.spine [] = (.const c us, as)) : b.nestAt find d t = (find c).bind fun k =>
    if k.nparams ≤ as.length ∧ ∃ a ∈ as.take k.nparams, ∃ n ∈ b.typeNames, n ∈ a.names then
      some (⟨k, us, (as.take k.nparams).map (·.put (fun i => .bvar (i - d)) 0)⟩, k.typeNames.idxOf c, as.drop k.nparams)
    else none := by
  unfold nestAt
  rw [h]

theorem nestAt_none {d : Nat} {t : Tree} (h : ∀ c us as, t.spine [] = (.const c us, as) → find c = none) : b.nestAt find d t = none := by
  unfold nestAt
  split
  · next c us as e => rw [h c us as e]; rfl
  · rfl

theorem unnest_leaf {t f : Tree} {as : List Tree} (ht : t = f.apps as) (hf : ∀ g a, f ≠ .app g a) (h : ∀ c us, f = .const c us → find c = none)
    (hm : f.isMark b.mark = false) (hl : ∀ {d L}, b.unnest find d f L = some (f, L)) (has : ∀ a ∈ as, ∃ j, a = .bvar j) :
    ∀ {d L}, b.unnest find d t L = some (t, L) := by
  subst ht
  have hs : (f.spine []) = (f, []) := by
    cases f with
    | app g a => exact absurd rfl (hf g a)
    | _ => rfl
  induction as using List.reverseRecOn with
  | nil => exact fun {_ _} => hl
  | append_singleton as a ih =>
    intro d L
    have e : f.apps (as ++ [a]) = .app (f.apps as) a := by
      have : ∀ (l : List Tree) (f : Tree), f.apps (l ++ [a]) = .app (f.apps l) a := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons x l ih => exact fun f => ih (.app f x)
      exact this as f
    have hsp : (f.apps (as ++ [a])).spine [] = (f, as ++ [a]) := by
      have : ∀ (l : List Tree), f.spine l = (f, l) := fun l => by
        cases f with
        | app g a => exact absurd rfl (hf g a)
        | _ => rfl
      rw [Tree.spine_eq, List.append_nil, this]
    have hn : b.nestAt find d (f.apps (as ++ [a])) = none := nestAt_none fun c us as' h1 => h c us (congrArg Prod.fst (hsp.symm.trans h1))
    have hk : (f.apps as).isMark b.mark = false := by
      cases as using List.reverseRecOn with
      | nil => exact hm
      | append_singleton as x _ =>
        have : ∀ (l : List Tree) (f : Tree), f.apps (l ++ [x]) = .app (f.apps l) x := fun l => by
          induction l with
          | nil => exact fun _ => rfl
          | cons x l ih => exact fun f => ih (.app f x)
        rw [this]; rfl
    obtain ⟨j, rfl⟩ := has a (by simp)
    rw [e] at hn ⊢
    unfold unnest
    simp only [hn, hk]
    rw [ih fun a ha => has a (List.mem_append_left _ ha)]
    simp [unnest, nestAt, Tree.spine]

theorem unnest_bvar (j : Nat) {d L} : b.unnest find d (.bvar j) L = some (.bvar j, L) := by
  unfold unnest; simp only [nestAt, Tree.spine]

theorem unnest_ownApp (C : Closers find κ b Ks W V) {S : Name} (hS : S ∈ b.typeNames) (np e : Nat) {d L} :
    b.unnest find d (.ownApp S b.params np e) L = some (.ownApp S b.params np e, L) :=
  unnest_leaf (f := .const S (b.params.map .param)) rfl (fun _ _ => nofun) (fun c us h => by cases h; exact C.self S hS) rfl
    (fun {d L} => by unfold unnest; simp only [nestAt_none (find := find) (b := b) (t := .const S (b.params.map .param)) (d := d)
      (fun c us as h => by cases h; exact C.self S hS)]) (fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact ⟨_, rfl⟩)

theorem nestAt_type (C : Closers find κ b Ks W V) {K : Nest} (hK : K ∈ Ks) {s : Nat} (hs : s < K.block.types.length) (d : Nat) (is : List Tree) :
    b.nestAt find d (((K.type s).lift d 0).apps is) = some (K, s, is) := by
  obtain ⟨⟨c, hc⟩, h1, a, ha, n, hn, h2⟩ := C.known K hK
  have hs' : s < K.block.typeNames.length := by simpa [typeNames] using hs
  have h3 : find (K.block.typeNames[s]) = some K.block := (C.homes hc).2 _ (List.getElem_mem hs')
  have h4 : (((K.type s).lift d 0).apps is).spine [] = (.const K.block.typeNames[s] K.levels, K.args.map (·.lift d 0) ++ is) := by
    rw [Tree.spine_eq, Nest.type, Tree.lift_apps_map, Tree.spine_eq, List.append_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs']
    rfl
  have hl : (K.args.map (·.lift d 0)).length = K.block.nparams := by rw [List.length_map, h1]
  have h5 : (K.args.map (·.lift d 0)).map (·.put (fun i => .bvar (i - d)) 0) = K.args := by
    simp only [List.map_map]
    exact (List.map_congr_left fun x _ => Tree.lift_put_self d x 0).trans (List.map_id _)
  have h6 : (K.args.map (·.lift d 0) ++ is).take K.block.nparams = K.args.map (·.lift d 0) := by rw [← hl, List.take_left]
  have h7 : (K.args.map (·.lift d 0) ++ is).drop K.block.nparams = is := by rw [← hl, List.drop_left]
  rw [nestAt_eq h4, h3, Option.bind_some, h6, h7, ite_eq_left ⟨by rw [List.length_append, hl]; exact Nat.le_add_right _ _, _, List.mem_map_of_mem ha, n, hn,
    by rwa [Tree.names_lift]⟩, h5, (C.nodup hc).idxOf_getElem s hs']

theorem nestAt_free (C : Closers find κ b Ks W V) {d : Nat} {f a : Tree} (h : Free find κ d (.app f a))
    (hG : ∀ n ∈ b.typeNames, n ∉ (Tree.app f a).names) : b.nestAt find d ((Tree.app f a).put W d) = none := by
  have h1 := Tree.spine_put W d (.app f a) []
  have h2 := Tree.spine_head (.app f a) []
  have h4 := (Tree.app f a).apps_spine []
  obtain ⟨hv, h⟩ := h
  generalize (Tree.app f a).spine [] = x at h hv h1 h2 h4
  obtain ⟨g, as⟩ := x
  simp only [List.map_nil] at h1 h2 h4 hv
  cases g with
  | app => exact absurd rfl (h2 _ _)
  | const c us =>
    rw [nestAt_eq (c := c) (us := us) (as := as.map (·.put W d)) h1]
    cases hc : find c with
    | none => rfl
    | some k =>
      rw [Option.bind_some, ite_eq_right]
      rintro ⟨h5, _, h6, n, h7, h8⟩
      rw [← List.map_take] at h6
      obtain ⟨x, h9, rfl⟩ := List.mem_map.mp h6
      rcases Tree.names_put h8 with h8 | ⟨i, h8, h10⟩
      · refine hG n h7 ?_
        have h11 : n ∈ ((Tree.const c us).apps as).names := Tree.mem_names_apps.mpr (.inr ⟨x, List.mem_of_mem_take h9, h8⟩)
        rwa [show (Tree.const c us).apps as = .app f a from h4] at h11
      · obtain ⟨_, j, h11⟩ := C.plain i (h c us as k rfl hc (by simpa using h5) x h9 i h8)
        rw [h11] at h10
        exact h10.elim
  | bvar i =>
    by_cases hi : i < d
    · refine nestAt_none fun c us as' e => ?_
      rw [h1, Tree.put, ite_eq_left hi] at e
      cases e
    · rw [Tree.put, ite_eq_right hi] at h1
      cases hk : κ (i - d) with
      | none =>
        obtain ⟨_, j, h5⟩ := C.plain _ hk
        refine nestAt_none fun c us as' e => ?_
        rw [h1, h5] at e
        cases e
      | some x =>
        obtain ⟨_ | g, s⟩ := x
        · obtain ⟨S, h5, _, h6⟩ := C.own _ s hk
          rw [h6, Tree.lift_ownApp, Tree.ownApp, Tree.spine_eq] at h1
          refine nestAt_none fun c us as' e => ?_
          rw [h1] at e
          cases e
          exact C.self _ h5
        · exact absurd hk (hv (i - d) g s (by rw [Nat.add_sub_of_le (Nat.not_lt.mp hi)]))
  | _ =>
    refine nestAt_none fun c us as' e => ?_
    rw [h1] at e
    cases e

theorem take_findIdx (C : Closers find κ b Ks W V) {g n : Nat} {K : Nest} (hK : Ks[g]? = some K) (hg : g ≤ n) (hn : n ≤ Ks.length) :
    (Ks.take n).findIdx (fun K' => K'.type 0 = K.type 0) = g := by
  have hl : (Ks.take n).length = n := by rw [List.length_take]; omega
  obtain ⟨l2, h2⟩ := List.getElem?_eq_some_iff.mp hK
  have hno (i : Nat) (hi : i < n) (hig : i ≠ g) : (Ks.take n)[i].type 0 ≠ K.type 0 := by
    rw [List.getElem_take, ← h2]
    rcases Nat.lt_or_gt_of_ne hig with h8 | h8
    · exact List.pairwise_iff_getElem.mp C.apart _ _ (by omega) l2 h8
    · exact (List.pairwise_iff_getElem.mp C.apart _ _ l2 (by omega) h8).symm
  by_cases hgn : g < n
  · exact (List.findIdx_eq (by omega)).mpr ⟨by simp [h2], fun j hj => by simpa using hno j (by omega) (by omega)⟩
  · obtain rfl : g = n := by omega
    refine (List.findIdx_eq_length.mpr fun A hA => ?_).trans hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
    simpa using hno i (by omega) (by omega)

theorem Heads.unnest (C : Closers find κ b Ks W V) {d n n' : Nat} {G : Tree} (h : Heads κ d G n n') (is : List Tree) {t t' : Tree}
    (ht : t = (G.put W d).apps is) (ht' : t' = (G.put V d).apps is) (hn : n ≤ Ks.length) :
    b.unnest find d t (Ks.take n) = some (t', Ks.take n') ∧ n' ≤ Ks.length := by
  have here (i : Nat) (X : Nat → Tree) : (Tree.bvar (d + i)).put X d = (X i).lift d 0 := by
    rw [Tree.put, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have key {i g s : Nat} (hi : κ i = some (g + 1, s)) (hg : g ≤ n) (is : List Tree) :
      b.unnest find d (((Tree.bvar (d + i)).put W d).apps is) (Ks.take n) = some (((Tree.bvar (d + i)).put V d).apps is, Ks.take (if g < n then n else n + 1)) ∧
        (if g < n then n else n + 1) ≤ Ks.length := by
    obtain ⟨K, h1, h2, h3, h4⟩ := C.nest i g s hi
    obtain ⟨l2, h5⟩ := List.getElem?_eq_some_iff.mp h1
    have hl : (Ks.take n).length = n := by rw [List.length_take]; omega
    have h6 : (if g = n then Ks.take n ++ [K] else Ks.take n) = Ks.take (if g < n then n else n + 1) := by
      by_cases hgn : g < n
      · rw [ite_eq_right (by omega), ite_eq_left hgn]
      · obtain rfl : g = n := by omega
        rw [ite_eq_left rfl, ite_eq_right hgn, List.take_add_one, h1]; rfl
    refine ⟨?_, by split <;> omega⟩
    rw [here, here, h3, h4]
    unfold RawBlock.unnest
    simp only [nestAt_type C (List.mem_of_getElem? h1) h2, take_findIdx C h1 hg hn, hl, ite_true, h6]
    refine congrArg some (Prod.ext ?_ rfl)
    dsimp only
    rw [Tree.lift_ownApp, List.take_take, Nat.min_eq_left (by split <;> omega)]
  induction h generalizing is t t' with
  | @old i g s n hi hg => subst ht ht'; have := key hi (Nat.le_of_lt hg) is; rwa [ite_eq_left hg] at this
  | @new i s n hi => subst ht ht'; have := key hi (Nat.le_refl _) is; rwa [ite_eq_right (Nat.lt_irrefl _)] at this
  | @arg f a n n' _ ha ih =>
    refine ih (a.put W d :: is) ht ?_ hn key
    rw [ht']
    refine congrArg (fun x => (Tree.app (f.put V d) x).apps is) ?_
    refine Tree.put_same fun i hi => ?_
    cases hk : κ i with
    | none => exact (C.plain i hk).1.symm
    | some x =>
      obtain ⟨_ | g, s⟩ := x
      · obtain ⟨_, _, h, _⟩ := C.own i s hk; exact h.symm
      · exact absurd hk (ha i g s hi)

def _root_.Soulgem.Tree.FreeFns (r : Name) : Tree → Prop
  | .app f a => f.isMark r = false ∧ f.FreeFns r ∧ a.FreeFns r
  | .lam A b | .pi A b => A.FreeFns r ∧ b.FreeFns r
  | .letE A v b => A.FreeFns r ∧ v.FreeFns r ∧ b.FreeFns r
  | .proj _ _ e => e.FreeFns r
  | _ => True

theorem _root_.Soulgem.Tree.freeFns_of {r : Name} : ∀ {t : Tree}, r ∉ t.names → t.FreeFns r
  | .app f a, h => ⟨by cases f with
      | proj S i e => simpa [Tree.isMark] using fun e : S = r => h (.inl (.inl e.symm))
      | _ => rfl, freeFns_of fun h' => h (.inl h'), freeFns_of fun h' => h (.inr h')⟩
  | .lam _ _, h | .pi _ _, h => ⟨freeFns_of fun h' => h (.inl h'), freeFns_of fun h' => h (.inr h')⟩
  | .letE _ _ _, h => ⟨freeFns_of fun h' => h (.inl (.inl h')), freeFns_of fun h' => h (.inl (.inr h')), freeFns_of fun h' => h (.inr h')⟩
  | .proj _ _ e, h => freeFns_of (t := e) fun h' => h (.inr h')
  | .atom .., _ | .bvar _, _ | .sort _, _ | .const .., _ | .lit _, _ => trivial

theorem put_not_mark (C : Closers find κ b Ks W V) {f : Tree} {d : Nat} (h : f.isMark b.mark = false) : (f.put W d).isMark b.mark = false := by
  have ap : ∀ (as : List Tree) (c : Name) us d, (((Tree.const c us).apps as).lift d 0).isMark b.mark = false := by
    intro as c us d
    cases as using List.reverseRecOn with
    | nil => rfl
    | append_singleton as x _ =>
      have : ∀ (l : List Tree) (f : Tree), f.apps (l ++ [x]) = .app (f.apps l) x := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons x l ih => exact fun f => ih (.app f x)
      rw [this]; rfl
  cases f with
  | bvar i =>
    simp only [Tree.put]
    split
    · rfl
    · cases hk : κ (i - d) with
      | none => obtain ⟨_, j, h1⟩ := C.plain _ hk; rw [h1]; rfl
      | some x =>
        obtain ⟨_ | g, s⟩ := x
        · obtain ⟨S, _, _, h1⟩ := C.own _ s hk; rw [h1]; exact ap _ _ _ _
        · obtain ⟨K, _, _, h1, _⟩ := C.nest _ g s hk; rw [h1]; exact ap _ _ _ _
  | proj S i e =>
    exact h
  | _ => rfl

theorem Scans.unnest (C : Closers find κ b Ks W V) {d n n' : Nat} {G : Tree} (h : Scans find κ d G n n') :
    (∀ m ∈ b.typeNames, m ∉ G.names) → G.FreeFns b.mark → n ≤ Ks.length → b.unnest find d (G.put W d) (Ks.take n) = some (G.put V d, Ks.take n') ∧ n' ≤ Ks.length := by
  have here (d i : Nat) (X : Nat → Tree) : (Tree.bvar (d + i)).put X d = (X i).lift d 0 := by
    rw [Tree.put, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  induction h with
  | @bound d i n hi =>
    intro _ _ hn
    rw [Tree.put, ite_eq_left hi, Tree.put, ite_eq_left hi]
    exact ⟨unnest_bvar i, hn⟩
  | @plain d i n hi =>
    intro _ _ hn
    obtain ⟨h1, j, h2⟩ := C.plain i hi
    rw [here, here, h1, h2]
    exact ⟨unnest_bvar _, hn⟩
  | @own d i s n hi =>
    intro _ _ hn
    obtain ⟨S, h1, h2, h3⟩ := C.own i s hi
    rw [here, here, h2, h3, Tree.lift_ownApp]
    exact ⟨unnest_ownApp C h1 _ _, hn⟩
  | nest h => exact fun _ _ hn => h.unnest C [] rfl rfl hn
  | sort => exact fun _ _ hn => ⟨by unfold RawBlock.unnest; simp only [Tree.put, nestAt, Tree.spine], hn⟩
  | lit => exact fun _ _ hn => ⟨by unfold RawBlock.unnest; simp only [Tree.put, nestAt, Tree.spine], hn⟩
  | @const d c us _ =>
    intro _ _ hn
    have e : b.nestAt find d (.const c us) = none := by
      rw [nestAt_eq rfl]
      cases find c with
      | none => rfl
      | some k => rw [Option.bind_some, ite_eq_right]; rintro ⟨_, _, h, _⟩; simp at h
    exact ⟨by unfold RawBlock.unnest; simp only [Tree.put, e], hn⟩
  | @app d f a _ _ _ hF _ _ i1 i2 =>
    intro hG hM hn
    have e := nestAt_free C hF hG
    obtain ⟨h3, h5⟩ := i1 (fun m hm hc => hG m hm (.inl hc)) hM.2.1 hn
    obtain ⟨h6, h8⟩ := i2 (fun m hm hc => hG m hm (.inr hc)) hM.2.2 h5
    refine ⟨?_, h8⟩
    have hk := put_not_mark C (d := d) hM.1
    simp only [Tree.put] at e ⊢
    unfold RawBlock.unnest
    simp [e, h3, h6, hk]
  | lam _ _ i1 i2 =>
    intro hG hM hn
    obtain ⟨h3, h5⟩ := i1 (fun m hm hc => hG m hm (.inl hc)) hM.1 hn
    obtain ⟨h6, h8⟩ := i2 (fun m hm hc => hG m hm (.inr hc)) hM.2 h5
    refine ⟨?_, h8⟩
    simp only [Tree.put]
    unfold RawBlock.unnest
    simp only [nestAt, Tree.spine, h3, h6, Option.bind_some, Option.map_some]
  | pi _ _ i1 i2 =>
    intro hG hM hn
    obtain ⟨h3, h5⟩ := i1 (fun m hm hc => hG m hm (.inl hc)) hM.1 hn
    obtain ⟨h6, h8⟩ := i2 (fun m hm hc => hG m hm (.inr hc)) hM.2 h5
    refine ⟨?_, h8⟩
    simp only [Tree.put]
    unfold RawBlock.unnest
    simp only [nestAt, Tree.spine, h3, h6, Option.bind_some, Option.map_some]
  | letE _ _ _ i1 i2 i3 =>
    intro hG hM hn
    obtain ⟨h4, h6⟩ := i1 (fun m hm hc => hG m hm (.inl (.inl hc))) hM.1 hn
    obtain ⟨h7, h9⟩ := i2 (fun m hm hc => hG m hm (.inl (.inr hc))) hM.2.1 h6
    obtain ⟨h10, h12⟩ := i3 (fun m hm hc => hG m hm (.inr hc)) hM.2.2 h9
    refine ⟨?_, h12⟩
    simp only [Tree.put]
    unfold RawBlock.unnest
    simp only [nestAt, Tree.spine, h4, h7, h10, Option.bind_some, Option.map_some]
  | @proj d S i _ _ _ _ i1 =>
    intro hG hM hn
    obtain ⟨h3, h5⟩ := i1 (fun m hm hc => hG m hm (.inr hc)) hM hn
    refine ⟨?_, h5⟩
    simp only [Tree.put]
    unfold RawBlock.unnest
    simp only [nestAt, Tree.spine, h3, Option.map_some]

inductive Run {α : Type} (R : α → Nat → Nat → Prop) : List α → Nat → Nat → Prop
  | nil {n} : Run R [] n n
  | cons {a as n n' n''} : R a n n' → Run R as n' n'' → Run R (a :: as) n n''

theorem Run.thread {α β γ : Type} {R : α → Nat → Nat → Prop} {P : α → Prop} {f : γ → List Nest → Option (β × List Nest)} {w : α → γ} {v : α → β}
    (step : ∀ {a n n'}, P a → R a n n' → n ≤ Ks.length → f (w a) (Ks.take n) = some (v a, Ks.take n') ∧ n' ≤ Ks.length)
    {as : List α} {n n' : Nat} (h : Run R as n n') : (∀ a ∈ as, P a) → n ≤ Ks.length →
      RawBlock.thread f (as.map w) (Ks.take n) = some (as.map v, Ks.take n') ∧ n' ≤ Ks.length := by
  induction h with
  | nil => exact fun _ hn => ⟨rfl, hn⟩
  | cons h1 _ ih =>
    intro hP hn
    obtain ⟨e1, h5⟩ := step (hP _ (.head _)) h1 hn
    obtain ⟨e2, h7⟩ := ih (fun a ha => hP a (.tail _ ha)) h5
    exact ⟨by simp only [List.map_cons, RawBlock.thread, e1, e2, Option.bind_some, Option.map_some], h7⟩

theorem unnests_of_scans (C : Closers find κ b Ks W V) {Gs : Nat → List (List Tree)} {N : Nat → Nat}
    (texts : ∀ i K, (b.self :: Ks)[i]? = some K → ctorTexts K = (Gs i).map (·.map (·.put W 0)))
    (names : ∀ i ≤ Ks.length, ∀ gs ∈ Gs i, ∀ G ∈ gs, (∀ m ∈ b.typeNames, m ∉ G.names) ∧ G.FreeFns b.mark)
    (first : N 0 = 0) (scans : ∀ i ≤ Ks.length, i ≤ N i ∧ Run (Run (Scans find κ 0)) (Gs i) (N i) (N (i + 1))) (last : N (Ks.length + 1) = Ks.length) :
    b.Unnests find Ks (((List.range' 0 (Ks.length + 1)).flatMap Gs).map (·.map (·.put V 0))) := by
  have go : ∀ (k i : Nat), i + k = Ks.length + 1 → N i ≤ Ks.length → ∃ n,
      b.unnestFrom find n i (Ks.take (N i)) = some (((List.range' i k).flatMap Gs).map (·.map (·.put V 0)), Ks) := by
    intro k
    induction k with
    | zero =>
      intro i hi hL
      obtain rfl : i = Ks.length + 1 := by omega
      exact ⟨1, by rw [last, List.take_length, unnestFrom, List.getElem?_eq_none (by simp)]; rfl⟩
    | succ k ih =>
      intro i hi hL
      obtain ⟨h1, h2⟩ := scans i (by omega)
      obtain ⟨K, h3, h4⟩ : ∃ K, (b.self :: Ks.take (N i))[i]? = some K ∧ (b.self :: Ks)[i]? = some K := by
        cases i with
        | zero => exact ⟨_, rfl, rfl⟩
        | succ i =>
          refine ⟨Ks[i], ?_, by simp⟩
          rw [List.getElem?_cons_succ, List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]
      obtain ⟨e1, h8⟩ := h2.thread (P := fun gs => ∀ G ∈ gs, (∀ m ∈ b.typeNames, m ∉ G.names) ∧ G.FreeFns b.mark)
        (f := RawBlock.thread (b.unnest find 0)) (w := (·.map (·.put W 0))) (v := (·.map (·.put V 0)))
        (fun hP hR hn => hR.thread (f := b.unnest find 0) (w := (·.put W 0)) (v := (·.put V 0)) (P := fun G => (∀ m ∈ b.typeNames, m ∉ G.names) ∧ G.FreeFns b.mark)
          (fun hP hR hn => hR.unnest C hP.1 hP.2 hn) hP hn) (names i (by omega)) hL
      obtain ⟨n, e2⟩ := ih (i + 1) (by omega) h8
      refine ⟨n + 1, ?_⟩
      have e0 : (K.block.types.map fun t => (K.block.ctorsOf t.name).map fun k => K.rest k.params k.type) = (Gs i).map (·.map (·.put W 0)) := texts i K h4
      rw [unnestFrom, h3]
      simp only [e0, e1, e2, Option.bind_some, Option.map_some, List.range'_succ, List.flatMap_cons, List.map_append]
  obtain ⟨n, h⟩ := go (Ks.length + 1) 0 (by omega) (by omega)
  rw [first] at h
  exact ⟨n, h⟩

end RawBlock

end Soulgem
