module

public import Soulgem.Checker.Blocks.FlatNest

/-! Texts of constructors without the marks for binder names. -/

@[expose] public section

namespace Soulgem

namespace Tree

variable {r : Name}

theorem spine_free : ∀ {f : Tree} {as : List Tree}, f.FreeFns r → f.isMark r = false →
    (f.unmark r).spine (as.map (·.unmark r)) = ((f.spine as).1.unmark r, (f.spine as).2.map (·.unmark r)) ∧ (f.spine as).1.isMark r = false
  | .app g b, as, h, _ => by
    have := spine_free (f := g) (as := b :: as) h.2.1 h.1
    simpa only [unmark, spine, List.map_cons] using this
  | .proj S i e, as, _, h => by
    have h' : ¬ S = r := by simpa [isMark] using h
    simp [unmark, spine, h', isMark]
  | .atom .., _, _, _ | .bvar _, _, _, _ | .sort _, _, _, _ | .const .., _, _, _ | .lam .., _, _, _ | .pi .., _, _, _ | .letE .., _, _, _
  | .lit _, _, _, _ => ⟨rfl, rfl⟩

theorem unmark_bvar {t : Tree} {i : Nat} (h : t.isMark r = false) (e : t.unmark r = .bvar i) : t = .bvar i := by
  cases t with
  | proj S j e' => have h' : ¬ S = r := by simpa [isMark] using h
                   simp [unmark, h'] at e
  | _ => simp_all [unmark]

theorem unmark_const {t : Tree} {c : Name} {us} (h : t.isMark r = false) (e : t.unmark r = .const c us) : t = .const c us := by
  cases t with
  | proj S j e' => have h' : ¬ S = r := by simpa [isMark] using h
                   simp [unmark, h'] at e
  | _ => simp_all [unmark]

end Tree

namespace RawBlock

variable {find : Name → Option RawBlock} {κ : Nat → Option (Nat × Nat)} {r : Name}

theorem Heads.unmark {d n n'} {t : Tree} (h : Heads κ d t n n') : Heads κ d (t.unmark r) n n' := by
  induction h with
  | old h1 h2 => exact .old h1 h2
  | new h1 => exact .new h1
  | arg _ h2 ih => exact .arg ih fun i g s hi => h2 i g s (Tree.unmark_reads.mp hi)

theorem Free.unmark {d} {f a : Tree} (hm : (Tree.app f a).FreeFns r) (h : Free find κ d (.app f a)) : Free find κ d ((Tree.app f a).unmark r) := by
  obtain ⟨e, hh⟩ := Tree.spine_free (as := []) hm rfl
  refine ⟨fun i g s h1 => h.1 i g s ?_, fun c us as k h1 h2 h3 x hx i hi => ?_⟩
  · rw [List.map_nil] at e
    rw [e] at h1
    exact Tree.unmark_bvar hh h1
  · rw [List.map_nil] at e
    rw [e] at h1
    injection h1 with h4 h5
    have h4 := Tree.unmark_const hh h4
    subst h5
    rw [← List.map_take] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h.2 c us _ k (Prod.ext h4 rfl) h2 (by simpa using h3) y hy i (Tree.unmark_reads.mp hi)

theorem Scans.unmark {d n n'} {t : Tree} (h : Scans find κ d t n n') : t.FreeFns r → Scans find κ d (t.unmark r) n n' := by
  induction h with
  | bound h => exact fun _ => .bound h
  | plain h => exact fun _ => .plain h
  | own h => exact fun _ => .own h
  | nest h => exact fun _ => .nest h.unmark
  | sort => exact fun _ => .sort
  | const => exact fun _ => .const
  | lit => exact fun _ => .lit
  | app h _ _ h1 h2 => exact fun hm => .app (h.unmark hm) (h1 hm.2.1) (h2 hm.2.2)
  | lam _ _ h1 h2 => exact fun hm => .lam (h1 hm.1) (h2 hm.2)
  | pi _ _ h1 h2 => exact fun hm => .pi (h1 hm.1) (h2 hm.2)
  | letE _ _ _ h1 h2 h3 => exact fun hm => .letE (h1 hm.1) (h2 hm.2.1) (h3 hm.2.2)
  | proj _ h => 
    intro hm
    simp only [Tree.unmark]
    split
    · exact h hm
    · exact .proj (h hm)

theorem Run.zip {α β : Type} {R : α → Nat → Nat → Prop} {R' : β → Nat → Nat → Prop} : ∀ {as : List α} {bs : List β} {n n'}, as.length = bs.length →
    (∀ (i : Nat) a b n n', as[i]? = some a → bs[i]? = some b → R a n n' → R' b n n') → Run R as n n' → Run R' bs n n'
  | [], [], _, _, _, _, .nil => .nil
  | a :: as, b :: bs, _, _, hl, h, .cons h1 h2 =>
    .cons (h 0 a b _ _ rfl rfl h1) (Run.zip (Nat.succ.inj hl) (fun i a b n n' ha hb => h (i + 1) a b n n' ha hb) h2)

end RawBlock

namespace DSkel

variable {Φ : Table} {Y : Judgements Φ} {D : Set Name} {c : Name} {b : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}

/-- The constructors of the second block, closed, are the texts of the file; `Scans` holds of them as they are. -/
structure Closed (S F : DSkel) (Φ : Table) (b : RawBlock) (Ms : List Nest) (Gs : Nat → List Tree) : Prop where
  own : ∀ (s i : Nat) q C, s < b.types.length → (S.ctorsAt Φ b (0, s))[i]? = some q → DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C →
    b.rest q.type = (F.ctorTree s C).put (S.flatPut F Φ b (S.nests Φ b)) 0
  nest : ∀ (p g s i : Nat) K q C, (S.classes Φ b)[p]? = some (g + 1, s) → (S.nests Φ b)[g]? = some K → (S.ctorsAt Φ b (g + 1, s))[i]? = some q →
    DGroup.ctor ⟨F.own, F.ctors⟩ p i = some C → K.rest q.params q.type = (F.ctorTree p C).put (S.flatPut F Φ b (S.nests Φ b)) 0
  scans : ∃ N : Nat → Nat, N 0 = 0 ∧ N (S.insts.length + 1) = S.insts.length ∧ ∀ g ≤ S.insts.length, g ≤ N g ∧
    RawBlock.Run (RawBlock.Run (RawBlock.Scans Φ.typeRecord (S.flatClass F Φ b) 0)) (S.flatCtors Φ b F.ctorTrees g) (N g) (N (g + 1))
  fresh : ∀ (p i : Nat) k C, (S.classes Φ b)[p]? = some k → DGroup.ctor ⟨F.own, F.ctors⟩ p i = some C → c ∉ (F.ctorTree p C).consts Φ
  old : ∀ J ∈ S.insts, ∀ q ∈ (recordOf Φ b J.head).ctors, c ∉ q.type.consts Φ

variable (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Y D c b) (hd : Φ.decl c = some (.block b))
include X hS

omit hS in
theorem flatPut_unmark (i : Nat) : (S.flatPut F Φ b Ms i).unmark b.mark = S.flatPut F Φ b (S.nests Φ b) i := by
  have own {n : Name} {np d : Nat} : (Tree.ownApp n b.params np d).unmark b.mark = Tree.ownApp n b.params np d := by
    rw [Tree.ownApp, Tree.unmark_apps, List.map_map]; rfl
  unfold flatPut
  split
  · unfold standsFor
    split
    · exact own
    · next g s h =>
      cases h1 : Ms[g]? with
      | none =>
        have : (S.nests Φ b)[g]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; rw [← X.marks.length_eq]; exact h1
        rw [this]; rfl
      | some K' =>
        obtain ⟨K, h2, e1, e2, e3⟩ := X.mark_get h1
        rw [h2]
        simp only [Option.map_some, Option.getD_some, Nest.type, Tree.unmark_apps, e1, e2, e3]; rfl
    · rfl
  · rfl

theorem closed_of (hd : Φ.decl c = some (.block b)) (G : F.Groups Y D b.params (selfLevels b.params))
    (hc : c ∉ D) (old : ∀ a ∈ D, ∀ d, Φ.decl a = some d → c ∉ d.consts Φ) : Closed (c := c) S F Φ b Ms Gs where
  own s i q C hs hq hC := by
    have hp : (S.classes Φ b)[s]? = some (0, s) := by simpa [DSkel.first] using class_get' (S := S) (Φ := Φ) (b := b) (g := 0) (s := s) (Nat.zero_le _) hs
    obtain ⟨h1, -⟩ := X.marked s _ hp
    obtain ⟨Cs, h2, h3⟩ := X.nctors s _ hp
    have hi : i < (Gs s).length := by
      rw [h1, ctorTrees, List.length_map, List.getD_eq_getElem?_getD, h2, Option.getD_some, h3]; exact (List.getElem?_eq_some_iff.mp hq).1
    have hT := List.getElem?_eq_getElem hi
    obtain ⟨C', h4, -, h5, -⟩ := X.unmarked hS hd G hc hp hT
    cases hC.symm.trans h4
    rw [← X.ownTexts s i q _ hs hq hT, Tree.unmark_put, h5]
    exact congrArg (fun W => Tree.put W 0 _) (funext fun i => flatPut_unmark X i)
  nest p g s i K q C hp hK hq hC := by
    obtain ⟨h1, -⟩ := X.marked p _ hp
    obtain ⟨Cs, h2, h3⟩ := X.nctors p _ hp
    have hi : i < (Gs p).length := by
      rw [h1, ctorTrees, List.length_map, List.getD_eq_getElem?_getD, h2, Option.getD_some, h3]; exact (List.getElem?_eq_some_iff.mp hq).1
    have hT := List.getElem?_eq_getElem hi
    obtain ⟨C', h4, -, h5, -⟩ := X.unmarked hS hd G hc hp hT
    cases hC.symm.trans h4
    have hg : g < Ms.length := by rw [X.marks.length_eq]; exact (List.getElem?_eq_some_iff.mp hK).1
    have hM := List.getElem?_eq_getElem hg
    obtain ⟨K', k1, e1, e2, e3⟩ := X.mark_get hM
    cases hK.symm.trans k1
    have h6 := congrArg (Tree.unmark b.mark) (X.texts p g s i _ q _ hp hM hq hT)
    rw [Tree.unmark_put, h5, show (fun i => (S.flatPut F Φ b Ms i).unmark b.mark) = _ from funext fun i => flatPut_unmark X i] at h6
    rw [← h6, ← Nest.unmark_rest]
    obtain ⟨J, -, h7, h8, -⟩ := hS.group hK
    have e4 : Ms[g].block.unmark b.mark = Ms[g].block := by
      rw [e1]; exact Table.unmark_old (hS.mark_home hd) (old _ h7 _ h8)
    have e5 : Ms[g].unmark b.mark = K := by
      cases K; simp only [Nest.unmark, e4]; simp only at e1 e2 e3; simp only [e1, e2, e3]
    have hq' : q ∈ Ms[g].block.ctors := by
      have h9 : K.block = S.record Φ b (g + 1) := (groups_get (g := g + 1) (K := K) hK).1
      have := List.mem_of_getElem? hq
      rw [ctorsAt, ← h9, ← e1] at this
      exact (List.mem_filter.mp this).1
    have e6 : q.type.unmarkRest b.mark Ms[g].block.nparams = q.type := by
      have h10 := congrArg RawBlock.ctors e4
      simp only [RawBlock.unmark] at h10
      have := List.map_inj_left.mp (h10.trans (List.map_id _).symm) q hq'
      exact congrArg (fun q => q.type) this
    rw [e5, e6]
  scans := by
    obtain ⟨N, h1, h2, h3⟩ := X.scans
    refine ⟨N, h1, h2, fun g hg => ⟨(h3 g hg).1, ?_⟩⟩
    refine RawBlock.Run.zip (by simp [flatCtors]) (fun s Ts Us n n' ha hb hr => ?_) (h3 g hg).2
    simp only [flatCtors, List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨s', e, rfl⟩ := ha
    obtain ⟨s'', e', rfl⟩ := hb
    cases e.symm.trans e'
    have hs : s' < (S.record Φ b g).types.length := by simpa using List.mem_of_getElem? e
    have hp := class_get' hg hs
    refine RawBlock.Run.zip (X.marked _ _ hp).1 (fun i T U n n' ha hb hr => ?_) hr
    obtain ⟨C, -, h4, h5, h6, -⟩ := X.unmarked hS hd G hc hp ha
    cases hb.symm.trans h4
    exact h5 ▸ hr.unmark h6
  old J hJ q hq h := by
    obtain ⟨g, hg⟩ := List.getElem?_of_mem hJ
    obtain ⟨h1, -⟩ := hS.groups.insts g J hg
    obtain ⟨b', h2, -⟩ := (hS.groups.insts g J hg).2.1.block
    have e : recordOf Φ b J.head = b' := by simp [recordOf, h2]
    rw [e] at hq
    exact old _ h1 _ h2 (RawBlock.ctor_consts hq h)
  fresh p i k C hp hC := by
    exact fun h => hc (ctorTree_consts G hC h)

end DSkel

end Soulgem
