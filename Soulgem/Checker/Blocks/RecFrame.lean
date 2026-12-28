module

public import Soulgem.Checker.Blocks.RecMeets
public import Soulgem.Checker.Blocks.RecArgs

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {F : Prop}

/-- The levels of the generated terms are those of the constant `c`, or the record's own if `c` is 2 ^ 31. -/
def frameIs (e w k sh mv c o : Exp) : Cnd :=
  e ≺ C 161 ⋏ L .we (.shl 3 e) ≐ w ⋏ L .we (.shl 3 e ⊞ #1) ≐ k ⋏ L .we (.shl 3 e ⊞ #2) ≐ sh ⋏ L .we (.shl 3 e ⊞ #5) ≐ c ⋏
    L .we (.shl 3 e ⊞ #6) ≐ o ⋏ L .we (.shl 3 e ⊞ #7) ≐ mv

structure FrameIs (N : Naming) (Φ : Table) (m : Mem) (G : Ghost) (e : Nat) (w : Tree) (k sh mv c : Nat) (ps : List Name) (f : Frm) : Prop where
  at_ : FrmAt m G e f
  w : f.w = w
  k : f.k = k
  sh : f.sh = sh
  mv : f.mv = mv
  names : f.ps₀ = ps
  own : N.own ps f.us₀
  same : c = 2 ^ 31 → f.ps = ps ∧ f.us = f.us₀
  const : ∀ a ls qs A, c ≠ 2 ^ 31 → G.term c = some (.const a ls) → Φ.typeOf a = some (qs, A) →
    f.ps = qs ∧ ls.length = f.us.length ∧ f.us.length = qs.length ∧ List.Forall₂ LevelEq (ls.map (·.subst ps f.us₀)) f.us

theorem frame_of (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) {e w kk sh mv c o : Exp} {ev wv kv sv vv cv ov : Nat} {tw : Tree}
    (he : e.eval m l = ev) (hw : w.eval m l = wv) (hk : kk.eval m l = kv) (hs : sh.eval m l = sv) (hv : mv.eval m l = vv) (hc : c.eval m l = cv)
    (ho : o.eval m l = ov) (ht : G.term wv = some tw) (h : (frameIs e w kk sh mv c o).holds m l) :
    ∃ f, FrameIs N Φ m G ev tw kv sv vv cv (N.at_ m ov) f := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have few := (CmpHost.rows (N := N) hI.tabs).size.2
  have g1 : e.eval m l < rd m .gl 161 := g1
  rw [he] at g1
  have a : ∀ i < 8, (8 * ev + 0 + i) % 2 ^ 64 = 8 * ev + i := fun i _ => by omega
  have a0 : ev * 2 ^ 3 % 2 ^ 64 = 8 * ev + 0 := by omega
  simp only [Cnd.holds, Exp.eval, he, hw, hk, hs, hv, hc, ho, a 1 (by decide), a 2 (by decide), a 5 (by decide), a 6 (by decide), a 7 (by decide), a0] at g2 g3 g4 g5 g6 g7
  obtain ⟨f, F, n1, n2, n3⟩ := (CmpHost.rows (N := N) hI.tabs).frm ev g1
  rw [show fcell m ev 6 = ov from g6] at n1
  rw [show fcell m ev 5 = cv from g5] at n3
  have := F.w
  rw [show fcell m ev 0 = wv from g2, ht] at this
  refine ⟨f, F, (Option.some.inj this).symm, F.k.symm.trans g3, F.sh.symm.trans g4, F.mv.symm.trans g7, n1, n1 ▸ n2, fun h => ?_, fun a ls qs A h h1 h2 => ?_⟩
  · obtain ⟨-, n4, n5⟩ | ⟨n4, -⟩ := n3
    · exact ⟨n4.trans n1, n5⟩
    · exact absurd h n4
  · obtain ⟨n4, -⟩ | ⟨-, n4, c', ls', n5, n6, n7, n8⟩ := n3
    · exact absurd n4 h
    rw [h1] at n5; cases n5
    have nm : G.name (idxOf (rd m .nd cv)) = some a := by cases (hI.terms _ _ h1).node with | const _ h _ => exact h
    have e := n6.trans (NameHost.params (N := N) hI.tabs nm n4 h2)
    exact ⟨e, by simpa using n8.length_eq, by rw [n7, e], n1 ▸ n8⟩

namespace FrameIs

variable {N : Naming} {e kv sv vv cv n : Nat} {w : Tree} {ps qs : List Name} {f : Frm} {W : Nat → Tree}

theorem turns_own (h : FrameIs N Φ m G e w kv sv vv (2 ^ 31) ps f) (hN : ∀ {us}, N.own ps us → Whole ps us) (hs : qs ⊆ ps) (hw : w.levelsIn ps)
    (hr : ∀ f : Frm, f.w = w → f.k = kv → f.sh = sv → f.mv = vv → ∀ i < n, f.raw i = W i) : f.Turns (Ann Φ) ps qs (selfLevels qs) n W := by
  obtain ⟨h1, h2⟩ := h.same rfl
  obtain rfl := h.names
  exact Frm.turns_own (hN h.own) h1 h2 hs (h.w ▸ hw) (hr f h.w h.k h.sh h.mv)

theorem turns_const (h : FrameIs N Φ m G e w kv sv vv cv ps f) (hN : ∀ {us}, N.own ps us → Whole ps us) {a : Name} {ls : List RawLevel} {T : Tree} (hc : cv ≠ 2 ^ 31)
    (h1 : G.term cv = some (.const a ls)) (h2 : Φ.typeOf a = some (qs, T)) (hl : ∀ u ∈ ls, u.levelsIn ps) (hw : w.levelsIn ps)
    (hr : ∀ f : Frm, f.w = w → f.k = kv → f.sh = sv → f.mv = vv → ∀ i < n, f.raw i = W i) : f.Turns (Ann Φ) ps qs ls n W := by
  obtain ⟨h3, h4, h5, h6⟩ := h.const a ls qs T hc h1 h2
  obtain rfl := h.names
  subst h3
  exact Frm.turns (hN h.own) h6 (h4.trans h5) hl (h.w ▸ hw) (hr f h.w h.k h.sh h.mv)

end FrameIs

theorem raw_up {f : Frm} {i : Nat} (hk : f.k = 0) (hm : f.mv = 0) : f.raw i = .bvar (i + f.sh) := by
  simp [Frm.raw, Frm.place, Frm.cut, hk, hm]

theorem raw_args {f : Frm} {X : Tree} {P : List Tree} {i : Nat} (hw : f.w = X.apps P) (hk : f.k = P.length) (hm : f.mv = 0) (hi : i < P.length) :
    f.raw i = argsAt (P.map (·.lift f.sh 0)) i := Frm.raw_apps hw hk hi (by simp [Frm.cut, hm])

end Soulgem.R.Blk
