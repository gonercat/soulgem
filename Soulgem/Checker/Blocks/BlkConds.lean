module

public import Soulgem.Checker.Blocks.BlkSelf
public import Soulgem.Checker.Blocks.BlkNums

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {M : Mem} {T : Nat → Option Tree} {b : Nat → Nat} {q : Nat} {r : RawBlock}

def groupCell (b : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => q
  | g + 1 => b (q + 7) + 16 * g

theorem inst_get {g : Nat} (hg : g < b (q + 6)) : (skelAt T b q).insts[g]? = some (instAt T b (b (q + 7) + 16 * g)) := by
  rw [skelAt, List.getElem?_map, List.getElem?_range hg]; rfl

variable {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {m : Mem} {G : Ghost} {I : Nat} {us : List RawLevel} {ps : List Name}
  (hL : ∀ t, Sees B m G I t → t.levelsIn ps = true)
include hL

theorem form_ok {place : Nat → Nat → Prop} {w r' f : Nat} {Γ : List Tree} {t : Tree}
    (h0 : b (f + 4) = 0 → b f = 0) (h : FormSays B ps us I T b q place w r' f Γ t m G) :
    (formAt T b r' f = .const ∨ (formAt T b r' f).Rec) ∧ (formAt T b r' f).LevelsIn ps := by
  have el : (formAt T b r' f = .const ∨ (endAt T b r' f).Rec) ∧ (endAt T b r' f).LevelsIn ps := by
    have hl := h.last.1
    have args {x : Tree} (h1 : tmAt T (b (f + 2)) = x.apps (argsOf (b (f + 7)) (tmAt T (b (f + 2))))) :
        ∀ a ∈ argsOf (b (f + 7)) (tmAt T (b (f + 2))), a.levelsIn ps := (Tree.levelsIn_args (h1 ▸ hL _ hl.2.2)).2
    have hk := h.kind
    have h0' : b (f + 4) = 0 → formAt T b r' f = .const := fun h1 => by rw [formAt_const h1, h0 h1]; rfl
    unfold EndSays at hk
    unfold endAt
    generalize b (f + 4) = kd at hk h0'
    match kd, hk with
    | 0, _ => exact ⟨.inl (h0' rfl), trivial⟩
    | 1, ⟨_, _, h1, _⟩ => exact ⟨.inr trivial, args h1⟩
    | _ + 2, ⟨⟨h1, _⟩, _⟩ => exact ⟨.inr trivial, args h1⟩
  have hr : ∀ js : List Nat, (∀ j ∈ js, j < b f) → ((endAt T b r' f).Rec → (js.foldr (fun j φ => DForm.pi (piDom (piAt T b f j)) φ) (endAt T b r' f)).Rec) ∧
      (js.foldr (fun j φ => DForm.pi (piDom (piAt T b f j)) φ) (endAt T b r' f)).LevelsIn ps := fun js hj => by
    induction js with
    | nil => exact ⟨id, el.2⟩
    | cons j js ih =>
      have ih := ih fun j h => hj j (.tail _ h)
      obtain ⟨-, -, hs⟩ := h.pis j (hj j (.head _))
      exact ⟨ih.1, hL _ hs.2.2, ih.2⟩
  have hr := hr (List.range (b f)) fun j h => List.mem_range.mp h
  rw [← formAt_eq] at hr
  exact ⟨el.1.imp_right hr.1, hr.2⟩

theorem group_forms {d nt p r₀ u : Nat} {Γ : List Tree} (h : GroupSays B ps us I T b q d nt p r₀ u Γ m G)
    (h0 : ∀ s < nt, ∀ c < b (p + 16 * s + 3), let y := b (p + 16 * s + 4) + 16 * c; ∀ i < b y, b (b (b (y + 2) + i) + 4) = 0 → b (b (b (y + 2) + i)) = 0) :
    ∀ Φs ∈ eachCtor b (fun _ => ctorForms T b) nt p, ∀ φ ∈ Φs, ∀ ψ ∈ φ, (ψ = .const ∨ ψ.Rec) ∧ ψ.LevelsIn ps := by
  intro Φs h1 φ h2 ψ h3
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h3
  cases d with
  | zero => exact h.elim
  | succ d =>
    exact form_ok hL (h0 s (List.mem_range.mp hs) c (List.mem_range.mp hc) i (List.mem_range.mp hi))
      ((h s (List.mem_range.mp hs) c (List.mem_range.mp hc)).forms i (List.mem_range.mp hi))

theorem forms_ok (S : BlockSays B ps us I T b q m G) (N : ∀ g ≤ b (q + 6), NumsOk b M (groupCell b q g)) :
    ∀ φs ∈ (skelAt T b q).forms :: (skelAt T b q).insts.map (·.forms), ∀ Φs ∈ φs, ∀ φ ∈ Φs, ∀ ψ ∈ φ, (ψ = .const ∨ ψ.Rec) ∧ ψ.LevelsIn ps := by
  rintro φs (_ | ⟨_, h⟩)
  · obtain ⟨d, hd⟩ := S.own
    exact group_forms hL hd fun s hs c hc => ((N 0 (Nat.zero_le _) s hs).2 c hc).2
  · obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hJ
    have hg := List.mem_range.mp hg
    obtain ⟨d, hd⟩ := S.insts g hg
    exact group_forms hL hd.group fun s hs c hc => ((N (g + 1) hg s hs).2 c hc).2

end Soulgem.R.Blk
