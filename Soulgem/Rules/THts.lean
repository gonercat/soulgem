module

public import Soulgem.Rules.ThreeAxioms
public import Soulgem.Rules.Connect.TermSub
public import Soulgem.Rules.Heights
import all Init.Prelude

/-! Every accepted environment has heights: one height for the constructors and recursors of a block. -/

@[expose] public section

set_option autoImplicit false

namespace TE

open LeanRules
open Lean (Name)
open OwnTheory (blockKey)

/-- The heights of what a declaration adds: the constructors and recursors of a block have one height, and so have the quotient constants. -/
def LevelD (H : Name → Nat) : Decl → Prop
  | .induct B => (∀ f ∈ B.own, H f.name ≤ H (blockKey B)) ∧ ∀ c ∈ B.ctorConsts ++ B.recConsts, H c.name = H (blockKey B)
  | .quot o => ∀ c ∈ Quot.consts o, H c.name = H `Quot
  | _ => True

def Heights (H : Name → Nat) (E : Env) : Prop := ∀ d ∈ E, LevelD H d

end TE

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open TE (Heights LevelD)

theorem BlockCost.large {o : Bool} {H : Name → Nat} {E : Env} {B : Block} (hB : B.OK o E) : Large fun m => BlockCost H m E B := by
  have h1 := (Large.level B.level).and (TeleB.large (H := H) hB.params)
  have h2 := h1.and (.all_getElem? fun j f hf => TeleB.large (H := H) (hB.indices f (List.mem_of_getElem? hf)))
  have h3 := h2.and (.all_getElem? fun j f hf => .all_getElem? fun k c hc => HTb.large (H := H) (hB.ctors j f hf c (List.mem_of_getElem? hc)).target)
  refine (h3.and (.all_getElem? fun j f hf => .all_getElem? fun k c hc => .all_getElem? fun p a ha => ?_)).mono
    fun K h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2, h.1.2⟩
  have hOK := (hB.ctors j f hf c (List.mem_of_getElem? hc)).fields p a ha
  have hpos := hOK.positive
  refine ((HTb.large (H := H) hOK.typed).and (.level a.level)).and ?_
  cases hr : a.recur with
  | none =>
    rw [hr] at hpos
    obtain ⟨A, hA⟩ := hpos
    exact (DEb.large (H := H) hA).mono fun _ h => ⟨fun _ => ⟨A, h⟩, fun _ _ _ h => (nomatch h)⟩
  | some r =>
    obtain ⟨γ, j', is⟩ := r
    rw [hr] at hpos
    exact (DEb.large (H := H) hpos.2).mono fun _ h => ⟨fun h => (nomatch h), fun _ _ _ h' => by cases h'; exact h⟩

/-! ### Every accepted environment has heights -/

theorem typeConst_mem {B : Block} {f : Family} (hf : f ∈ B.own) :
    (⟨f.name, B.univs, .pis B.params (B.famType f)⟩ : Const) ∈ (Decl.induct B).consts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))

theorem name_mem {d : Decl} {E : Env} (hd : d ∈ E) {c : Const} (hc : c ∈ d.consts) : c ∈ E.consts := List.mem_flatMap.2 ⟨d, hd, hc⟩

theorem key_mem {o : Bool} {E : Env} (hE : E.WF o) : ∀ d ∈ E, ∃ c ∈ E.consts, c.name = key d := by
  induction hE with
  | nil => nofun
  | @cons E d _ hd _ ih =>
    have up {n : Name} (h : ∃ c ∈ E.consts, c.name = n) : ∃ c ∈ Env.consts (d :: E), c.name = n := h.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩
    refine fun d' h => (List.mem_cons.1 h).elim (fun e => ?_) fun h => up (ih d' h)
    subst e
    cases d' with
    | induct B =>
      have h0 : 0 < B.fams.length := by
        have := List.length_pos_iff.2 hd.nonempty
        rw [Block.fams, List.length_append]; omega
      refine ⟨(B.recConsts)[0]'(by simpa only [Block.recConsts, List.length_mapIdx] using h0),
        name_mem (.head _) (List.mem_append_right _ (List.getElem_mem _)), ?_⟩
      simp [Block.recConsts, key, blockKey]
    | proofProjs B => exact up (ih (.induct B) hd.2.2)
    | _ => exact ⟨_, name_mem (.head _) (.head _), rfl⟩

theorem Below.ext {H H' : Name → Nat} {E E' : Env} (h' : Ext H H' E E) {m : Nat} (h : Below H E m) : Below H' E m :=
  have key {c : Name} {B : Block} (e : blockKey B = c) (hB : .induct B ∈ E) (hc : H c ≤ m) : H' c ≤ m :=
    Nat.le_trans (Nat.le_of_eq (e ▸ h'.key _ hB)) hc
  ⟨fun hE => key rfl hE (h.eq hE), fun hE => hE.elim fun _ hB => key rfl hB (h.iff hE), fun hE => hE.elim fun _ hB => key rfl hB (h.nonempty hE)⟩

theorem BlockCost.ext {H H' : Name → Nat} {E : Env} (h' : Ext H H' E E) {t : Nat} {B : Block} (h : BlockCost H t E B) : BlockCost H' t E B :=
  ⟨h.level, h.params.ext h', fun j f hf => (h.indices j f hf).ext h', fun j f hf k c hc p a ha =>
    let ⟨h1, h2, h3⟩ := h.field j f hf k c hc p a ha
    ⟨⟨h1.1.ext h', h1.2⟩, fun e => (h2 e).imp fun _ h => h.ext h', fun γ j is e => (h3 γ j is e).ext h'⟩,
    fun j f hf k c hc => (h.target j f hf k c hc).ext h'⟩

theorem Ext.types {H H' : Name → Nat} {E : Env} {B : Block} (h : Ext H H' E E) (ht : ∀ f ∈ B.own, H' f.name = H f.name) :
    Ext H H' (Block.typesEnv E B) (Block.typesEnv E B) := by
  refine ⟨fun _ h => h, fun c hc => ?_, fun d hd => ?_⟩
  · rw [typesEnv_consts] at hc
    refine (List.mem_append.1 hc).elim (fun hc => ?_) (h.const c)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc; exact ht f hf
  · refine (List.mem_append.1 hd).elim (fun hd => ?_) (h.key d)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc; exact ht f hf

theorem Costs.ext {H H' : Name → Nat} {E : Env} (h : ∀ c ∈ E.consts, H' c.name = H c.name) (hk : ∀ d ∈ E, H' (key d) = H (key d))
    (hc : Costs H E) : Costs H' E := by
  induction E with
  | nil => trivial
  | cons d E ih =>
    have h2 : Ext H H' E E := ⟨fun _ h => h, fun c hc => h c (List.mem_append_right _ hc), fun d hd => hk d (.tail _ hd)⟩
    have ih := ih h2.const h2.key
    have h0 := hk d (.head _)
    cases d with
    | «axiom» c n A =>
      have h0 : H' c = H c := h0
      obtain ⟨⟨⟨l, h1, h3⟩, h4⟩, h5⟩ := hc
      exact ⟨⟨⟨l, h0 ▸ h1.ext h2, h0 ▸ h3⟩, h0 ▸ Below.ext (E' := E) h2 h4⟩, ih h5⟩
    | «def» c n A e | «opaque» c n A e | «theorem» c n A e =>
      have h0 : H' c = H c := h0
      have h1 : HTb H (H c) E n [] e A := hc.1
      exact ⟨show HTb H' (H' c) E n [] e A from h0 ▸ h1.ext h2, ih hc.2⟩
    | proofProjs B => exact ⟨trivial, ih hc.2⟩
    | quot o =>
      have h0 : H' `Quot = H `Quot := h0
      refine ⟨⟨h0 ▸ Below.ext (E' := E) h2 hc.1.1, fun c hm => ?_⟩, ih hc.2⟩
      rw [h0, h c (List.mem_append_left _ hm)]; exact hc.1.2 c hm
    | induct B =>
      have h0 : H' (blockKey B) = H (blockKey B) := h0
      obtain ⟨⟨t, h1⟩, h3⟩ := hc
      have ht : ∀ f ∈ B.own, H' f.name = H f.name := fun f hf => h _ (List.mem_append_left (Env.consts E) (typeConst_mem hf))
      refine ⟨⟨t, h1.toBlockCost.ext h2, fun f hf => ht f hf ▸ h1.types f hf, h0 ▸ h1.le, fun c hm => ?_, fun j f hf hj ls Ds ho => ?_⟩, ih h3⟩
      · rw [h0, h c (List.mem_append_left _ (show c ∈ B.typeConsts ++ B.ctorConsts ++ B.recConsts from List.append_assoc .. ▸ List.mem_append_right _ hm))]; exact h1.rest c hm
      · obtain ⟨h4, h5, B₁, hB₁, hm₁, h7⟩ := h1.nested j f hf hj ls Ds ho
        refine ⟨fun B₀ hB hm => ?_, h0 ▸ h5.ext (h2.types ht), B₁, hB₁, hm₁, h0 ▸ h7.mono fun _ _ _ h => h.ext (h2.types ht)⟩
        have h6 := h4 B₀ hB hm
        obtain ⟨g, hg, e⟩ := List.mem_map.1 hm
        rw [h0, show H' (blockKey B₀) = _ from h2.key _ hB, show H' f.name = H f.name from e ▸ h2.const _ (name_mem hB (typeConst_mem hg))]
        exact h6

/-- The height `m` for the constants `ks`. -/
def raise (H : Name → Nat) (ks : List Const) (m : Nat) : Name → Nat := fun c => if c ∈ ks.map (·.name) then m else H c

theorem raise_mem {H : Name → Nat} {ks : List Const} {m : Nat} {c : Const} (hc : c ∈ ks) : raise H ks m c.name = m :=
  ite_eq_left (List.mem_map_of_mem hc)

theorem raise_ext {H : Name → Nat} {ks : List Const} {m : Nat} {o : Bool} {E : Env} (hE : E.WF o) (h : ∀ c ∈ ks, ∀ c' ∈ E.consts, c.name ≠ c'.name) :
    Ext H (raise H ks m) E E := by
  have h1 : ∀ c ∈ E.consts, raise H ks m c.name = H c.name := fun c hc => ite_eq_right fun h2 => by
    obtain ⟨c', hc', e⟩ := List.mem_map.1 h2; exact h c' hc' c hc e
  exact ⟨fun _ h => h, h1, fun d hd => by obtain ⟨c, hc, e⟩ := key_mem hE d hd; exact e ▸ h1 c hc⟩

theorem Heights.ext {H H' : Name → Nat} {E : Env} (h : Ext H H' E E) (hL : Heights H E) : Heights H' E := fun d hd => by
  have h0 := hL d hd
  have hn {c : Const} (hc : c ∈ d.consts) : H' c.name = H c.name := h.const c (name_mem hd hc)
  cases d with
  | induct B =>
    have hk : H' (blockKey B) = H (blockKey B) := h.key _ hd
    exact ⟨fun f hf => by rw [hk, show H' f.name = H f.name from hn (typeConst_mem hf)]; exact h0.1 f hf,
      fun c hc => by rw [hk, hn (show c ∈ B.typeConsts ++ B.ctorConsts ++ B.recConsts from List.append_assoc .. ▸ List.mem_append_right _ hc)]; exact h0.2 c hc⟩
  | quot o => exact fun c hc => by rw [hn hc, show H' `Quot = H `Quot from h.key _ hd]; exact h0 c hc
  | _ => trivial

theorem Heights.cons {H : Name → Nat} {E : Env} {d : Decl} (h : LevelD H d) (hL : Heights H E) : Heights H (d :: E) := fun d' hd => by
  cases hd with
  | head => exact h
  | tail _ hd => exact hL d' hd

/-- An accepted environment has heights that bound its derivations, one for the constructors and recursors of a block. -/
theorem Costs.exists {o : Bool} {E : Env} (hE : E.WF o) : ∃ H, Costs H E ∧ Heights H E := by
  induction hE with
  | nil => exact ⟨fun _ => 0, trivial, nofun⟩
  | @cons E d hE hd hn ih =>
    obtain ⟨H, h, hL⟩ := ih
    rw [consts_cons, List.map_append, List.nodup_append] at hn
    have hne : ∀ c ∈ d.consts, ∀ c' ∈ E.consts, c.name ≠ c'.name := fun c hc c' hc' =>
      hn.2.2 _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem hc')
    have hx (m : Nat) := raise_ext (H := H) (m := m) hE hne
    have hb : Large fun m => Below H E m := (((Large.ge (H `Eq.rec)).and (.ge (H `Iff.rec))).and (.ge (H `Nonempty.rec))).mono
      fun _ h => ⟨fun _ => h.1.1, fun _ => h.1.2, fun _ => h.2⟩
    cases d with
    | «axiom» c n A =>
      obtain ⟨l, h1⟩ := hd
      obtain ⟨m, h2⟩ := ((HTb.large (H := H) h1).and (.level l)).and hb
      have h2 := h2 m (Nat.le_refl _)
      have e : raise H [⟨c, n, A⟩] m c = m := raise_mem (c := ⟨c, n, A⟩) (.head _)
      refine ⟨raise H [⟨c, n, A⟩] m, ⟨⟨⟨l, ?_, ?_⟩, ?_⟩, h.ext (hx m).const (hx m).key⟩, Heights.cons trivial (Heights.ext (hx m) hL)⟩ <;> rw [e]
      · exact h2.1.1.ext (hx m)
      · exact h2.1.2
      · exact Below.ext (E' := E) (hx m) h2.2
    | «def» c n A e | «opaque» c n A e | «theorem» c n A e =>
      obtain ⟨m, h2⟩ := HTb.large (H := H) hd.2
      have e' : raise H [⟨c, n, A⟩] m c = m := raise_mem (c := ⟨c, n, A⟩) (.head _)
      refine ⟨raise H [⟨c, n, A⟩] m, ⟨?_, h.ext (hx m).const (hx m).key⟩, Heights.cons trivial (Heights.ext (hx m) hL)⟩
      show HTb _ (raise H [⟨c, n, A⟩] m c) E n [] e A
      rw [e']; exact (h2 m (Nat.le_refl _)).ext (hx m)
    | proofProjs B => exact ⟨H, ⟨trivial, h⟩, Heights.cons (d := .proofProjs B) trivial hL⟩
    | quot o =>
      obtain ⟨m, h2⟩ := hb
      have e : raise H (Quot.consts o) m `Quot = m := raise_mem (c := ((Quot.consts o)[0]'(by cases o <;> decide))) (.head _)
      refine ⟨raise H (Quot.consts o) m, ⟨⟨?_, fun c hc => ?_⟩, h.ext (hx m).const (hx m).key⟩, Heights.cons (d := .quot o) (fun c hc => (raise_mem hc).trans e.symm) (Heights.ext (hx m) hL)⟩ <;> rw [e]
      · exact Below.ext (E' := E) (hx m) (h2 m (Nat.le_refl _))
      · exact Nat.le_of_eq (raise_mem hc).symm
    | induct B =>
      have hd : B.OK _ E := hd
      obtain ⟨t, ht⟩ := BlockCost.large (H := H) hd
      let H₁ := raise H B.typeConsts t
      have hN : Large fun m => (∀ (j : Nat) (f : Family), B.fams[j]? = some f → B.own.length ≤ j → ∀ ls Ds, f.outer = some (ls, Ds) →
          (∀ d ∈ E, ∀ B₀, d = .induct B₀ → f.name ∈ B₀.names → Fits (H₁ f.name) m ls ∧ Fits (H₁ (blockKey B₀)) m ls) ∧
          HTb H₁ m (Block.typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f) ∧
          ∃ B₀, .induct B₀ ∈ E ∧ f.name ∈ B₀.names ∧ FollowsBy (DEb H₁ m (Block.typesEnv E B) B.univs) B B₀ ls Ds) ∧ t ≤ m := by
        refine (Large.all_getElem? fun j f hf => ?_).and (.ge t)
        by_cases hj : B.own.length ≤ j
        · have hf' : B.nested[j - B.own.length]? = some f := by
            rw [Block.fams, List.getElem?_append_right hj] at hf; exact hf
          obtain ⟨ls, _, B₀, _, e, hN⟩ := hd.nested _ f hf'
          refine ((Large.all_mem (l := E) (P := fun d m => ∀ B₀, d = .induct B₀ → f.name ∈ B₀.names → Fits (H₁ f.name) m ls ∧ Fits (H₁ (blockKey B₀)) m ls)
            fun d _ => ?_).and ((HTb.large hN.typed).and (followsBy_iff.1 hN.follows).large)).mono fun m h _ ls' Ds' e' => by
              cases e.symm.trans e'
              exact ⟨h.1, h.2.1, B₀, hN.outer.1, hN.inst.name ▸ List.mem_map_of_mem hN.outer.2, h.2.2⟩
          cases d with
          | induct B₁ => exact ((Large.fits (H₁ f.name) ls).and (.fits (H₁ (blockKey B₁)) ls)).mono fun _ h _ e _ => by cases e; exact h
          | _ => exact .of_all fun _ _ h => nomatch h
        · exact .of_all fun _ h => absurd h hj
      obtain ⟨m, hN⟩ := hN
      obtain ⟨hN, htm⟩ := hN m (Nat.le_refl _)
      let H₂ := raise H₁ (B.ctorConsts ++ B.recConsts) m
      have hs : (Decl.induct B).consts = B.typeConsts ++ (B.ctorConsts ++ B.recConsts) := List.append_assoc ..
      rw [hs, List.map_append, List.nodup_append] at hn
      have x1 : Ext H H₁ E E := raise_ext hE fun c hc => hne c (hs ▸ List.mem_append_left _ hc)
      have x2 : Ext H₁ H₂ E E := raise_ext hE fun c hc => hne c (hs ▸ List.mem_append_right _ hc)
      have x3 : Ext H H₂ E E := ⟨fun _ h => h, fun c hc => (x2.const c hc).trans (x1.const c hc), fun d hd => (x2.key d hd).trans (x1.key d hd)⟩
      have ho : ∀ f ∈ B.own, H₂ f.name = H₁ f.name := fun f hf => ite_eq_right fun h2 =>
        hn.1.2.2 _ (List.mem_map_of_mem (List.mem_map.2 ⟨f, hf, rfl⟩)) _ h2 rfl
      have ho₁ : ∀ f ∈ B.own, H₁ f.name = t := fun f hf => raise_mem (c := ⟨f.name, B.univs, .pis B.params (B.famType f)⟩) (List.mem_map.2 ⟨f, hf, rfl⟩)
      have hr : ∀ c ∈ B.ctorConsts ++ B.recConsts, H₂ c.name = m := fun c hc => raise_mem hc
      have hk : H₂ (blockKey B) = m := by
        have h0 : 0 < B.fams.length := by
          have := List.length_pos_iff.2 hd.nonempty
          rw [Block.fams, List.length_append]; omega
        have := hr ((B.recConsts)[0]'(by simpa only [Block.recConsts, List.length_mapIdx] using h0)) (List.mem_append_right _ (List.getElem_mem _))
        simpa [Block.recConsts, blockKey] using this
      refine ⟨H₂, ⟨⟨t, (ht t (Nat.le_refl _)).ext x3, fun f hf => Nat.le_of_eq ((ho f hf).trans (ho₁ f hf)).symm, hk ▸ htm,
        fun c hc => Nat.le_of_eq (hk.trans (hr c hc).symm), fun j f hf hj ls Ds hf' => ?_⟩, h.ext x3.const x3.key⟩,
        Heights.cons (d := .induct B) ⟨fun f hf => by rw [hk, ho f hf, ho₁ f hf]; exact htm, fun c hc => (hr c hc).trans hk.symm⟩ (Heights.ext x3 hL)⟩
      obtain ⟨h4, h5, B₁, hB₁, hm₁, h6⟩ := hN j f hf hj ls Ds hf'
      rw [hk]
      refine ⟨fun B₀ hB hm => ?_, h5.ext (x2.types ho), B₁, hB₁, hm₁, h6.mono fun _ _ _ h => h.ext (x2.types ho)⟩
      obtain ⟨g, hg, e⟩ := List.mem_map.1 hm
      rw [show H₂ (blockKey B₀) = _ from x2.key _ hB, show H₂ f.name = H₁ f.name from e ▸ x2.const _ (name_mem hB (typeConst_mem hg))]
      exact h4 _ hB B₀ rfl hm

end OwnTheory
