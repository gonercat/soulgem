module

public import Soulgem.Theory.Native.Prog
public import Soulgem.Theory.Native.NatOps

/-! Values of the native operations, by one induction. Variables 0-2 numbers, 3 4 proofs. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {S : Set Name}

abbrev RowEqs := List (Tree × Tree)

namespace Tree

def atomFree : Tree → Bool
  | atom _ _ => false
  | bvar _ | sort _ | const _ _ | lit _ => true
  | app f a => f.atomFree && a.atomFree
  | lam A b | pi A b => A.atomFree && b.atomFree
  | letE A v b => A.atomFree && v.atomFree && b.atomFree
  | proj _ _ e => e.atomFree

theorem noAtoms_iff {t : Tree} : t.atomFree = true ↔ t.atoms = ∅ := by
  induction t <;> simp_all [atomFree, atoms, and_assoc]

theorem sub_sub (t : Tree) (s s' : Nat × Tree → Tree) :
    (t.sub s).sub s' = t.sub fun x => (s x).sub s' := by
  induction t <;> simp_all [sub]

def flat : Tree → Bool
  | atom _ _ => true
  | app f a => f.flat && a.flat
  | t => t.atomFree

theorem flat_rw {Ts : List Tree} {s s' : Nat × Tree → Tree} (hs : ∀ x, Rw B S Ts (s x) (s' x)) :
    ∀ {t : Tree}, t.flat = true → Rw B S Ts (t.sub s) (t.sub s')
  | atom _ _, _ => hs _
  | app f a, h => by
    rw [flat, Bool.and_eq_true] at h
    exact .app (flat_rw hs h.1) (flat_rw hs h.2)
  | bvar _, h | sort _, h | const _ _, h | lit _, h | lam _ _, h | pi _ _, h | letE _ _ _, h
  | proj _ _ _, h => by
    have h := noAtoms_iff.mp h
    rw [sub_closed h, sub_closed h]
    exact .refl _

end Tree

def RT.tree (G : Fn → Tree) (T : Nat → Tree) : RT → Tree
  | var i => .atom i nat
  | num n => Tree.num n
  | zero => Tree.zero
  | succ t => Tree.succ (t.tree G T)
  | call j a b c p q =>
    (G j).sub (at_ [a.tree G T, b.tree G T, c.tree G T, .atom p (T p), .atom q (T q)])

def RT.inst (G : Fn → Tree) (as : List Tree) : RT → Tree
  | var i => at_ as (i, nat)
  | num n => Tree.num n
  | zero => Tree.zero
  | succ t => Tree.succ (t.inst G as)
  | call j a b c p q =>
    (G j).sub (at_ [a.inst G as, b.inst G as, c.inst G as, at_ as (p, nat), at_ as (q, nat)])

theorem RT.tree_sub (G : Fn → Tree) (T : Nat → Tree) (as : List Tree) (t : RT) :
    (t.tree G T).sub (at_ as) = t.inst G as := by
  induction t with
  | var | num | zero => rfl
  | succ t ih => simp only [tree, inst, Tree.sub, ih]
  | call j a b c p q iha ihb ihc =>
    simp only [tree, inst, sub_sub]
    congr 1
    funext x
    obtain ⟨i, A⟩ := x
    match i with
    | 0 => exact iha
    | 1 => exact ihb
    | 2 => exact ihc
    | 3 | 4 => rfl
    | n + 5 => rfl

def Test.name : Test → Name
  | ble => `Nat.ble
  | beq => `Nat.beq
  | mod => `Nat.mod

def Cmp.out (e : Cmp) : Tree :=
  match e.op with
  | .mod => Tree.num e.val
  | _ => bl (e.val == 1)

namespace NRow

variable (L : Tree) (G : Fn → Tree) (r : NRow)

def types : List Tree :=
  [nat, nat, nat] ++ r.hs.map fun h =>
    app₂ L (h.1.tree G fun _ => .sort .zero) (h.2.tree G fun _ => .sort .zero)

def tree (t : RT) : Tree := t.tree G fun i => (r.types L G).getD i (.sort .zero)

def equs : RowEqs := r.eqs.map fun e =>
  (op₂ e.op.name (r.tree L G e.a) (r.tree L G e.b), e.out)

end NRow

section
variable (B S) (L : Tree) (G : Fn → Tree)

def Good (j : Fn) (a b c : Nat) : Prop :=
  ∀ p q, (if 1 ≤ j.hyps then NTy B S [] p (app₂ L (num a) (num c)) else p = .sort .zero) →
    (if 2 ≤ j.hyps then NTy B S [] q (app₂ L (num 0) (num (b + 1))) else q = .sort .zero) →
    Cv B S [] ((G j).sub (at_ [num a, num b, num c, p, q])) (num (j.val a b c))

end

variable {L : Tree} {G : Fn → Tree} {ρ : Nat → Nat} {hs : List (RT × RT)} {f : Nat → Tree}

def terms (ρ : Nat → Nat) (n : Nat) (f : Nat → Tree) : List Tree :=
  [num (ρ 0), num (ρ 1), num (ρ 2)] ++ (List.range n).map f

def At (B : Judge Φ) (S : Set Name) (Ts : List Tree) (es : RowEqs) (a b : Tree) : Prop :=
  ∀ (ρ : Nat → Nat) (f : Nat → Tree), let s := at_ (terms ρ (Ts.length - 3) f)
    List.Forall₂ (fun t T => NTy B S [] t (T.sub s)) (terms ρ (Ts.length - 3) f) Ts →
    (∀ e ∈ es, Cv B ((e.1.sub s).consts Φ) [] (e.1.sub s) e.2) → Cv B S [] (a.sub s) (b.sub s)

theorem terms_proof {n i : Nat} (h : i < n) (A : Tree) : at_ (terms ρ n f) (3 + i, A) = f i := by
  simp [at_, terms, h, Nat.add_comm 3 i]

theorem terms_past {n i : Nat} (h : 3 + n ≤ i) (A : Tree) :
    at_ (terms ρ n f) (i, A) = .sort .zero := by
  simp only [at_]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [terms]; omega)]
  rfl

theorem lt_rw {a a' b b' : Tree} (h1 : Cv B S [] a a') (h2 : Cv B S [] b b') :
    Rw B S [] (app₂ L a b) (app₂ L a' b') :=
  .app (.app (.refl _) (.of h1)) (.of h2)

theorem call_rw {j : Fn} (hF : (G j).flat = true) {a a' b b' c c' : Tree} (p q : Tree)
    (h1 : Cv B S [] a a') (h2 : Cv B S [] b b') (h3 : Cv B S [] c c') :
    Rw B S [] ((G j).sub (at_ [a, b, c, p, q])) ((G j).sub (at_ [a', b', c', p, q])) :=
  flat_rw (fun x => by
    obtain ⟨i, A⟩ := x
    match i with
    | 0 => exact .of h1
    | 1 => exact .of h2
    | 2 => exact .of h3
    | 3 | 4 => exact .refl _
    | n + 5 => exact .refl _) hF

theorem inst_value (hc : Nums B S)
    (hp : ∀ i h, hs[i]? = some h → NTy B S [] (f i) (app₂ L (num (h.1.eval ρ)) (num (h.2.eval ρ))))
    (hh : ∀ h ∈ hs, h.1.eval ρ < h.2.eval ρ) :
    ∀ {t : RT}, t.wf hs = true → (∀ x ∈ t.fns, (G x).flat = true) →
      (∀ x ∈ t.calls ρ, (1 ≤ x.fn.hyps → x.a < x.c) → Good B S L G x.fn x.a x.b x.c) →
      Cv B S [] (t.inst G (terms ρ hs.length f)) (num (t.eval ρ))
  | .var i, h, _, _ => by
    simp only [RT.wf, decide_eq_true_eq] at h
    match i with
    | 0 | 1 | 2 => exact (hc.num _).refl
  | .num n, _, _, _ => (hc.num n).refl
  | .zero, _, _, _ => hc.zero_num
  | .succ t, h, hF, hg => by
    have ih := inst_value hc hp hh (t := t) h hF hg
    exact ((hc.succ_num (t.eval ρ)).symm.rw (.app (.refl _) (.of ih.symm))).symm
  | .call j a b c p q, h, hF, hg => by
    simp only [RT.wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hc'⟩, h1⟩, h2⟩ := h
    simp only [RT.fns, List.mem_cons, List.mem_append] at hF
    simp only [RT.calls, List.mem_cons, List.mem_append] at hg
    have ea := inst_value hc hp hh ha (fun x hx => hF x (.inr (.inl (.inl hx))))
      fun x hx => hg x (.inr (.inl (.inl hx)))
    have eb := inst_value hc hp hh hb (fun x hx => hF x (.inr (.inl (.inr hx))))
      fun x hx => hg x (.inr (.inl (.inr hx)))
    have ec := inst_value hc hp hh hc' (fun x hx => hF x (.inr (.inr hx)))
      fun x hx => hg x (.inr (.inr hx))
    have proof {k : Nat} {u v : RT} (h3 : 3 ≤ k) (h4 : hs[k - 3]? = some (u, v)) :
        NTy B S [] (at_ (terms ρ hs.length f) (k, nat)) (app₂ L (num (u.eval ρ)) (num (v.eval ρ))) := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [Nat.add_sub_cancel_left] at h4
      rw [terms_proof (List.getElem?_eq_some_iff.mp h4).1]
      exact hp i _ h4
    have hlt : 1 ≤ j.hyps → a.eval ρ < c.eval ρ := fun h3 => by
      simp only [h3, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact hh (a, c) (List.mem_of_getElem? h1.2)
    have hp1 : if 1 ≤ j.hyps then NTy B S [] (at_ (terms ρ hs.length f) (p, nat))
        (app₂ L (num (a.eval ρ)) (num (c.eval ρ))) else at_ (terms ρ hs.length f) (p, nat) = .sort .zero := by
      by_cases h3 : 1 ≤ j.hyps
      · simp only [h3, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
        exact proof h1.1 h1.2
      · simp only [h3, ite_false, decide_eq_true_eq] at h1 ⊢
        exact terms_past h1 _
    have hq1 : if 2 ≤ j.hyps then NTy B S [] (at_ (terms ρ hs.length f) (q, nat))
        (app₂ L (num 0) (num (b.eval ρ + 1))) else at_ (terms ρ hs.length f) (q, nat) = .sort .zero := by
      by_cases h3 : 2 ≤ j.hyps
      · simp only [h3, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
        exact proof (u := .zero) (v := .succ b) h2.1 h2.2
      · simp only [h3, ite_false, decide_eq_true_eq] at h2 ⊢
        exact terms_past h2 _
    have hgood : Good B S L G j (a.eval ρ) (b.eval ρ) (c.eval ρ) :=
      hg ⟨j, a.eval ρ, b.eval ρ, c.eval ρ, p, q⟩ (.inl rfl) hlt
    have hgood := hgood _ _ hp1 hq1
    exact (hgood.symm.rw (call_rw (hF j (.inl rfl)) _ _ ea.symm eb.symm ec.symm)).symm

theorem RT.plain_wf : ∀ {t : RT}, t.plain = true → t.wf hs = true → t.wf [] = true
  | .var _, _, h | .num _, _, h | .zero, _, h => h
  | .succ t, h1, h2 => plain_wf (t := t) h1 h2

theorem RT.plain_fns : ∀ {t : RT}, t.plain = true → t.fns = []
  | .var _, _ | .num _, _ | .zero, _ => rfl
  | .succ t, h => plain_fns (t := t) h

theorem RT.plain_calls {t : RT} (h : t.plain = true) : t.calls ρ = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    have := RT.fn_mem ρ hx
    simp [plain_fns h] at this

theorem RT.plain_inst : ∀ {t : RT}, t.plain = true → t.wf hs = true →
    t.inst G (terms ρ hs.length f) = t.inst G (terms ρ 0 f)
  | .var i, _, h => by
    simp only [RT.wf, decide_eq_true_eq] at h
    match i with
    | 0 | 1 | 2 => rfl
  | .num _, _, _ | .zero, _, _ => rfl
  | .succ t, h1, h2 => congrArg Tree.succ (plain_inst (t := t) h1 h2)

theorem RT.plain_value (hc : Nums B S) {t : RT} (h : t.plain = true) (hw : t.wf hs = true) :
    Cv B S [] (t.inst G (terms ρ hs.length f)) (Tree.num (t.eval ρ)) := by
  rw [plain_inst h hw]
  exact inst_value (L := .bvar 0) (hs := []) (f := f) hc (fun _ _ h => by simp at h) (fun _ h => by simp at h)
    (plain_wf h hw) (by simp [plain_fns h]) (by simp [plain_calls h])

structure CondIn (B : Judge Φ) (G : Fn → Tree) (J : Set Name → Fn → Prop) (S : Set Name) (o : Test) :
    Prop where
  nums : Nums B S
  ble : o = .ble → Bool₂ B S (.const `Nat.ble []) Nat.ble
  beq : o = .beq → Bool₂ B S (.const `Nat.beq []) Nat.beq
  mod : o = .mod → J S .mod

theorem toNat_beq : ∀ b : Bool, (b.toNat == 1) = b := by decide

theorem CondIn.value {J : Set Name → Fn → Prop} {e : Cmp} (h : CondIn B G J S e.op) {a b : Tree} {m n : Nat}
    (ha : Cv B S [] a (num m)) (hb : Cv B S [] b (num n)) (hv : e.op.val m n = e.val)
    (hm : e.op = .mod → Cv B S [] (op₂ `Nat.mod (num m) (num n)) (num (m % n))) :
    Cv B S [] (op₂ e.op.name a b) e.out := by
  obtain ⟨o, _, _, v⟩ := e
  dsimp only at hv hm h ⊢
  have fin {c : Name} {r : Tree} (h5 : Cv B S [] (op₂ c (num m) (num n)) r) : Cv B S [] (op₂ c a b) r :=
    (h5.symm.rw (.app (.app (.refl _) (.of ha.symm)) (.of hb.symm))).symm
  subst hv
  cases o with
  | ble =>
    have := fin (h.ble rfl m n)
    simpa [Test.name, Cmp.out, Test.val, toNat_beq] using this
  | beq =>
    have := fin (h.beq rfl m n)
    simpa [Test.name, Cmp.out, Test.val, toNat_beq] using this
  | mod => exact fin (hm rfl)

structure Rows (B : Judge Φ) (L P Q : Tree) (G : Fn → Tree) (J : Set Name → Fn → Prop) : Prop where
  nums : ∀ {S j}, J S j → Nums B S
  flat : ∀ {S j}, J S j → (G j).flat = true
  rows : ∀ {S j}, J S j → ∀ r ∈ j.rows,
    At B S (r.types L G) (r.equs L G) (r.tree L G r.lhs) (r.tree L G r.rhs)
  fns : ∀ {S j}, J S j → ∀ r ∈ j.rows, ∀ t ∈ r.terms, ∀ x ∈ t.fns, J S x
  order : ∀ {S j}, J S j → ∀ r ∈ j.rows, r.hs ≠ [] → LtCert B S L P Q
  conds : ∀ {S j}, J S j → ∀ r ∈ j.rows, ∀ e ∈ r.eqs, ∀ a b : Tree,
    let S' := (op₂ e.op.name a b).consts Φ
    (∃ w : World B, w.Declares S') → CondIn B G J S' e.op
  lt : L.atoms = ∅
  modT : G .mod = op₂ `Nat.mod x y

theorem Rows.good {P Q : Tree} {J : Set Name → Fn → Prop} (H : Rows B L P Q G J) (S : Set Name) (j : Fn) (a b c : Nat)
    (hj : J S j)
    (hac : 1 ≤ j.hyps → a < c) : Good B S L G j a b c := by
  classical
  intro p q hp hq
  obtain ⟨r, hr, ρ, fit⟩ := j.covered a b c hac
  obtain ⟨hrj, hwf⟩ := j.rows_wf r hr
  have IH : ∀ S', ∀ t ∈ r.terms, ∀ x ∈ t.calls ρ, J S' x.fn → (1 ≤ x.fn.hyps → x.a < x.c) →
      Good B S' L G x.fn x.a x.b x.c := fun S' t ht x hx hJ hxc =>
    have hlt : x.fn.rank < j.rank ∨ x.fn = j ∧ x.fn.size x.b x.c < j.size b c :=
      hrj ▸ fit.calls t ht x hx
    H.good S' x.fn x.a x.b x.c hJ hxc
  have MD : ∀ S' a b, J S' .mod → Fn.mod.rank < j.rank → Good B S' L G .mod a b 0 :=
    fun S' a b hJ hlt => H.good S' .mod a b 0 hJ (by simp [Fn.hyps])
  subst hrj
  obtain ⟨rfl, rfl, rfl⟩ := fit.args
  simp only [NRow.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨⟨hlen, hl⟩, hwf⟩ := hwf
  have hc := H.nums hj
  have hL := H.lt
  simp only [NRow.lhs, RT.wf, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨hra, hrb⟩, hrc⟩, h1⟩, h2⟩ := hl
  have ex : ∀ i, ∃ t, (∀ h, r.hs[i]? = some h → NTy B S [] t (app₂ L (num (h.1.eval ρ)) (num (h.2.eval ρ)))) ∧
      (i = 0 → 1 ≤ r.fn.hyps → t = p) ∧ (i = 1 → 2 ≤ r.fn.hyps → t = q) := by
    intro i
    by_cases h3 : i = 0 ∧ 1 ≤ r.fn.hyps
    · obtain ⟨rfl, h3⟩ := h3
      refine ⟨p, fun h e => ?_, fun _ _ => rfl, nofun⟩
      simp only [h3, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1 hp
      have := h1.2.symm.trans e
      cases this
      exact hp
    by_cases h4 : i = 1 ∧ 2 ≤ r.fn.hyps
    · obtain ⟨rfl, h4⟩ := h4
      refine ⟨q, fun h e => ?_, nofun, fun _ _ => rfl⟩
      simp only [h4, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h2 hq
      have := h2.2.symm.trans e
      cases this
      exact hq
    cases e : r.hs[i]? with
    | none => exact ⟨.sort .zero, nofun, fun a b => absurd ⟨a, b⟩ h3, fun a b => absurd ⟨a, b⟩ h4⟩
    | some h =>
      have hm := List.mem_of_getElem? e
      obtain ⟨t, ht⟩ := hc.lt_proof (H.order hj r hr (List.ne_nil_of_mem hm)) (fit.hs h hm)
      refine ⟨t, fun h' e' => ?_, fun a b => absurd ⟨a, b⟩ h3, fun a b => absurd ⟨a, b⟩ h4⟩
      cases e'
      exact ht
  choose f hf hf0 hf1 using ex
  have val {t : RT} (ht : t ∈ r.terms) :
      Cv B S [] (t.inst G (terms ρ r.hs.length f)) (num (t.eval ρ)) :=
    inst_value hc hf fit.hs (hwf t ht) (fun x hx => H.flat (H.fns hj r hr t ht x hx))
      fun x hx => IH S t ht x hx (H.fns hj r hr t ht _ (RT.fn_mem ρ hx))
  have ma : r.a ∈ r.terms := by simp [NRow.terms]
  have mb : r.b ∈ r.terms := by simp [NRow.terms]
  have mc : r.c ∈ r.terms := by simp [NRow.terms]
  have mr : r.rhs ∈ r.terms := by simp [NRow.terms]
  have lhs : Cv B S [] (r.lhs.inst G (terms ρ r.hs.length f)) (r.lhs.inst G (terms ρ r.hs.length f)) →
      Cv B S [] ((G r.fn).sub (at_ [num (r.a.eval ρ), num (r.b.eval ρ), num (r.c.eval ρ), p, q]))
        (r.lhs.inst G (terms ρ r.hs.length f)) := by
    intro h
    refine (h.rw ?_).symm
    have ep : at_ (terms ρ r.hs.length f) (if 1 ≤ r.fn.hyps then 3 else 9, nat) = p := by
      by_cases h3 : 1 ≤ r.fn.hyps
      · simp only [h3, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
        exact (terms_proof (i := 0) (List.getElem?_eq_some_iff.mp h1.2).1 _).trans (hf0 0 rfl h3)
      · simp only [h3, ite_false] at hp ⊢
        rw [terms_past (by omega), hp]
    have eq : at_ (terms ρ r.hs.length f) (if 2 ≤ r.fn.hyps then 4 else 9, nat) = q := by
      by_cases h3 : 2 ≤ r.fn.hyps
      · simp only [h3, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
        exact (terms_proof (i := 1) (List.getElem?_eq_some_iff.mp h2.2).1 _).trans (hf1 1 rfl h3)
      · simp only [h3, ite_false] at hq ⊢
        rw [terms_past (by omega), hq]
    simp only [NRow.lhs, RT.inst, ep, eq]
    exact call_rw (H.flat hj) p q (val ma) (val mb) (val mc)
  have step : Cv B S [] (r.lhs.inst G (terms ρ r.hs.length f)) (r.rhs.inst G (terms ρ r.hs.length f)) := by
    have hty : List.Forall₂ (fun t T => NTy B S [] t (T.sub (at_ (terms ρ r.hs.length f))))
        (terms ρ r.hs.length f) (r.types L G) := by
      refine List.Forall₂.append ?_ ?_
      · simpa [Tree.sub] using ⟨hc.num _, hc.num _, hc.num _⟩
      · rw [List.forall₂_iff_get]
        refine ⟨by simp, fun i h3 h4 => ?_⟩
        have h5 : i < r.hs.length := by simpa using h3
        have hm := List.getElem_mem h5
        have m1 : r.hs[i].1 ∈ r.terms := by
          simp only [NRow.terms, List.mem_append, List.mem_flatMap]
          exact .inl (.inr ⟨_, hm, by simp⟩)
        have m2 : r.hs[i].2 ∈ r.terms := by
          simp only [NRow.terms, List.mem_append, List.mem_flatMap]
          exact .inl (.inr ⟨_, hm, by simp⟩)
        have := (hf i _ (List.getElem?_eq_getElem h5)).rw (lt_rw (val m1).symm (val m2).symm)
        simpa [Tree.sub, RT.tree_sub, sub_closed hL] using this
    have hl3 : (r.types L G).length - 3 = r.hs.length := by simp [NRow.types]
    have := H.rows hj r hr ρ f
    simp only [hl3, NRow.tree, RT.tree_sub] at this
    refine this hty fun e he => ?_
    obtain ⟨e, hme, rfl⟩ := List.mem_map.mp he
    have m1 : e.a ∈ r.terms := by
      simp only [NRow.terms, List.mem_append, List.mem_flatMap]
      exact .inr ⟨_, hme, by simp⟩
    have m2 : e.b ∈ r.terms := by
      simp only [NRow.terms, List.mem_append, List.mem_flatMap]
      exact .inr ⟨_, hme, by simp⟩
    obtain ⟨p1, p2⟩ := r.fn.rows_plain r hr e hme
    simp only [NRow.tree, Tree.sub, RT.tree_sub]
    intro w hw
    have hC := H.conds hj r hr e hme _ _ ⟨w, hw.1⟩
    refine hC.value (RT.plain_value hC.nums p1 (hwf _ m1)) (RT.plain_value hC.nums p2 (hwf _ m2))
      (fit.eqs e hme) (fun hmod => ?_) w hw
    have := MD _ (e.a.eval ρ) (e.b.eval ρ) (hC.mod hmod) (r.fn.rows_mod r hr e hme hmod)
      (.sort .zero) (.sort .zero) (by simp [Fn.hyps]) (by simp [Fn.hyps])
    rw [H.modT] at this
    simpa [Tree.sub, at_, Fn.val] using this
  exact fit.value ▸ ((lhs step.left).trans step).trans (val mr)
termination_by (j.rank, j.size b c)
decreasing_by
  · rcases hlt with h | ⟨h, h'⟩
    · exact .left _ _ h
    · rw [h] at h' ⊢
      exact .right _ h'
  · exact .left _ _ hlt

end Soulgem
