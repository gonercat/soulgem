module

public import Soulgem.Checker.Blocks.RecMajor
public import Soulgem.Checker.Blocks.RecKnown
public import Soulgem.Checker.Blocks.RecEnv

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k x : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}

structure TypeKnown (Φ : Table) (m : Mem) (G : Ghost) (S : DSkel) (rb : RawBlock) (b : Nat → Nat) (kk : Nat × Nat) (y : Nat) (Tg : Tree) : Prop where
  term : G.term (if kk.1 = 0 then b y else b (y + 12)) = some Tg
  own : kk.1 = 0 → Tg = S.own.getD kk.2 (.sort .zero)
  inst : kk.1 ≠ 0 → Tg = (S.record Φ rb kk.1).rest (S.typeAt Φ rb kk).type ∧ (S.typeAt Φ rb kk).params = (S.record Φ rb kk.1).params
  fit : FitIn (S.record Φ rb kk.1).params (S.record Φ rb kk.1).nparams Tg
  name : G.name (gcAt m (b (y + 11)) 0) = some (S.typeAt Φ rb kk).name

omit [Stat B] [Need B] [Tabs B] in
theorem TypeKnown.typeIn {S : DSkel} {rb : RawBlock} {kk : Nat × Nat} {y D : Nat} {Tg : Tree} (h : TypeKnown Φ m G S rb b kk y Tg) (ls : List RawLevel) :
    S.typeIn Φ rb ls D kk (S.typeAt Φ rb kk) =
      (Tg.instL (S.record Φ rb kk.1).params (S.groupAt Φ rb ls D kk.1).levels).put (argsAt (S.groupAt Φ rb ls D kk.1).params) 0 := by
  obtain ⟨g, s⟩ := kk
  cases g with
  | zero => rw [DSkel.typeIn, ite_eq_left rfl, h.own rfl]; rfl
  | succ g =>
    obtain ⟨h1, h2⟩ := h.inst (Nat.succ_ne_zero g)
    rw [DSkel.typeIn, ite_eq_right (Nat.succ_ne_zero g), DSkel.restIn, DSkel.groupAt_block, h1, h2]

/-- Leaves the type of the class in `x`, its frame in `x + 1`, the class at the parameters in `x + 2` and its frame
below the indices in `x + 3`. The cells of the type are at `&9`; `&5` is the group. -/
def classAtP (x : Nat) (d : Exp) (s : Stmt) : Stmt :=
  pickP x (&5 ≐ #0) (L .bs (&9)) (at' (&9) 12) ;; hint (x + 1) ;; need (frameIs (&(x + 1)) (&12) (&14) d #0 (&13) (&4)) ;;
  atGroupP (x + 2) (gcE (at' (&9) 11) 0) (&12) (&13) (&14) (hint (x + 3) ;; need (frameIs (&(x + 3)) (&12) #0 (d ⊞ &16) #0 #(2 ^ 31) (&4)) ;; s)

omit [Stat B] [Need B] in
theorem Shows.class_ (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {rb : RawBlock} {ps : List Name}
    {kk : Nat × Nat} {y d : Nat} {ed : Exp} {Tg : Tree} (E : Env N Φ m G S rb ps b kk l) (h5 : l 5 = kk.1) (h9 : l 9 = y) (y32 : y < 2 ^ 41)
    (K : TypeKnown Φ m G S rb b kk y Tg) (hn : (S.record Φ rb kk.1).nparams = l 14) (hx : 18 ≤ x) (hx' : x + 5 ≤ 99) (hd : Val m x l ed d) (d34 : d < 2 ^ 34)
    (h : ∀ l' C, Below x l l' → G.term (l' x) = some Tg → l' (x + 1) < 2 ^ 32 → l' (x + 3) < 2 ^ 32 → G.term (l' (x + 2)) = some C →
      ClassKnown Φ m G S rb (selfLevels rb.params) ps kk (S.np + d) (l' (x + 1)) (l' (x + 3)) Tg C → Shows P m (x + 4) s l' F) :
    Shows P m x (classAtP x ed s) l F := by
  obtain ⟨f1, f2, f3, f4⟩ := E.few
  have C := E.group
  obtain ⟨a₀, tW⟩ := C.head
  have lW : (atGroup S Φ rb kk.1 a₀).levelsIn ps := C.levels_at a₀
  have pl : (S.groupAt Φ rb (selfLevels rb.params) (S.np + d) kk.1).params.length = l 14 := E.count (Nat.le_add_right _ _)
  have v : ∀ i < 18, Val m x l (&i) (l i) := fun i hi => .loc rfl (by omega)
  have v9 : Val m x l (&9) y := .loc h9 (by omega)
  refine .lower (k := x) (.pick (v := if kk.1 = 0 then b y else b (y + 12)) (fun hc => ?_) (fun hc => ?_) fun l1 L1 e1 => ?_) (Nat.le_refl _)
  · have hc : kk.1 = 0 := h5.symm.trans hc
    rw [ite_eq_left hc]; exact (v9.cell hb).now
  · have hc : ¬ kk.1 = 0 := fun e => hc (h5.trans e)
    rw [ite_eq_right hc]; exact (v9.at_ hb y32 12).now
  have e1 : l1 x = _ := e1.s
  refine .hint (x := x + 1) (Nat.le_refl _) (by omega) fun e₁ e₁32 l2 L2 r2 => .need' fun g2 => ?_
  have L02 : Below x l l2 := L1.trans (L2.mono (Nat.le_succ x))
  have g₁ := E.rest N hI (L02.mono hx) (Nat.le_add_right S.np d) rfl r2 ((hd l2 L02).trans (by omega)) g2
  have up : ∀ {e : Exp} {w : Nat}, Val m x l e w → Val m (x + 2) l2 e w := fun h => (h.on L02 (Nat.le_refl _)).up (by omega)
  refine atGroupP_ok N hI C (by omega) (up ((v9.at_ hb y32 11).gc 0)) K.name (up (v 12 (by decide))) (up (v 13 (by decide))) (up (v 14 (by decide))) f4
    fun l3 L3 h3 => .hint (x := x + 3) (Nat.le_refl _) (by omega) fun e₂ e₂32 l4 L4 r4 => .need' fun g4 => ?_
  have L24 : Below (x + 2) l2 l4 := L3.trans (L4.mono (by omega))
  have L04 : Below x l l4 := L02.trans (L24.mono (by omega))
  have es : (ed ⊞ &16).eval m l4 = d + (S.typeAt Φ rb kk).nindices := by
    simp only [Exp.eval, hd l4 L04, L04 16 (by omega), E.nidx]; omega
  obtain ⟨fr₂, Fr₂⟩ := frame_of N hI (ev := e₂) (kv := 0) (sv := d + (S.typeAt Φ rb kk).nindices) (vv := 0) (cv := 2 ^ 31) (show (&(x + 3)).eval m l4 = e₂ from r4)
    (v 12 (by decide) l4 L04) rfl es rfl rfl (v 4 (by decide) l4 L04) tW g4
  rw [E.names] at Fr₂
  have q1 : l4 (x + 1) = e₁ := (L24 _ (by omega)).trans r2
  refine h l4 (atGroup S Φ rb kk.1 (S.typeAt Φ rb kk).name) L04 ?_ (q1 ▸ e₁32) (r4 ▸ e₂32) ?_ ⟨⟨_, _, _, _, q1.symm ▸ g₁, ?_, K.typeIn _⟩, fun h' R => ?_⟩
  · rw [L24 x (by omega), L2 x (by omega), e1]; exact K.term
  · rw [L4 (x + 2) (by omega)]; exact h3
  · rw [pl, ← hn]; exact K.fit
  · obtain ⟨n', hn'⟩ := (atGroup S Φ rb kk.1 (S.typeAt Φ rb kk).name).reads_bdd
    have := (Fr₂.up E.own lW (List.Subset.refl ps) n').lift ⟨C.levels_at _, hn'⟩ (r4 ▸ R)
    simp only [DSkel.classAt, List.append_nil]
    rw [show S.np + d + (S.typeAt Φ rb kk).nindices - S.np = d + (S.typeAt Φ rb kk).nindices by omega]
    exact this

end Soulgem.R.Blk
