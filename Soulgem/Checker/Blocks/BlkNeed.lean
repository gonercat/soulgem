module

public import Soulgem.Checker.Blocks.BlkTerms

/-! Cells 1 and 2 of `bs` are the length and start of the list of terms, 4 cells an entry: the term and the places of
its parts. For a constant or literal, cell 1 is 0 for the first type of the block, else 1 plus the place of a constant,
and cell 3 is the start of its path. A path is 0 (type), 1 (value) or 2, a row and a declaration number (type of that
row), then the parts to visit, ended by 3. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {c : Name}

def Needs (B : Blocks Φ) (c : Name) : Set Name := {a | a = c ∨ ∀ {ζ : Sigs} (E : Env ζ) (pl : Place), Builds B E pl →
  (∀ x ∈ ext Φ c none, (pl x).isSome) → (pl a).isSome}

theorem Needs.of_decl (hB : B.Lawful) {r : RawBlock} (hc : Φ.decl c = some (.block r)) {x : Name} (hx : x ∈ Needs B c) {d : RawDecl}
    (hd : Φ.decl x = some d) : d.consts Φ ⊆ Needs B c := by
  intro a ha
  rcases hx with rfl | hx
  · cases hc.symm.trans hd
    by_cases e : a = x
    · exact .inl e
    · exact .inr fun E pl _ h => h a (by simp only [ext, hc]; exact ⟨ha, e⟩)
  · exact .inr fun E pl hE h => hE.closed hB x d (hx E pl hE h) hd a ha

theorem quotType_consts {q : Name} (hq : Φ.decl q = some .quot) {x : Name} {ps : List Name} {A : Tree} (h : quotType Φ.version x = some (ps, A)) :
    ∀ a ∈ A.consts Φ, a = q ∨ a ∈ RawDecl.quot.consts Φ := by
  have h1 : Φ.home `Quot = q := Φ.home_of_declares hq (by simp [RawDecl.declares, quotNames])
  have h2 : Φ.home `Quot.mk = q := Φ.home_of_declares hq (by simp [RawDecl.declares, quotNames])
  unfold quotType at h
  split at h
  · cases h; intro a ha; simp [Tree.consts] at ha
  split at h
  · cases h; intro a ha; simp [Tree.consts, h1] at ha; exact .inl ha
  split at h
  · cases h; intro a ha; simp [Tree.consts, h1] at ha; rcases ha with h | h
    · exact .inr h
    · exact .inl h
  split at h
  · cases h; intro a ha; simp [Tree.consts, h1, h2] at ha; exact .inl ha
  · cases h

theorem Needs.type (hB : B.Lawful) {r : RawBlock} (hc : Φ.decl c = some (.block r)) {x : Name} (hx : Φ.home x ∈ Needs B c) {ps : List Name} {A : Tree}
    (h : Φ.typeOf x = some (ps, A)) : A.consts Φ ⊆ Needs B c := by
  unfold Table.typeOf at h
  split at h
  · next b hd =>
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact fun a ha => Needs.of_decl hB hc hx hd ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hy)), ha⟩
  · next hd => exact fun a ha => (quotType_consts hd h a ha).elim (fun e => e ▸ hx) fun ha => Needs.of_decl hB hc hx hd ha
  · next d h1 h2 hd =>
    refine fun a ha => Needs.of_decl hB hc hx hd ?_
    cases d <;> simp only [RawDecl.statement, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact ha
    · exact .inl ha
    · exact ha
    · exact ha
  · cases h

end Soulgem

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {e e' : Exp}
  {F : Prop} {s : Stmt}

def goP (x : Nat) : Stmt :=
  .loop (.not (L .bs (&(x + 4)) ≐ #3)) (x + 8 ≔ L .nd (&(x + 7)) ;; x + 9 ≔ L .bs (&(x + 4)) ;; x + 4 ≔ &(x + 4) ⊞ #1 ;;
    .ite (&(x + 8) ≺ #(3 * 2 ^ 62)) (.ite (&(x + 9) ≐ #0) (x + 7 ≔ fnE (&(x + 8))) (x + 7 ≔ argE (&(x + 8)))) (
    .ite (.shr 58 (&(x + 8)) ≐ #51) (.ite (&(x + 9) ≐ #0) (cellOf .lt .wt (&(x + 7)) (&(x + 8)) 0 (x + 7))
        (.ite (&(x + 9) ≐ #1) (cellOf .lt .wt (&(x + 7)) (&(x + 8)) 1 (x + 7)) (cellOf .lt .wt (&(x + 7)) (&(x + 8)) 2 (x + 7)))) (
      need (.shr 58 (&(x + 8)) ≐ #52) ;; cellOf .jt .jw (&(x + 7)) (&(x + 8)) 2 (x + 7))))

def siblingP (x : Nat) : Stmt :=
  let gd (k : Nat) : Exp := L .gd (.shl 3 (&(x + 8)) ⊞ #k)
  x + 8 ≔ L .bs (&(x + 4) ⊞ #2) ;; x + 9 ≔ L .bs (&(x + 4) ⊞ #1) ;; x + 4 ≔ &(x + 4) ⊞ #2 ;;
    need (&(x + 8) ≺ C 146 ⋏ gd 1 ≺ &(x + 6) ⋏ .not (gd 9 ≺ &(x + 6)) ⋏ .not (&(x + 9) ≺ gd 1) ⋏ &(x + 9) ≺ gd 9) ;;
    x + 5 ≔ gcE (&(x + 9)) 0 ;; x + 6 ≔ L .ci (&(x + 5)) ;; need (.not (&(x + 6) ≐ #0))

def foundP (x : Nat) (o q : Exp) : Stmt :=
  x + 4 ≔ at' (&(x + 1)) 3 ;; x + 5 ≔ at' (&(x + 1)) 1 ;;
    .ite (&(x + 5) ≐ #0) (x + 5 ≔ gcE (at' (at' q 4) 11) 0)
      (need (&(x + 5) ⊟ #1 ≺ &x) ;; x + 6 ≔ L .bs (o ⊞ .shl 2 (&(x + 5) ⊟ #1)) ;; need (nodeE (&(x + 6)) 50) ;; x + 5 ≔ idxE (L .nd (&(x + 6)))) ;;
    x + 6 ≔ L .ci (&(x + 5)) ;; need (.not (&(x + 6) ≐ #0)) ;; x + 7 ≔ L .bs (&(x + 4)) ;; .ite (&(x + 7) ≐ #2) (siblingP x) .skip ;;
    .ite (&(x + 7) ≐ #1) (need (L .ck (&(x + 6)) ≐ #4 ⋏ .not (L .cp (&(x + 6)) ≐ #0)) ;; x + 7 ≔ L .cp (&(x + 6)) ⊟ #1)
      (x + 7 ≔ L .ct (&(x + 6))) ;;
    x + 4 ≔ &(x + 4) ⊞ #1 ;; goP x ;; x + 8 ≔ L .nd (&(x + 7)) ;;
    need (&(x + 8) ≐ &(x + 3) ⋎ (.shr 58 (&(x + 8)) ≐ #50 ⋏ .shr 58 (&(x + 3)) ≐ #50 ⋏ idxE (&(x + 8)) ≐ idxE (&(x + 3))))

def namedC (x : Nat) (o a : Exp) : Cnd :=
  let t := L .bs (o ⊞ .shl 2 (at' (&(x + 1)) 3))
  at' (&(x + 1)) 3 ≺ &x ⋏ nodeE t 50 ⋏ idxE (L .nd t) ≐ a

def needP (x : Nat) (q : Exp) : Stmt :=
  listP x (L .bs #1) (L .bs #2) (foundP x (L .bs #2) q) (namedC x (L .bs #2)) (.ite (&(x + 3) ≺ #(53 * 2 ^ 58)) .skip (foundP x (L .bs #2) q))

theorem wp_weaken {n : Nat} {Q Q' : Mem → Loc → Prop} (h : wp P (fun _ => True) n s Q m l) (hQ : ∀ m' l', Q m' l' → Q' m' l') :
    wp P (fun _ => True) n s Q' m l := wp_mono h hQ

def Good (N : Set Name) (Φ : Table) (G : Ghost) (t : Nat) : Prop := ∃ u, G.term t = some u ∧ u.consts Φ ⊆ N

theorem wp_go (N : Naming) [CmpHost N B] (hI : Inv m G B) {S : Set Name} {n : Nat} (h7 : Good S Φ G (l (x + 7))) {Q : Mem → Loc → Prop}
    (hQ : ∀ l', Below (x + 4) l l' → Good S Φ G (l' (x + 7)) → Q m l') : wp P (fun _ => True) n (goP x) Q m l := by
  refine wp_loop (fun m' l' => m' = m ∧ Below (x + 4) l l' ∧ Good S Φ G (l' (x + 7))) ⟨rfl, .refl _ _, h7⟩ ?_ fun m' l' ⟨e, h1, h2⟩ _ => e ▸ hQ l' h1 h2
  rintro n' - m' l' ⟨rfl, L₀, u, hu, hS⟩ -
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  generalize hl : set (set (set l' (x + 8) _) (x + 9) _) (x + 4) _ = l₁
  have L₁ : Below (x + 4) l l₁ := by
    subst hl; exact L₀.trans ((Below.set (by omega)).trans ((Below.set (by omega)).trans (.set (Nat.le_refl _))))
  have e7 : l₁ (x + 7) = l' (x + 7) := by subst hl; simp [set]
  have e8 : l₁ (x + 8) = rd m' .nd (l' (x + 7)) := by subst hl; simp [set, Exp.eval]
  clear hl
  obtain ⟨t, ht⟩ : ∃ t, t = l' (x + 7) := ⟨_, rfl⟩
  rw [← ht] at hu e7 e8
  have fin : ∀ {l₂ v} {u' : Tree}, l₂ = set l₁ (x + 7) v → G.term v = some u' → u'.consts Φ ⊆ S →
      m' = m' ∧ Below (x + 4) l l₂ ∧ Good S Φ G (l₂ (x + 7)) := fun h h1 h2 => by
    subst h; exact ⟨rfl, L₁.trans (.set (by omega)), _, by simpa [set] using h1, h2⟩
  have cell : ∀ {a c : Col} {i : Nat} {u' : Tree}, i < 3 → G.term (rd m' (if t < 2 ^ 30 then a else c) (idxOf (rd m' .nd t) * 3 + i)) = some u' →
      u'.consts Φ ⊆ S → wp P (fun _ => True) n' (cellOf a c (&(x + 7)) (&(x + 8)) i (x + 7)) (fun m'' l₂ => m'' = m' ∧ Below (x + 4) l l₂ ∧ Good S Φ G (l₂ (x + 7))) m' l₁ := by
    intro a c i u' hi h1 h2
    have ad : ∀ d : Col, (L d (.mul (idxE (&(x + 8))) #3 ⊞ #i)).eval m' l₁ = rd m' d (idxOf (rd m' .nd t) * 3 + i) := fun d => by
      have h' : idxOf (rd m' .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
      have h3 : (idxE (&(x + 8))).eval m' l₁ = idxOf (rd m' .nd t) := by simp only [idxE, Exp.eval, e8]; rfl
      simp only [Exp.eval] at h3 ⊢
      rw [h3]; congr 1; omega
    refine wp_ite (fun g => wp_set ?_) fun g => wp_set ?_
    · have g : l₁ (x + 7) < 2 ^ 30 := g
      rw [e7] at g; rw [ite_eq_left g] at h1
      exact fin rfl (ad a ▸ h1) h2
    · have g : ¬ l₁ (x + 7) < 2 ^ 30 := g
      rw [e7] at g; rw [ite_eq_right g] at h1
      exact fin rfl (ad c ▸ h1) h2
  have q1 : (fnE (&(x + 8))).eval m' l₁ = fnOf (rd m' .nd t) := by simp only [fnE, Exp.eval, e8]; rfl
  have q2 : (argE (&(x + 8))).eval m' l₁ = argOf (rd m' .nd t) := by simp only [argE, Exp.eval, e8]; rfl
  have node := (hI.terms _ _ hu).node
  refine wp_ite (fun c1 => ?_) fun c1 => wp_ite (fun c2 => ?_) fun c2 => wp_seq (wp_need fun c3 => ?_)
  all_goals simp only [Cnd.holds, Exp.eval, e8] at c1
  all_goals try simp only [Cnd.holds, Exp.eval, e8] at c2
  all_goals try simp only [Cnd.holds, Exp.eval, e8] at c3
  · obtain ⟨p, a, h1, h2, h3, h4⟩ : ∃ p a, G.term (fnOf (rd m' .nd t)) = some p ∧ G.term (argOf (rd m' .nd t)) = some a ∧ p.consts Φ ⊆ S ∧ a.consts Φ ⊆ S := by
      cases node with
      | app _ hg ha => exact ⟨_, _, hg, ha, fun _ h => hS (.inl h), fun _ h => hS (.inr h)⟩
      | lam _ ha => exact ⟨_, _, CmpHost.dom N hI.tabs (.inl hu), ha, fun _ h => hS (.inl h), fun _ h => hS (.inr h)⟩
      | pi _ ha => exact ⟨_, _, CmpHost.dom N hI.tabs (.inr hu), ha, fun _ h => hS (.inl h), fun _ h => hS (.inr h)⟩
      | _ => omega
    exact wp_ite (fun _ => wp_set (fin rfl (q1 ▸ h1) h3)) fun _ => wp_set (fin rfl (q2 ▸ h2) h4)
  · obtain ⟨A, v, d, rfl, hv, hd⟩ : ∃ A v d, u = .letE A v d ∧ G.term (part m' t 1) = some v ∧ G.term (part m' t 2) = some d := by
      cases node with
      | letE _ h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩
      | _ => omega
    exact wp_ite (fun _ => cell (by decide) (CmpHost.letE N hI.tabs hu) fun _ h => hS (.inl (.inl h))) fun _ =>
      wp_ite (fun _ => cell (by decide) hv fun _ h => hS (.inl (.inr h))) fun _ => cell (by decide) hd fun _ h => hS (.inr h)
  · obtain ⟨S', i', d, rfl, hd⟩ : ∃ S i d, u = .proj S i d ∧ G.term (pcell m' t 2) = some d := by
      cases node with
      | proj _ h1 _ h2 => exact ⟨_, _, _, rfl, h2⟩
      | _ => omega
    exact cell (by decide) hd fun _ h => hS (.inr h)

theorem same_lit {t t' : Nat} {u u' : Tree} (h : NodeOk m G t u) (h' : NodeOk m G t' u') (e : rd m .nd t = rd m .nd t') (hk : 53 ≤ rd m .nd t / 2 ^ 58) :
    u = u' := by
  cases h <;> cases h' <;> first | omega | (simp_all; done)

theorem found_ok (N : Naming) [CmpHost N B] {M : Mem} {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hB : B.Lawful) (hI : Inv m G B)
    (hb : ∀ i, rd m .bs i = b i) {eo eq : Exp} {n o q i t h : Nat} (h2 : Val m x l eo o) (h3 : Val m x l eq q) (ho : o < 2 ^ 32) (hq : q < 2 ^ 32)
    (hL : LinkOk b Φ M h (b (q + 3)) (b (q + 4))) (hi : i < n) (hn : n < 2 ^ 32) (Z : Entry m b l x o i t l') {tt : Tree} (ht : G.term t = some tt)
    (hk : rd m .nd t / 2 ^ 58 = 50 ∨ 53 ≤ rd m .nd t / 2 ^ 58) :
    Shows P m (x + 4) (foundP x eo eq) l' (Before (Tree.consts Φ) (· ∈ Needs B (nameOf M h)) G.term b o i → ∀ a ∈ tt.consts Φ, a ∈ Needs B (nameOf M h)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨r, hd, hR⟩ := hL.2
  let S : Set Name := {a | Before (Tree.consts Φ) (· ∈ Needs B (nameOf M h)) G.term b o i → a ∈ Needs B (nameOf M h)}
  intro nf
  suffices key : wp P (fun _ => True) nf (foundP x eo eq) (fun m' l₂ => m' = m ∧ Below (x + 4) l' l₂ ∧ ∀ a ∈ tt.consts Φ, a ∈ S) m l' from
    wp_weaken key fun _ _ ⟨a, b, c⟩ => ⟨a, b, fun H a ha => c a ha H⟩
  have hv := fun {l₂ : Loc} (L : Below (x + 4) l' l₂) => (⟨h2 _ (Z.on L).below, h3 _ (Z.on L).below⟩ : eo.eval m l₂ = o ∧ eq.eval m l₂ = q)
  have ii : i < 2 ^ 32 := by omega
  have named : ∀ l₁, Below (x + 4) l' l₁ → l₁ (x + 5) = b (o + 4 * i + 1) → wp P (fun _ => True) nf (.ite (&(x + 5) ≐ #0) (x + 5 ≔ gcE (at' (at' eq 4) 11) 0)
      (need (&(x + 5) ⊟ #1 ≺ &x) ;; x + 6 ≔ L .bs (eo ⊞ .shl 2 (&(x + 5) ⊟ #1)) ;; need (nodeE (&(x + 6)) 50) ;; x + 5 ≔ idxE (L .nd (&(x + 6)))))
      (fun m' l₂ => m' = m ∧ Below (x + 4) l' l₂ ∧ ∃ C, G.name (l₂ (x + 5)) = some C ∧ Φ.home C ∈ S) m l₁ := by
    intro l₁ L₁ e5
    refine wp_ite (fun _ => wp_set ?_) fun c1 => ?_
    · have q4 := b32 (q + 4)
      have e : (at' (at' eq 4) 11).eval m l₁ = typeRow b (b (q + 4)) 0 := by
        simp only [Exp.eval, (hv L₁).2, hb, typeRow]
        rw [show (q + 4) % 2 ^ 64 = q + 4 by omega]; exact congrArg b (by omega)
      have g0 : gcAt m (typeRow b (b (q + 4)) 0) 0 = h := (H.cells hI.tabs .gc (by decide) _).trans hL.1
      refine ⟨rfl, L₁.trans (.set (by omega)), nameOf M h, ?_, fun _ => .inl (Φ.home_of_declares hd ?_)⟩
      swap
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? (hR.type_get hR.pos), ?_⟩))
        exact congrArg (nameOf M) hL.1
      simp only [set, ite_true, gcE_eval, e, g0]
      exact H.name hI.tabs (hL.1 ▸ (hR.typeWf 0 hR.pos).name)
    · have v32 := b32 (o + 4 * i + 1)
      obtain ⟨p, hp⟩ : ∃ p, b (o + 4 * i + 1) = p + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa [Cnd.holds, Exp.eval, e5] using c1)
      have ep : (&(x + 5) ⊟ #1 : Exp).eval m l₁ = p := by
        show (l₁ (x + 5) + 2 ^ 64 - 1) % 2 ^ 64 = p
        rw [e5, hp]; omega
      refine wp_seq (wp_need fun g1 => wp_seq (wp_set (wp_seq (wp_need fun g2 => wp_set ?_))))
      have g1 : p < i := by have : (&(x + 5) ⊟ #1 : Exp).eval m l₁ < l₁ x := g1; rwa [ep, (Z.on L₁).ix] at this
      have e6 : (L .bs (eo ⊞ .shl 2 (&(x + 5) ⊟ #1)) : Exp).eval m l₁ = b (o + 4 * p) := by
        simp only [Exp.eval] at ep ⊢; rw [ep, (hv L₁).1, hb]; exact congrArg b (by omega)
      rw [e6] at g2 ⊢
      have e7 : (&(x + 6) : Exp).eval m (set l₁ (x + 6) (b (o + 4 * p))) = b (o + 4 * p) := by simp only [Exp.eval, set, ite_true]
      obtain ⟨u, hu, hk⟩ := nodeE_ok N hI e7 (by omega) g2
      refine ⟨rfl, L₁.trans ((Below.set (by omega)).trans (.set (by omega))), ?_⟩
      cases (hI.terms _ _ hu).node with
      | const _ hn _ => exact ⟨_, by simpa [set, idxE, Exp.eval, idxOf] using hn, fun H => H p g1 _ hu _ rfl⟩
      | _ => omega
  have rest : ∀ l₃, Below (x + 4) l' l₃ → ∀ C, G.name (l₃ (x + 5)) = some C → Φ.home C ∈ S → l₃ (x + 6) = rd m .ci (l₃ (x + 5)) → ¬ l₃ (x + 6) = 0 →
      wp P (fun _ => True) nf (
      .ite (&(x + 7) ≐ #1) (need (L .ck (&(x + 6)) ≐ #4 ⋏ .not (L .cp (&(x + 6)) ≐ #0)) ;; x + 7 ≔ L .cp (&(x + 6)) ⊟ #1)
        (x + 7 ≔ L .ct (&(x + 6))) ;;
      x + 4 ≔ &(x + 4) ⊞ #1 ;; goP x ;; x + 8 ≔ L .nd (&(x + 7)) ;;
      need (&(x + 8) ≐ &(x + 3) ⋎ (.shr 58 (&(x + 8)) ≐ #50 ⋏ .shr 58 (&(x + 3)) ≐ #50 ⋏ idxE (&(x + 8)) ≐ idxE (&(x + 3)))))
      (fun m' l₂ => m' = m ∧ Below (x + 4) l' l₂ ∧ ∀ a ∈ tt.consts Φ, a ∈ S) m l₃ := by
    intro l₃ L₃ C hC hh e6 g
    refine wp_seq ?_
    obtain ⟨ps, A, h4, h5⟩ := CH.type hI.tabs hC (e6 ▸ g)
    have go : ∀ l₄, Below (x + 4) l' l₄ → Good S Φ G (l₄ (x + 7)) → wp P (fun _ => True) nf (
        x + 4 ≔ &(x + 4) ⊞ #1 ;; goP x ;; x + 8 ≔ L .nd (&(x + 7)) ;;
        need (&(x + 8) ≐ &(x + 3) ⋎ (.shr 58 (&(x + 8)) ≐ #50 ⋏ .shr 58 (&(x + 3)) ≐ #50 ⋏ idxE (&(x + 8)) ≐ idxE (&(x + 3)))))
        (fun m' l₂ => m' = m ∧ Below (x + 4) l' l₂ ∧ ∀ a ∈ tt.consts Φ, a ∈ S) m l₄ := fun l₄ L₄ h7 => by
      refine wp_seq (wp_set (wp_seq (wp_go N hI (S := S) (by simpa [set] using h7) fun l₅ L₅ ⟨z, hz, hS⟩ => wp_seq (wp_set (wp_need fun g => ?_)))))
      have L₆ := L₄.trans ((Below.set (x := x + 4) (v := (&(x + 4) ⊞ #1 : Exp).eval m l₄) (Nat.le_refl _)).trans L₅)
      refine ⟨rfl, L₆.trans (.set (by omega)), fun a ha => hS ?_⟩
      simp only [Cnd.holds, Exp.eval, idxE, set, ite_true, show x + 3 ≠ x + 8 by omega, ite_false, (Z.on L₆).nd] at g
      have n1 := (hI.terms _ _ hz).node
      have n2 := (hI.terms _ _ ht).node
      by_cases h50 : rd m .nd t / 2 ^ 58 = 50
      · have g : rd m .nd (l₅ (x + 7)) / 2 ^ 58 = 50 ∧ idxOf (rd m .nd (l₅ (x + 7))) = idxOf (rd m .nd t) := by
          rcases g with g | ⟨g1, -, g2⟩
          · rw [g]; exact ⟨h50, rfl⟩
          · exact ⟨g1, g2⟩
        cases n1 with
        | const _ c1 _ => cases n2 with
          | const _ c2 _ =>
            rw [g.2] at c1
            cases c1.symm.trans c2
            exact ha
          | _ => omega
        | _ => omega
      · have g : rd m .nd (l₅ (x + 7)) = rd m .nd t := g.resolve_right fun h => h50 h.2.1
        rw [same_lit n1 n2 g (by omega)]; exact ha
    refine wp_weaken (Q := fun m' l₄ => m' = m ∧ Below (x + 4) l' l₄ ∧ Good S Φ G (l₄ (x + 7))) ?_ fun _ l₄ ⟨e, h1, h2⟩ => e ▸ go l₄ h1 h2
    refine wp_ite (fun _ => wp_seq (wp_need fun ⟨g1, g2⟩ => wp_set ?_)) fun _ =>
      wp_set ⟨rfl, L₃.trans (.set (by omega)), A, by simpa [set, Exp.eval, e6] using h5, fun a ha H => Needs.type hB hd (hh H) h4 ha⟩
    · simp only [Cnd.holds, Exp.eval, e6] at g1 g2
      obtain ⟨ps', A', v, h6, h7⟩ := CmpHost.defn N hI.tabs hC g1 g2
      refine ⟨rfl, L₃.trans (.set (by omega)), v, ?_, fun a ha H => ?_⟩
      · have : rd m .cp (rd m .ci (l₃ (x + 5))) < 2 ^ 32 := rd_lt m .cp _
        simp only [set, ite_true, Exp.eval, e6]
        rw [show (rd m .cp (rd m .ci (l₃ (x + 5))) + 2 ^ 64 - 1) % 2 ^ 64 = rd m .cp (rd m .ci (l₃ (x + 5))) - 1 by omega]; exact h7
      · have := Needs.of_decl hB hd (hh H) (d := .def ps' A' v) (by rw [Φ.home_eq h6 rfl]; exact h6)
        exact this (.inr ha)
  have after : ∀ l₂, Below (x + 4) l' l₂ → (∃ C, G.name (l₂ (x + 5)) = some C ∧ Φ.home C ∈ S) → wp P (fun _ => True) nf (
      x + 6 ≔ L .ci (&(x + 5)) ;; need (.not (&(x + 6) ≐ #0)) ;; x + 7 ≔ L .bs (&(x + 4)) ;; .ite (&(x + 7) ≐ #2) (siblingP x) .skip ;;
      .ite (&(x + 7) ≐ #1) (need (L .ck (&(x + 6)) ≐ #4 ⋏ .not (L .cp (&(x + 6)) ≐ #0)) ;; x + 7 ≔ L .cp (&(x + 6)) ⊟ #1)
        (x + 7 ≔ L .ct (&(x + 6))) ;;
      x + 4 ≔ &(x + 4) ⊞ #1 ;; goP x ;; x + 8 ≔ L .nd (&(x + 7)) ;;
      need (&(x + 8) ≐ &(x + 3) ⋎ (.shr 58 (&(x + 8)) ≐ #50 ⋏ .shr 58 (&(x + 3)) ≐ #50 ⋏ idxE (&(x + 8)) ≐ idxE (&(x + 3)))))
      (fun m' l₂ => m' = m ∧ Below (x + 4) l' l₂ ∧ ∀ a ∈ tt.consts Φ, a ∈ S) m l₂ := by
    rintro l₂ L₂ ⟨C, hC, hh⟩
    refine wp_seq (wp_set (wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq ?_)))))
    have g : ¬ rd m .ci (l₂ (x + 5)) = 0 := by simpa [Cnd.holds, Exp.eval, set] using g
    generalize hl : set (set l₂ (x + 6) _) (x + 7) _ = l₃
    have L₃ : Below (x + 4) l' l₃ := by subst hl; exact L₂.trans ((Below.set (by omega)).trans (.set (by omega)))
    have e5 : l₃ (x + 5) = l₂ (x + 5) := by subst hl; simp [set]
    have e6 : l₃ (x + 6) = rd m .ci (l₂ (x + 5)) := by subst hl; simp [set, Exp.eval]
    clear hl
    refine wp_ite (fun _ => ?_) fun _ => wp_skip (rest l₃ L₃ C (e5 ▸ hC) hh (e5 ▸ e6) (e6 ▸ g))
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun g1 => wp_seq (wp_set (wp_seq (wp_set (wp_need fun g2 => ?_)))))))))))
    generalize hl : set (set (set l₃ (x + 8) _) (x + 9) _) (x + 4) _ = l₄ at g1 g2 ⊢
    have L₄ : Below (x + 4) l' l₄ := by
      subst hl; exact L₃.trans ((Below.set (by omega)).trans ((Below.set (by omega)).trans (.set (Nat.le_refl _))))
    have e6' : l₄ (x + 6) = rd m .ci (l₂ (x + 5)) := by subst hl; simp [set, e6]
    have i32 : l₄ (x + 8) < 2 ^ 32 := by subst hl; simp only [set, Exp.eval, ite_true, show x + 8 ≠ x + 4 by omega, show x + 8 ≠ x + 9 by omega, ite_false]; exact rd_lt m .bs _
    have j32 : l₄ (x + 9) < 2 ^ 32 := by subst hl; simp only [set, Exp.eval, ite_true, show x + 9 ≠ x + 4 by omega, ite_false]; exact rd_lt m .bs _
    clear hl
    have gd : ∀ k, k < 16 → (L .gd (.shl 3 (&(x + 8)) ⊞ #k) : Exp).eval m l₄ = rd m .gd (8 * l₄ (x + 8) + k) := fun k hk => by
      simp only [Exp.eval]; exact congrArg _ (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := g1
    simp only [Cnd.holds, gd 1 (by decide), gd 9 (by decide), Nat.not_lt] at h1 h2 h3 h4 h5
    simp only [Exp.eval, e6'] at h1 h2 h3 h4 h5
    have g5 : (gcE (&(x + 9)) 0).eval m l₄ = gcAt m (l₄ (x + 9)) 0 := by rw [gcE_eval]; rfl
    rw [g5] at g2 ⊢
    have g2 : ¬ rd m .ci (gcAt m (l₄ (x + 9)) 0) = 0 := by simpa [Cnd.holds, Exp.eval, set] using g2
    obtain ⟨c', n1, n2⟩ := CH.sibling hI.tabs hC h1 h2 h3 h4 h5 g2
    exact rest _ (L₄.trans ((Below.set (by omega)).trans (.set (by omega)))) c' (by simpa [set] using n1) (n2 ▸ hh) (by simp [set, Exp.eval])
      (by simpa [set, Exp.eval] using g2)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_weaken (named _ ?_ ?_) fun _ l₂ ⟨e, h1, h2⟩ => e ▸ after l₂ h1 h2)))))
  · exact (Below.set (Nat.le_refl _)).trans (.set (by omega))
  · simp only [set, ite_true, Exp.eval, show x + 1 ≠ x + 4 by omega, ite_false, Z.at_, hb]; congr 1; omega

theorem needP_ok (N : Naming) [CmpHost N B] {M : Mem} {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hB : B.Lawful) (hI : Inv m G B)
    (hb : ∀ i, rd m .bs i = b i) {eq : Exp} {q h : Nat} (h3 : Val m x l eq q) (hq : q < 2 ^ 32) (hL : LinkOk b Φ M h (b (q + 3)) (b (q + 4))) :
    Shows P m x (needP x eq) l (Before (Tree.consts Φ) (· ∈ Needs B (nameOf M h)) G.term b (b 2) (b 1)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have h1 : Val m x l (L .bs #1) (b 1) := fun _ _ => by simp [Exp.eval, hb]
  have h2 : Val m x l (L .bs #2) (b 2) := fun _ _ => by simp [Exp.eval, hb]
  refine (listP_ok N (consts_collects Φ) hI hb h1 h2 (b32 _) (b32 _) (fun i hi t l' S us Z ht hS => ?_) (fun i hi t l' e S Z g hS => ?_)
    fun i hi t l' tt Z ht k0 k1 k2 k3 => ?_).weaken before_of_steps
  · exact found_ok N hB hI hb h2 h3 (b32 _) hq hL hi (b32 _) Z ht (.inl (by
      cases hN : (hI.terms _ _ ht).node with
      | const h _ _ => exact h))
  · obtain ⟨g1, g2, g3⟩ := g
    have hii : i < 2 ^ 32 := Nat.lt_trans hi (b32 _)
    have o32 := b32 2
    have p32 := b32 (b 2 + 4 * i + 3)
    have ep : (at' (&(x + 1)) 3).eval m l' = b (b 2 + 4 * i + 3) := by simp only [Exp.eval, Z.at_, hb]; congr 1; omega
    obtain ⟨p, hp⟩ : ∃ p, p = b (b 2 + 4 * i + 3) := ⟨_, rfl⟩
    rw [← hp] at ep p32
    have g1 : p < i := by have : (at' (&(x + 1)) 3).eval m l' < l' x := g1; rwa [ep, Z.ix] at this
    have et : (L .bs (L .bs #2 ⊞ .shl 2 (at' (&(x + 1)) 3)) : Exp).eval m l' = b (b 2 + 4 * p) := by
      simp only [Exp.eval, hb] at ep ⊢; rw [ep]; congr 1; omega
    obtain ⟨u, hu, hk⟩ := nodeE_ok N hI et (by decide) g2
    have g3 : idxOf (rd m .nd ((L .bs (L .bs #2 ⊞ .shl 2 (at' (&(x + 1)) 3)) : Exp).eval m l')) = e.eval m l' := g3
    rw [et] at g3
    intro Bf a ha
    cases (hI.terms _ _ hu).node with
    | const _ hn _ => rw [g3] at hn; cases hn.symm.trans hS; exact Bf p g1 _ hu a ha
    | _ => omega
  · refine .ite (fun c1 => .skip fun _ a ha => ?_) fun c1 => ?_
    · simp only [Cnd.holds, Exp.eval, Z.nd] at c1
      cases (hI.terms _ _ ht).node with
      | bvar | sort => exact ha.elim
      | _ => omega
    · simp only [Cnd.holds, Exp.eval, Z.nd] at c1
      exact found_ok N hB hI hb h2 h3 (b32 _) hq hL hi (b32 _) Z ht (.inr (by omega))

end Soulgem.R.Blk
