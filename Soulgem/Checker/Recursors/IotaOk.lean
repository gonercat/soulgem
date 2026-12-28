module

public import Soulgem.Checker.Recursors.PutOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {Y : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

theorem rr_grow (K : Grow m G m' G') (a i : Nat) : rr m' a i = rr m a i := by
  rw [rr, rr, K.fixed .rr (by decide), K.fixed .ci (by decide)]

theorem ru_grow (K : Grow m G m' G') (x i : Nat) : ru m' x i = ru m x i := K.fixed .ru (by decide) _

theorem Right.grow (K : Grow m G m' G') {c x us before fs f} : Right m' G' Φ c x us before fs f ↔ Right m G Φ c x us before fs f := by
  have i : ∀ {t us f}, Inst G' Φ c t us f ↔ Inst G Φ c t us f := fun {t us f} =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [K.ghost.term] at h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rwa [K.ghost.term]⟩⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [ru_grow K] at h1 h2; exact .term h1 (i.mp h2)
    · rw [ru_grow K] at h2; exact .arg h1 h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .term (by rwa [ru_grow K]) (by rw [ru_grow K]; exact i.mpr h2)
    · exact .arg h1 (by rwa [ru_grow K])

theorem Right.exists {c x us before} (side : if ru m x 3 = 0 then 3 < before.length else Closes G Φ c (ru m x 3 - 1)) (fs) :
    ∃ f, Right m G Φ c x us before fs f := by
  split at side
  · next h => exact ⟨_, .arg side h⟩
  · next h => obtain ⟨y, tt, h1, h2, -⟩ := side; exact ⟨_, .term h (.intro (A := y.2) h1 h2)⟩

inductive Found (B : Judge Φ) (m : Mem) (G : Ghost) (a p q x : Nat) (nm : Name) (us : List RawLevel) (v tag : Nat) : Prop
  | ctor : tag % 4 = 0 → kind m v = 8 → rd m .va v = ru m x 1 → ru m x 2 ≤ cnt m v → cnt m v = rr m (ru m x 1) 3 / 2 →
      Ok (B := B) m G (Of m G (rd m .st (p + (q - 1)))) v → Found B m G a p q x nm us v tag
  | eta : tag = rr m a 3 → tag % 4 = 1 → x = rr m a 2 → Ok (B := B) m G (Of m G (rd m .st (p + (q - 1)))) v →
      Found B m G a p q x nm us v tag
  | k : tag % 4 = 2 → v = 1 → KOut B m G a p q x nm us m G → Found B m G a p q x nm us v tag

omit [Tabs B] in
theorem red_last {w : World B} {f : Tree} {ts : List Tree} {e u : Tree} (h : w.Red e u) :
    w.Red (f.apps (ts ++ [e])) (f.apps (ts ++ [u])) := by
  rw [Tree.apps_append, Tree.apps_append]; exact (World.Red.refl _).app h

theorem vec_parts {p nb q c : Nat} (h : nb < q) (h' : q ≤ c) :
    vec m p c = vec m p nb ++ vec m (p + nb) (q - 1 - nb) ++ [rd m .st (p + (q - 1))] ++ vec m (p + q) (c - q) := by
  have e : ∀ v : Nat, [rd m .st v] = vec m v 1 := fun v => by simp [vec]
  rw [e, show p + (q - 1) = p + (nb + (q - 1 - nb)) by omega, ← vec_append, ← vec_append,
    show p + q = p + (nb + (q - 1 - nb) + 1) by omega, ← vec_append]
  congr 1; omega

theorem fill_of_arg {w : Named B} {L : List Nat} (h : ∀ v ∈ L, v ≠ 0) {ts} (h' : List.Forall₂ (Arg m G w) L ts) :
    List.Forall₂ (Fill m G w) L ts := by
  induction h' with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.2.resolve_left (h _ (.head _))) (ih fun v hv => h v (.tail _ hv))

theorem fill_back {w : Named B} {L : List Nat} (K : Grow m G m' G') (W : Vals m G) (h : ∀ v ∈ L, Is m v) {ts}
    (h' : List.Forall₂ (Fill m' G' w) L ts) : List.Forall₂ (Fill m G w) L ts := by
  induction h' with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.back K W (h _ (.head _))) (ih fun v hv => h v (.tail _ hv))

theorem vec_is {p c : Nat} (hc : StVals m p c) : ∀ v ∈ vec m p c, Is m v := fun v hv => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; exact hc j (List.mem_range.mp hj)

theorem iota_tree {a p q c x v tag nb : Nat} {nm : Name} {us : List RawLevel} {gs : List Nat} {S : Name}
    (hI : Inv m G B) (K : Grow m G m' G') (rows : RedRows m G B) (hn : G.name a = some nm) (hx : ru m x 0 = a)
    (hc : StVals m p c) (hq : q ≤ c) (h0 : rr m a 0 = q) (h1 : rr m a 1 = nb) (hq0 : q ≠ 0)
    (hS : tag % 4 = 1 → G.name (tag / 4) = some S)
    (F : Found B m G a p q x nm us v tag) (len : gs.length = if tag % 4 = 2 then 0 else ru m x 2)
    (hg : if tag % 4 = 1 then Projs S v m' G' gs else gs = (List.range gs.length).map fun i => arg m v (cnt m v - gs.length + i))
    {w : Named B} {s : Tree} (hs : Ap m' G' (Con B nm us) (vec m p c) w s) (good : w.Good s) :
    ∃ s', Put m G Φ nm x us m' G' (vec m p nb) gs (vec m (p + q) (c - q)) w s' ∧ w.Red s s' := by
  have R := rows.rules x nm (by rw [hx]; exact hn) (by rw [hx, h0]; exact hq0)
  have hnb : nb < q := by have := R.low; rwa [hx, h0, h1] at this
  have nz : ∀ {p' c'}, p ≤ p' → p' + c' ≤ p + c → ∀ v ∈ vec m p' c', v ≠ 0 := fun {p' c'} h h' v hv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have := List.mem_range.mp hj
    have := hc (p' - p + j) (by omega)
    rw [show p + (p' - p + j) = p' + j by omega] at this
    exact Nat.pos_iff_ne_zero.mp this.1
  rw [vec_parts hnb hq] at hs
  obtain ⟨_, rest, hs₁, a4, rfl⟩ := Ap.split.mp hs
  obtain ⟨_, es, hs₂, a3, rfl⟩ := Ap.split.mp hs₁
  obtain ⟨_, mid, ⟨_, before, rfl, a1, rfl⟩, a2, rfl⟩ := Ap.split.mp hs₂
  clear hs hs₁ hs₂
  obtain ⟨e, rfl⟩ : ∃ e, es = [e] := by cases a3 with | cons _ h => cases h; exact ⟨_, rfl⟩
  have fe : Fill m' G' w (rd m .st (p + (q - 1))) e := by
    cases a3 with
    | cons h _ => exact h.2.resolve_left (Nat.pos_iff_ne_zero.mp (hc _ (by omega)).1)
  have app₂ : (((Tree.const nm us).apps before).apps mid).apps [e] = (Tree.const nm us).apps (before ++ mid ++ [e]) := by
    rw [Tree.apps_append, Tree.apps_append]
  rw [app₂] at good ⊢
  have l1 : before.length = nb := by rw [← a1.length_eq, length_vec]
  have l2 : mid.length = q - 1 - nb := by rw [← a2.length_eq, length_vec]
  have cl : ∀ {L ts}, List.Forall₂ (Arg m' G' w) L ts → ∀ t ∈ ts, t.Closed := fun {L ts} h t ht => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact ((List.forall₂_iff_get.mp h).2 j (by rw [h.length_eq]; exact hj) hj).1
  have P : Places m a before mid := ⟨l1.trans h1.symm, by rw [List.length_append, l1, l2, h0]; omega,
    fun t ht => (List.mem_append.mp ht).elim (cl a1 t) (cl a2 t)⟩
  have gM := good.head
  have ge : w.Good e := gM.args e (by simp)
  have side : if ru m x 3 = 0 then 3 < before.length else Closes G Φ nm (ru m x 3 - 1) := by
    have := R.side; rwa [hx, h1, ← l1] at this
  suffices ∃ fs f, List.Forall₂ (Arg m' G' w) gs fs ∧ Right m G Φ nm x us before fs f ∧
      w.Red ((Tree.const nm us).apps (before ++ mid ++ [e])) f by
    obtain ⟨fs, f, b1, b2, b3⟩ := this
    exact ⟨_, ⟨before, fs, rest, f, a1, b1, a4, b2, rfl⟩, red_head b3 rest⟩
  cases F with
  | k ht hv hk =>
    rw [ite_eq_left ht] at len
    obtain rfl := List.length_eq_zero_iff.mp len
    obtain ⟨f, hf⟩ := Right.exists (us := us) side []
    refine ⟨[], f, .nil, hf, hk w before mid e f (fill_back K hI.vals (vec_is fun j hj => hc j (by omega)) ?_) P gM hf⟩
    have hp := vec_parts (m := m) (p := p) hnb (Nat.le_refl q)
    rw [Nat.sub_self, show vec m (p + q) 0 = [] from rfl, List.append_nil] at hp
    rw [hp]
    refine forall₂_append (forall₂_append (fill_of_arg (nz (by omega) (by omega)) a1) (fill_of_arg (nz (by omega) (by omega)) a2)) (.cons fe .nil)
  | ctor ht hk hv hnf har o =>
    have iv := o.1
    have k' := K.kind iv
    rw [ite_eq_right (by omega)] at len
    rw [ite_eq_right (by omega), len] at hg
    have V := hI.vals v iv
    obtain ⟨u, fu, ru'⟩ := (o.fwd (S' := Of m' G' (rd m .st (p + (q - 1)))) K hI.vals fun w s h => h.back K hI.vals (hc _ (by omega))).2 w e fe ge
    cases fu with
    | @capp _ k lk as c1 c2 c3 c4 =>
      obtain ⟨k', us', hy⟩ := hI.capp iv hk
      rw [K.va iv, K.vb iv] at c2
      have ey := (K.ghost.con hy).symm.trans c2
      have hkn : G.name (ru m x 1) = some k := by
        rw [← hv, hI.con _ _ _ _ hy]; exact congrArg _ (congrArg Prod.fst (Option.some.inj ey))
      rw [K.cnt iv] at c3
      have cas := Fill.all_closed c4
      obtain ⟨f, hf⟩ := Right.exists (us := us) side (as.drop (cnt m v - ru m x 2))
      have hr := R.rule k hkn us lk before mid (as.take (cnt m v - ru m x 2)) (as.drop (cnt m v - ru m x 2)) f (hx ▸ P)
        (by rw [List.take_append_drop]; exact cas) (by rw [List.length_drop]; omega) (by rw [List.take_append_drop]; omega) hf
      rw [List.take_append_drop] at hr
      have r1 := red_last (f := .const nm us) (ts := before ++ mid) ru'
      refine ⟨_, f, ?_, hf, r1.trans (hr _ (r1.good gM))⟩
      refine List.forall₂_iff_get.mpr ⟨by rw [len, List.length_drop]; omega, fun j h2 h3 => ?_⟩
      have hj : j < ru m x 2 := by omega
      simp only [List.get_eq_getElem, hg, List.getElem_map, List.getElem_range, List.getElem_drop]
      have := c4 (cnt m v - ru m x 2 + j) (by omega)
      rw [K.argOf iv V (by omega)] at this
      exact ⟨this.closed, .inr this⟩
    | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => omega
  | eta ht ht1 hx2 o =>
    have iv := o.1
    rw [ite_eq_left ht1] at hg
    obtain ⟨u, fu, ru'⟩ := (o.fwd (S' := Of m' G' (rd m .st (p + (q - 1)))) K hI.vals fun w s h => h.back K hI.vals (hc _ (by omega))).2 w e fe ge
    obtain ⟨S', e1, e2⟩ := rows.etas a nm hn (by rw [h0]; exact hq0) (ht ▸ ht1) (hx2 ▸ hx)
    obtain rfl : S = S' := Option.some.inj ((hS ht1).symm.trans (ht ▸ e1))
    rw [ite_eq_right (by omega)] at len
    obtain ⟨f, hf⟩ := Right.exists (us := us) side ((List.range (ru m x 2)).map fun i => .proj S i u)
    have r1 := red_last (f := .const nm us) (ts := before ++ mid) ru'
    have r2 := r1.trans (e2 us before mid u f P fu.closed (hx2 ▸ hf) _ (r1.good gM))
    refine ⟨_, f, ?_, hf, r2⟩
    refine List.forall₂_iff_get.mpr ⟨by rw [len, List.length_map, List.length_range], fun j h2 h3 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rcases hg.2 j h2 with ⟨hv, h1⟩ | p
    · have gp : w.Good (.proj S j u) := by
        have hm : Tree.proj S j u ∈ (List.range (ru m x 2)).map fun i => Tree.proj S i u := by
          simp only [List.length_map, List.length_range] at h3
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr h3, rfl⟩
        have gf := r2.good gM
        cases hf with
        | term => exact gf.args _ (List.mem_append_right _ hm)
        | arg => exact gf.args _ hm
      have k1 : kind m' 1 = 12 := (K.kind ⟨by decide, hI.blank.1⟩).trans hI.blank.2.1
      subst hv
      cases fu with
      | blank _ hp hc => rw [h1]; exact ⟨hc, .inr (.blank k1 (Judge.Lawful.proj_proof gp.2 hp) hc)⟩
      | _ => omega
    have := Fill.proj (w := w) p.kind p.name (p.str ▸ fu)
    rw [p.field] at this
    exact ⟨this.closed, .inr this⟩

theorem Ok.via {v u r : Nat} (hI : Inv m G B) (hv : Is m v) (h : Ok (B := B) m G (Of m G v) u) (K : Grow m G m' G')
    (h' : Ok (B := B) m' G' (Of m' G' u) r) : Ok (B := B) m' G' (Of m' G' v) r :=
  h'.red (h.fwd (S' := Of m' G' v) K hI.vals fun _ _ h => h.back K hI.vals hv).2

theorem row_eval {e : Exp} {l : Loc} {a i : Nat} (h : e.eval m l = a) (hi : i < 4) :
    (L .rr (rowE e ⊞ #i)).eval m l = rr m a i := by
  have : rd m .ci a < 2 ^ 32 := rd_lt m .ci a
  simp only [rowE, Exp.eval, h, rr]; congr 1; omega

theorem rule_eval {e : Exp} {l : Loc} {x i : Nat} (h : e.eval m l = x) (hx : x < 2 ^ 34) (hi : i < 4) :
    (L .ru (.shl 2 e ⊞ #i)).eval m l = ru m x i := by
  simp only [Exp.eval, h, ru]; congr 1; omega

theorem rule_eval₀ {e : Exp} {l : Loc} {x : Nat} (h : e.eval m l = x) (hx : x < 2 ^ 34) :
    (L .ru (.shl 2 e)).eval m l = ru m x 0 := by
  simp only [Exp.eval, h, ru]; congr 1; omega

def Search (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (a p q : Nat) (nm : Name) (us : List RawLevel) (sp : Nat) (l : Loc)
    (m₁ : Mem) (l₁ : Loc) : Prop := ∃ G₁, Step m G B m₁ G₁ sp ∧ (∀ y ∈ [0, 1, 2, 3, 4, 6, 10], l₁ y = l y) ∧
  (l₁ 13 ≠ 0 → ru m₁ (l₁ 8) 0 = a ∧ l₁ 8 < 2 ^ 34 ∧ l₁ 9 = (if l₁ 11 % 4 = 2 then 0 else ru m₁ (l₁ 8) 2) ∧ l₁ 11 < 2 ^ 32 ∧
    Found B m₁ G₁ a p q (l₁ 8) nm us (l₁ 7) (l₁ 11))

theorem wp_find (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hw' : ∀ j < n, FormSpec B (prog Y) j .cheap (fun v sp => [v, 0, sp]) True) (hc : ∀ j < n, NatconSpec B (prog Y) j)
    (hk : ∀ j < n, KruleSpec B (prog Y) j) {a lv p sp : Nat} {nm : Name} {us : List RawLevel} {l : Loc} (hI : Inv m G B)
    (hcon : G.con a lv = some (nm, us)) (hlv : lv < 2 ^ 32) (hq : rr m a 0 ≠ 0) (hp : p + rr m a 0 ≤ vsp m)
    (hcells : StVals m p (rr m a 0)) (hsp : sp ≤ 2 ^ 31) (l0 : l 0 = a) (l1 : l 1 = lv) (l2 : l 2 = p) (l4 : l 4 = sp)
    (l6 : l 6 = rr m a 0) (l8 : l 8 = rr m a 2) (l9 : l 9 = 0) (l11 : l 11 = rr m a 3) (l13 : l 13 = 1) :
    wp (prog Y) (fun _ => True) n (.ite (.low 2 &11 ≐ #2)
      (7 ≔ #1 ;; .call 13 .krule [&0, &1, &2, &6, .shr 2 &11, &8, &4]) iotaP.find)
      (Search B m G a p (rr m a 0) nm us sp l) m l := by
  have hv := hI.vsp
  have r32 : ∀ x i, rr m x i < 2 ^ 32 := fun x i => rd_lt m .rr _
  have ne : ∀ {l₁ : Loc} {x v : Nat}, x ∈ [5, 7, 8, 9, 11, 13, 14] → (∀ y ∈ [0, 1, 2, 3, 4, 6, 10], l₁ y = l y) →
      ∀ y ∈ [0, 1, 2, 3, 4, 6, 10], set l₁ x v y = l y := fun {l₁ x v} hx h y hy => by
    rw [set, ite_eq_right]
    · exact h y hy
    · rintro rfl; revert hx; revert hy; revert y; decide
  refine wp_ite (fun h => ?_) fun h => ?_ <;> simp only [Cnd.holds, Exp.eval, l11, show 2 ^ 2 = 4 from rfl] at h
  · refine wp_seq (wp_set (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧
      (r ≠ 0 → ru m (rr m a 2) 0 = a ∧ KOut B m G a p (rr m a 0) (rr m a 2) nm us m' G')) (fun j hj => ?_) ?_))
    · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_false, l0, l1, l2, l4, l6, l8, l11, show 2 ^ 2 = 4 from rfl]
      exact hk j hj m G a lv p _ sp nm us hI hcon hlv hq hp hcells h rfl hsp
    · rintro m₁ r ⟨G₁, S, hr⟩
      have K := S.grow
      refine ⟨G₁, S, ne (by decide) (ne (by decide) fun _ _ => rfl), fun h13 => ?_⟩
      obtain ⟨k1, k2⟩ := hr h13
      simp only [set, Nat.reduceEqDiff, ite_true, ite_false, l8, l9, l11, Exp.eval]
      refine ⟨(ru_grow K _ _).trans k1, Nat.lt_trans (r32 _ _) (by decide), (ite_eq_left h).symm, r32 _ _, .k h rfl ?_⟩
      intro w before mid e f h1 ⟨P1, P2, P3⟩ h3 h4
      rw [vec_step S hp] at h1; rw [rr_grow K] at P1 P2
      exact k2 w before mid e f h1 ⟨P1, P2, P3⟩ h3 ((Right.grow K).mp h4)
  · have ep : ((p + rr m a 0) % 2 ^ 64 + 2 ^ 64 - 1) % 2 ^ 64 = p + (rr m a 0 - 1) := by omega
    generalize hmaj : rd m .st (p + (rr m a 0 - 1)) = maj
    have is₀ : Is m maj := hmaj ▸ hcells _ (by omega)
    have e0 : (L .st (&2 ⊞ &6 ⊟ #1)).eval m l = maj := by simp only [Exp.eval, l2, l6, ep, hmaj]
    refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₁ l₁ => ∃ G₁ v, Step m G B m₁ G₁ sp ∧ l₁ = set l 7 v ∧
      Ok (B := B) m₁ G₁ (Of m₁ G₁ maj) v) ?_ ?_)))
    · rw [e0]
      have l4' : set l 7 maj 4 = sp := l4
      have e : ∀ m₁ G₁ r, Step m G B m₁ G₁ sp → Ok (B := B) m₁ G₁ (Of m₁ G₁ maj) r → ∃ G₁ v, Step m G B m₁ G₁ sp ∧ set (set l 7 maj) 7 r = set l 7 v ∧
        Ok (B := B) m₁ G₁ (Of m₁ G₁ maj) v := fun _ G₁ r S o => ⟨G₁, r, S, set_set, o⟩
      exact wp_ite (fun _ => wp_form hw' hI is₀ hsp (by simp only [List.map_cons, List.map_nil, Exp.eval, l4']; rfl) e) fun _ =>
        wp_form hw hI is₀ hsp (by simp only [List.map_cons, List.map_nil, Exp.eval, l4']; rfl) e
    rintro m₁ _ ⟨G₁, v, S₁, rfl, o₁⟩
    refine wp_seq (wp_mono (Q' := fun m₂ l₂ => ∃ G₂ v', Step m G B m₂ G₂ sp ∧ l₂ = set l 7 v' ∧
      (v' ≠ 0 → Ok (B := B) m₂ G₂ (Of m₂ G₂ maj) v')) ?_ ?_)
    · refine wp_when (fun _ => ?_) fun _ => ⟨G₁, v, S₁, rfl, fun _ => o₁⟩
      refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₁ G₁ B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r))
        (fun j hj => hc j hj m₁ G₁ v S₁.inv o₁.1) ?_
      rintro m₂ r ⟨G₂, S₂, o₂⟩
      exact ⟨G₂, r, S₁.trans (S₂ sp) (Nat.le_refl _), set_set, fun h => o₁.via S₁.inv (S₁.grow.is is₀) (S₂ sp).grow (o₂ h)⟩
    rintro m₂ l₂ ⟨G₂, v', S₂, rfl, o₂⟩
    clear o₁ S₁
    have I₂ := S₂.inv
    have K := S₂.grow
    have e4 : ∀ {l' : Loc}, l' 7 = v' → (rkindE &7).eval m₂ l' = kind m₂ v' := fun h => by
      simp only [rkindE, Exp.eval, h]; rfl
    have k7 : (set l 7 v') 7 = v' := rfl
    have emaj : rd m₂ .st (p + (rr m a 0 - 1)) = maj := by rw [S₂.st _ (by omega)]; exact hmaj
    have hx : rr m a 2 + rr m (rd m₂ .va v') 2 < 2 ^ 34 := by have := r32 a 2; have := r32 (rd m₂ .va v') 2; omega
    refine wp_seq (wp_set (wp_seq (wp_set ?_)))
    have x14 : (&8 ⊞ L .rr (rowE (L .va &7) ⊞ #2) : Exp).eval m₂ (set l 7 v') = rr m a 2 + rr m (rd m₂ .va v') 2 := by
      have y := row_eval (m := m₂) (e := L .va &7) (l := set l 7 v') (a := rd m₂ .va v') (i := 2) rfl (by decide)
      have z : (&8 : Exp).eval m₂ (set l 7 v') = rr m a 2 := l8
      rw [Exp.eval, y, z, rr_grow K]; have := r32 a 2; have := r32 (rd m₂ .va v') 2; omega
    rw [x14]
    generalize rr m a 2 + rr m (rd m₂ .va v') 2 = x at *
    rw [rule_eval (x := x) rfl hx (by decide)]
    refine wp_ite (fun ⟨h8, h1, h2, h3, h4⟩ => wp_seq (wp_set (wp_set ⟨G₂, S₂, ?_, fun _ => ?_⟩))) fun _ => ?_
    · exact ne (by decide) (ne (by decide) (ne (by decide) (ne (by decide) (ne (by decide) fun _ _ => rfl))))
    · have h8 : kind m₂ v' = 8 := h8
      have hv0 : v' ≠ 0 := by rintro rfl; have := I₂.zero; omega
      rw [Cnd.holds, rule_eval₀ (x := x) rfl hx] at h1
      rw [Cnd.holds, rule_eval (x := x) rfl hx (by decide)] at h2
      have h1 : ru m₂ x 0 = a := h1.trans l0
      have h3 : ru m₂ x 2 ≤ cnt m₂ v' := Nat.not_lt.mp h3
      have h4 : cnt m₂ v' = rr m₂ (rd m₂ .va v') 3 / 2 :=
        h4.trans (congrArg (· / 2) (row_eval (e := L .va &7) (a := rd m₂ .va v') (i := 3) rfl (by decide)))
      rw [show rd m₂ .va v' = ru m₂ x 1 from h2.symm] at h4
      refine ⟨h1, hx, rfl, (by decide : (0 : Nat) < 2 ^ 32), .ctor rfl h8 h2.symm h3 h4 ?_⟩
      rw [emaj]; exact o₂ hv0
    · have hx : rr m a 2 < 2 ^ 34 := Nat.lt_trans (r32 _ _) (by decide)
      generalize hl : set (set (set l 7 v') 14 x) 9 (ru m₂ x 2) = l'
      have g : ∀ y, y ∉ [7, 9, 14] → l' y = l y := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [← hl]; simp only [set, hy.1, hy.2.1, hy.2.2, ite_false]
      have g7 : l' 7 = v' := by rw [← hl]; rfl
      have g8 : l' 8 = rr m a 2 := (g 8 (by decide)).trans l8
      have keep : ∀ y ∈ [0, 1, 2, 3, 4, 6, 10], l' y = l y := fun y hy => g y (by revert hy; revert y; decide)
      refine wp_ite (fun ⟨h1, h2, h3⟩ => wp_set ⟨G₂, S₂, ?_, fun _ => ?_⟩)
        fun _ => wp_set ⟨G₂, S₂, ?_, fun h => absurd rfl h⟩
      · exact ne (by decide) keep
      · have t1 : rr m a 3 % 4 = 1 := by
          simpa only [Cnd.holds, Exp.eval, g 11 (by decide), l11, show 2 ^ 2 = 4 from rfl] using h1
        rw [Cnd.holds, rule_eval₀ (e := &8) (x := rr m a 2) g8 hx] at h3
        have h3 : ru m₂ (rr m a 2) 0 = a := h3.trans ((g 0 (by decide)).trans l0)
        have h2 : v' ≠ 0 := fun h => h2 (g7.trans h)
        rw [rule_eval (e := &8) (x := rr m a 2) g8 hx (by decide)]
        simp only [set, Nat.reduceEqDiff, ite_true, ite_false, g7, g8, g 11 (by decide), l11]
        refine ⟨h3, hx, (ite_eq_right (by omega)).symm, r32 _ _, .eta (rr_grow K _ _).symm t1 (rr_grow K _ _).symm ?_⟩
        rw [emaj]; exact o₂ h2
      · exact ne (by decide) keep

theorem iota_ok [Forms B] (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hw' : ∀ j < n, FormSpec B (prog Y) j .cheap (fun v sp => [v, 0, sp]) True)
    (hc : ∀ j < n, NatconSpec B (prog Y) j) (hk : ∀ j < n, KruleSpec B (prog Y) j)
    (hf : ∀ j < n, FireSpec B (prog Y) j) (ha : ∀ j < n, ApplySpec B (prog Y) j)
    (hi : ∀ j < n, InternSpec B (prog Y) j) (hY : prog Y .iota = iotaP) : StepSpec B (prog Y) n .iota := by
  intro m G a lv p c sp nm us hI hcon hlv hp hcells hsp
  unfold Runs; rw [hY]
  have no : ∀ {m' : Mem} {G' : Ghost} {l : Loc}, Step m G B m' G' sp → l 0 = 0 → ∃ G', Step m G B m' G' sp ∧
      (l 0 ≠ 0 → Ok (B := B) m' G' (Ap m' G' (Con B nm us) (vec m p c)) (l 0)) := fun S h => ⟨_, S, fun h' => absurd h h'⟩
  have r32 : ∀ x i, rr m x i < 2 ^ 32 := fun x i => rd_lt m .rr _
  have hca : rd m .ci a < 2 ^ 32 := rd_lt m .ci a
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  have e5 : (rowE &0).eval m (args [a, lv, p, c, sp]) = rd m .ci a * 4 := by
    simp only [rowE, Exp.eval, args, List.getD_cons_zero]; omega
  rw [e5]
  have e6 : (L .rr &5).eval m (set (args [a, lv, p, c, sp]) 5 (rd m .ci a * 4)) = rr m a 0 := rfl
  rw [e6]
  have er : ∀ {l : Loc} {i}, i < 4 → l 5 = rd m .ci a * 4 → (L .rr (&5 ⊞ #i)).eval m l = rr m a i := fun {l i} hi h => by
    simp only [Exp.eval, h, rr]; congr 1; omega
  refine wp_ite (fun _ => wp_set (no (.refl hI _) rfl)) fun h => ?_
  simp only [Cnd.holds, not_or] at h
  obtain ⟨h0, hq⟩ := h
  have h0 : rr m a 0 ≠ 0 := h0
  have hq : rr m a 0 ≤ c := Nat.not_lt.mp hq
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))))
  rw [er (by decide) rfl, er (by decide) rfl, er (by decide) rfl]
  refine wp_mono (wp_find hw hw' hc hk (a := a) (lv := lv) (p := p) (sp := sp) hI hcon hlv h0 (by omega)
    (fun j hj => hcells j (by omega)) hsp rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  rintro m₁ l₁ ⟨G₁, S, eq, hfound⟩
  have I₁ := S.inv
  have K := S.grow
  refine wp_ite (fun _ => wp_set (no S rfl)) fun h13 => ?_
  obtain ⟨x0, x34, x9, t32, F⟩ := hfound h13
  have rows := Forms.get I₁.tabs
  have hcon₁ := K.ghost.con hcon
  have hn := I₁.con _ _ _ _ hcon₁
  have h0₁ : rr m₁ a 0 = rr m a 0 := rr_grow K a 0
  have h1₁ : rr m₁ a 1 = rr m a 1 := rr_grow K a 1
  have R := rows.rules (l₁ 8) nm (by rw [x0]; exact hn) (by rw [x0, h0₁]; exact h0)
  have low := R.low
  have side := R.side
  rw [x0] at low side
  have hp₁ : p + c ≤ vsp m₁ := by rw [S.vsp]; exact hp
  have hc₁ := hcells.step S hp
  have e10 : l₁ 10 = rr m₁ a 1 := (eq 10 (by decide)).trans h1₁.symm
  have e6 : l₁ 6 = rr m₁ a 0 := (eq 6 (by decide)).trans h0₁.symm
  rw [← h0₁] at F h0 hq
  have hS : ∃ S, l₁ 11 % 4 = 1 → G₁.name (l₁ 11 / 4) = some S := by
    by_cases h : l₁ 11 % 4 = 1
    · cases F with
      | ctor ht | k ht => omega
      | eta ht _ hx =>
        obtain ⟨S, h2, -⟩ := rows.etas a nm hn h0 (ht ▸ h) (hx ▸ x0)
        exact ⟨S, fun _ => ht ▸ h2⟩
    · exact ⟨nm, fun h' => absurd h' h⟩
  obtain ⟨St, hS⟩ := hS
  have fin : ∀ {m₂ : Mem} {l₂ : Loc} {D : Mem → Ghost → List Nat → Prop},
      (∀ {m G gs}, D m G gs → if l₁ 11 % 4 = 1 then Projs St (l₁ 7) m G gs else
        gs = (List.range (l₁ 9)).map fun i => arg m₁ (l₁ 7) (cnt m₁ (l₁ 7) - l₁ 9 + i)) →
      (∃ G' gs, Step m₁ G₁ B m₂ G' sp ∧ gs.length = l₁ 9 ∧ D m₂ G' gs ∧ Ok (B := B) m₂ G' (Put m₁ G₁ Φ nm (l₁ 8) us m₂ G'
        (vec m₁ p (rr m₁ a 1)) gs (vec m₁ (p + rr m₁ a 0) (c - rr m₁ a 0))) (l₂ 0)) →
      ∃ G', Step m G B m₂ G' sp ∧ (l₂ 0 ≠ 0 → Ok (B := B) m₂ G' (Ap m₂ G' (Con B nm us) (vec m p c)) (l₂ 0)) := by
    rintro m₂ l₂ D hD ⟨G', gs, S₂, len, d, o⟩
    refine ⟨G', S.trans S₂ (Nat.le_refl _), fun _ => o.red fun w s hs hg => ?_⟩
    rw [← vec_step S hp] at hs
    exact iota_tree I₁ S₂.grow rows hn x0 hc₁ hq rfl rfl h0 hS F (len.trans x9) (by rw [len]; exact hD d) hs hg
  have eY : ∀ y ∈ [0, 1, 2, 3, 4], l₁ y = args [a, lv, p, c, sp] y := fun y hy =>
    (eq y (by revert hy; revert y; decide)).trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl)
  have key := fun (D : Mem → Ghost → List Nat → Prop) hD h => red_put (n := n) (Y := Y) (D := D) (fields := iotaP.fields) (l := l₁) hf ha hD I₁ hcon₁ hlv hp₁ hc₁ hsp x34 low hq side
    (eY 0 (by decide)) (eY 1 (by decide)) (eY 2 (by decide)) (eY 3 (by decide)) (eY 4 (by decide)) e6 rfl rfl e10 h
  have tg : ∀ {l₀ l₂ : Loc}, (∀ y, y ∉ [12, 17, 18, 22] → l₀ y = l₁ y) → Keeps l₀ l₂ → l₂ 11 = l₁ 11 := fun h1 h2 =>
    (h2 11 (by decide)).trans (h1 11 (by decide))
  by_cases ht : l₁ 11 % 4 = 1
  · refine wp_mono (key (Projs St (l₁ 7)) (fun _ K d => ⟨K.is d.1, fun i h => (d.2 i h).grow K⟩) ?_) fun m₂ l₂ h =>
      fin (fun d => by rw [ite_eq_left ht]; exact d) h
    intro l₀ e o12 h30 h31 k hk' m₂ G₂ l₂ U Kp Q hQ
    refine wp_ite (fun _ => ?_) fun h => absurd ?_ h
    · refine fields_eta (T := rr m₁ a 1 + l₁ 9 + (c - rr m₁ a 0)) (o := vsp m₁ + rr m₁ a 1) (nb := rr m₁ a 1) (nf := l₁ 9) (tag := l₁ 11) (v := l₁ 7) (S := St) hi I₁ ?_ (hS ht) t32 rfl h30 h31 (by omega) (e 7 (by decide)) (e 9 (by decide))
        ((e 10 (by decide)).trans e10) (e 11 (by decide)) o12 k hk' m₂ G₂ l₂ U Kp Q hQ
      cases F with
      | ctor h | k h => omega
      | eta _ _ _ o => exact o.1
    · simp only [Cnd.holds, Exp.eval, tg e Kp]; exact ht
  · refine wp_mono (key (fun _ _ gs => gs = (List.range (l₁ 9)).map fun i => arg m₁ (l₁ 7) (cnt m₁ (l₁ 7) - l₁ 9 + i))
      (fun _ _ d => d) ?_) fun m₂ l₂ h => fin (fun d => by rw [ite_eq_right ht]; exact d) h
    intro l₀ e o12 h30 h31 k hk' m₂ G₂ l₂ U Kp Q hQ
    refine wp_ite (fun h => absurd ?_ ht) fun _ => ?_
    · simp only [Cnd.holds, Exp.eval, tg e Kp] at h; exact h
    · have hv : Is m₁ (l₁ 7) ∧ l₁ 9 ≤ cnt m₁ (l₁ 7) := by
        cases F with
        | ctor h _ _ h' _ o => rw [x9, ite_eq_right (by omega)]; exact ⟨o.1, h'⟩
        | eta _ h => exact absurd h ht
        | k h h' => rw [x9, ite_eq_left h, h']; exact ⟨⟨by decide, I₁.blank.1⟩, Nat.zero_le _⟩
      exact fields_ctor (T := rr m₁ a 1 + l₁ 9 + (c - rr m₁ a 0)) (o := vsp m₁ + rr m₁ a 1) (nb := rr m₁ a 1) (nf := l₁ 9) (v := l₁ 7) I₁ hv.1 hv.2 rfl h31 (by omega) (e 7 (by decide)) (e 9 (by decide))
        ((e 10 (by decide)).trans e10) o12 k hk' m₂ G₂ l₂ U Kp Q hQ

end Soulgem.R
