import Soulgem.Image.Steps

/-! A list of mappings, then the stack pointer. Afterwards every mapped byte is zero. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Mem Loc Col rd)

structure Area where
  at' : Nat
  len : Nat
  guard : Bool

structure Area.Ok (a : Area) : Prop where
  pos : 0 < a.len
  page : a.len % 4096 = 0
  high : a.at' + a.len ≤ 2 ^ 47

def Area.items (stop : Nat) (a : Area) : List Item :=
  [some (.big .rax 9), some (.big .rdi a.at'), some (.big .rsi a.len), some (.big .rdx (if a.guard then 0 else 3)),
   some (.big .r10 0x124022), some (.big .r8 0xffffffffffffffff), some (.big .r9 0)] ++ mapCall stop

def Area.Fresh (a : Area) (gs : List Range) (u : Cpu.Mem) : Prop :=
  if a.guard then ⟨.ofNat 64 a.at', a.len⟩ ∈ gs else ∀ j < a.len, u ((BitVec.ofNat 64 a.at').plus j) = some 0

variable {M : Im} {E : Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {i j : Nat} {m : Mem} {s : Cpu.State} {A : Cpu.Mem → Prop}

theorem area_ok (hM : M.Ok) {a : Area} (ha : a.Ok) (hc : M.Items i (a.items M.quit)) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (k : ∀ gs' s', (∀ g ∈ gs, g ∈ gs') → (torn ∈ gs' → torn ∈ gs) → (∀ b : Addr, (s.mem b).isSome → s'.mem b = s.mem b) → a.Fresh gs' s'.mem →
      (M.X E gs' rs out d).Sf (i + 10) s') : (M.X E gs rs out d).Sf i s := by
  obtain ⟨hc, hc'⟩ := Im.Items.app hc
  refine s_big (hc.to 0 rfl) fun _ => s_big (hc.to 1 rfl) fun _ => s_big (hc.to 2 rfl) fun _ => s_big (hc.to 3 rfl) fun _ =>
    s_big (hc.to 4 rfl) fun _ => s_big (hc.to 5 rfl) fun _ => s_big (hc.to 6 rfl) fun _ => ?_
  have h1 := ha.high
  refine map_ok (i := i + 7) (a := a.at') (w := a.len) (guard := a.guard) hM hc' quit ha.pos ha.page h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun s' free hd _ => ?_
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by omega)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by omega)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by split <;> decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  · simp only [V_put, reduceCtorEq, ↓reduceIte]; exact ofNat_nat (by decide)
  replace free : ∀ j < a.len, s.mem ((BitVec.ofNat 64 a.at').plus j) = none := free
  replace hd : s'.mem = (mapped gs s.mem a.at' a.len a.guard).2 := hd
  show (M.X E (mapped gs s.mem a.at' a.len a.guard).1 rs out d).Sf (i + 10) s'
  cases hg : a.guard with
  | true =>
    rw [hg] at hd
    refine k _ s' (fun g h => List.mem_cons_of_mem _ h) (fun h => (List.mem_cons.mp h).resolve_left fun h => absurd (congrArg Range.len h) (Nat.ne_of_lt ha.pos)) (fun b _ => by rw [hd]; rfl) ?_
    unfold Area.Fresh
    rw [ite_eq_left hg]
    exact List.mem_cons_self ..
  | false =>
    rw [hg] at hd
    refine k _ s' (fun g h => h) id (fun b hb => ?_) ?_
    · rw [hd]
      refine if_neg fun h => ?_
      rw [List.length_replicate] at h
      have := free _ h
      rw [plus_sub] at this
      rw [this] at hb; cases hb
    · unfold Area.Fresh
      rw [ite_eq_right (by rw [hg]; decide)]
      intro j hj
      rw [hd]
      show Cpu.fill _ _ _ _ = _
      unfold Cpu.fill
      rw [sub_plus _ (by omega), List.length_replicate, if_pos hj, List.getElem?_replicate, if_pos hj]

theorem Area.Fresh.keep {a : Area} {gs' : List Range} {u u' : Cpu.Mem} (h : a.Fresh gs u) (hg : ∀ g ∈ gs, g ∈ gs')
    (hu : ∀ b : Addr, (u b).isSome → u' b = u b) : a.Fresh gs' u' := by
  unfold Area.Fresh at h ⊢
  split at h
  · next e => rw [ite_eq_left e]; exact hg _ h
  · next e => rw [ite_eq_right e]; exact fun j hj => by rw [hu _ (by rw [h j hj]; rfl)]; exact h j hj

theorem areas_ok (hM : M.Ok) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) : ∀ (l : List Area) {i : Nat} {gs : List Range} {s : Cpu.State},
    (∀ a ∈ l, a.Ok) → M.Items i (l.flatMap (Area.items M.quit)) →
    (∀ gs' s', (∀ g ∈ gs, g ∈ gs') → (torn ∈ gs' → torn ∈ gs) → (∀ b : Addr, (s.mem b).isSome → s'.mem b = s.mem b) → (∀ a ∈ l, a.Fresh gs' s'.mem) →
      (M.X E gs' rs out d).Sf (i + 10 * l.length) s') → (M.X E gs rs out d).Sf i s
  | [], i, gs, s, _, _, k => k gs s (fun _ h => h) id (fun _ _ => rfl) nofun
  | a :: l, i, gs, s, h, hc, k => by
    rw [List.flatMap_cons] at hc
    obtain ⟨c1, c2⟩ := Im.Items.app hc
    refine area_ok hM (h a (List.mem_cons_self ..)) c1 quit fun gs1 s1 g1 t1 u1 f1 => ?_
    refine areas_ok hM quit l (fun b hb => h b (List.mem_cons_of_mem _ hb)) c2 fun gs2 s2 g2 t2 u2 f2 => ?_
    have := k gs2 s2 (fun g hg => g2 g (g1 g hg)) (fun h => t1 (t2 h)) (fun b hb => by rw [u2 b (by rw [u1 b hb]; exact hb), u1 b hb])
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact f1.keep g2 u2
        · exact f2 b hb)
    rwa [show i + 10 * (a :: l).length = i + 10 + 10 * l.length by rw [List.length_cons]; omega] at this

def empty : Mem := fun _ _ => 0

theorem holds_empty {L : Lay} (hL : L.Ok) {u : Cpu.Mem} (h : ∀ j < L.hi - L.lo, u ((BitVec.ofNat 64 L.lo).plus j) = some 0) : Holds L empty u := by
  intro c i hi
  have hb := hL.bound c i hi
  have e : empty c i % c.size = 0 := Nat.zero_mod _
  rw [e]
  refine ⟨Nat.pow_pos (by decide), fun k hk => ?_⟩
  rw [show byteOf 0 k = 0 by simp [byteOf]]
  have := h (L.pl c i - L.lo + k) (by omega)
  rwa [show (BitVec.ofNat 64 L.lo).plus (L.pl c i - L.lo + k) = (BitVec.ofNat 64 (L.pl c i)).plus k by
    simp only [BitVec.plus, ← BitVec.ofNat_add]; congr 1; omega] at this

def Im.areas (M : Im) (low lowLen stackLen : Nat) (more : List Area) : List Area :=
  [⟨low, lowLen, false⟩, ⟨M.K.bot - guardLen, guardLen, true⟩, ⟨M.K.bot, stackLen, false⟩, ⟨M.L.lo, M.L.hi - M.L.lo, false⟩] ++ more

theorem boot_ok (hM : M.Ok) (hA : M.Clear A) (hg : torn ∉ gs) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) {low lowLen stackLen : Nat} {more : List Area}
    (ok : ∀ a ∈ M.areas low lowLen stackLen more, a.Ok) (hs : M.K.top + 8 ≤ M.K.bot + stackLen) (ht : low ≤ M.L.tick ∧ M.L.tick + 8 ≤ low + lowLen)
    (hc : M.Items i ((M.areas low lowLen stackLen more).flatMap (Area.items M.quit) ++ [some (.big .rsp M.sp)]))
    (hf : ∀ gs' u, (∀ a ∈ M.areas low lowLen stackLen more, a.Fresh gs' u) → A u)
    (k : ∀ gs' s', M.Guards gs' → Stand M A empty s' → (M.X E gs' rs out d).Sf (i + 10 * (4 + more.length) + 1) s') : (M.X E gs rs out d).Sf i s := by
  obtain ⟨c1, c2⟩ := Im.Items.app hc
  have hlen : (M.areas low lowLen stackLen more).length = 4 + more.length := by simp [Im.areas]; omega
  have hfl : ((M.areas low lowLen stackLen more).flatMap (Area.items M.quit)).length = 10 * (4 + more.length) := by
    rw [← hlen, List.length_flatMap]
    generalize M.areas low lowLen stackLen more = l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; show 10 + _ = _; omega
  refine areas_ok hM quit _ ok c1 fun gs' s' _ t _ fr => ?_
  rw [hfl] at c2
  rw [hlen]
  have h1 := hM.room; have h2 := hM.high; have h3 := hM.K.low
  have h4 := hM.L.bound .nd 0 (by decide)
  refine s_big (c2.to 0 rfl) fun st => ?_
  refine k gs' _ ?_ ⟨?_, ?_, fun a x y => ?_, hf gs' _ fr⟩
  · exact ⟨fr ⟨M.K.bot - guardLen, guardLen, true⟩ (by simp [Im.areas]), fun h => hg (t h)⟩
  · rw [V_put, ite_eq_left rfl]; exact ofNat_nat (by show M.K.top + 8 < _; omega)
  · exact holds_empty hM.L (fr ⟨M.L.lo, M.L.hi - M.L.lo, false⟩ (by simp [Im.areas]))
  · have at' {b l : Nat} (h : ⟨b, l, false⟩ ∈ M.areas low lowLen stackLen more) (h1 : b ≤ a.toNat) (h2 : a.toNat < b + l) : (s'.mem a).isSome := by
      have h := fr _ h (a.toNat - b) (show _ < l by omega)
      rw [show (BitVec.ofNat 64 b).plus (a.toNat - b) = a by
        apply BitVec.eq_of_toNat_eq
        have hn : (BitVec.ofNat 64 b).toNat = b := num (by have := a.isLt; omega)
        rw [toNat_plus (by have := a.isLt; omega), hn]; omega] at h
      rw [h]; rfl
    exact x.elim (fun x => at' (b := M.K.bot) (l := stackLen) (by simp [Im.areas]) x (by omega)) fun x => at' (b := low) (l := lowLen) (by simp [Im.areas]) (by omega) (by omega)

end Soulgem.C
