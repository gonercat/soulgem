import Soulgem.Machine.IsoCheck

/-! The number is cut in two at every certificate node: a block shifts only its own bytes. -/

namespace Soulgem.X86

def Holds (c : Code) (off M m : Nat) : Prop := ∃ t, c.drop off = bytesOf M m ++ t ∧ off + m ≤ c.length

theorem Holds.cut {c off M m k} (h : Holds c off M m) (hk : k ≤ m) :
    Holds c off (M % 2 ^ (8 * k)) k ∧ Holds c (off + k) (M >>> (8 * k)) (m - k) := by
  obtain ⟨t, h, hl⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [bytesOf_add, List.append_assoc] at h
  refine ⟨⟨_, by rw [bytesOf_mod]; exact h, by omega⟩, t, ?_, by omega⟩
  rw [← List.drop_drop, h, List.drop_left' (length_bytesOf _ _), Nat.add_sub_cancel_left]

theorem Holds.decode {c off M m k f} (h : Holds c off M m) (hk : k ≤ m)
    (hd : Soulgem.X86.decode (bytesOf (M % 2 ^ (8 * k)) k) = some f) : Soulgem.X86.decode (c.drop off) = some f := by
  obtain ⟨t, h, -⟩ := (h.cut hk).1
  rw [h]; exact decode_append hd

def readAt (c : Code) (off : Nat) : Option Fetched := if off < c.length then decode (c.drop off) else none

def bytesK : Nat → Nat → Code
  | _, 0 => []
  | N, n + 1 => force (N % 256) fun b => force (N >>> 8) fun N => UInt8.ofNat b :: bytesK N n

theorem bytesK_eq (N n : Nat) : bytesK N n = bytesOf N n := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    simp only [bytesK, bytesOf, force_eq, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    exact Nat.mod_mod _ _

def decodeK (M m : Nat) : Option Fetched :=
  match window M m 8 with
  | some f => some f
  | none => window M m 15
where window (M m k : Nat) : Option Fetched := force (min k m) fun k => decode (bytesK (M % 2 ^ (8 * k)) k)

theorem Holds.decodeK {c off M m f} (h : Holds c off M m) (hd : Soulgem.X86.decodeK M m = some f) :
    Soulgem.X86.decode (c.drop off) = some f := by
  have w : ∀ {k f}, decodeK.window M m k = some f → Soulgem.X86.decode (c.drop off) = some f := by
    intro k f hk
    simp only [decodeK.window, force_eq, bytesK_eq] at hk
    exact h.decode (Nat.min_le_right ..) hk
  unfold Soulgem.X86.decodeK at hd
  split at hd
  · next f' hf => cases hd; exact w hf
  · exact w hd

def walk (T : Blocks) (entries : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, off, d => T.at off d
  | n + 1, M, m, off, d => force M fun M => force m fun m => force off fun off => force d fun d =>
    match decodeK M m with
    | some (.op c) => c.len.ble m && Nat.blt 0 m &&
        okDec (walk T entries n (M >>> (8 * c.len)) (m - c.len) (off + c.len)) (target T entries (off + c.len)) d c
    | _ => false

def walkAll (T : Blocks) (entries : List Nat) : Blocks → Nat → Nat → Nat → Bool
  | .none, _, _, _ => true
  | .block o d n, M, m, off => force (o - off) fun k =>
    k.ble m && off.ble o && walk T entries (n + 1) (M >>> (8 * k)) (m - k) o d
  | .node b l r, M, m, off => force M fun M => force m fun m => force off fun off => force (b - off) fun k =>
    k.ble m && off.ble b && walkAll T entries l (M % 2 ^ (8 * k)) k off && walkAll T entries r (M >>> (8 * k)) (m - k) b

theorem frameTo_mono {fall fall' : Nat → Bool} (h : ∀ d, fall d = true → fall' d = true) {x : Int}
    (hx : frameTo fall x = true) : frameTo fall' x = true := by
  simp only [frameTo, Bool.and_eq_true] at hx ⊢
  exact ⟨hx.1, h _ hx.2⟩

theorem okDec_mono {fall fall' : Nat → Bool} {goto d c} (h : ∀ d, fall d = true → fall' d = true)
    (hx : okDec fall goto d c = true) : okDec fall' goto d c = true := by
  obtain ⟨i, len, rel⟩ := c
  rcases i with ⟨⟨asz, w, op⟩ | _⟩ | ⟨asz, x⟩
  rotate_left
  · cases hx
  · simp only [okDec, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, h _ hx.2⟩
  · revert hx
    unfold okDec
    dsimp only
    split <;> intro hx <;> (try simp only [Bool.and_eq_true] at hx ⊢) <;>
      first
        | exact ⟨hx.1, frameTo_mono h hx.2⟩
        | exact ⟨h _ hx.1, hx.2⟩
        | exact ⟨hx.1, h _ hx.2⟩
        | exact frameTo_mono h hx
        | exact hx

theorem walk_runs {c : Code} {T entries} : ∀ {n M m off d}, Holds c off M m →
    walk T entries n M m off d = true → runs (readAt c) T entries n off d = true
  | 0, _, _, _, _, _, h => h
  | n + 1, M, m, off, d, hc, h => by
    simp only [walk, force_eq] at h
    simp only [runs, force_eq]
    split at h
    · next x hx =>
      simp only [Bool.and_eq_true] at h
      have h0 : 0 < m := Nat.le_of_ble_eq_true h.1.2
      have : readAt c off = some (.op x) := by
        rw [readAt, ite_eq_left (by obtain ⟨_, -, h⟩ := hc; omega)]
        exact hc.decodeK hx
      rw [this]
      exact okDec_mono (fun _ => walk_runs (hc.cut (Nat.le_of_ble_eq_true h.1.1)).2) h.2
    · cases h

theorem walk_all {c : Code} {T entries} : ∀ {U : Blocks} {M m off}, Holds c off M m →
    walkAll T entries U M m off = true → U.all (fun off d n => runs (readAt c) T entries (n + 1) off d) = true
  | .none, _, _, _, _, _ => rfl
  | .block o d n, M, m, off, hc, h => by
    simp only [walkAll, force_eq, Bool.and_eq_true] at h
    have := (hc.cut (Nat.le_of_ble_eq_true h.1.1)).2
    rw [Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h.1.2)] at this
    exact walk_runs this h.2
  | .node b l r, M, m, off, hc, h => by
    simp only [walkAll, force_eq, Bool.and_eq_true] at h
    have := hc.cut (Nat.le_of_ble_eq_true h.1.1.1)
    rw [Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h.1.1.2)] at this
    simp only [Blocks.all, Bool.and_eq_true]
    exact ⟨walk_all this.1 h.1.2, walk_all this.2 h.2⟩

theorem holds_bytes (N len : Nat) : Holds (bytesOf N len) 0 N len :=
  ⟨[], by simp, by simp [length_bytesOf]⟩

theorem walk_part (N len : Nat) (T : Blocks) (entries : List Nat) (U : Blocks) (off : Nat) (hl : off.ble len = true)
    (h : walkAll T entries U (N >>> (8 * off)) (len - off) off = true) :
    U.all (fun off d n => runs (readAt (bytesOf N len)) T entries (n + 1) off d) = true := by
  have := ((holds_bytes N len).cut (Nat.le_of_ble_eq_true hl)).2
  rw [Nat.zero_add] at this
  exact walk_all this h

theorem all_node {P : Nat → Nat → Nat → Bool} {b : Nat} {l r : Blocks} (hl : l.all P = true) (hr : r.all P = true) :
    (Blocks.node b l r).all P = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

theorem readAt_fetch {c : Code} {e : Elf} (hl : c.length ≤ 2 ^ 46) (off : Nat) (f : Fetched)
    (h : readAt c off = some f) : fetch c e (e.addr off) = some f := by
  unfold readAt at h
  split at h
  · next ho =>
    have : ((e.addr off).toBitVec - e.base).toNat = off := by
      simp only [Elf.addr, Int64.toBitVec_ofBitVec, BitVec.add_comm e.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    simp only [fetch, this, ho, ite_eq_left]
    exact h
  · cases h

end Soulgem.X86
