import Soulgem.Machine.Iso
import Soulgem.Machine.Local

set_option autoImplicit true

namespace Soulgem.X86

theorem wp_mono {e : Elf} {g : List Range} {Q Q' : Outcome → Prop} {E : Effects} (h : ∀ o, Q o → Q' o)
    (hw : wp e g Q E) : wp e g Q' E :=
  wp_iff.mpr fun o ho => h o (wp_iff.mp hw o ho)

section
variable {img : Bytes} {e : Elf} {K : Stack} {G : Region} {J : Proc → Prop} {R : Ends}

/-- Runs from the operations' entries cover all runs of the unproved code. -/
theorem isolated_safe (hK : K.Ok) (hJ : Stable K J) (hR : ∀ p, J p → R.run p.killed)
    (hV : ∀ a d, G.V a d → ∃ c fall goto, Checked img e G a d c fall goto)
    (ops : ∀ n, (∀ p, Out K G J p → Safe img e (fun _ => True) R n p) →
      ∀ p, G.E p.pc → Inv K G J p 0 → Safe img e (fun _ => True) R (n + 1) p)
    (stop : ∀ n p, p.pc = G.stop → J p → Safe img e (fun _ => True) R n p) :
    ∀ n p, Out K G J p → Safe img e (fun _ => True) R n p := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro p hp
    cases hp with
    | stop h j => exact stop _ _ h j
    | «at» d ha h =>
      rcases ha with hv | ⟨he, rfl⟩
      · obtain ⟨c, fall, goto, hc⟩ := hV _ _ hv
        have := isolated_instr hK hJ hc h
        have hk := hR _ h.held
        obtain ⟨data, pc, gs, rs, out⟩ := p
        refine Safe.op hc.code trivial hk (wp_mono (fun o ho => ?_) this)
        cases o with
        | next s => exact ih _ ho
        | fault => exact hk
        | wild => exact ho
      · exact ops n ih p he h
end

/-- `off`: `n + 1` instructions in a row, the first at frame depth `d`. -/
inductive Blocks
  | none
  | block (off d n : Nat)
  | node (mid : Nat) (l r : Blocks)

def Blocks.find : Blocks → Nat → Option (Nat × Nat)
  | .none, _ => .none
  | .block o d n, x => if x = o then some (d, n) else .none
  | .node m l r, x => if x < m then l.find x else r.find x

def Blocks.at (T : Blocks) (x d : Nat) : Bool :=
  match T.find x with
  | some (d', _) => d.beq d'
  | .none => false

def Blocks.all (P : Nat → Nat → Nat → Bool) : Blocks → Bool
  | .none => true
  | .block o d n => P o d n
  | .node _ l r => l.all P && r.all P

def target (T : Blocks) (entries : List Nat) (next : Nat) (k : Int64) (d : Nat) : Bool :=
  let t := (next : Int) + k.toInt
  decide (0 ≤ t) && (T.at t.toNat d || (d.beq 0 && entries.any t.toNat.beq))

def runs (F : Nat → Option Fetched) (T : Blocks) (entries : List Nat) : Nat → Nat → Nat → Bool
  | 0, off, d => T.at off d
  | n + 1, off, d => force off fun off => force d fun d =>
    match F off with
    | some (.op c) => okDec (runs F T entries n (off + c.len)) (target T entries (off + c.len)) d c
    | _ => false

def isolated (F : Nat → Option Fetched) (T : Blocks) (entries : List Nat) : Bool :=
  T.all fun off d n => runs F T entries (n + 1) off d

theorem Blocks.all_find {P T} (h : Blocks.all P T = true) {x d n} (hf : T.find x = some (d, n)) : P x d n = true := by
  induction T with
  | none => cases hf
  | block o d' n' =>
    simp only [find] at hf
    split at hf
    · next hx => cases hf; subst hx; exact h
    · cases hf
  | node m l r il ir =>
    simp only [all, Bool.and_eq_true] at h
    simp only [find] at hf
    split at hf
    · exact il h.1 hf
    · exact ir h.2 hf

def Elf.addr (e : Elf) (off : Nat) : Int64 := .ofBitVec (e.base + BitVec.ofNat 64 off)

def region (e : Elf) (F : Nat → Option Fetched) (T : Blocks) (entries : List Nat) (stop : Int64) : Region where
  V a d := ∃ off n, a = e.addr off ∧ runs F T entries (n + 1) off d = true
  E a := ∃ off ∈ entries, a = e.addr off
  stop := stop

theorem addr_add (e : Elf) (off : Nat) (k : Int64) (h : 0 ≤ (off : Int) + k.toInt) :
    e.addr off + k = e.addr ((off : Int) + k.toInt).toNat := by
  apply Int64.toBitVec_inj.mp
  simp only [Elf.addr, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hz : k.toBitVec.toInt = k.toInt := rfl
  have := BitVec.toInt_eq_toNat_cond k.toBitVec
  have := k.toBitVec.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split at * <;> omega

theorem addr_len (e : Elf) (off n : Nat) : e.addr off + .ofNat n = e.addr (off + n) := by
  apply Int64.toBitVec_inj.mp
  simp only [Elf.addr, Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat', BitVec.add_assoc, BitVec.ofNat_add]

theorem isolated_checked {img : Bytes} {e : Elf} {F T entries stop}
    (hF : ∀ off c, F off = some c → fetch img e (e.addr off) = some c) (h : isolated F T entries = true) (a d)
    (hv : (region e F T entries stop).V a d) :
    ∃ c fall goto, Checked img e (region e F T entries stop) a d c fall goto := by
  obtain ⟨off, n, rfl, hr⟩ := hv
  have start : ∀ {x d}, T.at x d = true → ∃ n, runs F T entries (n + 1) x d = true := by
    intro x d hx
    unfold Blocks.at at hx
    split at hx
    · next d' n hf => obtain rfl := Nat.eq_of_beq_eq_true hx; exact ⟨n, Blocks.all_find h hf⟩
    · cases hx
  simp only [runs, force_eq] at hr
  split at hr
  · next c hc =>
    refine ⟨c, _, _, hF _ _ hc, hr, fun d' hd => ?_, fun k d' hd => ?_⟩
    · rw [addr_len]
      cases n with
      | zero => obtain ⟨n, hn⟩ := start hd; exact ⟨_, n, rfl, hn⟩
      | succ n => exact ⟨_, n, rfl, hd⟩
    · simp only [target, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
      rw [addr_len, addr_add _ _ _ hd.1]
      rcases hd.2 with hd | hd
      · obtain ⟨n, hn⟩ := start hd; exact .inl ⟨_, n, rfl, hn⟩
      · obtain ⟨x, hx, he⟩ := List.any_eq_true.mp hd.2
        exact .inr ⟨⟨x, hx, by rw [Nat.eq_of_beq_eq_true he]⟩, Nat.eq_of_beq_eq_true hd.1⟩
  · cases hr

end Soulgem.X86
