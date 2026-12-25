import Soulgem.Image.Work

/-! After the last run: lay out the report, write its text and print it. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)

def shown (m : Mem) (k : Nat) : Bytes := (List.range k).map fun i => .ofNat (rd m .ou i)

def LIMIT : Nat := 2 ^ 31 - 1

structure EndAt where
  b : Nat
  layout : Nat
  no : Nat
  q : Nat
  report : FnI

def EndAt.items (F : EndAt) (stop sp text : Nat) : List Item :=
  [some (.call F.layout), some (.big .rsp sp), some (.call F.report.entry), some (.cmp .W64 (.r .rax) (.i 0)), some (.jcc .e stop), some (.cmp .W64 (.r .rax) (.i LIMIT)),
   some (.jcc .ae stop), some (.mov .W64 .rdx (.r .rax)), some (.big .rsi text)]

structure Im.Ends (M : Im) (F : EndAt) (ops : List Fn) (T : Region) : Prop where
  items : M.Items F.b (F.items M.quit M.sp (M.L.pl .ou 0))
  print : Crew.Printer M.img M.e (M.pc (F.b + 9))
  next : M.pc (F.b + 9) + 46 = M.pc F.q
  exit : M.Items F.q (exitAt F.q 0)
  none : M.Items F.no [some (.big .rsp M.sp), some (.jmp M.quit)]
  report : M.Conv .report 0 F.report
  layout : M.Search ops F.layout F.no (M.pc (F.b + 1)) T

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv}
variable {n i j : Nat} {m : Mem} {s : MachineData} {A : DataMem → Prop}

theorem shown_holds (hM : M.Ok) (h1 : M.L.step .ou = 1) {u : DataMem} (h : Holds M.L m u) {k : Nat} (hk : k ≤ 2 ^ 32) :
    Crew.Holds u (.ofNat 64 (M.L.pl .ou 0)) (shown m k) := fun i hi => by
  have hi : i < k := by simpa [shown] using hi
  have hh := h.rd (c := .ou) (i := i) (by omega)
  have e : M.L.pl .ou i = M.L.pl .ou 0 + i := by simp only [Lay.pl, h1]; omega
  rw [e, show BitVec.ofNat 64 (M.L.pl .ou 0 + i) = (BitVec.ofNat 64 (M.L.pl .ou 0)).plus i from BitVec.ofNat_add ..] at hh
  have hb : (UInt8.ofNat (rd m .ou i)).toNat = rd m .ou i := by rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (R.rd_lt m .ou _)
  have := has_byte.mp (hb ▸ hh)
  rw [this]
  simp [shown, hi]

theorem end_ok (hM : M.Ok) (h1 : M.L.step .ou = 1) (hA : M.Clear A) (hg : M.Guards gs) {F : EndAt} {ops : List Fn} {T : Region} (hF : M.Ends F ops T)
    (hs : Stand M (M.With A 0) m s) (ends : ∀ x, x ≠ .code 0 → E.run ⟨rs, [], x⟩)
    (fin : ∀ m₁ m₂ l, Reach M.D.P ops m m₁ → Ev M.D.P (M.D.P .report) m₁ (R.args []) (.go m₂ l) →
      (∀ k x, x = .killed ∨ x = .code 3 → E.run ⟨rs, (shown m₂ (l 0)).take k, x⟩) ∧ E.run ⟨rs, shown m₂ (l 0), .code 0⟩) :
    (M.X E gs rs [] (ends _ nofun)).Sf n F.b s := by
  have quit : ∀ x, x = .killed ∨ x = .code 2 → E.run ⟨rs, [], x⟩ := fun x h => ends x (by rcases h with rfl | rfl <;> nofun)
  have hc := hF.items
  refine search_ok hM (hA.with hM 0) hg hs (fun k it hk => ?_) hF.layout (fun _ s₂ _ _ => (s_jmp (hF.none.to 1 rfl) (quit_ok quit hM.quit n s₂)).mono (Nat.le_succ n)) (fun _ _ _ h => halt_ok hM quit h) fun m₂ s₂ e₂ hs₂ => ?_
  · match k, hk with
    | 0, hk => exact hc 0 it hk
    | 1, hk => exact hc 1 it hk
    | k + 2, hk => simp at hk
  refine conv_ok hM hA hg hs₂ hF.report (hc.to 2 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) quit fun m₃ l₃ s₃ e₃ hs₃ x₃ _ => ?_
  obtain ⟨f1, f2⟩ := fin m₂ m₃ l₃ e₂ e₃
  generalize hw : l₃ 0 = w at f1 f2 x₃
  have hlim : LIMIT = 2 ^ 31 - 1 := rfl
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  refine s_jcc (hc.to 4 rfl) (fun _ => quit_ok quit hM.quit _ _) fun hj => ?_
  have hj : st.zf = false := hj
  rw [hz, x₃] at hj
  have w0 : w ≠ 0 := by simpa using hj
  refine s_cmp (.inr rfl) (hc.to 5 rfl) (reg_val _ .rax) nofun (b := .i LIMIT) (v := LIMIT) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st' _ hcf => ?_
  refine s_jcc (hc.to 6 rfl) (fun _ => quit_ok quit hM.quit _ _) fun hj' => ?_
  have hj' : (!st'.cf) = false := hj'
  rw [hcf] at hj'
  have w1 : w < LIMIT := by
    have : V s₃ .rax < LIMIT := by simpa [V] using hj'
    rwa [x₃] at this
  refine s_mov (.inr rfl) (hc.to 7 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_big (hc.to 8 rfl) fun _ => ?_
  have hlen : (shown m₃ w).length = w := by simp [shown]
  have hne : shown m₃ w ≠ [] := fun h => w0 (by rw [← hlen, h]; rfl)
  have ht := shown_holds hM h1 hs₃.mem (k := w) (by omega)
  refine Crew.print (R := E) (r0 := s₃.regs) hF.print (before := []) (all := shown m₃ w) (by rw [hlen, List.length_nil]; omega) (fun k x hx => f1 k x hx)
    (fun n r z f _ => ?_) _ n _ _ _ [] (shown m₃ w) rfl rfl hne ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rw [hF.next]
    have hk := f1 w .killed (.inl rfl)
    rw [List.take_of_length_le (Nat.le_of_eq hlen)] at hk
    show (M.X E gs rs (shown m₃ w) hk).Sf n F.q ⟨r, z, f, _⟩
    exact exit_ok (d := hk) hF.exit (by decide) (fun _ => hg.whole) f2 n _
  · rw [hlen]; show BitVec.ofNat 64 (V s₃ .rax) = _; rw [x₃]
  · exact ht

end Soulgem.C
