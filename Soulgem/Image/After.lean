import Soulgem.Image.Work

/-! After the last run: write the report and print it. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)

def shown (m : Mem) (k : Nat) : Bytes := (List.range k).map fun i => .ofNat (rd m .ou i)

def LIMIT : Nat := 2 ^ 31 - 1

structure EndAt where
  b : Nat
  q : Nat
  report : FnI

def EndAt.items (F : EndAt) (stop text : Nat) : List Item :=
  [some (.call F.report.entry), some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e stop), some (.cmp 64 (.r .rax) (.i LIMIT)),
   some (.jcc .ae stop), some (.mov 64 .rdx (.r .rax)), some (.big .rsi text)]

/-- `write(1, rsi, rdx)` until all is written; 3 if that fails. -/
def printItems : List Item :=
  [some (.mov 32 .rax (.i 1)), some (.mov 32 .rdi (.i 1)), none, some (.cmp 64 (.r .rax) (.r .rdx)), some (.jcc .a 11), some (.test .rax (.r .rax)),
   some (.jcc .e 11), some (.bin .add .rsi (.r .rax)), some (.bin .sub .rdx (.r .rax)), some (.jcc .ne 0), some (.jmp 15),
   some (.mov 32 .rdi (.i 3)), some (.mov 32 .rax (.i 231)), none]

/-- Where the instructions of `printItems` start, from `o` on; behind them stands `ud2`. -/
def printOff (o i : Nat) : Nat := o + [0, 5, 10, 12, 15, 17, 20, 22, 25, 28, 30, 32, 37, 42, 44].getD i 46

abbrev Im.printer (M : Im) (o : Nat) : Im := { M with off := printOff o }

structure Im.Prints (M : Im) (o : Nat) : Prop where
  items : (M.printer o).Items 0 printItems
  trap : Cpu.fetch M.img M.e (M.e.addr (o + 44)) = some (.op .ud2 2)

structure Im.Ends (M : Im) (F : EndAt) : Prop where
  items : M.Items F.b (F.items M.quit (M.L.pl .ou 0))
  print : M.Prints (M.off (F.b + 7))
  next : M.off (F.b + 7) + 46 = M.off F.q
  exit : M.Items F.q (exitAt F.q 0)
  report : M.Conv .report 0 F.report

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv}
variable {n i j : Nat} {m : Mem} {s : Cpu.State} {A : Cpu.Mem → Prop}

theorem shown_holds (hM : M.Ok) (h1 : M.L.step .ou = 1) {u : Cpu.Mem} (h : Holds M.L m u) {k : Nat} (hk : k ≤ 2 ^ 32) :
    Cpu.Has u (.ofNat 64 (M.L.pl .ou 0)) (shown m k) := fun i hi => by
  have hi : i < k := by simpa [shown] using hi
  have hh := h.rd (c := .ou) (i := i) (by omega)
  have e : M.L.pl .ou i = M.L.pl .ou 0 + i := by simp only [Lay.pl, h1]; omega
  rw [e, show BitVec.ofNat 64 (M.L.pl .ou 0 + i) = (BitVec.ofNat 64 (M.L.pl .ou 0)).plus i from BitVec.ofNat_add ..] at hh
  have hb : (UInt8.ofNat (rd m .ou i)).toNat = rd m .ou i := by rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (R.rd_lt m .ou _)
  have := has_byte.mp (hb ▸ hh)
  rw [this]
  simp [shown, hi]

theorem get_flags {r : Gpr} {st : Cpu.Flags} : Cpu.State.get { s with flags := st } r = s.get r := rfl

theorem broken_ok {o : Nat} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩} (h : M.Prints o) (hR : ∀ x, x = .killed ∨ x = .code 3 → E.run ⟨rs, out, x⟩) : ((M.printer o).X E gs rs out d).Sf n 11 s := by
  have hc := h.items
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1) ?_ (by omega)
  refine s_mov (.inl rfl) (hc.to 11 rfl) (v := 3) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 12 rfl) (v := 231) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine Safe.exit (hc 13 none rfl).1 d rfl (hR _ (.inr rfl)) (fun h => absurd (show 3 % 256 = 0 from h) (by decide)) fun v _ _ ha => ?_
  obtain ⟨_, rfl, -⟩ := res_ok (hc.call 13 rfl) ha
  exact Safe.op h.trap d fun W _ t ht => nomatch (show none = some _ from ht)

theorem print_ok {o : Nat} (h : M.Prints o) {all : Bytes} (hall : all.length < 2 ^ 63) (hR : ∀ k x, x = .killed ∨ x = .code 3 → E.run ⟨rs, all.take k, x⟩)
    (next : ∀ n s d, ((M.printer o).X E gs rs all d).Sf n 15 s) :
    ∀ (l n : Nat) (s : Cpu.State) (out rest : Bytes) (d : E.run ⟨rs, out, .killed⟩), rest.length = l → out ++ rest = all → rest ≠ [] →
      V s .rdx = rest.length → Cpu.Has s.mem (s.get .rsi) rest → ((M.printer o).X E gs rs out d).Sf n 0 s := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro n s out rest d hl ho hne hd hm
  have hc := h.items
  have dR : ∀ {out rest : Bytes}, out ++ rest = all → ∀ x, x = .killed ∨ x = .code 3 → E.run ⟨rs, out, x⟩ := fun {out _} e x hx => by
    have := hR out.length x hx
    rwa [← e, List.take_left] at this
  have hlen : rest.length < 2 ^ 63 := by rw [← ho, List.length_append] at hall; omega
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1) ?_ (by omega)
  refine s_mov (.inl rfl) (hc.to 0 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 1 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  have hd' : (s.get .rdx).toNat = rest.length := hd
  have h0 := hR 0 _ (.inl rfl)
  have h1 := hR all.length _ (.inl rfl)
  rw [List.take_length] at h1
  have ha : all ≠ [] := by rw [← ho]; simp [hne]
  refine Safe.print (hc 2 none rfl).1 d rfl rfl (Nat.lt_of_lt_of_eq (List.length_pos_iff.mpr hne) hd'.symm) (fun i hi => by
    have hi : i < rest.length := hd' ▸ hi
    exact (congrArg Option.isSome (hm i hi)).trans (by rw [List.getElem?_eq_getElem hi]; rfl)) (fun h => ha (h _ _ h0 h1).2.symm) ⟨_, h1, ha⟩ (fun bs _ hb hh h' => ?_) fun a _ ha h' => ?_ <;>
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok (hc.call 2 rfl) h'
  · have hb : bs.length ≤ rest.length := hd' ▸ hb
    have e4 : V s' .rdx = rest.length := (b3 .rdx nofun nofun nofun).trans hd
    have e5 : s'.get .rsi = s.get .rsi := BitVec.eq_of_toNat_eq (b3 .rsi nofun nofun nofun)
    obtain ⟨k, hk, rfl⟩ : ∃ k ≤ rest.length, bs = rest.take k := ⟨_, hb, List.ext_getElem? fun i => by
      rw [List.getElem?_take]
      split
      · next hi => exact (hh i hi).symm.trans (hm i (by omega))
      · next hi => exact List.getElem?_eq_none (Nat.le_of_not_lt hi)⟩
    have b2 : V s' .rax = k := b2.trans (by rw [List.length_take, Nat.min_eq_left hk]; exact num (by omega))
    have ho' : (out ++ rest.take k) ++ rest.drop k = all := by rw [List.append_assoc, List.take_append_drop, ho]
    refine (?_ : ((M.printer o).X E gs rs (out ++ rest.take k) (dR ho' _ (.inl rfl))).Sf n 3 s')
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rax) nofun (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st _ _ => ?_
    refine s_jcc (hc.to 4 rfl) (fun _ => broken_ok h (dR ho')) fun _ => ?_
    refine s_test (hc.to 5 rfl) (reg_val _ .rax) fun st hz => ?_
    refine s_jcc (hc.to 6 rfl) (fun _ => broken_ok h (dR ho')) fun hj => ?_
    have k0 : k ≠ 0 := by
      rintro rfl
      replace hj : decide (s'.get .rax &&& .ofNat 64 (V s' .rax) = 0) = false := hz ▸ hj
      rw [b2] at hj; simp at hj
    refine s_bin (hc.to 7 rfl) (reg_val _ .rax) fun _ => ?_
    refine s_sub (hc.to 8 rfl) fun st hz => ?_
    simp only [get_put, get_flags, reduceCtorEq, if_false] at hz
    refine s_jcc (hc.to 9 rfl) (fun hj => ?_) fun hj => ?_
    · have hj : (!st.zf) = true := hj
      have hne : k ≠ rest.length := fun e => by
        rw [hz, decide_eq_true (BitVec.eq_of_toNat_eq (e4.trans (e.symm.trans b2.symm)))] at hj; cases hj
      refine ih (rest.drop k).length (by rw [List.length_drop]; omega) _ _ _ (rest.drop k) _ rfl ho' (by simp only [ne_eq, List.drop_eq_nil_iff]; omega) ?_ fun i hi => ?_
      · rw [V_put, if_pos rfl]
        simp only [get_put, get_flags, reduceCtorEq, if_false]
        have : (s'.get .rdx).toNat = _ := e4
        have : (s'.get .rax).toNat = _ := b2
        rw [BitVec.toNat_sub, List.length_drop]; omega
      · rw [List.length_drop] at hi
        rw [List.getElem?_drop, ← hm (k + i) (by omega), ← plus_plus]
        simp only [get_put, get_flags, V_flags, reduceCtorEq, if_false, if_true, Bin.f, e5, b2]
        exact congrFun b1 _
    · have hj : (!st.zf) = false := hj
      have e : k = rest.length := by
        rw [hz, Bool.not_eq_false', decide_eq_true_eq] at hj
        exact b2.symm.trans ((congrArg BitVec.toNat hj).symm.trans e4)
      refine s_jmp (hc.to 10 rfl) ?_
      have := next n
      rw [show all = out ++ rest.take k by rw [e, List.take_length, ho]] at this
      exact this _ _
  · refine (?_ : ((M.printer o).X E (torn :: gs) rs out d).Sf n 3 s')
    refine Ctx.Sf.mono (n := n + 1 + 1) ?_ (by omega)
    refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rax) nofun (reg_val _ .rdx) (BitVec.isLt _) (BitVec.isLt _) fun st hz hcf => ?_
    refine s_jcc (hc.to 4 rfl) (fun _ => broken_ok h (dR ho)) fun hj => ?_
    have hj : (!(st.cf || st.zf)) = false := hj
    have ha : 2 ^ 64 - 4095 ≤ a.toNat := ha
    rw [hz, hcf, b2, (b3 .rdx nofun nofun nofun).trans hd] at hj
    simp at hj
    omega

theorem end_ok (hM : M.Ok) (h1 : M.L.step .ou = 1) (hA : M.Clear A) (hg : M.Guards gs) {F : EndAt} (hF : M.Ends F)
    (hs : Stand M (M.With A 0) m s) (ends : ∀ x, x ≠ .code 0 → E.run ⟨rs, [], x⟩)
    (fin : ∀ m₂ l, Ev M.D.P (M.D.P .report) m (R.args []) (.go m₂ l) →
      (∀ k x, x = .killed ∨ x = .code 3 → E.run ⟨rs, (shown m₂ (l 0)).take k, x⟩) ∧ E.run ⟨rs, shown m₂ (l 0), .code 0⟩) :
    (M.X E gs rs [] (ends _ nofun)).Sf n F.b s := by
  have quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, [], x⟩ := ends
  have hc := hF.items
  refine conv_ok hM hA hg hs hF.report (hc.to 0 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) quit fun m₃ l₃ s₃ e₃ hs₃ x₃ _ => ?_
  obtain ⟨f1, f2⟩ := fin m₃ l₃ e₃
  generalize hw : l₃ 0 = w at f1 f2 x₃
  have hlim : LIMIT = 2 ^ 31 - 1 := rfl
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine s_cmp (.inr rfl) (hc.to 1 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  refine s_jcc (hc.to 2 rfl) (fun _ => quit_ok quit hM.quit _ _) fun hj => ?_
  have hj : st.zf = false := hj
  rw [hz, x₃] at hj
  have w0 : w ≠ 0 := by simpa using hj
  refine s_cmp (.inr rfl) (hc.to 3 rfl) (reg_val _ .rax) nofun (b := .i LIMIT) (v := LIMIT) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st' _ hcf => ?_
  refine s_jcc (hc.to 4 rfl) (fun _ => quit_ok quit hM.quit _ _) fun hj' => ?_
  have hj' : (!st'.cf) = false := hj'
  rw [hcf] at hj'
  have w1 : w < LIMIT := by
    have : V s₃ .rax < LIMIT := by rw [V_flags] at hj'; simpa using hj'
    rwa [x₃] at this
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_big (hc.to 6 rfl) fun _ => ?_
  have hlen : (shown m₃ w).length = w := by simp [shown]
  have hne : shown m₃ w ≠ [] := fun h => w0 (by rw [← hlen, h]; rfl)
  have ht := shown_holds hM h1 hs₃.mem (k := w) (by omega)
  refine print_ok (E := E) (gs := gs) hF.print (by rw [hlen]; omega) f1 (fun n s d => ?_) _ n _ [] (shown m₃ w) (quit _ nofun) rfl rfl hne ?_ ?_
  · have := exit_ok (E := E) (d := d) hF.exit (by decide) (fun _ => hg.whole) f2 n s
    unfold Ctx.Sf Ctx.pc at this
    rw [show (M.X E gs rs _ d).off F.q = _ from hF.next.symm] at this
    exact this
  · rw [hlen]; simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte, x₃]; omega
  · exact ht

end Soulgem.C
