import Soulgem.Machine.CrewMem

set_option autoImplicit true

/-! A piece of code, at any place of an image, that writes a whole text. -/

namespace Soulgem.X86.Crew

def printBytes : Bytes := [
  184, 1, 0, 0, 0, 191, 1, 0, 0, 0, 15, 5, 72, 57, 208, 119, 15, 72, 133, 192, 116, 10, 72, 1, 198, 72, 41, 194, 117, 226, 235, 14,
  191, 3, 0, 0, 0, 184, 231, 0, 0, 0, 15, 5, 15, 11]

structure Printer (img : Bytes) (e : Elf) (p : Int64) : Prop where
  elf : elf? img = some e
  code : ∃ o rest, p = .ofBitVec (e.base + .ofNat 64 o) ∧ img.drop o = printBytes ++ rest

theorem Printer.fetch {img e p} (h : Printer img e p) (j : Nat) (pc : Int64) (f : Fetched) (h1 : pc.toBitVec = p.toBitVec + .ofNat 64 j)
    (h2 : Nat.ble (j + 1) printBytes.length = true) (h3 : decode (printBytes.drop j) = some f) : fetch img e pc = some f := by
  obtain ⟨o, rest, rfl, hr⟩ := h.code
  obtain ⟨-, hb⟩ := Elf.length h.elf
  have h2 := Nat.le_of_ble_eq_true h2
  have hl := congrArg List.length hr
  rw [List.length_drop, List.length_append] at hl
  have ho : (pc.toBitVec - e.base).toNat = o + j := by
    rw [h1, Int64.toBitVec_ofBitVec]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Soulgem.X86.fetch
  dsimp only
  rw [ho, ite_eq_left (by omega), ← List.drop_drop, hr, List.drop_append_of_le_length (by omega)]
  exact decode_append h3

variable {img : Bytes} {e : Elf} {p : Int64}

theorem Printer.here {img e p} (h : Printer img e p) (j : Nat) (f : Fetched) (h2 : Nat.ble (j + 1) printBytes.length = true)
    (h3 : decode (printBytes.drop j) = some f) : Soulgem.X86.fetch img e (p + OfNat.ofNat j) = some f :=
  h.fetch j (p + OfNat.ofNat j) f (Int64.toBitVec_add ..) h2 h3

open Lean Elab Meta Command in
elab "print_table" : command => do
  let mut off := 0
  while off < printBytes.length do
    let some f := decode (printBytes.drop off) | throwError "no instruction at {off}"
    let j := off
    liftTermElabM do
      let k ← Term.elabTermEnsuringType (Syntax.mkNumLit (toString j)) (mkConst ``Int64)
      Term.synthesizeSyntheticMVarsNoPostponing
      let k ← instantiateMVars k
      withLocalDecl `img .implicit (mkConst ``Bytes) fun img => withLocalDecl `e .implicit (mkConst ``Elf) fun e =>
        withLocalDecl `p .implicit (mkConst ``Int64) fun p => withLocalDeclD `h (mkApp3 (mkConst ``Printer) img e p) fun h => do
          let val := toExpr f
          let pc ← mkAppM ``HAdd.hAdd #[p, k]
          let ty ← mkEq (mkApp3 (mkConst ``Soulgem.X86.fetch) img e pc) (← mkSome (mkConst ``Fetched) val)
          let pf := mkAppN (mkConst ``Printer.here) #[img, e, p, h, mkNatLit j, val, ← mkEqRefl (mkConst ``true), ← mkEqRefl (← mkSome (mkConst ``Fetched) val)]
          addDecl <| .thmDecl { name := `Soulgem.X86.Crew ++ Name.mkSimple s!"p_{j}", levelParams := []
                                type := ← mkForallFVars #[img, e, p, h] ty, value := ← mkLambdaFVars #[img, e, p, h] pf }
    off := off + match f with | .syscall => 2 | .op d => d.len

print_table

variable {R : Ends} {n : Nat} {r : Reg64s} {z : RegZmms} {f : StatusFlags} {m : DataMem} {gs : List Range} {rs : List ReadEv} {out : Bytes}

macro "pr " h:ident hk:ident : tactic => `(tactic| (refine Safe.op $h trivial $hk ?_; x86; try simp only [Int64.add_assoc, Int64.reduceAdd, Int64.add_zero]))

theorem broken (h : Printer img e p) (hR : ∀ x, x = .killed ∨ x = .code 3 → R.run ⟨rs, out, x⟩) : Safe img e Any R n ⟨⟨r, z, f, m⟩, p + 32, gs, rs, out⟩ := by
  have hk := hR _ (.inl rfl)
  have h1 := p_32 h; have h2 := p_37 h; have h3 := p_42 h; have h4 := p_44 h
  pr h1 hk
  pr h2 hk
  exact Safe.exit h3 (by rw [Int64.add_assoc]; exact h4) trivial trivial rfl nofun hk (hR _ (.inr rfl))

def Kept (r r' : Reg64s) : Prop := r'.rbx = r.rbx ∧ r'.rbp = r.rbp ∧ r'.rsp = r.rsp ∧ r'.r12 = r.r12 ∧ r'.r13 = r.r13 ∧ r'.r14 = r.r14 ∧ r'.r15 = r.r15

/-- Writes all of `all` and goes on, or the program ends with 3 after a first part of it. -/
theorem print (h : Printer img e p) {before all : Bytes} (hall : before.length + all.length < 2 ^ 63) (hR : ∀ k x, x = .killed ∨ x = .code 3 → R.run ⟨rs, before ++ all.take k, x⟩) {r0 : Reg64s}
    (hret : ∀ n r z f, Kept r0 r → Safe img e Any R n ⟨⟨r, z, f, m⟩, p + 46, gs, rs, before ++ all⟩) :
    ∀ (l n : Nat) (r z f) (out rest : Bytes), rest.length = l → out ++ rest = all → rest ≠ [] → Kept r0 r →
      r.rdx.toBitVec = .ofNat 64 rest.length → Holds m r.rsi.toBitVec rest → Safe img e Any R n ⟨⟨r, z, f, m⟩, p, gs, rs, before ++ out⟩ := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro n r z f out rest hl ho hne hkeep hrdx hm
  have hR1 : ∀ x, x = .killed ∨ x = .code 3 → R.run ⟨rs, before ++ out, x⟩ := fun x hx => by
    have := hR out.length x hx
    rwa [← ho, List.take_left] at this
  have hk := hR1 _ (.inl rfl)
  have hlen : rest.length < 2 ^ 63 := by rw [← ho, List.length_append] at hall; omega
  have hd : r.rdx.toNat = rest.length := by
    show r.rdx.toBitVec.toNat = _
    rw [hrdx, BitVec.toNat_ofNat]; omega
  rw [← Int64.add_zero p]
  have h1 := p_0 h; have h2 := p_5 h; have h3 := p_10 h; have h4 := p_12 h; have h5 := p_15 h; have h6 := p_17 h; have h7 := p_20 h
  have h8 := p_22 h; have h9 := p_25 h; have h10 := p_28 h; have h11 := p_30 h
  pr h1 hk
  pr h2 hk
  refine Safe.syscall h3 trivial hk fun c hc => ?_
  change Write _ c at hc
  simp only [Write] at hc
  rw [ite_eq_left ⟨rfl, by rw [hd]; exact List.length_pos_iff.mpr hne, fun i hi => by rw [hm i (hd ▸ hi), List.getElem?_eq_getElem (hd ▸ hi)]; rfl⟩] at hc
  obtain ⟨a, p', rfl, ⟨k, bs, hkl, hb, rfl, rcx, r11, st, zm, rfl⟩ | ⟨ha, rcx, r11, st, zm, rfl⟩⟩ := hc
  rotate_left
  · change Safe _ _ _ _ _ ⟨⟨_, _, _, _⟩, p + 10 + 2, _, _, before ++ out⟩
    rw [Int64.add_assoc, show (10 + 2 : Int64) = 12 from rfl]
    pr h4 hk
    pr h5 hk
    refine ⟨fun _ => broken h hR1, fun hle => ?_⟩
    rw [hrdx] at hle
    have hn : (BitVec.ofNat 64 rest.length).toNat = rest.length := by rw [BitVec.toNat_ofNat]; omega
    exfalso
    unfold isError at ha
    rcases hle with h | h
    · omega
    · rw [h] at ha; omega
  have hkl : k ≤ rest.length := hd ▸ hkl
  have hbs : bs = rest.take k := by
    have := loadBytes_eq (m := m) (a := r.rsi.toBitVec) (bs := rest.take k) fun i hi => by
      simp only [List.length_take] at hi
      rw [hm i (by omega), List.getElem?_take, ite_eq_left (by omega)]
    rw [List.length_take, Nat.min_eq_left hkl] at this
    exact Option.some.inj (hb.symm.trans this)
  subst hbs
  have ho' : (out ++ rest.take k) ++ rest.drop k = all := by simpa using ho
  have hR2 : ∀ x, x = .killed ∨ x = .code 3 → R.run ⟨rs, before ++ (out ++ rest.take k), x⟩ := fun x hx => by
    have := hR (out ++ rest.take k).length x hx
    rwa [← ho', List.take_left] at this
  have hk := hR2 _ (.inl rfl)
  change Safe _ _ _ _ _ ⟨⟨_, _, _, _⟩, p + 10 + 2, _, _, (before ++ out) ++ rest.take k⟩
  rw [List.append_assoc before out, Int64.add_assoc, show (10 + 2 : Int64) = 12 from rfl]
  pr h4 hk
  pr h5 hk
  refine ⟨fun _ => broken h hR2, fun hle => ?_⟩
  pr h6 hk
  intro af
  pr h7 hk
  refine ⟨fun _ => broken h hR2, fun hz => ?_⟩
  rw [hrdx] at hle
  have hn : (BitVec.ofNat 64 rest.length).toNat = rest.length := by rw [BitVec.toNat_ofNat]; omega
  pr h8 hk
  pr h9 hk
  pr h10 hk
  have hk' : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have hz' : k ≠ 0 := by rintro rfl; exact hz rfl
  refine ⟨fun hrem => ?_, fun hrem => ?_⟩
  · have hrem' : k ≠ rest.length := fun h => hrem (by rw [hrdx, h])
    rw [show p + (28 + (Int64.ofNat 2 + -30)) = p from Int64.add_zero p]
    refine ih (rest.drop k).length (by simp only [List.length_drop]; omega) _ _ _ _ _ (rest.drop k) rfl ho'
      (by simp only [ne_eq, List.drop_eq_nil_iff]; omega) (by exact hkeep) ?_ ?_
    · show r.rdx.toBitVec - BitVec.ofNat 64 k = _
      rw [hrdx, List.length_drop]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro i hi
      rw [List.length_drop] at hi
      rw [List.getElem?_drop, ← hm (k + i) (by omega), ← plus_plus]
      congr 1
      show (BitVec.ofNat 64 k + r.rsi.toBitVec).plus i = _
      rw [BitVec.add_comm]; rfl
  · have hk2 : k = rest.length := by rw [← hk', ← hrem, hrdx, hn]
    pr h11 hk
    rw [show out ++ rest.take k = all by rw [hk2, List.take_length, ho]]
    exact hret _ _ _ _ hkeep

end Soulgem.X86.Crew
