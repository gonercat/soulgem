import Soulgem.Image.Work

set_option autoImplicit false

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA SameIn SameOut area_nat low_out)

/-- `ks`: the runs done, the last one first, with the reads `l`, leading from `m₀` to `m`. -/
inductive Did (P : Fn → Stmt) (ops : List Fn) (m₀ : Mem) : List Nat → List ReadEv → Mem → Prop
  | nil : Did P ops m₀ [] [] m₀
  | run {ks l m a t l' m'} : Did P ops m₀ ks l m → Ran P ops a t l' m m' → Did P ops m₀ (a :: ks) (l ++ l') m'

def ofRun : List Fn := [.read, .put, .fin, .owed]

inductive Went (P : Fn → Stmt) (ops : List Fn) (m₀ : Mem) : Mem → Prop
  | refl : Went P ops m₀ m₀
  | call {m m' l} (f : Fn) (as : List Nat) : f ∈ ofRun ∨ f ∈ ops → Went P ops m₀ m → Ev P (P f) m (R.args as) (.go m' l) → Went P ops m₀ m'
  | again {m m₁ m' l} (f : Fn) (as : List Nat) : f ∈ ops → Went P ops m₀ m → Ev P (P f) m (R.args as) (.stop m₁) → Ev P (P .again) m₁ (R.args []) (.go m' l) → Went P ops m₀ m'
  | text {m m'} : Went P ops m₀ m → (∀ c, c ≠ .tx → m' c = m c) → Went P ops m₀ m'

section
variable {P : Fn → Stmt} {ops : List Fn} {m₀ m m' : Mem} {ks : List Nat} {l : List ReadEv}

theorem Went.reach (h : Went P ops m₀ m) (hr : Reach P ops m m') : Went P ops m₀ m' := by
  induction hr with
  | refl => exact h
  | call f as n _ hf he ih => exact .call f as (.inr hf) ih ⟨nofun, n, he⟩
  | again f as _ hf hv he ih => exact .again f as hf ih hv he

theorem Fed.went {a : Nat} {t : Bytes} (h : Went P ops m₀ m) (hf : Fed P a m t m') : Went P ops m₀ m' := by
  induction hf with
  | first h1 h2 => exact .call .read _ (.inl (by decide)) (.text h h1.other) h2
  | more _ h1 h2 ih => exact .call .put _ (.inl (by decide)) (.text ih h1.other) h2

theorem Took.went {a : Nat} {t : Bytes} (h : Went P ops m₀ m) : Took P a m t m' → Went P ops m₀ m' :=
  fun ⟨_, _, _, h1, h2, h3⟩ => .call .fin _ (.inl (by decide)) (.text (h1.went h) h2) h3

theorem Fed.text {a : Nat} {t : Bytes} (e : ∀ c, c ≠ .tx → m c = m₀ c) (h : Fed P a m t m') : Fed P a m₀ t m' := by
  induction h with
  | first h1 h2 => exact .first ⟨fun c hc => (h1.other c hc).trans (e c hc), h1.text⟩ h2
  | more _ h1 h2 ih => exact .more ih h1 h2

theorem Took.text {a : Nat} {t : Bytes} (e : ∀ c, c ≠ .tx → m c = m₀ c) : Took P a m t m' → Took P a m₀ t m' :=
  fun ⟨m₁, m₂, l, h1, h2⟩ => ⟨m₁, m₂, l, h1.text e, h2⟩

theorem Went.did (h : Went P ops m₀ m) (hd : Did P ops m ks l m') : Went P ops m₀ m' := by
  induction hd with
  | nil => exact h
  | run _ hr ih =>
    obtain ⟨m₁, m₂, l₂, h1, h2, h3⟩ := hr.mem
    exact .call .owed _ (.inl (by decide)) ((h1.went ih).reach h2) h3

theorem Did.text (e : ∀ c, c ≠ .tx → m c = m₀ c) (hd : Did P ops m ks l m') : (ks = [] ∧ l = []) ∨ Did P ops m₀ ks l m' := by
  induction hd with
  | nil => exact .inl ⟨rfl, rfl⟩
  | run _ hr ih =>
    refine .inr ?_
    rcases ih with ⟨rfl, rfl⟩ | ih
    · cases ‹Did P ops m [] [] _›
      have cu : rd m .cu = rd m₀ .cu := by unfold rd; rw [e .cu nofun]
      obtain ⟨h1, h2, h4, m₁, m₂, l₂, h5, h6⟩ := hr
      rw [cu] at h1 h2 h4
      exact .run .nil ⟨h1, h2, h4, m₁, m₂, l₂, h5.text e, h6⟩
    · exact .run ih hr
end

variable {M : Im} {E : X86.Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {n i j : Nat} {m m₀ : Mem} {s : Cpu.State} {u u' : Cpu.Mem}

def pageAt (d : Nat) : Opd := .m ⟨.rbx, none, d⟩

def Im.Plain (M : Im) (u : Cpu.Mem) : Prop := (∀ a : Addr, M.sp ≤ a.toNat → a.toNat < M.sp + 8 → (u a).isSome) ∧ Crew.Page u

def Im.Side (M : Im) (pg u : Cpu.Mem) : Prop := (∀ a : Addr, M.sp ≤ a.toNat → a.toNat < M.sp + 8 → (u a).isSome) ∧ SameIn pg u

theorem col_nat (hM : M.Ok) {c : Col} {i k : Nat} (hi : i < cells c) (hk : k < (wd c / 8)) :
    ((BitVec.ofNat 64 (M.L.pl c i)).plus k).toNat = M.L.pl c i + k ∧ M.L.lo ≤ M.L.pl c i + k ∧ M.L.pl c i + k < M.L.hi := by
  have h1 := hM.L.bound c i hi; have h2 := hM.high
  have hn : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
  exact ⟨by rw [toNat_plus (by omega), hn], by omega, by omega⟩

theorem Holds.page (hM : M.Ok) (h : Holds M.L m u) (hs : SameOut u u') : Holds M.L m u' := fun c i hi =>
  (h c i hi).congr fun k hk => by
    have h1 := col_nat hM hi hk; have h2 := hM.high
    exact hs _ (low_out (by omega))

theorem side_clear (hM : M.Ok) : M.Clear (M.Side u) := fun v v' e h => by
  have h1 := hM.room; have h2 := hM.high; have h3 := hM.sp_nat
  refine ⟨fun a x y => ?_, fun x hx => ?_⟩
  · have hs : M.sp = M.K.top + 8 := rfl
    rw [e a (by omega) (by omega)]; exact h.1 a x y
  · have := area_nat hx
    rw [e _ (by omega) (by omega)]; exact h.2 x hx

theorem side_cell (hM : M.Ok) : M.Cell (M.Side u) where
  known _ h := h.1
  write v v' e kn h := ⟨kn, fun x hx => by
    have := area_nat hx; have h2 := hM.high; have h3 := hM.sp_nat
    rw [e _ (by omega)]; exact h.2 x hx⟩

theorem plain_clear (hM : M.Ok) : M.Clear M.Plain := fun u u' e h =>
  let ⟨a, b⟩ := side_clear (u := u) hM u u' e ⟨h.1, fun _ _ => rfl⟩
  ⟨a, fun x hx => by rw [b x hx]; exact h.2 x hx⟩

theorem plain_cell (hM : M.Ok) : M.Cell M.Plain where
  known _ h := h.1
  write u u' e kn h :=
    let ⟨a, b⟩ := (side_cell (u := u) hM).write u u' e kn ⟨h.1, fun _ _ => rfl⟩
    ⟨a, fun x hx => by rw [b x hx]; exact h.2 x hx⟩

/-- The cell at the first `rsp` is 0: no search is running, so a refusal ends the program. -/
abbrev Im.Idle (M : Im) : Cpu.Mem → Prop := M.With M.Plain 0

theorem idle_clear (hM : M.Ok) : M.Clear M.Idle := (plain_clear hM).with hM 0

structure Im.Paged (M : Im) (A : Cpu.Mem → Prop) : Prop where
  page : ∀ {u}, A u → Crew.Page u
  keep : ∀ {u u'}, SameOut u u' → Crew.Page u' → A u → A u'

theorem plain_paged (hM : M.Ok) : M.Paged M.Plain where
  page h := h.2
  keep so hp h := ⟨fun a x y => by
    have := hM.room; have := hM.high; have := hM.sp_nat
    rw [so a (low_out (by omega))]; exact h.1 a x y, hp⟩

theorem idle_paged (hM : M.Ok) : M.Paged M.Idle where
  page h := h.1.2
  keep so hp h := ⟨(plain_paged hM).keep so hp h.1, h.2.congr fun k hk => by
    have := hM.high; have := hM.sp_nat
    refine so _ (low_out ?_)
    rw [toNat_plus (by omega)]; omega⟩

theorem Stand.side (h : Stand M M.Idle m s) : Stand M (M.With (M.Side s.mem) 0) m s := ⟨h.sp, h.mem, h.kn, ⟨h.far.1.1, fun _ _ => rfl⟩, h.far.2⟩

theorem side_plain (hp : Crew.Page u) (h : M.Side u u') : M.Plain u' := ⟨h.1, fun x hx => by rw [h.2 x hx]; exact hp x hx⟩

theorem Stand.plain (hp : Crew.Page u) (h : Stand M (M.With (M.Side u) 0) m s) : Stand M M.Idle m s := ⟨h.sp, h.mem, h.kn, side_plain hp h.far.1, h.far.2⟩

theorem _root_.Soulgem.X86.Has.page {c w v : Nat} (h : Has u (AREA.plus c) w v) (hc : c + w ≤ 4096) (hs : SameIn u u') : Has u' (AREA.plus c) w v :=
  h.congr fun k hk => by rw [plus_plus]; exact hs _ (by omega)

theorem page_reg (h : V s .rbx = 2 ^ 46) : s.get .rbx = AREA := BitVec.eq_of_toNat_eq (h.trans (by decide))

theorem page_val {c w v W : Nat} (hb : V s .rbx = 2 ^ 46) (h : Has s.mem (AREA.plus c) w v) (hw : W / 8 = w) : (pageAt c).val W s v := by
  subst hw
  show Has s.mem _ _ _
  simp only [Ad.at, page_reg hb]
  rwa [show AREA + 0 + BitVec.ofNat 64 c = AREA.plus c by rw [show AREA + 0 = AREA from BitVec.add_zero _]; rfl]

theorem hand_ok {img : Bytes} {e : Elf} {E : X86.Ends} {p : Proc} (d : E.run p.killed) (h : E.hand p) : Safe img e E n p := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨d, .inl h⟩

omit [M.Away E] in
theorem poke_ok (hM : M.Ok) {A : Cpu.Mem → Prop} (hP : M.Paged A) (hs : Stand M A m s) {c : Nat} {r : Gpr} (hc : At (M.X E gs rs out d) i (.st 64 (pageAt c) (.r r))) (hc8 : c + 8 ≤ 4096)
    (hb : V s .rbx = 2 ^ 46)
    (k : ∀ s', (∀ r, V s' r = V s r) → Stand M A m s' → Has s'.mem (AREA.plus c) 8 (V s r) →
      (∀ c' w v : Nat, c' + w ≤ 4096 → c' + w ≤ c ∨ c + 8 ≤ c' → Has s.mem (AREA.plus c') w v → Has s'.mem (AREA.plus c') w v) →
      (M.X E gs rs out d).Sf n (i + 1) s') : (M.X E gs rs out d).Sf (n + 1) i s := by
  have ha : (⟨.rbx, none, c⟩ : Ad).at s = AREA.plus c := by
    simp only [Ad.at, page_reg hb]; show AREA + 0#64 + _ = _; rw [BitVec.add_zero]; rfl
  refine s_st (.inr (.inr rfl)) hc (congrArg some ha) (reg_val s r) fun _ => ?_
  rw [Nat.mod_eq_of_lt (show V s r < 2 ^ 64 from BitVec.isLt _)]
  have so : SameOut s.mem (poke s.mem (AREA.plus c) 8 (V s r)) := .poke hc8
  refine k _ (fun _ => rfl) ⟨hs.sp, hs.mem.page hM so, fun a x y => isSome_poke.trans (hs.kn a x y), hP.keep so (fun x hx => isSome_poke.trans (hP.page hs.far x hx)) hs.far⟩
    (.poke (fun i hi => by rw [plus_plus]; exact hP.page hs.far _ (by omega)) (by decide) (BitVec.isLt _)) fun c' w v h1 h2 h => ?_
  by_cases hw : w = 0
  · subst hw; exact h.congr fun k hk => absurd hk (Nat.not_lt_zero k)
  · have n1 := area_nat (c := c) (by omega); have n2 := area_nat (c := c') (by omega)
    exact h.other (by omega) (by omega) (by omega)

structure SpanAt where
  fin : Nat
  j : Nat

def SpanAt.items (S : SpanAt) (b : Nat) : List Item :=
  [some (.big .rbx (2 ^ 46)), some (.mov 64 .rax (pageAt 16)), some (.mov 64 .rcx (pageAt 24)), some (.cmp 64 (.r .rax) (.r .rcx)), some (.jcc .ae S.fin),
   some (.mov 64 .rcx (.r .rax)), some (.bin .add .rcx (.i 1)), some (.st 64 (pageAt 16) (.r .rcx)), some (.jmp b)]

def upTo (a k : Nat) : List Nat := (List.range' a k).reverse

theorem upTo_succ (a k : Nat) : upTo a (k + 1) = (a + k) :: upTo a k := by
  unfold upTo; rw [List.range'_concat, List.reverse_append]; simp

def PageFixed (u u' : Cpu.Mem) : Prop := ∀ c w v : Nat, c + w ≤ 16 ∨ 32 ≤ c → c + w ≤ 4096 → Has u (AREA.plus c) w v → Has u' (AREA.plus c) w v

variable {W : WorkAt} {ops : List Fn} {T : Region} {S : SpanAt}

theorem span_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hg : M.Guards gs) (hW : M.Works W ops T) (hS : M.Items S.j (S.items W.b)) (ht : W.take = S.j)
    (quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, [], x⟩) {base : List ReadEv} {a z : Nat} (hz : z ≤ Glue.ROW) {m₁ : Mem} {pg : Cpu.Mem}
    (no : ∀ n rs s m, Stand M M.Plain m s → PageFixed pg s.mem → (M.X E gs rs [] (quit _ _ nofun)).Sf n (W.no + 1) s)
    (fin : ∀ n l s m, a ≤ z → Did M.D.P ops m₁ (upTo a (z - a)) l m → Stand M M.Idle m s → PageFixed pg s.mem → V s .rbx = 2 ^ 46 →
      (M.X E gs (base ++ l) [] (quit _ _ nofun)).Sf n S.fin s) (haz : a ≤ z) :
    ∀ n k l m s, a + k ≤ z → Did M.D.P ops m₁ (upTo a k) l m → Stand M M.Idle m s → PageFixed pg s.mem → Has s.mem (AREA.plus 16) 8 (a + k) → Has s.mem (AREA.plus 24) 8 z →
      (M.X E gs (base ++ l) [] (quit _ _ nofun)).Sf n S.j s := by
  have e512 : Glue.ROW = 16382 := rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro k l m s hk hd hs hf r16 r24
  cases n with
  | zero => trivial
  | succ n =>
  refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine s_big (hS.to 0 rfl) fun _ => ?_
  refine s_mov (.inr rfl) (hS.to 1 rfl) (v := a + k) (page_val (by simp only [V_nat, ↓reduceIte]) r16 rfl) (fun _ => ?_) (by show _ < 2 ^ 64; omega)
  refine s_mov (.inr rfl) (hS.to 2 rfl) (v := z) (page_val (by simp only [V_nat, reduceCtorEq, ↓reduceIte]) r24 rfl) (fun _ => ?_) (by show _ < 2 ^ 64; omega)
  refine s_cmp (.inr rfl) (hS.to 3 rfl) (reg_val _ .rax) nofun (b := .r .rcx) (reg_val _ .rcx) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
  simp only [V_nat, reduceCtorEq, ↓reduceIte] at hcf
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcf
  refine s_jcc (hS.to 4 rfl) (fun hj => ?_) fun hj => ?_
  · have hj : (!st.cf) = true := hj
    rw [hcf] at hj
    obtain rfl : z = a + k := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hj; omega
    refine fin n l _ m haz (by rwa [Nat.add_sub_cancel_left]) ((((hs.put (by decide)).put (by decide)).put (by decide)).flags) hf ?_
    simp only [V_flags, V_nat, reduceCtorEq, ↓reduceIte]
  · have hj : (!st.cf) = false := hj
    rw [hcf] at hj
    have hlt : a + k < z := by simpa using hj
    cases n with
    | zero => trivial
    | succ n =>
    refine Ctx.Sf.mono (n := n + 1 + 1 + 1 + 1) ?_ (by omega)
    refine s_mov (.inr rfl) (hS.to 5 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
    refine s_bin (hS.to 6 rfl) (o := .i 1) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
    refine poke_ok hM (idle_paged hM) (((((((hs.put (by decide)).put (by decide)).put (by decide)).flags).put (by decide)).put (by decide))) (hS.to 7 rfl) (by decide) ?_ fun s₂ q₂ hs₂ v₂ o₂ => ?_
    · simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]
    simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte] at v₂
    refine s_jmp (hS.to 8 rfl) ?_
    refine work_ok (a := a + k) hM h1 (side_clear hM) (side_cell hM) hg hW hs₂.side (by omega) ?_ quit (fun n' rs' m₄ s' hs' => ?_)
      fun n' hn rs' l' t m' s' hr hd' hs' => ?_
    · rw [q₂]; simp only [V_flags, V_add, V_nat, reduceCtorEq, ↓reduceIte]; omega
    · exact no n' rs' s' m₄ ⟨hs'.sp, hs'.mem, hs'.kn, side_plain hs₂.far.1.2 hs'.far⟩ fun c w v h1 h2 h => (o₂ c w v h2 (by omega) (hf c w v h1 h2 h)).page h2 hs'.far.2
    · rw [ht]
      subst hr
      have := ih n' (by omega) (k + 1) (l ++ l') m' s' (by omega) (upTo_succ a k ▸ hd.run hd') (hs'.plain hs₂.far.1.2)
        (fun c w v h1 h2 h => (o₂ c w v h2 (by omega) (hf c w v h1 h2 h)).page h2 hs'.far.1.2)
        (by
          refine Has.page (c := 16) ?_ (by decide) hs'.far.1.2
          rwa [show ((a + k) % 2 ^ 64 % 2 ^ 64 + 1) % 2 ^ 64 = a + (k + 1) by omega] at v₂)
        ((o₂ 24 8 z (by decide) (by decide) r24).page (by decide) hs'.far.1.2)
      convert this using 2
      rw [List.append_assoc]

end Soulgem.C
