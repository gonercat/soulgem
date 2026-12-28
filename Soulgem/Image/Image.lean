import Soulgem.Image.ImageFacts

/-! The image meets `Im.Whole`, given the checks of its procedures and of their bytes. -/

namespace Soulgem.C.Fin
open X86 X86.Ops
open R (Fn Col)

attribute [local irreducible] code tbl tree places len head frontP sheets

noncomputable def M : Im := shape (bytesIn pieces) ⟨.ofNat 64 (0x400000 + off ENTER), 0x400000, len⟩ off code.get fn

set_option maxRecDepth 100000 in
theorem laid' : M.img.length = len ∧ ∀ p ∈ pieces, X86.Holds M.img p.at' p.N p.n := by
  have := laid_ok (pre := .nil) laid_all rfl
  exact this
theorem img_len : M.img.length = len := laid'.1
theorem piece {p : Piece} (h : p ∈ pieces) : X86.Holds M.img p.at' p.N p.n := laid'.2 p h

theorem sizes' : len ≤ 2 ^ 32 ∧ 120 ≤ head.n := by
  have h := sizes
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem len_ok : len ≤ 2 ^ 46 := Nat.le_trans sizes'.1 (by decide)

theorem front_items : M.Items FRONT (front F) := by
  have h := front_steps
  rw [Bool.and_eq_true] at h
  exact items_of (piece (p := frontP) (by simp [pieces])) img_len len_ok (Nat.eq_of_beq_eq_true h.1) front_bytes h.2

theorem part (k : Nat) (l : List Item) (e : ((front F).drop k).take l.length = l) : M.Items (FRONT + k) l := front_items.part e

def sits (c : Col) : Bool := reg c < 111 && dist c + (wd c / 8) ≤ size c && size c * cells c ≤ 2 ^ 36
def fits (c c' : Col) : Bool :=
  reg c != reg c' || (size c == size c' && (c == c' || dist c + (wd c / 8) ≤ dist c' || dist c' + (wd c' / 8) ≤ dist c))

theorem sits_ok (c : Col) : sits c = true := by cases c <;> decide +kernel
theorem fits_all : (allCols.all fun c => allCols.all (fits c)) = true := by decide +kernel
theorem all_cols (c : Col) : c ∈ allCols := by cases c <;> decide +kernel
theorem fits_ok (c c' : Col) : fits c c' = true := List.all_eq_true.mp (List.all_eq_true.mp fits_all c (all_cols c)) c' (all_cols c')

theorem lay_ok : lay.Ok where
  bound c i hi := by
    have h := sits_ok c
    simp only [sits, Bool.and_eq_true, decide_eq_true_eq] at h
    have a := Nat.mul_le_mul_left (size c) (show i + 1 ≤ cells c from hi)
    rw [Nat.mul_add] at a
    simp only [lay, Lay.pl, STRIDE]; omega
  apart c i c' i' hi hi' h1 h2 := by
    have h := fits_ok c c'
    have g := sits_ok c
    have g' := sits_ok c'
    simp only [fits, sits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h g g'
    have a := Nat.mul_le_mul_left (size c) (show i + 1 ≤ cells c from hi)
    have a' := Nat.mul_le_mul_left (size c') (show i' + 1 ≤ cells c' from hi')
    rw [Nat.mul_add] at a a'
    simp only [lay, Lay.pl, STRIDE] at h1 h2
    have e : reg c = reg c' := by omega
    obtain ⟨s, h⟩ := h.resolve_left (· e)
    rw [← s] at h1 h2 g' a'
    rw [← e] at h1 h2
    have q : i = i' := by
      rcases Nat.lt_trichotomy i i' with h | h | h
      · have := Nat.mul_le_mul_left (size c) (show i + 1 ≤ i' from h); rw [Nat.mul_add] at this; omega
      · exact h
      · have := Nat.mul_le_mul_left (size c) (show i' + 1 ≤ i from h); rw [Nat.mul_add] at this; omega
    subst q
    exact ⟨by rcases h with (h | h) | h <;> first | exact h | omega, rfl⟩
  hi := by decide

theorem listed {f : R.Fn} {G : FnI} (h : fn f = some G) : (f, G) ∈ tbl := by
  have hm : tree.get f.no ∈ tbl := tree_ok ▸ Tab.get_mem ..
  change (Nat.beq (tree.get f.no).1.no f.no).rec (motive := fun _ => Option FnI) none (some (tree.get f.no).2) = _ at h
  cases e : Nat.beq (tree.get f.no).1.no f.no <;> rw [e] at h <;> cases h
  have hf : f = (tree.get f.no).1 := (R.Fn.no_inj (Nat.eq_of_beq_eq_true e)).symm
  exact (Prod.ext hf rfl : (f, (tree.get f.no).2) = tree.get f.no) ▸ hm

theorem code_ok (hS : ∀ s ∈ sheets, Sheets off len s) (X : Ctx) (h1 : X.img = M.img) (h2 : X.e = M.e) (h3 : X.off = M.off) (i : Nat) (c : I) (h : M.D.code i = some c) : At X i c := by
  refine code_at_of (fun x hx => ?_) X h1 h2 h3 i c h
  rw [leaves_all] at hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨g, hg, hs⟩ := List.mem_flatten.mp hs
  exact (hS g hg).items img_len len_ok (fun x hx => piece (by
    simp only [pieces, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatten]
    exact .inr (.inr ⟨x, ⟨g, hg, hx⟩, rfl⟩)) ) s hs

theorem elf_all : elf? M.img = some M.e := by
  have hh := piece (p := head) (by simp [pieces])
  rw [places_ok] at hh
  obtain ⟨t, h, -⟩ := (hh.cut (k := 120) sizes'.2).1
  rw [List.drop_zero, bytesOf_mod] at h
  rw [elf_of h (length_bytesOf ..), ← bytesK_eq, img_len]
  exact elf_ok

theorem image_ok' (hD : Checked D) (hS : ∀ s ∈ sheets, Sheets off len s) : M.Ok where
  elf := elf_all
  text := by
    rw [img_len]
    have := sizes'.1
    show 0x400000 + len ≤ 2 ^ 33
    omega
  L := lay_ok
  K := ⟨by unfold lowEnd; decide, by decide⟩
  size := by decide
  room := by decide
  high := by decide
  tick := by decide
  code := code_ok hS
  checked := hD
  stop := part (STOP - FRONT) _ rfl
  quit := part (QUIT - FRONT) _ rfl
  bad := part (BAD - FRONT) _ rfl
  ret := ret_ok

theorem conv {f : R.Fn} {k : Nat} (h : Conv? f k (fn f) = true) : M.Conv f k (F f) := by
  have e : F f = (fn f).getD default := rfl
  cases hf : fn f with
  | none => rw [hf] at h; cases h
  | some G =>
    rw [hf] at h e
    simp only [Conv?, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
    rw [e]
    exact ⟨hf, a, b, c, fun r hr => let ⟨x, hx, e⟩ := d r hr; e ▸ hx⟩

theorem conv_0 : ∀ f ∈ [R.Fn.gate, .top, .crew, .report, .again], M.Conv f 0 (F f) := fun f h => conv (List.all_eq_true.mp conv0 f h)
theorem conv_1 : ∀ f ∈ [R.Fn.cut, .fin, .last, .owed, .runs, R.LOADER, R.SEARCH], M.Conv f 1 (F f) := fun f h => conv (List.all_eq_true.mp conv1 f h)

theorem conv_2 : ∀ f ∈ [R.Fn.read, .put, .size, .cover], M.Conv f 2 (F f) := fun f h => conv (List.all_eq_true.mp conv2 f h)

noncomputable def quiet : List R.Fn := apart.choose

theorem all_ok (hD : Checked D) (hS : ∀ s ∈ sheets, Sheets off len s) : M.All ops quiet R.notLoaded (startAt F) (workAt F) (shellAt F) (endAt F) (F .cover) where
  «ok» := image_ok' hD hS
  text := rfl
  out := rfl
  cells := rfl
  apart := apart.choose_spec
  noText := by decide +kernel
  noCells := by decide +kernel
  help := part (HELP - FRONT) _ rfl
  done := part (DONE - FRONT) _ rfl
  turn := part (TAIL + 8 - FRONT) _ rfl
  after := rfl
  starts := by
      refine {
        enter := part (ENTER - FRONT) _ rfl
        areas := part (START - FRONT) _ rfl
        zero := part (START + 54 - FRONT) _ rfl
        ticks := part (START + 51 - FRONT) _ rfl
        low := by decide
        load := part (START + 55 - FRONT) _ rfl
        tail := part (TAIL - FRONT) _ rfl
        «ok» := fun a ha => ?_
        stack := by decide
        loader := ⟨R.LOADER, conv_1 _ (by simp), fun _ _ _ _ => loader_keeps⟩
        lim := by decide
        gate := conv_0 _ (by simp)
        top := conv_0 _ (by simp)
        again := conv_0 _ (by simp)
        retry := part (STOP + 9 - FRONT) _ rfl
        crew := conv_0 _ (by simp)
        pcrew := rfl
        entry := ?_ }
      · simp only [Im.areas, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
      · exact (BitVec.ofNat_add ..).symm
  works := {
        head := part (WORK - FRONT) _ rfl
        pull := part (WORK + 8 - FRONT) _ rfl
        first := part (WORK + 26 - FRONT) _ rfl
        pull' := part (WORK + 36 - FRONT) _ rfl
        next := part (WORK + 54 - FRONT) _ rfl
        mid := part (WORK + 58 - FRONT) _ rfl
        tail := part (WORK + 72 - FRONT) _ rfl
        cut := conv_1 _ (by simp)
        size := conv_2 _ (by simp)
        last := conv_1 _ (by simp)
        read := conv_2 _ (by simp)
        more := conv_2 _ (by simp)
        fin := conv_1 _ (by simp)
        owed := conv_1 _ (by simp)
        retry := part (STOP + 9 - FRONT) _ rfl
        again := conv_0 _ (by simp)
        search := ⟨R.SEARCH, conv_1 _ (by simp), search_acts⟩
        pcut := rfl
        psize := rfl
        plast := rfl
        cu := fun f hf m as m' l he i =>
          have h := apart.choose_spec
          (spares_ev h.spare (h.ofRun f (by rcases hf with rfl | rfl <;> decide)) he).1 .cu (by simp) nofun i }
  shell := {
        kid := part (KID - FRONT) _ rfl
        head := part (HEAD - FRONT) _ rfl
        span := part (HEAD + 9 - FRONT) _ rfl
        spanj := rfl
        take := rfl
        no := part (OVER - FRONT) _ rfl
        noj := rfl
        fin := part (FIN - FRONT) _ rfl
        say := part (FIN + 3 - FRONT) _ rfl
        leave := part (FIN + 10 - FRONT) _ rfl
        one := part (BAD - FRONT) _ rfl
        two := part (QUIT - FRONT) _ rfl
        runs := conv_1 _ (by simp)
        pruns := rfl }
  crews := ⟨part (CREW - FRONT) _ rfl, conv_2 _ (by simp), rfl⟩
  ends := ⟨part (AFTER - FRONT) _ rfl, part (AFTER + 7 - FRONT) _ rfl, conv_0 _ (by simp)⟩

theorem whole (hD : Checked D) (hS : ∀ s ∈ sheets, Sheets off len s) : M.Whole ops quiet R.notLoaded := ⟨_, _, _, _, _, all_ok hD hS⟩

theorem img_eq : M.img = image := (chain_eq pieces).trans image_ok

end Soulgem.C.Fin
