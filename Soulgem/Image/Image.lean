import Soulgem.Image.Certs
import Soulgem.Image.ImageFacts

/-! The image meets `Im.Whole`, given the checks of its procedures and of their bytes. -/

namespace Soulgem.C.Fin
open X86 X86.Ops
open R (Fn Col)

attribute [local irreducible] code tbl places len head frontP printP afterP gap loaderC searchC layoutC sheets loaderB loaderE searchB searchE layoutB layoutE

noncomputable def M : Im := shape (bytesIn pieces) ⟨.ofNat 64 (0x400000 + off START), 0x400000, len⟩ off code.get fn

theorem laid' : M.img.length = len ∧ ∀ p ∈ pieces, X86.Holds M.img p.at' p.N p.n := by
  have := laid_ok (pre := .nil) laid_all rfl
  exact this
theorem img_len : M.img.length = len := laid'.1
theorem piece {p : Piece} (h : p ∈ pieces) : X86.Holds M.img p.at' p.N p.n := laid'.2 p h

theorem sizes' : len ≤ 2 ^ 32 ∧ 120 ≤ head.n ∧ Crew.printBytes.length ≤ printP.n := by
  have h := sizes
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩

theorem len_ok : len ≤ 2 ^ 46 := Nat.le_trans sizes'.1 (by decide)

theorem front_items : M.Items FRONT (front F) := by
  have h := front_steps
  rw [Bool.and_eq_true] at h
  exact items_of (piece (p := frontP) (by simp [pieces])) img_len len_ok (Nat.eq_of_beq_eq_true h.1) front_bytes h.2

theorem after_items : M.Items EXIT after := by
  have h := after_steps
  rw [Bool.and_eq_true] at h
  exact items_of (piece (p := afterP) (by simp [pieces])) img_len len_ok (Nat.eq_of_beq_eq_true h.1) after_bytes h.2

theorem part (k : Nat) (l : List Item) (e : ((front F).drop k).take l.length = l) : M.Items (FRONT + k) l := front_items.part e

def sits (c : Col) : Bool := reg c < 111 && dist c + (wd c).bytes ≤ size c && size c * cells c ≤ 2 ^ 36
def fits (c c' : Col) : Bool :=
  reg c != reg c' || (size c == size c' && (c == c' || dist c + (wd c).bytes ≤ dist c' || dist c' + (wd c').bytes ≤ dist c))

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
    simp only [lay, Lay.pl]; omega
  apart c i c' i' hi hi' h1 h2 := by
    have h := fits_ok c c'
    have g := sits_ok c
    have g' := sits_ok c'
    simp only [fits, sits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h g g'
    have a := Nat.mul_le_mul_left (size c) (show i + 1 ≤ cells c from hi)
    have a' := Nat.mul_le_mul_left (size c') (show i' + 1 ≤ cells c' from hi')
    rw [Nat.mul_add] at a a'
    simp only [lay, Lay.pl] at h1 h2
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

theorem put_step {c : Col} (h : c ∈ putCols) : lay.step c = (every c).bytes :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp (show (putCols.all fun c => Nat.beq (lay.step c) (every c).bytes) = true by decide +kernel) c h)

theorem found {f : R.Fn} {G : FnI} (h : (f, G) ∈ tbl) : fn f = some G := by
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem h
  have := congrArg (·[i]?) found_ok
  simpa [hi, hx] using this

theorem listed {f : R.Fn} {G : FnI} (h : fn f = some G) : (f, G) ∈ tbl := by
  obtain ⟨⟨f', G'⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hf : f' = f := by simpa using List.find?_some hx
  exact hf ▸ List.mem_of_find?_eq_some hx

theorem code_ok (hS : ∀ s ∈ sheets, Sheets off len s) (X : Ctx) (h1 : X.img = M.img) (h2 : X.e = M.e) (h3 : X.off = M.off) (i : Nat) (c : I) (h : M.D.code i = some c) : At X i c := by
  refine code_at_of (fun x hx => ?_) X h1 h2 h3 i c h
  rw [leaves_all] at hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨g, hg, hs⟩ := List.mem_flatten.mp hs
  exact (hS g hg).items img_len len_ok (fun x hx => piece (by
    simp only [pieces, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatten]
    exact .inr (.inr (.inr (.inr (.inl ⟨x, ⟨g, hg, hx⟩, rfl⟩))))) ) s hs

theorem place_list : head.at' = 0 ∧ printP.at' = off PRINT ∧ printP.at' + 46 = off EXIT := by simpa using places_ok

theorem elf_all : elf? M.img = some M.e := by
  have hh := piece (p := head) (by simp [pieces])
  rw [place_list.1] at hh
  obtain ⟨t, h, -⟩ := (hh.cut (k := 120) sizes'.2.1).1
  rw [List.drop_zero, bytesOf_mod] at h
  rw [elf_of h (length_bytesOf ..), ← bytesK_eq, img_len]
  exact elf_ok

theorem piece_bytes {c : Code} {a N m o : Nat} {bs : Bytes} (hc : X86.Holds c a N m) (h : o + bs.length ≤ m) (hb : bytesK (N >>> (8 * o)) bs.length = bs) :
    ∃ rest, c.drop (a + o) = bs ++ rest := by
  have h1 := (hc.cut (k := o) (by omega)).2
  obtain ⟨t, h2, -⟩ := (h1.cut (k := bs.length) (by omega)).1
  exact ⟨t, by rw [h2, bytesOf_mod, ← bytesK_eq, hb]⟩

theorem printer_ok : Crew.Printer M.img M.e (M.pc PRINT) where
  elf := elf_all
  code := by
    obtain ⟨rest, h⟩ := piece_bytes (o := 0) (bs := Crew.printBytes) (piece (p := printP) (by simp [pieces])) (by have := sizes'.2.2; omega) print_bytes
    exact ⟨off PRINT, rest, rfl, by rw [← h, place_list.2.1]; rfl⟩

theorem pc_at {i o : Nat} (h : off i = o) : M.pc i = M.e.addr o := by rw [← h]; rfl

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
  code := code_ok hS
  checked := hD
  stop := part (STOP - FRONT) _ rfl
  quit := part (QUIT - FRONT) _ rfl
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
theorem conv_1 : ∀ f ∈ [R.Fn.cut, .fin, .last, .owed, .runs], M.Conv f 1 (F f) := fun f h => conv (List.all_eq_true.mp conv1 f h)

theorem conv_2 : ∀ f ∈ [R.Fn.read, .put, .size, .cover], M.Conv f 2 (F f) := fun f h => conv (List.all_eq_true.mp conv2 f h)

theorem iso {T : X86.Blocks} {E : List Nat} {l : List Chunk} (hp : ∀ x ∈ l, x.p ∈ pieces) (ht : T = glued l)
    (h : l.all (fun x => walkAll T E x.b x.p.N x.p.n x.p.at') = true) : isolated (X86.readAt M.img) T E = true := chunks_ok ht (fun x hx => piece (hp x hx)) h

theorem region_code {T : X86.Blocks} {E : List Nat} {stop : Int64} (h : isolated (X86.readAt M.img) T E = true) (a d)
    (hv : (region M.e (X86.readAt M.img) T E stop).V a d) : ∃ c fall goto, X86.Checked M.img M.e (region M.e (X86.readAt M.img) T E stop) a d c fall goto :=
  isolated_checked (readAt_fetch (by rw [img_len]; exact len_ok)) h a d hv

theorem leaves_ok {no : Nat} {fs : List R.Fn} {E : List Nat} (h : leaves no fs E = true) {o : Nat} (ho : o ∈ E) :
    M.e.addr o = M.pc no ∨ M.e.addr o = M.pc M.quit ∨ ∃ f ∈ fs, ∃ G, M.D.fn f = some G ∧ G.own = true ∧ M.e.addr o = M.pc G.entry := by
  have := List.all_eq_true.mp h o ho
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | ⟨⟨f, G⟩, hx, he, hf⟩
  · exact .inl (pc_at (Nat.eq_of_beq_eq_true h)).symm
  · exact .inr (.inl (pc_at (Nat.eq_of_beq_eq_true h)).symm)
  · exact .inr <| .inr ⟨f, hf, G, found hx, List.all_eq_true.mp own_ok _ hx, (pc_at (Nat.eq_of_beq_eq_true he)).symm⟩

theorem search_part : ∃ T, M.Search ops 1 OVER (M.pc (WORK + 72 + 5)) T := by
  have hp := iso (l := searchC) (fun x hx => by simp only [pieces, List.mem_cons, List.mem_append, List.mem_map]; have : ∃ y ∈ searchC, y.p = x.p := ⟨x, hx, rfl⟩; tauto) search_glued search_iso
  exact ⟨region M.e (X86.readAt M.img) searchB searchE _, rfl, region_start hp search_at, region_code hp,
    fun a ⟨o, ho, e⟩ => e ▸ leaves_ok search_leaves ho, part (OVER - FRONT) _ rfl⟩

theorem layout_part : ∃ T, M.Search lops 2 NONE (M.pc (AFTER + 1)) T := by
  have hp := iso (l := layoutC) (fun x hx => by simp only [pieces, List.mem_cons, List.mem_append, List.mem_map]; have : ∃ y ∈ layoutC, y.p = x.p := ⟨x, hx, rfl⟩; tauto) layout_glued layout_iso
  exact ⟨region M.e (X86.readAt M.img) layoutB layoutE _, rfl, region_start hp layout_at, region_code hp,
    fun a ⟨o, ho, e⟩ => e ▸ leaves_ok layout_leaves ho, part (NONE - FRONT) _ rfl⟩

theorem flat4 {α β : Type} {f : α → List β} (hf : ∀ a, (f a).length = 4) : ∀ {l : List α} {k : Nat} {a : α}, l[k]? = some a → ((l.flatMap f).drop (4 * k)).take 4 = f a
  | x :: l, 0, a, h => by
    obtain rfl : x = a := by simpa using h
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (Nat.le_of_eq (hf x).symm), List.take_of_length_le (Nat.le_of_eq (hf x))]
  | x :: l, k + 1, a, h => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (f x).length + 4 * k by rw [hf]; omega, List.drop_length_add_append]
    exact flat4 hf (by simpa using h)

theorem put_items {c : Col} {k : Nat} (h : putCols[k]? = some c) : M.Items (PUTS + 4 * k) (putItems (lay.pl c 0) (wd c) (every c)) := by
  have := after_items.part (k := 4 + 4 * k) (l' := putItems (lay.pl c 0) (wd c) (every c)) (by
    rw [after, ← List.drop_drop]
    exact flat4 (f := fun c => putItems (lay.pl c 0) (wd c) (every c)) (fun _ => rfl) h)
  rwa [← Nat.add_assoc] at this

theorem loader_part : ∃ T, M.Loader R.notLoaded 0 FETCH BAD LIM (M.pc (START + 51 + 1)) T := by
  have hp := iso (l := loaderC) (fun x hx => by simp only [pieces, List.mem_cons, List.mem_append, List.mem_map]; have : ∃ y ∈ loaderC, y.p = x.p := ⟨x, hx, rfl⟩; tauto) loader_glued loader_iso
  refine ⟨region M.e (X86.readAt M.img) loaderB loaderE _, rfl, region_start hp loader_at, region_code hp, ?_, part (FETCH - FRONT) _ rfl, part (BAD - FRONT) _ rfl, by decide⟩
  rintro a ⟨o, ho, rfl⟩
  have := List.all_eq_true.mp loader_leaves o ho
  simp only [Bool.or_eq_true, List.any_eq_true] at this
  rcases this with ((h | h) | h) | ⟨⟨c, k⟩, hx, he⟩
  · exact .inl (pc_at (Nat.eq_of_beq_eq_true h)).symm
  · exact .inr (.inl (pc_at (Nat.eq_of_beq_eq_true h)).symm)
  · exact .inr (.inr (.inl (pc_at (Nat.eq_of_beq_eq_true h)).symm))
  · have hk : putCols[k]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hx
    have hm := List.mem_of_getElem? hk
    refine .inr (.inr (.inr ⟨c, ?_, _, every c, (pc_at (Nat.eq_of_beq_eq_true he)).symm, put_items hk, put_step hm⟩))
    have := (List.mem_filter.mp hm).2
    rw [Bool.and_eq_true] at this
    simpa using this.1

noncomputable def quiet : List R.Fn := apart.choose

theorem whole (hD : Checked D) (hS : ∀ s ∈ sheets, Sheets off len s) : M.Whole ops lops quiet R.notLoaded where
  «ok» := image_ok' hD hS
  text := rfl
  out := rfl
  apart := apart.choose_spec
  noText := by decide +kernel
  parts := by
    obtain ⟨T, hT⟩ := loader_part
    obtain ⟨T', hT'⟩ := search_part
    obtain ⟨T'', hT''⟩ := layout_part
    refine ⟨startAt F, T, workAt F, T', shellAt F, endAt F, T'', F .cover, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · refine {
        areas := part (START - FRONT) _ rfl
        load := part (START + 51 - FRONT) _ rfl
        tail := part (START + 53 - FRONT) _ rfl
        «ok» := fun a ha => ?_
        stack := by decide
        loader := hT
        gate := conv_0 _ (by simp)
        top := conv_0 _ (by simp)
        again := conv_0 _ (by simp)
        retry := part (STOP + 4 - FRONT) _ rfl
        crew := conv_0 _ (by simp)
        pcrew := rfl
        entry := ?_ }
      · simp only [Im.areas, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
      · show M.e.addr (off START) = .ofBitVec (.ofNat 64 (0x400000 + off START))
        exact congrArg Int64.ofBitVec (BitVec.ofNat_add ..).symm
    · exact {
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
        over := part (OVER - FRONT) _ rfl
        retry := part (STOP + 4 - FRONT) _ rfl
        again := conv_0 _ (by simp)
        search := hT'
        pcut := rfl
        psize := rfl
        plast := rfl
        cu := fun f hf m as m' l he i =>
          have h := apart.choose_spec
          (spares_ev h.spare (h.ofRun f (by rcases hf with rfl | rfl <;> decide)) he).1 .cu (by simp) nofun i }
    · exact {
        kid := part (KID - FRONT) _ rfl
        head := part (HEAD - FRONT) _ rfl
        span := part (HEAD + 9 - FRONT) _ rfl
        spanj := rfl
        take := rfl
        no := part (OVER + 1 - FRONT) _ rfl
        fin := part (FIN - FRONT) _ rfl
        say := part (FIN + 3 - FRONT) _ rfl
        leave := part (FIN + 10 - FRONT) _ rfl
        one := part (BAD - FRONT) _ rfl
        runs := conv_1 _ (by simp)
        pruns := rfl }
    · exact ⟨part (CREW - FRONT) _ rfl, conv_2 _ (by simp), rfl⟩
    · refine {
        items := part (AFTER - FRONT) _ rfl
        print := printer_ok
        next := ?_
        exit := after_items.part (k := 0) (l' := exitAt EXIT 0) rfl
        none := part (NONE - FRONT) _ rfl
        report := conv_0 _ (by simp)
        layout := hT'' }
      show M.e.addr (off PRINT) + .ofNat 46 = M.e.addr (off EXIT)
      rw [addr_len, ← place_list.2.1, place_list.2.2]

theorem img_eq : M.img = image := (chain_eq pieces).trans image_ok

end Soulgem.C.Fin
