module

public import Soulgem.Checker.Read.Runs
public import Soulgem.Checker.Read.Decls
public import Soulgem.Theory.Gate.Records

/-! The file: its header, its runs, and the numbers at its end. -/

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m M : Mem} {l : Loc} {ws : List Nat} {f : Src}

def headT : Tm := .obj (.last "meta".toList (.obj
  (.more "exporter".toList (.obj (.more "name".toList .text (.last "version".toList .text)))
  (.more "format".toList (.obj (.last "version".toList .text))
  (.last "lean".toList (.obj (.more "githash".toList .text (.last "version".toList .text))))))))

def formatCode : Version → Nat
  | .v310 => 310
  | .v320 => 320

def words (e : Exp) : Nat → List Nat → Cnd
  | _, [] => .eq (c 0) (c 0)
  | k, w :: ws => .and (.eq (.load .dg (.add e (c k))) (c w)) (words e (k + 1) ws)

/-- The header is read, and cell 147 is the format that it states: the third of its texts, whose length is word 42. -/
def header : Stmt := .set 41 (c 0) ;; gap ;; headT.free.gen Tm.fn? 50 ;; gap ;; lit ['\n'] ;;
  .set 42 (.add (.add (out 0) (.load .dg (.add (out 0) (c 1)))) (c 2)) ;;
  .ite (words (x 42) 0 (5 :: bytes "3.1.0".toList)) (need (.eq (.load .gl (c 147)) (c 310)))
    (need (.and (words (x 42) 0 (5 :: bytes "3.2.0".toList)) (.eq (.load .gl (c 147)) (c 320))))

theorem words_holds {e : Exp} {p : Nat} (he : e.eval m l = p) : ∀ {ws : List Nat} {k}, p + k + ws.length < 2 ^ 64 →
    (words e k ws).holds m l → At (rd m .dg) (p + k) ws
  | [], _, _, _ => trivial
  | w :: ws, k, hk, h => by
    simp only [List.length_cons] at hk
    obtain ⟨h1, h2⟩ := h
    simp only [Cnd.holds, Exp.eval, he, c, Nat.mod_eq_of_lt (show p + k < 2 ^ 64 by omega)] at h1
    exact ⟨h1, words_holds he (k := k + 1) (by omega) h2⟩

theorem at_unique {f : Nat → Nat} : ∀ {a b : List Nat} {p}, At f p a → At f p b → a.length = b.length → a = b
  | [], [], _, _, _, _ => rfl
  | _ :: _, _ :: _, _, h, h', e => by rw [← h.1, ← h'.1, at_unique h.2 h'.2 (by simpa using e)]

/-- A text whose spelling has no escape is spelled as it is. -/
theorem spell_same : ∀ {ds t : List Char}, spell ds = t → '\\' ∉ t → ds = t
  | [], _, h, _ => h
  | ch :: ds, t, h, hn => by
    have e : spell (ch :: ds) = spellChar ch ++ spell ds := rfl
    rw [e] at h; subst h
    rcases spellChar_or ch with q | ⟨t, q⟩ <;> rw [q] at hn ⊢
    · exact congrArg (ch :: ·) (spell_same rfl fun h => hn (List.mem_append_right _ h))
    · exact absurd (by simp) hn

theorem text_is {f : Nat → Nat} {p : Nat} {ds t : List Char} (h : At f p ((bytes (spell ds)).length :: bytes (spell ds)))
    (h' : At f p ((bytes t).length :: bytes t)) (hn : '\\' ∉ t) : ds = t :=
  spell_same (bytes_inj (at_unique h.2 h'.2 (h.1.symm.trans h'.1))) hn

structure Header (M : Mem) (h : List Char) (H : List (String × Json)) : Prop where
  line : '\n' ∉ h
  read : Short.Spells (.obj [("meta", .obj H)]) h
  version : ∃ v, rd M .gl 147 = formatCode v ∧ ∀ ds, (⟨H, ds⟩ : File).version = some v

theorem Enc.any_iff {ms : Ms} {j : Json} (h : Enc f (.any ms) ws j) : ∃ kvs kvs', j = .obj kvs' ∧ EncM f ms ws kvs ∧ kvs'.Perm kvs := by
  cases h with | any h p => exact ⟨_, _, rfl, h, p⟩

theorem head_iff' {j : Json} (h : Enc f headT.free ws j) : ∃ H a b v r, j = .obj [("meta", .obj H)] ∧
    ws = (a.length :: a) ++ ((b.length :: b) ++ (((bytes (spell v)).length :: bytes (spell v)) ++ r)) ∧
    ∀ ds, (⟨H, ds⟩ : File).version = (⟨[("format", .obj [("version", .str (.ofList v))])], ds⟩ : File).version := by
  obtain ⟨_, _, rfl, h0, p0⟩ := h.any_iff
  obtain ⟨_, h1, rfl⟩ := h0.last_iff
  obtain ⟨_, H, rfl, h13, p⟩ := h1.any_iff
  obtain ⟨_, _, e, _, rfl, h2, h3, rfl⟩ := h13.more_iff
  obtain ⟨_, _, t, _, rfl, h4, h5, rfl⟩ := h3.more_iff
  obtain ⟨g, h6, rfl⟩ := h5.last_iff
  rename_i rest
  obtain ⟨_, _, rfl, h7, _⟩ := h2.any_iff
  obtain ⟨_, _, _, _, rfl, h8, h9, rfl⟩ := h7.more_iff
  obtain ⟨_, h10, rfl⟩ := h9.last_iff
  obtain ⟨s1, rfl, rfl⟩ := h8.text_iff
  obtain ⟨s2, rfl, rfl⟩ := h10.text_iff
  obtain ⟨_, _, rfl, h11, p2⟩ := h4.any_iff
  obtain ⟨_, h12, rfl⟩ := h11.last_iff
  obtain ⟨v, rfl, rfl⟩ := h12.text_iff
  refine ⟨H, bytes (spell s1), bytes (spell s2), v, rest, by rw [single_perm p0]; simp only [String.ofList_toList], ?_, fun ds => ?_⟩
  · simp only [List.append_assoc]
  have q := single_perm (p.filter (·.1 = "format"))
  rw [File.version, q, single_perm p2]
  simp [File.version, String.ofList_toList]

theorem header_ok [Procs Pr] (hp : l 40 < high) : Ends Pr k header (fun m' l' => ∃ h H, Has m (l 40) (h ++ ['\n']) ∧
    l' 40 = l 40 + (bytes (h ++ ['\n'])).length ∧ Header m h H ∧ (∀ c i, c ≠ .dg → rd m' c i = rd m c i) ∧ ∀ y, y < 40 → l' y = l y) m l := by
  have hh : high = 2 ^ 31 := rfl
  refine wp_seq (wp_set ?_)
  generalize hl0 : R.set l 41 _ = l0
  have l41 : l0 41 = 0 := by subst hl0; exact set_same
  have lne : ∀ y, y ≠ 41 → l0 y = l y := fun y hy => by subst hl0; exact set_ne hy
  have l40 := lne 40 (by decide)
  have b1 : (bytes ['\n']).length = 1 := bytes_one (by decide)
  have room : ∀ n, n + 1 < high → Room (n + 1) l0 := fun n hn => by constructor <;> omega
  have room := room headT.free.size (by decide)
  refine wp_seq (skips_gap (Step.refl 50 m l0) fun l1 w1 g1 _ S0 => ?_)
  refine wp_seq ((gen_ok (t := headT.free) (by decide)).part S0 (Nat.le_refl _) (room.mono (by omega)) ?_)
  intro m1 l1 cs2 ws ⟨j, ⟨T, nl⟩, E⟩ S _
  refine wp_seq (skips_gap S fun l1 w2 g2 _ S => ?_)
  refine wp_seq (wp_lit S (room.mono (by omega)) fun l2 _ S2 => ?_)
  simp only [List.nil_append] at S2
  obtain ⟨cs1, hc1⟩ : ∃ cs1, cs1 = w1 ++ cs2 ++ w2 := ⟨_, rfl⟩
  rw [← hc1] at S2
  have nl : '\n' ∉ cs1 := by simp [hc1, nl, g1.2, g2.2]
  obtain ⟨H, a, b, v, r, rfl, hw, hv⟩ := head_iff' E
  have g147 : rd m1 .gl 147 = rd m .gl 147 := S2.mem _ _ (.inl (by decide))
  have out := S2.out
  have top := S2.top
  have big := S2.size.2
  rw [l41, hw] at out
  rw [l41, hw] at top
  simp only [List.length_append, List.length_cons] at top
  obtain ⟨o1, o2⟩ := at_append.mp out
  obtain ⟨o2, o3⟩ := at_append.mp o2
  obtain ⟨o3, -⟩ := at_append.mp o3
  have ea : rd m1 .dg 0 = a.length := o1.1
  have eb : rd m1 .dg (a.length + 1) = b.length := by have := o2.1; rwa [Nat.zero_add] at this
  have big : a.length + 1 + (b.length + 1) < 2 ^ 33 := by
    have := (room.mono (Nat.le_refl _)).top; omega
  refine wp_seq (wp_set ?_)
  have e42 : (Exp.add (.add (Reader.out 0) (.load .dg (.add (Reader.out 0) (c 1)))) (c 2)).eval m1 l2 = a.length + 1 + (b.length + 1) := by
    simp only [Exp.eval, Reader.out, c, ea, Nat.mod_eq_of_lt (show a.length + 1 < 2 ^ 64 by omega), eb]; omega
  rw [e42]
  generalize hl3 : R.set l2 42 _ = l3
  have l42 : l3 42 = a.length + 1 + (b.length + 1) := by subst hl3; exact set_same
  have l3ne : ∀ y, y ≠ 42 → l3 y = l2 y := fun y hy => by subst hl3; exact set_ne hy
  simp only [Nat.zero_add, List.length_cons] at o3
  have is {t : List Char} (ht : (words (Reader.x 42) 0 (5 :: bytes t)).holds m1 l3) (h5 : (bytes t).length = 5) (hn : '\\' ∉ t) : v = t := by
    refine text_is o3 ?_ hn
    rw [h5]
    exact words_holds (e := Reader.x 42) (k := 0) l42 (by simp only [List.length_cons, h5]; omega) ht
  have fin (w : Version) (hc : rd m .gl 147 = formatCode w) (hv : ∀ ds, (⟨H, ds⟩ : File).version = some w) : ∃ h H, Has m (l 40) (h ++ ['\n']) ∧
      l3 40 = l 40 + (bytes (h ++ ['\n'])).length ∧ Header m h H ∧ (∀ c i, c ≠ .dg → rd m1 c i = rd m c i) ∧ ∀ y, y < 40 → l3 y = l y := by
    refine ⟨cs1, H, l40 ▸ S2.text, l40 ▸ (l3ne 40 (by decide)).trans S2.pos, ⟨nl, hc1 ▸ .pad g1.1 T g2.1, _, hc, hv⟩, fun c i h => S2.mem c i (.inl h), fun y hy =>
      (l3ne y (by omega)).trans ((S2.loc y (.inl (by omega))).trans (lne y (by omega)))⟩
  refine wp_ite (fun g => wp_need fun g1 => fin .v310 (g147.symm.trans g1) fun ds => ?_) fun g => wp_need fun ⟨g0, g1⟩ => fin .v320 (g147.symm.trans g1) fun ds => ?_
  · rw [hv, is g (by decide) (by decide)]; simp [File.version, String.ofList_toList]
  · rw [hv, is g0 (by decide) (by decide)]; simp [File.version, String.ofList_toList]

def tables : Stmt := need (.and (.and (.and (.eq (.load .nm (c 0)) (c 0)) (.and (.eq (nameRow (c 0)) (c 0)) (.eq (nameTo (c 1)) (c 1)))) (.eq (.load .gd (c 1)) (c 0)))
  (.and (.and (.lt (.load .gl (c 144)) (c (2 ^ 30))) (.lt (.load .gl (c 145)) (c (2 ^ 28))))
  (.and (.and (.lt (.load .gl (c 146)) (c (2 ^ 29 - 1))) (.lt (c 0) (.load .gl (c 35))))
    (.eq (.load .gd (.add (.shl 3 (.load .gl (c 146))) (c 1))) (.load .gl (c 145))))))

structure Tables (M : Mem) : Prop where
  name : rd M .nm 0 = 0 ∧ nameAt M 0 = 0 ∧ namesTo M 1 = 1
  first : gdAt M 0 1 = 0
  small : lastName M < 2 ^ 30 ∧ constCount M < 2 ^ 28 ∧ declCount M < 2 ^ 29 - 1
  level : 0 < levelCount M
  last : gdAt M (declCount M) 1 = constCount M

theorem tables_ok : Ends Pr k tables (fun m' l' => m' = m ∧ l' = l ∧ Tables m) m l := by
  refine wp_need fun ⟨⟨⟨g1, g0, g0'⟩, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, g7⟩ => ⟨rfl, rfl,
    ⟨g1, (nameNo_eval (m := m) (l := l) (e := c 0) (v := 0) rfl).2 ▸ g0, nameTo_eval (m := m) (l := l) (e := c 1) (v := 1) rfl (by decide) ▸ g0'⟩, g2, ⟨g3, g4, g5⟩, g6, ?_⟩
  have g5 : declCount m < 2 ^ 29 - 1 := g5
  have g7 : rd m .gd ((declCount m * 2 ^ 3 % 2 ^ 64 + 1) % 2 ^ 64) = constCount m := g7
  rwa [Nat.mod_eq_of_lt (a := declCount m * 2 ^ 3) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm] at g7

theorem Tables.anonymous (T : Tables M) : nameOf M 0 = .anonymous := by rw [nameOf]; simp [T.name.1]

theorem Tables.start (T : Tables M) : Agree M ⟨0, 0, 1, 1, 0⟩ {} where
  few := by simp
  dense v := by simp
  old v hv := absurd hv (Nat.not_lt_zero v)
  used e he := absurd he (Nat.not_lt_zero e)
  names := by
    obtain ⟨-, h0, h1⟩ := T.name
    have e : ∀ v : Nat, ({(0, .anonymous)} : Std.HashMap Nat Name)[v]? = if v = 0 then some .anonymous else none := fun v => by
      rw [Std.HashMap.singleton_eq_insert, Std.HashMap.getElem?_insert]
      by_cases h : v = 0
      · subst h; simp
      · simp [h, show ¬ 0 = v from fun e => h e.symm]
    refine ⟨fun v => ?_, fun v hv _ => ?_, fun i hi h0 => ?_, ?_⟩
    · show ({(0, .anonymous)} : Std.HashMap Nat Name)[v]?.isSome ↔ v < 1
      rw [e]; split
      · simp; omega
      · simp; omega
    · obtain rfl : v = 0 := by simpa using hv
      exact ⟨by simp only [h0, h1]; decide, by rw [h0, T.anonymous]; exact (e 0).trans rfl⟩
    · simp only [h1] at hi; omega
    · simp only [h1]; omega
  levels v := by
    show ({(0, .zero)} : Std.HashMap Nat RawLevel)[v]? = _
    rw [Std.HashMap.singleton_eq_insert, Std.HashMap.getElem?_insert]
    by_cases h : v = 0
    · subst h; simp [levelOf_zero]
    · simp [h, show ¬ 0 = v from fun e => h e.symm]
  bounds := ⟨Nat.one_pos, T.level, by decide⟩
  levelsOk i hi h0 := absurd hi (by simp only; omega)
  decls := ⟨fun _ => .bvar 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem nameWf_of {i : Nat} (h : NameOk M i) : NameWf M i := ⟨h.2, h.1.symm⟩

theorem levelWf_of {i : Nat} (h : LevelOk M i) : LevelWf M i := by
  unfold LevelWf; dsimp only
  split
  · exact h.1 ‹_›
  · next h1 => exact ⟨h.2.1 h1, fun h0 => h.2.2.1 (by omega)⟩

theorem find_run {F : Nat → Nat} (h0 : F 0 = 0) {r : Nat} (r0 : 0 < r) : ∀ n, r ≤ F n → ∃ k < n, F k < r ∧ r ≤ F (k + 1)
  | 0, h => by omega
  | n + 1, h => by
    by_cases q : r ≤ F n
    · obtain ⟨k, h1, h2⟩ := find_run h0 r0 n q; exact ⟨k, by omega, h2⟩
    · exact ⟨n, by omega, by omega, h⟩

theorem perm_of_back {α : Type} {g : Nat → α} {row line : Nat → Nat} {n : Nat} (h : ∀ i < n, line i < n ∧ row (line i) = i) :
    ((List.range n).map fun k => g (row k)).Perm ((List.range n).map g) := by
  have nd : ((List.range n).map line).Nodup := List.pairwise_map.mpr <| List.nodup_range.imp_of_mem fun ha hb ne e =>
    ne (by rw [← (h _ (List.mem_range.mp ha)).2, e, (h _ (List.mem_range.mp hb)).2])
  have sub : ((List.range n).map line) ⊆ List.range n := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact List.mem_range.mpr (h i (List.mem_range.mp hi)).1
  have p : ((List.range n).map line).Perm (List.range n) := (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun a => ⟨@sub a, fun ha =>
    Classical.byContradiction fun no => by
      have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨no, nd⟩) (List.cons_subset.mpr ⟨ha, sub⟩)
      simp at this; omega⟩
  have e : (List.range n).map g = ((List.range n).map line).map fun k => g (row k) := by
    rw [List.map_map]; exact List.map_congr_left fun i hi => by simp [(h i (List.mem_range.mp hi)).2]
  rw [e]; exact (p.map _).symm

/-- The rows from `p` to `q` are declarations before `q`, each its own. -/
structure Placed (M : Mem) (p q : Nat) : Prop where
  le : p ≤ q
  back : ∀ i, p ≤ i → i < q → lineAt M i < q ∧ rowAt M (lineAt M i) = i

theorem Placed.mono {p : Nat → Nat} {r : Nat} (h : ∀ k < r, Placed M (p k) (p (k + 1))) : ∀ j k, k + j = r → p k ≤ p r
  | 0, _, rfl => Nat.le_refl _
  | j + 1, k, e => Nat.le_trans (h k (by omega)).le (Placed.mono h j (k + 1) (by omega))

theorem Placed.all {p : Nat → Nat} {r : Nat} (h : ∀ k < r, Placed M (p k) (p (k + 1))) (h0 : p 0 = 0) (i : Nat) (hi : i < p r) :
    lineAt M i < p r ∧ rowAt M (lineAt M i) = i := by
  obtain ⟨k, h1, h2, h3⟩ := find_run h0 (Nat.succ_pos i) r hi
  obtain ⟨h4, h5⟩ := (h k h1).back i (by omega) h3
  exact ⟨Nat.lt_of_lt_of_le h4 (Placed.mono h (r - (k + 1)) _ (by omega)), h5⟩

/-- The text `h`, a new line and then the runs is a file with the declarations of the cells, in some order. `τ` is the state after the last
line; what each run established holds of it. -/
structure FileRead (M : Mem) (h : List Char) (s : Nat → List Char) (X : Nat → State → Prop) (p : Nat → Point) (m : Nat → Mem) (r : Nat) (f : File)
    (w : Nat → Tree) (τ : State) : Prop where
  read : ∃ g, Short.Denotes (enc (h ++ '\n' :: (List.range r).flatMap s)) g ∧ g.header = f.header ∧ g.decls.Perm f.decls
  version : ∃ v, rd M .gl 147 = formatCode v ∧ f.version = some v
  rows : Stores M w f.decls
  agree : Agree M (p r) τ
  few : ∀ k ≤ r, (p k).decl ≤ declCount M
  proof : ∀ i < declCount M, ∀ v, Cites M i v → τ.terms[v]? = some (w v)
  old : ∀ e < rd M .gl 36, ∃ t, Held M e t
  deep : Deep M
  own : ∀ k < r, ∃ σ υ σ₀, Ren (cells M) σ₀ σ ∧ Agree M (p k) σ ∧ RunRead M (p k) (p (k + 1)) (s k) σ υ (m k) ∧ X k υ ∧ υ.Le τ

/-- If the header, the numbers and every run pass, the bytes are a file of the format. -/
theorem file_ok {h : List Char} {H : List (String × Json)} {p : Nat → Point} {s : Nat → List Char} {X : Nat → State → Prop} {m : Nat → Mem} {r : Nat}
    (hh : Header M h H) (T : Tables M) (h0 : p 0 = ⟨0, 0, 1, 1, 0⟩)
    (runs : ∀ k < r, ∀ σ, Agree M (p k) σ → ∃ τ, RunRead M (p k) (p (k + 1)) (s k) σ τ (m k) ∧ X k τ)
    (hr : namesTo M (p r).name = lastName M + 1 ∧ (p r).level = levelCount M ∧ (p r).decl = declCount M ∧ (p r).frozen = rd M .gl 36)
    (placed : ∀ k < r, ∀ υ, X k υ → Placed M (p k).decl (p (k + 1)).decl) :
    ∃ f w τ, FileRead M h s X p m r f w τ := by
  obtain ⟨τ, τ₀, -, h1, R₀, h2, h3⟩ := runs_ok runs (h0 ▸ T.start) Ren.start
  obtain ⟨v, v1, v2⟩ := hh.version
  obtain ⟨w, d1, d2, d3⟩ := h2.decls
  have placed : ∀ k < r, Placed M (p k).decl (p (k + 1)).decl := fun k hk => let ⟨_, υ, _, _, _, _, x, _⟩ := h3 k hk; placed k hk υ x
  have back := Placed.all (p := fun k => (p k).decl) placed (by rw [h0])
  rw [hr.2.2.1] at d1 d2 d3 back
  refine ⟨⟨H, (List.range (declCount M)).map (declOf M w)⟩, w, τ, ⟨⟨H, τ₀.decls.toList⟩, ?_, rfl, R₀.decls ▸ d1 ▸ perm_of_back back⟩, ⟨v, v1, v2 _⟩, ?_, h2,
    fun k hk => hr.2.2.1 ▸ Placed.mono (p := fun k => (p k).decl) placed (r - k) k (by omega), fun i hi => (back i hi).2 ▸ d3 _ (back i hi).1, fun e he => ?_, fun i hi => ?_, h3⟩
  · exact Short.denotes_iff.mpr ⟨.ofList _, h, _, τ₀, by rw [String.toByteArray_ofList, List.utf8Encode_eq_toByteArray, List.data_toByteArray]; rfl,
      by rw [String.toList_ofList, lines_line hh.line], hh.read, h1, rfl⟩
  · exact ⟨T.anonymous, fun i a b => nameWf_of (h2.names.valid i (by omega) (by omega)),
      fun i a b => levelWf_of (h2.levelsOk i (by omega) (by omega)), rfl, fun i hi => (back i hi).2 ▸ d2 _ (back i hi).1, T.first, T.last, T.small⟩
  · have small := h2.few.2
    obtain ⟨v, e1, e2, rfl⟩ := h2.used e (hr.2.2.2 ▸ he)
    obtain ⟨t, -, ht⟩ := h2.old v e1 e2 (by rw [hr.2.2.2] at small; omega)
    exact ⟨t, ht⟩
  · by_cases h0 : i = 0
    · subst h0; rw [levelOf_zero]; exact Nat.zero_le _
    · exact (h2.levelsOk i (hr.2.1 ▸ hi) h0).2.2.2

end Soulgem.Reader
