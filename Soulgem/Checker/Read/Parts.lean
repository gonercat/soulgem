module

public import Soulgem.Checker.Read.Masks
public import Soulgem.Checker.Gate.Rows

@[expose] public section

namespace Soulgem.Reader

open R Json

def frozenCols : List Col := meaningCols ++ [.rb, .rc, .gc, .gd, .gr]

def NameOk (m : Mem) (i : Nat) : Prop := (rd m .nm (4 * i) = 1 ∧
    (String.fromUTF8? ⟨(bytesOf m (rd m .nm (4 * i + 2)) (rd m .nm (4 * i + 3))).toArray⟩).isSome ∨ rd m .nm (4 * i) = 2) ∧
  rd m .nm (4 * i + 1) < i

def LevelOk (m : Mem) (i : Nat) : Prop := (rd m .rl i / 2 ^ 62 = 1 → left (rd m .rl i) ≤ lastName m) ∧
  (rd m .rl i / 2 ^ 62 ≠ 1 → left (rd m .rl i) < i) ∧ (2 ≤ rd m .rl i / 2 ^ 62 → right (rd m .rl i) < i) ∧
  (levelOf m i).depth ≤ rd m .dp i

structure Like (M m : Mem) : Prop where
  kept : ∀ c ∈ frozenCols, ∀ i, rd m c i = rd M c i
  rl : ∀ i < levelCount M, rd m .rl i = rd M .rl i
  dp : ∀ i < levelCount M, rd m .dp i = rd M .dp i
  gl : ∀ i ∈ fileCounters, rd m .gl i = rd M .gl i
  low : ∀ i < 2 ^ 30, rd m .nd i = rd M .nd i ∧ rd m .mk i = rd M .mk i

theorem Like.symm {M m : Mem} (h : Like M m) : Like m M :=
  ⟨fun c hc i => (h.kept c hc i).symm, fun i hi => (h.rl i (by rw [levelCount, h.gl 35 (by decide)] at hi; exact hi)).symm, fun i hi => (h.dp i (by rw [levelCount, h.gl 35 (by decide)] at hi; exact hi)).symm, fun i hi => (h.gl i hi).symm, fun i hi => ⟨(h.low i hi).1.symm, (h.low i hi).2.symm⟩⟩

theorem Like.toKept {M m : Mem} (h : Like M m) : Fixes M m :=
  ⟨fun c hc => h.kept c (List.mem_append_left _ hc), h.gl 144 (by decide), h.rl, h.dp, Nat.le_of_eq (h.gl 35 (by decide)).symm⟩

theorem Like.held {M m : Mem} (h : Like M m) {e : Nat} {t : Tree} (he : e < 2 ^ 30) (ht : Held M e t) : Held m e t :=
  ht.move h.toKept fun i hi => h.toKept.cells_low (by omega) (h.low i (by omega))

theorem Like.frozen {M m : Mem} (h : Like M m) (v : Nat) : (Frozen m v ↔ Frozen M v) ∧ placeOf m v = placeOf M v := by
  simp only [Frozen, placeOf, Reader.frozen, place, c, Cnd.holds, Exp.eval, h.kept .rb (by decide),
    h.kept .rc (by decide), and_self]

def cells (m : Mem) : Nat → Nat := (src m).cell

theorem Like.cells {M m : Mem} (h : Like M m) : cells m = cells M := funext fun _ => h.kept .rc (by decide) _

theorem Like.trans {M m m' : Mem} (h' : Like m m') (h : Like M m) : Like M m' :=
  ⟨fun c hc i => (h'.kept c hc i).trans (h.kept c hc i), fun i hi => (h'.rl i (by rw [levelCount, h.gl 35 (by decide)]; exact hi)).trans (h.rl i hi), fun i hi => (h'.dp i (by rw [levelCount, h.gl 35 (by decide)]; exact hi)).trans (h.dp i hi), fun i hi => (h'.gl i hi).trans (h.gl i hi),
    fun i hi => ⟨(h'.low i hi).1.trans (h.low i hi).1, (h'.low i hi).2.trans (h.low i hi).2⟩⟩

theorem Like.trans' {M m m' : Mem} (h : Like M m) (h1 : ∀ c ∈ .dp :: .rl :: frozenCols, ∀ i, rd m' c i = rd m c i)
    (h2 : ∀ i ∈ fileCounters, rd m' .gl i = rd m .gl i) (h3 : ∀ i < 2 ^ 30, rd m' .nd i = rd m .nd i ∧ rd m' .mk i = rd m .mk i) :
    Like M m' := Like.trans ⟨fun c hc => h1 c (.tail _ (.tail _ hc)), fun i _ => h1 .rl (by decide) i, fun i _ => h1 .dp (by decide) i, h2, h3⟩ h

theorem Nodes.like {m0 m : Mem} {l : Loc} {F n0 : Nat} {τ : State} (N : Nodes m0 m l F n0 τ) : Like m0 m :=
  ⟨fun c hc => N.kept c ((by decide : ∀ c ∈ frozenCols, c ∉ written) c hc), fun i _ => N.kept .rl (by decide) i, fun i _ => N.kept .dp (by decide) i,
    fun i _ => N.kept .gl (by decide) i, N.low⟩

/-! Bit `NAME + v` of `rb` is set if name `v` of the file has a row of its own, and the place of that bit is the row number. If an
earlier line has the same name, name `v` shares the row of that one: cell `2 ^ 31 + v` of `nm` has the distance between the two. -/

/-- The numbers of nodes are below it. -/
def NAME : Nat := 2 ^ 33

def nameTo (v : Exp) : Exp := place (.add (c NAME) v)
def nameNo (v : Exp) : Exp := .sub (.add (c NAME) v) (.load .nm (.add (c (2 ^ 31)) v))
def nameRow (v : Exp) : Exp := place (nameNo v)
/-- How many rows the names before `v` have. -/
def namesTo (m : Mem) (v : Nat) : Nat := placeOf m (NAME + v)
def firstOf (m : Mem) (v : Nat) : Nat := (nameNo (.lit v)).eval m fun _ => 0
def HasRow (m : Mem) (v : Nat) : Prop := Frozen m (firstOf m v)
def nameAt (m : Mem) (v : Nat) : Nat := placeOf m (firstOf m v)

theorem nameTo_eval {m : Mem} {l : Loc} {e : Exp} {v : Nat} (h : e.eval m l = v) (hv : v < 2 ^ 32) : (nameTo e).eval m l = namesTo m v := by
  have q : (Exp.add (c NAME) e).eval m l = NAME + v := by simp only [c, Exp.eval, h, NAME]; omega
  rw [nameTo, place_eval, q]; rfl

theorem nameNo_eval {m : Mem} {l : Loc} {e : Exp} {v : Nat} (h : e.eval m l = v) :
    ((frozen (nameNo e)).holds m l ↔ HasRow m v) ∧ (nameRow e).eval m l = nameAt m v := by
  have q : (nameNo e).eval m l = firstOf m v := by simp only [firstOf, nameNo, c, Exp.eval, h]
  exact ⟨frozen_holds.trans (by rw [q]; rfl), by rw [nameRow, place_eval, q]; rfl⟩

theorem Like.nameAt {M m : Mem} (h : Like M m) (v : Nat) : (HasRow m v ↔ HasRow M v) ∧ nameAt m v = nameAt M v := by
  have e : firstOf m v = firstOf M v := by simp only [firstOf, nameNo, c, Exp.eval, h.kept .nm (by decide)]
  rw [HasRow, HasRow, Reader.nameAt, Reader.nameAt, e]; exact h.frozen _

theorem Like.namesTo {M m : Mem} (h : Like M m) (v : Nat) : namesTo m v = namesTo M v := (h.frozen _).2

structure Names (M : Mem) (N : Std.HashMap Nat Name) (n : Nat) : Prop where
  some_ : ∀ v, N[v]?.isSome ↔ v < n
  row : ∀ v < n, HasRow M v → nameAt M v < namesTo M n ∧ N[v]? = some (nameOf M (nameAt M v))
  valid : ∀ i < namesTo M n, i ≠ 0 → NameOk M i
  few : (0 < n ∧ n ≤ 2 ^ 31) ∧ namesTo M n ≤ n ∧ namesTo M n ≤ lastName M + 1

theorem Names.next {M : Mem} {N : Std.HashMap Nat Name} {n : Nat} {T : Name} (H : Names M N n) (hn : n < 2 ^ 31)
    (h1 : HasRow M n → nameAt M n < namesTo M (n + 1) ∧ nameOf M (nameAt M n) = T)
    (h2 : namesTo M (n + 1) = namesTo M n ∨ namesTo M (n + 1) = namesTo M n + 1 ∧ namesTo M n ≤ lastName M ∧ NameOk M (namesTo M n)) :
    Names M (N.insert n T) (n + 1) := by
  have few := H.few
  have le : namesTo M n ≤ namesTo M (n + 1) := by omega
  refine ⟨fun v => ?_, fun v hv hr => ?_, fun i hi h0 => ?_, by omega⟩
  · rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq]
    split
    · simp; omega
    · rw [H.some_]; omega
  · rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq]
    by_cases e : n = v
    · subst e
      obtain ⟨h3, h4⟩ := h1 hr
      simp [h3, h4]
    · have := H.row v (by omega) hr
      simp only [e, ite_false]; exact ⟨by omega, this.2⟩
  · by_cases e : i < namesTo M n
    · exact H.valid i e h0
    · rcases h2 with h1 | ⟨h1, _, h2⟩
      · omega
      · rw [show i = namesTo M n by omega]; exact h2

theorem Names.like {M m : Mem} {N : Std.HashMap Nat Name} {n : Nat} (L : Like M m) (H : Names M N n) : Names m N n := by
  refine ⟨H.some_, fun v hv hr => ?_, fun i hi h0 => ?_, ?_⟩
  · rw [(L.nameAt v).2, L.namesTo, L.toKept.name]; exact H.row v hv ((L.nameAt v).1.mp hr)
  · simpa only [NameOk, bytesOf, L.kept .nm (by decide), L.kept .nb (by decide)] using H.valid i (L.namesTo n ▸ hi) h0
  · rw [L.namesTo, show lastName m = lastName M from L.gl 144 (by decide)]; exact H.few

/-! The records stand in an order in which each uses only earlier ones. Cell 6 of place `k` has the row of declaration `k` of the file; cell 7 of
row `i` has twice the number of its declaration, plus a mark for the gate. -/

def rowAt (M : Mem) (k : Nat) : Nat := gdAt M k 6
def lineAt (M : Mem) (i : Nat) : Nat := gdAt M i 7 / 2

def Declared (M : Mem) (τ : State) (n : Nat) : Prop := ∃ w, τ.decls.toList = (List.range n).map (fun k => declOf M w (rowAt M k)) ∧
  (∀ k < n, DeclWf M (rowAt M k)) ∧ ∀ k < n, ∀ v, Cites M (rowAt M k) v → τ.terms[v]? = some (w v)

structure Good (M m0 : Mem) (F n0 : Nat) (τ : State) (m : Mem) (l : Loc) : Prop where
  nodes : Nodes m0 m l F n0 τ
  names : Names m0 τ.names (l 33)
  levels : ∀ v, τ.levels[v]? = if v < l 26 then some (levelOf m0 v) else none
  bounds : 0 < l 26 ∧ l 26 ≤ levelCount m0 ∧ l 26 ≤ 2 ^ 31
  levelsOk : ∀ i < l 26, i ≠ 0 → LevelOk m0 i
  decls : Declared M τ (l 25)
  like : Like M m0

def Body (t : Tm) (s : Stmt) : Prop := ∀ {Pr k M m0 F n0 τ m l ws j}, Enc (src m) t ws j → At (rd m .dg) 0 ws →
  Good M m0 F n0 τ m l → Ends Pr k s (fun m' l' => ∃ τ', Short.readLine τ j = some τ' ∧ Good M m0 F n0 τ' m' l' ∧
    ∀ y, y < 26 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 ∨ y = 40 → l' y = l y) m l

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' : Mem} {l l' : Loc} {F n0 : Nat} {τ : State} {f : Src} {ws : List Nat} {M : Mem}

theorem Enc.num_iff {j} (h : Enc f .num ws j) : ∃ w : Nat, ws = [w] ∧ j = .num w ∧ w < 2 ^ 32 := by
  cases h with | num h => exact ⟨_, rfl, rfl, h⟩

theorem EncM.last_iff {k t kvs} (h : EncM f (.last k t) ws kvs) : ∃ j, Enc f t ws j ∧ kvs = [(.ofList k, j)] := by
  cases h with | last h => exact ⟨_, h, rfl⟩

theorem EncM.more_iff {k t ms kvs} (h : EncM f (.more k t ms) ws kvs) :
    ∃ ws' us j js, ws = ws' ++ us ∧ Enc f t ws' j ∧ EncM f ms us js ∧ kvs = (.ofList k, j) :: js := by
  cases h with | more h h' => exact ⟨_, _, _, _, rfl, h, h', rfl⟩

theorem Enc.obj_iff {ms j} (h : Enc f (.obj ms) ws j) : ∃ kvs, j = .obj kvs ∧ EncM f ms ws kvs := by
  cases h with | obj h => exact ⟨_, rfl, h⟩

def infoNames : List String := ["default", "implicit", "strictImplicit", "instImplicit"]
def infos : Tm := .one (infoNames.map (.str ·.toList))
def flag : Tm := .one [.bool true, .bool false]

theorem infos_iff {j} (h : Enc f infos ws j) : ∃ w s, ws = [w] ∧ j = .str s ∧ s ∈ infoNames := by
  cases h with
  | @one cs i c h =>
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp h
    have hi : i < 4 := hi
    refine ⟨_, infoNames[i], rfl, ?_, List.getElem_mem _⟩
    rw [← h]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [Fixed.json, infoNames]

theorem flag_iff {j} (h : Enc f flag ws j) : ∃ w b, ws = [w] ∧ j = .bool b := by
  cases h with
  | @one cs i c h =>
    obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp h
    have hi : i < 2 := hi
    match i, hi with
    | 0, _ => exact ⟨_, true, rfl, by rw [← h]; rfl⟩
    | 1, _ => exact ⟨_, false, rfl, by rw [← h]; rfl⟩

def appT : Tm := .obj (.more "app".toList (.obj (.more "arg".toList .num (.last "fn".toList .num)))
  (.last "ie".toList .num))
def binderT : Tm := .obj (.more "binderInfo".toList infos (.more "body".toList .num
  (.more "name".toList .num (.last "type".toList .num))))
def piT : Tm := .obj (.more "forallE".toList binderT (.last "ie".toList .num))
def lamT : Tm := .obj (.more "ie".toList .num (.last "lam".toList binderT))
def letT : Tm := .obj (.more "ie".toList .num (.last "letE".toList (.obj (.more "body".toList .num
  (.more "name".toList .num (.more "nondep".toList flag (.more "type".toList .num (.last "value".toList .num))))))))
def projT : Tm := .obj (.more "ie".toList .num (.last "proj".toList (.obj (.more "idx".toList .num
  (.more "struct".toList .num (.last "typeName".toList .num))))))

def nd : Exp := .load .nd (x 39)
def isNext (id : Nat) : Cnd := .eq (out id) (.add (x 30) (x 31))
def known (n : Nat) : Cnd := .lt (out n) (x 33)
def named (v : Exp) : Cnd := .and (.lt v (x 33)) (frozen (nameNo v))

def pairWord (kind : Nat) : Exp := .add (c (kind * 2 ^ 62)) (.add (.shl 31 (x 37)) (x 38))

def pair (kind id a b : Nat) (names : Cnd) : Stmt :=
  need (.and (isNext id) names) ;; child 37 (out a) ;; child 38 (out b) ;; pairMask kind ;;
  settle (.and (.eq nd (pairWord kind)) (.and (.lt (x 37) (x 39)) (.lt (x 38) (x 39))))
    (.store .nd up (pairWord kind)) (x 43)

def rowE : Exp := .mul (.low 31 (.shr 27 nd)) (c 3)
def cell (col : Col) (i : Exp) (j : Nat) : Exp := .load col (.add i (c j))
def newRow : Exp := .mul (x 31) (c 3)

def letB : Stmt :=
  need (.and (isNext 0) (known 2)) ;; child 36 (out 4) ;; child 37 (out 5) ;; child 38 (out 1) ;; letMask ;;
  settle (.and (.eq (.shr 58 nd) (c 51)) (.and (.and (.eq (cell .lt rowE 0) (x 36)) (.lt (x 36) (x 39)))
      (.and (.and (.eq (cell .lt rowE 1) (x 37)) (.lt (x 37) (x 39))) (.and (.eq (cell .lt rowE 2) (x 38)) (.lt (x 38) (x 39))))))
    (.store .nd up (.add (c (51 * 2 ^ 58)) (.shl 27 (x 31))) ;; .store .wt (.add newRow (c 0)) (x 36) ;;
      .store .wt (.add newRow (c 1)) (x 37) ;; .store .wt (.add newRow (c 2)) (x 38))
    (x 43)

def projB : Stmt :=
  need (.and (isNext 0) (named (out 3))) ;; .set 36 (nameRow (out 3)) ;; child 37 (out 2) ;;
  settle (.and (.eq (.shr 58 nd) (c 52)) (.and (.eq (cell .jt rowE 0) (x 36))
      (.and (.eq (cell .jt rowE 1) (out 1)) (.and (.eq (cell .jt rowE 2) (x 37)) (.lt (x 37) (x 39))))))
    (.store .nd up (.add (c (52 * 2 ^ 58)) (.shl 27 (x 31))) ;; .store .jw (.add newRow (c 0)) (x 36) ;;
      .store .jw (.add newRow (c 1)) (out 1) ;; .store .jw (.add newRow (c 2)) (x 37))
    (mk 37)

def State.put (τ : State) (i : Nat) (T : Tree) : State := { τ with terms := τ.terms.insert i T }

theorem Declared.put {T : Tree} {i n : Nat} (h : Declared M τ n) (hi : τ.terms[i]? = none) : Declared M (State.put τ i T) n := by
  obtain ⟨w, h1, h2, h3⟩ := h
  refine ⟨w, h1, h2, fun j hj v hv => ?_⟩
  show (τ.terms.insert i T)[_]? = _
  rw [Std.HashMap.getElem?_insert]
  by_cases e : i = v
  · have := h3 j hj v hv; rw [← e, hi] at this; cases this
  · simpa [e] using h3 j hj v hv

theorem Good.put {T : Tree} {i : Nat} (G : Good M m0 F n0 τ m l) (N : Nodes m0 m' l' F n0 (State.put τ i T))
    (hi : τ.terms[i]? = none) (h : l' 33 = l 33 ∧ l' 26 = l 26 ∧ l' 25 = l 25) : Good M m0 F n0 (State.put τ i T) m' l' :=
  ⟨N, h.1 ▸ G.names, h.2.1 ▸ G.levels, h.2.1 ▸ G.bounds, h.2.1 ▸ G.levelsOk,
    h.2.2 ▸ G.decls.put hi, G.like⟩

theorem Good.name_le (G : Good M m0 F n0 τ m l) {v : Nat} (h : v < l 33) (hr : HasRow m v) : nameAt m v ≤ lastName m ∧ nameAt m v < 2 ^ 31 := by
  have H := G.names.like G.nodes.like
  have := H.few; have := (H.row v h hr).1; omega

theorem Good.level_lt (G : Good M m0 F n0 τ m l) {v : Nat} (h : v < l 26) : v < levelCount m := by
  have := G.bounds.2; have e : levelCount m = levelCount m0 := G.nodes.kept .gl (by decide) _; omega

theorem Good.name (G : Good M m0 F n0 τ m l) {v : Nat} (h : v < l 33) (hr : HasRow m v) : τ.names[v]? = some (nameOf m (nameAt m v)) :=
  ((G.names.like G.nodes.like).row v h hr).2

theorem Good.name_some (G : Good M m0 F n0 τ m l) {v : Nat} (h : v < l 33) : ∃ T, τ.names[v]? = some T :=
  Option.isSome_iff_exists.mp ((G.names.some_ v).mpr h)

theorem line_put {i : Nat} {T : Tree} {key : String} {v : Json} (hk : key ∉ ["in", "il", "ie"])
    (hT : Short.readTerm τ key v = some T) (hi : τ.terms[i]? = none) :
    Short.readLine τ (.obj [("ie", .num i), (key, v)]) = some (State.put τ i T) ∧
    Short.readLine τ (.obj [(key, v), ("ie", .num i)]) = some (State.put τ i T) := by
  have hi : i ∉ τ.terms := fun h => by have := Std.HashMap.isSome_getElem?_iff_mem.mpr h; rw [hi] at this; cases this
  constructor <;> simp [Short.readLine, Short.define, hk, hT, Json.nat?, hi, State.put]

theorem Nodes.free (N : Nodes m0 m l F n0 τ) : τ.terms[F + l 31]? = none := by
  have := N.dense (F + l 31)
  rw [← Option.not_isSome_iff_eq_none, this]; omega

theorem isNext_iff (N : Nodes m0 m l F n0 τ) {id : Nat} (h : (isNext id).holds m l) : rd m .dg id = F + l 31 := by
  have := N.few; have := N.first
  have h : rd m .dg id = (l 30 + l 31) % 2 ^ 64 := h
  omega

theorem pair_word {kind a b : Nat} (hk : kind < 3) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    let w := (kind * 2 ^ 62 + (a * 2 ^ 31 % 2 ^ 64 + b) % 2 ^ 64) % 2 ^ 64
    w / 2 ^ 62 = kind ∧ left w = a ∧ right w = b := by
  simp only [left, right]; omega

theorem pair_reps {t kind a b : Nat} {X Y : Tree} (note : Noted (rd m .mk t) (pairTree kind X Y)) (hk : kind < 3) (hw : rd m .nd t / 2 ^ 62 = kind)
    (ha : left (rd m .nd t) = a) (hb : right (rd m .nd t) = b) (h1 : a < t) (h2 : b < t) (hX : Reps m a X)
    (hY : Reps m b Y) : Reps m t (pairTree kind X Y) := by
  subst ha hb
  suffices T : treeOf m t = pairTree kind X Y from ⟨T, .pair (T ▸ note) (hw ▸ hk) h1 h2 hX.wf hY.wf⟩
  rw [← hX.tree, ← hY.tree]
  match kind, hk with
  | 0, _ => exact tree_app hw h1 h2
  | 1, _ => exact tree_lam hw h1 h2
  | 2, _ => exact tree_pi hw h1 h2

theorem pair_ok {kind id a b : Nat} {names : Cnd} {j : Json} {i u v : Nat} (hk : kind < 3) (G : Good M m0 F n0 τ m l)
    (hid : rd m .dg id = i) (ha : rd m .dg a = u) (hb : rd m .dg b = v) (hi : i < 2 ^ 32) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32)
    (hj : names.holds m l → τ.terms[i]? = none → ∀ X Y, τ.terms[u]? = some X → τ.terms[v]? = some Y →
      Short.readLine τ j = some (State.put τ i (pairTree kind X Y))) :
    Ends Pr k (pair kind id a b names) (fun m' l' => ∃ τ', Short.readLine τ j = some τ' ∧ Good M m0 F n0 τ' m' l' ∧
      ∀ y, y < 26 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 ∨ y = 40 → l' y = l y) m l := by
  refine wp_seq (wp_need fun ⟨h1, h2⟩ => ?_)
  have N := G.nodes
  have e := isNext_iff N h1
  rw [hid] at e; subst e
  refine wp_seq (child_ok N (v := out a) (show rd m .dg a < _ by omega) (by decide) fun l1 o1 b1 X hX HX => ?_)
  have N1 := N.frame (l' := l1) (fun _ _ _ => rfl) ⟨o1 _ (by decide) (by decide), o1 _ (by decide) (by decide), o1 _ (by decide) (by decide)⟩
  refine wp_seq (child_ok N1 (v := out b) (show rd m .dg b < _ by omega) (by decide) fun lb ob b2 Y hY HY => ?_)
  refine wp_seq (pairMask_ok (X := X) (Y := Y) (by rw [ob 37 (by decide) (by decide)]; exact HX.note) HY.note fun l2 note o => ?_)
  have o2 : ∀ y, y ≠ 38 → y ≠ 42 → (y < 43 ∨ 47 < y) → l2 y = l1 y := fun y h1 h2 h3 => (o y h3).trans (ob y h2 h1)
  rw [← o 38 (by decide)] at HY b2
  have N2 := N1.frame (l' := l2) (fun _ _ _ => rfl) ⟨o2 _ (by decide) (by decide) (by decide), o2 _ (by decide) (by decide) (by decide), o2 _ (by decide) (by decide) (by decide)⟩
  have hX : τ.terms[u]? = some X := ha ▸ hX
  have hY : τ.terms[v]? = some Y := hb ▸ hY
  have e31 : l1 31 = l 31 := o1 _ (by decide) (by decide)
  have e31' : l2 31 = l 31 := (o2 _ (by decide) (by decide) (by decide)).trans e31
  have e37 : l2 37 = l1 37 := o2 _ (by decide) (by decide) (by decide)
  rw [← e37] at HX b1
  have few := N.few
  have W := pair_word hk HX.lt HY.lt
  refine settle_ok N2 (T := pairTree kind X Y) (by omega) note (fun l3 o3 => o3 43 (by decide) (by decide) (by decide)) ?_ ?_ ?_
  · intro l3 o3 h39 note ⟨g1, g2, g3⟩
    have a1 := o3 37 (by decide) (by decide) (by decide)
    have a2 := o3 38 (by decide) (by decide) (by decide)
    simp only [Cnd.holds, nd, pairWord, Exp.eval, x, c, a1, a2] at g1 g2 g3
    exact pair_reps note hk (g1 ▸ W.1) (g1 ▸ W.2.1) (g1 ▸ W.2.2) g2 g3 HX.reps HY.reps
  · intro m1 l3 o3 h39 W1 _ note
    have a1 := o3 37 (by decide) (by decide) (by decide)
    have a2 := o3 38 (by decide) (by decide) (by decide)
    refine wp_store ?_
    rw [up_eval (o3 31 (by decide) (by decide) (by decide)) (by omega)]
    simp only [pairWord, Exp.eval, x, c, a1, a2]
    generalize hw : (kind * 2 ^ 62 + (l2 37 * 2 ^ 31 % 2 ^ 64 + l2 38) % 2 ^ 64) % 2 ^ 64 = w at W ⊢
    have F1 : Fresh m1 (wr m1 .nd (2 ^ 30 + l2 31) w) (l2 31) := .store (by omega) (.inl ⟨.inl rfl, rfl⟩)
    have ew : rd (wr m1 .nd (2 ^ 30 + l2 31) w) .nd (2 ^ 30 + l2 31) = w := by
      rw [rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
    have F2 := W1.trans F1
    refine ⟨trivial, F1, ?_, ?_⟩
    · exact pair_reps (by rw [rd_wr_col (by decide)]; exact note) hk (by rw [ew]; exact W.1) (by rw [ew]; exact W.2.1) (by rw [ew]; exact W.2.2) (by omega) (by omega)
        (N2.held_fresh F2 (by omega) HX).reps (N2.held_fresh F2 (by omega) HY).reps
    · rw [ew]; omega
  · intro m' l' N' o' _
    have o : ∀ y, y ∉ [31, 32, 37, 38, 39, 42, 43, 44, 45, 46, 47] → l' y = l y := fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [o' y (by simp; omega), o2 y (by omega) (by omega) (by omega), o1 y (by omega) (by omega)]
    rw [e31'] at N'
    exact ⟨_, hj h2 N.free X Y hX hY, G.put N' N.free ⟨o _ (by decide), o _ (by decide), o _ (by decide)⟩, fun y hy => o y (by simp; omega)⟩

theorem app_body : Body appT (pair 0 2 1 0 (.eq P P)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨_, rfl, h5⟩ := h1.obj_iff
  obtain ⟨_, _, _, _, rfl, h3, h4, rfl⟩ := h5.more_iff
  obtain ⟨_, h6, rfl⟩ := h4.last_iff
  obtain ⟨_, h7, rfl⟩ := h2.last_iff
  obtain ⟨a, rfl, rfl, ha⟩ := h3.num_iff
  obtain ⟨g, rfl, rfl, hg⟩ := h6.num_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h7.num_iff
  refine pair_ok (by decide) G A.2.2.1 A.2.1 A.1 hi hg ha fun _ hn X Y hX hY => ?_
  simp only [String.ofList_toList]
  refine (line_put (by decide) ?_ hn).2
  simp [Short.readTerm, List.lookup, State.term, Json.nat?, hX, hY, pairTree]

theorem binder_enc {j} (h : Enc f binderT ws j) : ∃ (w b n t : Nat) (s : String), ws = [w, b, n, t] ∧ s ∈ infoNames ∧
    b < 2 ^ 32 ∧ t < 2 ^ 32 ∧
    j = .obj [("binderInfo", .str s), ("body", .num b), ("name", .num n), ("type", .num t)] := by
  obtain ⟨_, rfl, g0⟩ := h.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, g1, rfl⟩ := g0.more_iff
  obtain ⟨_, _, _, _, rfl, h2, g2, rfl⟩ := g1.more_iff
  obtain ⟨_, _, _, _, rfl, h3, g3, rfl⟩ := g2.more_iff
  obtain ⟨_, h4, rfl⟩ := g3.last_iff
  obtain ⟨w, s, rfl, rfl, hs⟩ := infos_iff h1
  obtain ⟨b, rfl, rfl, hb⟩ := h2.num_iff
  obtain ⟨n, rfl, rfl, _⟩ := h3.num_iff
  obtain ⟨t, rfl, rfl, ht⟩ := h4.num_iff
  exact ⟨w, b, n, t, s, rfl, hs, hb, ht, by simp only [String.ofList_toList]⟩

theorem binder_line {b n t : Nat} {s : String} {X Y : Tree} (hs : s ∈ infoNames) (hn : τ.names[n]?.isSome)
    (hx : τ.terms[t]? = some X) (hy : τ.terms[b]? = some Y) :
    let v : Json := .obj [("binderInfo", .str s), ("body", .num b), ("name", .num n), ("type", .num t)]
    Short.readTerm τ "lam" v = some (.lam X Y) ∧ Short.readTerm τ "forallE" v = some (.pi X Y) := by
  intro v
  have hs : s ∈ ["default", "implicit", "strictImplicit", "instImplicit"] := hs
  obtain ⟨N, hn⟩ := Option.isSome_iff_exists.mp hn
  have b : Short.readBinder τ v = some (X, Y) := by
    have g : (guard (s ∈ ["default", "implicit", "strictImplicit", "instImplicit"]) : Option Unit) = some () := by simp only [guard, hs, ite_true]; rfl
    simp [v, Short.readBinder, List.lookup, State.name, State.term, Json.nat?, Json.str?, hn, hx, hy, -List.mem_cons, g]
  simp [Short.readTerm, b]

theorem pi_body : Body piT (pair 2 4 3 1 (known 2)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨w, b, n, t, s, rfl, hs, hb, ht, rfl⟩ := binder_enc h1
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h3.num_iff
  refine pair_ok (by decide) G A.2.2.2.2.1 A.2.2.2.1 A.2.1 hi ht hb fun h hn X Y hX hY => ?_
  have h : rd m .dg 2 < l 33 := h
  rw [show rd m .dg 2 = n from A.2.2.1] at h
  simp only [String.ofList_toList]
  exact (line_put (by decide) (binder_line hs ((G.names.some_ _).mpr h) hX hY).2 hn).2

theorem lam_body : Body lamT (pair 1 0 4 2 (known 3)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨w, b, n, t, s, rfl, hs, hb, ht, rfl⟩ := binder_enc h3
  refine pair_ok (by decide) G A.1 A.2.2.2.2.1 A.2.2.1 hi ht hb fun h hn X Y hX hY => ?_
  have h : rd m .dg 3 < l 33 := h
  rw [show rd m .dg 3 = n from A.2.2.2.1] at h
  simp only [String.ofList_toList]
  exact (line_put (by decide) (binder_line hs ((G.names.some_ _).mpr h) hX hY).1 hn).1

theorem row_word {k J : Nat} (hk : k < 64) (hJ : J < 2 ^ 31) :
    let w := (k * 2 ^ 58 + J * 2 ^ 27 % 2 ^ 64) % 2 ^ 64
    w / 2 ^ 58 = k ∧ row w = J := by simp only [row]; omega

theorem cells_written {col : Col} {J a b d : Nat} (hc : col.size = 2 ^ 32) (hJ : J < 2 ^ 30) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hd : d < 2 ^ 32) :
    let m' := wr (wr (wr m col (J * 3) a) col (J * 3 + 1) b) col (J * 3 + 2) d
    rd m' col (J * 3) = a ∧ rd m' col (J * 3 + 1) = b ∧ rd m' col (J * 3 + 2) = d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rd_wr_ne _ _ _ (by omega), rd_wr_ne _ _ _ (by omega), rd_wr_same, hc]; exact Nat.mod_eq_of_lt ha
  · rw [rd_wr_ne _ _ _ (by omega), rd_wr_same, hc]; exact Nat.mod_eq_of_lt hb
  · rw [rd_wr_same, hc]; exact Nat.mod_eq_of_lt hd

theorem Fresh.row {col : Col} {J w a b d : Nat} (hc : col = .wt ∨ col = .jw) (hJ : J < 2 ^ 30) :
    Fresh m (wr (wr (wr (wr m .nd (2 ^ 30 + J) w) col (J * 3) a) col (J * 3 + 1) b) col (J * 3 + 2) d) J :=
  (((Fresh.store hJ (.inl ⟨.inl rfl, rfl⟩)).trans (.store hJ (.inr (.inl ⟨hc, by omega⟩)))).trans
    (.store hJ (.inr (.inl ⟨hc, by omega⟩)))).trans (.store hJ (.inr (.inl ⟨hc, by omega⟩)))

theorem rowE_eval : rowE.eval m l = row (rd m .nd (l 39)) * 3 := by
  simp only [rowE, nd, x, c, Exp.eval, row]; omega

theorem newRow_eval (h : l 31 < 2 ^ 30) : newRow.eval m l = l 31 * 3 := by
  simp only [newRow, x, c, Exp.eval]; omega

theorem cell_eval {col : Col} {i : Exp} {j : Nat} (h : i.eval m l + j < 2 ^ 64) :
    (cell col i j).eval m l = rd m col (i.eval m l + j) := by
  simp only [cell, c, Exp.eval]; rw [Nat.mod_eq_of_lt h]

theorem rowCell {col : Col} {j : Nat} (h : j < 3) : (cell col rowE j).eval m l = rd m col (row (rd m .nd (l 39)) * 3 + j) := by
  rw [cell_eval, rowE_eval]; rw [rowE_eval, row]; omega

theorem let_body : Body letT letB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, hE, rfl⟩ := h2.last_iff
  obtain ⟨_, rfl, u1⟩ := hE.obj_iff
  obtain ⟨_, _, _, _, rfl, h3, u2, rfl⟩ := u1.more_iff
  obtain ⟨_, _, _, _, rfl, h4, u3, rfl⟩ := u2.more_iff
  obtain ⟨_, _, _, _, rfl, h5, u4, rfl⟩ := u3.more_iff
  obtain ⟨_, _, _, _, rfl, h6, u5, rfl⟩ := u4.more_iff
  obtain ⟨_, h7, rfl⟩ := u5.last_iff
  obtain ⟨b, rfl, rfl, hb⟩ := h3.num_iff
  obtain ⟨n, rfl, rfl, _⟩ := h4.num_iff
  obtain ⟨w5, d, rfl, rfl⟩ := flag_iff h5
  obtain ⟨t, rfl, rfl, ht⟩ := h6.num_iff
  obtain ⟨v, rfl, rfl, hv⟩ := h7.num_iff
  obtain ⟨a0, a1, a2, a3, a4, a5, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2 a3 a4 a5
  refine wp_seq (wp_need fun ⟨g1, g2⟩ => ?_)
  have N := G.nodes
  have e := isNext_iff N g1
  rw [a0] at e; subst e
  have g2 : rd m .dg 2 < l 33 := g2
  rw [a2] at g2
  refine wp_seq (child_ok N (v := out 4) (show rd m .dg 4 < _ by omega) (by decide) fun l1 o1 b1 X hX HX => ?_)
  have N1 := N.frame (l' := l1) (fun _ _ _ => rfl) ⟨o1 _ (by decide) (by decide), o1 _ (by decide) (by decide), o1 _ (by decide) (by decide)⟩
  refine wp_seq (child_ok N1 (v := out 5) (show rd m .dg 5 < _ by omega) (by decide) fun l2 o2 b2 Y hY HY => ?_)
  have N2 := N1.frame (l' := l2) (fun _ _ _ => rfl) ⟨o2 _ (by decide) (by decide), o2 _ (by decide) (by decide), o2 _ (by decide) (by decide)⟩
  refine wp_seq (child_ok N2 (v := out 1) (show rd m .dg 1 < _ by omega) (by decide) fun lb ob b3 Z hZ HZ => ?_)
  refine wp_seq (letMask_ok (X := X) (Y := Y) (Z := Z) (by rw [ob 36 (by decide) (by decide), o2 36 (by decide) (by decide)]; exact HX.note)
    (by rw [ob 37 (by decide) (by decide)]; exact HY.note) HZ.note fun l3 note o => ?_)
  have o3 : ∀ y, y ≠ 38 → y ≠ 42 → (y < 43 ∨ 47 < y) → l3 y = l2 y := fun y h1 h2 h3 => (o y h3).trans (ob y h2 h1)
  rw [← o 38 (by decide)] at HZ b3
  have N3 := N2.frame (l' := l3) (fun _ _ _ => rfl) ⟨o3 _ (by decide) (by decide) (by decide), o3 _ (by decide) (by decide) (by decide), o3 _ (by decide) (by decide) (by decide)⟩
  have hX : τ.terms[t]? = some X := a4 ▸ hX
  have hY : τ.terms[v]? = some Y := a5 ▸ hY
  have hZ : τ.terms[b]? = some Z := a1 ▸ hZ
  have q1 : l1 31 = l 31 := o1 _ (by decide) (by decide)
  have q2 : l2 31 = l1 31 := o2 _ (by decide) (by decide)
  have q3 : l3 31 = l2 31 := o3 _ (by decide) (by decide) (by decide)
  have r1 : l3 36 = l1 36 := (o3 _ (by decide) (by decide) (by decide)).trans (o2 _ (by decide) (by decide))
  have r2 : l3 37 = l2 37 := o3 _ (by decide) (by decide) (by decide)
  rw [← r1] at HX b1; rw [← r2] at HY b2
  have few := N.few
  refine settle_ok N3 (T := .letE X Y Z)
    (by omega) note (fun l4 o4 => o4 43 (by decide) (by decide) (by decide)) ?_ ?_ ?_
  · intro l4 o4 h39 note ⟨g3, ⟨g4, g5⟩, ⟨g6, g7⟩, g8, g9⟩
    have z1 := o4 36 (by decide) (by decide) (by decide)
    have z2 := o4 37 (by decide) (by decide) (by decide)
    have z3 := o4 38 (by decide) (by decide) (by decide)
    simp only [Cnd.holds, rowCell (show 0 < 3 by decide), rowCell (show 1 < 3 by decide), rowCell (show 2 < 3 by decide),
      Exp.eval, x, c, z1, z2, z3] at g4 g5 g6 g7 g8 g9
    have lc : ∀ j, letCell m (l4 39) j = rd m .lt (row (rd m .nd (l4 39)) * 3 + j) := fun j => by
      rw [letCell, ite_eq_left h39]
    exact reps_let note g3 ((lc 0).trans g4) ((lc 1).trans g6) ((lc 2).trans g8) g5 g7 g9 HX.reps HY.reps HZ.reps
  · intro m1 l4 o4 h39 W1 _ note
    have z1 := o4 36 (by decide) (by decide) (by decide)
    have z2 := o4 37 (by decide) (by decide) (by decide)
    have z3 := o4 38 (by decide) (by decide) (by decide)
    have z4 := o4 31 (by decide) (by decide) (by decide)
    have J : l3 31 < 2 ^ 30 := by omega
    refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))
    rw [up_eval z4 J]
    simp only [Exp.eval, newRow_eval (z4 ▸ J), x, c, z1, z2, z3, z4, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (a := l3 31 * 3) (by omega), Nat.mod_eq_of_lt (a := l3 31 * 3 + 1) (by omega),
      Nat.mod_eq_of_lt (a := l3 31 * 3 + 2) (by omega)]
    have W := row_word (k := 51) (J := l3 31) (by decide) (by omega)
    generalize hw : (51 * 2 ^ 58 + l3 31 * 2 ^ 27 % 2 ^ 64) % 2 ^ 64 = w at W ⊢
    have F1 : Fresh m1 _ (l3 31) := Fresh.row (w := w) (a := l3 36) (b := l3 37) (d := l3 38) (.inl rfl) J
    have C := cells_written (m := wr m1 .nd (2 ^ 30 + l3 31) w) (col := .wt) rfl J (Nat.lt_trans HX.lt (by decide))
      (Nat.lt_trans HY.lt (by decide)) (Nat.lt_trans HZ.lt (by decide))
    generalize hm : wr (wr (wr (wr m1 .nd (2 ^ 30 + l3 31) w) .wt (l3 31 * 3) (l3 36)) .wt (l3 31 * 3 + 1) (l3 37)) .wt
      (l3 31 * 3 + 2) (l3 38) = m2 at F1 C ⊢
    have ew : rd m2 .nd (2 ^ 30 + l3 31) = w := by
      rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_same]
      exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
    have em : rd m2 .mk (2 ^ 30 + l3 31) = rd m1 .mk (2 ^ 30 + l3 31) := by
      rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]
    have F2 := W1.trans F1
    have lc : ∀ j, letCell m2 (2 ^ 30 + l3 31) j = rd m2 .wt (l3 31 * 3 + j) := fun j => by
      rw [letCell, ite_eq_right (by omega), ew, W.2]
    refine ⟨trivial, F1, ?_, fun _ => by rw [ew]; exact W.2⟩
    exact reps_let (em ▸ note) (by rw [ew]; exact W.1) ((lc 0).trans C.1) ((lc 1).trans C.2.1) ((lc 2).trans C.2.2) (by omega) (by omega)
      (by omega) (N3.held_fresh F2 (by omega) HX).reps (N3.held_fresh F2 (by omega) HY).reps (N3.held_fresh F2 (by omega) HZ).reps
  · intro m' l' N' o' _
    have o : ∀ y, y ∉ [31, 32, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47] → l' y = l y := fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [o' y (by simp; omega), o3 y (by omega) (by omega) (by omega), o2 y (by omega) (by omega), o1 y (by omega) (by omega)]
    rw [q3, q2, q1] at N'
    refine ⟨_, ?_, G.put N' N.free ⟨o _ (by decide), o _ (by decide), o _ (by decide)⟩, fun y hy => o y (by simp; omega)⟩
    simp only [String.ofList_toList]
    refine (line_put (by decide) ?_ N.free).1
    obtain ⟨_, hN⟩ := G.name_some g2
    simp [Short.readTerm, List.lookup, State.term, State.name, Json.nat?, Json.bool?, hX, hY, hZ, hN]

theorem Good.locals (G : Good M m0 F n0 τ m l) (h : ∀ y, y < 36 → l' y = l y) : Good M m0 F n0 τ m l' :=
  ⟨G.nodes.frame (fun _ _ _ => rfl) ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩,
    by rw [h 33 (by decide)]; exact G.names, by rw [h 26 (by decide)]; exact G.levels,
    by rw [h 26 (by decide)]; exact G.bounds,
    by rw [h 26 (by decide)]; exact G.levelsOk,
    by rw [h 25 (by decide)]; exact G.decls, G.like⟩

theorem proj_body : Body projT projB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, hE, rfl⟩ := h2.last_iff
  obtain ⟨_, rfl, u1⟩ := hE.obj_iff
  obtain ⟨_, _, _, _, rfl, h3, u2, rfl⟩ := u1.more_iff
  obtain ⟨_, _, _, _, rfl, h4, u3, rfl⟩ := u2.more_iff
  obtain ⟨_, h5, rfl⟩ := u3.last_iff
  obtain ⟨p, rfl, rfl, hp⟩ := h3.num_iff
  obtain ⟨s, rfl, rfl, hs⟩ := h4.num_iff
  obtain ⟨n, rfl, rfl, hn⟩ := h5.num_iff
  obtain ⟨a0, a1, a2, a3, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2 a3
  refine wp_seq (wp_need fun ⟨g1, g2⟩ => ?_)
  have N := G.nodes
  have e := isNext_iff N g1
  rw [a0] at e; subst e
  obtain ⟨g2, gr⟩ := g2
  have g2 : rd m .dg 3 < l 33 := g2
  have ev := nameNo_eval (m := m) (l := l) (e := out 3) a3
  have gr := ev.1.mp gr
  rw [a3] at g2
  have hN := G.name g2 gr
  obtain ⟨le, lt⟩ := G.name_le g2 gr
  refine wp_seq (wp_set ?_)
  rw [ev.2]
  generalize hr : nameAt m n = r at hN le lt ⊢
  have G := G.locals (l' := set l 36 r) fun y hy => set_ne (by omega)
  have N := G.nodes
  have o0 : ∀ y, y ≠ 36 → set l 36 r y = l y := fun y hy => set_ne hy
  have h36 : set l 36 r 36 = r := set_same
  rw [← o0 31 (by decide)] at hi ⊢
  refine wp_mono (Q' := fun m' l' => ∃ τ', Short.readLine τ _ = some τ' ∧ Good M m0 F n0 τ' m' l' ∧
      ∀ y, y < 26 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 ∨ y = 40 → l' y = set l 36 r y) ?_
    fun m' l' ⟨τ', h, G', o'⟩ => ⟨τ', h, G', fun y hy => (o' y hy).trans (o0 y (by omega))⟩
  generalize set l 36 r = l at G N o0 h36 hi ⊢
  refine wp_seq (child_ok N (v := out 2) (show rd m .dg 2 < _ by omega) (by decide) fun l1 o1 b1 X hX HX => ?_)
  have N1 := N.frame (l' := l1) (fun _ _ _ => rfl) ⟨o1 _ (by decide) (by decide), o1 _ (by decide) (by decide), o1 _ (by decide) (by decide)⟩
  have hX : τ.terms[s]? = some X := a2 ▸ hX
  have q1 : l1 31 = l 31 := o1 _ (by decide) (by decide)
  have few := N.few
  have nm : ∀ {m'}, Fixes m m' → nameOf m' r = nameOf m r := fun K => K.name r
  refine settle_ok N1 (T := .proj (nameOf m r) p X) (K := rd m .mk (l1 37)) (by omega) HX.note.proj ?_ ?_ ?_ ?_
  · intro l4 o4
    show rd m .mk (l4 37) = _
    rw [o4 37 (by decide) (by decide) (by decide)]
  · intro l4 o4 h39 note ⟨g3, g4, g5, g6, g7⟩
    have z2 := o4 37 (by decide) (by decide) (by decide)
    have z3 := (o4 36 (by decide) (by decide) (by decide)).trans ((o1 36 (by decide) (by decide)).trans h36)
    simp only [Cnd.holds, rowCell (show 0 < 3 by decide), rowCell (show 1 < 3 by decide), rowCell (show 2 < 3 by decide),
      Exp.eval, out, x, c, z2, z3, a1] at g4 g5 g6 g7
    have lc : ∀ j, projCell m (l4 39) j = rd m .jt (row (rd m .nd (l4 39)) * 3 + j) := fun j => by
      rw [projCell, ite_eq_left h39]
    exact reps_proj note g3 ((lc 0).trans g4) ((lc 1).trans g5) ((lc 2).trans g6) le g7 HX.reps
  · intro m1 l4 o4 h39 W1 same note
    have z2 := o4 37 (by decide) (by decide) (by decide)
    have z3 := (o4 36 (by decide) (by decide) (by decide)).trans ((o1 36 (by decide) (by decide)).trans h36)
    have z4 := o4 31 (by decide) (by decide) (by decide)
    have J : l1 31 < 2 ^ 30 := by omega
    have d : ∀ i, rd m1 .dg i = rd m .dg i := fun i => same _ _ (by decide)
    refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))
    rw [up_eval z4 J]
    simp only [Exp.eval, newRow_eval (z4 ▸ J), out, x, c, z2, z3, z4, Nat.add_zero, rd_wr_col (show Col.dg ≠ .jw by decide),
      rd_wr_col (show Col.dg ≠ .nd by decide), d, a1]
    rw [Nat.mod_eq_of_lt (a := l1 31 * 3) (by omega), Nat.mod_eq_of_lt (a := l1 31 * 3 + 1) (by omega),
      Nat.mod_eq_of_lt (a := l1 31 * 3 + 2) (by omega)]
    have W := row_word (k := 52) (J := l1 31) (by decide) (by omega)
    generalize hw : (52 * 2 ^ 58 + l1 31 * 2 ^ 27 % 2 ^ 64) % 2 ^ 64 = w at W ⊢
    have F1 : Fresh m1 _ (l1 31) := Fresh.row (w := w) (a := r) (b := p) (d := l1 37) (.inr rfl) J
    have C := cells_written (m := wr m1 .nd (2 ^ 30 + l1 31) w) (col := .jw) rfl J (Nat.lt_trans lt (by decide))
      hp (Nat.lt_trans HX.lt (by decide))
    generalize hm : wr (wr (wr (wr m1 .nd (2 ^ 30 + l1 31) w) .jw (l1 31 * 3) r) .jw (l1 31 * 3 + 1) p) .jw
      (l1 31 * 3 + 2) (l1 37) = m2 at F1 C ⊢
    have ew : rd m2 .nd (2 ^ 30 + l1 31) = w := by
      rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_same]
      exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
    have em : rd m2 .mk (2 ^ 30 + l1 31) = rd m1 .mk (2 ^ 30 + l1 31) := by
      rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]
    have F2 := W1.trans F1
    have lc : ∀ j, projCell m2 (2 ^ 30 + l1 31) j = rd m2 .jw (l1 31 * 3 + j) := fun j => by
      rw [projCell, ite_eq_right (by omega), ew, W.2]
    refine ⟨trivial, F1, ?_, fun _ => by rw [ew]; exact W.2⟩
    have K := kept_of F2.kept
    rw [← nm K] at note ⊢
    exact reps_proj (em ▸ note) (by rw [ew]; exact W.1) ((lc 0).trans C.1) ((lc 1).trans C.2.1) ((lc 2).trans C.2.2)
      (by rw [K.last]; exact le) (by omega) (N1.held_fresh F2 (by omega) HX).reps
  · intro m' l' N' o' _
    have o : ∀ y, y ∉ [31, 32, 37, 39, 42] → l' y = l y := fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [o' y (by simp; omega), o1 y (by omega) (by omega)]
    rw [q1] at N'
    refine ⟨_, ?_, G.put N' N.free ⟨o _ (by decide), o _ (by decide), o _ (by decide)⟩, fun y hy => o y (by simp; omega)⟩
    simp only [String.ofList_toList]
    refine (line_put (by decide) ?_ N.free).1
    simp [Short.readTerm, List.lookup, State.term, State.name, Json.nat?, hX, hN]

end Soulgem.Reader
