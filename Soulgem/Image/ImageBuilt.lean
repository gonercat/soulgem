import Soulgem.Whole.Real
import Soulgem.Whole.Accepts
import Soulgem.Image.Machine

/-! The procedures that an image calls. -/

namespace Soulgem.C

open R (Stmt Col real fileOps notLoaded)

def opArgs : List (R.Fn × Nat) := [(.record, 1), (.mark, 1), (.typing, 1), (.reset, 0), (.eqpush, 2), (.eqgo, 3), (.eqclose, 1), (.eqcong, 2),
  (.eqproof, 2), (.eqbind, 2), (.eqext, 2), (.eqstruct, 2), (.eqone, 2), (.bcmp, 7), (.benv, 6), (.bclear, 0), (.bblock, 0), (.note, 3), (.nodes, 1), (.make, 4)]

def glueArgs : List (R.Fn × Nat) := [(.gate, 0), (.crew, 0), (.runs, 1), (.cut, 1), (.size, 2), (.last, 1), (.read, 2), (.put, 2), (.fin, 1), (.owed, 1), (.again, 0), (.top, 0),
  (.cover, 2), (.report, 0), (R.LOADER, 1), (R.SEARCH, 1)]

def allCols : List Col := ctors% Col

def upTo' (lo hi : Nat) : R.Fn → Bool
  | .own n => Nat.ble lo n && Nat.blt n hi
  | _ => false

theorem own_acts {lo hi : Nat} {ops : R.Fn → Bool} {cs : List Col} {quits : Bool}
    (h : ((List.range' lo (hi - lo)).all fun n => (R.ownText n).acts (upTo' lo hi) ops cs quits) = true) :
    ∀ f, upTo' lo hi f = true → (real f).acts (upTo' lo hi) ops cs quits = true := fun f hf => by
  cases f <;> try cases hf
  rename_i n
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hf
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 : n < hi := Nat.le_of_ble_eq_true h2
  exact List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, by omega⟩)

/-- The columns that the loader fills. -/
def loaded : List Col := allCols.filter (! notLoaded.contains ·)

theorem loader_keeps {m m' : R.Mem} {as : List Nat} {l : R.Loc} (h0 : Blank notLoaded m) (he : Ev real (real R.LOADER) m (R.args as) (.go m' l)) : Blank notLoaded m' := by
  obtain ⟨-, n, e⟩ := he
  have := R.wp_acts (P := real) (I := fun _ => True) (J := Blank notLoaded) (n := n) (l := R.args as) (cs := loaded) (quits := true) (ops := fun _ => false)
    (own_acts (lo := 0) (hi := R.nloader) (by decide +kernel))
    (fun {c m} i v hc h c' hc' j => (R.rd_wr_col (fun e : c' = c => by
      have := (List.mem_filter.mp hc).2
      rw [← e] at this; simp [hc'] at this) ..).trans (h c' hc' j)) nofun (fun _ _ _ => trivial) (s := real R.LOADER)
    (own_acts (lo := 0) (hi := R.nloader) (by decide +kernel) R.LOADER (by decide +kernel)) h0
  unfold R.wp at this; rwa [e] at this

theorem search_acts (m : R.Mem) (as : List Nat) : (∀ m' l, Ev real (real R.SEARCH) m (R.args as) (.go m' l) → Reach real fileOps m m') ∧
    ∀ m', Ev real (real R.SEARCH) m (R.args as) (.stop m') → Halts real fileOps m m' :=
  have h := acts_ok (P := real) (ops := fileOps) (own_acts (lo := R.nloader) (hi := R.nown) (by decide +kernel)) (f := R.SEARCH) (by decide +kernel) (m := m) (as := as)
  ⟨fun _ _ => h.1, fun _ => h.2⟩

theorem apart : ∃ fs, Apart real fileOps fs := by
  obtain ⟨S, h1, h2⟩ := R.closed (show R.walk real (·.spares ([.cu]) ([])) R.walks (.again :: (ofRun ++ fileOps)) 0 = true by decide +kernel)
  exact ⟨S, h2, fun f hf => h1 f (.tail _ (List.mem_append_right _ hf)), fun f hf => h1 f (.tail _ (List.mem_append_left _ hf)), h1 _ (.head _)⟩

end Soulgem.C
