import Soulgem.Checker.File.ReadReal
import Soulgem.Whole.RealTop

namespace Soulgem.R

instance : Reader.Procs real := ⟨fun {t f} h => by unfold Reader.Tm.fn? at h; split at h <;> cases h <;> rfl, rfl, rfl⟩

theorem real_all : ∃ S R, AllFns real S R := by
  obtain ⟨S, s1, s2⟩ := closed (show walk real (·.spares still ([4, 96])) walks ([.self, .base, .sort, .eval, .check]) 0 = true by decide +kernel)
  obtain ⟨R, r1, r2⟩ := closed (show walk real (·.spares eqCols (List.range' 64 6)) walks ([.reduct]) 0 = true by decide +kernel)
  exact ⟨S, R, {
    infer := {
      own := by funext f; cases f <;> rfl
      eval := { own := by funext f; cases f <;> rfl
                other := rfl, litnum := rfl, conlit := rfl, instkey := rfl, marks := rfl
                nat := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ }
      eq := by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide) }
    link := {
      levels := by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)
      recs := by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)
      outer := by unfold Spares; decide +kernel
      leaves := ⟨s2, s1⟩ }
    red := by constructor <;> rfl
    natcall := rfl
    natcon := rfl
    litfield := rfl
    litcall := rfl
    quiet := ⟨r2, r1 _ (List.mem_singleton.mpr rfl)⟩ }⟩

theorem real_blk : ∃ L, BlkFns real L := by
  obtain ⟨L, h1, h2⟩ := closed (show walk real (·.spares (.dw :: Blk.cmpCols) (List.range' 160 16)) walks ([.linst, .levels, .self, .inst]) 0 = true by decide +kernel)
  exact ⟨L, ⟨rfl, rfl, rfl⟩, rfl, rfl, h2, h1⟩

theorem real_check : ∃ K, BlkProg real K (Blk.recChkP ;; Blk.termsP ;; Blk.nestP) := by
  obtain ⟨K, h1, h2⟩ := closed (show walk real (·.spares ([.bs]) ([])) walks ([.bstep, .linst, .self, .base]) 0 = true by decide +kernel)
  exact ⟨K, rfl, rfl, rfl, rfl, rfl, h2, by simpa using h1⟩

theorem real_ops {pn : Nat → Lean.Name} (inj : Function.Injective pn) {Φ : Table} (C : Fixed Φ) : ∀ f ∈ fileOps, Owes real (allTables pn) C f :=
  have ⟨_, _, h⟩ := real_all
  have ⟨_, hB⟩ := real_blk
  have ⟨_, X⟩ := real_check
  file_ops h hB rfl inj X C

theorem work_calls : ∃ S, (∀ f ∈ .again :: (C.ofRun ++ fileOps), f ∈ S) ∧ AllSure real S givers ∧ Shares real S := by
  obtain ⟨S, h1, h2⟩ := closed (show walk real (fun s => s.surely givers && (s.shares || decide (s = Reader.moreLevP))) walks (.again :: (C.ofRun ++ fileOps)) 0 = true by decide +kernel)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Stmt.surely_eq] at h2
  exact ⟨S, h1, fun f hf => ⟨(h2 f hf).1.1, (h2 f hf).2⟩, fun f hf => ⟨(h2 f hf).1.2, (h2 f hf).2⟩⟩

theorem restarts_real : ∃ S T N, Restarts real fileOps S T N := by
  obtain ⟨S, s1, s2, -⟩ := work_calls
  obtain ⟨T, t1, t2⟩ := closed (show walk real (·.spares Soulgem.fileCols fileGls) walks (.again :: fileOps.filter (· ≠ .nodes)) 0 = true by decide +kernel)
  obtain ⟨N, n1, n2⟩ := closed (show walk real (·.spares ([.cm]) ([])) walks (fileOps.flatMap fun f => (real f).calls) 0 = true by decide +kernel)
  exact ⟨S, T, N, {
    again := rfl
    reset := rfl
    mem := ⟨s1 _ (.head _), fun f hf => s1 f (.tail _ (List.mem_append_right _ hf))⟩
    sure := s2
    file := t2
    rest := ⟨t1 _ List.mem_cons_self, fun f hf => Classical.byCases .inr fun h => .inl (t1 f (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hf, by simpa using h⟩)))⟩
    nodes := ⟨rfl, rfl, rfl⟩
    marks := n2
    late := fun f hf => ⟨(by decide +kernel : ∀ f ∈ fileOps, (real f).late ([.cm]) ([]) = true) f hf, fun g hg => n1 g (List.mem_flatMap.mpr ⟨f, hf, hg⟩)⟩ }⟩

/-- The columns that must be empty when the gate starts: the unproved code that loads the input cannot write to them. -/
def notLoaded : List Col := ((List.range 200).map Col.ofNat).eraseDups.filter fun c => isEmpty c || c matches .rr | .ru

theorem notLoaded_all (c : Col) : isEmpty c = true ∨ c = .rr ∨ c = .ru → c ∈ notLoaded := by cases c <;> decide +kernel

theorem read_quiet : ∃ S, Spares real S (.cons .cp (.cons .ci (.cons .pr .nil))) .nil ∧ ∀ f ∈ Reader.readRun.calls, f ∈ S := by
  obtain ⟨S, h1, h2⟩ := closed (show walk real (·.spares (.cons .cp (.cons .ci (.cons .pr .nil))) .nil) walks Reader.readRun.calls 0 = true by decide +kernel)
  exact ⟨S, h2, h1⟩

end Soulgem.R

namespace Soulgem.C

open R (Col real fileOps notLoaded allTables Shared)

variable {pn : Nat → Lean.Name}

abbrev checker (pn : Nat → Lean.Name) : Program (rStore real fileOps (allTables pn)) :=
  program real fileOps (allTables pn) notLoaded Shared (Tied notLoaded) About

theorem real_stays : Stays real fileOps fileOps notLoaded Shared :=
  have ⟨_, h1, _, h2⟩ := R.work_calls
  Stays.shared h2 fun f hf => h1 f (by simp only [List.mem_cons, List.mem_append]; tauto)

theorem real_fits (inj : Function.Injective pn) : Fits real fileOps pn where
  own := by funext f; cases f <;> rfl
  read := ⟨rfl, rfl, rfl, inferInstance, R.read_quiet⟩
  owed := rfl
  goesOn := R.restarts_real
  sure := by
    obtain ⟨S, h1, h2, _⟩ := R.work_calls
    exact ⟨S, h2, fun f hf => h1 f (.tail _ (List.mem_append_left _ hf))⟩
  ops := R.real_ops inj

theorem real_parts (inj : Function.Injective pn) :
    (checker pn).ReadOk ∧ (rStore real fileOps (allTables pn)).Ok ∧ (checker pn).GateOk :=
  have ⟨_, _, _, again⟩ := R.restarts_real
  have ⟨_, _, all⟩ := R.real_all
  have ⟨_, top⟩ := R.real_top
  ⟨file_read (real_fits inj) rfl rfl all top real_stays inj R.notLoaded_all, rStore_ok again (fileOf_back (R.tablesOf pn)) (R.real_ops inj), gate_ok fun _ _ _ h => h⟩

theorem real_runs {M : Im} {fs : List R.Fn} (hP : M.D.P = real) (hW : M.Whole fileOps fileOps fs notLoaded) :
    Output.Runs Admissible (Cpu.Performs M.img) := by
  let pn (i : Nat) : Lean.Name := .num .anonymous i
  have inj : Function.Injective pn := fun _ _ h => (Lean.Name.num.inj h).2
  have hM : (checker pn).MachineOk (Cpu.Performs M.img) := by
    have hs : Stays M.D.P fileOps fileOps notLoaded Shared := hP ▸ real_stays
    have := fun tied about => image_ok (ts := allTables pn) hW hs (tied := tied) (about := about)
    rw [hP] at this
    exact this _ _
  have ⟨h1, h2, h3⟩ := real_parts inj
  exact (checker pn).runs hM h1 h2 h3
    (report_ok rfl (fun _ _ h => h.but.shown) fun _ _ _ h => h)

theorem real_claim (hκ : EachChain) {M : Im} {fs : List R.Fn} (hP : M.D.P = real) (hW : M.Whole fileOps fileOps fs notLoaded) :
    Claim (Cpu.Performs M.img) File.Derived :=
  Output.claim (fun _ h => ⟨h.derived, h.sound hκ⟩) (real_runs hP hW)

end Soulgem.C
