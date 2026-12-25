import Soulgem.Whole.RealProgram
import Soulgem.Whole.CallSet

namespace Soulgem.R

theorem real_top : ∃ N, TopFns real N := by
  obtain ⟨N, h1, h2⟩ := closed (show walk real (fun s => s.surely givers && s.shares && s.spares Soulgem.fileCols fileGls && s.spares ([.cm]) ([])) walks topCalls 0 = true by decide +kernel)
  simp only [Bool.and_eq_true, Stmt.surely_eq] at h2
  exact ⟨N, {
    native := rfl
    nall := rfl
    nshut := rfl
    cred := rfl
    nconv := rfl
    again := rfl
    top := rfl
    shares := fun f hf => ⟨.inl (h2 f hf).1.1.1.2, (h2 f hf).2⟩
    spares := fun f hf => ⟨(h2 f hf).1.1.2, (h2 f hf).2⟩
    sure := fun f hf => ⟨(h2 f hf).1.1.1.1, (h2 f hf).2⟩
    mark := fun f hf => ⟨(h2 f hf).1.2, (h2 f hf).2⟩
    has := h1 }⟩

end Soulgem.R
