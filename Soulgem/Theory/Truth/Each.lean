import Soulgem.Whole.Checker

namespace Soulgem

/-- If a run accepts, its `n` universes suffice for the file read; none are assumed up to 10,000. -/
theorem checker_each {image : Bytes} (built : Built image) {x : Run} (run : Cpu.Performs image x) :
    ∃ n, (x.exit = .code 0 → ∃ b f, x.input = some b ∧ Short.Denotes b f ∧ f.Takes n) ∧
      (Upto n → Claim (· = x) Short.Typed) ∧ (n ≤ 10000 → Claim (· = x) Short.Typed) := by
  obtain ⟨M, rfl, hP, fs, hW⟩ := built
  have h := C.real_runs hP hW
  obtain ⟨n, h1, h2⟩ := h.each run
  have h3 := fun hu => (Short.claim_iff _).mpr (h2 hu)
  refine ⟨n, fun h0 => ?_, h3, fun hn => h3 (upto hn)⟩
  obtain ⟨b, f, h4, h5, h6⟩ := h.accepts run h0
  exact ⟨b, f, h4, (Short.denotes_iff b f).mpr h5, h1 b f h4 h5 h6⟩

end Soulgem
