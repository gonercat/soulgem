import Soulgem.Statement.Claim

namespace Soulgem

open File

variable {f : File}

def absurdTree : Tree := .pi (.sort .zero) (.bvar 0)

/-- In a sound file, a proof of `∀ p : Prop, p` is unproved. -/
theorem File.Sound.no_false (h : f.Sound) {d : Decl} (hd : d ∈ f.decls) {t : Name}
    (hp : d.Proves t absurdTree) : f.Unproved t := by
  refine Classical.byContradiction fun hn => Plain.not_absurd (h d hd t .absurd hp ?_ hn)
  intro c hc
  simp [Plain.absurd_tree, Tree.uses] at hc

end Soulgem
