import Soulgem.Image.Loaded

/-! What the kernel evaluates about the image, without the code of the procedures. -/

namespace Soulgem.C.Fin
open X86 X86.Ops
open R (Fn)

noncomputable def F (f : R.Fn) : FnI := (fn f).getD default

def Conv? (f : R.Fn) (k : Nat) : Option FnI → Bool
  | some G => decide (G.n = k) && decide (G.par = [(Gpr.rdi, 0), (.rsi, 1)].take k) && decide (G.res = .rax) && [Gpr.r12, .r13, .r14, .r15].all fun r => G.keep.any (· = r)
  | none => false

set_option Elab.async false
set_option maxRecDepth 100000
by_kernel front_bytes : dec (front F).length frontP.N frontP.n = expects off FRONT (front F)
by_kernel front_steps : (Nat.beq (off FRONT) frontP.at' && (each (steps len off) FRONT (front F)).all id) = true
by_kernel tree_ok : tree.leaves = tbl
by_kernel found_ok : tbl.map (fun x => fn x.1) = tbl.map (fun x => some x.2)
by_kernel conv0 : [R.Fn.gate, .top, .crew, .report, .again].all (fun f => Conv? f 0 (fn f)) = true
by_kernel conv1 : [R.Fn.cut, .fin, .last, .owed, .runs, R.LOADER, R.SEARCH].all (fun f => Conv? f 1 (fn f)) = true
by_kernel conv2 : [R.Fn.read, .put, .size, .cover].all (fun f => Conv? f 2 (fn f)) = true
by_kernel ret_ok : code.get (BASE + 1) = some .ret
by_kernel elf_ok : elfOf (bytesK head.N 120) len = some ⟨.ofNat 64 (0x400000 + off ENTER), 0x400000, len⟩
by_kernel places_ok : head.at' = 0
by_kernel laid_all : laid len 0 pieces = true
by_kernel image_ok : chain pieces = image
by_kernel leaves_all : code.leaves = sheets.flatten.map (fun x => (x.a, x.l))
by_kernel sizes : (Nat.ble len (2 ^ 32) && Nat.ble 120 head.n) = true
end Soulgem.C.Fin
