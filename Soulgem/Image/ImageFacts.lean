import Soulgem.Image.Loaded

/-! What the kernel evaluates about the image, without the code of the procedures. -/

namespace Soulgem.C.Fin
open X86 X86.Ops
open R (Fn)

noncomputable def F (f : R.Fn) : FnI := (fn f).getD default

def Conv? (f : R.Fn) (k : Nat) : Option FnI → Bool
  | some G => decide (G.n = k) && decide (G.par = [(Gpr.rdi, 0), (.rsi, 1)].take k) && decide (G.res = .rax) && [Gpr.r12, .r13, .r14, .r15].all fun r => G.keep.any (· = r)
  | none => false

noncomputable def leaves (no : Nat) (ops : List R.Fn) (E : List Nat) : Bool := E.all fun o => Nat.beq (off no) o || Nat.beq (off QUIT) o || tbl.any fun x => Nat.beq (off x.2.entry) o && decide (x.1 ∈ ops)

noncomputable def loaderLeaves : Bool := loaderE.all fun o => Nat.beq (off FETCH) o || Nat.beq (off BAD) o || Nat.beq (off QUIT) o || putCols.zipIdx.any fun x => Nat.beq (off (PUTS + 4 * x.2)) o

set_option Elab.async false
by_kernel front_bytes : dec (front F).length frontP.N frontP.n = expects off FRONT (front F)
by_kernel front_steps : (Nat.beq (off FRONT) frontP.at' && (each (steps len off) FRONT (front F)).all id) = true
by_kernel after_bytes : dec after.length afterP.N afterP.n = expects off EXIT after
by_kernel after_steps : (Nat.beq (off EXIT) afterP.at' && (each (steps len off) EXIT after).all id) = true
by_kernel found_ok : tbl.map (fun x => fn x.1) = tbl.map (fun x => some x.2)
by_kernel own_ok : tbl.all (fun x => FnI.own x.2) = true
by_kernel conv0 : [R.Fn.gate, .top, .crew, .report, .again].all (fun f => Conv? f 0 (fn f)) = true
by_kernel conv1 : [R.Fn.cut, .fin, .last, .owed, .runs].all (fun f => Conv? f 1 (fn f)) = true
by_kernel conv2 : [R.Fn.read, .put, .size, .cover].all (fun f => Conv? f 2 (fn f)) = true
by_kernel ret_ok : code.get (BASE + 1) = some .ret
by_kernel loader_leaves : loaderLeaves = true
by_kernel search_leaves : leaves OVER ops searchE = true
by_kernel loader_glued : loaderB = glued loaderC
by_kernel search_glued : searchB = glued searchC
by_kernel loader_at : loaderB.at (off 0) 0 = true
by_kernel search_at : searchB.at (off 1) 0 = true
by_kernel elf_ok : elfOf (bytesK head.N 120) len = some ⟨.ofNat 64 (0x400000 + off ENTER), 0x400000, len⟩
by_kernel print_bytes : dec printItems.length printP.N printP.n = expects (printOff (off PRINT)) 0 printItems
by_kernel print_steps : (each (steps len (printOff (off PRINT))) 0 printItems).all id = true
by_kernel print_trap : decodeK (printP.N >>> 352) (printP.n - 44) = some (.op .ud2 2)
by_kernel places_ok : [head.at', printP.at', printP.at' + 46] = [0, off PRINT, off EXIT]
by_kernel laid_all : laid len 0 pieces = true
by_kernel image_ok : chain pieces = image
by_kernel leaves_all : code.leaves = sheets.flatten.map (fun x => (x.a, x.l))
by_kernel sizes : (Nat.ble len (2 ^ 32) && Nat.ble 120 head.n && Nat.ble 46 printP.n) = true
end Soulgem.C.Fin
