module

public import Soulgem.Checker.Gate.Marks
public import Soulgem.Checker.Gate.Tr
public import Soulgem.Checker.Gate.Rows

@[expose] public section

namespace Soulgem.GateR

open R

def i : Exp := .var 0
def n (k : Nat) : Exp := .lit k

def cell (c : Col) (s k : Nat) : Exp := .load c (.add (.shl s i) (n k))

def item (o : Exp) : Exp := .load .dw o

def cols : RO.Col → Exp
  | .top => .shr 62 (.load .nd i)
  | .tag => .shr 58 (.load .nd i)
  | .left => .low 31 (.shr 31 (.load .nd i))
  | .right => .low 31 (.load .nd i)
  | .row => .low 31 (.shr 27 (.load .nd i))
  | .list => .low 27 (.load .nd i)

def positive : Exp := .shr 63 (.add i (n (2 ^ 63 - 1)))

def name (x : Exp) : Exp := .mul x (.shr 63 (.sub x (.add (.load .gl (n 144)) (n 1))))

def arrays : Nat → Exp
  | 60 => cell .nm 2 1
  | 61 => .sub (cell .nm 2 0) (n 1)
  | 62 => cell .nm 2 2
  | 63 => .load .nm (.add (.shl 2 i) (.sub (n 4) (cell .nm 2 0)))
  | 64 => .load .nb i
  | 65 => .load .n1 i
  | 66 => cell .gc 4 0
  | 67 => .load .n3 i
  | 68 => .load .n2 i
  | 70 => .mul (cell .gc 4 1) (.low 1 (.add (cell .gc 4 10) (n 1)))
  | 71 => .add (cell .gc 4 3) (n 1)
  | 72 => item (cell .gc 4 3)
  | 73 => name (item i)
  | 74 => .add (cell .gc 4 4) (n 1)
  | 75 => item (cell .gc 4 4)
  | 76 => cell .gc 4 7
  | 77 => cell .gc 4 14
  | 78 => cell .gc 4 15
  | 79 => cell .gc 4 3
  | 80 => .mul positive (.add (.shr 62 (.load .rl i)) (n 1))
  | 81 => .low 31 (.shr 31 (.load .rl i))
  | 82 => .low 31 (.load .rl i)
  | 83 => .add i (n 1)
  | 84 => item i
  | 85 => item i
  | 86 => item (cell .gc 4 5)
  | 87 => .add (cell .gc 4 5) (n 1)
  | 88 => cell .gc 4 6
  | 89 => cell .gc 4 8
  | 90 => cell .gc 4 9
  | 91 => cell .gc 4 10
  | 92 => cell .gc 4 11
  | 93 => cell .gd 3 0
  | 94 => cell .gd 3 1
  | 95 => cell .gd 3 2
  | 96 => cell .gd 3 3
  | 97 => cell .gd 3 4
  | 98 => cell .gc 4 13
  | 99 => cell .gc 4 12
  | 100 => cell .gc 4 4
  | 101 => cell .gr 2 0
  | 102 => cell .gr 2 1
  | 103 => cell .gr 2 2
  | 104 => cell .gc 4 1
  | 106 => .sub (cell .gd 3 9) (cell .gd 3 1)
  | 107 => cell .gd 3 5
  | 108 => cell .gc 4 7
  | 119 => .load .gl (.add i (n 144))
  | 120 => .load .ck i
  | 121 => .load .cl i
  | 122 => .load .ct i
  | 123 => .load .cp i
  | 124 => .load .co i
  | 125 => .load .ci i
  | 127 => .load .gl (.add i (n 128))
  | 128 => .load .gl (.add i (n 200))
  | 129 => .low 1 (cell .gd 3 7)
  | _ => n 0

def program : Stmt := RO.Stmt.tr cols arrays 0 GateW.table

end Soulgem.GateR
