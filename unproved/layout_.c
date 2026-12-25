// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#define layout nodes_of_report
#include "cells.h"
#undef layout
#undef LAYBASE
#define LAYBASE 0xc0000000ull
extern u64 W_note(u64 k, u64 i, u64 v);
#define POP(a) ((u64)__builtin_popcountll(a))
#include "holds.inc"
#include "words.inc"
#define ENTRIES ((Entry *)0xe1000000ull)
#define THMS ((Thm *)0xf0000000ull)
u32 nentries, say_nthms;
const Entry *entries;
const Thm *say_thms;
u32 op_node(void) {
  const u32 n = nodeCount;
  if (n == MAXNODES) return 0;
  for (u32 i = 0; i < NODECELLS; i++) W_note(0, 16ull * n + i, ((const u64 *)LAYBASE)[i]);
  if (W_holds(n)) { W_note(0, 0, n + 1); return n; }
  for (u32 i = 0; i < NODECELLS; i++) W_note(0, 16ull * n + i, 0);
  return 0;
}
#define layout nodes_of_report
#include "layout.c"
#undef layout
void layout(void) {
  for (u32 r = 1; r <= gl[145]; r++) {
    if (co[r]) ENTRIES[nentries++] = (Entry){r, (u32)gc[16ull * (r - 1)]};
    else if (ck[r] == 1) THMS[say_nthms++] = (Thm){r, (u32)ct[r]};
  }
  entries = ENTRIES;
  say_thms = THMS;
  W_note(0, 0, 128);
  W_note(0, 1, nodes_of_report());
}
