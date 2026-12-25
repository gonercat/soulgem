// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#pragma once
#include "cols.h"
#define HIDDEN __attribute__((visibility("hidden")))
enum { O_NAT, O_ZERO, O_SUCC, O_REC, O_FALSE, O_EQ };
enum { WORDS = 15, NODECELLS = 16, MAXNODES = 1 << 27 };
typedef struct { u32 kind, up, at, len; } NameRow;
typedef struct { u32 id, name; } Entry;
typedef struct { u32 name, type; } Thm;
#define nodeCells rp
#define nodeCount ((u32)rp[0])
#define nameRows ((const NameRow *)nm)
#define nameBytes nb
#define ownCell (gl + 128)
#define inputLength gl[137]
#define LAYBASE 0x90000000ull
extern HIDDEN const Entry *entries;
extern HIDDEN const Thm *say_thms;
extern HIDDEN u32 nentries, say_nthms;
extern HIDDEN const char wordName[15][9];
extern HIDDEN const char wordPattern[15][58];
#define PHI(x) say_##x
#define ISOUT(r) (co[r] != 0)
AI u64 term(u32 t) { return nd[t]; }
HIDDEN u32 op_node(void);
HIDDEN u32 layout(void);
