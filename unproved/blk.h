// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#pragma once
#include "view.h"
enum { BSCELLS = 1 << 25, TABBITS = 24, LISTMAX = 1 << 22, MAXTARGETS = 4096, MAXWAY = 8192, BLOCKAT = 16 };
enum { MAXVISIT = 1 << 22, MAXROOT = 1 << 14, MAXMOTIVES = 4096, MAXHINT = 1 << 22, MAXNEW = 1 << 22, MAXROWS = 1 << 23, MAXFRAMES = 1 << 21, MAXCTX = 1 << 15, MAXSUB = 1 << 18, MAXENV = 1 << 22, MAXSTK = 1 << 18, WALKS = 1 << 20, MAXPLAN = 1 << 16, MAXHEADS = 1 << 16 };
typedef struct { u64 a, b; u32 v, stamp; } Tab;
typedef struct { u32 name, np, x, var; } Target;
typedef struct { u32 n, out; } Seg;
typedef struct { u32 tag, nseg, nt, from; Seg seg[4]; const Target *t; } Xf;
typedef struct { u32 a, b, c; } Triple;
typedef struct { u32 kind, a, b, c; } Stage;
typedef struct { u32 t, e, l; } Clo;
typedef struct { Clo c; u32 free, up; } Env;
typedef struct { u32 i; Clo of; } Proj;
typedef struct { u32 g, t, e, d, p, q, r; unsigned short s; u8 x, note; } Row;
typedef struct { u32 row, cellAt, ncell, rowAt, nrow, frameAt, nframe; } Plan;
enum { MAXLV = 1 << 12 };
typedef struct {
  u32 walk, bsn, tabBits, tabUsed, tabHalf, tabStamp, bfailAt, xftag, anyFrame, q0, np0, nt0, sort0, ninst, theRec, nmot, argc, miss, rest,
    nmet, nvisit, nroot, rootStep, rootMet, plist, nlist, nneed, nterms, arg, nhint, base, lbase, nstage, nnew, nlevel, nrow, nframe, nenv, nlsub, nlval, nplev, nstk, nproj, nplan, atPlan, cellAt, rowAt, frameAt, runEnd,
    offs, lvtag, nlv, nlvid, twins, minor, nfield, nhyp, nheads, way;
  const char *bfail;
  Xf xf[64];
  Target tg[MAXTARGETS], targets[8][MAXTARGETS];
  u32 onWay[MAXWAY], raw[2 * MAXMOTIVES], metAt[MAXROOT], root[4 * MAXROOT], visit[3 * MAXVISIT], terms[LISTMAX], need[4 * LISTMAX], list[4 * LISTMAX], hint[MAXHINT], cell[2 * BSCELLS], mask[MAXNEW], three[MAXNEW][3], frame[MAXFRAMES][8], ctx[MAXCTX], lsub[MAXSUB][2], lval[MAXNEW], lv[MAXLV][8], lvid[MAXLV][4], lvat[MAXLV], lvof[MAXLV], lvval[MAXLV];
  Env env[MAXENV];
  Clo stk[MAXSTK];
  Proj projs[MAXSUB];
  u32 heads[MAXHEADS][6];
  u64 word[MAXNEW], level[MAXNEW], plev[MAXNEW];
  Stage stage[MAXNEW];
  Row row[MAXROWS];
  Plan plan[MAXPLAN];
  Tab tab[2][1 << TABBITS];
} Fill;
#define Z (*(Fill *)0x40000000ull)
extern HIDDEN void op_nodes(void), op_block(void), forget(void), untilrefused(void (*f)(void));
extern HIDDEN u32 op_row(u32 g, u32 t, u32 e, u32 d, u32 s, u32 x, u32 p, u32 q, u32 r, u32 note), op_frame(u32 w, u32 k, u32 sh, u32 names, u32 c, u32 mv);
extern HIDDEN void blksay(u32 row, const char *what, u32 t);
extern HIDDEN int block(u32 row), route(u32 t, u32 r);
extern HIDDEN void planrun(u32 from, u32 to);
extern u32 nblocks, npassed, inblock;
