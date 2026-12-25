// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#pragma once
#include "cols.h"
#define HIDDEN __attribute__((visibility("hidden")))
enum { V_SORT = 1, V_LIT, V_STR, V_BYTES, V_VAR, V_LAM, V_PI, V_CAPP, V_HAPP, V_PROJ, V_TYLAM, V_THK };
enum { K_APP, K_LAM, K_PI, K_BVAR, K_SORT, K_CONST, K_LET, K_PROJ, K_NAT, K_STR, K_BYTES };
enum { D_AXIOM = 3, D_THM = 1, D_IND = 2, D_DEF = 4, C_TYPE = 2, C_CTOR, C_REC, C_QUOT };
#define NONE 0xffffffffu
#define NOPE NONE
#define BLANK 1
#define WINTAG 0x40000000u
#define K1 0x9e3779b97f4a7c15ull
#define P_ARGS ((1ull << 48) - 1)
AI u32 kindof(u64 n) { u32 k = (u32)(n >> 62); return k != 3 ? k : (u32)(n >> 58 & 15) + 3; }
AI u32 na_(u64 n) { return (u32)(n >> 31) & 0x7fffffff; }
AI u32 nb_(u64 n) { return (u32)n & 0x7fffffff; }
AI u32 la_(u64 n) { return (u32)(n >> 27) & 0x7fffffff; }
#define GL(i) (((const volatile u64 *)gl)[i])
#define EPOCH ((u32)GL(4))
#define KIND(v) (RD_vh(v) >> 28)
#define NARGS(v) (RD_vh(v) >> 16 & 4095)
#define BOUND(v) (RD_vh(v) & 0xffff)
#define VA(v) ((u32)RD_va(v))
#define VB(v) ((u32)RD_vb(v))
#define VC(v) ((u32)RD_vc(v))
#define TYPEOF(v) ((u32)RD_m4(v))
#define FULL(v) ((u32)RD_m2(v))
#define STEP(v) ((u32)RD_m3(v))
#define nSucc ((u32)GL(7))
#define nTrue LOW->ntrue
AI const u32 *args(u32 v) { return NARGS(v) == 1 ? at_vc(v) : av + VC(v); }
AI int ispi(u32 v) { u32 k = KIND(v); return k == V_PI || k == V_TYLAM; }
AI u32 rowof(u32 a) { return (u32)ci[a]; }
AI const cell32 *cells(u32 a) { return (const cell32 *)gc + 16u * (rowof(a) - 1); }
AI u32 rank_(u32 a, u32 k) { return (u32)rr[4 * rowof(a) + k]; }
AI int isstruct(u32 a) { return rowof(a) && !rank_(a, 0) && rank_(a, 1) && rank_(a, 3) >> 1; }

AI u64 pairkey(u32 a, u32 b) { return a < b ? (u64)a << 32 | b : (u64)b << 32 | a; }
AI int same(u32 a, u32 b) {
  if (a == b) return KIND(a) != V_TYLAM;
  if (GL(64) != GL(4)) return 0;
  const u64 k = pairkey(a, b);
  const u32 size = (u32)GL(65), m = size - 1;
  const u64 *t = (const u64 *)eq + size;
  for (u32 s = (u32)(k * K1 >> 36) & m; t[s]; s = (s + 1) & m) if (t[s] == k) return 1;
  return 0;
}
// Goal k has the cells from ga[k - 1] to ga[k]: the two sides, then the pairs.
AI u32 pairs(u32 k) { return (u32)(ga[k] - ga[k - 1] - 1); }
AI u32 goalpair(u32 k, u32 i, u32 side) { u64 x = gp[ga[k - 1] + 1 + i]; return (u32)(side ? x : x >> 32); }

enum { GO_CORE, GO_CHEAP, GO_WHNF, GO_UNFOLD, GO_DELTA, GO_KNOWN, GO_NATLIT, GO_NATRED, GO_PRED };
extern u64 W_eqpush(u64, u64), W_eqone(u64, u64), W_eqgo(u64, u64, u64), W_eqclose(u64), W_eqcong(u64, u64), W_eqproof(u64, u64), W_eqbind(u64, u64), W_eqext(u64, u64),
  W_eqstruct(u64, u64), W_record(u64), W_mark(u64), W_reset(void), W_again(void), W_note(u64, u64, u64), W_make(u64, u64, u64, u64);
extern void drive(u32 from, u32 to);
#define GAP (1ull << 31)
#define NOTED (GAP + (1 << 13))

enum { DATASLOTS = 1 << 14, NOKSLOTS = 1 << 16, ASKSLOTS = 1 << 14, STILLSLOTS = 1 << 16 };
enum { PATH = 1 << 16, SEEN = 1 << 22 };
#define FAULTY 1ull
enum { NEARSLOTS = 1 << 12, LOOKS = 1 << 16, ROOMVALS = 1 << 18 };
typedef struct { u32 k, s[2]; } Two;
enum { TWOS = 1 << 23 };
typedef struct {
  u64 data[DATASLOTS], projfn[DATASLOTS], nok[NOKSLOTS], asked[ASKSLOTS];
  u32 still[2][STILLSLOTS], kept, nasked, eager, ntrue, npath[PATH], way[PATH], met[SEEN], ntwo, badA, badB, owedA, owedB, lost, looks, room, reason;
  u64 why;
  u64 near[NEARSLOTS];
  Two two[TWOS];
} Low;
#undef LOW
#define LOW ((Low *)0x10000000ull)
AI int isasked(u32 a, u32 b) {
  u64 k = pairkey(a, b);
  for (u32 s = (u32)(k * K1 >> 50), i = 0; i < ASKSLOTS && LOW->asked[s]; i++, s = (s + 1) & (ASKSLOTS - 1)) if (LOW->asked[s] == k) return 1;
  return 0;
}
