/-! What the search reads. -/

namespace Soulgem.Search

def view : String := r#"
enum { V_SORT = 1, V_LIT, V_STR, V_BYTES, V_VAR, V_LAM, V_PI, V_CAPP, V_HAPP, V_PROJ, V_TYLAM, V_THK };
enum { K_APP, K_LAM, K_PI, K_BVAR, K_SORT, K_CONST, K_LET, K_PROJ, K_NAT, K_STR, K_BYTES };
enum { D_AXIOM = 3, D_THM = 1, D_IND = 2, D_DEF = 4, C_TYPE = 2, C_CTOR, C_REC, C_QUOT };
#define NONE 0xffffffffu
#define BLANK 1
#define WINTAG 0x40000000u
#define K1 0x9e3779b97f4a7c15ull
#define P_ARGS ((1ull << 48) - 1)
inline u32 kindof(u64 n) { u32 k = (u32)(n >> 62); return k != 3 ? k : (u32)(n >> 58 & 15) + 3; }
inline u32 na_(u64 n) { return (u32)(n >> 31) & 0x7fffffff; }
inline u32 nb_(u64 n) { return (u32)n & 0x7fffffff; }
inline u32 la_(u64 n) { return (u32)(n >> 27) & 0x7fffffff; }
// Part `i` of the `let` or projection t.
inline u32 letpart(u32 t, u32 i) { const u64 at = 3ull * la_(nd[t]) + i; return t & WINTAG ? (u32)wt[at] : (u32)lt[at]; }
inline u32 projpart(u32 t, u32 i) { const u64 at = 3ull * la_(nd[t]) + i; return t & WINTAG ? (u32)jw[at] : (u32)jt[at]; }
#define GL(i) (((const u64 *)gl)[i])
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
inline u32 arg(u32 v, u32 i) { return NARGS(v) == 1 ? VC(v) : (u32)av[VC(v) + i]; }
inline int ispi(u32 v) { u32 k = KIND(v); return k == V_PI || k == V_TYLAM; }
inline u32 rowof(u32 a) { return (u32)ci[a]; }
inline const u32 *cells(u32 a) { return (const u32 *)gc + 16u * (rowof(a) - 1); }
inline u32 rank_(u32 a, u32 k) { return (u32)rr[4 * rowof(a) + k]; }
inline int isstruct(u32 a) { return rowof(a) && !rank_(a, 0) && rank_(a, 1) && rank_(a, 3) >> 1; }

inline u64 pairkey(u32 a, u32 b) { return a < b ? (u64)a << 32 | b : (u64)b << 32 | a; }
inline int same(u32 a, u32 b) {
  if (a == b) return KIND(a) != V_TYLAM;
  if (GL(64) != GL(4)) return 0;
  const u64 k = pairkey(a, b);
  const u32 size = (u32)GL(65), m = size - 1;
  const u64 *t = (const u64 *)eq + size;
  for (u32 s = (u32)(k * K1 >> 36); t[s & m]; s++) if (t[s & m] == k) return 1;
  return 0;
}
// Goal k has the cells from ga[k - 1] to ga[k]: the two sides, then the pairs.
inline u32 pairs(u32 k) { return (u32)(ga[k] - ga[k - 1] - 1); }
inline u32 goalpair(u32 k, u32 i, u32 side) { u64 x = gp[ga[k - 1] + 1 + i]; return (u32)(side ? x : x >> 32); }

enum { GO_CORE, GO_CHEAP, GO_WHNF, GO_UNFOLD, GO_DELTA, GO_KNOWN, GO_NATLIT, GO_NATRED, GO_PRED };
#define GAP (1ull << 31)
#define NOTED (GAP + (1 << 13))

enum { DATASLOTS = 1 << 14, NOKSLOTS = 1 << 16, ASKSLOTS = 1 << 14, STILLSLOTS = 1 << 16, KEPTS = 1 << 12 };
enum { PATH = 1 << 16, SEEN = 1 << 22 };
#define FAULTY 1ull
enum { NEARSLOTS = 1 << 12, LOOKS = 1 << 16, ROOMVALS = 1 << 18 };
typedef struct { u32 k, s[2]; } Two;
enum { TWOS = 1 << 23 };
typedef struct {
  u64 data[DATASLOTS], projfn[DATASLOTS], nok[NOKSLOTS], asked[ASKSLOTS], met[SEEN];
  u32 still[2 * STILLSLOTS], kept, nasked, eager, ntrue, npath[PATH], way[PATH], walks, kepts[KEPTS], ntwo, badA, badB, owedA, owedB, lost, looks, room, reason;
  u64 why;
  u64 near[NEARSLOTS];
  Two two[TWOS];
} Low;
#define LOW ((Low *)0x10000000ull)
inline int isasked(u32 a, u32 b) {
  u64 k = pairkey(a, b);
  for (u32 s = (u32)(k * K1 >> 50), i = 0; i < ASKSLOTS && LOW->asked[s]; i++, s = (s + 1) & (ASKSLOTS - 1)) if (LOW->asked[s] == k) return 1;
  return 0;
}
enum { BSCELLS = 1 << 25, TABBITS = 24, LISTMAX = 1 << 22, MAXTARGETS = 4096, MAXWAY = 8192, BLOCKAT = 16 };
enum { MAXVISIT = 1 << 22, MAXROOT = 1 << 14, MAXMOTIVES = 4096, MAXHINT = 1 << 22, MAXNEW = 1 << 22, MAXROWS = 1 << 23, MAXFRAMES = 1 << 21, MAXCTX = 1 << 15, MAXSUB = 1 << 18, MAXENV = 1 << 22, MAXSTK = 1 << 18, WALKS = 1 << 20, MAXPLAN = 1 << 16, MAXHEADS = 1 << 16 };
typedef struct { u64 a, b, v; } Tab;  // v: the value, above it the number of the table that it belongs to
typedef struct { u32 name, np, x, var; } Target;
typedef struct { u32 n, out; } Seg;
typedef struct { u32 tag, nseg, nt, from; Seg seg[4]; const Target *t; } Xf;
typedef struct { u32 a, b, c; } Triple;
typedef struct { u32 kind, a, b, c; } Stage;
typedef struct { u32 t, e, l; } Clo;
typedef struct { Clo c; u32 free, up; } Env;
typedef struct { u32 i; Clo of; } Proj;
typedef struct { u32 g, t, e, d, p, q, r; u16 s; u8 x, note; } Row;
typedef struct { u32 row, cellAt, ncell, rowAt, nrow, frameAt, nframe; } Plan;
enum { MAXLV = 1 << 12 };
typedef struct {
  u32 walk, bsn, tabMask, tabUsed, tabFrom, bfail, xftag, anyFrame, q0, np0, nt0, sort0, ninst, theRec, nmot, argc, miss, rest,
    nmet, nvisit, nroot, rootStep, rootMet, plist, nlist, nneed, nterms, arg, nhint, base, lbase, nstage, nnew, nlevel, nrow, nframe, nenv, nlsub, nlval, nplev, nstk, nproj, nplan, atPlan, cellAt, rowAt, frameAt, runEnd,
    offs, lvtag, nlv, nlvid, twins, minor, nfield, nhyp, nheads, way;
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
  Tab tab[2 << TABBITS];
  u64 tabMark;
} Fill;
#define Z (*(Fill *)0x80000000ull)
enum { WHY = 257, NOROOM = 2 };
static u32 now, at, tried, planned, judging, washed, asking;
void op_nodes(void) {
  for (u32 i = 0; i < Z.nstage; i++) { const Stage *s = Z.stage + i; W_note(0, 4ull * i, s->kind); W_note(0, 4ull * i + 1, s->a); W_note(0, 4ull * i + 2, s->b); W_note(0, 4ull * i + 3, s->c); }
  planned = 1;
  W_nodes(Z.nstage);
}
void op_block(void) { W_bblock(); }
static u32 mine;  // the number of the run plus one
inline u32 running(void) { return mine; }
"#

end Soulgem.Search
