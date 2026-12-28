// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// The loader: fills the columns of R from the text of the input. Nothing it does is trusted: where it is wrong, or the
// text not in the usual spelling, the proved programs refuse.
#include "cols.h"
#include "own.h"
#include "natives.h"
#ifndef CUT
#define CUT (16ull << 20)
#define FEW 2
#define LEAST 32768ull
#endif
enum { APP, LAM, PI, BVAR = 48, SORT, CONST, LET, PROJ, NAT, STR, BYTES };
enum { AXIOM, QUOT, IND, OPAQUE, THM, DEF };
#define NONE 0xffffffffu
#define WIDE (1u << 30)
#define PARAM (1u << 31)
#define NEED(c) do { if (UNLIKELY(!(c))) stop(); } while (0)
typedef const u8 *P;
typedef uint16_t u16;
static u32 format;
static int certain;  // whether the whole text has been looked at, and its format is 3.2.0
// Says that the file has a fault. The program ends with 1 only if its proved part refuses the file as well.
static void fault(void) { if (!certain) stop(); put_gl(FLAWED, 1); }

// Cells of the scratch arrays. A run has at most 2^27 bytes, and the line of a node at least 20.
enum { RUNS = 16382, LOOK = 48 << 20, NODES = 1 << 23, LISTS = 1 << 22, LEVELS = 1 << 24, LEVELNODES = 1 << 16, NAMES = 1 << 28,
  CONSTS = 1 << 22, DECLS = 1 << 22, RULES = 1 << 22, ITEMS = 1 << 22, LIMBS = 1 << 18, LOOKED = 1 << 24, SORTED = 1 << 26, CLEAN = 1 << 28, SLOTS = 1 << 10 };
typedef struct { u32 a, b, c; } Triple;
typedef struct { u64 from, to; u32 node, name, level, decl, mixed, last; } Run;  // `last`: the latest run that declares a name used here
// More nodes than a file has: their numbers and those of a run behind them fit a cell.
#define IDS 0xff000000u
// All scratch lies below 4 GiB, zero at the start. The rows of a run stand here, those of the file in the columns.
struct Low {
  u64 raw_[NODES], limbs_[LIMBS];
  Triple tri_[NODES];
  u32 places_[NODES], given_[NODES];
  u16 uses_[NAMES];
  u32 sequence_[DECLS], walk_[NODES + DECLS];
  u64 trail_[NODES + DECLS];
  u64 live_[NODES / 64 + 1], leaves_[NODES / 64 + 1], fair_[NODES / 64 + 1];
  union { u32 slots_[LISTS], sizes_[LEVELS]; };  // the levels are looked at when all lists are there
  u32 items_[ITEMS], merged_[SORTED], consts_[CONSTS][16], decls_[DECLS][8], rules_[RULES][4];
  u8 open_[LEVELS], own_[NODES + DECLS], over_[NODES], clean_[CLEAN + 64];
  Run run_[RUNS + 1];
};
#define TOP 0xc0000000ull
_Static_assert(LOW >> 32 || LOW + sizeof(struct Low) <= TOP, "scratch");
#define L ((struct Low *)LOW)
#define raw L->raw_
#define live L->live_
#define leaves L->leaves_
#define fair L->fair_
#define limbs L->limbs_
#define tri L->tri_
#define nameat L->places_
#define given L->given_
#define uses L->uses_
#define sequence L->sequence_
#define walk L->walk_
#define trail L->trail_
#define slots L->slots_
#define items L->items_
#define sizes L->sizes_
#define merged L->merged_
#define consts L->consts_
#define decls L->decls_
#define rules L->rules_
#define own L->own_
#define over L->over_
#define clean L->clean_
#define run L->run_
#define opens L->open_
// Scratch that grows with the file stands in columns: from cell BEHIND on, which no proved program reads, or in cells filled later.
#define BEHIND (1ull << 31)
#define heads (n3 + BEHIND)
#define tainted (dp + BEHIND)
#define declof n1
AI void sethead(u64 i, u32 v) { put_n3(BEHIND + i, v); }
AI void settaint(u64 t, u8 v) { put_dp(BEHIND + t, v); }
static P here;       // where `text_` and `numbers_` start and stop; no store may go through the address of a local
static P base, end;  // the text of the run that is read
static int odd;      // whether the text is not in the printer's form
static int marred;   // whether a string or a byte literal of the text has a fault; no exit rests on it
static u64 cleanfrom, cleanto;  // the bytes of the file that `clean` holds
static u32 low;       // the first node of the run, down to a multiple of 64
static u32 nruns, first, have, ntri, nlets, nprojs, ncon, ndec, nrul, allc, alld, allr, kept, keptnames, words, chars, longs;
static u32 firstName, endName, firstLevel, endLevel;
// While the runs are read, from the last to the first, `uses` has for a name the first run known to use it, plus one, and OLD if a run
// behind that one declares it. The names of a run by first use stand in `walk`, and `sequence` has how many stand before a declaration's line; `given` has for a name of the run its declaration there, plus one.
// A declaration whose name is older has its terms in the table.
enum { OLD = 1 << 15, EARLY = 1 << 14, RUNOF = EARLY - 1 };
static u32 reads, firsts;
static u32 crossed, ahead, arranged, firsttext;  // whether a run uses a name that a later one declares (then `last` is set); the last run that declares a name used since the last declaration; whether the rows of the run have another order than its lines; the declarations before its first text
static u32 earlyname[OWNS];
// Further lines of the first run with a name of `earlyname` or `earlytext`, each with the first line of that name.
enum { MORE = 64 };
static u32 more[MORE][2], nmore;
AI u32 firstline(u32 a) { for (u32 i = 0; i < nmore; i++) if (more[i][0] == a) return more[i][1]; return a; }
static void noted(u32 *at, u32 id) {
  if (!*at) *at = id;
  else if (*at != id && firstline(id) == id && nmore < MORE) { more[nmore][0] = id; more[nmore++][1] = *at; }
}

AI u64 ld8(P p) { u64 x; __builtin_memcpy(&x, p, 8); return x; }
AI u32 pop(u64 x) { return (u32)__builtin_popcountll(x); }
AI int digit(u8 c) { return (u8)(c - '0') < 10; }
// The number at *pp, by eight digits at once. What stands behind a number, one of , } ] ", differs from a digit in the upper half.
#define UPPER 0xf0f0f0f0f0f0f0f0ull
// After Daniel Lemire, "Quickly parsing eight digits" (2018).
AI u32 eight(u64 x) {
  x = x * 10 + (x >> 8);
  return (u32)(((x & 0x000000FF000000FFull) * 0x000F424000000064ull + ((x >> 16) & 0x000000FF000000FFull) * 0x0000271000000001ull) >> 32);
}
AI u64 num(P *pp) {
  const u64 d = ld8(*pp) ^ 0x3030303030303030ull, no = d & UPPER;
  if (LIKELY(no)) {
    const u32 bits = (u32)__builtin_ctzll(no) & ~7u;
    *pp += bits >> 3;
    return eight(d << (-bits & 63));
  }
  P p = *pp + 8;
  u64 x = eight(d);
  while (digit(*p)) x = x * 10 + *p++ - '0';
  *pp = p;
  return x;
}
#define NUM(skip) (p += (skip), num(&p))
#define LEN(s) (sizeof(s) - 1)
AI int same(P p, const char *s, u32 n) { for (u32 i = 0; i < n; i++) if (p[i] != (u8)s[i]) return 0; return 1; }
#define IS(p, s) same(p, s, LEN(s))
AI u64 newline(u64 i, u64 n) {
  for (; i < n; i += 8) {
    const u64 d = ld8(tx + i) ^ 0x0a0a0a0a0a0a0a0aull, z = (d - 0x0101010101010101ull) & ~d & 0x8080808080808080ull;
    if (z) { i += (u32)__builtin_ctzll(z) >> 3; break; }
  }
  return i < n ? i : n;
}
// Behind the digits at p.
AI P past(P p) {
  const u64 no = (ld8(p) ^ 0x3030303030303030ull) & UPPER;
  if (LIKELY(no)) return p + ((u32)__builtin_ctzll(no) >> 3);
  for (p += 8; digit(*p);) p++;
  return p;
}
AI P lineend(P p) { while (*p > '\n') p++; return p; }

// The marks of a run stand in `live`, for node 64 w + j of `low` on in bit 63 - j of word w, so that the last node is found first;
// those of earlier runs in `rb`.
AI void earlier(u64 id) { const u32 x = (u32)rb[id >> 5]; if (UNLIKELY(!(x >> (id & 31) & 1))) put_rb(id >> 5, x | 1u << (id & 31)); }
AI void mark(u32 id) {
  const u32 k = id - low;
  if (LIKELY(k < NODES)) { live[k >> 6] |= 1ull << 63 >> (k & 63); return; }
  earlier(id);
}
// A part stands before what it is a part of, so that no walk over levels or terms goes round.
AI u32 before_(u32 id) { NEED(id < first + have); return id; }
AI void child(u32 id) { if (before_(id) < first) earlier(id); }
AI u32 rank(u64 id) { return (u32)rc[id >> 5] + pop(rb[id >> 5] & ((1u << (id & 31)) - 1)); }

// Name v of the file is marked as node NAME + v. Until every mark is there, an entry of a list of names has bit 31.
#define NAME (1ull << 33)
// Cell TWINS + v of `nm`: how far before v the first line with the same name is.
#define TWINS (1u << 31)
static int twins;  // whether some name of the file has two lines
AI u32 origin(u32 v) { NEED(v < NAMES); return UNLIKELY(twins) ? v - (u32)nm[TWINS + v] : v; }
AI u32 markname(u32 v) { v = origin(v); earlier(NAME + v); return v; }
AI int isnamed(u32 v) { return rb[(NAME + v) >> 5] >> (v & 31) & 1; }
AI u32 ranked(u32 v) { return rank(NAME + v); }
static u32 list(const u32 *l, u32 n) {
  if (!n) return 0;
  u64 h = n;
  for (u32 i = 0; i < n; i++) h = (h ^ l[i]) * 0x9e3779b97f4a7c15ull, h ^= h >> 29;
  const u32 o = words;
  for (u32 tries = 0, s = (u32)h & (LISTS - 1); tries < 64; tries++, s = (s + 1) & (LISTS - 1)) {
    const u32 q = slots[s];
    if (!q) { slots[s] = o; break; }
    if (dw[q] != n) continue;
    u32 i = 0;
    while (i < n && dw[q + 1 + i] == l[i]) i++;
    if (i == n) return q;
  }
  NEED(o + (u64)n < 1u << 27);
  put_dw(o, n);
  for (u32 i = 0; i < n; i++) put_dw(o + 1 + i, l[i]);
  words = o + n + 1;
  return o;
}
// Reads the list whose bracket is at `here`; its length.
static u32 numbers_(void) {
  P p = here + 1;
  u32 n = 0;
  if (*p == ']') p++;
  else do { NEED(n < ITEMS); items[n++] = (u32)num(&p); } while (*p++ == ',');
  here = p;
  return n;
}
AI u32 numbers(P *pp, int fill) { here = *pp; const u32 n = numbers_(); *pp = here; return fill ? list(items, n) : 0; }
static u32 names_(int fill) {
  const u32 n = numbers_();
  if (!fill) return 0;
  for (u32 i = 0; i < n; i++) items[i] = markname(items[i]) | PARAM;
  return list(items, n);
}
AI u32 names(P *pp, int fill) { here = *pp; const u32 o = names_(fill); *pp = here; return o; }
static u32 hex(u8 c) { return (c & 15) + 9u * (c >> 6); }
AI int xdigit(u8 c) { return digit(c) || (c >= 'a' && c <= 'f'); }
// Behind the character at p that has more than one byte; 0 if it is not UTF-8.
static P utf8(P p) {
  const u32 c = *p, n = c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4;
  int fits = c >= 0xc2 && c < 0xf5 && (c != 0xe0 || p[1] >= 0xa0) && (c != 0xed || p[1] < 0xa0) && (c != 0xf0 || p[1] >= 0x90) && (c != 0xf4 || p[1] < 0x90);
  for (u32 i = 1; fits && i < n; i++) fits = p[i] >> 6 == 2;
  return fits ? p + n : 0;
}
static P wide(P p) { const P q = utf8(p); if (!q) fault(); return q ? q : p + 1; }
static u32 text_(void) {
  P p = here;
  const u32 from = chars;
  u32 o = from;
  for (; *p != '"'; o++) {
    u32 c = *p++;
    NEED(c >= ' ');
    if (UNLIKELY(c >= 0x80)) for (const P q = wide(p - 1); p < q; c = *p++) put_nb(o++, c);
    else if (c == '\\') {
      c = *p++;
      if (c == 'u') { c = hex(p[2]) << 4 | hex(p[3]); p += 4; }
      else c = c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c == 'b' ? '\b' : c == 'f' ? '\f' : c;
    }
    put_nb(o, c);
  }
  NEED(o < 1u << 31);
  chars = o;
  here = p;
  return from;
}
AI u32 text(P *pp) { here = *pp; const u32 o = text_(); *pp = here; return o; }
// The node word of the number whose digits start at p.
static u64 number(P p) {
  u64 x = 0;
  u32 n = 0;
  P q = p;
  while (digit(*q)) q++;
  if (q - p < 10) { while (p < q) x = x * 10 + *p++ - '0'; return (u64)NAT << 58 | x << 27; }
  for (u32 k = (u32)(q - p) % 9; p < q; k = 9) {
    u64 add = 0, by = 1;
    for (; k; k--) add = add * 10 + *p++ - '0', by *= 10;
    for (u32 i = 0; i < n; i++) { add += limbs[i] * by; limbs[i] = (u32)add; add >>= 32; }
    if (add) { NEED(n < LIMBS); limbs[n++] = add; }
  }
  if (n == 1 && limbs[0] < 1u << 31) return (u64)NAT << 58 | limbs[0] << 27;
  const u32 o = longs;
  for (u32 i = 0; i < n; i++) put_ld(o + i, limbs[i]);
  longs = o + n;
  return (u64)NAT << 58 | (u64)o << 27 | n;
}

#include "form.h"

AI void node(u64 w) { NEED(have < NODES); raw[have++] = w; }
AI void leaf(u32 kind, u64 a, u64 b) { const u32 k = first - low + have; leaves[k >> 6] |= 1ull << 63 >> (k & 63); node((u64)kind << 58 | a << 27 | b); }
// Without a test of `have`: a run has at most 2^27 / 27 such lines, and what follows `raw` is scratch too.
// A part has 31 bits there; from node 2^31 on bit 31 of both stands in `over`, and in `mk` until the places of the parts are known.
#define FAR(id) UNLIKELY((id) >= PARAM - NODES)
AI void pair(u64 kind, u32 a, u32 b) {
  child(a); child(b);
  if (FAR(first)) over[have] = (u8)(a >> 31 | b >> 31 << 1);
  raw[have++] = kind << 62 | (u64)(a & ~PARAM) << 31 | (b & ~PARAM);
}
AI u32 part1(u32 i) { return ((u32)(raw[i] >> 31) & ~PARAM) | (FAR(first) ? (over[i] & 1u) << 31 : 0); }
AI u32 part2(u32 i) { return ((u32)raw[i] & ~PARAM) | (FAR(first) ? over[i] >> 1 << 31 : 0); }
AI void triple(u32 kind, u32 a, u32 b, u32 c) {
  if (kind == LET) { child(a); child(b); }
  child(c);
  node((u64)kind << 58 | (u64)ntri << 27);
  tri[ntri++] = (Triple){a, b, c};
}
AI P binder(P p, u32 *type, u32 *body) {
  p += *p == 'd' ? LEN("default") : *p == 's' ? LEN("strictImplicit") : p[1] == 'm' ? LEN("implicit") : LEN("instImplicit");
  *body = (u32)NUM(LEN("\",\"body\":"));
  p = past(p + LEN(",\"name\":"));
  *type = (u32)NUM(LEN(",\"type\":"));
  return p;
}
static u32 *newconst(u32 kind) {
  NEED(ncon + 1 < CONSTS);
  u32 *r = consts[ncon++];
  for (u32 i = 0; i < 16; i++) r[i] = 0;
  r[1] = kind;
  return r;
}
AI P flag(P p, u32 *r, u32 bit) { const int t = *p == 't'; r[10] |= (u32)t << bit; return p + (t ? 4 : 5); }
#define FLAG(key, bit) p = flag(p + LEN(key), r, bit)
#define LIST(cell, key) p += LEN(key), r[cell] = names(&p, fill)
#define CELL(cell, key) r[cell] = (u32)NUM(LEN(key))
#define NAMED(cell, key) r[cell] = origin((u32)NUM(LEN(key)))
#define ROOT(cell, key) CELL(cell, key); root(r[cell], fill)
AI void root(u32 v, int fill) { before_(v); if (fill) mark(v); }
static P ctorline(P p, int fill) {
  u32 *r = newconst(3);
  CELL(9, "{\"cidx\":"); NAMED(3, ",\"induct\":"); FLAG(",\"isUnsafe\":", 0); LIST(5, ",\"levelParams\":"); NAMED(0, ",\"name\":");
  CELL(12, ",\"numFields\":"); CELL(8, ",\"numParams\":"); ROOT(6, ",\"type\":");
  return p + 1;
}
static P recline(P p, int fill) {
  u32 *r = newconst(4);
  LIST(3, "{\"all\":"); FLAG(",\"isUnsafe\":", 0); FLAG(",\"k\":", 1); LIST(5, ",\"levelParams\":"); NAMED(0, ",\"name\":");
  CELL(9, ",\"numIndices\":"); CELL(12, ",\"numMinors\":"); CELL(11, ",\"numMotives\":"); CELL(8, ",\"numParams\":");
  p += LEN(",\"rules\":[");
  r[4] = nrul;
  while (*p != ']') {
    NEED(nrul + 1 < RULES);
    u32 *g = rules[nrul++];
    if (*p == ',') p++;
    g[0] = origin((u32)NUM(LEN("{\"ctor\":"))); g[1] = (u32)NUM(LEN(",\"nfields\":")); g[2] = (u32)NUM(LEN(",\"rhs\":"));
    root(g[2], fill);
    p++;
  }
  r[7] = nrul - r[4];
  p++;
  ROOT(6, ",\"type\":");
  return p + 1;
}
static P typeline(P p, int fill) {
  u32 *r = newconst(2);
  LIST(3, "{\"all\":"); LIST(4, ",\"ctors\":");
  if (IS(p, ",\"hasEta\":")) {
    r[10] = 4;
    FLAG(",\"hasEta\":", 6); FLAG(",\"hasLargeElim\":", 7); FLAG(",\"hasProjections\":", 5); FLAG(",\"isImpredicative\":", 3); FLAG(",\"isK\":", 4); FLAG(",\"isRec\":", 1);
  } else { FLAG(",\"isRec\":", 1); FLAG(",\"isReflexive\":", 3); }
  FLAG(",\"isUnsafe\":", 0); LIST(5, ",\"levelParams\":"); NAMED(0, ",\"name\":");
  CELL(9, ",\"numIndices\":"); CELL(7, ",\"numNested\":"); CELL(8, ",\"numParams\":"); ROOT(6, ",\"type\":");
  return p + 1;
}
AI void copyrow(u32 to, u32 from) { for (u32 k = 0; k < 16; k++) consts[to][k] = consts[from][k]; }
#define EACH(one) while (*p != ']') { if (*p == ',') p++; p = one(p, fill); } p++
static P blockline(P p, u32 *d, int fill) {
  const u32 from = ncon;
  p += LEN("{\"inductive\":{\"ctors\":[");
  EACH(ctorline);
  d[3] = ncon - from;
  p += LEN(",\"recs\":[");
  EACH(recline);
  d[4] = ncon - from - d[3];
  p += LEN(",\"types\":[");
  const u32 types = ncon;
  EACH(typeline);
  const u32 k = d[2] = ncon - types;
  NEED(ncon + (u64)k < CONSTS);
  for (u32 i = ncon; i-- > from;) copyrow(i + k, i);
  for (u32 i = 0; i < k; i++) copyrow(from + i, types + k + i);
  return lineend(p) + 1;
}
static u8 ends[256];  // by length and last byte: whether some of these names ends so
AI u32 ending(u32 n, u32 last) { return (n * 37 + last) & 255; }
static void foldends(void) {
  for (u32 k = 0; k < sizeof(opnames) / sizeof(opnames[0]); k++) {
    u32 n = 0, l = 0;
    for (; opnames[k][n]; n++) l = opnames[k][n] == '.' ? 0 : l + 1;
    if (n) ends[ending(l, (u8)opnames[k][n - 1])] = 1;
  }
}
// The prefix of name a of the run; `here` is where its last part starts. NONE if that is a number.
static u32 prefix(u32 a) {
  P p = base + nameat[a - firstName];
  if (*p != 's') return NONE;
  const u32 q = (u32)NUM(LEN("str\":{\"pre\":"));
  here = p + LEN(",\"str\":\"");
  return q;
}
static int meant(u32 a) {
  if (a < firstName) return 1;
  if (a >= endName || prefix(a) == NONE) return 0;
  u32 m = 0;
  while (here[m] != '"' && here[m] > '\n') m++;
  if (!m || !ends[ending(m, here[m - 1])]) return 0;
  for (u32 k = 0; k < sizeof(opnames) / sizeof(opnames[0]); k++) {
    const char *const s = opnames[k];
    u32 n = 0, x = a;
    while (s[n]) n++;
    for (;;) {
      if (x < firstName) return 1;
      const u32 q = prefix(x);
      if (q == NONE || q >= x) break;
      u32 l = 0;
      while (l < n && s[n - 1 - l] != '.') l++;
      if (!same(here, s + n - l, l) || here[l] != '"') break;
      n -= l;
      x = q;
      if (!n || !x) { if (!n && !x) return 1; break; }
      n--;
    }
  }
  return 0;
}
// The constants that a text stands for, each as the place of its prefix here and its last part; where the first run names them; whether name a is one.
static const struct { u8 before; char last[12]; } texts[] = {{0, ""}, {0, "String"}, {1, "ofList"}, {0, "Char"}, {3, "ofNat"}, {0, "ByteArray"}, {5, "mk"}, {0, "Array"}, {7, "mk"}, {0, "UInt8"}, {9, "ofNat"}, {0, "List"}, {11, "nil"},
  {11, "cons"}, {0, "Nat"}, {14, "zero"}, {14, "succ"}};
enum { TEXTS = sizeof(texts) / sizeof(texts[0]) };
static u32 earlytext[TEXTS];
AI int ending_in(P p, const char *s) { u32 n = 0; while (s[n]) n++; return same(p, s, n) && p[n] == '"'; }
static u32 textname(u32 a) {
  u32 q = 0;
  if (a >= firstName && (a >= endName || (q = prefix(a)) == NONE || q >= a)) return 0;
  const P s = here;
  for (u32 k = 1; k < TEXTS; k++) {
    if (a < firstName) { if (a && earlytext[k] == firstline(a)) return k; continue; }
    if (ending_in(s, texts[k].last)) { const u32 b = q ? textname(q < firstName ? origin(q) : q) : 0; if (b == texts[k].before && !q == !b) return k; }
  }
  return 0;
}
static u32 walked, known;
static u32 together;  // the terms of all runs are common ones
static int maybe(u32 t) {
  if (t < known) return (int)(fair[t >> 6] >> (t & 63) & 1);
  if (t < first || ++walked > 4096) return 1;
  const u64 x = raw[t - first];
  const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
  if (kind < BVAR) return maybe(part1(t - first)) && maybe(part2(t - first));
  if (kind != CONST) return kind == BVAR || (kind == SORT && !a);
  static const u8 named[6] = {OWN_Nat, OWN_Nat_zero, OWN_Nat_succ, OWN_Nat_rec, OWN_False, OWN_Eq};
  const u32 name = firstline(a);
  int all = 1;
  for (u32 i = 0; i < 6; i++) { const u32 q = earlyname[named[i]]; if (q == name) return 1; all &= q != 0; }
  return !all;
}
// Cell 6 of a declaration of the run: whether its terms are in the table.
static void keepdecl(u32 *d) { d[6] = 1; mark(consts[d[1]][6]); if (d[0] == DEF) mark(d[5]); else child(d[5]); }
static void plain(u32 *d) {
  const u32 *r = consts[d[1]];
  NEED(r[0] < NAMES);
  if (r[0] >= firstName && r[0] < endName) given[r[0] - firstName] = ndec;
  walked = 0;
  if (together || (r[6] | (d[0] == DEF ? d[5] : 0)) >> 31 || uses[r[0]] || r[10] & 1 || meant(r[0]) || (d[0] == THM && maybe(r[6]))) keepdecl(d);
  else { child(r[6]); child(d[5]); }
}
// A node of the table names a: its declaration is before the node in the run, or its name was in use when it was read.
AI void needed(u32 a) {
  if (a < firstName || a >= endName) return;
  const u32 i = given[a - firstName];
  if (!i || i > ndec) return;
  u32 *const d = decls[i - 1];
  if (d[0] >= OPAQUE && !d[6] && consts[d[1]][0] == a) keepdecl(d);
}
// The run of this declaration must stand with a later one, up to run `ahead`.
static void cross(void) {
  crossed = 1;
  if (ahead > run[reads].last) run[reads].last = ahead;
  ahead = 0;
}
// Names that a later run declares and only terms behind the last declaration of this run use: a block may stand in later runs than its terms.
static void aheads(void) {
  for (u32 c = 0; c < allc; c++) if (uses[(u32)gc[16ull * c]] == (OLD | (reads + 1)) && (gc[16ull * c + 1] < 2 || gc[16ull * c + 1] > 4)) { cross(); return; }
  for (u32 i = 0; i < firsts; i++) if (uses[walk[i]] & OLD) uses[walk[i]] = (u16)(OLD | (ahead + 1));
  ahead = 0;
}
static P declline(P p, int fill) {
  NEED(ndec + 1 < DECLS);
  if (fill && UNLIKELY(ahead)) cross();
  sequence[ndec] = firsts;
  u32 *d = decls[ndec++];
  for (u32 i = 0; i < 8; i++) d[i] = 0;
  d[1] = ncon;
  if (p[2] == 'i') { d[0] = IND; return blockline(p, d, fill); }
  u32 *r = newconst(p[2] == 'q' ? 5 : 1);
  switch (p[2]) {
    case 'd': d[0] = DEF; p += LEN("{\"def\":{"); break;
    case 't': d[0] = THM; p += LEN("{\"thm\":{"); break;
    case 'a': d[0] = AXIOM; p += LEN("{\"axiom\":{"); break;
    case 'o': d[0] = OPAQUE; p += LEN("{\"opaque\":{"); break;
    default:
      d[0] = QUOT; p += LEN("{\"quot\":{\"kind\":\"");
      d[5] = *p == 't' ? 0 : *p == 'c' ? 1 : *p == 'l' ? 2 : 3;
      p += d[5] == 3 ? LEN("ind\",") : LEN("type\",");
  }
  if (d[0] >= OPAQUE) { LIST(3, "\"all\":"); p++; }
  if (d[0] == DEF) {
    p += LEN("\"hints\":");
    if (*p == '"') { r[2] = p[1] == 'a'; p += LEN("\"abbrev\","); } else { CELL(2, "{\"regular\":"); r[2] += 2; p += 2; }
  }
  if (d[0] == AXIOM || d[0] == OPAQUE) { FLAG("\"isUnsafe\":", 0); p++; }
  LIST(5, "\"levelParams\":"); NAMED(0, ",\"name\":");
  if (d[0] == DEF) {
    p += LEN(",\"safety\":\"");
    r[10] = *p == 's' ? 0 : *p == 'u' ? 1 : 3;
    p += *p == 's' ? LEN("safe\"") : *p == 'u' ? LEN("unsafe\"") : LEN("partial\"");
  }
  CELL(6, ",\"type\":");
  before_(r[6]);
  if (d[0] >= OPAQUE) { d[5] = before_((u32)NUM(LEN(",\"value\":"))); if (fill) plain(d); } else root(r[6], fill);
  return lineend(p) + 1;
}
static P nameline(P p) {
  const u32 id = (u32)NUM(LEN("{\"in\":"));
  if (firstName == NONE) firstName = endName = id;
  NEED(id == endName && id < NAMES);
  endName++;
  NEED(id - firstName < NODES);
  nameat[id - firstName] = (u32)(p + 2 - base);
  if (certain && p[2] == 's') { const u32 o = chars; prefix(id); text_(); chars = o; }
  return lineend(p) + 1;
}
// The marked names of the run go to `nm`, the last one first, so that each comes after all that have it as prefix.
NI void namerows(void) {
  if (firstName == NONE) return;
  for (u32 a = endName; a-- > firstName;) if (isnamed(a)) {
    P p = base + nameat[a - firstName];
    const u64 k = 4ull * keptnames++;
    u32 q;
    if (*p == 's') {
      q = prefix(a);
      const u32 o = text_();
      put_nm(k, 1); put_nm(k + 2, o); put_nm(k + 3, chars - o);
    } else {
      put_nm(k, 2);
      put_nm(k + 2, NUM(LEN("num\":{\"i\":")));
      q = (u32)NUM(LEN(",\"pre\":"));
    }
    NEED(q < a);
    put_nm(k + 1, markname(q));
  }
}
static P levelline(P p) {
  const u32 id = (u32)NUM(LEN("{\"il\":"));
  if (firstLevel == NONE) firstLevel = endLevel = id;
  NEED(id == endLevel && id < LEVELS);
  endLevel++;
  p += 2;
  const u64 kind = *p == 's' ? 0 : *p == 'p' ? 1 : *p == 'm' ? 2 : 3;
  u64 a = NUM(kind == 0 ? LEN("succ\":") : kind == 1 ? LEN("param\":") : kind == 2 ? LEN("max\":[") : LEN("imax\":["));
  const u64 b = kind < 2 ? 0 : NUM(1);
  if (kind == 1) a = markname((u32)a);
  put_rl(id, kind << 62 | a << 31 | b);
  return lineend(p) + 1;
}
AI P constline(P p, int fill) {
  const u32 name = origin((u32)NUM(LEN("{\"const\":{\"name\":")));
  if (fill) {
    if ((uses[name] & RUNOF) != reads + 1) {
      if (UNLIKELY(uses[name] & OLD)) {
        const u32 r = (uses[name] & RUNOF) - 1;
        if (r > ahead) ahead = r;
      }
      uses[name] = (u16)((uses[name] & OLD) | (reads + 1));
      walk[firsts++] = name;
      markname(name);
    }
  }
  p += LEN(",\"us\":");
  leaf(CONST, name, numbers(&p, fill));
  return lineend(p) + 1;
}
AI P exprline(P p) {
  if (LIKELY(p[2] == 'l' && p[3] == 'a')) {
    u32 a, b;
    p = binder(p + LEN(",\"lam\":{\"binderInfo\":\""), &a, &b);
    pair(LAM, a, b);
    return p + 3;
  }
  switch (p[2]) {
    case 'p': {
      const u32 i = (u32)NUM(LEN(",\"proj\":{\"idx\":")), of = (u32)NUM(LEN(",\"struct\":")), of_ = origin((u32)NUM(LEN(",\"typeName\":")));
      triple(PROJ, of_, i, of);
      break;
    }
    case 'l': {
      const u32 body = (u32)NUM(LEN(",\"letE\":{\"body\":"));
      NUM(LEN(",\"name\":"));
      p += p[LEN(",\"nondep\":")] == 't' ? LEN(",\"nondep\":true") : LEN(",\"nondep\":false");
      const u32 type = (u32)NUM(LEN(",\"type\":")), value = (u32)NUM(LEN(",\"value\":"));
      triple(LET, type, value, body);
      break;
    }
    case 's':
      if (p[3] == 'o') leaf(SORT, NUM(LEN(",\"sort\":")), 0);
      else { leaf(STR, (u64)(p + LEN(",\"strVal\":\"") - base), 0); if (ndec < firsttext) firsttext = ndec; }
      break;
    case 'n': leaf(NAT, (u64)(p + LEN(",\"natVal\":\"") - base), 0); break;
    default: stop();
  }
  return lineend(p) + 1;
}
AI int isdecl(P p) { const u8 c = p[2]; return c == 'd' || c == 't' || c == 'o' || c == 'q' || (c == 'a' && p[3] == 'x') || (c == 'i' && p[3] == 'n' && p[4] == 'd'); }
static void taint(u32 i, u32 at);
static void taintdecl(u32 i, u32 at);
// The lines from p to e. The first reading also writes names, levels and lists; the second one carries the outside mark.
AI void lines(P p, P e, int fill) {
  u32 width = 0, until = 0;  // digits of the next number of a node, up to which one
  while (p < e) {
    if (UNLIKELY(first + have >= until)) for (until = 10, width = 1; first + have >= until && width < 10; width++) until = width < 9 ? until * 10 : NONE;
    if (LIKELY(p[2] == 'a' && p[3] == 'p')) {
      const u32 a = (u32)NUM(LEN("{\"app\":{\"arg\":")), f = (u32)NUM(LEN(",\"fn\":"));
      pair(APP, f, a);
      p += LEN("},\"ie\":}\n") + width;
    } else if (p[2] == 'i' && p[3] == 'e') {
      p += LEN("{\"ie\":") + width;
      p = exprline(p);
    } else if (p[2] == 'f') {
      u32 a, b;
      p = binder(p + LEN("{\"forallE\":{\"binderInfo\":\""), &a, &b);
      pair(PI, a, b);
      p += LEN("},\"ie\":}\n") + width;
    } else if (p[2] == 'c') p = constline(p, fill);
    else if (p[2] == 'b') {
      if (p[3] == 'v') { const u64 i = NUM(LEN("{\"bvar\":")); leaf(BVAR, i >> 31 ? 0x7fffffff : i, 0); }
      else { leaf(BYTES, (u64)(p + LEN("{\"byteArrayVal\":\"") - base), 0); if (ndec < firsttext) firsttext = ndec; }
      p = lineend(p) + 1;
    } else if (p[2] == 'i' && p[3] == 'n' && p[4] == '"') { p = fill ? nameline(p) : lineend(p) + 1; continue; }
    else if (p[2] == 'i' && p[3] == 'l') { p = fill ? levelline(p) : lineend(p) + 1; continue; }
    else if (isdecl(p)) { p = declline(p, fill); if (!fill && !arranged) taintdecl(ndec - 1, have); continue; }
    else stop();
    if (!fill && !arranged) taint(have - 1, have - 1);
  }
  NEED(p == e);
}
NI void firstlines(P p, P e) { lines(p, e, 1); }
NI void secondlines(P p, P e) { lines(p, e, 0); }

static u64 got(u64 at, u64 n) { const u64 k = fetch(at, n); NEED(k <= n); return k; }
static u64 length(void) {
  if (!got(0, 1)) return 0;
  u64 lo = 0, hi = 1;
  while (got(hi, 1)) { lo = hi; hi *= 2; NEED(hi < 1ull << 46); }
  while (hi - lo > 1) { const u64 mid = lo + (hi - lo) / 2; if (got(mid, 1)) lo = mid; else hi = mid; }
  return hi;
}
// A file for less than two runs of CUT: up to FEW runs of at least LEAST bytes, each up to the end of a declaration nearest to an equal share. One run if the text has a fault: then its line is read before any record is checked.
static void fewcuts(u64 size) {
  together = 1;
  const u64 part = marred || gl[FLAWED] ? size : size / FEW > LEAST ? size / FEW : LEAST;
  u64 at = 0, before = 0;
  NEED(got(0, size) == size);
  for (u64 i = newline(0, size); i < size && at + part + part / 2 < size;) {
    const u64 j = newline(i + 1, size);
    if (j < size && isdecl(tx + i + 1)) {
      const u64 e = j + 1;
      while (at + part + part / 2 < size && at + part <= e) {
        const u64 to = before > at && at + part - before < e - at - part ? before : e;
        NEED(nruns < RUNS);
        run[nruns].from = at; run[nruns++].to = at = to;
        if (at == e) break;
      }
      before = e;
    }
    i = j;
  }
  if (at < size) { run[nruns].from = at; run[nruns++].to = size; }
}
static void cuts(u64 size) {
  if (size <= CUT + CUT / 2) { fewcuts(size); return; }
  const u64 least = size / (RUNS - 12), cut = least > CUT ? least : CUT;
  for (u64 at = 0;;) {
    NEED(nruns < RUNS);
    run[nruns].from = at;
    if (at + cut + cut / 2 >= size) { run[nruns++].to = size; return; }
    u64 found = 0, line = 0;
    const u64 most = size - at - cut < LOOK ? size - at - cut : LOOK;
    for (u64 n = most < 1 << 20 ? most : 1 << 20;; n = n * 8 < most ? n * 8 : most) {
      NEED(got(at + cut, n) == n);
      for (u64 i = newline(0, n); i + 8 < n; i = newline(i + 1, n)) {
        if (!line) line = i + 1;
        if (!isdecl(tx + i + 1)) continue;
        const u64 j = newline(i + 1, n);
        if (j < n) found = j + 1;
        break;
      }
      if (found || n == most) break;
    }
    if (!found) found = line;
    NEED(found);
    at += cut + found;
    run[nruns++].to = at;
    if (at == size) return;
  }
}
// The first line end behind each 2^20 bytes of the file: there a worker may end a part of the run.
static void parts(u64 from, u64 to) {
  for (u64 k = from >> 20; (k + 1) << 20 < to; k++) put_wm(64 + k, from + newline(((k + 1) << 20) - from, to - from) + 1 - (k << 20));
}
enum { PIECE = 1u << 27 };  // the longest run
static P reading(u32 r) {
  const u64 n = run[r].to - run[r].from;
  NEED(n && n <= PIECE && got(run[r].from, n) == n && tx[n - 1] == '\n');
  parts(run[r].from, run[r].to);
  have = ntri = ncon = ndec = nrul = firsts = 0;
  firsttext = NONE;
  base = tx;
  end = tx + n;
  if (UNLIKELY(odd)) {
    if (cleanfrom != run[r].from || cleanto != run[r].to) { formed(tx, tx, end); cleanfrom = run[r].from; cleanto = run[r].to; }
    base = clean; end = clean + form;
  }
  return r ? base : lineend(base) + 1;
}
static u32 firstnode(P p, P e, u32 none) {
  for (; p < e; p = lineend(p) + 1) {
    if (isdecl(p) || (p[2] == 'i' && p[3] != 'e')) continue;
    P q = p + LEN("{\"ie\":");
    if (p[2] != 'i') { q = lineend(p); while (q[-1] != ':') q--; }
    return (u32)num(&q);
  }
  return none;
}
AI u32 reversed(u32 x) {
  if (!x) return 0;
  x = (x >> 1 & 0x55555555) | (x & 0x55555555) << 1;
  x = (x >> 2 & 0x33333333) | (x & 0x33333333) << 2;
  x = (x >> 4 & 0x0f0f0f0f) | (x & 0x0f0f0f0f) << 4;
  u32 h = x >> 8 & 0x00ff00ff;
  __asm__("" : "+r"(h)); // else clang makes it a bswap
  x = h | (x & 0x00ff00ff) << 8;
  return x >> 16 | x << 16;
}
// Every leaf goes into the table, but only one that a kept term or a later run reaches is a use of its name.
// Marks go from a node to its parts, the last node first; a marked node goes to `nd`, which so has the last node first.
NI void sweep(void) {
  if (!have) return;
  const u32 end = first - low + have;
  NEED(end <= NODES);
  for (u32 w = (end - 1) >> 6;; w--) {
    const u64 in = (w == end >> 6 ? ~0ull << (64 - (end & 63)) : ~0ull) & (w ? ~0ull : ~0ull >> (first & 63));
    const u32 at = (low >> 5) + 2 * w, a = (u32)rb[at], b = (u32)rb[at + 1];
    if (a | b) live[w] |= (u64)reversed(a) << 32 | reversed(b);
    const u64 l = leaves[w];
    leaves[w] = 0;
    for (u64 x = (live[w] | l) & in; x;) {
      const u32 i = (u32)__builtin_ctzll(x);
      const u32 v = w * 64 + 63 - i + low - first;
      u64 n = raw[v];
      const u32 kind = (u32)(n >> 58);
      const Triple *t = &tri[(u32)(n >> 27) & (NODES - 1)];
      if (LIKELY(kind < BVAR)) { mark(part1(v)); mark(part2(v)); if (FAR(first)) put_mk(kept, over[v]); }
      else if (kind == LET) {
        mark(t->a); mark(t->b); mark(t->c);
        put_lt(3ull * nlets, t->a); put_lt(3ull * nlets + 1, t->b); put_lt(3ull * nlets + 2, t->c);
        n = (u64)LET << 58 | (u64)nlets++ << 27;
      } else if (kind == PROJ) {
        mark(t->c);
        put_jt(3ull * nprojs, markname(t->a)); put_jt(3ull * nprojs + 1, t->b); put_jt(3ull * nprojs + 2, t->c);
        n = (u64)PROJ << 58 | (u64)nprojs++ << 27;
      } else if (kind == CONST) { if (live[w] >> i & 1) needed((u32)(n >> 27) & 0x7fffffff); }
      else if (kind >= NAT) {
        P p = base + ((n >> 27) & 0x7fffffff);
        const u32 o = chars;
        if (kind == NAT) n = number(p);
        else {
          if (kind == STR) text(&p);
          else for (; *p != '"'; p += 2) { NEED(*p > ' '); if (!xdigit(p[0]) || !xdigit(p[1])) fault(); put_nb(chars++, hex(p[0]) << 4 | hex(p[1])); }
          NEED(chars - o < 1 << 27);
          n = (u64)kind << 58 | (u64)o << 27 | (chars - o);
        }
      }
      NEED(kept < WIDE);
      put_nd(kept++, n);
      x = (live[w] | l) & in & (~1ull << i);
    }
    const u64 y = live[w] | l;
    const u32 c = reversed((u32)(y >> 32)), d = reversed((u32)y);
    if (c != a) put_rb(at, c);
    if (d != b) put_rb(at + 1, d);
    live[w] = 0;
    if (!w) return;
  }
}
AI u32 constend(u32 i) { return i + 1 < ndec ? decls[i + 1][1] : ncon; }
// Whether a declaration of the run stands before one that it needs. A node belongs to the next declaration, or to a later one.
static int mixed(void) {
  u32 quotient = NONE, seen = 0;
  int found = 0;
  for (u32 i = 0, c = 0; i < ndec && !found; i++) {
    if (i) while (seen < sequence[i - 1]) uses[walk[seen++]] |= EARLY;
    for (const u32 to = constend(i); c < to; c++) {
      const u32 a = consts[c][0];
      NEED(a < NAMES);
      if (uses[a] & EARLY || (firsttext < i && textname(a))) found = 1;
      if (decls[i][0] == QUOT) { if (quotient != NONE && quotient + 1 != i) found = 1; quotient = i; }
    }
  }
  while (seen) uses[walk[--seen]] &= ~EARLY;
  return found;
}
// What declarations and nodes need, for a walk that is done with each of them after all that it needs. A declaration has the number NODES + i.
enum { SKIP = NONE - 1 };
static u32 nlit;  // the declarations of `texts` stand at the start of `merged`; none do if that makes a circle
static u32 quots[4];  // the quotient by its kinds, plus one: whoever needs one of them needs all
AI u32 inrun(u32 id) { return id >= first ? id - first : SKIP; }
AI u32 declares(u32 a) {
  if (run[reads].mixed || a >= NAMES || !declof[a]) return SKIP;
  u32 i = declof[a] - 1;
  if (decls[i][0] == QUOT) for (u32 k = 0; k < 4; k++) if (quots[k]) i = quots[k] - 1;
  return NODES + i;
}
static u32 wants(u32 v, u32 k) {
  if (v < NODES) {
    const u64 x = raw[v];
    const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
    if (kind < BVAR) return k == 0 ? inrun(part1(v)) : k == 1 ? inrun(part2(v)) : NONE;
    if (kind == LET) return k == 0 ? inrun(tri[a].a) : k == 1 ? inrun(tri[a].b) : k == 2 ? inrun(tri[a].c) : NONE;
    if (kind == PROJ) return k == 0 ? inrun(tri[a].c) : k == 1 ? declares(tri[a].a) : NONE;
    if (kind == CONST) return k ? NONE : declares(a);
    if (kind == NAT) return k ? NONE : declares(earlyname[OWN_Nat]);
    return kind > NAT && k < nlit ? merged[k] : NONE;
  }
  const u32 i = v - NODES, *d = decls[i], from = d[1], n = constend(i) - from;
  if (!k) return d[0] >= OPAQUE ? inrun(d[5]) : d[0] == QUOT ? declares(earlyname[OWN_Eq]) : SKIP;
  if (d[0] == QUOT) { if (k <= 4) return k <= d[5] && quots[k - 1] ? NODES + quots[k - 1] - 1 : SKIP; k -= 4; }
  if (k <= n) return inrun(consts[from + k - 1][6]);
  if (!d[4]) return NONE;
  const u32 rule = consts[from + n - d[4]][4] + k - n - 1, *last = consts[from + n - 1];
  return rule < last[4] + last[7] ? inrun(rules[rule][2]) : NONE;
}
// Whether the way in `trail` back to u is a circle of declarations. A type may name itself, and so may the parts of the quotient.
static int circle(u32 n, u32 u) {
  for (u32 one = NONE;;) {
    const u32 v = (u32)trail[--n];
    if (v >= NODES && decls[v - NODES][0] != QUOT) {
      if (one != NONE || decls[v - NODES][0] != IND) return 1;
      one = v;
    }
    if (v == u) return 0;
  }
}
// Fills `walk`, and `sequence` with the declarations in it. If the rows are there, they give the order.
static u32 walks;
NI void arrange(void) {
  const int again = run[reads].mixed;
  nlit = 0;
  for (u32 k = 0; k < 4; k++) quots[k] = 0;
  if (!again) for (u32 i = 0, c = 0; i < ndec; i++) for (const u32 to = constend(i); c < to; c++) {
    put_n1(consts[c][0], i + 1);
    if (decls[i][0] == QUOT) quots[decls[i][5] & 3] = i + 1;
    if (nlit < 64 && textname(consts[c][0])) merged[nlit++] = NODES + i;
  }
again:
  walks = 0;
  for (u32 i = 0; i < have; i++) own[i] = 0;
  for (u32 i = 0; i < ndec; i++) own[NODES + i] = 0;
  for (u32 s = 0, done = 0; s < 2 * ndec; s++) {
    u32 i = s < ndec ? s : s - ndec;
    if (again) i = (u32)gd[8ull * (run[reads].decl + i) + 7] / 2 - run[reads].decl;
    else if (s < ndec && decls[i][0] == QUOT) i = declares(consts[decls[i][1]][0]) - NODES;
    NEED(i < ndec);
    if (own[NODES + i]) continue;
    own[NODES + i] = 1;
    trail[0] = NODES + i;
    for (u32 n = 1; n;) {
      const u64 t = trail[n - 1];
      const u32 u = wants((u32)t, (u32)(t >> 32));
      trail[n - 1] = t + (1ull << 32);
      if (u == NONE) { own[(u32)t] = 2; walk[walks++] = (u32)t; if ((u32)t >= NODES) sequence[done++] = (u32)t - NODES; n--; }
      else if (u != SKIP && !own[u]) { own[u] = 1; trail[n++] = u; }
      else if (nlit && u != SKIP && own[u] == 1 && circle(n, u)) { nlit = 0; goto again; }
    }
  }
  if (!again) for (u32 c = 0; c < ncon; c++) put_n1(consts[c][0], 0);
}
// At the kind of a declaration and its constant until `rows`: the type, and the value of a definition, are not in the table.
#define UNKEPT 8u
// The run's rows go behind those of the later runs, the last one first. A number of a row is its distance from the end.
static void lift(void) {
  NEED(allc + ncon < 1u << 28 && alld + ndec < 1u << 28 && allr + nrul < 1u << 30);
  allc += ncon; alld += ndec; allr += nrul;
  for (u32 i = 0; i < ndec; i++) if (decls[i][0] >= OPAQUE && !decls[i][6]) { consts[decls[i][1]][1] |= UNKEPT; decls[i][0] |= UNKEPT; }
  for (u32 s = 0, at = 0; s < ndec; s++) {
    const u32 i = arranged ? sequence[s] : s, *d = decls[i];
    for (u32 k = 0; k < 6; k++) { const u32 v = k == 1 ? allc - at : d[k]; if (v) put_gd(8ull * (alld - 1 - s) + k, v); }
    put_gd(8ull * (alld - 1 - i) + 6, alld - s);
    put_gd(8ull * (alld - 1 - s) + 7, alld - i);
    for (u32 c = d[1], to = constend(i); c < to; c++, at++) {
      u32 *r = consts[c];
      markname(r[0]);
      if (r[1] == 3) markname(r[3]);
      if (r[1] == 4) r[4] = allr - r[4];
      r[13] = uses[r[0]] & RUNOF;
      uses[r[0]] = (u16)(OLD | (reads + 1));
      for (u32 k = 0; k < 14; k++) if (r[k]) put_gc(16ull * (allc - 1 - at) + k, r[k]);
    }
  }
  for (u32 i = 0; i < nrul; i++) markname(rules[i][0]);
  for (u32 i = 0; i < nrul; i++) for (u32 k = 0; k < 3; k++) if (rules[i][k]) put_gr(4ull * (allr - 1 - i) + k, rules[i][k]);
}
static void earlynames(P p, P e) {
  for (; p < e; p = lineend(p) + 1) {
    if (p[2] != 'i' || p[3] != 'n' || p[4] != '"') continue;
    const u32 id = (u32)NUM(LEN("{\"in\":"));
    if (p[2] != 's') continue;
    const u32 pre = firstline((u32)NUM(LEN(",\"str\":{\"pre\":")));
    p += LEN(",\"str\":\"");
    for (u32 k = 1; k < OWNS; k++)
      if (pre == earlyname[ownnames[k].before] && !pre == !ownnames[k].before && ending_in(p, ownnames[k].last)) noted(&earlyname[k], id);
    for (u32 k = 1; k < TEXTS; k++)
      if (pre == earlytext[texts[k].before] && !pre == !texts[k].before && ending_in(p, texts[k].last)) noted(&earlytext[k], id);
  }
}

// Reads the first run once more than the others, to fill `fair`: what a statement has of older terms is mostly there.
static void foresee(void) {
  const P p = reading(0);
  earlynames(p, end);
  first = firstnode(p, end, 0);
  low = first & ~63u;
  secondlines(p, end);
  for (u32 i = 0; i <= (first - low + have) >> 6; i++) leaves[i] = 0;
  if (first) return;
  for (; known < have; known++) { walked = 0; if (maybe(known)) fair[known >> 6] |= 1ull << (known & 63); }
}
// The greatest depth less one of a level argument of the constant `name`.
static u32 deepest;
#define WIPE(col, n) for (u64 i = 0; i < (n); i++) if (col[i]) put_##col(i, 0)
// Takes back what the runs, `nodes`, `rows` and `sort` wrote for a file with so many nodes and names at most.
static void undo(u32 nodes, u32 names) {
  WIPE(rb, nodes / 32 + 1); WIPE(gc, 16ull * allc); WIPE(gd, 8ull * alld + 8); WIPE(gr, 4ull * allr); WIPE(nm, 4ull * keptnames + 4);
  for (u32 i = 0; i <= names / 32; i++) if (rb[(NAME >> 5) + i]) put_rb((NAME >> 5) + i, 0);
  WIPE(mk, kept); WIPE(rc, nodes / 32 + 2); WIPE(xb, keptnames + 1ull); WIPE(n1, keptnames + 1ull);
  for (u32 i = 0; i <= names / 32 + 1; i++) if (rc[(NAME >> 5) + i]) put_rc((NAME >> 5) + i, 0);
  for (u32 i = 0; i < names; i++) if (uses[i]) uses[i] = 0;
  for (u32 i = 0; i < LISTS; i++) slots[i] = 0;
  for (u32 i = 0; i <= NODES / 64; i++) live[i] = leaves[i] = 0;
  nlets = nprojs = allc = alld = allr = kept = keptnames = chars = longs = crossed = ahead = deepest = 0;
  run[nruns].decl = 0;
  for (u32 i = 0; i < nruns; i++) run[i].mixed = run[i].last = 0;
}
// Puts the runs together that lie between a use and its declaration.
static void join(void) {
  u32 n = 0;
  for (u32 i = 0; i < nruns; i++, n++) {
    const u64 from = run[i].from;
    for (u32 j = i, last = i; j <= last; j++) { if (run[j].last > last) last = run[j].last; i = last; }
    NEED(run[i].to - from <= PIECE);
    run[n] = (Run){.from = from, .to = run[i].to};
  }
  NEED(n < nruns);
  run[nruns = n] = (Run){0};
  const P p = reading(0);
  earlynames(p, end);
}
static void runs(void) {
  words = 1;
  Run *z = &run[nruns];
  z->node = z->name = z->level = NONE;
  first = NONE;
  u32 name = NONE, level = NONE;
  for (u32 r = nruns; r-- > 0;) {
    const P p = reading(r), e = end;
    reads = r;
    const u32 after = first;
    first = firstnode(p, e, after);
    low = first == after ? IDS : first & ~63u;  // without nodes every mark goes to `rb`
    firstName = firstLevel = endName = endLevel = NONE;
    firstlines(p, e);
    if (UNLIKELY(ahead)) aheads();
    NEED(first == after || first + (u64)have <= IDS);
    if (after == NONE && have) z->node = first + have;
    else NEED(first + have == after);
    NEED(name == NONE || endName == NONE || endName == name);
    NEED(level == NONE || endLevel == NONE || endLevel == level);
    if (firstName != NONE) name = firstName;
    if (firstLevel != NONE) level = firstLevel;
    arranged = 0;
    if (UNLIKELY(mixed())) { arrange(); arranged = run[r].mixed = 1; }
    sweep();
    lift();
    namerows();
    run[r].node = first; run[r].name = firstName; run[r].level = firstLevel; run[r].decl = alld;
    if (z->name == NONE) z->name = endName;
    if (z->level == NONE) z->level = endLevel;
  }
  if (z->node == NONE) z->node = 0; else NEED(first == 0);
  NEED((name == NONE || name == 1) && (level == NONE || level == 1));
  if (z->name == NONE) z->name = 1;
  if (z->level == NONE) z->level = 1;
  for (Run *q = z; q-- > run;) {
    if (q->node == NONE) q->node = q[1].node;
    if (q->name == NONE) q->name = q[1].name;
    if (q->level == NONE) q->level = q[1].level;
  }
}

AI u32 range(u32 m) { u32 v = m & (WIDE - 1); if (m & WIDE) return v >> 14; for (u32 k = 1; k < 32; k *= 2) v |= v >> k; return pop(v); }
AI u32 both(u32 a, u32 b) {
  if (LIKELY(!((a | b) & WIDE)) || a == b) return a | b;
  const u32 x = range(a), y = range(b);
  return ((a | b) & (PARAM | 0x3fff)) | WIDE | (x > y ? x : y) << 14;
}
AI u32 under(u32 a) {
  if (LIKELY(!(a & WIDE))) return (a & PARAM) | (a & (WIDE - 1)) >> 1;
  const u32 r = range(a);
  if (r < 2) return a & PARAM;
  return (a & PARAM) | (((a & 0x3fff) >> 1 | 1 << 13) & (r < 15 ? (1u << (r - 1)) - 1 : 0x3fff)) | WIDE | (r - 1) << 14;
}
static u32 openlist(u32 o) { u32 m = 0; for (u32 i = 1; o && i <= dw[o]; i++) m |= dw[o + i] < LEVELS ? opens[dw[o + i]] : 1; return m ? PARAM : 0; }
static void deepen(u32 name, u32 o) {
  u32 d = 0;
  for (u32 i = 1; o && i <= dw[o]; i++) if (dw[o + i] < LEVELS && dp[dw[o + i]] > d) d = dp[dw[o + i]];
  if (d > (u32)xb[name] + 1) put_xb(name, d - 1);
  if (d > deepest + 1) deepest = d - 1;
}
// The value of a wrapper like `optParam`, which the search writes at any list of levels of the file (`annotation`).
static int wraps(u32 v) {
  for (u32 i = 0; i < 2 && nd[v] >> 62 == LAM; i++) {
    v = (u32)nd[v] & 0x7fffffff;
    if (nd[v] == ((u64)BVAR << 58 | (u64)i << 27)) return (int)i + 1;
  }
  return 0;
}
#define NOLIST (1u << 27)
static u32 one;  // the list of the level 1; later a list of names can look the same
NI void nodes(void) {
  const u32 ids = run[nruns].node, n = kept, nl = run[nruns].level;
  one = NOLIST;
  for (u32 w = 0, at = 0; w <= ids / 32 + 1; w++) {
    if (at) put_rc(w, at);
    at += pop((u32)rb[w]);
  }
  earlier(NAME);
  for (u64 w = NAME / 32, at = 0; w <= (NAME + run[nruns].name) / 32 + 1; w++) {
    if (at) put_rc(w, at);
    at += pop((u32)rb[w]);
  }
  for (u32 o = 1; o < words; o += (u32)dw[o] + 1) {
    if (one == NOLIST && dw[o] == 1 && dw[o + 1] && !(dw[o + 1] & PARAM) && !(rl[dw[o + 1]] >> 31)) one = o;
    for (u32 i = 1; i <= dw[o]; i++) if (dw[o + i] & PARAM) put_dw(o + i, ranked((u32)dw[o + i] & ~PARAM));
  }
  NEED(nl <= LEVELS);
  // The operations walk a level as a tree, so shared parts count each time.
  sizes[0] = 1;
  for (u32 l = 1; l < nl; l++) {
    const u64 x = rl[l];
    const u32 a = (u32)(x >> 31) & 0x7fffffff, b = (u32)x & 0x7fffffff, k = (u32)(x >> 62);
    NEED(k == 1 || (a < l && (!k || b < l)));
    sizes[l] = k == 1 ? 1 : 1 + sizes[a] + (k ? sizes[b] : 0);
    NEED(sizes[l] <= LEVELNODES);
    opens[l] = k || opens[a];
    const u32 deep = k == 1 ? 1 : k && dp[b] > dp[a] ? dp[b] : (u32)dp[a] + !k;
    put_dp(l, deep > 255 ? 255 : deep);
    if (k == 1) put_rl(l, 1ull << 62 | (u64)ranked(a) << 31);
  }
  for (u32 t = 0; t < n; t++) {
    const u32 u = n - 1 - t;
    u64 x = nd[t];
    if (t < u) { const u64 y = nd[u]; put_nd(u, x); x = y; }
    u32 bits = 0;
    if (FAR(ids)) { bits = (u32)mk[t]; if (t < u) { const u32 y = (u32)mk[u]; put_mk(u, bits); bits = y; } put_mk(t, 0); }
    const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
    u32 m = 0;
    if (LIKELY(kind < BVAR)) {
      const u32 i = rank(((u32)(x >> 31) & ~PARAM) | bits << 31), j = rank(((u32)x & ~PARAM) | bits >> 1 << 31);
      m = both((u32)mk[i], kind < 16 ? (u32)mk[j] : under((u32)mk[j]));
      x = x >> 62 << 62 | (u64)i << 31 | j;
    } else if (kind == BVAR) m = a < 30 ? 1u << a : WIDE | (a + 1) << 14;
    else if (kind == SORT) m = a < nl && !opens[a] ? 0 : PARAM;
    else if (kind == CONST) { m = openlist((u32)x & ((1 << 27) - 1)); x = (x & ~(0x7fffffffull << 27)) | (u64)ranked(a) << 27; deepen(ranked(a), (u32)x & ((1 << 27) - 1)); }
    else if (kind == LET) {
      u32 g[3];
      for (u32 k = 0; k < 3; k++) { g[k] = rank((u32)lt[3ull * a + k]); put_lt(3ull * a + k, g[k]); }
      m = both(both((u32)mk[g[0]], (u32)mk[g[1]]), under((u32)mk[g[2]]));
    } else if (kind == PROJ) { const u32 g = rank((u32)jt[3ull * a + 2]); put_jt(3ull * a + 2, g); put_jt(3ull * a, ranked((u32)jt[3ull * a])); m = (u32)mk[g]; }
    put_nd(t, x);
    if (m) put_mk(t, m);
  }
  put_gl(36, n);
}
// Turns the rows of a column round, of `width` cells each; `cell` gives the last form of a cell.
#define TURN(col, n, width, cells, cell) \
  for (u32 lo = 0, hi = (n); lo < hi; lo++) { \
    hi--; \
    const u64 x = (u64)(width) * lo, y = (u64)(width) * hi; \
    const u32 p = (u32)col[x + 1], q = (u32)col[y + 1], p0 = (u32)col[x], q0 = (u32)col[y]; \
    for (u32 k = 0; k < (cells); k++) { \
      const u32 a = (u32)col[x + k], b = (u32)col[y + k], a1 = cell(k, p0, p, a), b1 = cell(k, q0, q, b); \
      if (b1 != a) put_##col(x + k, b1); \
      if (x != y && a1 != b) put_##col(y + k, a1); \
    } \
  }
// A term of the file that is not in the table has bit 31.
AI u32 cellrank(u32 kind, u32 v) { return kind & UNKEPT ? v | PARAM : rank(v); }
AI u32 constcell(u32 k, u32 a, u32 kind, u32 v) { (void)a; return !k || (k == 3 && kind == 3) ? ranked(v) : k == 6 ? cellrank(kind, v) : k == 1 ? v & ~UNKEPT : k == 4 && kind == 4 ? allr - v : v; }
AI u32 declcell(u32 k, u32 kind, u32 b, u32 v) { (void)b; return !k ? v & ~UNKEPT : k == 1 ? allc - v : k == 6 ? alld - v : k == 7 ? 2 * (alld - v) : k == 5 && (kind & ~UNKEPT) == DEF ? cellrank(kind, v) : v; }
AI u32 rulecell(u32 k, u32 a, u32 b, u32 v) { (void)a; (void)b; return k == 2 ? rank(v) : k ? v : ranked(v); }
AI u32 namecell1(u32 k, u32 a, u32 b, u32 v) { (void)a; (void)b; return k == 1 ? ranked(v) : v; }
NI void rows(void) {
  TURN(gc, allc, 16, 14, constcell)
  TURN(gd, alld, 8, 8, declcell)
  TURN(gr, allr, 4, 3, rulecell)
  TURN(nm, keptnames + 1, 4, 4, namecell1)
  put_gd(8ull * alld + 1, allc);
  put_gl(145, allc); put_gl(146, alld);
}

AI u64 namecell(u32 a, u32 k) { return nm[4ull * a + k]; }
AI int sign(u64 a, u64 b) { return a < b ? -1 : a > b; }
// The order of two names with one prefix.
static int order(u32 a, u32 b) {
  if (namecell(a, 0) != namecell(b, 0)) return sign(namecell(a, 0), namecell(b, 0));
  if (namecell(a, 0) == 2) return sign(namecell(a, 2), namecell(b, 2));
  if (namecell(a, 3) != namecell(b, 3)) return sign(namecell(a, 3), namecell(b, 3));
  const P x = nb + namecell(a, 2), y = nb + namecell(b, 2);
  for (u64 i = 0, n = namecell(a, 3); i < n; i++) if (x[i] != y[i]) return sign(x[i], y[i]);
  return 0;
}
static int alike;  // whether two rows have the same name
// Sorts the n names of one prefix, which stand in `n2` from `at` on, by merging.
static void sorted(u32 at, u32 n) {
  u64 a = at, b = BEHIND + at;
  for (u32 k = 1; k < n; k *= 2) {
    for (u32 lo = 0; lo < n; lo += 2 * k) {
      const u32 mid = lo + k < n ? lo + k : n, hi = mid + k < n ? mid + k : n;
      u32 i = lo, j = mid;
      for (u32 o = lo; o < hi; o++) {
        const int c = i == mid ? -1 : j == hi ? 1 : order((u32)n2[a + j], (u32)n2[a + i]);
        alike |= !c;
        put_n2(b + o, n2[a + (c < 0 ? j++ : i++)]);
      }
    }
    const u64 t = a; a = b; b = t;
  }
  if (a != at) for (u32 i = 0; i < n; i++) put_n2(at + i, n2[a + i]);
}
NI void sort(u32 n, u32 c) {
  for (u32 i = 0; i < n + 2; i++) if (heads[i]) sethead(i, 0);
  for (u32 i = 1; i <= n; i++) { NEED(namecell(i, 1) < i); const u64 q = namecell(i, 1) + 1; sethead(q, heads[q] + 1); }
  for (u32 i = 0; i <= n; i++) sethead(i + 1ull, heads[i + 1] + heads[i]);
  for (u32 i = 1; i <= n; i++) { const u64 q = namecell(i, 1), k = heads[q]; sethead(q, k + 1); put_n2(k, i); }
  for (u32 i = 0, s = 0; i <= n; i++) { if (heads[i] - s > 1) sorted(s, heads[i] - s); s = heads[i]; }
  for (u32 i = 0; i < n; i++) put_n1((u32)n2[i], i);
  for (u32 j = 0; j < c; j++) put_n3((u32)gc[16ull * j], j);
}
// Finds for each name with a row the first line that has it.
NI void findtwins(u32 n, u32 ids) {
  const cell32 *const same_ = n1 + BEHIND, *const line = n2 + BEHIND;
  u32 mask = 15;
  while (mask < 2 * n) mask = 2 * mask + 1;
  for (u32 i = 0; i <= mask; i++) if (heads[i]) sethead(i, 0);
  put_n1(BEHIND, 0);
  for (u32 r = 1; r <= n; r++) {
    const u32 up = same_[namecell(r, 1)], kind = (u32)namecell(r, 0), length = (u32)namecell(r, 3);
    const P x = nb + namecell(r, 2);
    u64 h = (u64)up << 2 | kind;
    if (kind == 1) for (u32 i = 0; i < length; i++) h = (h ^ x[i]) * 0x100000001b3ull;
    else h ^= namecell(r, 2) << 32;
    h *= 0x9e3779b97f4a7c15ull;
    u32 s = (u32)(h >> 32) & mask;
    while (heads[s] && (same_[namecell(heads[s], 1)] != up || order(heads[s], r))) s = (s + 1) & mask;
    if (!heads[s]) sethead(s, r);
    put_n1(BEHIND + r, heads[s]);
  }
  for (u32 v = 0; v < ids; v++) if (isnamed(v)) {
    const u32 r = ranked(v);
    if (same_[r] == r) put_n2(BEHIND + r, v);
    else put_nm(TWINS + v, v - line[same_[r]]);
  }
}
static u32 lastname, ncs;
static u32 constof(u32 a) { const u32 j = a <= lastname ? (u32)n3[a] : NONE; return j < ncs && gc[16ull * j] == a ? j : NONE; }
static int safe(u32 j) { return !(gc[16ull * j + 10] & 1); }
enum { IFF, EQ, NONEMPTY, QUOTIENT };
static u32 part[4];
AI u32 ownid(u32 k) { return (u32)gl[200 + k]; }
static int axiom(u32 a) { return a == ownid(OWN_propext) ? 1 : a == ownid(OWN_Classical_choice) ? 2 : a == ownid(OWN_Quot_sound) ? 3 : 0; }
static void findown(void) {
  u32 all = 1;
  put_gl(200, 0);
  for (u32 k = 1; k < OWNS; k++) {
    const char *const s = ownnames[k].last;
    const u32 q = ownid(ownnames[k].before);
    u32 n = 0, found = PARAM;
    while (s[n]) n++;
    if (q <= lastname) for (u32 i = q ? heads[q - 1] : 0; i < heads[q]; i++) {
      const u32 a = (u32)n2[i];
      if (namecell(a, 0) == 1 && namecell(a, 3) == n && same(nb + namecell(a, 2), s, n)) found = a;
    }
    put_gl(200 + k, found);
    all &= found != PARAM;
  }
  put_gl(200 + OWNS, all);
}
static P pat;
static u32 lone;
static int islevel(u32 l) {
  const u32 k = *pat++;
  if (!l || k == 4) return !l && k == 4;
  const u64 x = rl[l];
  const u32 a = (u32)(x >> 31) & 0x7fffffff;
  if (k == 5) return x >> 62 == 1 && a == ownid(OWN_u);
  if (x >> 62 != k) return 0;
  return k == 1 ? a == lone : islevel(a) && (k == 0 || islevel((u32)x & 0x7fffffff));
}
static int isterm(u32 t) {
  const u32 k = *pat++;
  const u64 x = nd[t];
  const u32 a = (u32)(x >> 27) & 0x7fffffff, o = (u32)x & ((1u << 27) - 1);
  if (k < 3) return x >> 62 == k && isterm((u32)(x >> 31) & 0x7fffffff) && isterm((u32)x & 0x7fffffff);
  if (k == 3) return x >> 58 == BVAR && a == *pat++;
  if (k == 4) return x >> 58 == SORT && islevel(a);
  if (x >> 58 != CONST || a != ownid(pat[0]) || dw[o] != pat[1]) return 0;
  const u32 n = pat[1];
  pat += 2;
  for (u32 i = 1; i <= n; i++) if (!islevel((u32)dw[o + i])) return 0;
  return 1;
}
static int isstated(u32 kind, u32 from, u32 n) {
  if (*pat++ != kind || *pat++ != n) return 0;
  for (u32 j = from; j < from + n; j++) {
    const u32 o = (u32)gc[16ull * j + 5], params = pat[1];
    if (gc[16ull * j] != ownid(pat[0]) || dw[o] != params) return 0;
    pat += 2;
    for (u32 i = 1; i <= params; i++) if (dw[o + i] != lone) return 0;
    if (!isterm((u32)gc[16ull * j + 6])) return 0;
  }
  return 1;
}
static int stated(u32 i) {
  const u32 kind = (u32)gd[8ull * i], from = (u32)gd[8ull * i + 1], a = (u32)gc[16ull * from], o = (u32)gc[16ull * from + 5];
  if (kind == QUOT) return a == ownid(OWN_Quot) || a == ownid(OWN_Quot_mk);
  if (kind > IND) return 0;
  const u32 n = kind == IND ? (u32)(gd[8ull * i + 2] + gd[8ull * i + 3]) : 1;
  lone = dw[o] ? (u32)dw[o + 1] : 0;
  for (P p = ownstated; p[0] | p[1]; p += 2 + (p[0] << 8 | p[1])) if (a == ownid(p[4])) {
    pat = p + 2;
    if (isstated(kind, from, n)) return 1;
  }
  return 0;
}
// Constant j is declared before constant `from`, and as in Lean.
AI int aslean(u32 j, u32 from) { return j < from && gd[8ull * gc[16ull * j + 13] + 7] & 1; }
static void places(u32 j, u32 o) {
  for (u32 k = 0; o && k < dw[o]; k++) { const u32 t = constof((u32)dw[o + 1 + k]); if (t != NONE) { put_gc(16ull * t + 14, j); put_gc(16ull * t + 15, k); } }
}
static u32 soilrun;  // the first run that names a constant outside, plus one; 0 if none does
AI void soil(u32 w, u32 use) { put_co(w, 1); if (use && (!soilrun || use < soilrun)) soilrun = use; }
AI u32 placeof(u32 v, u32 from) { const u32 x = v & ~PARAM; return !(v & PARAM) ? v : rb[x >> 5] >> (x & 31) & 1 ? rank(x) : WIDE + x - from; }
NI int records(u32 d) {
  static const u8 named[6] = {OWN_Nat, OWN_Nat_zero, OWN_Nat_succ, OWN_Nat_rec, OWN_False, OWN_Eq}, parts[4] = {OWN_Iff, OWN_Eq, OWN_Nonempty, OWN_Quot};
  int outside = 0;
  findown();
  for (u32 i = 0; i < 4; i++) { const u32 j = constof(ownid(parts[i])); part[i] = j != NONE && safe(j) ? j : ncs; }
  for (u32 i = 0; i < 4; i++) put_gl(153 + i, part[i]);
  put_gl(134, one);
  for (u32 i = 0, q = 0; i < d; i++) {
    while (q + 1 < nruns && run[q + 1].decl <= i) q++;
    const u32 lead = run[q].node;
    const u64 b = 8ull * i;
    const u32 kind = (u32)gd[b], from = (u32)gd[b + 1], to = (u32)gd[b + 9], a = (u32)gc[16ull * from];
    int known = 0;
    if (stated(i)) put_gd(b + 7, gd[b + 7] | 1);
    if (kind == IND) {
      if (a == ownid(OWN_Eq)) put_gl(148, i);
      for (u32 j = from; j < from + gd[b + 2]; j++) {
        const u32 all = (u32)gc[16ull * j + 3];
        if (all && dw[all + 1] == gc[16ull * j]) places(j, all);
        places(j, (u32)gc[16ull * j + 4]);
      }
    } else if (kind == QUOT) put_gl(149, 1);
    else if (kind == AXIOM && gd[b + 7] & 1) {
      known = axiom(a);
      known = known == 1 ? aslean(part[IFF], from) && aslean(part[EQ], from) : known == 2 ? aslean(part[NONEMPTY], from) :
        aslean(part[EQ], from) && aslean(part[QUOTIENT], from);
    }
    for (u32 j = from; j < to; j++) {
      const u64 r = 16ull * j;
      const u32 w = j + 1, use = (u32)gc[r + 13], type = (u32)gc[r + 6];
      put_gc(r + 13, i);
      if (!safe(j)) { soil(w, use); outside = 1; continue; }
      put_cl(w, gc[r + 5]); put_ct(w, placeof(type, lead));
      if (!(type & PARAM)) put_ci((u32)gc[r], w);
      u32 k = 8;
      if (kind == AXIOM) k = known ? 3 : 7;
      else if (kind == QUOT) k = j == part[QUOTIENT] ? 6 : 8;
      else if (kind == IND) k = j == from ? 2 : 8;
      else k = kind == OPAQUE ? 5 : kind == THM ? 1 : 4;
      if (k == 7) { soil(w, use); outside = 1; }
      if (k == 6) put_cp(w, ownid(OWN_Eq));
      if (k == 4) put_cp(w, placeof((u32)gd[b + 5], lead) + 1);
      if (k == 4 && dw[gc[r + 5]] && deepest > xb[gc[r]] && wraps((u32)cp[w] - 1)) put_xb((u32)gc[r], deepest);
      put_ck(w, k);
    }
  }
  // A name that the file declares otherwise than Lean, or not at all, counts as one it does not have.
  for (u32 i = 0; i < 6; i++) {
    const u32 a = ownid(named[i]), j = constof(a);
    put_gl(128 + i, j != NONE && gd[8ull * gc[16ull * j + 13] + 7] & 1 ? a : PARAM);
  }
  for (u32 i = 0; i < 2; i++) put_gl(6 + i, gl[129 + i]);
  return outside;
}

#define ROW(j, k) ((u32)gc[16ull * (j) + (k)])
static int ofkind(u32 a, u32 kind) { const u32 j = constof(a); return j != NONE && ROW(j, 1) == kind && safe(j); }
AI u32 item(u32 o, u32 i) { return (u32)dw[o + i]; }
// The place of term v in the table; NONE for the term of a plain declaration that no other run needs, which is not there.
static u32 kept_(u32 v) {
  const u32 x = v & ~PARAM;
  return !(v & PARAM) ? v : rb[x >> 5] >> (x & 31) & 1 ? rank(x) : NONE;
}
static u32 definition(u32 j) { const u64 b = 8ull * ROW(j, 13); return ROW(j, 1) == 1 && gd[b] == DEF ? kept_((u32)gd[b + 5]) : NONE; }
static int among(u32 a, u32 o) { for (u32 i = 1; o && i <= dw[o]; i++) if (dw[o + i] == a) return 1; return 0; }
// The type whose recursor the name a would be, `T.rec`, or `T.rec_n` for the first of a block, n up to the number of nested types; or NONE. `suffix` is that n.
static u32 suffix;
static u32 recursorof(u32 a) {
  suffix = 0;
  if (namecell(a, 0) != 1 || namecell(a, 3) < 3) return NONE;
  const u32 t = (u32)namecell(a, 1), n = (u32)namecell(a, 3);
  const P p = nb + namecell(a, 2);
  if (!IS(p, "rec") || !ofkind(t, 2)) return NONE;
  if (n == 3) return t;
  if (n < 5 || n > 12 || p[3] != '_' || p[4] == '0') return NONE;
  u32 k = 0;
  for (u32 i = 4; i < n; i++) { if (!digit(p[i])) return NONE; k = k * 10 + p[i] - '0'; }
  suffix = k;
  const u32 j = constof(t), all = ROW(j, 3);
  return k <= ROW(j, 7) && all && item(all, 1) == t ? t : NONE;
}
// Whether the statement of a type is surely none: too few parameters before its sort, or an end that never becomes a sort.
static int nosort(u32 j) {
  u64 x = nd[ROW(j, 6)];
  int args = 0;
  for (u32 n = 0, steps = 0; steps < 1000; steps++) {
    const u32 kind = (u32)(x >> 58), k = kind == CONST ? constof((u32)(x >> 27) & 0x7fffffff) : NONE;
    if (x >> 62 == PI) { n++; x = nd[(u32)x & 0x7fffffff]; continue; }
    if (x >> 62 == APP) { args = 1; x = nd[(u32)(x >> 31) & 0x7fffffff]; continue; }
    if (kind == SORT) return args || n < ROW(j, 8);
    if (kind == BVAR) return 1;
    if (x >> 62 == LAM) return !args;
    if (k == NONE || !safe(k) || ROW(k, 1) >= 4) return 0;
    if (ROW(k, 1) == 1 && gd[8ull * ROW(k, 13)] == DEF) { const u32 v = definition(k); if (v == NONE) return 0; x = nd[v]; }
    else return 1;
  }
  return 0;
}
static int repeats(u32 o) { for (u32 i = 1; o && i <= dw[o]; i++) for (u32 k = 1; k < i; k++) if (dw[o + i] == dw[o + k]) return 1; return 0; }
static int quotient(u32 j, u32 k) {
  const u32 o = ROW(j, 5);
  for (pat = quotstated; k; k--) pat += 2 + (pat[0] << 8 | pat[1]);
  pat += 4;
  lone = ownid(OWN_v);
  return ROW(j, 0) == ownid(pat[-2]) && dw[o] == pat[-1] && item(o, 1) == ownid(OWN_u) && (dw[o] < 2 || item(o, 2) == lone) && isterm(ROW(j, 6));
}
enum { K_REC = 1 << 1, ISREC = 1 << 1, IMPRED = 1 << 3, K_TYPE = 1 << 4, PROJS = 1 << 5, ETA = 1 << 6, LARGE = 1 << 7, SHARED = IMPRED | K_TYPE | LARGE };
AI u32 left(u32 t) { return (u32)(nd[t] >> 31) & 0x7fffffff; }
AI u32 right(u32 t) { return (u32)nd[t] & 0x7fffffff; }
static int needs(u32 j, u32 a) {
  const u32 n = (u32)gl[36];
  NEED(n <= SORTED);
  for (u32 t = 0; t < n; t++) {
    const u64 x = nd[t];
    const u32 kind = (u32)(x >> 58), i = (u32)(x >> 27) & 0x7fffffff;
    merged[t] = kind < BVAR ? merged[left(t)] | merged[right(t)] : kind == CONST ? i == a : kind == PROJ ? merged[(u32)jt[3ull * i + 2]]
      : kind == LET ? merged[(u32)lt[3ull * i]] | merged[(u32)lt[3ull * i + 1]] | merged[(u32)lt[3ull * i + 2]] : 0;
  }
  u32 o = merged[ROW(j, 6)];
  for (u32 i = 1, c = ROW(j, 4); c && i <= dw[c]; i++) { const u32 k = constof(item(c, i)); if (k != NONE) o |= merged[ROW(k, 6)]; }
  return o != 0;
}
static u32 steps;
// Whether t names a type of `all`; 2 if the walk is too long.
static u32 reaching(u32 t, u32 all) {
  const u64 x = nd[t];
  const u32 kind = (u32)(x >> 58), i = (u32)(x >> 27) & 0x7fffffff;
  if (++steps > 1000) return 2;
  if (kind < BVAR) { const u32 r = reaching(left(t), all); return r ? r : reaching(right(t), all); }
  if (kind == LET) { u32 r = 0; for (u32 k = 0; !r && k < 3; k++) r = reaching((u32)lt[3ull * i + k], all); return r; }
  return kind == PROJ ? reaching((u32)jt[3ull * i + 2], all) : kind == CONST && among(i, all);
}
// Whether the flag `isRec` of the block of j says that a field names one of its types.
static int saysrec(u32 j) {
  u32 r = 0;
  steps = 0;
  for (u32 i = 1, all = ROW(j, 3); i <= dw[all]; i++) for (u32 k = 1, o = ROW(constof(item(all, i)), 4); o && k <= dw[o]; k++) {
    u32 t = constof(item(o, k));
    if (t == NONE) return 1;
    for (t = ROW(t, 6); !r && nd[t] >> 62 == PI; t = right(t)) r = reaching(left(t), all);
  }
  return r == 2 || !r == !(ROW(j, 10) & ISREC);
}
// Lean takes the types that list one another together. Two that do not, and need each other, have no order.
static int circular(u32 j) {
  const u32 b = 8 * ROW(j, 13), from = (u32)gd[b + 1], to = from + (u32)gd[b + 2];
  for (u32 k = from; k < to; k++)
    if (!among(ROW(k, 0), ROW(j, 3)) && !among(ROW(j, 0), ROW(k, 3)) && needs(j, ROW(k, 0)) && needs(k, ROW(j, 0))) return 1;
  return 0;
}
static int typeagrees(u32 j, u32 t) { return ROW(t, 8) == ROW(j, 8) && ROW(t, 7) == ROW(j, 7) && !((ROW(t, 10) ^ ROW(j, 10)) & SHARED); }
// k + 1 if a is the k-th name for the sort that a recursor adds: `u`, `u_1`, `u_2`; else 0.
static u32 sortname(u32 a) {
  const u32 n = (u32)namecell(a, 3);
  const P p = nb + namecell(a, 2);
  if (namecell(a, 0) != 1 || namecell(a, 1) || !n || n > 9 || p[0] != 'u') return 0;
  if (n == 1) return 1;
  if (n < 3 || p[1] != '_' || p[2] == '0') return 0;
  u32 k = 0;
  for (u32 i = 2; i < n; i++) { if (!digit(p[i])) return 0; k = k * 10 + p[i] - '0'; }
  return k + 1;
}
static int firstfree(u32 a, u32 p) {
  const u32 k = sortname(a);
  u32 lower = 1;
  for (u32 i = 1; i <= dw[p]; i++) { const u32 q = sortname(item(p, i)); if (q == k) return 0; lower += q && q < k; }
  return k == lower;
}
static int recagrees(u32 j, u32 t) {
  return !(ROW(j, 10) & K_REC) == !(ROW(t, 10) & K_TYPE) && (ROW(t, 10) & LARGE ? firstfree(item(ROW(j, 5), 1), ROW(t, 5)) : dw[ROW(j, 5)] == dw[ROW(t, 5)] && !ROW(j, 7));
}
static int unsafetype(u32 a) { const u32 t = constof(a); return t != NONE && ROW(t, 1) == 2 && !safe(t); }
// Whether every block stands as its own lists say, each type and constructor in its place, with all its recursors, none of them unsafe, and the
// quotient with all its constants. The rows of any other file are not in the order that the search reads them in.
static int regular(void) {
  u32 quotients = 0;
  for (u32 i = 0; i < gl[146]; i++) {
    const u64 b = 8ull * i;
    const u32 kind = (u32)gd[b], from = (u32)gd[b + 1], types = (u32)gd[b + 2], all = ROW(from, 3);
    quotients += kind == QUOT;
    if (kind != IND || !safe(from)) continue;
    if (!all || dw[all] != types || gd[b + 4] != types + (u64)ROW(from, 7)) return 0;
    u32 c = from + types;
    for (u32 t = 0; t < types; t++) {
      if (ROW(from + t, 0) != item(all, t + 1)) return 0;
      const u32 o = ROW(from + t, 4);
      for (u32 k = 1; o && k <= dw[o]; k++) if (c >= from + types + gd[b + 3] || ROW(c++, 0) != item(o, k)) return 0;
    }
    if (c != from + types + gd[b + 3]) return 0;
    for (u32 j = from; j < c + gd[b + 4]; j++) if (!safe(j)) return 0;
  }
  return !quotients || quotients == 4;
}
// Whether a variable of the term has no binder; a term that no table has yet counts as closed.
static int loose(u32 t) { return (u32)mk[t] << 1; }
#define SOUND(c) do { if (UNLIKELY(!(c))) { fault(); return; } } while (0)
NI void faults(void) {
  for (u32 i = 1; i < lastname; i++) NEED(namecell((u32)n2[i - 1], 1) != namecell((u32)n2[i], 1) || order((u32)n2[i - 1], (u32)n2[i]) < 0);
  for (u32 j = 0; j < ncs; j++) SOUND(constof(ROW(j, 0)) == j);
  for (u32 j = 0; j < ncs; j++) if (safe(j)) {
    const u32 a = ROW(j, 0), kind = ROW(j, 1), all = ROW(j, 3), ctors = ROW(j, 4);
    SOUND(!loose((u32)ct[j + 1]) && (ck[j + 1] == 6 || !cp[j + 1] || !loose((u32)cp[j + 1] - 1)));
    if (kind == 2) {
      SOUND(!nosort(j) && !repeats(ROW(j, 5)));
      for (u32 i = 1; i <= dw[all]; i++) { const u32 t = constof(item(all, i)); SOUND(t != NONE && typeagrees(j, t)); }
      for (u32 i = 1; ctors && i <= dw[ctors]; i++) SOUND(ofkind(item(ctors, i), 3));
      SOUND((!(ROW(j, 10) & ETA) || (ROW(j, 10) & (PROJS | ISREC)) == PROJS) && saysrec(j) && !circular(j));
    } else if (kind == 3) { NEED(!unsafetype(all)); SOUND(ofkind(all, 2) && among(a, ROW(constof(all), 4))); }
    else {
      NEED(kind != 4 || !all || !dw[all] || !unsafetype(item(all, 1)));
      const u32 t = recursorof(a);
      if (kind == 4) SOUND(t != NONE && among(t, all) && recagrees(j, constof(t))); else SOUND(t == NONE);
      if (kind == 5) SOUND(quotient(j, (u32)gd[8ull * ROW(j, 13) + 5] & 3));
    }
    if (kind != 5 && gl[149]) for (u32 k = OWN_Quot; k <= OWN_Quot_ind; k++) SOUND(a != ownid(k));
  }
}

static u32 seen;
// The first node of the run that names a constant of its own record or a later one, and the last constant so named.
static u32 early, late;
AI u8 soiled(u32 id) { return id >= first ? own[id - first] : tainted[rank(id)]; }
static u8 naming(u32 a, u32 at) {
  const u32 j = isnamed(a) ? constof(ranked(a)) : NONE;
  if (j == NONE) return 0;
  if (j >= gd[8ull * seen + 1]) { if (at < early) early = at; if (j > late) late = j; }
  return co[j + 1] != 0;
}
static void taint(u32 i, u32 at) {
  const u64 x = raw[i];
  const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & (NODES - 1);
  u8 o = 0;
  if (LIKELY(kind < BVAR)) o = soiled(part1(i)) | soiled(part2(i));
  else if (kind == CONST) o = naming((u32)(x >> 27) & 0x7fffffff, at);
  else if (kind == LET) o = soiled(tri[a].a) | soiled(tri[a].b) | soiled(tri[a].c);
  else if (kind == PROJ) o = soiled(tri[a].c) | naming(tri[a].a, at);
  own[i] = o;
  const u32 id = first + i;
  if (o && rb[id >> 5] >> (id & 31) & 1) settaint(rank(id), 1);
}
// `at` is the place in `walk`, or that of the next node if there is no walk.
static void taintdecl(u32 i, u32 at) {
  const u32 *d = decls[i], end = constend(i);
  u8 o = d[0] >= OPAQUE ? soiled(d[5]) : 0;
  for (u32 j = d[1]; j < end; j++) {
    o |= soiled(consts[j][6]);
    if (consts[j][1] == 4) for (u32 k = 0; k < consts[j][7]; k++) o |= soiled(rules[consts[j][4] + k][2]);
  }
  const u64 b = 8ull * seen++;
  const u32 to = (u32)gd[b + 9];
  if (o) {
    for (u32 j = (u32)gd[b + 1]; j < to; j++) put_co(j + 1, 1);
    for (u32 s = early; s < at; s++) { const u32 v = arranged ? walk[s] : s; if (v < NODES) taint(v, s); }
  }
  if (late < to) { early = NONE; late = 0; }
}
NI void outsides(void) {
  if (!soilrun) return;
  u32 r = soilrun - 1;
  for (seen = run[r].decl; r < nruns; r++) {
    const P p = reading(r);
    first = run[r].node;
    early = NONE; late = 0;
    reads = r;
    arranged = run[r].mixed;
    secondlines(p, end);
    if (!arranged) continue;
    arrange();
    for (u32 s = 0; s < walks; s++) if (walk[s] < NODES) taint(walk[s], s); else taintdecl(walk[s] - NODES, s);
  }
}

#include "hints.h"
#include "lists.h"
#define FORMAT "\"format\":{\"version\":\"3."
static u32 version(u64 size) {
  u64 n = got(0, size <= LOOKED ? size : 1 << 18);
  while (n && tx[n - 1] != '\n') n--;
  NEED(n);
  for (P p = tx; *p != '\n'; p++) if (IS(p, FORMAT "2.0\"")) certain = size <= LOOKED;
  P text = tx, e = tx + n;
  const P at = printed(tx, e);
  if (at < e) {
    if (!formed(tx, at, e)) { odd = 1; put_rc(1ull << 31, 1); }
    cleanto = n;
    text = clean; e = clean + form;
  }
  for (P p = text; *p > '\n'; p++) {
    const u32 known = IS(p, FORMAT "2.0\"") ? 320 : IS(p, FORMAT "1.") ? 310 : 0;
    if (!known) continue;
    certain = known == 320 && size <= LOOKED;
    return known;
  }
  return 0;
}
static void start(void) {
  put_gl(0, 2); put_gl(2, 1); put_gl(4, 1); put_gl(5, SLOTS - 1);
  put_gl(32, 1); put_gl(33, 1); put_gl(34, 2);
  put_vh(1, 12u << 28);
}
void loader(void) {
  const u64 size = length();
  NEED(size);
  format = version(size);
  put_gl(147, format);
  cuts(size);
  foldends();
  foresee();
  const Run *z;
again:
  runs();
  z = &run[nruns];
  if (UNLIKELY(crossed)) { join(); undo(z->node, z->name); goto again; }
  lastname = keptnames; ncs = allc;
  put_gl(35, z->level); put_gl(157, z->level); put_gl(137, size); put_gl(144, lastname);
  nodes();
  rows();
  put_cu(0, nruns);
  for (u32 r = 0; r <= nruns; r++) {
    Run *q = &run[r];
    q->decl = alld - q->decl;
    put_cu(r + 1, r < nruns ? q->from : size);
    put_pt(5 * r, q->node); put_pt(5 * r + 1, rank(q->node)); put_pt(5 * r + 2, q->name); put_pt(5 * r + 3, q->level); put_pt(5 * r + 4, q->decl);
  }
  sort(lastname, ncs);
  if (UNLIKELY(alike) && !twins) { findtwins(lastname, z->name); undo(z->node, z->name); twins = 1; goto again; }
  const int outside = records(z->decl);
  if (certain) faults();
  if (outside) outsides();
  lists();
  hints();
  start();
}
