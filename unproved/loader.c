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
#define SOUND(c) do { if (UNLIKELY(!(c))) { if (certain) refused(__LINE__); stop(); } } while (0)
#define NEED(c) do { if (UNLIKELY(!(c))) stop(); } while (0)
typedef const u8 *P;
typedef uint16_t u16;
static u32 format;
static int distant;  // whether some variable has an index that no mask holds; then the values of theorems are in the table too
static int certain;  // whether the whole text has been looked at, and its format is 3.2.0

// Cells of the scratch arrays. A run has at most 2^27 bytes, and the line of a node at least 20.
enum { RUNS = 512, LOOK = 48 << 20, NODES = 1 << 23, TABLE = 1 << 27, IDS = 1 << 29, LISTS = 1 << 22, LEVELS = 1 << 22, LEVELNODES = 1 << 14, NAMES = 1 << 26,
  CONSTS = 1 << 22, DECLS = 1 << 22, RULES = 1 << 22, ITEMS = 1 << 16, LIMBS = 1 << 18, LOOKED = 1 << 24, SORTED = 1 << 24, CLEAN = 1 << 28, SLOTS = 1 << 10 };
typedef struct { u32 a, b, c; } Triple;
typedef struct { u64 from, to; u32 node, name, level, decl; } Run;
// All scratch lies below 4 GiB, zero at the start. The rows of a run stand here, those of the file in the columns.
struct Low {
  u64 raw_[NODES], limbs_[LIMBS];
  Triple tri_[NODES];
  u32 places_[NODES], given_[NODES];
  u16 uses_[NAMES];
  u64 live_[NODES / 64 + 1], leaves_[NODES / 64 + 1], fair_[NODES / 64 + 1];
  union { u32 slots_[LISTS], heads_[NAMES], sizes_[LEVELS]; u64 zeros_[NAMES / 2]; };  // the names are ordered when all lists are there
  u32 items_[ITEMS], merged_[SORTED], consts_[CONSTS][16], decls_[DECLS][8], rules_[RULES][4];
  u8 open_[LEVELS], own_[NODES], tainted_[TABLE], clean_[CLEAN + 64];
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
#define slots L->slots_
#define items L->items_
#define heads L->heads_
#define sizes L->sizes_
#define merged L->merged_
#define consts L->consts_
#define decls L->decls_
#define rules L->rules_
#define own L->own_
#define tainted L->tainted_
#define clean L->clean_
#define run L->run_
#define opens L->open_
static P here;       // where `text_` and `numbers_` start and stop; no store may go through the address of a local
static P base, end;  // the text of the run that is read
static int odd;      // whether the text is not in the printer's form
static u32 low;       // the first node of the run, down to a multiple of 64
static u32 nruns, first, have, ntri, nlets, nprojs, ncon, ndec, nrul, allc, alld, allr, kept, keptnames, words, chars, longs;
static u32 firstName, endName, firstLevel, endLevel;
// While the runs are read, from the last to the first, `uses` has for a name the first run known to use it, plus one,
// and `given` for a name of the run its declaration there, plus one. A declaration whose name is older has its terms in the table.
static u32 reads;
static u32 earlyname[OWNS];

AI u64 ld8(P p) { u64 x; __builtin_memcpy(&x, p, 8); return x; }
AI u32 pop(u64 x) { return (u32)__builtin_popcountll(x); }
AI int digit(u8 c) { return (u8)(c - '0') < 10; }
// The number at *pp, by eight digits at once. What stands behind a number, one of , } ] ", differs from a digit in the upper half.
#define UPPER 0xf0f0f0f0f0f0f0f0ull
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
AI void earlier(u32 id) { const u32 x = (u32)rb[id >> 5]; if (UNLIKELY(!(x >> (id & 31) & 1))) put_rb(id >> 5, x | 1u << (id & 31)); }
AI void mark(u32 id) {
  const u32 k = id - low;
  if (LIKELY(k < NODES)) { live[k >> 6] |= 1ull << 63 >> (k & 63); return; }
  if (UNLIKELY(id >= IDS)) stop();
  earlier(id);
}
// A part stands before what it is a part of, so that no walk over levels or terms goes round.
AI u32 before_(u32 id) { NEED(id < first + have); return id; }
AI void child(u32 id) { if (before_(id) < first) earlier(id); }
AI u32 rank(u32 id) { return (u32)rc[id >> 5] + pop(rb[id >> 5] & ((1u << (id & 31)) - 1)); }

// Name v of the file is marked as node NAME + v. Until every mark is there, an entry of a list of names has bit 31.
#define NAME (1u << 30)
AI u32 markname(u32 v) { NEED(v < NAMES); earlier(NAME + v); return v; }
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
static int samelist(u32 a, u32 b) {
  if (a == b) return 1;
  if (!a || !b || dw[a] != dw[b]) return 0;
  for (u32 i = 1; i <= dw[a]; i++) if (dw[a + i] != dw[b + i]) return 0;
  return 1;
}
static u32 hex(u8 c) { return (c & 15) + 9u * (c >> 6); }
AI int xdigit(u8 c) { return digit(c) || (c >= 'a' && c <= 'f'); }
static P wide(P p) {
  const u32 c = *p, n = c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4;
  SOUND(c >= 0xc2 && c < 0xf5);
  SOUND(p[1] >> 6 == 2 && (c != 0xe0 || p[1] >= 0xa0) && (c != 0xed || p[1] < 0xa0) && (c != 0xf0 || p[1] >= 0x90) && (c != 0xf4 || p[1] < 0x90));
  for (u32 i = 2; i < n; i++) SOUND(p[i] >> 6 == 2);
  return p + n;
}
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
AI void pair(u64 kind, u32 a, u32 b) { child(a); child(b); raw[have++] = kind << 62 | (u64)a << 31 | b; }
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
#define ROOT(cell, key) CELL(cell, key); root(r[cell], fill)
AI void root(u32 v, int fill) { before_(v); if (fill) mark(v); }
static P ctorline(P p, int fill) {
  u32 *r = newconst(3);
  CELL(9, "{\"cidx\":"); CELL(3, ",\"induct\":"); FLAG(",\"isUnsafe\":", 0); LIST(5, ",\"levelParams\":"); CELL(0, ",\"name\":");
  CELL(12, ",\"numFields\":"); CELL(8, ",\"numParams\":"); ROOT(6, ",\"type\":");
  return p + 1;
}
static P recline(P p, int fill) {
  u32 *r = newconst(4);
  LIST(3, "{\"all\":"); FLAG(",\"isUnsafe\":", 0); FLAG(",\"k\":", 1); LIST(5, ",\"levelParams\":"); CELL(0, ",\"name\":");
  CELL(9, ",\"numIndices\":"); CELL(12, ",\"numMinors\":"); CELL(11, ",\"numMotives\":"); CELL(8, ",\"numParams\":");
  p += LEN(",\"rules\":[");
  r[4] = nrul;
  while (*p != ']') {
    NEED(nrul + 1 < RULES);
    u32 *g = rules[nrul++];
    if (*p == ',') p++;
    g[0] = (u32)NUM(LEN("{\"ctor\":")); g[1] = (u32)NUM(LEN(",\"nfields\":")); g[2] = (u32)NUM(LEN(",\"rhs\":"));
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
  FLAG(",\"isUnsafe\":", 0); LIST(5, ",\"levelParams\":"); CELL(0, ",\"name\":");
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
static u32 walked, known;
static u32 together;  // the terms of all runs are common ones
static int maybe(u32 t) {
  if (t < known) return (int)(fair[t >> 6] >> (t & 63) & 1);
  if (t < first || ++walked > 4096) return 1;
  const u64 x = raw[t - first];
  const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
  if (kind < BVAR) return maybe((u32)(x >> 31) & 0x7fffffff) && maybe((u32)x & 0x7fffffff);
  if (kind != CONST) return kind == BVAR || (kind == SORT && !a);
  static const u8 named[6] = {OWN_Nat, OWN_Nat_zero, OWN_Nat_succ, OWN_Nat_rec, OWN_False, OWN_Eq};
  int all = 1;
  for (u32 i = 0; i < 6; i++) { const u32 q = earlyname[named[i]]; if (q == a) return 1; all &= q != 0; }
  return !all;
}
// Cell 6 of a declaration of the run: whether its terms are in the table.
static void keepdecl(u32 *d) { d[6] = 1; mark(consts[d[1]][6]); if (d[0] == DEF || distant) mark(d[5]); else child(d[5]); }
static void plain(u32 *d) {
  const u32 *r = consts[d[1]];
  NEED(r[0] < NAMES);
  if (r[0] >= firstName && r[0] < endName) given[r[0] - firstName] = ndec;
  walked = 0;
  if (together || uses[r[0]] || r[10] & 1 || meant(r[0]) || (d[0] == THM && maybe(r[6]))) keepdecl(d);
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
static P declline(P p, int fill) {
  NEED(ndec + 1 < DECLS);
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
  LIST(5, "\"levelParams\":"); CELL(0, ",\"name\":");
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
  const u64 a = NUM(kind == 0 ? LEN("succ\":") : kind == 1 ? LEN("param\":") : kind == 2 ? LEN("max\":[") : LEN("imax\":["));
  const u64 b = kind < 2 ? 0 : NUM(1);
  if (kind == 1) markname((u32)a);
  put_rl(id, kind << 62 | a << 31 | b);
  return lineend(p) + 1;
}
AI P constline(P p, int fill) {
  const u32 name = (u32)NUM(LEN("{\"const\":{\"name\":"));
  if (fill) {
    NEED(name < NAMES);
    if (uses[name] != reads + 1) { uses[name] = (u16)(reads + 1); markname(name); }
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
      const u32 i = (u32)NUM(LEN(",\"proj\":{\"idx\":")), of = (u32)NUM(LEN(",\"struct\":")), of_ = (u32)NUM(LEN(",\"typeName\":"));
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
      else leaf(STR, (u64)(p + LEN(",\"strVal\":\"") - base), 0);
      break;
    case 'n': leaf(NAT, (u64)(p + LEN(",\"natVal\":\"") - base), 0); break;
    default: stop();
  }
  return lineend(p) + 1;
}
AI int isdecl(P p) { const u8 c = p[2]; return c == 'd' || c == 't' || c == 'o' || c == 'q' || (c == 'a' && p[3] == 'x') || (c == 'i' && p[3] == 'n' && p[4] == 'd'); }
static void taintnode(void);
static void taintdecl(void);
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
      else leaf(BYTES, (u64)(p + LEN("{\"byteArrayVal\":\"") - base), 0);
      p = lineend(p) + 1;
    } else if (p[2] == 'i' && p[3] == 'n' && p[4] == '"') { p = fill ? nameline(p) : lineend(p) + 1; continue; }
    else if (p[2] == 'i' && p[3] == 'l') { p = fill ? levelline(p) : lineend(p) + 1; continue; }
    else if (isdecl(p)) { p = declline(p, fill); if (!fill) taintdecl(); continue; }
    else stop();
    if (!fill) taintnode();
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
// A file for less than two runs of CUT: up to FEW runs of at least LEAST bytes, each up to the end of a declaration nearest to an equal share.
static void fewcuts(u64 size) {
  together = 1;
  const u64 part = size / FEW > LEAST ? size / FEW : LEAST;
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
static P reading(u32 r) {
  const u64 n = run[r].to - run[r].from;
  NEED(n && n <= 1u << 27 && got(run[r].from, n) == n && tx[n - 1] == '\n');
  parts(run[r].from, run[r].to);
  have = ntri = ncon = ndec = nrul = 0;
  base = tx;
  end = tx + n;
  if (UNLIKELY(odd)) { formed(tx, end); base = clean; end = clean + form; }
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
      u64 n = raw[w * 64 + 63 - i + low - first];
      const u32 kind = (u32)(n >> 58);
      const Triple *t = &tri[(u32)(n >> 27) & (NODES - 1)];
      if (LIKELY(kind < BVAR)) { mark((u32)(n >> 31) & 0x7fffffff); mark((u32)n & 0x7fffffff); }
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
          else for (; *p != '"'; p += 2) { NEED(*p > ' '); SOUND(xdigit(p[0]) && xdigit(p[1])); put_nb(chars++, hex(p[0]) << 4 | hex(p[1])); }
          NEED(chars - o < 1 << 27);
          n = (u64)kind << 58 | (u64)o << 27 | (chars - o);
        }
      }
      NEED(kept < TABLE);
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
// The run's rows go behind those of the later runs, the last one first. A number of a row is its distance from the end.
static void lift(void) {
  NEED(allc + (u64)ncon <= CONSTS && alld + (u64)ndec <= DECLS && allr + (u64)nrul <= RULES);
  allc += ncon; alld += ndec; allr += nrul;
  for (u32 i = 0; i < ndec; i++) if (decls[i][0] >= OPAQUE && !decls[i][6]) {
    consts[decls[i][1]][6] |= PARAM;
    if (decls[i][0] == DEF) decls[i][5] |= PARAM;
  }
  for (u32 i = 0; i < ncon; i++) {
    u32 *r = consts[i];
    markname(r[0]);
    if (r[1] == 3) markname(r[3]);
    if (r[1] == 4) r[4] = allr - r[4];
    r[13] = uses[r[0]];
    for (u32 k = 0; k < 14; k++) if (r[k]) put_gc(16ull * (allc - 1 - i) + k, r[k]);
  }
  for (u32 i = 0; i < ndec; i++) {
    u32 *r = decls[i];
    r[1] = allc - r[1];
    for (u32 k = 0; k < 6; k++) if (r[k]) put_gd(8ull * (alld - 1 - i) + k, r[k]);
  }
  for (u32 i = 0; i < nrul; i++) markname(rules[i][0]);
  for (u32 i = 0; i < nrul; i++) for (u32 k = 0; k < 3; k++) if (rules[i][k]) put_gr(4ull * (allr - 1 - i) + k, rules[i][k]);
}
static void earlynames(P p, P e) {
  for (; p < e; p = lineend(p) + 1) {
    if (p[2] != 'i' || p[3] != 'n' || p[4] != '"') continue;
    const u32 id = (u32)NUM(LEN("{\"in\":"));
    if (p[2] != 's') continue;
    const u32 pre = (u32)NUM(LEN(",\"str\":{\"pre\":"));
    p += LEN(",\"str\":\"");
    for (u32 k = 1; k < OWNS; k++) {
      const char *const s = ownnames[k].last;
      u32 n = 0;
      while (s[n]) n++;
      if (pre == earlyname[ownnames[k].before] && (pre || !ownnames[k].before) && p[n] == '"' && same(p, s, n)) earlyname[k] = id;
    }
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
    low = first == after ? 1u << 31 : first & ~63u;  // without nodes every mark goes to `rb`
    firstName = firstLevel = endName = endLevel = NONE;
    firstlines(p, e);
    if (after == NONE && have) z->node = first + have;
    else NEED(first + have == after);
    NEED(name == NONE || endName == NONE || endName == name);
    NEED(level == NONE || endLevel == NONE || endLevel == level);
    if (firstName != NONE) name = firstName;
    if (firstLevel != NONE) level = firstLevel;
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

AI u32 range(u32 m) { u32 v = m & (WIDE - 1); if (m & WIDE) return v >> 16; for (u32 k = 1; k < 32; k *= 2) v |= v >> k; return pop(v); }
AI u32 both(u32 a, u32 b) {
  if (LIKELY(!((a | b) & WIDE)) || a == b) return a | b;
  const u32 x = range(a), y = range(b);
  return ((a | b) & (PARAM | 0xffff)) | WIDE | (x > y ? x : y) << 16;
}
AI u32 under(u32 a) {
  if (LIKELY(!(a & WIDE))) return (a & PARAM) | (a & (WIDE - 1)) >> 1;
  const u32 r = range(a);
  if (r < 2) return a & PARAM;
  return (a & PARAM) | (((a & 0xffff) >> 1 | 1 << 15) & (r < 17 ? (1u << (r - 1)) - 1 : 0xffff)) | WIDE | (r - 1) << 16;
}
static u32 openlist(u32 o) { u32 m = 0; for (u32 i = 1; o && i <= dw[o]; i++) m |= dw[o + i] < LEVELS ? opens[dw[o + i]] : 1; return m ? PARAM : 0; }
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
  for (u32 w = NAME / 32, at = 0; w <= (NAME + run[nruns].name) / 32 + 1; w++) {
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
    if (k == 1) put_rl(l, 1ull << 62 | (u64)ranked(a) << 31);
  }
  for (u32 t = 0; t < n; t++) {
    const u32 u = n - 1 - t;
    u64 x = nd[t];
    if (t < u) { const u64 y = nd[u]; put_nd(u, x); x = y; }
    const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
    u32 m = 0;
    if (LIKELY(kind < BVAR)) {
      const u32 i = rank((u32)(x >> 31) & 0x7fffffff), j = rank((u32)x & 0x7fffffff);
      m = both((u32)mk[i], kind < 16 ? (u32)mk[j] : under((u32)mk[j]));
      x = x >> 62 << 62 | (u64)i << 31 | j;
    } else if (kind == BVAR) m = a < 30 ? 1u << a : WIDE | (a + 1) << 16;
    else if (kind == SORT) m = a < nl && !opens[a] ? 0 : PARAM;
    else if (kind == CONST) { m = openlist((u32)x & ((1 << 27) - 1)); x = (x & ~(0x7fffffffull << 27)) | (u64)ranked(a) << 27; }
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
AI u32 cellrank(u32 v) { return v & PARAM ? v : rank(v); }
AI u32 constcell(u32 k, u32 a, u32 kind, u32 v) { (void)a; return !k || (k == 3 && kind == 3) ? ranked(v) : k == 6 ? cellrank(v) : k == 4 && kind == 4 ? allr - v : v; }
AI u32 declcell(u32 k, u32 kind, u32 b, u32 v) { (void)b; return k == 1 ? allc - v : k == 5 && kind == DEF ? cellrank(v) : v; }
AI u32 rulecell(u32 k, u32 a, u32 b, u32 v) { (void)a; (void)b; return k == 2 ? rank(v) : k ? v : ranked(v); }
AI u32 namecell1(u32 k, u32 a, u32 b, u32 v) { (void)a; (void)b; return k == 1 ? ranked(v) : v; }
NI void rows(void) {
  TURN(gc, allc, 16, 14, constcell)
  TURN(gd, alld, 8, 6, declcell)
  TURN(gr, allr, 4, 3, rulecell)
  TURN(nm, keptnames + 1, 4, 4, namecell1)
  put_gd(8ull * alld + 1, allc);
  put_gl(145, allc); put_gl(146, alld);
}

AI u64 namecell(u32 a, u32 k) { return nm[4ull * a + k]; }
static int less(u32 a, u32 b) {
  if (namecell(a, 0) != namecell(b, 0)) return namecell(a, 0) < namecell(b, 0);
  if (namecell(a, 0) == 2) return namecell(a, 2) < namecell(b, 2);
  if (namecell(a, 3) != namecell(b, 3)) return namecell(a, 3) < namecell(b, 3);
  const P x = nb + namecell(a, 2), y = nb + namecell(b, 2);
  for (u64 i = 0, n = namecell(a, 3); i < n; i++) if (x[i] != y[i]) return x[i] < y[i];
  return 0;
}
// Sorts the n names of one prefix, which stand in `n2` from `at` on, by merging.
static void sorted(u32 at, u32 n) {
  NEED(2ull * n <= SORTED);
  u32 *a = merged, *b = merged + n;
  for (u32 i = 0; i < n; i++) a[i] = (u32)n2[at + i];
  for (u32 k = 1; k < n; k *= 2) {
    for (u32 lo = 0; lo < n; lo += 2 * k) {
      const u32 mid = lo + k < n ? lo + k : n, hi = mid + k < n ? mid + k : n;
      u32 i = lo, j = mid;
      for (u32 o = lo; o < hi; o++) b[o] = i < mid && (j == hi || !less(a[j], a[i])) ? a[i++] : a[j++];
    }
    u32 *t = a; a = b; b = t;
  }
  for (u32 i = 0; i < n; i++) put_n2(at + i, a[i]);
}
NI void order(u32 n, u32 c) {
  NEED(n + 2 < NAMES);
  for (u32 i = 0; i < n / 2 + 1; i++) L->zeros_[i] = 0;
  for (u32 i = 1; i <= n; i++) { NEED(namecell(i, 1) < i); heads[namecell(i, 1) + 1]++; }
  for (u32 i = 0; i <= n; i++) heads[i + 1] += heads[i];
  for (u32 i = 1; i <= n; i++) put_n2(heads[namecell(i, 1)]++, i);
  for (u32 i = 0, s = 0; i <= n; i++) { if (heads[i] - s > 1) sorted(s, heads[i] - s); s = heads[i]; }
  for (u32 i = 0; i < n; i++) put_n1((u32)n2[i], i);
  for (u32 j = 0; j < c; j++) put_n3((u32)gc[16ull * j], j);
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
    if (stated(i)) put_gd(b + 7, 1);
    if (kind == IND) {
      if (a == ownid(OWN_Eq)) put_gl(148, i);
      for (u32 j = from; j < from + gd[b + 2]; j++) {
        const u32 all = (u32)gc[16ull * j + 3];
        if (all && dw[all + 1] == gc[16ull * j]) places(j, all);
        places(j, (u32)gc[16ull * j + 4]);
      }
    } else if (kind == QUOT) put_gl(149, 1);
    else if (kind == AXIOM && safe(from) && (known = axiom(a))) {
      put_gl(149 + (u32)known, 1);
      known = known == 1 ? part[IFF] < ncs && part[EQ] < ncs : known == 2 ? part[NONEMPTY] < ncs : part[EQ] < ncs && part[QUOTIENT] < ncs;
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
      put_ck(w, k);
    }
  }
  // A name that the file declares otherwise than Lean, or not at all, counts as one it does not have.
  for (u32 i = 0; i < 6; i++) {
    const u32 a = ownid(named[i]), j = constof(a);
    put_gl(128 + i, j != NONE && gd[8ull * gc[16ull * j + 13] + 7] ? a : PARAM);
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
enum { K_REC = 1 << 1, ISREC = 1 << 1, IMPRED = 1 << 3, K_TYPE = 1 << 4, PROJS = 1 << 5, ETA = 1 << 6, LARGE = 1 << 7, SHARED = IMPRED | K_TYPE | LARGE, STEPS = 1000 };
static u32 steps;
static int always(u32 l, int zero) {
  if (!l) return zero;
  const u64 x = rl[l];
  const u32 a = (u32)(x >> 31) & 0x7fffffff, b = (u32)x & 0x7fffffff, k = (u32)(x >> 62);
  if (++steps > STEPS) return 0;
  if (k < 2) return !k && !zero;
  if (k == 3) return always(b, zero);
  return zero ? always(a, 1) && always(b, 1) : always(a, 0) || always(b, 0);
}
static u32 body;
static u32 binders(u32 t) {
  for (u32 n = 0; n < STEPS; n++) { const u64 x = nd[t]; if (x >> 62 != PI) { body = t; return n; } t = (u32)x & 0x7fffffff; }
  return NONE;
}
static int flagsfit(u32 j) {
  const u32 f = ROW(j, 10), o = ROW(j, 4), n = o ? (u32)dw[o] : 0, single = dw[ROW(j, 3)] == 1 && !ROW(j, 7);
  if (f & IMPRED && f & (LARGE | PROJS)) return 0;
  if (f & ETA && (!(f & PROJS) || f & ISREC)) return 0;
  if (f & PROJS && (n != 1 || ROW(j, 9))) return 0;
  if (f & K_TYPE && !(single && n == 1 && !ROW(constof(item(o, 1)), 12))) return 0;
  const u32 pis = binders(ROW(j, 6));
  const u64 x = nd[body];
  if (pis == NONE || x >> 58 != SORT) return 1;
  if (pis != ROW(j, 8) + ROW(j, 9)) return 0;
  const u32 l = (u32)(x >> 27) & 0x7fffffff;
  steps = 0;
  const int prop = always(l, 1), data = always(l, 0);
  if (steps > STEPS || item(ROW(j, 3), 1) != ROW(j, 0)) return 1;
  if (f & (IMPRED | K_TYPE) && !prop) return 0;
  return !(f & LARGE) || data || (single && (!n || (n == 1 && f & (ETA | K_TYPE))));
}
static int endsin(u32 c, u32 j) {
  const u32 pis = binders(ROW(c, 6));
  if (pis == NONE) return 1;
  u64 x = nd[body];
  for (u32 n = 0; x >> 62 == APP; n++) { if (n == STEPS) return 1; x = nd[(u32)(x >> 31) & 0x7fffffff]; }
  return x >> 58 == CONST && ((u32)(x >> 27) & 0x7fffffff) == ROW(j, 0) && pis == ROW(c, 8) + ROW(c, 12);
}
AI u32 left(u32 t) { return (u32)(nd[t] >> 31) & 0x7fffffff; }
AI u32 right(u32 t) { return (u32)nd[t] & 0x7fffffff; }
static int isvar(u32 t, u32 k) { return nd[t] == ((u64)BVAR << 58 | (u64)k << 27); }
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
// Lean takes the types that list one another together. Two that do not, and need each other, have no order.
static int circular(u32 j) {
  const u32 b = 8 * ROW(j, 13), from = (u32)gd[b + 1], to = from + (u32)gd[b + 2];
  for (u32 k = from; k < to; k++)
    if (!among(ROW(k, 0), ROW(j, 3)) && !among(ROW(j, 0), ROW(k, 3)) && needs(j, ROW(k, 0)) && needs(k, ROW(j, 0))) return 1;
  return 0;
}
static int sameparams(u32 j, u32 t) { return samelist(ROW(j, 5), ROW(t, 5)) && ROW(j, 8) == ROW(t, 8); }
static int typeagrees(u32 j, u32 t, u32 all) {
  return ofkind(ROW(t, 0), 2) && samelist(ROW(t, 3), all) && sameparams(t, j) && ROW(t, 7) == ROW(j, 7) && !((ROW(t, 10) ^ ROW(j, 10)) & SHARED);
}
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
  const u32 o = ROW(j, 5), p = ROW(t, 5), large = ROW(t, 10) & LARGE;
  if (!samelist(ROW(j, 3), ROW(t, 3)) || ROW(j, 8) != ROW(t, 8) || !(ROW(j, 10) & K_REC) != !(ROW(t, 10) & K_TYPE)) return 0;
  if (!large) return samelist(o, p) && !ROW(j, 7);
  if (dw[o] != dw[p] + 1 || !firstfree(item(o, 1), p)) return 0;
  for (u32 i = 1; i <= dw[p]; i++) if (item(o, i + 1) != item(p, i)) return 0;
  return 1;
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
enum { LINES = LOOKED >> 4 };
static u32 reach[LINES];  // by term of the file, how many binders it wants around it; later the types of the binders around a term
#include "recs.h"
NI void faults(void) {
  for (u32 i = 1; i < lastname; i++) NEED(namecell((u32)n2[i - 1], 1) != namecell((u32)n2[i], 1) || less((u32)n2[i - 1], (u32)n2[i]));
  for (u32 j = 0; j < ncs; j++) SOUND(constof(ROW(j, 0)) == j);
  for (u32 j = 0; j < ncs; j++) if (safe(j)) {
    for (u32 k = 0; ROW(j, 1) == 4 && k < ROW(j, 7); k++) {
      const u64 g = 4ull * (ROW(j, 4) + k);
      const u32 c = constof((u32)gr[g]);
      SOUND(c == NONE || (ROW(c, 1) == 3 && gr[g + 1] == ROW(c, 12)));
    }
    const u32 a = ROW(j, 0), kind = ROW(j, 1), all = ROW(j, 3), ctors = ROW(j, 4);
    if (kind == 2) {
      SOUND(!nosort(j) && !repeats(ROW(j, 5)) && among(a, all) && (dw[all] == 1 || !(ROW(j, 10) & K_TYPE)));
      for (u32 i = 1; i <= dw[all]; i++) { const u32 t = constof(item(all, i)); SOUND(t != NONE && typeagrees(j, t, all)); }
      for (u32 i = 1; ctors && i <= dw[ctors]; i++) {
        const u32 c = constof(item(ctors, i));
        SOUND(ofkind(item(ctors, i), 3) && ROW(c, 3) == a && ROW(c, 9) == i - 1 && sameparams(c, j) && endsin(c, j));
      }
      SOUND(flagsfit(j) && !circular(j));
    } else if (kind == 3) { NEED(!unsafetype(all)); SOUND(ofkind(all, 2) && among(a, ROW(constof(all), 4))); }
    else {
      NEED(kind != 4 || !all || !dw[all] || !unsafetype(item(all, 1)));
      const u32 t = recursorof(a);
      if (kind == 4) SOUND(t != NONE && among(t, all) && recagrees(j, constof(t))); else SOUND(t == NONE);
      if (kind == 5) SOUND(quotient(j, (u32)gd[8ull * ROW(j, 13) + 5] & 3));
    }
    if (kind != 5 && gl[149]) for (u32 k = OWN_Quot; k <= OWN_Quot_ind; k++) SOUND(a != ownid(k));
  }
  for (u32 i = 0; i < gl[146]; i++) if (gd[8ull * i] == IND) SOUND(!otherblock(i));
  SOUND(!mistyped());
}

static u32 seen;
// The first node of the run that names a constant of its own record or a later one, and the last constant so named.
static u32 early, late;
AI u8 soiled(u32 id) { return id >= first ? own[id - first] : tainted[rank(id)]; }
static u8 naming(u32 a, u32 i) {
  const u32 j = isnamed(a) ? constof(ranked(a)) : NONE;
  if (j == NONE) return 0;
  if (j >= gd[8ull * seen + 1]) { if (i < early) early = i; if (j > late) late = j; }
  return co[j + 1] != 0;
}
static void taint(u32 i) {
  const u64 x = raw[i];
  const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & (NODES - 1);
  u8 o = 0;
  if (LIKELY(kind < BVAR)) o = soiled((u32)(x >> 31) & 0x7fffffff) | soiled((u32)x & 0x7fffffff);
  else if (kind == CONST) o = naming((u32)(x >> 27) & 0x7fffffff, i);
  else if (kind == LET) o = soiled(tri[a].a) | soiled(tri[a].b) | soiled(tri[a].c);
  else if (kind == PROJ) o = soiled(tri[a].c) | naming(tri[a].a, i);
  own[i] = o;
  const u32 id = first + i;
  if (o && rb[id >> 5] >> (id & 31) & 1) tainted[rank(id)] = 1;
}
static void taintnode(void) { taint(have - 1); }
static void taintdecl(void) {
  const u32 *d = decls[ndec - 1];
  u8 o = d[0] >= OPAQUE ? soiled(d[5]) : 0;
  for (u32 j = d[1]; j < ncon; j++) {
    o |= soiled(consts[j][6]);
    if (consts[j][1] == 4) for (u32 k = 0; k < consts[j][7]; k++) o |= soiled(rules[consts[j][4] + k][2]);
  }
  const u64 b = 8ull * seen++;
  const u32 to = (u32)gd[b + 9];
  if (o) {
    for (u32 j = (u32)gd[b + 1]; j < to; j++) put_co(j + 1, 1);
    for (u32 i = early; i < have; i++) taint(i);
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
    secondlines(p, end);
  }
}

#include "hints.h"
// Names, levels and terms are numbered in order, names and levels from 1 and terms from 0. Lean's reader refuses any other number, and any reference to
// a number that no earlier line has. What a number refers to follows from its key alone. No declaration may have a variable without a binder either.
enum { TO_NAME, TO_LEVEL, TO_TERM, TO_BODY, ITSELF, INDEX = 7, NOREF };
static u32 due[3];
static u32 refers(P p) {
  switch (p[0]) {
    case 'a': return IS(p, "all\"") ? TO_NAME : IS(p, "arg\"") ? TO_TERM : NOREF;
    case 'b': return IS(p, "body\"") ? TO_BODY : IS(p, "bvar\"") ? INDEX : NOREF;
    case 'c': return IS(p, "ctor\"") || IS(p, "ctors\"") ? TO_NAME : NOREF;
    case 'e': return IS(p, "expr\"") ? TO_TERM : NOREF;
    case 'f': return IS(p, "fn\"") ? TO_TERM : NOREF;
    case 'i': return IS(p, "in\"") ? ITSELF + TO_NAME : IS(p, "il\"") ? ITSELF + TO_LEVEL : IS(p, "ie\"") ? ITSELF + TO_TERM : IS(p, "imax\"") ? TO_LEVEL : IS(p, "induct\"") ? TO_NAME : NOREF;
    case 'l': return IS(p, "levelParams\"") ? TO_NAME : NOREF;
    case 'm': return IS(p, "max\"") ? TO_LEVEL : NOREF;
    case 'n': return IS(p, "name\"") ? TO_NAME : NOREF;
    case 'p': return IS(p, "pre\"") || IS(p, "param\"") ? TO_NAME : NOREF;
    case 'r': return IS(p, "rhs\"") ? TO_TERM : NOREF;
    case 's': return IS(p, "succ\"") || IS(p, "sort\"") ? TO_LEVEL : IS(p, "struct\"") ? TO_TERM : NOREF;
    case 't': return IS(p, "type\"") ? TO_TERM : IS(p, "typeName\"") ? TO_NAME : NOREF;
    case 'u': return IS(p, "us\"") ? TO_LEVEL : NOREF;
    case 'v': return IS(p, "value\"") ? TO_TERM : NOREF;
    default: return NOREF;
  }
}
static int quotword(P p) { return IS(p, ":\"type\"") || IS(p, ":\"ctor\"") || IS(p, ":\"lift\"") || IS(p, ":\"ind\""); }
AI P little(P p, u32 *n) { u32 x = 0, k = 0; for (; digit(*p); p++, k++) x = 10 * x + (*p - '0'); *n = x; return k && k < 10 ? p : 0; }
AI P appline(P p, u32 *a, u32 *f, u32 *i) {
  if (!IS(p, "{\"app\":{\"arg\":") || !(p = little(p + LEN("{\"app\":{\"arg\":"), a))) return 0;
  if (!IS(p, ",\"fn\":") || !(p = little(p + LEN(",\"fn\":"), f))) return 0;
  if (!IS(p, "},\"ie\":") || !(p = little(p + LEN("},\"ie\":"), i))) return 0;
  return IS(p, "}\n") ? p + 2 : 0;
}
static void numbered(P p, P e) {
  due[0] = due[1] = 1;
  u32 ref = NOREF, mine = NOREF, pair = 0;  // `pair`: the levels that a `max` or `imax` still wants, plus one
  u32 far = 0;                              // how many binders the terms of the line want around them
  int unchecked = 0;                        // whether Lean's checker leaves the line out
  for (p = lineend(p) + 1; p < e;) {
    u32 a, f, i;
    P q;
    while (p[-1] == '\n' && p < e && (q = appline(p, &a, &f, &i)) && i == due[TO_TERM] && a < i && f < i && i < LINES) {
      reach[i] = reach[a] > reach[f] ? reach[a] : reach[f]; due[TO_TERM]++; p = q;
    }
    if (p >= e) break;
    if (*p == '"') {
      const P from = ++p;
      for (; *p != '"'; p++) p += *p == '\\';
      if (*++p == ':') {
        if (IS(from, "data\"")) return;
        if (IS(from, "kind\"") && !quotword(p)) refused(__LINE__);
        if (IS(from, "max\"") || IS(from, "imax\"")) pair = 3;
        unchecked |= IS(from, "isUnsafe\":t") || (IS(from, "safety\"") && !IS(from, "safety\":\"s"));
        ref = refers(from);
      }
    } else if (digit(*p)) {
      u64 n = 0;
      for (; digit(*p); p++) if (n < NONE) n = 10 * n + (*p - '0');
      if (ref < ITSELF) {
        const u32 to = ref == TO_BODY ? TO_TERM : ref;
        if (n >= due[to] || pair == 1) refused(__LINE__);
        pair -= pair > 1;
        if (to == TO_TERM) { const u32 x = reach[n], y = x - (ref == TO_BODY && x); if (y > far) far = y; }
      } else if (ref == INDEX) { far = n < 1u << 31 ? (u32)n + 1 : 1u << 31; distant |= n >= 16383; }
      else if (ref != NOREF) { mine = ref - ITSELF; if (n != due[mine]) refused(__LINE__); }
    } else if (*p++ == '\n') {
      if (pair > 1) refused(__LINE__);
      if (mine == TO_TERM) { NEED(due[mine] < LINES); reach[due[mine]] = far; }
      else if (mine == NOREF && far && !unchecked) refused(__LINE__);
      if (mine != NOREF) due[mine]++;
      ref = mine = NOREF; pair = far = 0; unchecked = 0;
    }
  }
}
static int printed(P p, P e) {
  u32 a, f, i;
  for (P q; p < e; p = q) if (!(q = appline(p, &a, &f, &i))) { q = asis(p, DEPTH); if (!q || *q++ != '\n') return 0; }
  return 1;
}
#define FORMAT "\"format\":{\"version\":\"3."
static u32 version(u64 size) {
  u64 n = got(0, size <= LOOKED ? size : 1 << 18);
  while (n && tx[n - 1] != '\n') n--;
  NEED(n);
  for (P p = tx; *p != '\n'; p++) if (IS(p, FORMAT "2.0\"")) certain = size <= LOOKED;
  P text = tx, e = tx + n;
  if (!printed(tx, e)) {
    if (!formed(tx, e)) { odd = 1; put_rc(1ull << 31, 1); }
    text = clean; e = clean + form;
  }
  const int whole = n == size;
  for (P p = text; *p > '\n'; p++) {
    const u32 known = IS(p, FORMAT "2.0\"") ? 320 : IS(p, FORMAT "1.") ? 310 : 0;
    if (!known) continue;
    certain = known == 320 && size <= LOOKED;
    if (whole) numbered(text, e);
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
  runs();
  const Run *z = &run[nruns];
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
  order(lastname, ncs);
  const int outside = records(z->decl);
  if (certain) faults();
  if (outside) outsides();
  hints();
  if (!regular()) put_gl(258, IRREGULAR);
  start();
}
