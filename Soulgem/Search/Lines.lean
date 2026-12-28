/-! The loader, first part: the lines of the file, their marks and their spelling. -/

namespace Soulgem.Search

def lines : String := r#"
// The loader: fills the columns of R from the text of the input. Nothing it does is trusted: where it is wrong, or the
// text not in the usual spelling, the proved programs refuse.
#define CUT (16ull << 20)
#define LEAST 49152ull
enum { LIVE = 8 };  // the most workers at a time
enum { APP, LAM, PI, BVAR = 48, SORT, CONST, LET, PROJ, NAT, STR, BYTES };
enum { AXIOM, QUOT, IND, OPAQUE, THM, DEF };
#define NONE 0xffffffffu
#define WIDE (1u << 30)
#define PARAM (1u << 31)
#define NEED(c) do { if (UNLIKELY(!(c))) stop(); } while (0)
typedef const u8 *P;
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
  u32 sequence_[DECLS], walk_[NODES + DECLS];
  u64 trail_[NODES + DECLS];
  u64 live_[NODES / 64 + 1], leaves_[NODES / 64 + 1], fair_[NODES / 64 + 1];
  u32 sizes_[LEVELS];
  u32 items_[ITEMS], merged_[SORTED], consts_[CONSTS][16], decls_[DECLS][8], rules_[RULES][4];
  u8 open_[LEVELS], own_[NODES + DECLS], over_[NODES], clean_[CLEAN + 64];
  Run run_[RUNS + 1];
};
#define TOP 0xc0000000ull
#define L ((struct Low *)0x20000000ull)
#define raw L->raw_
#define live L->live_
#define leaves L->leaves_
#define fair L->fair_
#define limbs L->limbs_
#define tri L->tri_
#define nameat L->places_
#define given L->given_
#define sequence L->sequence_
#define walk L->walk_
#define trail L->trail_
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
// Until `nodes` writes the masks, `mk` has the uses of the names in its even cells and the table of lists in the others. A file with so many nodes that the runs write to `mk` has both behind them.
static u64 apart;
#define USES(v) (apart + 2ull * (v))
#define uses(v) ((u32)mk[USES(v)])
#define SLOT_(s) (apart + 2ull * (s) + 1)
static u32 slotmask, nlists, topname;  // the places of the table less one; its lists; behind the last name with a use
inline void setuse(u32 v, u32 x) { if (v >= topname) topname = v + 1; put_mk(USES(v), x); }
inline void sethead(u64 i, u32 v) { put_n3(BEHIND + i, v); }
inline void settaint(u64 t, u8 v) { put_dp(BEHIND + t, v); }
static P here;       // where `text_` and `numbers_` start and stop; no store may go through the address of a local
static P base, end;  // the text of the run that is read
static int odd;      // whether the text is not in the printer's form
static int marred;   // whether a string or a byte literal of the text has a fault; no exit rests on it
static u64 cleanfrom, cleanto;  // the bytes of the file that `clean` holds
static u32 cleanat;  // where its text begins there
static int strange, renumbers;  // whether some name, level or term does not have the next number; whether `clean` has other numbers than the file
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
inline u32 firstline(u32 a) { for (u32 i = 0; i < nmore; i++) if (more[i][0] == a) return more[i][1]; return a; }
static void noted(u32 *at, u32 id) {
  if (!*at) *at = id;
  else if (*at != id && firstline(id) == id && nmore < MORE) { more[nmore][0] = id; more[nmore++][1] = *at; }
}

inline u64 ld8(P p) { u64 x; __builtin_memcpy(&x, p, 8); return x; }
inline u32 pop(u64 x) { return (u32)__builtin_popcountll(x); }
inline int digit(u8 c) { return (u8)(c - '0') < 10; }
// The number at *pp, by eight digits at once. What stands behind a number, one of , } ] ", differs from a digit in the upper half.
#define UPPER 0xf0f0f0f0f0f0f0f0ull
// After Daniel Lemire, "Quickly parsing eight digits" (2018).
inline u32 eight(u64 x) {
  x = x * 10 + (x >> 8);
  return (u32)(((x & 0x000000FF000000FFull) * 0x000F424000000064ull + ((x >> 16) & 0x000000FF000000FFull) * 0x0000271000000001ull) >> 32);
}
inline u64 num(P *pp) {
  const u64 d = ld8(*pp) ^ 0x3030303030303030ull, no = d & UPPER;
  if (LIKELY(no)) {
    const u32 bits = (u32)__builtin_ctzll(no) & 56;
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
inline int same(P p, const char *s, u32 n) { for (u32 i = 0; i < n; i++) if (p[i] != (u8)s[i]) return 0; return 1; }
#define IS(p, s) same(p, s, LEN(s))
#define EACH(c) ((c) * 0x0101010101010101ull)
// The lowest bit that is set here stands in the first byte of `d` that is less than c; c <= 128.
inline u64 less(u64 d, u64 c) { return (d - EACH(c)) & ~d & EACH(0x80); }
inline u64 newline(u64 i, u64 n) {
  u64 z = less(ld8(tx + i) ^ EACH('\n'), 1);
  while (!z && i < n) { i += 8; z = less(ld8(tx + i) ^ EACH('\n'), 1); }
  if (z) i += (u32)__builtin_ctzll(z) >> 3;
  return i < n ? i : n;
}
// Behind the digits at p.
inline P past(P p) {
  const u64 no = (ld8(p) ^ 0x3030303030303030ull) & UPPER;
  if (LIKELY(no)) return p + ((u32)__builtin_ctzll(no) >> 3);
  for (p += 8; digit(*p);) p++;
  return p;
}
inline P lineend(P p) {
  u64 z = less(ld8(p), '\n' + 1);
  while (!z) { p += 8; z = less(ld8(p), '\n' + 1); }
  return p + ((u32)__builtin_ctzll(z) >> 3);
}

// The marks of a run stand in `live`, for node 64 w + j of `low` on in bit 63 - j of word w, so that the last node is found first;
// those of earlier runs in `rb`.
inline void earlier(u64 id) { const u32 x = (u32)rb[id >> 5]; if (UNLIKELY(!(x >> (id & 31) & 1))) put_rb(id >> 5, x | 1u << (id & 31)); }
inline void mark(u32 id) {
  const u32 k = id - low;
  if (LIKELY(k < NODES)) { live[k >> 6] |= 1ull << 63 >> (k & 63); return; }
  earlier(id);
}
// A part stands before what it is a part of, so that no walk over levels or terms goes round.
inline u32 before_(u32 id) { NEED(id < first + have); return id; }
inline void child(u32 id) { if (before_(id) < first) earlier(id); }
inline u32 rank(u64 id) { return (u32)rc[id >> 5] + pop(rb[id >> 5] & ((1u << (id & 31)) - 1)); }

// Name v of the file is marked as node NAME + v. Until every mark is there, an entry of a list of names has bit 31.
#define NAME (1ull << 33)
// Cell TWINS + v of `nm`: how far before v the first line with the same name is.
#define TWINS (1u << 31)
static int twins;  // whether some name of the file has two lines
inline u32 origin(u32 v) { NEED(v < NAMES); return UNLIKELY(twins) ? v - (u32)nm[TWINS + v] : v; }
inline u32 markname(u32 v) { v = origin(v); earlier(NAME + v); return v; }
inline int isnamed(u32 v) { return rb[(NAME + v) >> 5] >> (v & 31) & 1; }
inline u32 ranked(u32 v) { return rank(NAME + v); }
inline u64 stir(u64 h, u32 x) { h = (h ^ x) * 0x9e3779b97f4a7c15ull; return h ^ h >> 29; }
// The place in `dw` of a list equal to l, or `o`, which the table then has if one of 64 places was free.
static u32 slotted(const u32 *l, u32 n, u32 o) {
  u64 h = n;
  for (u32 i = 0; i < n; i++) h = stir(h, l[i]);
  for (u32 tries = 0, s = (u32)h & slotmask; tries < 64; tries++, s = (s + 1) & slotmask) {
    const u32 q = (u32)mk[SLOT_(s)];
    if (!q) { put_mk(SLOT_(s), o); nlists++; break; }
    if (dw[q] != n) continue;
    u32 i = 0;
    while (i < n && dw[q + 1 + i] == l[i]) i++;
    if (i == n) return q;
  }
  return o;
}
// Overwrites `items`.
static void moreslots(void) {
  for (u32 s = 0; s <= slotmask; s++) if (mk[SLOT_(s)]) put_mk(SLOT_(s), 0);
  slotmask = 2 * slotmask + 1; nlists = 0;
  for (u32 o = 1; o < words; o += (u32)dw[o] + 1) {
    const u32 n = (u32)dw[o];
    for (u32 i = 0; i < n; i++) items[i] = (u32)dw[o + 1 + i];
    slotted(items, n, o);
  }
}
static u32 list(const u32 *l, u32 n) {
  if (!n) return 0;
  const u32 o = words, q = slotted(l, n, o);
  if (q != o) return q;
  NEED(o + (u64)n < 1u << 27);
  put_dw(o, n);
  for (u32 i = 0; i < n; i++) put_dw(o + 1 + i, l[i]);
  words = o + n + 1;
  if (UNLIKELY(2 * nlists >= slotmask && slotmask < LISTS - 1)) moreslots();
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
inline u32 numbers(P *pp, int fill) { here = *pp; const u32 n = numbers_(); *pp = here; return fill ? list(items, n) : 0; }
static u32 names_(int fill) {
  const u32 n = numbers_();
  if (!fill) return 0;
  for (u32 i = 0; i < n; i++) items[i] = markname(items[i]) | PARAM;
  return list(items, n);
}
inline u32 names(P *pp, int fill) { here = *pp; const u32 o = names_(fill); *pp = here; return o; }
static u32 hex(u8 c) { return (c & 15) + 9u * (c >> 6); }
inline int xdigit(u8 c) { return digit(c) || (c >= 'a' && c <= 'f'); }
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
inline u32 text(P *pp) { here = *pp; const u32 o = text_(); *pp = here; return o; }
// The node word of the number whose digits start at p.
static u64 number(P p) {
  u64 x = 0;
  u32 n = 0;
  P q = p;
  while (digit(*q)) q++;
  if (q - p < 10) { while (p < q) x = x * 10 + *p++ - '0'; return (u64)NAT << 58 | x << 27; }
  u32 k = (u32)(q - p);
  while (k > 9) k -= 9;
  for (; p < q; k = 9) {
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

// Lines in the printer's form: no white space, keys in order, the printer's escapes.
enum { KEYS = 32, DEPTH = 24 };
static u32 form;
inline void out(u32 c) { NEED(form < CLEAN); clean[form++] = (u8)c; }
inline P blanks(P p) { while (*p == ' ' || *p == '\t' || *p == '\r') p++; return p; }
static u32 code(P p) {
  u32 x = 0;
  for (u32 i = 0; i < 4; i++) { const u8 c = p[i] | 32; NEED(digit(p[i]) || (c >= 'a' && c <= 'f')); x = x << 4 | hex(p[i]); }
  return x;
}
static void character(u32 c) {
  if (c < 0x80) {
    if (c == '"' || c == '\\') out('\\');
    else if (c == '\n' || c == '\r') { out('\\'); c = c == '\n' ? 'n' : 'r'; }
    else if (c < ' ') { out('\\'); out('u'); out('0'); out('0'); out('0' + (c >> 4)); c = (u8)"0123456789abcdef"[c & 15]; }
    out(c);
    return;
  }
  if (c < 0x800) out(0xc0 | c >> 6);
  else {
    if (c < 0x10000) out(0xe0 | c >> 12); else { out(0xf0 | c >> 18); out(0x80 | (c >> 12 & 63)); }
    out(0x80 | (c >> 6 & 63));
  }
  out(0x80 | (c & 63));
}
static P quoted(P p) {
  out('"');
  while (*p != '"') {
    u32 c = *p++;
    NEED(c >= ' ');
    if (LIKELY(c != '\\')) {
      if (UNLIKELY(c >= 0x80)) { const P q = utf8(p - 1); if (!q) marred = 1; else while (p < q) { out(c); c = *p++; } }
      out(c);
      continue;
    }
    c = *p++;
    if (c == 'u') {
      c = code(p);
      p += 4;
      if (c >> 11 == 0xd800 >> 11) {
        const u32 d = c >> 10 == 0xd800 >> 10 && p[0] == '\\' && p[1] == 'u' ? code(p + 2) : 0;
        if (d >> 10 == 0xdc00 >> 10) { c = 0x10000 + ((c & 1023) << 10 | (d & 1023)); p += 6; } else fault();
      }
    } else c = c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c == 'b' ? '\b' : c == 'f' ? '\f' : c;
    character(c);
  }
  out('"');
  return p + 1;
}
inline int before(u32 a, u32 b) { while (clean[a] == clean[b] && clean[a] != ':') a++, b++; return clean[a] < clean[b]; }
// Rows by depth: the image has no stores through an index into the frame.
static struct Span { u32 from, to; } spans[DEPTH][KEYS];
static u32 orders[DEPTH][KEYS];
static P members(P p, u32 depth) {
  struct Span *const m = spans[depth];
  u32 *const order = orders[depth], n = 0, ordered = 1;
  const u32 from = form;
  for (p = blanks(p); n || *p != '}'; p = blanks(p + 1)) {
    NEED(n < KEYS && *p == '"');
    m[n].from = form;
    p = blanks(quoted(p + 1));
    NEED(*p == ':');
    out(':');
    p = blanks(value(blanks(p + 1), depth));
    m[n].to = form;
    u32 i = n++;
    for (; i && before(m[n - 1].from, m[order[i - 1]].from); i--) { order[i] = order[i - 1]; ordered = 0; }
    order[i] = n - 1;
    if (*p != ',') break;
    out(',');
  }
  NEED(*p == '}');
  if (!ordered) {
    const u32 copy = form;
    for (u32 i = 0; i < n; i++) { if (i) out(','); for (u32 k = m[order[i]].from; k < m[order[i]].to; k++) out(clean[k]); }
    const u32 len = form - copy;
    for (u32 i = 0; i < len; i++) clean[from + i] = clean[copy + i];
    form = from + len;
  }
  out('}');
  return p + 1;
}
static P value(P p, u32 depth) {
  if (*p == '"') return quoted(p + 1);
  if (*p == '{') { NEED(depth); out('{'); return members(p + 1, depth - 1); }
  if (*p == '[') {
    NEED(depth);
    out('[');
    p = blanks(p + 1);
    while (*p != ']') {
      p = blanks(value(p, depth - 1));
      if (*p == ',') { out(','); p = blanks(p + 1); NEED(*p != ']'); } else NEED(*p == ']');
    }
    out(']');
    return p + 1;
  }
  const P q = p;
  while (digit(*p) || (*p >= 'a' && *p <= 'z')) out(*p++);
  NEED(p > q);
  return p;
}
inline int isdecl(P p) { const u8 c = p[2]; return c == 'd' || c == 't' || c == 'o' || c == 'q' || (c == 'a' && p[3] == 'x') || (c == 'i' && p[3] == 'n' && p[4] == 'd'); }
// The first byte with a bit here ends a string or is not plain in it.
inline u64 special(u64 d) { return ((d ^ EACH('"')) - EACH(1) | (d ^ EACH('\\')) - EACH(1) | d - EACH(' ') | d) & EACH(0x80); }
inline P plainto(P p) {
  u64 z = special(ld8(p));
  while (!z) { p += 8; z = special(ld8(p)); }
  return p + ((u32)__builtin_ctzll(z) >> 3);
}
// Behind the string whose text begins at p; 0 if it is not in the printer's form.
inline P stringend(P p) {
  for (;; p++) {
    p = plainto(p);
    const u8 c = *p;
    if (LIKELY(c == '"')) return p + 1;
    if (c < ' ') return 0;
    if (c == '\\') { if (*++p != '"' && *p != '\\' && *p != 'n' && *p != 'r') return 0; continue; }
    const P q = utf8(p);
    if (q) p = q - 1; else marred = 1;
  }
}
static P asis(P p, u32 depth) {
  if (*p == '"') return stringend(p + 1);
  if (*p == '{') {
    if (!depth || *++p == '}') return 0;
    P last = p;
    for (u32 n = 0; n < KEYS; n++) {
      const P key = p;
      if (*p != '"' || !(p = stringend(p + 1)) || *p != ':') return 0;
      if (n) {
        P a = key, b = last;
        while (*a == *b && *a != ':') a++, b++;
        if (*a < *b) return 0;
        last = key;
      }
      if (!(p = asis(p + 1, depth - 1))) return 0;
      if (*p == '}') return p + 1;
      if (*p++ != ',') return 0;
    }
    return 0;
  }
  if (*p == '[') {
    if (!depth) return 0;
    if (*++p == ']') return p + 1;
    for (;; p++) {
      if (!(p = asis(p, depth - 1))) return 0;
      if (*p == ']') return p + 1;
      if (*p != ',') return 0;
    }
  }
  const P q = p;
  p = past(p);
  while (digit(*p) || (u8)(*p - 'a') < 26) p++;
  return p > q ? p : 0;
}
inline P little(P p, u32 *n) { u32 x = 0, k = 0; for (; digit(*p); p++, k++) x = 10 * x + (*p - '0'); *n = x; return k && k < 10 ? p : 0; }
inline P appline(P p, u32 *a, u32 *f, u32 *i) {
  if (!IS(p, "{\"app\":{\"arg\":") || !(p = little(p + LEN("{\"app\":{\"arg\":"), a))) return 0;
  if (!IS(p, ",\"fn\":") || !(p = little(p + LEN(",\"fn\":"), f))) return 0;
  if (!IS(p, "},\"ie\":") || !(p = little(p + LEN("},\"ie\":"), i))) return 0;
  return IS(p, "}\n") ? p + 2 : 0;
}
// Looks at the digits of a byte literal, if the line at p has one.
inline void digits(P p) {
  if (!IS(p, "{\"byteArrayVal\":\"")) return;
  for (p += LEN("{\"byteArrayVal\":\""); *p != '"'; p += 2) if (!xdigit(p[0]) || !xdigit(p[1])) { marred = 1; return; }
}
static u32 following[4] = {0, 1, 1, 0};  // the next name, level and term
// Looks at the number that the line at p gives; q is behind the line.
inline void inorder(P p, P q) {
  u32 k = 3;
  if (p[2] == 'i') {
    if (p[4] != '"') return;
    k = p[3] == 'e' ? 3 : p[3] == 'n' ? 1 : 2;
    p += LEN("{\"ie\":");
  } else {
    if (p[2] == 'm' || isdecl(p)) return;
    for (p = q - LEN("}\n"); digit(p[-1]);) p--;
  }
  strange |= (u32)num(&p) != following[k]++;
}
// The first line from p on that is not in the printer's form, or e.
static P printed(P p, P e) {
  u32 a, f, i;
  for (P q; p < e; p = q) {
    if ((q = appline(p, &a, &f, &i))) { strange |= i != following[3]++; continue; }
    q = asis(p, DEPTH);
    if (!q || *q++ != '\n') return p;
    digits(p);
    inorder(p, q);
  }
  return p;
}
// Whether the text is in the printer's form; `clean` gets it in that form. The lines before `at` are known to be so.
static int formed(P p, P at, P e) {
  int same = 1;
  form = 0;
  for (;;) {
    const u64 n = (u64)(at - p);
    NEED(form + n + 8 <= CLEAN);
    for (u64 i = 0; i < n; i += 8) __builtin_memcpy(clean + form + i, p + i, 8);
    form += (u32)n;
    if (at >= e) return same;
    const u32 from = form;
    p = blanks(value(blanks(at), DEPTH));
    NEED(*p == '\n');
    out('\n');
    p++;
    same &= form - from == (u64)(p - at);
    for (u32 i = from; same && i < form; i++) same = clean[i] == at[i - from];
    digits(clean + from);
    inorder(clean + from, clean + form);
    at = printed(p, e);
  }
}
// What a number stands for, by its key: a name, a level or a term. Number v of the file is number w of `clean`: w stands at PLACE(k, 0) + v, v at PLACE(k, 1) + w.
#define PLACE(k, back) ((1ull << 31) + ((u64)(2 * (k) + (back)) << 24))
enum { NUMBERED = 1 << 24, OWNED = 4, VERBATIM = 8 };
static const struct { u8 kind; char key[12]; } kinds[] = {{1 | OWNED, "in"}, {2 | OWNED, "il"}, {3 | OWNED, "ie"}, {VERBATIM, "data"},
  {1, "name"}, {1, "typeName"}, {1, "pre"}, {1, "param"}, {1, "levelParams"}, {1, "all"}, {1, "ctors"}, {1, "ctor"}, {1, "induct"},
  {2, "us"}, {2, "sort"}, {2, "succ"}, {2, "max"}, {2, "imax"},
  {3, "fn"}, {3, "arg"}, {3, "body"}, {3, "type"}, {3, "value"}, {3, "struct"}, {3, "rhs"}, {3, "expr"}};
static u32 kindof(P p) {
  for (u32 i = 0; i < sizeof(kinds) / sizeof(kinds[0]); i++) {
    const char *const s = kinds[i].key;
    u32 n = 0;
    while (s[n] && p[n] == (u8)s[n]) n++;
    if (!s[n] && p[n] == '"') return kinds[i].kind;
  }
  return 0;
}
// The number in `clean` of number v of the file, NONE if there is none.
static u32 inplace(u32 k, u32 v) {
  if (v >= NUMBERED) return NONE;
  const u32 w = (u32)rc[PLACE(k, 0) + v];
  return w < following[k] && rc[PLACE(k, 1) + w] == v && (k == 3 || !v == !w) ? w : NONE;
}
static void decimal(u32 v) {
  static const u32 tens[] = {10000000, 1000000, 100000, 10000, 1000, 100, 10, 1};
  u32 i = 0;
  while (i < 7 && v < tens[i]) i++;
  for (; i < 8; i++) { u32 d = '0'; for (; v >= tens[i]; v -= tens[i]) d++; out(d); }
}
// Behind the string at p, and behind the value at p, in `clean`.
inline P closing(P p) { for (p++; *p != '"'; p++) if (*p == '\\') p++; return p + 1; }
static P valueend(P p) {
  for (u32 inside = 0;;) {
    if (*p == '"') { p = closing(p); continue; }
    if (!inside && (*p == ',' || *p == '}' || *p == ']')) return p;
    if (*p == '{' || *p == '[') inside++;
    if (*p == '}' || *p == ']') inside--;
    p++;
  }
}
// Writes the lines of `clean` from p to e behind it, with the numbers in order; with `fill`, chooses them. Whether every number is given once and before its use.
static int renumber(P p, P e, int fill) {
  u32 k = 0;
  if (fill) { following[1] = following[2] = 1; following[3] = 0; }
  while (p < e) {
    if (*p == '"') {
      P q = closing(p);
      if (*q == ':') { k = kindof(p + 1); if (k == VERBATIM) q = valueend(q + 1); }
      while (p < q) out(*p++);
      continue;
    }
    if (!(k & 3) || !digit(*p)) { out(*p++); continue; }
    u32 v, w;
    if (!(p = little(p, &v))) return 0;
    w = inplace(k & 3, v);
    if (fill && k & OWNED) {
      k &= 3;
      if (w != NONE && (v || k == 3)) return 0;
      w = following[k];
      if (v >= NUMBERED || w >= NUMBERED || (!v && k != 3)) return 0;
      following[k]++;
      put_rc(PLACE(k, 0) + v, w); put_rc(PLACE(k, 1) + w, v);
    }
    if (w == NONE) return 0;
    decimal(w);
  }
  return 1;
}
"#

end Soulgem.Search
