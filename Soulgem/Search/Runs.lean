/-! The loader, second part: runs, terms, names, records, and the order of declarations. -/

namespace Soulgem.Search

def runs : String := r#"
inline void node(u64 w) { NEED(have < NODES); raw[have++] = w; }
inline void leaf(u32 kind, u64 a, u64 b) { const u32 k = first - low + have; leaves[k >> 6] |= 1ull << 63 >> (k & 63); node((u64)kind << 58 | a << 27 | b); }
// Without a test of `have`: a run has at most 2^27 / 27 such lines, and what follows `raw` is scratch too.
// A part has 31 bits there; from node 2^31 on bit 31 of both stands in `over`, and in `mk` until the places of the parts are known.
#define FAR(id) UNLIKELY((id) >= PARAM - NODES)
inline void pair(u64 kind, u32 a, u32 b) {
  const u32 top = first + have;
  NEED(a < top && b < top);
  if (a < first) earlier(a);
  if (b < first) earlier(b);
  u64 parts = (u64)a << 31 | b;
  if (FAR(first)) { over[have] = (u8)(a >> 31 | b >> 31 << 1); parts = (u64)(a & ~PARAM) << 31 | (b & ~PARAM); }
  raw[have++] = kind << 62 | parts;
}
inline u32 part1(u32 i) { return ((u32)(raw[i] >> 31) & ~PARAM) | (FAR(first) ? (over[i] & 1u) << 31 : 0); }
inline u32 part2(u32 i) { return ((u32)raw[i] & ~PARAM) | (FAR(first) ? over[i] >> 1 << 31 : 0); }
inline void triple(u32 kind, u32 a, u32 b, u32 c) {
  if (kind == LET) { child(a); child(b); }
  child(c);
  node((u64)kind << 58 | (u64)ntri << 27);
  tri[ntri++] = (Triple){a, b, c};
}
inline P binder(P p, u32 *type, u32 *body) {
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
inline P flag(P p, u32 *r, u32 bit) { const int t = *p == 't'; r[10] |= (u32)t << bit; return p + (t ? 4 : 5); }
#define FLAG(key, bit) p = flag(p + LEN(key), r, bit)
#define LIST(cell, key) p += LEN(key), r[cell] = names(&p, fill)
#define CELL(cell, key) r[cell] = (u32)NUM(LEN(key))
#define NAMED(cell, key) r[cell] = origin((u32)NUM(LEN(key)))
#define ROOT(cell, key) CELL(cell, key); root(r[cell], fill)
inline void root(u32 v, int fill) { before_(v); if (fill) mark(v); }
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
inline void copyrow(u32 to, u32 from) { for (u32 k = 0; k < 16; k++) consts[to][k] = consts[from][k]; }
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
static u8 oplen[sizeof(opnames) / sizeof(opnames[0])];
inline u32 ending(u32 n, u32 last) { return (n * 37 + last) & 255; }
static void foldends(void) {
  for (u32 k = 0; k < sizeof(opnames) / sizeof(opnames[0]); k++) {
    u32 n = 0, l = 0;
    for (; opnames[k][n]; n++) l = opnames[k][n] == '.' ? 0 : l + 1;
    oplen[k] = (u8)n;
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
    u32 n = oplen[k], x = a;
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
inline int ending_in(P p, const char *s) { u32 n = 0; while (s[n] && p[n] == (u8)s[n]) n++; return !s[n] && p[n] == '"'; }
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
  if (together || (r[6] | (d[0] == DEF ? d[5] : 0)) >> 31 || uses(r[0]) || r[10] & 1 || meant(r[0]) || (d[0] == THM && maybe(r[6]))) keepdecl(d);
  else { child(r[6]); child(d[5]); }
}
// A node of the table names a: its declaration is before the node in the run, or its name was in use when it was read.
inline void needed(u32 a) {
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
static int trailing;  // whether a run has such terms
static void aheads(void) {
  for (u32 c = 0; c < allc; c++) if (uses((u32)gc[16ull * c]) == (OLD | (reads + 1)) && (gc[16ull * c + 1] < 2 || gc[16ull * c + 1] > 4)) { cross(); return; }
  for (u32 i = 0; i < firsts; i++) if (uses(walk[i]) & OLD) setuse(walk[i], OLD | (ahead + 1));
  ahead = 0; trailing = 1;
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
static void namerows(void) {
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
inline P constline(P p, int fill) {
  const u32 name = origin((u32)NUM(LEN("{\"const\":{\"name\":")));
  if (fill) {
    if ((uses(name) & RUNOF) != reads + 1) {
      if (UNLIKELY(uses(name) & OLD)) {
        const u32 r = (uses(name) & RUNOF) - 1;
        if (r > ahead) ahead = r;
      }
      setuse(name, (uses(name) & OLD) | (reads + 1));
      walk[firsts++] = name;
      markname(name);
    }
  }
  p += LEN(",\"us\":");
  leaf(CONST, name, numbers(&p, fill));
  return lineend(p) + 1;
}
inline P exprline(P p) {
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
// The lines from p to e. The first reading also writes names, levels and lists; the second one carries the outside mark.
inline void lines(P p, P e, int fill) {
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
    else if (isdecl(p)) { p = declline(p, fill); if (!fill && !arranged) taintdecl(ndec - 1); continue; }
    else stop();
    if (!fill && !arranged) taint(have - 1);
  }
  NEED(p == e);
}
static void firstlines(P p, P e) { lines(p, e, 1); }
static void secondlines(P p, P e) { lines(p, e, 0); }

// The input is read between two calls of `loader`: a call ends with the number of bytes that it needs in tx, and cell ASKED of gl holds their place in the file.
enum { PIECE = 1u << 27 };  // the longest run
enum { FIRST, GROW, HALVE, VERSION, FEWCUTS, CUTS, FORESEE, HELPING, ONERUN, SLOTREAD, RAWREAD, TEXTREAD, TAKEN, GATHER, EXTRACT, ROOMREAD, RAWWRITTEN, TEXTWRITTEN, SLOTWRITTEN, MARKED, COUNTREAD, JOINED, OUTSIDE };
static u32 phase, turn, split;
static u64 size, lower, high, middle, wanting;
static u64 read(u32 next, u64 at, u64 n) { phase = next; put_gl(ASKED, at); wanting = n; return n; }
static u64 readrun(u32 next, u32 r) {
  const u64 n = run[r].to - run[r].from;
  NEED(n && n <= PIECE);
  turn = r;
  return read(next, run[r].from, n);
}
// A file for less than two runs of CUT: up to 4 runs and one more for each 2^18 bytes (a process costs about as much as 2^17 bytes of text). Each takes half of the declarations left, so the last ones stand alone. One run if the text has a fault: then its line is read before any record is checked.
static void runto(u64 to) { NEED(nruns < RUNS); run[nruns].to = to; run[++nruns].from = to; }
// Whether the line at i + 1 is a theorem whose proof is an application, the line behind `before`: most theorems that take long are.
inline int applied(u64 i, u64 before) { return tx[i + 3] == 't' && tx[before + 3] == 'a' && tx[before + 4] == 'p'; }
static void fewcuts(void) {
  together = 1;
  const u64 most = marred || gl[FLAWED] ? 0 : size < LEAST ? 1 : 4 + (size >> 18), head = newline(0, size);
  u64 left = 0, heavy = 0, before = 0;
  if (most > 1) for (u64 i = head; i < size; before = i, i = newline(i + 1, size)) if (isdecl(tx + i + 1)) { left++; heavy += applied(i, before); }
  const u64 tail = most > 1 && most < 32 ? 1ull << (most - 2) : left;
  u64 n = left - left / 2 > tail ? left - tail : left / 2, spare = most - 1;
  for (u64 k = n == left / 2 ? left : 2 * tail; k > 1 && spare; k /= 2) spare--;
  // Of the last 8 such theorems, two in one run are parted while more runs are allowed.
  if (spare > 8) spare = 8;
  u64 end = 0;
  int one = 0;
  before = 0;
  for (u64 i = head; left > 1 && i < size;) {
    const u64 j = newline(i + 1, size);
    if (j < size && isdecl(tx + i + 1)) {
      if (applied(i, before)) { if (one && heavy <= spare) runto(end); heavy--; one = 1; }
      end = j + 1;
      left--;
      if (n > 1) n--;
      else if (left) { runto(end); one = 0; n = left / 2; }
    }
    before = i; i = j;
  }
  if (run[nruns].from < size) runto(size);
}
static u64 cutat, cutstep;
static u64 looking(u64 n) {
  const u64 rest = size - cutat - cutstep, most = rest < LOOK ? rest : LOOK;
  return read(CUTS, cutat + cutstep, n < most ? n : most);
}
static u64 nextcut(void) {
  NEED(nruns < RUNS);
  run[nruns].from = cutat;
  if (cutat + cutstep + cutstep / 2 < size) return looking(1 << 20);
  run[nruns++].to = size;
  return 0;
}
// Number of bytes to read next, 0 if all runs are cut.
static u64 cuts(u64 n) {
  u64 found = 0, line = 0;
  for (u64 i = newline(0, n); i + 8 < n; i = newline(i + 1, n)) {
    if (!line) line = i + 1;
    if (!isdecl(tx + i + 1)) continue;
    const u64 j = newline(i + 1, n);
    if (j < n) found = j + 1;
    break;
  }
  if (!found && n < LOOK && n < size - cutat - cutstep) return looking(n * 8);
  if (!found) found = line;
  NEED(found);
  cutat += cutstep + found;
  run[nruns++].to = cutat;
  return cutat == size ? 0 : nextcut();
}
// The first line end behind each 2^20 bytes of the file: there a worker may end a part of the run.
static void parts(u64 from, u64 to) {
  for (u64 k = from >> 20; (k + 1) << 20 < to; k++) put_wm(64 + k, from + newline(((k + 1) << 20) - from, to - from) + 1 - (k << 20));
}
static void begin(u64 n) {
  have = ntri = ncon = ndec = nrul = firsts = 0;
  firsttext = NONE;
  base = tx;
  end = tx + n;
}
static P reading(u32 r) {
  const u64 n = run[r].to - run[r].from;
  NEED(tx[n - 1] == '\n');
  parts(run[r].from, run[r].to);
  begin(n);
  if (UNLIKELY(odd)) {
    if (cleanfrom != run[r].from || cleanto != run[r].to) {
      formed(tx, tx, end);
      if (renumbers) { cleanat = form; NEED(renumber(clean, clean + cleanat, 0)); }
      cleanfrom = run[r].from; cleanto = run[r].to;
    }
    base = clean + cleanat; end = clean + form;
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
inline u32 reversed(u32 x) {
  if (!x) return 0;
  x = (x >> 1 & 0x55555555) | (x & 0x55555555) << 1;
  x = (x >> 2 & 0x33333333) | (x & 0x33333333) << 2;
  x = (x >> 4 & 0x0f0f0f0f) | (x & 0x0f0f0f0f) << 4;
  u32 h = x >> 8 & 0x00ff00ff;
  x = h | (x & 0x00ff00ff) << 8;
  return x >> 16 | x << 16;
}
// Every leaf goes into the table, but only one that a kept term or a later run reaches is a use of its name.
// Marks go from a node to its parts, the last node first; a marked node goes to `nd`, which so has the last node first.
static void sweep(void) {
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
inline u32 constend(u32 i) { return i + 1 < ndec ? decls[i + 1][1] : ncon; }
// Whether a declaration of the run stands before one that it needs. A node belongs to the next declaration, or to a later one.
static int mixed(void) {
  u32 quotient = NONE, seen = 0;
  int found = 0;
  for (u32 i = 0, c = 0; i < ndec && !found; i++) {
    if (i) while (seen < sequence[i - 1]) { const u32 v = walk[seen++]; setuse(v, uses(v) | EARLY); }
    for (const u32 to = constend(i); c < to; c++) {
      const u32 a = consts[c][0];
      NEED(a < NAMES);
      if (uses(a) & EARLY || (firsttext < i && textname(a))) found = 1;
      if (decls[i][0] == QUOT) { if (quotient != NONE && quotient + 1 != i) found = 1; quotient = i; }
    }
  }
  while (seen) { const u32 v = walk[--seen]; setuse(v, uses(v) & ~EARLY); }
  return found;
}
// What declarations and nodes need, for a walk that is done with each of them after all that it needs. A declaration has the number NODES + i.
enum { SKIP = NONE - 1 };
static u32 nlit;  // the declarations of `texts` stand at the start of `merged`; none do if that makes a circle
static u32 quots[4];  // the quotient by its kinds, plus one: whoever needs one of them needs all
inline u32 inrun(u32 id) { return id >= first ? id - first : SKIP; }
inline u32 declares(u32 a) {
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
static u32 walks;
// Fills `walk`, and `sequence` with the declarations in it; 0 if the declarations of `texts` make a circle.
static int ordered(int again) {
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
      else if (nlit && u != SKIP && own[u] == 1 && circle(n, u)) return 0;
    }
  }
  return 1;
}
// If the rows are there, they give the order.
static void arrange(void) {
  const int again = run[reads].mixed;
  nlit = 0;
  for (u32 k = 0; k < 4; k++) quots[k] = 0;
  if (!again) for (u32 i = 0, c = 0; i < ndec; i++) for (const u32 to = constend(i); c < to; c++) {
    put_n1(consts[c][0], i + 1);
    if (decls[i][0] == QUOT) quots[decls[i][5] & 3] = i + 1;
    if (nlit < 64 && textname(consts[c][0])) merged[nlit++] = NODES + i;
  }
  while (!ordered(again)) nlit = 0;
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
      r[13] = uses(r[0]) & RUNOF;
      setuse(r[0], OLD | (reads + 1));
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
static void clearshared(void) {
  for (; topname; topname--) if (uses(topname - 1)) put_mk(USES(topname - 1), 0);
  for (u32 s = 0; s <= slotmask; s++) if (mk[SLOT_(s)]) put_mk(SLOT_(s), 0);
}
// Takes back what the runs, `nodes`, `rows` and `sort` wrote for a file with so many nodes and names at most.
static void undo(u32 nodes, u32 names) {
  WIPE(rb, nodes / 32 + 1); WIPE(gc, 16ull * allc); WIPE(gd, 8ull * alld + 8); WIPE(gr, 4ull * allr); WIPE(nm, 4ull * keptnames + 4);
  for (u32 i = 0; i <= names / 32; i++) if (rb[(NAME >> 5) + i]) put_rb((NAME >> 5) + i, 0);
  WIPE(mk, kept); WIPE(rc, nodes / 32 + 2); WIPE(xb, keptnames + 1ull); WIPE(n1, keptnames + 1ull);
  for (u32 i = 0; i <= names / 32 + 1; i++) if (rc[(NAME >> 5) + i]) put_rc((NAME >> 5) + i, 0);
  clearshared();
  for (u32 i = 0; i <= NODES / 64; i++) live[i] = leaves[i] = 0;
  nlets = nprojs = allc = alld = allr = kept = keptnames = chars = longs = crossed = ahead = deepest = trailing = 0;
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
}
// Helper processes parse the plain nodes of the runs and leave them in a file in memory, run r at r % RING times 2^28 bytes: first the cells of `slot`,
// then those of `raw`, then the text of the other lines. In `raw`: the nodes, `leaves`, the places in `wm`, the number of nodes before each other line, the parts from earlier runs.
// The first process does the last run and takes the others from there. READY is 2 r + 1 when run r stands there, and 2 r when it is taken, so that the slot is free. The first process writes only where a helper has written, since a limit on the size of files kills the writer. While helpers work it cannot read the input.
// A run that cannot be left so stands there as it is, without `raw`: WORDS is 0. So a helper leaves every run that it was given.
enum { HELPERS = 3, SLOT = 9, RING = 16, TRIES = 1 << 22, WAITS = 1 << 29 };
enum { HELP = 1, FROMFILE, TOFILE, TEXTFROM, TEXTTO };  // what a call asks for, above bit 32 of its answer
enum { READY, FIRSTNODE, NODECOUNT, WORDS, MEGABYTES, OTHERS, PARTS, BYTESOF, ATWORK };
static u64 slot[SLOT], room[1], count[1];  // `count`: how many helpers there are, in the slot of the first run taken
static u32 asked, helped, tries, waits, spare;  // whether helpers were asked for; whether they work; how often a run or a free slot was looked for, now and in all; the next free cell of `raw`
static u64 transfer(u32 next, u64 kind, u64 cell, u64 at, u64 n) {
  phase = next; put_gl(ASKED, ((u64)(turn % RING) << 28) + at); put_gl(CELL, cell);
  wanting = n;
  return kind << 32 | n;
}
static u64 counted(void) { return transfer(COUNTREAD, FROMFILE, (u64)count, ((u64)((nruns - 2) % RING) << 28) - ((u64)(turn % RING) << 28) + 8 * ATWORK, 8); }
static u64 readnext(u32 r) {
  turn = r;
  return helped ? transfer(SLOTREAD, FROMFILE, (u64)slot, 0, 8 * SLOT) : readrun(ONERUN, r);
}
inline void across(u32 id) {
  if (before_(id) >= first) return;
  const u32 x = (u32)rb[id >> 5];
  if (x >> (id & 31) & 1) return;
  put_rb(id >> 5, x | 1u << (id & 31));
  walk[firsts++] = id;
}
inline void plainpair(u64 kind, u32 a, u32 b) { across(a); across(b); raw[have++] = kind << 62 | (u64)a << 31 | b; }
static u64 findroom(void) {
  if (turn + RING < nruns - 1) return transfer(ROOMREAD, FROMFILE, (u64)room, 0, 8);
  return transfer(RAWWRITTEN, TOFILE, (u64)raw, 8 * SLOT, 8ull * spare);
}
static u64 whole(void) {
  slot[NODECOUNT] = spare = 1;
  slot[WORDS] = slot[MEGABYTES] = slot[OTHERS] = slot[PARTS] = 0;
  slot[BYTESOF] = run[turn].to - run[turn].from;
  tries = 0;
  return findroom();
}
static u64 extract(void) {
  P p = reading(turn);
  const P e = end;
  first = firstnode(p, e, NONE);
  if (first >= PARAM - 2 * NODES) return whole();
  low = first & ~63u;
  u32 width = 0, until = 0, others = 0, bytes = 0;
  while (p < e) {
    if (UNLIKELY(first + have >= until)) for (until = 10, width = 1; first + have >= until && width < 10; width++) until = width < 9 ? until * 10 : NONE;
    if (LIKELY(p[2] == 'a' && p[3] == 'p')) {
      const u32 a = (u32)NUM(LEN("{\"app\":{\"arg\":")), f = (u32)NUM(LEN(",\"fn\":"));
      plainpair(APP, f, a);
      p += LEN("},\"ie\":}\n") + width;
      continue;
    }
    if (p[2] == 'f') {
      u32 a, b;
      p = binder(p + LEN("{\"forallE\":{\"binderInfo\":\""), &a, &b);
      plainpair(PI, a, b);
      p += LEN("},\"ie\":}\n") + width;
      continue;
    }
    if (p[2] == 'b' && p[3] == 'v') {
      const u64 i = NUM(LEN("{\"bvar\":"));
      leaf(BVAR, i >> 31 ? 0x7fffffff : i, 0);
      p = lineend(p) + 1;
      continue;
    }
    if (p[2] == 'i' && p[3] == 'e') {
      const P q = p + LEN("{\"ie\":") + width;
      if (q[2] == 'l' && q[3] == 'a') {
        u32 a, b;
        p = binder(q + LEN(",\"lam\":{\"binderInfo\":\""), &a, &b);
        plainpair(LAM, a, b);
        p += 3;
        continue;
      }
    }
    merged[others++] = have;
    if (!isdecl(p) && (p[2] != 'i' || p[3] == 'e')) have++;
    do clean[bytes++] = *p; while (*p++ != '\n');
  }
  const u64 k = run[turn].from >> 20;
  slot[FIRSTNODE] = first; slot[NODECOUNT] = have; slot[WORDS] = ((first - low + have) >> 6) + 1; slot[MEGABYTES] = (run[turn].to >> 20) - k;
  slot[OTHERS] = others; slot[PARTS] = firsts; slot[BYTESOF] = bytes;
  if (p != e || have + slot[WORDS] + slot[MEGABYTES] + others + firsts >= NODES) {
    for (u32 i = 0; i < slot[WORDS] && i <= NODES / 64; i++) leaves[i] = 0;
    return whole();
  }
  spare = have;
  for (u32 i = 0; i < slot[WORDS]; i++) { raw[spare++] = leaves[i]; leaves[i] = 0; }
  for (u32 i = 0; i < slot[MEGABYTES]; i++) raw[spare++] = wm[64 + k + i];
  for (u32 i = 0; i < others; i++) raw[spare++] = merged[i];
  for (u32 i = 0; i < firsts; i++) raw[spare++] = walk[i];
  tries = 0;
  return findroom();
}
// The nodes of the run are in `raw`; the other lines are read here.
static void otherlines(u32 r) {
  begin(slot[BYTESOF]);
  first = (u32)slot[FIRSTNODE]; low = first & ~63u;
  spare = (u32)slot[NODECOUNT];
  for (u32 i = 0; i < slot[WORDS]; i++) leaves[i] = raw[spare++];
  for (u32 i = 0; i < slot[MEGABYTES]; i++) { const u64 v = raw[spare++]; if (v) put_wm(64 + (run[r].from >> 20) + i, v); }
  const u32 at = spare, n = (u32)slot[OTHERS];
  for (u32 i = 0; i < slot[PARTS]; i++) earlier(raw[at + n + i]);
  P p = tx;
  for (u32 i = 0; i < n; i++) {
    have = (u32)raw[at + i];
    if (p[2] == 'c') p = constline(p, 1);
    else if (p[2] == 'i' && p[3] == 'e') p = exprline(past(p + LEN("{\"ie\":")));
    else if (p[2] == 'b') { leaf(BYTES, (u64)(p + LEN("{\"byteArrayVal\":\"") - base), 0); if (ndec < firsttext) firsttext = ndec; p = lineend(p) + 1; }
    else if (p[2] == 'i' && p[3] == 'n' && p[4] == '"') p = nameline(p);
    else if (p[2] == 'i' && p[3] == 'l') p = levelline(p);
    else if (isdecl(p)) p = declline(p, 1);
    else stop();
  }
  NEED(p == end);
  have = (u32)slot[NODECOUNT];
}
static u32 nextname, nextlevel;
static u32 textrun, textdecl, moved;  // the first run with a text, and how many of its declarations stand before the text; whether a run has another order than its lines
static u64 runs(void) {
  words = 1; nlists = 0; slotmask = 1023; apart = size >> 35 ? BEHIND : 0;
  Run *z = &run[nruns];
  z->node = z->name = z->level = NONE;
  first = nextname = nextlevel = textrun = NONE;
  moved = 0;
  return readrun(ONERUN, nruns - 1);
}
static void onerun(u32 r, int taken) {
  Run *z = &run[nruns];
  const u32 after = first;
  reads = r;
  firstName = firstLevel = endName = endLevel = NONE;
  if (taken && slot[WORDS]) otherlines(r);
  else {
    const P p = reading(r), e = end;
    first = firstnode(p, e, after);
    low = first == after ? IDS : first & ~63u;  // without nodes every mark goes to `rb`
    firstlines(p, e);
  }
  if (UNLIKELY(ahead)) aheads();
  NEED(first == after || first + (u64)have <= IDS);
  if (after == NONE && have) z->node = first + have;
  else NEED(first + have == after);
  NEED(nextname == NONE || endName == NONE || endName == nextname);
  NEED(nextlevel == NONE || endLevel == NONE || endLevel == nextlevel);
  if (firstName != NONE) nextname = firstName;
  if (firstLevel != NONE) nextlevel = firstLevel;
  arranged = 0;
  if (UNLIKELY(mixed())) { arrange(); arranged = run[r].mixed = moved = 1; }
  if (firsttext != NONE) { textrun = r; textdecl = firsttext; }
  sweep();
  lift();
  namerows();
  run[r].node = first; run[r].name = firstName; run[r].level = firstLevel; run[r].decl = alld;
  if (z->name == NONE) z->name = endName;
  if (z->level == NONE) z->level = endLevel;
}
static void endruns(void) {
  Run *z = &run[nruns];
  if (z->node == NONE) z->node = 0; else NEED(first == 0);
  NEED((nextname == NONE || nextname == 1) && (nextlevel == NONE || nextlevel == 1));
  if (z->name == NONE) z->name = 1;
  if (z->level == NONE) z->level = 1;
  for (Run *q = z; q-- > run;) {
    if (q->node == NONE) q->node = q[1].node;
    if (q->name == NONE) q->name = q[1].name;
    if (q->level == NONE) q->level = q[1].level;
  }
}

inline u32 range(u32 m) { u32 v = m & (WIDE - 1); if (m & WIDE) return v >> 14; for (u32 k = 1; k < 32; k *= 2) v |= v >> k; return pop(v); }
inline u32 both(u32 a, u32 b) {
  if (LIKELY(!((a | b) & WIDE)) || a == b) return a | b;
  const u32 x = range(a), y = range(b);
  return ((a | b) & (PARAM | 0x3fff)) | WIDE | (x > y ? x : y) << 14;
}
inline u32 under(u32 a) {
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
static void nodes(void) {
  const u32 ids = run[nruns].node, n = kept, nl = run[nruns].level;
  clearshared();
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
inline u32 cellrank(u32 kind, u32 v) { return kind & UNKEPT ? v | PARAM : rank(v); }
inline u32 constcell(u32 k, u32 a, u32 kind, u32 v) { (void)a; return !k || (k == 3 && kind == 3) ? ranked(v) : k == 6 ? cellrank(kind, v) : k == 1 ? v & ~UNKEPT : k == 4 && kind == 4 ? allr - v : v; }
inline u32 declcell(u32 k, u32 kind, u32 b, u32 v) { (void)b; return !k ? v & ~UNKEPT : k == 1 ? allc - v : k == 6 ? alld - v : k == 7 ? 2 * (alld - v) : k == 5 && (kind & ~UNKEPT) == DEF ? cellrank(kind, v) : v; }
inline u32 rulecell(u32 k, u32 a, u32 b, u32 v) { (void)a; (void)b; return k == 2 ? rank(v) : k ? v : ranked(v); }
inline u32 namecell1(u32 k, u32 a, u32 b, u32 v) { (void)a; (void)b; return k == 1 ? ranked(v) : v; }
static void rows(void) {
  TURN(gc, allc, 16, 14, constcell)
  TURN(gd, alld, 8, 8, declcell)
  TURN(gr, allr, 4, 3, rulecell)
  TURN(nm, keptnames + 1, 4, 4, namecell1)
  put_gd(8ull * alld + 1, allc);
  put_gl(145, allc); put_gl(146, alld);
}

inline u64 namecell(u32 a, u32 k) { return nm[4ull * a + k]; }
inline int sign(u64 a, u64 b) { return a < b ? -1 : a > b; }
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
  for (u32 k = 1; k < n; k *= 2) {
    for (u32 lo = 0; lo < n; lo += 2 * k) {
      const u32 mid = lo + k < n ? lo + k : n, hi = mid + k < n ? mid + k : n;
      u32 i = lo, j = mid;
      for (u32 o = lo; o < hi; o++) {
        const int c = i == mid ? -1 : j == hi ? 1 : order((u32)n2[at + j], (u32)n2[at + i]);
        alike |= !c;
        put_n3(o, n2[at + (c < 0 ? j++ : i++)]);
      }
    }
    for (u32 o = 0; o < n; o++) { put_n2(at + o, n3[o]); put_n3(o, 0); }
  }
}
static void sort(u32 n, u32 c) {
  for (u32 i = 0; i < n + 2; i++) if (heads[i]) sethead(i, 0);
  for (u32 i = 1; i <= n; i++) { NEED(namecell(i, 1) < i); const u64 q = namecell(i, 1) + 1; sethead(q, heads[q] + 1); }
  for (u32 i = 0; i <= n; i++) sethead(i + 1ull, heads[i + 1] + heads[i]);
  for (u32 i = 1; i <= n; i++) { const u64 q = namecell(i, 1), k = heads[q]; sethead(q, k + 1); put_n2(k, i); }
  for (u32 i = 0, s = 0; i <= n; i++) { if (heads[i] - s > 1) sorted(s, heads[i] - s); s = heads[i]; }
  for (u32 i = 0; i < n; i++) put_n1((u32)n2[i], i);
  for (u32 j = 0; j < c; j++) put_n3((u32)gc[16ull * j], j);
}
// Finds for each name with a row the first line that has it.
static void findtwins(u32 n, u32 ids) {
  const u32 *const same_ = n1 + BEHIND, *const line = n2 + BEHIND;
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
inline u32 ownid(u32 k) { return (u32)gl[200 + k]; }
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
inline int aslean(u32 j, u32 from) { return j < from && gd[8ull * gc[16ull * j + 13] + 7] & 1; }
static void places(u32 j, u32 o) {
  for (u32 k = 0; o && k < dw[o]; k++) { const u32 t = constof((u32)dw[o + 1 + k]); if (t != NONE) { put_gc(16ull * t + 14, j); put_gc(16ull * t + 15, k); } }
}
static u32 soilrun;  // the first run that names a constant outside, plus one; 0 if none does
inline void soil(u32 w, u32 use) { put_co(w, 1); if (use && (!soilrun || use < soilrun)) soilrun = use; }
inline u32 placeof(u32 v, u32 from) { const u32 x = v & ~PARAM; return !(v & PARAM) ? v : rb[x >> 5] >> (x & 31) & 1 ? rank(x) : WIDE + x - from; }
static int records(u32 d) {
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
inline u32 item(u32 o, u32 i) { return (u32)dw[o + i]; }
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
inline u32 left(u32 t) { return (u32)(nd[t] >> 31) & 0x7fffffff; }
inline u32 right(u32 t) { return (u32)nd[t] & 0x7fffffff; }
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
static u32 looked;
// Whether t names a type of `all`; 2 if the walk is too long.
static u32 reaching(u32 t, u32 all) {
  const u64 x = nd[t];
  const u32 kind = (u32)(x >> 58), i = (u32)(x >> 27) & 0x7fffffff;
  if (++looked > 1000) return 2;
  if (kind < BVAR) { const u32 r = reaching(left(t), all); return r ? r : reaching(right(t), all); }
  if (kind == LET) { u32 r = 0; for (u32 k = 0; !r && k < 3; k++) r = reaching((u32)lt[3ull * i + k], all); return r; }
  return kind == PROJ ? reaching((u32)jt[3ull * i + 2], all) : kind == CONST && among(i, all);
}
// Whether the flag `isRec` of the block of j says that a field names one of its types.
static int saysrec(u32 j) {
  u32 r = 0;
  looked = 0;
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
static void faults(void) {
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
// The mark of a term: whether it names a constant outside, whether it names one that is not declared yet (OPEN), whether a walk
// has met such a one (MET). A run's node i has the number PARAM + i here, a kept term its own.
enum { OPEN = 2, MET = 4 };
inline u32 numbered(u32 id) { return id >= first ? PARAM | (id - first) : rank(id); }
// In `tainted` the two bits stand higher, since `meetterm` uses those between.
inline u32 marked(u32 v) {
  const u32 i = v & ~PARAM;
  return v & PARAM ? own[i] : (tainted[v] & 1) | (tainted[v] >> 5 & (OPEN | MET));
}
static void keepmark(u32 t, u32 o) {
  const u8 low3 = (u8)((o & 1) | (o & (OPEN | MET)) << 5);
  if (tainted[t] != low3) settaint(t, low3);
}
static void setmark(u32 v, u32 o) {
  if (!(v & PARAM)) { keepmark(v, o); return; }
  const u32 i = v & ~PARAM, id = first + i;
  const int marks = own[i] || o;  // else the kept mark is 0 too, and reading it would take a page
  own[i] = (u8)o;
  if (marks && rb[id >> 5] >> (id & 31) & 1) keepmark(rank(id), o);
}
inline u32 soiled(u32 id) { return marked(numbered(id)); }
static u32 met(u32 j) {
  if (j == NONE) return 0;
  const u32 o = co[j + 1] != 0;
  return j >= gd[8ull * seen + 1] ? o | OPEN : o;
}
static u32 naming(u32 a) { return isnamed(a) ? met(constof(ranked(a))) : 0; }
static u32 childof(u32 q, const char *s) {
  u32 n = 0, found = NONE;
  while (s[n]) n++;
  if (q <= lastname) for (u32 i = q ? heads[q - 1] : 0; i < heads[q]; i++) {
    const u32 a = (u32)n2[i];
    if (namecell(a, 0) == 1 && namecell(a, 3) == n && same(nb + namecell(a, 2), s, n)) found = a;
  }
  return found;
}
// What the texts rest on.
static u32 restson[12];
static void findrests(void) {
  const u32 list = childof(0, "List"), byte = childof(0, "UInt8"), character = childof(0, "Char");
  restson[0] = ownid(OWN_Nat); restson[1] = ownid(OWN_Nat_zero); restson[2] = ownid(OWN_Nat_succ);
  restson[3] = childof(list, "nil"); restson[4] = childof(list, "cons");
  restson[5] = childof(childof(0, "String"), "ofList"); restson[6] = character; restson[7] = childof(character, "ofNat");
  restson[8] = childof(childof(0, "Array"), "mk"); restson[9] = childof(childof(0, "ByteArray"), "mk"); restson[10] = byte; restson[11] = childof(byte, "ofNat");
}
// What v itself names, without its parts.
static u32 namedby(u32 v) {
  const u64 x = v & PARAM ? raw[v & ~PARAM] : nd[v];
  const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
  if (kind == CONST) return v & PARAM ? naming(a) : met(constof(a));
  if (kind == PROJ) return v & PARAM ? naming(tri[a].a) : met(constof((u32)jt[3ull * a]));
  return 0;
}
// Part k of v, or NONE.
static u32 partof(u32 v, u32 k) {
  const u32 i = v & ~PARAM;
  const u64 x = v & PARAM ? raw[i] : nd[v];
  const u32 kind = (u32)(x >> 58), a = (u32)(x >> 27) & 0x7fffffff;
  if (k >= (kind < BVAR ? 2 : kind == LET ? 3 : kind == PROJ)) return NONE;
  if (v & PARAM) return numbered(kind < BVAR ? k ? part2(i) : part1(i) : kind == PROJ || k == 2 ? tri[a].c : k ? tri[a].b : tri[a].a);
  return kind < BVAR ? k ? right(v) : left(v) : kind == PROJ ? (u32)jt[3ull * a + 2] : (u32)lt[3ull * a + k];
}
static void taint(u32 i) {
  const u64 x = raw[i];
  const u32 kind = (u32)(x >> 58);
  u32 o = 0;
  if (LIKELY(kind < BVAR)) o = soiled(part1(i)) | soiled(part2(i));
  else if (kind > SORT) {
    o = namedby(PARAM | i);
    for (u32 k = 0, c = partof(PARAM | i, 0); c != NONE; c = partof(PARAM | i, ++k)) o |= marked(c);
  }
  setmark(PARAM | i, o);
}
static u32 nmet;  // the terms with MET, in `merged`
// The mark of a term for the next declaration: each open term below it is settled once. Those that name the declaration itself, or a later one, stay open.
static u32 settled(u32 id) {
  u32 n = 1;
  for (trail[0] = numbered(id); n;) {
    const u32 v = (u32)trail[n - 1];
    if (!(marked(v) & OPEN)) { n--; continue; }
    u32 o = namedby(v), c = NONE;
    for (u32 k = 0; (c = partof(v, k)) != NONE && !(marked(c) & OPEN); k++) o |= marked(c);
    if (c != NONE) { NEED(n < NODES); trail[n++] = c; continue; }
    if (o & OPEN) o ^= OPEN | MET;
    if (o & MET) { o |= MET; NEED(nmet < SORTED); merged[nmet++] = v; }
    setmark(v, o);
    n--;
  }
  return soiled(id);
}
static void taintdecl(u32 i) {
  const u32 *d = decls[i], end = constend(i);
  nmet = 0;
  u32 o = d[0] >= OPAQUE ? settled(d[5]) : 0;
  for (u32 j = d[1]; j < end; j++) {
    o |= settled(consts[j][6]);
    if (consts[j][1] == 4) for (u32 k = 0; k < consts[j][7]; k++) o |= settled(rules[consts[j][4] + k][2]);
  }
  while (nmet) { const u32 v = merged[--nmet]; setmark(v, marked(v) ^ (OPEN | MET)); }
  const u64 b = 8ull * seen++;
  if (o & 1) for (u32 j = (u32)gd[b + 1]; j < gd[b + 9]; j++) put_co(j + 1, 1);
}
static u64 outsides(void) {
  if (!soilrun) return 0;
  if (trailing) soilrun = 1;
  seen = run[soilrun - 1].decl;
  return readrun(OUTSIDE, soilrun - 1);
}
static void outside(u32 r) {
  const P p = reading(r);
  first = run[r].node; low = first & ~63u;
  reads = r;
  arranged = run[r].mixed;
  secondlines(p, end);
  if (!arranged) return;
  arrange();
  for (u32 s = 0; s < walks; s++) if (walk[s] < NODES) taint(walk[s]); else taintdecl(walk[s] - NODES);
  // The walk has only the terms that the run itself needs.
  for (u32 i = 0; i < have; i++) taint(i);
}
"#

end Soulgem.Search
