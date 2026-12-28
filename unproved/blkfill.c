// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// Fills the cells of a block (layout: Soulgem/Checker/Blocks/BlkCells.lean). `base`: parameters, then a variable per type.
#include "blk.h"
#define B (Z.cell + Z.cellAt)
extern u64 W_bclear(void), W_benv(u64, u64, u64, u64, u64, u64), W_bcmp(u64, u64, u64, u64, u64, u64, u64);
#define BFAIL(m, t) do { if (!Z.bfail) { Z.bfail = m; Z.bfailAt = t; } } while (0)
// A term made for this block stands in the stage until the store has it, under the number that it will get.
AI u64 ND(u32 t) { return t >= Z.base ? Z.word[t - Z.base] : nd[t]; }
AI u32 MK(u32 t) { return t >= Z.base ? Z.mask[t - Z.base] : (u32)mk[t]; }
AI u64 RL(u32 l) { return l >= Z.lbase ? Z.level[l - Z.lbase] : rl[l]; }
#define GC(r, k) ((u32)gc[(u32)(16 * (r) + (k))])
// A count of the file that no list of the text backs: at most so many, so that 16 cells for each always fit behind a refusal of `room`.
enum { MAXCOUNT = 1 << 16 };
// The stored recursor is not the one of the block; the check goes as far as its recursors and refuses there.
static const char Differs[] = "recursor";
static u32 counted(u32 n) { if (n <= MAXCOUNT) return n; BFAIL("count", n); return 0; }
#define COUNT(r, k) counted(GC(r, k))
#undef TYPEOF
#define TYPEOF(j) (GC(j, 6) >> 31 ? (u32)ct[(j) + 1] : GC(j, 6))
#define STATED(a) TYPEOF(ci[a] - 1)
enum { WIDE = 1 << 30 };
enum { E_LET = 3, E_PROJ, E_BVAR, E_SORT, E_CONST, E_SUCC, E_PARAM, E_MAX, E_IMAX, WIDEBIT = 1 << 30 };
#define PARAMBIT 0x80000000u
static void staged(u32 kind, u32 a, u32 b, u32 c) {
  if (Z.nstage == MAXNEW) { BFAIL("new terms", a); return; }
  Z.stage[Z.nstage++] = (Stage){kind, a, b, c};
}
static u32 newterm(u64 word, u32 m) {
  if (Z.nnew == MAXNEW) { BFAIL("new terms", 0); return Z.base; }
  Z.word[Z.nnew] = word; Z.mask[Z.nnew] = m;
  return Z.base + Z.nnew++;
}
AI u32 width(u32 m) { if (m & WIDEBIT) return m >> 14 & 0xffff; m &= WIDEBIT - 1; return m ? 32 - (u32)__builtin_clz(m) : 0; }
static u32 both(u32 a, u32 b) {
  if (!((a | b) & WIDEBIT) || a == b) return a | b;
  const u32 x = width(a), y = width(b);
  return ((a | b) & (PARAMBIT | 0x3fff)) | WIDEBIT | (x > y ? x : y) << 14;
}
static u32 under(u32 a) {
  if (!(a & WIDEBIT)) return (a & PARAMBIT) | (a & (WIDEBIT - 1)) >> 1;
  const u32 r = width(a);
  if (r < 2) return a & PARAMBIT;
  return (a & PARAMBIT) | (((a & 0x3fff) >> 1 | 1 << 13) & (r < 15 ? (1u << (r - 1)) - 1 : 0x3fff)) | WIDEBIT | (r - 1) << 14;
}
static u32 newpair(u32 kind, u32 a, u32 b) { staged(kind, a, b, 0); return newterm((u64)kind << 62 | (u64)a << 31 | b, both(MK(a), kind == K_APP ? MK(b) : under(MK(b)))); }
static u32 newleaf(u32 kind, u32 a, u32 b) {
  u32 m = 0;
  if (kind == K_BVAR) m = a < 30 ? 1u << a : WIDEBIT | (a + 1) << 14;
  else m = PARAMBIT;
  staged(kind == K_BVAR ? E_BVAR : kind == K_SORT ? E_SORT : E_CONST, a, kind == K_CONST ? b : 0, 0);
  return newterm(3ull << 62 | (u64)(kind - 3) << 58 | (u64)a << 27 | b, m);
}
static u32 newtriple(u32 kind, u32 a, u32 b, u32 c) {
  staged(kind == K_LET ? E_LET : E_PROJ, a, b, c);
  const u32 t = newterm(3ull << 62 | (u64)(kind - 3) << 58, kind == K_LET ? both(both(MK(a), MK(b)), under(MK(c))) : MK(c));
  Z.three[t - Z.base][0] = a; Z.three[t - Z.base][1] = b; Z.three[t - Z.base][2] = c;
  return t;
}
static u32 newlevel(u32 kind, u32 a, u32 b) {
  staged((const u8[]){E_SUCC, E_PARAM, E_MAX, E_IMAX}[kind], a, b, 0);
  if (Z.nlevel == MAXNEW) { BFAIL("new levels", a); return 0; }
  Z.level[Z.nlevel] = (u64)kind << 62 | (u64)a << 31 | b;
  return Z.lbase + Z.nlevel++;
}
static u32 room(u32 n) {
  if (Z.cellAt + Z.bsn + n > BSCELLS) { BFAIL("cells", n); return BSCELLS - Z.cellAt; }
  const u32 at = Z.bsn;
  Z.bsn += n;
  for (u32 i = 0; i < n; i++) B[at + i] = 0;
  return at;
}
static u32 tabslot(u64 a, u64 b) {
  Tab *T = Z.tab[Z.tabHalf];
  const u32 mask = (1u << Z.tabBits) - 1;
  u32 s = (u32)(((a * K1 ^ b) * K1) >> 40) & mask;
  while (T[s].stamp == Z.tabStamp && (T[s].a != a || T[s].b != b)) s = (s + 1) & mask;
  return s;
}
static u32 tabget(u64 a, u64 b) { const Tab *t = &Z.tab[Z.tabHalf][tabslot(a, b)]; return t->stamp == Z.tabStamp ? t->v : NONE; }
static void tabput(u64 a, u64 b, u32 v) {
  if (Z.tabUsed * 2 >= 1u << Z.tabBits) {
    if (Z.tabBits == TABBITS) { BFAIL("table", Z.tabUsed); return; }
    Tab *old = Z.tab[Z.tabHalf];
    const u32 n = 1u << Z.tabBits, was = Z.tabStamp;
    Z.tabHalf ^= 1; Z.tabBits++; Z.tabStamp++;
    for (u32 i = 0; i < n; i++) if (old[i].stamp == was) { const u32 s = tabslot(old[i].a, old[i].b); Z.tab[Z.tabHalf][s] = old[i]; Z.tab[Z.tabHalf][s].stamp = Z.tabStamp; }
  }
  const u32 s = tabslot(a, b);
  if (Z.tab[Z.tabHalf][s].stamp != Z.tabStamp) Z.tabUsed++;
  Z.tab[Z.tabHalf][s] = (Tab){a, b, v, Z.tabStamp};
}
enum { M_NODE = 1, M_XF, M_ROW, M_LIST, M_LEVEL, M_TRIPLE, M_FOUND, M_VISIT, M_NOTE, M_MEMBER, M_NEED, M_OCCURS, M_FRAME, M_PLEV, M_SCAN };
#define KEY(kind, x) ((u64)(kind) << 60 | (x))

static u32 pairnode(u32 k, u32 a, u32 b) {
  const u64 w = (u64)k << 62 | (u64)a << 31 | b;
  u32 r = tabget(w, KEY(M_NODE, 0));
  if (r != NONE) return r;
  r = newpair(k, a, b);
  tabput(w, KEY(M_NODE, 0), r);
  return r;
}
static u32 leafnode(u32 k, u32 a, u32 b) {
  const u64 w = 3ull << 62 | (u64)(k - 3) << 58 | (u64)a << 27 | b;
  u32 r = tabget(w, KEY(M_NODE, 0));
  if (r != NONE) return r;
  r = newleaf(k, a, b);
  tabput(w, KEY(M_NODE, 0), r);
  return r;
}
AI u32 bvar(u32 i) { return leafnode(K_BVAR, i, 0); }
AI u32 lb_(u64 n) { return (u32)n & 0x7ffffff; }
AI Triple staged3(u32 t) { const u32 *p = Z.three[t - Z.base]; return (Triple){p[0], p[1], p[2]}; }
AI Triple letof(u32 t) { if (t >= Z.base) return staged3(t); const cell32 *p = (t & WINTAG ? wt : lt) + 3ull * la_(ND(t)); return (Triple){p[0], p[1], p[2]}; }
AI Triple projof(u32 t) { if (t >= Z.base) return staged3(t); const cell32 *p = (t & WINTAG ? jw : jt) + 3ull * la_(ND(t)); return (Triple){p[0], p[1], p[2]}; }
static u32 range(u32 t) { const u32 m = MK(t), v = m & (WIDE - 1); return m & WIDE ? v >> 14 : v ? 32 - (u32)__builtin_clz(v) : 0; }
static u32 headof(u32 t) { u32 c = 0; while (kindof(ND(t)) == K_APP) { t = na_(ND(t)); c++; } Z.argc = c; return t; }
static u32 strip(u32 t, u32 n) { while (n-- && kindof(ND(t)) == K_APP) t = na_(ND(t)); return t; }
// Walks that take a shared term as a tree, and reductions, have one budget for each block.
// Asked after a refusal: whether the stored recursor differs from Lean's in a way that no equality of the rules can mend.
static int seeking, clashing, blur;
enum { ASKED = WALKS >> 1 };  // steps for a comparison, about 4 us each; less than twice as many for all of a process
static void charge(u32 n) { Z.walk -= n < Z.walk ? n : Z.walk; }
static int spent(u32 t) { if (!Z.walk) BFAIL("steps of a walk", t); else Z.walk--; return Z.bfail != 0; }
static int lifted(u32 x, u32 t, u32 d, u32 s) {
  if (spent(t)) return 0;
  if (x == t && (!s || range(x) <= d)) return 1;
  const u64 a = ND(x), b = ND(t);
  const u32 k = kindof(a);
  if (k != kindof(b)) return 0;
  switch (k) {
    case K_APP: return lifted(na_(a), na_(b), d, s) && lifted(nb_(a), nb_(b), d, s);
    case K_LAM: case K_PI: return lifted(na_(a), na_(b), d, s) && lifted(nb_(a), nb_(b), d + 1, s);
    case K_BVAR: return la_(b) == la_(a) + (la_(a) < d ? 0 : s);
    case K_LET: { const Triple p = letof(x), q = letof(t); return lifted(p.a, q.a, d, s) && lifted(p.b, q.b, d, s) && lifted(p.c, q.c, d + 1, s); }
    case K_PROJ: { const Triple p = projof(x), q = projof(t); return p.a == q.a && p.b == q.b && lifted(p.c, q.c, d, s); }
    default: return a == b;
  }
}
static u32 samearguments(u32 t, const u32 *P, u32 np) {
  if (!np) return t;
  const u32 f = na_(ND(t)), a = nb_(ND(t)), g = samearguments(f, P, np - 1), b = lifted(a, P[np - 1], 0, 0) ? P[np - 1] : a;
  return f == g && a == b ? t : pairnode(K_APP, g, b);
}
// Outer variables lie in segments, innermost first; out = NONE: must not occur.
static u32 xf(const Xf *X, u32 t, u32 d);
static u32 xfvar(const Xf *X, u32 i, u32 d) {
  u32 j = i - d;
  for (u32 k = 0; k < X->nseg; k++) {
    if (j < X->seg[k].n) { if (X->seg[k].out == NONE) { BFAIL("variable of a binder that is dropped", i); return 0; } return X->seg[k].out + j + d; }
    j -= X->seg[k].n;
  }
  BFAIL("loose variable", i);
  return 0;
}
static u32 xf(const Xf *X, u32 t, u32 d) {
  const u64 n = ND(t);
  const u32 k = kindof(n);
  if (Z.bfail || (seeking && spent(t))) return t;
  if (k == K_BVAR) { if (la_(n) < d) return t; const u32 j = xfvar(X, la_(n), d); return j == la_(n) ? t : bvar(j); }
  if (k == K_SORT || k > K_PROJ) return t;
  const u64 ka = (u64)t << 32 | d, kb = KEY(M_XF, X->tag);
  u32 r;
  if (k != K_CONST && (r = tabget(ka, kb)) != NONE) return r;
  if ((k == K_APP || k == K_CONST) && X->nt) {
    const u32 h = headof(t), c = Z.argc;
    if (kindof(ND(h)) == K_CONST) for (u32 i = 0; i < X->nt; i++) {
      const Target *q = &X->t[i];
      if (q->name == la_(ND(h)) && q->np == c && lifted(q->x, t, 0, d + X->from)) { r = bvar(q->var + d); if (k != K_CONST) tabput(ka, kb, r); return r; }
    }
  }
  switch (k) {
    case K_CONST: return t;
    case K_APP: { const u32 f = xf(X, na_(n), d), a = xf(X, nb_(n), d); r = f == na_(n) && a == nb_(n) ? t : pairnode(K_APP, f, a); break; }
    case K_LAM: case K_PI: { const u32 f = xf(X, na_(n), d), a = xf(X, nb_(n), d + 1); r = f == na_(n) && a == nb_(n) ? t : pairnode(k, f, a); break; }
    case K_LET: { const Triple l = letof(t); const u32 a = xf(X, l.a, d), b = xf(X, l.b, d), c = xf(X, l.c, d + 1);
      r = a == l.a && b == l.b && c == l.c ? t : newtriple(K_LET, a, b, c); break; }
    default: { const Triple l = projof(t); const u32 c = xf(X, l.c, d); r = c == l.c ? t : newtriple(K_PROJ, l.a, l.b, c); }
  }
  tabput(ka, kb, r);
  return r;
}
static Xf *newxf(u32 nseg, const Target *t, u32 nt, u32 from) {
  Xf *X = &Z.xf[++Z.xftag & 63];
  X->tag = Z.xftag; X->nseg = nseg; X->nt = nt; X->from = from; X->t = t;
  return X;
}
static void segment(Xf *X, u32 i, u32 n, u32 out) { X->seg[i].n = n; X->seg[i].out = out; }
static void target(Target *t, u32 name, u32 np, u32 x, u32 var) { t->name = name; t->np = np; t->x = x; t->var = var; }
static u32 lift(u32 t, u32 s) {
  if (!s || !range(t)) return t;
  Xf *X = newxf(1, 0, 0, 0);
  segment(X, 0, 1u << 20, s);
  return xf(X, t, 0);
}
static u32 lifts(u32 t, u32 s) {
  if (!s || !range(t)) return t;
  const u32 r = tabget((u64)t << 32 | s, KEY(M_TRIPLE, 0));
  if (r != NONE) return r;
  const u32 v = lift(t, s);
  tabput((u64)t << 32 | s, KEY(M_TRIPLE, 0), v);
  return v;
}

// The levels in the body of a definition unfolded for `seeking`: not worked out, and never a difference.
enum { SOMELEVEL = 0x7fffffff, SOMELEVELS = 0x7ffffff };
// t with the n terms at P, the outermost first, for the variables from d on; the variables above move down.
static u32 put(u32 tag, u32 t, u32 d, const u32 *P, u32 np) {
  const u64 n = ND(t);
  const u32 k = kindof(n);
  if (Z.bfail || (range(t) <= d && !(blur && MK(t) >> 31)) || (seeking && spent(t))) return t;
  if (k == K_SORT) return leafnode(K_SORT, SOMELEVEL, 0);
  if (k == K_CONST) return leafnode(K_CONST, la_(n), SOMELEVELS);
  if (k == K_BVAR) return la_(n) < d + np ? lifts(P[np - 1 - (la_(n) - d)], d) : bvar(la_(n) - np);
  const u64 ka = (u64)t << 32 | d, kb = KEY(M_XF, tag);
  u32 r = tabget(ka, kb);
  if (r != NONE) return r;
  if (k <= K_PI) { const u32 a = put(tag, na_(n), d, P, np), b = put(tag, nb_(n), d + (k != K_APP), P, np); r = pairnode(k, a, b); }
  else if (k == K_LET) { const Triple l = letof(t); const u32 a = put(tag, l.a, d, P, np), b = put(tag, l.b, d, P, np); r = newtriple(K_LET, a, b, put(tag, l.c, d + 1, P, np)); }
  else { const Triple l = projof(t); r = newtriple(K_PROJ, l.a, l.b, put(tag, l.c, d, P, np)); }
  tabput(ka, kb, r);
  return r;
}
static u32 blurred(u32 t, const u32 *P, u32 np) { blur = seeking; t = put(++Z.xftag, t, 0, P, np); blur = 0; return t; }
static u32 annotation(u32 g, u32 t) {
  const u32 h = headof(g), n = Z.argc;
  if (kindof(ND(h)) != K_CONST || !n || n > 2) return 0;
  const u32 r = (u32)ci[la_(ND(h))], k = headof(t);
  if (Z.argc == n && kindof(ND(k)) == K_CONST && la_(ND(k)) == la_(ND(h))) return 0;
  if (!r || ck[r] != D_DEF || !cp[r]) return 0;
  u32 v = (u32)cp[r] - 1;
  for (u32 i = 0; i < n; i++) { if (kindof(ND(v)) != K_LAM) return 0; v = nb_(ND(v)); }
  return kindof(ND(v)) == K_BVAR && la_(ND(v)) == n - 1 ? n : 0;
}
static u32 Names, Levels;
static void levelsfrom(u32 J) { Names = GC(B[B[J + 4] + 11], 5); Levels = lb_(ND(B[J])); }
enum { NOTERM = 1u << 31 };  // no term; 0 is the first one of the file
// The constant or sort c at the levels put for the names of the container.
static u32 levelsput(u32 c) {
  const u64 n = ND(c), o = kindof(n) == K_SORT ? OFSORT | la_(n) : lb_(n);
  if (!(MK(c) >> 31)) return c;
  for (u32 p = PUTS; p < PUTS + 4 * GL(NPUTS); p += 4) if (st[p] == o && st[p + 1] == Names && st[p + 2] == Levels) {
    const u32 to = (u32)st[p + 3];
    return kindof(n) == K_SORT ? leafnode(K_SORT, to, 0) : leafnode(K_CONST, la_(n), to);
  }
  BFAIL("levels that the loader did not foresee", c);
  return c;
}
// g at the parameters P and the levels of t; what t lacks, an annotation or a default value (then t is NOTERM), is that of g.
static u32 reput(u32 tag, u32 g, u32 t, u32 d, u32 keep, const u32 *P, u32 np) {
  const int lacks = t == NOTERM;
  const u64 n = ND(g), m = lacks ? n : ND(t);
  const u32 k = kindof(n), was = lacks ? g : t;
  if (Z.bfail) return was;
  if (k == K_BVAR) return la_(n) < d + keep ? g : lifts(P[np - 1 - (la_(n) - d - keep)], d + keep);
  const u32 note = k == K_APP && !lacks ? annotation(g, t) : 0;
  if (note) {
    const u32 h = pairnode(K_APP, levelsput(strip(g, note)), reput(tag, nb_(ND(strip(g, note - 1))), t, d, keep, P, np));
    return note == 1 ? h : pairnode(K_APP, h, reput(tag, nb_(n), NOTERM, d, keep, P, np));
  }
  if (k != kindof(m)) { BFAIL("a container at its parameters", t); return t; }
  if (k == K_SORT || k == K_CONST) return lacks ? levelsput(g) : t;
  if (k > K_PROJ) return was;
  const u64 ka = (u64)g << 32 | (u32)lacks << 31 | d, kb = KEY(M_XF, tag);
  u32 r = tabget(ka, kb);
  if (r != NONE) return r;
#define PART(x) (lacks ? NOTERM : (x))
  if (k <= K_PI) {
    const u32 a = reput(tag, na_(n), PART(na_(m)), d, keep, P, np), b = reput(tag, nb_(n), PART(nb_(m)), d + (k != K_APP), keep, P, np);
    r = a == na_(m) && b == nb_(m) ? was : pairnode(k, a, b);
  } else if (k == K_LET) {
    const Triple l = letof(g), q = letof(was);
    const u32 a = reput(tag, l.a, PART(q.a), d, keep, P, np), b = reput(tag, l.b, PART(q.b), d, keep, P, np);
    r = newtriple(K_LET, a, b, reput(tag, l.c, PART(q.c), d + 1, keep, P, np));
  } else { const Triple l = projof(g); r = newtriple(K_PROJ, l.a, l.b, reput(tag, l.c, PART(projof(was).c), d, keep, P, np)); }
#undef PART
  tabput(ka, kb, r);
  return r;
}
static int plain(u32 t, u32 D, u32 d, u32 r);
static void hintnum(u32 v) { if (Z.nhint == MAXHINT) BFAIL("hints", v); else Z.hint[Z.nhint++] = v; }
static u32 frw(u32 e, u32 i) { return Z.frame[Z.frameAt + e][i]; }
static int ownlevels(u32 c, u32 o) {
  const u32 l = (u32)ND(c) & 0x7ffffff;
  if (dw[l] != dw[o]) return 0;
  for (u32 i = 1; i <= dw[o]; i++) { const u64 n = RL((u32)dw[l + i]); if (!dw[l + i] || n >> 62 != 1 || na_(n) != dw[o + i]) return 0; }
  return 1;
}
static u32 row(u32 g, u32 t, u32 e, u32 d, u32 s, u32 x) {
  if (Z.bfail) return 0;
  const u64 ka = (u64)g << 32 | t, kb = KEY(M_ROW, (u64)e << 32 | (u64)d << 17 | s << 2 | x);
  u32 r = tabget(ka, kb), p = 0, q = 0, w = 0, note = 0;
  if (r != NONE) return r;
  const u64 a = ND(g), b = ND(t);
  const u32 k = kindof(a);
  if (k == K_APP && !x && (note = annotation(g, t))) p = row(nb_(ND(strip(g, note - 1))), t, e, d, s, x);
  else if (!(g == t && range(g) <= d && (!(MK(g) >> 31) || s || frw(e, 6)))) {
    if (k != kindof(b) && k != K_BVAR) { BFAIL(Differs, t); return 0; }
    switch (k) {
      case K_APP: p = row(na_(a), na_(b), e, d, s, x); q = row(nb_(a), nb_(b), e, d, s, x); break;
      case K_LAM: case K_PI: p = row(na_(a), na_(b), e, d, s, x); q = row(nb_(a), nb_(b), e, d + 1, s, x); break;
      case K_BVAR: {
        const u32 i = la_(a);
        if (i < d || s) break;
        const u32 mv = frw(e, 7), j = i - d;
        if (j < mv >> 16 || j - (mv >> 16) >= frw(e, 1)) break;
        u32 y = frw(e, 0);
        for (u32 c = j - (mv >> 16); c; c--) y = na_(ND(y));
        p = row(nb_(ND(y)), t, e, 0, d + frw(e, 2) + 1, x);
        break;
      }
      case K_LET: { const Triple l = letof(g), m = letof(t); p = row(l.a, m.a, e, d, s, x); q = row(l.b, m.b, e, d, s, x | 1); w = row(l.c, m.c, e, d + 1, s, x); break; }
      case K_PROJ: p = row(projof(g).c, projof(t).c, e, d, s, x); break;
    }
  }
  if (Z.bfail) return 0;
  if (Z.rowAt + Z.nrow == MAXROWS) { BFAIL("rows", t); return 0; }
  Z.row[Z.rowAt + (r = Z.nrow++)] = (Row){g, t, e, d, p, q, w, s, x, note};
  tabput(ka, kb, r);
  return r;
}
static u32 frame(u32 w, u32 k, u32 sh, u32 names, u32 c, u32 mv) {
  if (Z.frameAt + Z.nframe == MAXFRAMES) { BFAIL("frames", w); return 0; }
  const u32 f[8] = {w, k, sh, names, c, mv, c == NOTERM || ownlevels(c, names), mv};
  for (u32 i = 0; i < 8; i++) Z.frame[Z.frameAt + Z.nframe][i] = f[i];
  return Z.nframe++;
}
enum { NOWAY = 0xfffffffeu, UNKEPT = 0xffffffffu, H_FUN = 0, H_ROW, H_BETA, H_LET, H_DEF, H_BODY, H_BOTH, MAXPUT = 64 };
static u32 head(u32 kind, u32 t, u32 u, u32 a, u32 b, u32 k) {
  if (Z.nheads == MAXHEADS) { BFAIL("steps at the head", t); return 0; }
  const u32 e[6] = {kind, t, u, a, b, k};
  for (u32 i = 0; i < 6; i++) Z.heads[Z.nheads][i] = e[i];
  return Z.nheads++;
}
static u32 stepped(u32 kind, u32 t, u32 left, u32 redex, u32 x, u32 r, u32 w, u32 k) {
  u32 e = 0, f = redex, g = r;
  if (Z.way != UNKEPT) {
    const u32 F = k ? frame(w, k, 0, Z.plist, NOTERM, 0) : 0;
    e = head(kind, redex, r, k ? row(x, r, F, 0, 0, 3) : 0, F, k);
  }
  for (u32 i = left; i--;) {
    const u32 a = nb_(ND(strip(t, i)));
    f = strip(t, i); g = pairnode(K_APP, g, a);
    if (Z.way != UNKEPT) e = head(H_FUN, f, g, e, 0, 0);
  }
  if (Z.way != UNKEPT) Z.way = Z.way == NOWAY ? e : head(H_ROW, Z.heads[Z.way][1], g, Z.way, e, 0);
  return g;
}
// Reduces the head of t, for d > 0 until it is plain. Levels are not instantiated: unfolded bodies may use none.
static u32 openhead(u32 t, u32 D, u32 d, u32 r) {
  static u32 P[MAXPUT];
  while (!spent(t)) {
    const u32 h = headof(t), n = Z.argc, k = kindof(ND(h));
    if (seeking) charge(n);
    if (Z.bfail) break;
    if (k == K_LAM && n) {
      const u32 redex = strip(t, n - 1);
      P[0] = nb_(ND(redex));
      t = stepped(H_BETA, t, n - 1, redex, nb_(ND(h)), put(++Z.xftag, nb_(ND(h)), 0, P, 1), redex, 1);
      continue;
    }
    if (k == K_LET) {
      const Triple l = letof(h);
      P[0] = l.b;
      t = stepped(H_LET, t, n, h, l.c, put(++Z.xftag, l.c, 0, P, 1), Z.way == UNKEPT ? 0 : pairnode(K_APP, l.b, l.b), 1);
      continue;
    }
    if (k != K_CONST || (d && plain(t, D, d, r))) break;
    const u32 c = (u32)ci[la_(ND(h))];
    if (ck[c] != D_DEF || !cp[c]) break;
    u32 x = (u32)cp[c] - 1, m = 0;
    for (; m < n && m < MAXPUT && kindof(ND(x)) == K_LAM; m++) x = nb_(ND(x));
    if (MK(x) >> 31 && !seeking) { BFAIL("a definition with levels hides a type", t); break; }
    const u32 redex = strip(t, n - m);
    for (u32 i = 0; i < m; i++) P[i] = nb_(ND(strip(redex, m - 1 - i)));
    t = stepped(H_DEF, t, n - m, redex, x, blurred(x, P, m), redex, m);
  }
  return t;
}
static int occurs(u32 t, u32 i) {
  const u32 m = MK(t), k = kindof(ND(t));
  if (i >= range(t) || (m & WIDE && i < 14 && !(m >> i & 1))) return 0;
  if (!(m & WIDE)) return m >> i & 1;
  if (k == K_BVAR) return la_(ND(t)) == i;
  const u64 a = (u64)t << 32 | i, b = KEY(M_OCCURS, 0);
  u32 r = tabget(a, b);
  if (r != NONE) return (int)r;
  if (k <= K_PI) r = occurs(na_(ND(t)), i) || occurs(nb_(ND(t)), i + (k != K_APP));
  else if (k == K_LET) { const Triple l = letof(t); r = occurs(l.a, i) || occurs(l.b, i) || occurs(l.c, i + 1); }
  else r = k == K_PROJ && occurs(projof(t).c, i);
  tabput(a, b, r);
  return (int)r;
}
AI int clearly(u32 t, u32 i) { const u32 m = MK(t); return m & WIDE ? i >= range(t) || (i < 14 && !(m >> i & 1)) : i >= 30 || !(m >> i & 1); }
static int unread(u32 t, u32 i) {
  Z.miss = 0;
  if (clearly(t, i)) return 1;
  if (occurs(t, i)) return 0;
  Xf *X = newxf(3, 0, 0, 0);
  segment(X, 0, i, 0); segment(X, 1, 1, NONE); segment(X, 2, 1u << 20, i);
  const u32 g = xf(X, t, 0);
  if (Z.bfail) return 0;
  Z.miss = row(g, t, Z.anyFrame, i, 2, 3);
  return 1;
}
static u32 misses(u32 t, u32 d, u32 k, u32 r, u32 c) {
  u32 at = 0;
  for (u32 i = 0; i < k; i++) if (B[r + i] >= c) {
    if (!unread(t, d - 1 - i)) { BFAIL("a variable occurs", t); return 0; }
    if (clearly(t, d - 1 - i)) continue;
    if (!at) at = room(k);
    B[at + i] = Z.miss;
  }
  return at;
}

// ---- sorts: types of terms, as terms in environments; the program compares the sorts by value
enum { AT_SORT = 0xfffffffeu, AT_PROJ = 0xfffffffdu, OWNLEVEL = 0x80000000u };
AI u32 pl_(u32 l) { return l & ~OWNLEVEL; }
static u32 levelof(u32 kind, u32 a, u32 b) {
  if (kind == 3) { if (!b) return 0; if (Z.plev[pl_(b)] >> 62 == 0 || !a || a == b) kind = 2; }
  if (kind == 2) { if (a == b || !a) return b; if (!b) return a; }
  const u64 w = (u64)kind << 62 | (u64)pl_(a) << 31 | pl_(b);
  u32 r = tabget(w, KEY(M_PLEV, 0));
  if (r != NONE) return r;
  if (Z.nplev == MAXNEW) { BFAIL("levels", a); return 0; }
  r = OWNLEVEL | Z.nplev;
  Z.plev[Z.nplev++] = w;
  tabput(w, KEY(M_PLEV, 0), r);
  return r;
}
AI u32 own(u32 l) { return l ? OWNLEVEL | l : 0; }
static u32 leveled(u32 l, u32 s) {
  if (!l) return 0;
  const u64 n = RL(l);
  const u32 k = (u32)(n >> 62), a = na_(n);
  if (k != 1) { const u32 x = leveled(a, s); return levelof(k, x, k ? leveled(nb_(n), s) : 0); }
  if (!s) return levelof(1, a, 0);
  const u32 names = Z.lsub[s][0];
  for (u32 i = 1; i <= dw[names]; i++) if (dw[names + i] == a) return Z.lval[Z.lsub[s][1] + i - 1];
  BFAIL("name of a level", a);
  return 0;
}
static u32 storedlevel(u32 l) {
  if (!l) return 0;
  const u64 n = Z.plev[pl_(l)];
  u32 r = tabget(n, KEY(M_LEVEL, 0));
  if (r != NONE) return r;
  const u32 k = (u32)(n >> 62);
  r = k == 1 ? newlevel(1, na_(n), 0) : newlevel(k, storedlevel(own(na_(n))), k ? storedlevel(own(nb_(n))) : 0);
  tabput(n, KEY(M_LEVEL, 0), r);
  return r;
}
static u32 levelsof(u32 t, u32 s, u32 r) {
  const u32 names = GC(r, 5), at = lb_(ND(t)), n = (u32)dw[names];
  if (!n) return 0;
  if (dw[at] != n || Z.nlsub == MAXSUB || Z.nlval + n > MAXNEW) { BFAIL("levels of a constant", t); return 0; }
  const u32 v = Z.nlval;
  Z.nlval += n;
  for (u32 i = 0; i < n; i++) Z.lval[v + i] = leveled((u32)dw[at + 1 + i], s);
  Z.lsub[Z.nlsub][0] = names; Z.lsub[Z.nlsub][1] = v;
  return Z.nlsub++;
}
static u32 bind(Clo c, u32 free, u32 up) {
  if (Z.nenv == MAXENV) { BFAIL("environments", c.t); return 0; }
  Z.env[Z.nenv] = (Env){c, free, up};
  return Z.nenv++;
}
static const Env *entryof(u32 e, u32 i) { while (i-- && e) e = Z.env[e].up; if (!e) BFAIL("variable", i); return Z.env + e; }
static void push(Clo c) { if (Z.nstk == MAXSTK) BFAIL("arguments", c.t); else Z.stk[Z.nstk++] = c; }
// Head form of c with the arguments on the stack from `floor` on, the last one pushed first.
static Clo headed(Clo c, u32 floor) {
  while (!spent(c.t)) {
    if (c.t == AT_SORT) return c;
    u32 x, i;
    Clo of;
    if (c.t == AT_PROJ) { i = Z.projs[c.e].i; of = Z.projs[c.e].of; goto project; }
    const u64 n = ND(c.t);
    switch (kindof(n)) {
      case K_APP: push((Clo){nb_(n), c.e, c.l}); c.t = na_(n); continue;
      case K_LAM: if (Z.nstk == floor) return c; c.e = bind(Z.stk[--Z.nstk], 0, c.e); c.t = nb_(n); continue;
      case K_LET: { const Triple l = letof(c.t); c.e = bind((Clo){l.b, c.e, c.l}, 0, c.e); c.t = l.c; continue; }
      case K_BVAR: { const Env *v = entryof(c.e, la_(n)); if (v->free) return c; c = v->c; continue; }
      case K_CONST: {
        const u32 k = (u32)ci[la_(n)];
        if (!k || ck[k] != D_DEF || !cp[k]) return c;
        c = (Clo){(u32)cp[k] - 1, 0, levelsof(c.t, c.l, k - 1)};
        continue;
      }
      case K_PROJ: { const Triple p = projof(c.t); i = p.b; of = (Clo){p.c, c.e, c.l}; break; }
      default: return c;
    }
  project:
    x = Z.nstk;
    of = headed(of, x);
    if (of.t < AT_PROJ && kindof(ND(of.t)) == K_CONST && !Z.bfail) {
      const u32 k = (u32)ci[la_(ND(of.t))] - 1, a = GC(k, 8) + i;
      if (GC(k, 1) == C_CTOR && Z.nstk - x > a) { c = Z.stk[Z.nstk - 1 - a]; Z.nstk = x; continue; }
    }
    Z.nstk = x;
    return c;
  }
  return c;
}
static Clo typeofc(Clo c);
static u32 sortofc(Clo c) {
  u32 before[2];
  if (spent(c.t)) return 0;
  if (c.t < AT_PROJ) {
    const u64 n = ND(c.t);
    if (kindof(n) == K_SORT) return levelof(0, leveled(la_(n), c.l), 0);
    if (kindof(n) == K_PI) {
      before[0] = sortofc((Clo){na_(n), c.e, c.l});
      before[1] = sortofc((Clo){nb_(n), bind((Clo){na_(n), c.e, c.l}, 1, c.e), c.l});
      return levelof(3, before[0], before[1]);
    }
  }
  const u32 floor = Z.nstk;
  const Clo t = headed(typeofc(c), floor);
  if (Z.nstk == floor) {
    if (t.t == AT_SORT) return t.l;
    if (t.t < AT_PROJ && kindof(ND(t.t)) == K_SORT) return leveled(la_(ND(t.t)), t.l);
  }
  BFAIL("sort of a type", c.t);
  return 0;
}
static Clo applied(Clo t, u32 floor) {
  while (Z.nstk > floor && !Z.bfail) {
    const Clo a = Z.stk[--Z.nstk];
    if (t.t >= AT_PROJ || kindof(ND(t.t)) != K_PI) {
      const u32 f = Z.nstk;
      t = headed(t, f);
      if (Z.nstk != f || t.t >= AT_PROJ || kindof(ND(t.t)) != K_PI) { BFAIL("type of a function", a.t); return t; }
    }
    t = (Clo){nb_(ND(t.t)), bind(a, 0, t.e), t.l};
  }
  return t;
}
static Clo typeofc(Clo c) {
  const u32 floor = Z.nstk;
  Triple p;
  while (!spent(c.t)) {
    if (c.t == AT_SORT) return (Clo){AT_SORT, 0, levelof(0, c.l, 0)};
    if (c.t == AT_PROJ) { p = (Triple){0, Z.projs[c.e].i, 0}; c = Z.projs[c.e].of; break; }
    const u64 n = ND(c.t);
    switch (kindof(n)) {
      case K_APP: push((Clo){nb_(n), c.e, c.l}); c.t = na_(n); continue;
      case K_LAM: if (Z.nstk == floor) { BFAIL("type of a function", c.t); return c; } c.e = bind(Z.stk[--Z.nstk], 0, c.e); c.t = nb_(n); continue;
      case K_LET: { const Triple l = letof(c.t); c.e = bind((Clo){l.b, c.e, c.l}, 0, c.e); c.t = l.c; continue; }
      case K_BVAR: { const Env *v = entryof(c.e, la_(n)); if (v->free) return applied(v->c, floor); c = v->c; continue; }
      case K_CONST: { const u32 k = (u32)ci[la_(n)]; if (!k) { BFAIL("constant without a row", c.t); return c; } return applied((Clo){TYPEOF(k - 1), 0, levelsof(c.t, c.l, k - 1)}, floor); }
      case K_SORT: case K_PI: return (Clo){AT_SORT, 0, sortofc(c)};
      case K_PROJ: p = projof(c.t); c.t = p.c; goto projection;
      default: BFAIL("type of a literal", c.t); return c;
    }
  }
projection:
  if (Z.bfail) return c;
  const u32 x = Z.nstk;
  Clo t = headed(typeofc(c), x);
  if (Z.bfail || t.t >= AT_PROJ || kindof(ND(t.t)) != K_CONST) { BFAIL("type of a structure", c.t); return t; }
  const u32 k = (u32)ci[la_(ND(t.t))], C = k;
  t = applied((Clo){TYPEOF(C), 0, levelsof(t.t, t.l, C)}, x);
  for (u32 i = 0; i < p.b && !Z.bfail; i++) {
    if (Z.nproj == MAXSUB) { BFAIL("projections", i); return t; }
    Z.projs[Z.nproj].i = i; Z.projs[Z.nproj].of = c;
    push((Clo){AT_PROJ, Z.nproj++, 0});
    t = applied(t, Z.nstk - 1);
  }
  const u32 f = Z.nstk;
  t = headed(t, f);
  if (Z.bfail || Z.nstk != f || t.t >= AT_PROJ || kindof(ND(t.t)) != K_PI) { BFAIL("type of a field", c.t); return t; }
  return applied((Clo){na_(ND(t.t)), t.e, t.l}, floor);
}
static u32 endsort(u32 t, u32 n) {
  const u32 floor = Z.nstk;
  Clo c = {t, 0, 0};
  for (;; n--) {
    c = headed(c, floor);
    const u32 k = Z.nstk != floor || c.t >= AT_PROJ ? K_BVAR : kindof(ND(c.t));
    if (Z.bfail || k != (n ? K_PI : K_SORT)) { BFAIL("sort of a family", t); Z.nstk = floor; return t; }
    if (!n) return leafnode(K_SORT, storedlevel(leveled(la_(ND(c.t)), c.l)), 0);
    c = (Clo){nb_(ND(c.t)), bind((Clo){na_(ND(c.t)), c.e, c.l}, 1, c.e), c.l};
  }
}
static void typedterm(u32 t) { if (Z.nterms == LISTMAX) BFAIL("typed terms", t); else Z.terms[Z.nterms++] = t; }
static u32 sortof(u32 t, u32 n, u32 binds) {
  typedterm(t);
  if (n >= MAXCTX - 1) { BFAIL("binders", n); return 0; }
  const Clo c = {t, Z.ctx[n], 0};
  const u32 l = sortofc(c);
  if (binds) Z.ctx[n + 1] = bind(c, 1, Z.ctx[n]);
  return Z.bfail ? 0 : leafnode(K_SORT, storedlevel(l), 0);
}

static u32 consts(u32 t) { return la_(ND(t)); }
static u32 below(u32 t, u32 n) { while (n--) { if (kindof(ND(t)) != K_PI) { BFAIL("function type expected", t); return t; } t = nb_(ND(t)); } return t; }
static u32 domain_(u32 t) { if (kindof(ND(t)) != K_PI) { BFAIL("function type expected", t); return t; } return na_(ND(t)); }
static u32 tele(u32 t, u32 n) {
  const u32 a = room(2 * n);
  for (u32 i = 0; i < n; i++) { B[a + 2 * i] = domain_(t); t = below(t, 1); }
  Z.rest = t;
  return a;
}
static u32 closed(u32 t) {
  u32 r = tabget(t, KEY(M_LIST, 0));
  if (r != NONE) return r;
  const u64 n = ND(t);
  u32 a = 0, b = 0, c = 0;
  switch (kindof(n)) {
    case K_APP: case K_LAM: case K_PI: a = closed(na_(n)); b = closed(nb_(n)); break;
    case K_LET: a = closed(letof(t).a); b = closed(letof(t).b); c = closed(letof(t).c); break;
    case K_PROJ: a = closed(projof(t).c); break;
  }
  if (Z.nlist == LISTMAX) { BFAIL("list of terms", t); return 0; }
  r = Z.nlist++;
  u32 *p = Z.list + 4 * r;
  p[0] = t; p[1] = a; p[2] = b; p[3] = c;
  tabput(t, KEY(M_LIST, 0), r);
  return r;
}
static void splits(u32 e, u32 own) {
  const u32 np = B[e + 1], nt = B[e + 3], p = B[e + 4], z = room(np + nt), T0 = GC(B[p + 11], 0);
  u32 ll = 0;
  for (u32 s = 0; s < nt && !ll; s++) if (B[p + 16 * s + 3]) {
    u32 t = GC(B[B[p + 16 * s + 4] + 12], 6);
    while (kindof(ND(t)) == K_PI) t = nb_(ND(t));
    ll = headof(t); ll = lb_(ND(ll)) + 1;
  }
  if (!ll) {
    u32 r = ci[T0] - 1, t;
    while (GC(r, 1) == 2) r++;
    if (GC(r, 1) != 4) { BFAIL("no recursor", T0); return; }
    t = domain_(below(GC(r, 6), np));
    while (kindof(ND(nb_(ND(t)))) == K_PI) t = nb_(ND(t));
    ll = headof(na_(ND(t))); ll = lb_(ND(ll)) + 1;
  }
  B[e + 15] = ll - 1; B[e + 14] = z;
  Target *own_ = Z.targets[0];
  if (nt > MAXTARGETS / 2) { BFAIL("types of a record", nt); return; }
  for (u32 i = 0; i < np; i++) B[z + i] = bvar(np - 1 - i);
  u32 w = Z.sort0;
  for (u32 s = 0; s < nt; s++) {
    const u32 T = GC(B[p + 16 * s + 11], 0);
    u32 x = leafnode(K_CONST, T, ll - 1);
    for (u32 i = 0; i < np; i++) x = pairnode(K_APP, x, B[z + i]);
    B[z + np + s] = x;
    w = pairnode(K_APP, w, x);
    target(&own_[s], T, np, x, nt - 1 - s);
  }
  Xf *X = newxf(1, own_, nt, 0);
  segment(X, 0, np, nt);
  const u32 E = B[e + 13] = frame(w, nt, 0, Z.plist, NOTERM, 0);
  Z.nlist = 0;
  for (u32 s = 0; s < nt; s++) for (u32 i = 0; i < B[p + 16 * s + 3]; i++) {
    const u32 k = B[p + 16 * s + 4] + 16 * i, rest = below(GC(B[k + 12], 6), np), d = xf(X, rest, 0);
    B[k + 7] = d;
    if (own) B[k + 6] = d;
    B[k + 9] = row(d, rest, E, 0, 0, 3);
    if (Z.bfail) return;
  }
}
// ---- constants of the block and those met; each met term keeps its parent and direction.
#define ROOT (1u << 31)
static void meetname(u32 t, u32 v) {
  const u64 w = la_(ND(t));
  if (tabget(w, KEY(M_FOUND, 0)) != NONE) return;
  tabput(w, KEY(M_FOUND, 0), v);
  if (Z.nmet < MAXROOT) Z.metAt[Z.nmet++] = v;
}
static void visit(u32 t, u32 up, u32 dir) {
  if (Z.bfail || tabget(t, KEY(M_VISIT, 0)) != NONE) return;
  if (Z.nvisit == MAXVISIT) { BFAIL("terms of a record", t); return; }
  const u32 v = Z.nvisit++;
  Z.visit[3 * v] = t; Z.visit[3 * v + 1] = up; Z.visit[3 * v + 2] = dir;
  tabput(t, KEY(M_VISIT, 0), v);
  const u64 n = ND(t);
  switch (kindof(n)) {
    case K_APP: case K_LAM: case K_PI: visit(na_(n), v, 0); visit(nb_(n), v, 1); break;
    case K_CONST: meetname(t, v); break;
    case K_LET: visit(letof(t).a, v, 0); visit(letof(t).b, v, 1); visit(letof(t).c, v, 2); break;
    case K_PROJ: visit(projof(t).c, v, 2); break;
  }
}
static int rootsof(u32 c, u32 v) {
  const u32 row = (u32)ci[c], d = row ? GC(row - 1, 13) : 0, first = (u32)gd[8ull * d + 1] + 1, n = row ? (u32)gd[8ull * d + 9] + 1 - first : 0;
  for (u32 k; row && (k = Z.rootStep++) < 2 + n;) {
    const u32 at = k < 2 ? row : first + k - 2;
    if (k == 1 ? ck[row] != D_DEF || !cp[row] : k > 1 && (at == row || ck[first] != D_IND || ci[GC(at - 1, 0)] != at)) continue;
    const u32 i = Z.nroot++;
    if (i >= MAXROOT) { BFAIL("roots", c); return 0; }
    u32 *R = Z.root + 4 * i;
    R[0] = v; R[1] = k < 2 ? k : 2; R[2] = at - 1; R[3] = d;
    visit(k == 1 ? (u32)cp[row] - 1 : (u32)ct[at], ROOT | i, 0);
    return 1;
  }
  Z.rootStep = 0; Z.rootMet++;
  return 1;
}
static int moreroots(void) {
  if (Z.rootMet > Z.nmet) return 0;
  const u32 v = Z.rootMet ? Z.metAt[Z.rootMet - 1] : NONE;
  return rootsof(v == NONE ? GC(B[B[Z.q0 + 4] + 11], 0) : la_(ND(Z.visit[3 * v])), v);
}
static u32 lookfor(u64 w, u32 kind, u32 t) {
  u32 v;
  while ((v = tabget(w, KEY(kind, 0))) == NONE && !Z.bfail) if (!moreroots()) BFAIL("a constant that the record does not name", t);
  return v;
}
static u32 needed(u32 t);
static u32 entry(u32 t, u32 a, u32 b, u32 c) {
  if (Z.bfail) return 0;
  if (Z.nneed == LISTMAX) { BFAIL("list of needed terms", t); return 0; }
  const u32 r = Z.nneed++;
  u32 *p = Z.need + 4 * r;
  p[0] = t; p[1] = a; p[2] = b; p[3] = c;
  tabput(t, KEY(M_NEED, 0), r);
  return r;
}
static u32 onpath(u32 t, u32 v) {
  u32 n = 0, x = v;
  if (Z.bfail) return 0;
  for (; !(Z.visit[3 * x + 1] & ROOT); x = Z.visit[3 * x + 1]) n++;
  const u32 *R = Z.root + 4 * (Z.visit[3 * x + 1] & ~ROOT);
  const u32 from = R[0] == NONE ? 0 : 1 + needed(Z.visit[3 * R[0]]), at = room(n + 2 + (R[1] & 2));
  u32 k = at;
  if (Z.bfail) return 0;
  B[k++] = R[1];
  if (R[1] == 2) { B[k++] = R[2]; B[k++] = R[3]; }
  B[k + n] = 3;
  for (x = v; n--; x = Z.visit[3 * x + 1]) B[k + n] = Z.visit[3 * x + 2];
  return entry(t, from, 0, at);
}
// The place of t in the list, with its parts and names before it.
static u32 needed(u32 t) {
  const u32 r = tabget(t, KEY(M_NEED, 0));
  if (r != NONE || Z.bfail) return r;
  const u64 n = ND(t);
  switch (kindof(n)) {
    case K_APP: case K_LAM: case K_PI: { const u32 a = needed(na_(n)), b = needed(nb_(n)); return entry(t, a, b, 0); }
    case K_LET: { const Triple l = letof(t); const u32 a = needed(l.a), b = needed(l.b), c = needed(l.c); return entry(t, a, b, c); }
    case K_PROJ: {
      const u32 a = needed(projof(t).c), v = lookfor(projof(t).a, M_FOUND, t);
      return Z.bfail ? 0 : entry(t, a, 0, needed(Z.visit[3 * v]));
    }
    case K_CONST: return onpath(t, lookfor(la_(n), M_FOUND, t));
    case K_BVAR: case K_SORT: return entry(t, 0, 0, 0);
    default: return onpath(t, lookfor(t, M_VISIT, t));
  }
}
static void needlist(void) {
  Z.tabStamp++; Z.tabUsed = 0;
  Z.nneed = Z.nmet = Z.nvisit = Z.nroot = Z.rootStep = Z.rootMet = 0;
  for (u32 i = 0; i < Z.nterms && !Z.bfail; i++) needed(Z.terms[i]);
  const u32 at = B[2] = room(4 * Z.nneed);
  B[1] = Z.nneed;
  for (u32 i = 0; i < 4 * Z.nneed; i++) B[at + i] = Z.need[i];
}
static u32 noted(u32 t) {
  u32 a = 0, b = 0, c = 0;
  const u32 r = tabget(t, KEY(M_NOTE, 0));
  if (r != NONE || Z.bfail) return r;
  const u64 n = ND(t);
  switch (kindof(n)) {
    case K_APP: case K_LAM: case K_PI: a = noted(na_(n)); b = noted(nb_(n)); break;
    case K_LET: { const Triple l = letof(t); a = noted(l.a); b = noted(l.b); c = noted(l.c); break; }
    case K_PROJ: a = noted(projof(t).c); break;
    case K_CONST: { const u32 v = tabget(la_(n), KEY(M_MEMBER, 0)); if (v != NONE) { a = v >> 28; b = v >> 14 & 0x3fff; c = v & 0x3fff; } break; }
  }
  if (Z.bfail) return 0;
  if (Z.nneed == LISTMAX) { BFAIL("terms of the record", t); return 0; }
  u32 *p = Z.need + 4 * Z.nneed;
  p[0] = t; p[1] = a; p[2] = b; p[3] = c;
  tabput(t, KEY(M_NOTE, 0), Z.nneed);
  return Z.nneed++;
}
static void member(u32 row, u32 kind, u32 s, u32 c) { if (s > 0x3fff || c > 0x3fff) BFAIL("members of a record", s); else tabput(GC(row, 0), KEY(M_MEMBER, 0), kind << 28 | s << 14 | c); }
// Cells 3 to 5: the terms of the stored record with the kind of each constant (0 older, 1 type, 2 constructor, 3 recursor), and the places of the stored terms.
static void notes(void) {
  const u32 p = B[Z.q0 + 4], R = B[Z.q0 + 10], nr = B[Z.q0 + 9];
  Z.nneed = 0;
  for (u32 s = 0; s < Z.nt0; s++) {
    member(B[p + 16 * s + 11], 1, s, 0);
    for (u32 i = 0; i < B[p + 16 * s + 3]; i++) member(B[B[p + 16 * s + 4] + 16 * i + 12], 2, s, i);
  }
  for (u32 i = 0; i < nr; i++) member(B[R + 16 * i + 2], 3, i, 0);
  for (u32 s = 0; s < Z.nt0; s++) {
    hintnum(noted(GC(B[p + 16 * s + 11], 6)));
    for (u32 i = 0; i < B[p + 16 * s + 3]; i++) hintnum(noted(GC(B[B[p + 16 * s + 4] + 16 * i + 12], 6)));
  }
  for (u32 i = 0; i < nr; i++) {
    const u32 g = B[R + 16 * i + 2];
    hintnum(noted(GC(g, 6)));
    for (u32 j = 0; j < GC(g, 7); j++) hintnum(noted((u32)gr[4ull * (GC(g, 4) + j) + 2]));
  }
  const u32 l = B[4] = room(4 * Z.nneed);
  B[3] = Z.nneed;
  for (u32 i = 0; i < 4 * Z.nneed; i++) B[l + i] = Z.need[i];
}
static void listterms(u32 e) {
  const u32 nt = B[e + 3], p = B[e + 4];
  Z.nlist = 0;
  Z.tabStamp++; Z.tabUsed = 0;
  for (u32 s = 0; s < nt; s++) for (u32 i = 0; i < B[p + 16 * s + 3]; i++) { const u32 k = B[p + 16 * s + 4] + 16 * i; B[k + 13] = closed(B[k + 7]); }
  const u32 at = B[e + 12] = room(4 * Z.nlist);
  B[e + 11] = Z.nlist;
  for (u32 i = 0; i < 4 * Z.nlist; i++) B[at + i] = Z.list[i];
}
static void links(u32 p, u32 nt, u32 T) {
  const u32 r = ci[T] - 1;
  u32 c = r + nt;
  for (u32 s = 0; s < nt; s++) {
    const u32 k = p + 16 * s, n = (u32)dw[GC(r + s, 4)], a = room(16 * n);
    B[k + 11] = r + s; B[k + 1] = COUNT(r + s, 9); B[k + 3] = n; B[k + 4] = a;
    for (u32 i = 0; i < n; i++) B[a + 16 * i + 12] = c++;
  }
}
static u32 apply(const Xf *Y, u32 h, u32 t, u32 n) {
  if (!n || Z.bfail) return h;
  const u32 f = apply(Y, h, na_(ND(t)), n - 1);
  return pairnode(K_APP, f, xf(Y, nb_(ND(t)), 0));
}
static void ctorfrom(u32 k, u32 m, u32 nf, u32 nidx, u32 outer, u32 var, Target *t, u32 nt, u32 shift) {
  Xf *X = newxf(2, t, nt, outer);
  segment(X, 0, outer, NONE); segment(X, 1, Z.np0, shift);
  const u32 a = room(2 * nf);
  B[k] = nf; B[k + 1] = a;
  u32 y = m;
  for (u32 i = 0; i < nf; i++) { B[a + 2 * i] = xf(X, domain_(y), i); y = below(y, 1); }
  u32 nh = 0;
  while (kindof(ND(y)) == K_PI) { y = nb_(ND(y)); nh++; }
  Xf *Y = newxf(4, t, nt, nh + nf + outer);
  segment(Y, 0, nh, NONE); segment(Y, 1, nf, 0); segment(Y, 2, outer, NONE); segment(Y, 3, Z.np0, nf + shift);
  u32 r = apply(Y, bvar(nf + var), strip(y, 1), nidx);
  B[k + 3] = r;
  for (u32 i = nf; i--;) r = pairnode(K_PI, B[a + 2 * i], r);
  B[k + 6] = r;
}
static u32 instcell(u32 g) { return B[Z.q0 + 7] + 16 * g; }
static int plain(u32 t, u32 D, u32 d, u32 r) { for (u32 i = 0; i < d; i++) if (B[r + i] >= 1 && !unread(t, D - 1 - i)) return 0; return 1; }
// Instances can be one type (Z.twins); the motive number in the minor premise tells which.
static u32 motiveof(u32 m, u32 nf, u32 n) {
  u32 t = domain_(below(Z.theRec, Z.np0 + Z.nmot + m)), D = Z.np0 + Z.nmot + m + nf + n;
  for (t = domain_(below(t, nf + n)); kindof(ND(t)) == K_PI; D++) t = nb_(ND(t));
  t = headof(t);
  return kindof(ND(t)) == K_BVAR && la_(ND(t)) < D - Z.np0 && D - 1 - la_(ND(t)) - Z.np0 < Z.nmot ? D - 1 - la_(ND(t)) - Z.np0 : NONE;
}
static u32 instanceof_(u32 motive) { u32 g = 0; for (motive -= Z.nt0; g < Z.ninst && motive >= B[instcell(g) + 3]; g++) motive -= B[instcell(g) + 3]; return g; }
// The form of the field type t below d binders. Gives its record; *code is 0 if it is a constant.
static u32 form(u32 t, u32 sort, u32 d, u32 r, u32 d0) {
  const u32 f = room(16);
  if (plain(t, d, d, r)) { B[f + 2] = t; B[f + 3] = sort; B[f + 10] = misses(t, d, d, r, 1); return f; }
  const u32 kept = Z.ninst ? UNKEPT : NOWAY;
  Z.way = UNKEPT;
  const u32 first = openhead(t, d, d, r);
  if (plain(first, d, d, r)) {
    Z.way = kept; openhead(t, d, d, r);
    if (kept == NOWAY) B[B[f + 13] = room(1)] = Z.way;
    B[f + 2] = first; B[f + 10] = misses(first, d, d, r, 1);
    return f;
  }
  u32 x = first, nbind = 0;
  while (kindof(ND(x)) == K_PI) { nbind++; x = openhead(nb_(ND(x)), d + nbind, d, r); }
  const u32 a = room(4 * nbind), ways = kept == NOWAY ? room(nbind + 1) : 0;
  B[f] = nbind; B[f + 1] = a; B[f + 13] = ways;
  Z.way = kept; x = openhead(t, d, d, r);
  if (ways) B[ways] = Z.way;
  for (u32 j = 0; j < nbind; j++) { B[a + 4 * j] = x; B[a + 4 * j + 3] = misses(na_(ND(x)), d + j, d, r, 1); Z.way = kept; x = openhead(nb_(ND(x)), d + j + 1, d, r); if (ways) B[ways + j + 1] = Z.way; }
  B[f + 2] = x;
  if (plain(x, d + nbind, d, r)) {
    u32 way = ways ? B[ways + nbind] : NOWAY;
    for (u32 j = nbind; j--;) {
      const u32 y = B[a + 4 * j];
      x = ways && way == NOWAY ? y : pairnode(K_PI, na_(ND(y)), x);
      if (way != NOWAY) way = head(H_BODY, y, x, way, 0, 0);
      if (ways && B[ways + j] != NOWAY) way = way == NOWAY ? B[ways + j] : head(H_BOTH, Z.heads[B[ways + j]][1], x, B[ways + j], way, 0);
    }
    if (ways) B[ways] = way;
    B[f] = 0; B[f + 2] = x;
    B[f + 10] = misses(x, d, d, r, 1);
    return f;
  }
  const u32 h = headof(x), n = Z.argc;
  u32 nidx = 0;
  const u32 D = d + nbind;
  if (kindof(ND(h)) == K_BVAR && la_(ND(h)) >= nbind && la_(ND(h)) < D && B[r + D - 1 - la_(ND(h))] >= 1 << 16) {
    const u32 at = D - 1 - la_(ND(h)), cd = B[r + at] >> 16, s = B[r + at] & 0xffff;
    B[f + 4] = 1; B[f + 5] = at;
    Z.nhyp++;
    nidx = B[(cd == 1 ? B[Z.q0 + 4] : B[instcell(cd - 2) + 4]) + 16 * s + 1];
  } else if (kindof(ND(h)) == K_CONST) {
    const u32 j = Z.twins ? motiveof(Z.minor, Z.nfield, Z.nhyp) : NONE;
    u32 g = j != NONE && j >= Z.nt0 ? instanceof_(j) : 0, s = 0;
    Z.nhyp++;
    for (; g < Z.ninst; g++) {
      const u32 J = instcell(g);
      for (s = 0; s < B[J + 3] && consts(B[B[J + 4] + 16 * s + 13]) != consts(h); s++) {}
      if (s == B[J + 3] || n < B[J + 1]) continue;
      Xf *X = newxf(2, 0, 0, 0);
      segment(X, 0, D - d0, NONE); segment(X, 1, d0, 0);
      const u32 v = put(++Z.xftag, xf(X, strip(x, n - B[J + 1]), 0), 0, Z.onWay, d0 - Z.np0 - Z.nt0);
      if (Z.bfail || lifted(B[B[J + 6] + s], v, 0, 0)) break;
    }
    if (Z.bfail) return f;
    if (g == Z.ninst) { BFAIL("no listed instance", h); return f; }
    B[f + 4] = 2; B[f + 5] = g; B[f + 6] = s;
    nidx = B[B[instcell(g) + 4] + 16 * s + 1];
  } else { BFAIL("form of a field", t); return f; }
  if (n < nidx) { BFAIL("arguments of a form", x); return f; }
  B[f + 7] = nidx;
  const u32 T = B[f + 10] = room(nidx);
  for (u32 j = 0; j < nidx; j++) { B[T + j] = misses(nb_(ND(x)), D, d, r, 2); x = na_(ND(x)); }
  return f;
}
static void forms(u32 p, u32 nt, u32 r, u32 d) {
  u32 minor = Z.minor;
  for (u32 s = 0; s < nt && !Z.bfail; s++) for (u32 i = 0; i < B[p + 16 * s + 3] && !Z.bfail; i++) {
    const u32 k = B[p + 16 * s + 4] + 16 * i, nf = B[k], a = B[k + 1], c = B[k + 4] = room(d + nf), F = B[k + 2] = room(nf), nidx = B[p + 16 * s + 1];
    for (u32 j = 0; j < d; j++) B[c + j] = B[r + j];
    for (u32 j = 0; j < nf && !Z.bfail; j++) B[a + 2 * j + 1] = sortof(B[a + 2 * j], d + j, 1);
    B[k + 8] = Z.sort0; typedterm(B[k + 3]);
    Z.minor = minor++; Z.nfield = nf; Z.nhyp = 0;
    for (u32 j = 0; j < nf && !Z.bfail; j++) {
      const u32 f = B[F + j] = form(B[a + 2 * j], B[a + 2 * j + 1], d + j, c, d);
      B[c + d + j] = B[f] || B[f + 4] ? 1 : 0;
    }
    for (u32 j = nf; j-- && !Z.bfail;) {
      const u32 f = B[F + j], n = B[f], b = B[f + 1];
      if (B[f + 3]) continue;
      if (!n) { B[f + 3] = B[a + 2 * j + 1]; typedterm(B[f + 2]); continue; }
      for (u32 h = 0; h < n; h++) { B[b + 4 * h + 1] = sortof(B[b + 4 * h], d + j + h, 0); B[b + 4 * h + 2] = sortof(na_(ND(B[b + 4 * h])), d + j + h, 1); }
      B[f + 3] = sortof(B[f + 2], d + j + n, 0);
    }
    u32 x = B[k + 3];
    const u32 T = B[k + 11] = room(nidx);
    for (u32 j = 0; j < nidx && !Z.bfail; j++) { B[T + j] = misses(nb_(ND(x)), d + nf, d + nf, c, 2); x = na_(ND(x)); }
  }
  Z.minor = minor;
}
static void bindtypes(u32 p, u32 nt, u32 r, u32 d, u32 k) {
  for (u32 s = 0; s < nt && !Z.bfail; s++) {
    const u32 t = p + 16 * s;
    B[t + 6] = lifts(B[t], s);
    B[t + 8] = sortof(B[t + 6], d + s, 1);
    B[t + 7] = row(B[t], B[t + 6], Z.anyFrame, 0, s + 1, 3);
    B[t + 10] = misses(B[t], k, k, r, 2);
  }
}
// The rows that show the arguments of K, `up` types of a container below the base, to be those of the listed container J.
static void arguments(u32 K, u32 J, u32 r, u32 up) {
  u32 w = Z.sort0;
  for (u32 i = 0; i < up; i++) { const u32 c = B[r + Z.np0 + Z.nt0 + i]; w = pairnode(K_APP, w, B[B[instcell((c >> 16) - 2) + 6] + (c & 0xffff)]); }
  const u32 np = B[J + 1], e = B[K + 8] = frame(w, up, 0, Z.plist, NOTERM, 0), R = B[K + 7] = room(np);
  for (u32 i = 0; i < np; i++) B[R + i] = row(B[B[K + 2] + i], B[B[J + 2] + i], e, 0, 0, 1);
  typedterm(B[B[K + 6]]);
}
static u32 placed(u32 J, u32 v, u32 r, u32 up) {
  const u32 np = B[J + 1], nt = B[J + 3], K = room(16), a = B[K + 2] = room(np), x = B[K + 6] = room(nt);
  B[K] = B[J]; B[K + 1] = np; B[K + 3] = nt;
  for (u32 i = np; i--; v = na_(ND(v))) B[a + i] = nb_(ND(v));
  for (u32 s = 0; s < nt; s++) { B[x + s] = B[B[J + 4] + 16 * s + 13]; for (u32 i = 0; i < np; i++) B[x + s] = pairnode(K_APP, B[x + s], B[a + i]); }
  arguments(K, J, r, up);
  return K;
}
static void places(u32 p, u32 nt, u32 d) {
  const u32 up = d - Z.np0 - Z.nt0;
  for (u32 s = 0; s < nt && !Z.bfail; s++) for (u32 i = 0; i < B[p + 16 * s + 3] && !Z.bfail; i++) {
    const u32 k = B[p + 16 * s + 4] + 16 * i;
    for (u32 j = 0; j < B[k] && !Z.bfail; j++) {
      const u32 f = B[B[k + 2] + j];
      if (B[f + 4] != 2) continue;
      const u32 J = instcell(B[f + 5]), v = strip(B[f + 2], B[f + 7]);
      Xf *X = newxf(2, 0, 0, 0);
      segment(X, 0, j + B[f], NONE); segment(X, 1, d, 0);
      const u32 K = B[f + 8] = up ? placed(J, xf(X, v, 0), B[k + 4], up) : J;
      B[f + 9] = row(B[B[K + 6] + B[f + 6]], v, Z.anyFrame, 0, j + B[f] + 1, 3);
    }
  }
}
static void container(u32 g, u32 r, u32 d) {
  const u32 J = instcell(g), np = B[J + 1], nt = B[J + 3], p = B[J + 4], codes = B[J + 5] = room(d + nt), head = B[B[J + 6]];
  if (nt > MAXWAY) { BFAIL("types of a container", nt); return; }
  for (u32 i = 0; i < d; i++) B[codes + i] = B[r + i];
  for (u32 s = 0; s < nt; s++) { B[codes + d + s] = (g + 2) << 16 | s; Z.onWay[s] = B[B[J + 6] + s]; }
  const u32 e = B[J + 9] = frame(head, np, 0, Z.plist, B[J], 0), e1 = B[J + 10] = frame(head, np, nt, Z.plist, B[J], nt << 16);
  arguments(J, J, r, 0);
  for (u32 s = 0; s < nt && !Z.bfail; s++) {
    const u32 b = p + 16 * s;
    B[b + 9] = row(B[b + 12], B[b], e, 0, 0, 1);
    for (u32 i = 0; i < B[b + 3] && !Z.bfail; i++) { const u32 k = B[b + 4] + 16 * i; B[k + 10] = row(B[k + 7], B[k + 6], e1, 0, 0, 1); }
  }
  B[p + 14] = row(below(B[p + 12], B[p + 1]), Z.sort0, e, 0, 0, 1);
  if (Z.bfail) return;
  bindtypes(p, nt, r, d, d);
  forms(p, nt, codes, d + nt);
}
static void instances(void) {
  u32 t = below(Z.theRec, Z.np0), n = 0;
  if (Z.nmot > MAXMOTIVES) { BFAIL("motives", Z.nmot); return; }
  for (u32 j = 0; j < Z.nmot; j++) { Z.raw[MAXMOTIVES + j] = domain_(t); t = below(t, 1); }
  const u32 J0 = B[Z.q0 + 7] = room(16 * (Z.nmot - Z.nt0));
  u32 minor = t;
  u32 nminor = 0;
  for (u32 s = 0; s < Z.nt0; s++) nminor += B[B[Z.q0 + 4] + 16 * s + 3];
  minor = below(minor, nminor);
  Target *t1 = Z.targets[7];
  for (u32 j = Z.nt0; j < Z.nmot && !Z.bfail; n++) {
    const u32 J = J0 + 16 * n;
    u32 y = Z.raw[MAXMOTIVES + j];
    while (kindof(ND(y)) == K_PI && kindof(ND(nb_(ND(y)))) == K_PI) { y = nb_(ND(y)); }
    const u32 h = headof(domain_(y)), T = consts(h);
    if (kindof(ND(h)) != K_CONST || GC(ci[T] - 1, 1) != C_TYPE) { BFAIL("motive", y); return; }
    const u32 r = (u32)ci[T] - 1, np = COUNT(r, 8), nt = dw[GC(r, 3)], p = room(16 * nt), X6 = room(nt);
    B[J] = h; B[J + 1] = np; B[J + 3] = nt; B[J + 4] = p; B[J + 6] = X6;
    if (j + nt > Z.nmot || dw[GC(r, 3) + 1] != T) { BFAIL("group of an instance", T); return; }
    links(p, nt, T);
    for (u32 s = 0; s < nt && !Z.bfail; s++, j++) {
      const u32 b = p + 16 * s, ni = B[b + 1], U = GC(B[b + 11], 0);
      y = Z.raw[MAXMOTIVES + j];
      Xf *X = newxf(2, Z.tg, Z.nt0, j);
      segment(X, 0, j, NONE); segment(X, 1, Z.np0, Z.nt0);
      u32 a = room(ni), e = Z.sort0;
      for (u32 i = 0; i < ni; i++) { B[a + i] = xf(X, domain_(y), i); y = below(y, 1); }
      for (u32 i = ni; i--;) e = pairnode(K_PI, B[a + i], e);
      B[b] = e;
      Xf *Y = newxf(3, Z.tg, Z.nt0, ni + j);
      segment(Y, 0, ni + j, NONE); segment(Y, 1, Z.np0, Z.nt0); Y->nseg = 2;
      const u32 x = xf(Y, strip(domain_(y), ni), 0);
      Xf *W = newxf(2, 0, 0, 0);
      segment(W, 0, ni + j, NONE); segment(W, 1, Z.np0, 0);
      Z.raw[j] = xf(W, strip(domain_(y), ni), 0);
      B[b + 13] = headof(x);
      const u32 c = Z.argc;
      if (consts(B[b + 13]) != U || c != np) { BFAIL("motive of another type", U); return; }
      B[b + 12] = below(STATED(U), np);
      if (!s) { const u32 P = B[J + 2] = room(np); u32 z = x; for (u32 i = np; i--;) { B[P + i] = nb_(ND(z)); z = na_(ND(z)); } }
      B[X6 + s] = samearguments(x, &B[B[J + 2]], np);
    }
    for (u32 g = 0; g < n; g++) if (lifted(B[B[J0 + 16 * g + 6]], B[X6], 0, 0)) Z.twins = 1;
    Z.ninst = n + 1;
  }
  B[Z.q0 + 6] = n;
  u32 before = nminor;
  for (u32 g = 0, first = Z.nt0; g < n && !Z.bfail; first += B[J0 + 16 * g + 3], g++) {
    const u32 J = J0 + 16 * g, nt = B[J + 3], p = B[J + 4];
    for (u32 s = 0; s < Z.nt0; s++) { t1[s] = Z.tg[s]; t1[s].var += nt; }
    for (u32 s = 0; s < nt; s++) { const u32 x = Z.raw[first + s]; target(&t1[Z.nt0 + s], consts(headof(x)), B[J + 1], x, nt - 1 - s); }
    for (u32 s = 0; s < nt && !Z.bfail; s++) for (u32 i = 0; i < B[p + 16 * s + 3] && !Z.bfail; i++) {
      const u32 k = B[p + 16 * s + 4] + 16 * i;
      ctorfrom(k, domain_(minor), COUNT(B[k + 12], 12), B[p + 16 * s + 1], Z.nmot + before, nt - 1 - s, t1, Z.nt0 + nt, nt + Z.nt0);
      minor = below(minor, 1);
      before++;
    }
    splits(J, 0);
    const u32 tag = ++Z.xftag, own = ++Z.xftag;
    levelsfrom(J);
    for (u32 s = 0; s < nt && !Z.bfail; s++) B[p + 16 * s] = reput(own, B[p + 16 * s + 12], B[p + 16 * s], 0, 0, &B[B[J + 2]], B[J + 1]);
    for (u32 s = 0; s < nt && !Z.bfail; s++) for (u32 i = 0; i < B[p + 16 * s + 3] && !Z.bfail; i++) {
      const u32 k = B[p + 16 * s + 4] + 16 * i, t = reput(tag, B[k + 7], B[k + 6], 0, nt, &B[B[J + 2]], B[J + 1]);
      if (t != B[k + 6]) { B[k + 6] = t; B[k + 1] = tele(t, B[k]); B[k + 3] = Z.rest; }
    }
  }
}
static int iszero(u32 l) { const u64 n = l ? RL(l) : 0; const u32 k = (u32)(n >> 62); return !l || (k == 2 && iszero(na_(n)) && iszero(nb_(n))) || (k == 3 && iszero(nb_(n))); }
// Whether the level can be 0.
static int canbezero(u32 l) { const u64 n = l ? RL(l) : 0; const u32 k = (u32)(n >> 62); return !l || k == 1 || (k == 2 && canbezero(na_(n)) && canbezero(nb_(n))) || (k == 3 && canbezero(nb_(n))); }
AI int isproof(u32 sort) { return iszero(la_(ND(sort))); }
static u32 marks(u32 k, u32 nidx) {
  const u32 nf = B[k];
  u32 last = NONE;
  for (u32 j = 0; j < nf; j++) if (!isproof(B[B[k + 1] + 2 * j + 1])) last = j;
  if (last == NONE) return 0;
  const u32 w = room(nf + 1 + nidx);
  B[w + nf] = last;
  u32 r = B[k + 3];
  for (u32 i = nidx; i--; r = na_(ND(r))) B[w + nf + 1 + i] = nb_(ND(r));
  for (u32 j = 0; j < nf; j++) if (!isproof(B[B[k + 1] + 2 * j + 1])) {
    B[w + j] = 1;
    for (u32 i = 0; i < nidx; i++) { const u64 n = ND(B[w + nf + 1 + i]); if (kindof(n) == K_BVAR && la_(n) == nf - 1 - j) { B[w + j] = i + 1; break; } }
  }
  return w;
}
static u32 waydown(u32 t, u32 d, u32 n, u32 at) {
  if (spent(t)) return NONE;
  const u64 x = ND(t);
  const u32 k = kindof(x), m = MK(t);
  if (k == K_BVAR) return la_(x) >= d && la_(x) < d + n ? at : NONE;
  if (range(t) <= d || at >= MAXWAY || (!(m & WIDE) && !(m >> d & (n < 32 ? (1u << n) - 1 : NONE)))) return NONE;
  u32 part[3], parts = 0;
  if (k <= K_PI) { part[0] = na_(x); part[1] = nb_(x); parts = 2; }
  else if (k == K_LET) { const Triple l = letof(t); part[0] = l.a; part[1] = l.b; part[2] = l.c; parts = 3; }
  else if (k == K_PROJ) { part[0] = projof(t).c; parts = 1; }
  for (u32 i = 0; i < parts; i++) {
    Z.need[at] = i;
    const u32 r = waydown(part[i], d + ((k == K_LAM || k == K_PI) && i == 1) + (k == K_LET && i == 2), n, at + 1);
    if (r != NONE) return r;
  }
  return NONE;
}
static void recursors(void) {
  const u32 p = B[Z.q0 + 4], ng = Z.ninst + 1;
  u32 types = 0, own = 0, ctors = 0;
  for (u32 g = 0; g < ng; g++) types += g ? B[instcell(g - 1) + 3] : Z.nt0;
  const u32 X = B[Z.q0 + 16] = room(types + 1), Y = B[Z.q0 + 17] = room(ng + 1);
  types = 0;
  for (u32 g = 0; g < ng; g++) {
    const u32 G = g ? instcell(g - 1) : Z.q0;
    for (u32 s = 0; s < B[G + 3]; s++) B[X + ++types] = ctors += B[B[G + 4] + 16 * s + 3];
    if (!g) own = ctors;
    B[Y + g + 1] = types;
  }
  const u32 W = B[Z.q0 + 18] = room(own), prop = isproof(Z.sort0);
  u32 none = prop, c = 0;
  if (canbezero(la_(ND(Z.sort0)))) for (u32 s = 0; s < Z.nt0; s++) for (u32 i = 0; i < B[p + 16 * s + 3]; i++) { const u32 w = marks(B[p + 16 * s + 4] + 16 * i, B[p + 16 * s + 1]); B[W + c++] = w; if (w) none = 0; }
  for (u32 g = 0; g < Z.ninst; g++) if ((GC(B[B[instcell(g) + 4] + 11], 10) & 12) != 4) none = 0;
  u32 n = NONE, h = 0;
  if (GC(B[p + 11], 10) & 2) {
    for (u32 s = 0; s < Z.nt0 && n == NONE; s++) for (u32 i = 0; i < B[p + 16 * s + 3] && n == NONE; i++) {
      const u32 k = B[p + 16 * s + 4] + 16 * i;
      for (u32 j = 0; j < B[k] && n == NONE; j++) { Z.need[0] = s; Z.need[1] = i; Z.need[2] = j; n = waydown(B[B[k + 1] + 2 * j], j, Z.nt0, 3); }
    }
    if (n == NONE) { BFAIL("no field reads the block", p); return; }
    h = n;
  }
  for (u32 i = 0; i < h; i++) hintnum(Z.need[i]);
  hintnum(none);
}
// The class whose recursor has the name a: T.rec for a type T of the block, T0.rec_n for class n - 1 behind them.
static u32 classof(u32 a, u32 p, u32 T0) {
  const cell32 *c = nm + 4ull * a;
  const cell8 *x = nb + c[2];
  if (c[0] != 1 || c[3] < 3 || x[0] != 'r' || x[1] != 'e' || x[2] != 'c') return NONE;
  if (c[3] == 3) { for (u32 s = 0; s < Z.nt0; s++) if (GC(B[p + 16 * s + 11], 0) == c[1]) return s; return NONE; }
  u32 n = 0;
  for (u32 i = 4; i < c[3] && n < MAXMOTIVES; i++) n = 10 * n + x[i] - '0';
  return c[1] == T0 && n ? Z.nt0 + n - 1 : NONE;
}
// The recursors' types and rules: cell 19 of the block, hints in the order of Soulgem/Checker/Records/All.lean.
typedef struct { u32 g, y, W, CV, n, nty, nidx, k; } Class;
static Class Cls;
static struct { u32 names, np, nc, nb, T, X; } Rec;
static u32 hinted(u32 v) { hintnum(v); return v; }
static u32 recrow(u32 k) { return B[B[Z.q0 + 10] + 16 * k + 2]; }
// The types of the variables around the term compared, the outermost first.
enum { MAXBOUND = 1 << 18, FAR = 65535 };  // the mask of a term holds its variables below FAR
static u32 Bound[MAXBOUND], nbound;
static void entered(u32 t) { if (nbound < MAXBOUND) Bound[nbound] = t; nbound++; }
// Applies x to the arguments of t from number `from` to `to`.
static u32 onto(u32 x, u32 t, u32 from, u32 to) {
  headof(t);
  for (const u32 n = Z.argc; from < to; from++) x = pairnode(K_APP, x, nb_(ND(strip(t, n - 1 - from))));
  return x;
}
static int amongsorts(u32 h, u32 from, u32 to) { return kindof(ND(h)) == K_CONST && ci[la_(ND(h))] && cells(la_(ND(h)))[1] >= from && cells(la_(ND(h)))[1] <= to; }
AI u32 majorat(const cell32 *c) { return (u32)(c[8] + c[11] + c[12] + c[9]); }
// t with its head reduced as far as definitions, projections and recursions over constructors go.
static u32 opened(u32 t) {
  if (!seeking || Z.bfail || nbound >= FAR) return t;
  headof(t);
  charge(Z.argc);
  const u32 way = Z.way;
  Z.way = UNKEPT;
  u32 to = t;
  while (!spent(t)) {
    to = openhead(to, NOTERM, 0, 0);
    const u32 h = headof(to), n = Z.argc, rec = amongsorts(h, C_REC, C_REC);
    const cell32 *const c = rec ? cells(la_(ND(h))) : 0;
    if (Z.bfail || !(rec ? majorat(c) < n : kindof(ND(h)) == K_PROJ)) break;
    const u32 x = opened(rec ? nb_(ND(strip(to, n - 1 - majorat(c)))) : projof(h).c), f = headof(x), m = Z.argc;
    if (!amongsorts(f, C_CTOR, C_CTOR)) break;
    const u32 params = (u32)cells(la_(ND(f)))[8];
    if (rec) {
      u32 i = 0;
      while (i < c[7] && gr[4ull * (c[4] + i)] != la_(ND(f))) i++;
      if (i == c[7]) break;
      to = onto(onto(onto(blurred((u32)gr[4ull * (c[4] + i) + 2], 0, 0), to, 0, majorat(c) - (u32)c[9]), x, params, m), to, majorat(c) + 1, n);
    } else {
      if (params + projof(h).b >= m) break;
      to = onto(nb_(ND(strip(x, m - 1 - params - projof(h).b))), to, 0, n);
    }
  }
  Z.way = way;
  if (!Z.bfail) return to;
  Z.bfail = 0;
  return t;
}
// The kind of t if its head stands: a sort, a function type, a function, a variable, a type of the file or a constructor; else 0.
static u32 rigid(u32 t) {
  const u32 k = kindof(ND(t));
  if (k == K_SORT || k == K_PI || k == K_LAM) return k;
  const u32 h = headof(t);
  return kindof(ND(h)) == K_BVAR || amongsorts(h, C_TYPE, C_CTOR) ? kindof(ND(h)) : 0;
}
static u32 result(u32 t) { while (kindof(ND(t)) == K_PI) t = nb_(ND(t)); return t; }
static int notprop(u32 l, u32 names, u32 levels) {
  for (u32 v = 0; l < Z.lbase && v < ASSIGNMENTS; v++) if (valued(l, names, levels, v)) return 1;
  return 0;
}
static int large(u32 t, u32 names, u32 levels) {
  t = result(t);
  return kindof(ND(t)) == K_SORT && levels != SOMELEVELS && notprop(la_(ND(t)), names, levels);
}
// Whether recursor i cannot compute on a variable: not by eta, nor by K or a proof put for another.
static int waits(u32 i) {
  const cell32 *const c = cells(i);
  if (c[7] != 1) return 1;
  const u32 I = la_(ND(headof(result(STATED((u32)gr[4ull * c[4]])))));
  if (!ci[I] || cells(I)[1] != C_TYPE || !(cells(I)[10] & ISREC)) return 0;
  const u32 t = result(STATED(I));
  return kindof(ND(t)) == K_SORT && valued(la_(ND(t)), 0, 0, 0);
}
// Whether no rule reduces the head of the opened term t: a variable, a constant without equations, or a projection, recursion or lift of such a term.
static int neutral(u32 t) {
  const u32 h = headof(t), n = Z.argc, k = kindof(ND(h)), i = la_(ND(h));
  if (k == K_PROJ) return neutral(opened(projof(h).c));
  if (k != K_CONST || !ci[i]) return k == K_BVAR;
  if (ck[ci[i]] == D_AXIOM || ck[ci[i]] == 5) return 1;
  const u32 kind = cells(i)[1], at = kind == C_REC ? majorat(cells(i)) + 1 : kind == C_QUOT ? rank_(i, 0) : 0, o = lb_(ND(h));
  if (kind == C_QUOT && !at) return kindof(ND(result(STATED(i)))) == K_SORT;
  return at && at <= n && (kind == C_REC ? waits(i) : o != SOMELEVELS && notprop((u32)dw[o + 1], 0, 0)) && neutral(opened(nb_(ND(strip(t, n - at)))));
}
// For terms with standing heads and values in T, below c variables: 2 if two heads make them unequal; 1 if T may be a structure; 0 if proofs.
static int telling(u32 T, u32 c, u32 levels) {
  u32 n = 0;
  for (; kindof(ND(T)) == K_PI; n++) T = nb_(ND(T));
  charge(n);
  if (kindof(ND(T)) == K_SORT) return 2;
  const u64 h = ND(headof(T));
  const u32 i = la_(h);
  if (kindof(h) == K_BVAR) return i >= n && i - n < c && large(Bound[c - 1 - (i - n)], 0, 0) ? 2 : 0;
  if (kindof(h) != K_CONST || !ci[i] || cells(i)[1] != C_TYPE || !large(STATED(i), GC(ci[i] - 1, 5), levels ? levels : lb_(h))) return 0;
  return dw[cells(i)[4]] == 1 && !(cells(i)[10] & ISREC) ? 1 : 2;
}
static int told(u32 t) {
  const u32 k = rigid(t);
  const u64 h = ND(headof(t));
  if (nbound > MAXBOUND || !k || k == K_LAM) return 0;
  if (k == K_BVAR) return la_(h) < nbound ? telling(Bound[nbound - 1 - la_(h)], nbound - 1 - la_(h), 0) : 0;
  return k == K_CONST && cells(la_(h))[1] == C_CTOR ? telling(STATED(la_(h)), 0, lb_(h)) : 2;
}
// Whether a term equal to the opened term t has the same head and equal arguments.
static int stands(u32 t) { const int k = told(t); return k == 2 || (k && kindof(ND(headof(t))) == K_CONST); }
static int othersorts(u32 a, u32 b, u32 c) {
  const int own = c == NOTERM;
  if (a >= Z.lbase || b >= Z.lbase || (!own && c >= Z.base)) return 0;
  for (u32 v = 0; v < ASSIGNMENTS; v++) if (valued(a, own ? 0 : GC(ci[consts(c)] - 1, 5), own ? 0 : lb_(ND(c)), v) != valued(b, 0, 0, v)) return 1;
  return 0;
}
// g at frame e, as in `row`, against t.
static int clash(u32 g, u32 t, u32 e, u32 d, u32 s) {
  if ((g == t && s == 1) || !Z.walk || !--Z.walk) return 0;
  g = opened(g); t = opened(t);
  const u32 h = headof(g), n = Z.argc;
  u32 i = la_(ND(h));
  if (kindof(ND(h)) == K_BVAR && i >= d) {
    const u32 cut = frw(e, 7) >> 16;
    if (s) i += s - 1;
    else if (i - d < cut) i += frw(e, 7) & 0xffff;
    else if (i - d - cut >= frw(e, 1)) i = i - cut - frw(e, 1) + frw(e, 2);
    else {
      u32 y = frw(e, 0);
      for (u32 c = i - d - cut; c; c--) y = na_(ND(y));
      return !n && clash(nb_(ND(y)), t, e, 0, d + frw(e, 2) + 1);
    }
  }
  const u32 k = rigid(g), sure = told(t);
  if (k == K_LAM && kindof(ND(t)) == K_LAM) ;
  else if (k && k != K_BVAR && !rigid(t) && neutral(t)) return told(g) == 2;
  else if (!k || k == K_LAM || !sure) return 0;
  else if (k != rigid(t) || (k == K_BVAR && i != la_(ND(headof(t)))) || (k == K_CONST && consts(h) != consts(headof(t)))) return sure == 2;
  else if (k == K_BVAR && sure == 1) return 0;
  if (k == K_SORT) return othersorts(la_(ND(g)), la_(ND(t)), s ? NOTERM : frw(e, 4));
  if (k == K_PI || k == K_LAM) {
    if (clash(na_(ND(g)), na_(ND(t)), e, d, s)) return 1;
    entered(na_(ND(t)));
    const int r = clash(nb_(ND(g)), nb_(ND(t)), e, d + 1, s);
    nbound--;
    return r;
  }
  headof(t);
  if (n == Z.argc) for (; kindof(ND(g)) == K_APP; g = na_(ND(g)), t = na_(ND(t))) if (clash(nb_(ND(g)), nb_(ND(t)), e, d, s)) return 1;
  return 0;
}
// t must be a function type.
static u32 function(u32 t) {
  t = opened(t);
  if (seeking && !Z.bfail) clashing |= told(t) == 2 && rigid(t) != K_PI;
  return t;
}
// t must have variable i at its head.
static u32 leads_with(u32 t, u32 i) {
  t = opened(t);
  if (!seeking || Z.bfail) return t;
  if (kindof(ND(headof(t))) == K_BVAR) clashing |= told(t) == 2 && la_(ND(headof(t))) != i;
  else clashing |= told(t) == 2 || (neutral(t) && i < nbound && nbound <= MAXBOUND && telling(Bound[nbound - 1 - i], nbound - 1 - i, 0) == 2);
  return t;
}
// The last n arguments of t must be the variables from i on, the last one first.
static void ends(u32 t, u32 n, u32 i) { for (u32 j = 0; !Z.bfail && j < n && kindof(ND(t)) == K_APP; j++, t = na_(ND(t))) leads_with(nb_(ND(t)), i + j); }
static u32 variables(u32 t, u32 n, u32 i) {
  t = opened(t);
  if (seeking && stands(t)) ends(t, n, i);
  return strip(t, n);
}
static void rowhint(u32 g, u32 t, u32 e, u32 d) {
  if (!seeking) hintnum(row(g, t, e, d, 0, 0));
  else if (!Z.bfail) clashing |= clash(g, t, e, d, 0);
}
static u32 recframe(u32 w, u32 k, u32 sh, u32 c, u32 mv) {
  const u64 a = (u64)w << 32 | sh, b = KEY(M_FRAME, (u64)mv << 28 | (c == NOTERM ? 0 : c + 1) << 1 | (k != 0));
  u32 r = tabget(a, b);
  if (r != NONE) return r;
  r = frame(w, k, sh, Rec.names, c, mv);
  tabput(a, b, r);
  return r;
}
static Triple parts(u32 t, u32 k) {
  t = opened(t);
  const u64 n = ND(t);
  if (kindof(n) != k) {
    if (seeking && !Z.bfail && k == K_APP) clashing |= told(t) == 2;
    BFAIL(Differs, t);
    return (Triple){t, t, 0};
  }
  return (Triple){na_(n), nb_(n), 0};
}
static u32 atgroup(u32 name, u32 W, u32 CV) {
  if (kindof(ND(W)) != K_APP) return leafnode(K_CONST, name, lb_(ND(CV)));
  const u64 n = ND(W);
  return pairnode(K_APP, atgroup(name, na_(n), CV), nb_(n));
}
static Triple side(u32 k, u32 g, u32 t, u32 e, u32 n) {
  for (u32 i = 0; i < n && !Z.bfail; i++) { const Triple a = parts(g, K_PI); if (k == K_PI) t = function(t); const Triple b = parts(t, k); rowhint(a.a, b.a, e, i); entered(b.a); g = a.b; t = b.b; }
  return (Triple){g, t, 0};
}
static void sideargs(u32 g, u32 t, u32 e, u32 d, u32 n) {
  for (u32 i = 0; i < n && !Z.bfail; i++) { const Triple a = parts(g, K_APP), b = parts(t, K_APP); rowhint(a.b, b.b, e, d); g = a.a; t = b.a; }
}
static u32 major(const Class *C, u32 t, u32 d) {
  const u32 g = B[C->y + (C->g ? 12 : 0)];
  const u32 e = hinted(recframe(C->W, C->n, d, C->CV, 0)), T = hinted(atgroup(GC(B[C->y + 11], 0), C->W, C->CV)), e1 = hinted(recframe(C->W, 0, d + C->nidx, NOTERM, 0));
  t = side(K_PI, g, t, e, C->nidx).b;
  t = function(t);
  const Triple b = parts(t, K_PI);
  rowhint(T, variables(b.a, C->nidx, 0), e1, 0);
  entered(b.a);
  return b.b;
}
// The class of the recursive field f of constructor c.
static u32 classat(u32 c, u32 f) {
  const u32 v = B[f + 4] == 1 ? B[B[c + 4] + B[f + 5]] : B[f + 5] + 2 << 16 | B[f + 6];
  return B[B[Z.q0 + 17] + (v >> 16) - 1] + (v & 0xffff);
}
// Whether the levels of the constant c are not the parameters of the recursor.
static int otherparams(u32 c) {
  const u32 o = lb_(ND(c)), n = o && o != SOMELEVELS ? dw[o] : 0;
  if (o == SOMELEVELS) return 0;
  if (n != (Rec.names ? dw[Rec.names] : 0)) return 1;
  for (u32 i = 1; i <= n; i++) for (u32 v = 0; dw[o + i] < Z.lbase && v < ASSIGNMENTS; v++) if (valued(dw[o + i], 0, 0, v) != assigned(dw[Rec.names + i], v)) return 1;
  return 0;
}
// The value t, which is data, must be recursor k on a variable; whether its head is that recursor and its arguments can be read.
// If that recursion can compute, it gives its only minor premise.
static int calls(u32 t, u32 k) {
  const u32 r = GC(recrow(k), 0), f = headof(t), s = rigid(t), stays = (u32)waits(r);
  if (Z.bfail || !(s ? s != K_LAM : neutral(t))) return 0;
  if (stays ? kindof(ND(f)) == K_CONST && la_(ND(f)) == r && !otherparams(f) : s == K_BVAR && la_(ND(f)) == nbound - 1 - (Rec.np + Rec.nc + B[Rec.X + k])) return (int)stays;
  clashing = 1;
  return 0;
}
// Field x of a constructor, applied to its own arguments, is the last argument of t; in a type the motive of its class stands at the head.
static void hypothesis(u32 k, u32 c, u32 f, u32 t, u32 e, u32 x) {
  const u32 outer = nbound;
  hintnum(e);
  for (u32 i = 0; i < B[f] && !Z.bfail; i++) { if (k == K_PI) t = function(t); const Triple b = parts(t, k); rowhint(na_(ND(B[B[f + 1] + 4 * i])), b.a, e, i); entered(b.a); t = b.b; }
  t = k == K_PI ? leads_with(t, nbound - Rec.np - 1 - classat(c, f)) : opened(t);
  if (!seeking || (k == K_LAM ? calls(t, classat(c, f)) : stands(t))) {
    const Triple b = parts(t, K_APP);
    leads_with(variables(b.b, B[f], 0), x + B[f]);
    sideargs(B[f + 2], b.a, e, B[f], B[f + 7]);
    if (seeking && k == K_LAM) ends(strip(b.a, B[f + 7]), Rec.nb, nbound - Rec.nb);
  }
  nbound = outer;
}
static void minorpremise(const Class *C, u32 c, u32 mi) {
  u32 t = B[Rec.T + Rec.np + Rec.nc + mi], g = below(GC(B[c + 12], 6), C->n), h = 0;
  const u32 nf = B[c], up = Rec.nc + mi;
  nbound = Rec.np + up;
  const Triple end = side(K_PI, g, t, hinted(recframe(C->W, C->n, up, C->CV, 0)), nf);
  g = end.a; t = end.b;
  for (u32 j = 0; j < nf && !Z.bfail; j++) {
    const u32 f = B[B[c + 2] + j];
    if (!B[f + 4]) continue;
    t = function(t);
    const Triple b = parts(t, K_PI);
    hypothesis(K_PI, c, f, b.a, recframe(C->W, 0, up + nf - C->nty + h, NOTERM, j << 16 | (nf + h - j)), nf + h - j - 1);
    entered(b.a);
    t = b.b; h++;
  }
  if (Z.bfail) return;
  t = leads_with(t, up + nf + h - 1 - C->k);
  if (seeking && !stands(t)) return;
  const Triple b = parts(t, K_APP);
  sideargs(g, b.a, hinted(recframe(C->W, C->n, up + nf + h, C->CV, nf << 16 | h)), 0, C->nidx);
  const u32 K = hinted(atgroup(GC(B[c + 12], 0), C->W, C->CV)), e = hinted(recframe(C->W, 0, up + nf + h, NOTERM, 0));
  rowhint(K, variables(b.b, nf, h), e, 0);
}
static void rule(const Class *C, u32 c, u32 mi, u32 t) {
  const u32 nf = B[c];
  const u32 g = below(GC(B[c + 12], 6), C->n);
  nbound = 0;
  for (u32 i = 0; i < Rec.nb && !Z.bfail; i++) {
    const Triple b = parts(t, K_LAM);
    if (seeking) clashing |= clash(B[Rec.T + i], b.a, 0, 0, 1);
    entered(b.a);
    t = b.b;
  }
  t = side(K_LAM, g, t, hinted(recframe(C->W, C->n, Rec.nb - Rec.np, C->CV, 0)), nf).b;
  if (seeking && !large(B[Rec.T + Rec.np], 0, 0)) return;
  t = leads_with(t, nf + B[Rec.X + Rec.nc] - 1 - mi);
  for (u32 j = nf; j-- && !Z.bfail;) {
    const u32 f = B[B[c + 2] + j];
    if (!B[f + 4]) continue;
    if (seeking && !stands(t)) return;
    const Triple b = parts(t, K_APP);
    hypothesis(K_LAM, c, f, b.b, recframe(C->W, 0, Rec.nb + nf - Rec.np - C->nty, NOTERM, j << 16 | (nf - j)), nf - j - 1);
    t = b.a;
  }
  if (seeking) variables(t, nf, 0);
}
// The block with a type for each container (Soulgem/Checker/Blocks/FlatProg.lean): cell 20 of the block.
enum { L_ZERO, L_PARAM, L_SUCC, L_MAX, L_IMAX };
static u32 lventry(u32 k, u32 x, u32 y) {
  const u64 a = (u64)k << 60 | (u64)x << 30 | y, b = KEY(M_XF, Z.lvtag);
  u32 r = tabget(a, b);
  if (r != NONE) return r;
  if (Z.nlv == MAXLV) { BFAIL("levels of containers", x); return 0; }
  u32 *e = Z.lv[r = Z.nlv++], *p = Z.lv[x], *q = Z.lv[y];
  e[0] = k; e[1] = x; e[2] = y; e[3] = r; e[4] = 0; e[5] = 0; e[6] = k == L_PARAM;
  if (k == L_SUCC) { e[3] = p[3]; e[4] = p[4] + 1; e[5] = 1; e[6] = p[6]; }
  if (k >= L_MAX) { e[5] = q[5] || (k == L_MAX && p[5]); e[6] = p[6] || q[6]; }
  tabput(a, b, r);
  return r;
}
static u32 lvrow(u32 l) {
  const u64 a = (u64)7 << 60 | l, b = KEY(M_XF, Z.lvtag);
  u32 r = tabget(a, b), x = 0, y = 0, e = 0;
  if (r != NONE) return r;
  if (l) {
    const u64 n = RL(l);
    const u32 k = (u32)(n >> 62);
    if (k != 1) { x = lvrow(na_(n)); if (k) y = lvrow(nb_(n)); }
    e = k == 1 ? lventry(L_PARAM, na_(n), 0) : lventry(k ? k + 1 : L_SUCC, Z.lvid[x][1], k ? Z.lvid[y][1] : 0);
  }
  if (Z.nlvid == MAXLV) { BFAIL("levels of containers", l); return 0; }
  u32 *w = Z.lvid[r = Z.nlvid++];
  w[0] = l; w[1] = e; w[2] = x; w[3] = y;
  tabput(a, b, r);
  return r;
}
AI int lvpart(u32 t, u32 s) { return Z.lv[t][0] == L_MAX && (Z.lv[t][1] == s || Z.lv[t][2] == s); }
static u32 lvmax(u32 s, u32 t) {
  if (!t) return s;
  if (!s || lvpart(t, s)) return t;
  if (lvpart(s, t)) return s;
  if (Z.lv[s][3] == Z.lv[t][3]) return Z.lv[t][4] < Z.lv[s][4] ? s : t;
  return lventry(L_MAX, s, t);
}
static u32 lvput(u32 tag, u32 e, u32 u, const u32 *of, u32 n) {
  u32 r = tabget(e, KEY(M_XF, tag));
  if (r != NONE) return r;
  const u32 k = Z.lv[e][0], x = Z.lv[e][1], y = Z.lv[e][2];
  if (!Z.lv[e][6] || !n) r = e;
  else if (k == L_PARAM) { u32 i = 0; while (i < n && dw[u + i] != x) i++; if (i == n) { BFAIL("name of a level", x); return 0; } r = of[i]; }
  else {
    const u32 s = lvput(tag, x, u, of, n), t = k == L_SUCC ? 0 : lvput(tag, y, u, of, n);
    r = k == L_SUCC ? lventry(L_SUCC, s, 0) : k == L_MAX || Z.lv[t][5] ? lvmax(s, t) : !t || !s || s == 1 || s == t ? t : lventry(L_IMAX, s, t);
  }
  tabput(e, KEY(M_XF, tag), r);
  return r;
}
static void lvplaces(void) {
  for (u32 e = 0; e < Z.nlv; e++) Z.lvat[e] = NONE;
  for (u32 i = 0; i < Z.nlv; i++) {
    u64 best = ~0ull, low = 0;
    u32 b = 0, top = 0;
    for (u32 e = 0; e < Z.nlv; e++) if (Z.lvat[e] == NONE) {
      const u32 *a = Z.lv[e], k = a[0];
      const u32 x = k < L_SUCC ? a[1] : Z.lvat[a[1]], y = k < L_MAX ? 0 : Z.lvat[a[2]];
      if (x == NONE || y == NONE) continue;
      const u32 h = k < L_SUCC ? 0 : x > y ? x : y;
      const u64 u = (u64)h << 3 | k, v = (u64)x << 32 | y;
      if (u < best || (u == best && v < low)) { best = u; low = v; b = e; top = h; }
    }
    Z.lvat[b] = i; Z.lv[b][7] = top; Z.lvof[i] = b;
  }
}
typedef struct { u32 tag, mark, n; } Pairs;
static Pairs Pr;
static u32 pair(u32 t, u32 u, u32 root) {
  if (!root && !Pr.mark && t == u && !(MK(t) >> 31)) return 0;
  const u64 a = (u64)t << 32 | u, b = KEY(M_XF, Pr.tag), n = ND(t), m = ND(u);
  u32 r = tabget(a, b), c[3] = {0, 0, 0};
  if (r != NONE || Z.bfail) return r;
  const u32 k = kindof(n);
  const Triple p = k == K_PROJ ? projof(t) : (Triple){0, 0, 0};
  if (k == K_PROJ && Pr.mark && p.a == Pr.mark) c[0] = pair(p.c, u, 0);
  else if (k != kindof(m)) { BFAIL("a stored term at its levels", t); return 0; }
  else if (k <= K_PI) { c[0] = pair(na_(n), na_(m), 0); c[1] = pair(nb_(n), nb_(m), 0); }
  else if (k == K_LET) { const Triple x = letof(t), y = letof(u); c[0] = pair(x.a, y.a, 0); c[1] = pair(x.b, y.b, 0); c[2] = pair(x.c, y.c, 0); }
  else if (k == K_PROJ) c[0] = pair(p.c, projof(u).c, 0);
  else if (k == K_SORT) { c[0] = lvrow(la_(n)); c[1] = lvrow(la_(m)); }
  else if (k == K_CONST) {
    const u32 o = lb_(n), w = lb_(m), z = (u32)dw[o];
    if (la_(n) != la_(m) || dw[w] != z) { BFAIL("a constant at its levels", t); return 0; }
    c[0] = room(2 * z);
    for (u32 i = 0; i < z; i++) { B[c[0] + 2 * i] = lvrow((u32)dw[o + 1 + i]); B[c[0] + 2 * i + 1] = lvrow((u32)dw[w + 1 + i]); }
  }
  if (Pr.n == LISTMAX / 2) { BFAIL("pairs of terms", t); return 0; }
  u32 *e = Z.list + 8 * (r = Pr.n++);
  e[0] = t; e[1] = u; e[2] = c[0]; e[3] = c[1]; e[4] = c[2]; e[5] = e[6] = e[7] = 0;
  tabput(a, b, r);
  return r;
}
static u32 pairtable(void) { const u32 a = room(8 * Pr.n); for (u32 i = 0; i < 8 * Pr.n; i++) B[a + i] = Z.list[i]; return a; }
typedef struct { u32 tag, n, nt, first; const Target *T; const u32 *to; } Types;
static Types Ty;
static u32 typeof_(u32 t, u32 h, u32 c, u32 d, u32 n) {
  for (u32 i = Ty.first < n ? 0 : 1; i <= n; i++) {
    const Target *q = &Ty.T[i ? i - 1 : Ty.first];
    if (q->name == la_(ND(h)) && q->np <= c && lifted(q->x, strip(t, c - q->np), 0, d)) return i ? i - 1 : Ty.first;
  }
  return NONE;
}
static u32 types(u32 t, u32 d, u32 own) {
  const u64 n = ND(t);
  const u32 k = kindof(n);
  if (Z.bfail || k == K_SORT || k > K_PROJ) return t;
  if (k == K_BVAR) return la_(n) < d || Ty.to ? t : bvar(la_(n) + Ty.n);
  const u64 a = (u64)t << 32 | d, b = KEY(M_XF, Ty.tag + own);
  u32 r = tabget(a, b);
  if (r != NONE) return r;
  if (k == K_APP || k == K_CONST) {
    const u32 h = headof(t), c = Z.argc, p = kindof(ND(h)) == K_CONST ? typeof_(t, h, c, d, own ? Ty.nt : Ty.n) : NONE;
    if (p != NONE) {
      r = Ty.to ? lifts(Ty.to[p], d) : bvar(Ty.n - 1 - p + d);
      for (u32 i = c - Ty.T[p].np; i--;) r = pairnode(K_APP, r, types(nb_(ND(strip(t, i))), d, own || p >= Ty.nt));
      tabput(a, b, r);
      return r;
    }
  }
  if (k == K_CONST) r = t;
  else if (k <= K_PI) { const u32 f = types(na_(n), d, own), g = types(nb_(n), d + (k != K_APP), own); r = f == na_(n) && g == nb_(n) ? t : pairnode(k, f, g); }
  else if (k == K_LET) {
    const Triple l = letof(t);
    const u32 f = types(l.a, d, own), g = types(l.b, d, own), e = types(l.c, d + 1, own);
    r = f == l.a && g == l.b && e == l.c ? t : newtriple(K_LET, f, g, e);
  } else { const Triple l = projof(t); const u32 c = types(l.c, d, own); r = c == l.c ? t : newtriple(K_PROJ, l.a, l.b, c); }
  tabput(a, b, r);
  return r;
}
static u32 replaced(const Target *T, const u32 *to, u32 n, u32 nt, u32 first, u32 t) {
  Ty = (Types){Z.xftag + 1, n, nt, first, T, to};
  Z.xftag += 2;
  return types(t, 0, 0);
}
static u32 unmarked(u32 t, u32 mark, u32 tag) {
  const u64 n = ND(t), b = KEY(M_XF, tag);
  const u32 k = kindof(n);
  if (Z.bfail || (k >= K_BVAR && k != K_LET && k != K_PROJ)) return t;
  u32 r = tabget(t, b);
  if (r != NONE) return r;
  if (k <= K_PI) { const u32 f = unmarked(na_(n), mark, tag), g = unmarked(nb_(n), mark, tag); r = f == na_(n) && g == nb_(n) ? t : pairnode(k, f, g); }
  else if (k == K_LET) {
    const Triple l = letof(t);
    const u32 f = unmarked(l.a, mark, tag), g = unmarked(l.b, mark, tag), e = unmarked(l.c, mark, tag);
    r = f == l.a && g == l.b && e == l.c ? t : newtriple(K_LET, f, g, e);
  } else { const Triple l = projof(t); const u32 c = unmarked(l.c, mark, tag); r = l.a == mark ? c : c == l.c ? t : newtriple(K_PROJ, l.a, l.b, c); }
  tabput(t, b, r);
  return r;
}
static u32 fieldclass(u32 k, u32 j, u32 offs) {
  const u32 f = B[B[k + 2] + j];
  if (!B[f + 4]) return NONE;
  if (B[f + 4] == 2) return B[offs + B[f + 5] + 1] + B[f + 6];
  const u32 c = B[B[k + 4] + B[f + 5]];
  return B[offs + (c >> 16) - 1] + (c & 0xffff);
}
static u32 Last[3];
static u32 waytable(u32 k, u32 before) { const u32 a = room(before + k + 4) + before; B[a] = k; for (u32 i = 0; i < k; i++) B[a + 1 + i] = Z.need[i]; for (u32 i = 0; i < 3; i++) B[a + 1 + k + i] = Last[i]; return a; }
AI u32 partsof(u32 t, u32 *part) {
  const u64 x = ND(t);
  const u32 k = kindof(x);
  if (k <= K_PI) { part[0] = na_(x); part[1] = nb_(x); return 2; }
  if (k == K_LET) { const Triple l = letof(t); part[0] = l.a; part[1] = l.b; part[2] = l.c; return 3; }
  if (k == K_PROJ) { part[0] = projof(t).c; return 1; }
  return 0;
}
// Values that tell the levels u and v apart. Of the parameters that decide whether an imax is 0 each is 0 or not; in each case both levels are a maximum of sums of a parameter and a number.
static u32 lvparts(u32 e, u32 guard) {
  u32 *m = &Z.lvval[e];
  if (*m > guard) return 0;
  *m = 1 + guard;
  const u32 k = Z.lv[e][0], x = Z.lv[e][1], y = Z.lv[e][2];
  if (k == L_SUCC) lvparts(x, guard);
  if (k >= L_MAX) { lvparts(x, guard); lvparts(y, guard || (k == L_IMAX && !Z.lv[y][5])); }
  return 0;
}
static void lvvalues(void) {
  for (u32 e = 0; e < Z.nlv; e++) {
    const u32 k = Z.lv[e][0], x = Z.lvval[Z.lv[e][1]], y = Z.lvval[Z.lv[e][2]];
    if (k != L_PARAM) Z.lvval[e] = k == L_ZERO || (k == L_IMAX && !y) ? 0 : k == L_SUCC ? x + 1 : x < y ? y : x;
  }
}
enum { GUARDS = 12, LARGE = 1 << 20 };
static u32 Wapart, Wtag, Wvals;
static int othervalue(u32 u, u32 v) {
  u32 n = 0, g = 0, *par = Z.onWay;
  for (u32 e = 0; e < Z.nlv; e++) Z.lvval[e] = 0;
  lvparts(u, 0); lvparts(v, 0);
  for (u32 pass = 2; pass; pass--) for (u32 e = 0; e < Z.nlv; e++) if (Z.lv[e][0] == L_PARAM && Z.lvval[e] == pass) { par[n++] = e; g += pass == 2; }
  for (u32 e = 0; e < Z.nlv; e++) Z.lvval[e] = 0;
  const u32 cases = 1u << (g < GUARDS ? g : GUARDS);
  for (u32 c = 0; c < cases; c++) for (u32 large = 0; large <= n; large++) {
    if (large < g && large < GUARDS && c >> large & 1) continue;
    for (u32 i = 0; i < n; i++) Z.lvval[par[i]] = i < g ? !(i < GUARDS && c >> i & 1) : 0;
    if (large < n) Z.lvval[par[large]] = LARGE;
    lvvalues();
    if (Z.lvval[u] == Z.lvval[v]) continue;
    Wvals = room(1 + 2 * n);
    B[Wvals] = n;
    for (u32 i = 0; i < n; i++) { B[Wvals + 1 + 2 * i] = par[i]; B[Wvals + 2 + 2 * i] = Z.lvval[par[i]]; }
    return 1;
  }
  return 0;
}
static int otherlevel(u32 v, u32 w, u32 at) {
  Last[0] = lvrow(v); Last[1] = lvrow(w); Last[2] = at;
  const u32 a = Z.lvid[Last[0]][1], b = Z.lvid[Last[1]][1];
  return a != b && (!Wapart || othervalue(a, b));
}
static int textlike(u64 x) {
  if (kindof(x) != K_APP || kindof(ND(na_(x))) != K_APP) return 0;
  const u64 h = ND(na_(ND(na_(x))));
  return kindof(h) == K_CONST && nm[4ull * la_(h)] == 1 && nm[4ull * la_(h) + 3] == 11;
}
static u32 wayapart(u32 a, u32 b, u32 k) {
  if (a == b || spent(a) || k >= MAXWAY) return NONE;
  const u64 x = ND(a), y = ND(b), pair = (u64)a << 32 | b;
  const u32 j = kindof(x);
  u32 p[3], q[3];
  if (j != kindof(y)) return Wapart && ((j == K_STR && textlike(y)) || (kindof(y) == K_STR && textlike(x))) ? NONE : k;
  if (j == K_BVAR) return la_(x) != la_(y) ? k : NONE;
  if (j == K_SORT) return otherlevel(la_(x), la_(y), 0) ? k : NONE;
  if (j == K_CONST) {
    if (la_(x) != la_(y)) return k;
    for (u32 i = 0; i < dw[lb_(x)]; i++) if (otherlevel((u32)dw[lb_(x) + 1 + i], (u32)dw[lb_(y) + 1 + i], i)) return k;
    return NONE;
  }
  if (j == K_NAT || j == K_STR) {
    if (lb_(x) != lb_(y) || !lb_(x)) return k;
    for (u32 i = 0; i < lb_(x); i++) if (j == K_NAT ? ld[la_(x) + i] != ld[la_(y) + i] : nb[la_(x) + i] != nb[la_(y) + i]) { Last[2] = i; return k; }
    return NONE;
  }
  if (j == K_PROJ && (projof(a).a != projof(b).a || projof(a).b != projof(b).b)) return k;
  if (tabget(pair, KEY(M_XF, Wtag)) != NONE) return NONE;
  const u32 n = partsof(a, p);
  partsof(b, q);
  for (u32 i = 0; i < n; i++) { Z.need[k] = i; const u32 r = wayapart(p[i], q[i], k + 1); if (r != NONE) return r; }
  tabput(pair, KEY(M_XF, Wtag), 0);
  return NONE;
}
// Where the argument j of a container is a type of the container's block at arguments that stand before it: the way to a difference, with values of the levels.
static void selfway(u32 g, u32 Y) {
  const u32 J = instcell(g), N = B[J + 1];
  B[Y + 11] = room(N);
  for (u32 j = 0; j < N && !Z.bfail; j++) {
    const u32 t = B[B[Y + 1] + j], h = headof(t), n = Z.argc;
    if (kindof(ND(h)) != K_CONST || n > j) continue;
    for (u32 s = 0; s < B[J + 3]; s++) {
      const u32 row = B[J + 4] + 16 * s;
      if (GC(B[row + 11], 0) != la_(ND(h))) continue;
      Wvals = 0;
      for (u32 i = 0; i < 3; i++) Last[i] = 0;
      u32 at = n, k = wayapart(h, B[row + 13], 0);
      while (k == NONE && at) { at--; k = wayapart(nb_(ND(strip(t, n - 1 - at))), B[B[Y + 1] + at], 0); }
      if (k == NONE) { BFAIL("a container is an argument of itself", g); return; }
      const u32 w = waytable(k, 2) - 2;
      B[w] = at; B[w + 1] = Wvals;
      B[B[Y + 11] + j] = w;
    }
  }
}
static void selfvalues(u32 g, u32 Y) {
  for (u32 j = 0; j < B[instcell(g) + 1]; j++) {
    const u32 w = B[B[Y + 11] + j];
    if (!w) continue;
    for (u32 e = 0; e < Z.nlv; e++) Z.lvval[e] = 0;
    if (B[w + 1]) for (u32 i = 0; i < B[B[w + 1]]; i++) Z.lvval[B[B[w + 1] + 1 + 2 * i]] = B[B[w + 1] + 2 + 2 * i];
    lvvalues();
    const u32 W = B[w + 1] = room(Z.nlv);
    for (u32 e = 0; e < Z.nlv; e++) B[W + Z.lvat[e]] = Z.lvval[e];
  }
}
static u32 waytovar(u32 t, u32 d, u32 n, u32 k) {
  if (spent(t) || range(t) <= d || k >= MAXWAY) return NONE;
  const u64 x = ND(t);
  const u32 j = kindof(x);
  u32 p[3];
  if (j == K_BVAR) return la_(x) >= d && la_(x) < d + n ? k : NONE;
  const u32 m = partsof(t, p);
  for (u32 i = 0; i < m; i++) { Z.need[k] = i; const u32 r = waytovar(p[i], d + ((j == K_LAM || j == K_PI) && i) + (j == K_LET && i == 2), n, k + 1); if (r != NONE) return r; }
  return NONE;
}
typedef struct { u32 codes, k, offs, n, known; } Scan;
static Scan Sc;
static u32 scanned(u32 t, u32 d, u32 fun) {
  const u64 ka = (u64)t << 32 | d, n = ND(t);
  const u32 before = Sc.known, kind = kindof(n);
  u32 r = tabget(ka, KEY(M_SCAN, (u64)before << 1 | fun));
  if (Z.bfail) return 0;
  if (r != NONE) { Sc.known = Z.list[8 * r + 3]; return r; }
  u32 part[3] = {0, 0, 0}, group = 0, free = range(t) <= d || plain(t, Sc.k + d, Sc.k, Sc.codes);
  if (free) { if (fun && kind == K_APP) part[0] = scanned(na_(n), d, 1); }
  else switch (kind) {
    case K_APP: part[0] = scanned(na_(n), d, 1);
      if (!Z.bfail) group = Z.list[8 * part[0] + 7] >> 2;
      if (!group) part[1] = scanned(nb_(n), d, 0); break;
    case K_LAM: case K_PI: part[0] = scanned(na_(n), d, 0); part[1] = scanned(nb_(n), d + 1, 0); break;
    case K_BVAR: {
      const u32 p = B[Sc.codes + Sc.k - 1 - (la_(n) - d)] & 0xffff;
      while (p >= B[Sc.offs + part[0] + 1]) part[0]++;
      if (part[0] > Sc.known + 1) { BFAIL("order of the containers", t); return 0; }
      if (part[0] > Sc.known) Sc.known++;
      group = part[0];
      break;
    }
    case K_LET: { const Triple l = letof(t); part[0] = scanned(l.a, d, 0); part[1] = scanned(l.b, d, 0); part[2] = scanned(l.c, d + 1, 0); break; }
    case K_PROJ: part[0] = scanned(projof(t).c, d, 0); break;
  }
  if (Sc.n == LISTMAX / 2) BFAIL("terms of the constructors", t);
  if (Z.bfail) return 0;
  u32 *e = Z.list + 8 * (r = Sc.n++);
  e[0] = t; e[1] = d; e[2] = before; e[3] = Sc.known; e[4] = part[0]; e[5] = part[1]; e[6] = part[2]; e[7] = fun | !free << 1 | group << 2;
  tabput(ka, KEY(M_SCAN, (u64)before << 1 | fun), r);
  return r;
}
// If two containers are one, the first gets a mark.
static u32 marked(Target *T, u32 *To, u32 mark) {
  const u32 ng = Z.ninst, nt = Z.nt0, offs = Z.offs;
  u32 any = 0;
  for (u32 g = ng; g-- && !Z.bfail;) {
    const u32 J = instcell(g), o = B[offs + g + 1], n = B[J + 3], N = B[J + 1];
    u32 *A = Z.onWay, *settled = Z.onWay + N, v = Z.raw[o], change = 0;
    if (2 * N > MAXWAY) { BFAIL("parameters of a container", N); return 0; }
    for (u32 i = N; i--; v = na_(ND(v))) A[i] = nb_(ND(v));
    for (u32 l = 0; l < N; l++) settled[l] = 0;
    if (any) for (u32 pass = 0; pass < 2; pass++) for (u32 s = 0; s < n; s++) for (u32 i = 0, a = B[J + 4] + 16 * s; i < B[a + 3]; i++) for (u32 j = 0, k = B[a + 4] + 16 * i; j < B[k]; j++) {
      const u32 c = fieldclass(k, j, offs);
      if (c == NONE || c < nt) continue;
      const u64 x = ND(domain_(below(B[k + 7], j)));
      for (u32 l = 0; l < N; l++) {
        if (settled[l] || (!pass && (kindof(x) != K_BVAR || la_(x) != j + n + N - 1 - l))) continue;
        const u32 y = To[c] == Z.raw[c] ? A[l] : replaced(T + c, To + c, 1, 0, 0, A[l]);
        settled[l] = !pass;
        if (y != A[l]) { A[l] = y; change = 1; }
      }
    }
    for (u32 pass = 0; pass < 2 && !Z.bfail; pass++) {
      for (u32 s = 0; s < n; s++) { u32 w = B[B[J + 4] + 16 * s + 13]; for (u32 i = 0; i < N; i++) w = pairnode(K_APP, w, A[i]); To[o + s] = change || n > 1 ? w : Z.raw[o + s]; }
      if (pass) break;
      u32 h = g + 1, at = 0, best = 0;
      while (h < ng && !lifted(To[o], To[B[offs + h + 1]], 0, 0)) h++;
      if (h == ng || !N) break;
      for (u32 i = 0; i < N; i++) { const u32 k = kindof(ND(A[i])), w = k == K_LAM ? 3 : k == K_PI ? 2 : 1; if (w >= best) { best = w; at = i; } }
      const u64 x = ND(A[at]);
      A[at] = best > 1 ? pairnode(kindof(x), newtriple(K_PROJ, mark, g, na_(x)), nb_(x)) : newtriple(K_PROJ, mark, g, A[at]);
      change = any = 1;
    }
  }
  return any;
}
static u32 constructor(u32 k, const Target *T, u32 nc, u32 u, u32 marks) {
  if (!marks) return replaced(T, 0, nc, Z.nt0, NONE, u);
  u32 y = u;
  Ty = (Types){0, nc, Z.nt0, NONE, T, 0};
  for (u32 j = 0; j < B[k]; j++) {
    Ty.first = fieldclass(k, j, Z.offs); Ty.tag = Z.xftag + 1; Z.xftag += 2;
    Z.need[j] = types(domain_(y), j, 0);
    y = below(y, 1);
  }
  Ty.first = NONE; Ty.tag = Z.xftag + 1; Z.xftag += 2;
  u32 r = types(y, B[k], 0);
  for (u32 j = B[k]; j--;) r = pairnode(K_PI, Z.need[j], r);
  return r;
}
static void second(u32 mark) {
  const u32 q = Z.q0, np = Z.np0, nt = Z.nt0, ng = Z.ninst, nc = Z.nmot, V = room(nc), X = B[q + 20] = room(20), offs = Z.offs = room(ng + 2);
  u32 mk = 0;
  B[X + 1] = V; B[X] = q; B[X + 2] = B[q + 13];
  B[offs + 1] = nt;
  for (u32 g = 0; g < ng; g++) B[offs + g + 2] = B[offs + g + 1] + B[instcell(g) + 3];
  for (u32 s = 0; s < nt; s++) B[V + s] = B[B[q + 14] + np + s];
  if (ng) {
    const u32 f = B[X] = room(16), P = B[f + 4] = room(16 * nc), L = B[X + 3] = room(16 * ng), codes = B[f + 8] = room(np + nc), Q = B[q + 14] + np;
    if (nc > MAXTARGETS) { BFAIL("types of the second block", nc); return; }
    Z.lvtag = ++Z.xftag; Z.nlv = Z.nlvid = 0;
    lventry(L_ZERO, 0, 0); lventry(L_SUCC, 0, 0); lvrow(0);
    Target *T = Z.targets[5], *M = Z.targets[6];
    u32 *To = Z.raw + MAXMOTIVES;
    for (u32 p = 0; p < nc; p++) { const u32 v = p < nt ? B[V + p] : Z.raw[p], h = headof(v); To[p] = v; target(&T[p], consts(h), Z.argc, v, p); B[codes + np + p] = 1 << 16 | p; }
    mk = marked(T, To, mark);
    if (Z.bfail) return;
    u32 w = Z.sort0;
    for (u32 p = 0; p < nc; p++) { B[V + p] = To[p]; M[p] = T[p]; M[p].x = To[p]; w = pairnode(K_APP, w, To[p]); }
    const u32 F = B[X + 2] = frame(w, nc, 0, Z.plist, NOTERM, 0), puts = ++Z.xftag, own = ++Z.xftag, bare = ++Z.xftag;
    B[f] = B[q]; B[f + 1] = np; B[f + 2] = B[q + 2]; B[f + 3] = nc; B[f + 5] = B[q + 5];
    for (u32 g = 0; g <= ng && !Z.bfail; g++) {
      const u32 G = g ? instcell(g - 1) : q, o = B[offs + g], n = B[G + 3], N = B[G + 1], Y = g ? L + 16 * (g - 1) : 0, stored = ++Z.xftag, at = ++Z.xftag;
      u32 *A = Z.onWay, *H = Z.onWay + N;
      Pr = (Pairs){++Z.xftag, 0, 0};
      if (g) {
        levelsfrom(G);
        if (2 * N + n > MAXWAY) { BFAIL("parameters of a container", N); return; }
        const u32 y0 = B[Y] = room(N), y1 = B[Y + 1] = room(N), y2 = B[Y + 2] = room(N);
        B[Y + 3] = room(N);
        u32 v = To[o], x = Z.raw[o];
        for (u32 i = N; i--; v = na_(ND(v)), x = na_(ND(x))) { A[i] = B[y0 + i] = nb_(ND(v)); B[y1 + i] = nb_(ND(x)); B[y2 + i] = row(B[B[G + 2] + i], B[y1 + i], B[q + 13], 0, 0, 3); }
        B[Y + 4] = frame(To[o], N, 0, Z.plist, NOTERM, 0);
        for (u32 i = 0; i < N; i++) H[i] = bvar(N - 1 - i);
        for (u32 s = 0; s < n; s++) { u32 h = B[B[G + 4] + 16 * s + 13]; for (u32 i = 0; i < N; i++) h = pairnode(K_APP, h, H[i]); H[N + s] = h; }
      }
      for (u32 s = 0; s < n && !Z.bfail; s++) {
        const u32 a = B[G + 4] + 16 * s, b = P + 16 * (o + s), m = B[a + 3], C = B[b + 4] = room(16 * m);
        B[b + 1] = B[a + 1]; B[b + 3] = m;
        B[b] = g ? put(own, B[a], 0, B + Q, nt) : B[a];
        if (g) B[b + 9] = row(B[a], B[b], B[q + 13], 0, 0, 3);
        B[b + 2] = tele(B[b], B[b + 1]);
        for (u32 i = 0; i < m && !Z.bfail; i++) {
          const u32 c = B[a + 4] + 16 * i, k = C + 16 * i, rest = below(GC(B[c + 12], 6), N);
          u32 u = rest, r;
          B[k] = B[c];
          if (g) {
            const u32 e = B[k + 12] = reput(stored, B[c + 7], B[c + 6], 0, 0, H, N + n);
            B[k + 13] = pair(rest, e, 1);
            u = B[k + 7] = put(at, e, 0, A, N);
            B[k + 10] = row(e, u, B[Y + 4], 0, 0, 3);
            r = replaced(M, 0, nc, nt, NONE, u);
          } else {
            r = constructor(c, T, nc, rest, mk);
            if (mk) u = B[k + 7] = put(puts, r, 0, To, nc);
          }
          B[k + 14] = mk ? r : 0;
          B[k + 9] = row(r, u, F, 0, 0, 3);
          B[k + 6] = mk ? unmarked(r, mark, bare) : r;
          B[k + 1] = tele(B[k + 6], B[k]);
          B[k + 3] = Z.rest;
        }
      }
      if (g) { B[Y + 9] = pairtable(); B[Y + 10] = Pr.n; }
    }
    if (Z.bfail) return;
    if (mk) {
      Pr = (Pairs){++Z.xftag, mark, 0};
      for (u32 g = 0; g < ng; g++) { const u32 Y = L + 16 * g; for (u32 i = 0; i < B[instcell(g) + 1]; i++) if (B[B[Y] + i] != B[B[Y + 1] + i]) B[B[Y + 3] + i] = pair(B[B[Y] + i], B[B[Y + 1] + i], 1); }
      for (u32 p = 0; p < nc && !Z.bfail; p++) for (u32 i = 0; i < B[P + 16 * p + 3]; i++) {
        const u32 k = B[P + 16 * p + 4] + 16 * i;
        if (p < nt) B[k + 13] = pair(B[k + 7], below(GC(B[B[B[q + 4] + 16 * p + 4] + 16 * i + 12], 6), np), 1);
        if (B[k + 14] != B[k + 6]) B[k + 15] = pair(B[k + 14], B[k + 6], 1);
      }
      B[X + 15] = pairtable(); B[X + 16] = Pr.n;
      if (Z.bfail) return;
    }
    Z.q0 = f; Z.nt0 = nc; Z.ninst = 0;
    for (u32 s = 0; s < nc && !Z.bfail; s++) for (u32 k = P + 16 * s, j = 0; j < B[k + 1] && !Z.bfail; j++) B[B[k + 2] + 2 * j + 1] = sortof(B[B[k + 2] + 2 * j], np + j, 1);
    bindtypes(P, nc, codes, np, np);
    Z.minor = 0;
    forms(P, nc, codes, np + nc);
    Z.q0 = q; Z.nt0 = nt; Z.ninst = ng;
    if (Z.bfail) return;
    const u32 W = B[X + 8] = room(ng * (ng + 1)), N = B[X + 9] = room(3 * ng);
    for (u32 i = 0; i < 3; i++) Last[i] = 0;
    Wapart = 0; Wtag = ++Z.xftag;
    for (u32 g = 0; g < ng; g++) { B[W + g] = W + ng * (g + 1); B[N + g] = N + ng + 2 * g; }
    for (u32 g = 0; g < ng; g++) for (u32 h = g + 1; h < ng; h++) {
      const u32 k = wayapart(B[V + B[offs + g + 1]], B[V + B[offs + h + 1]], 0);
      if (k == NONE) { BFAIL("two containers are one", h); return; }
      B[B[W + g] + h] = waytable(k, 0);
    }
    for (u32 g = 0; g < ng; g++) {
      const u32 J = instcell(g);
      u32 k = NONE, j = 0;
      for (; j < B[J + 1] && (k = waytovar(B[B[J + 2] + j], 0, nt, 0)) == NONE; j++) {}
      if (k == NONE) { BFAIL("a container without the block", g); return; }
      B[B[N + g]] = j; B[B[N + g] + 1] = waytable(k, 0);
    }
    Wapart = 1; Wtag = ++Z.xftag;
    for (u32 g = 0; g < ng && !Z.bfail; g++) selfway(g, L + 16 * g);
    if (Z.bfail) return;
    u32 *tags = Z.onWay;
    for (u32 g = 0; g < ng && !Z.bfail; g++) {
      const u32 J = instcell(g), Y = L + 16 * g, u = GC(B[B[J + 4] + 11], 5), l = lb_(ND(B[J])), n = (u32)dw[u], z = B[Y + 9];
      if (n > MAXWAY / 2 || g >= MAXWAY / 2) { BFAIL("levels of a container", n); return; }
      B[Y + 7] = room(n); const u32 r = B[Y + 8] = room(n);
      for (u32 i = 0; i < n; i++) { B[r + i] = lvrow((u32)dw[l + 1 + i]); tags[MAXWAY / 2 + i] = Z.lvid[B[r + i]][1]; }
      tags[g] = ++Z.xftag;
      for (u32 e = 0; e < B[Y + 10] && !Z.bfail; e++) {
        const u32 a = z + 8 * e, k = kindof(ND(B[a]));
        const u32 at = k == K_CONST ? B[a + 2] : a + 2, m = k == K_CONST ? (u32)dw[lb_(ND(B[a]))] : k == K_SORT;
        for (u32 i = 0; i < m; i++) if (lvput(tags[g], Z.lvid[B[at + 2 * i]][1], u + 1, tags + MAXWAY / 2, n) != Z.lvid[B[at + 2 * i + 1]][1]) { BFAIL("a level put for a parameter", B[a]); return; }
      }
    }
    lvplaces();
    if (Z.bfail) return;
    const u32 lv = B[X + 10] = room(8 * Z.nlv), ids = B[X + 13] = room(4 * Z.nlvid);
    B[X + 11] = Z.nlv; B[X + 12] = Z.lvat[1]; B[X + 14] = Z.nlvid;
    for (u32 i = 0; i < Z.nlv; i++) {
      const u32 *e = Z.lv[Z.lvof[i]], a = lv + 8 * i, k = e[0];
      B[a] = k; B[a + 1] = k < L_SUCC ? e[1] : Z.lvat[e[1]]; B[a + 2] = k < L_MAX ? 0 : Z.lvat[e[2]]; B[a + 3] = e[7]; B[a + 4] = Z.lvat[e[3]]; B[a + 5] = e[4]; B[a + 6] = e[5]; B[a + 7] = e[6];
    }
    for (u32 i = 0; i < Z.nlvid; i++) { const u32 *e = Z.lvid[i], a = ids + 4 * i; B[a] = e[0]; B[a + 1] = Z.lvat[e[1]]; B[a + 2] = e[2]; B[a + 3] = e[3]; }
    for (u32 g = 0; g < ng; g++) selfvalues(g, L + 16 * g);
    if (mk) { const u32 p = B[X + 17] = room(2 * Z.nlv); for (u32 i = 0; i < Z.nlv; i++) B[p + i] = i; }
    for (u32 g = 0; g < ng; g++) {
      const u32 Y = L + 16 * g, u = GC(B[B[instcell(g) + 4] + 11], 5), n = (u32)dw[u], p = B[Y + 6] = room(2 * Z.nlv);
      for (u32 i = 0; i < n; i++) B[B[Y + 7] + i] = B[ids + 4 * B[B[Y + 8] + i] + 1];
      for (u32 i = 0; i < Z.nlv; i++) {
        const u32 e = Z.lvof[i], r = tabget(e, KEY(M_XF, tags[g]));
        B[p + i] = r == NONE ? Z.nlv : Z.lvat[r];
        if (Z.lv[e][0] == L_PARAM) { u32 j = 0; while (j < n && dw[u + 1 + j] != Z.lv[e][1]) j++; B[p + Z.nlv + i] = j; }
      }
    }
  }
  const u32 H0 = B[X + 18] = room(16 * Z.nheads);
  B[X + 19] = Z.nheads;
  for (u32 i = 0; i < Z.nheads; i++) for (u32 j = 0; j < 6; j++) B[H0 + 16 * i + j] = Z.heads[i][j];
  const u32 f = B[X], P = B[f + 4];
  u32 nk = 0, u = 0;
  for (u32 s = 0; s < nc; s++) nk += B[P + 16 * s + 3];
  const u32 R = B[X + 6] = room(nk), H = B[X + 7] = room(nk + 1);
  Sc = (Scan){B[f + 8], np + nc, offs, 0, 0};
  for (u32 s = 0; s < nc; s++) for (u32 i = 0; i < B[P + 16 * s + 3] && !Z.bfail; i++) { B[R + u] = scanned(B[B[P + 16 * s + 4] + 16 * i + (mk ? 14 : 6)], 0, 0); B[H + ++u] = Sc.known; }
  if (Z.bfail) return;
  if (Sc.known != ng) { BFAIL("a container that no field uses", Sc.known); return; }
  const u32 E = B[X + 4] = room(16 * Sc.n);
  B[X + 5] = Sc.n;
  for (u32 j = 0; j < Sc.n && !Z.bfail; j++) {
    const u32 *e = Z.list + 8 * j, a = E + 16 * j;
    for (u32 i = 0; i < 7; i++) B[a + i] = e[i];
    B[a + 7] = e[7] & 1 || (e[7] & 2 && kindof(ND(e[0])) == K_APP) ? headof(e[0]) : NOTERM;
    B[a + 9] = e[7] >> 1 & 1; B[a + 10] = e[7] >> 2;
    if (!(e[7] & 2)) B[a + 8] = misses(e[0], Sc.k + e[1], Sc.k, Sc.codes, 1);
    else if (e[7] >> 2 && kindof(ND(e[0])) == K_APP) B[a + 8] = misses(nb_(ND(e[0])), Sc.k + e[1], Sc.k, Sc.codes, (1 << 16) + nt);
  }
}
static u32 reclevels(u32 t, u32 tag) {
  const u64 n = ND(t);
  const u32 k = kindof(n);
  if (k == K_CONST) { const u32 r = (u32)ci[la_(n)]; return r > recrow(0) - Rec.nc && r - 1 < recrow(0) + Rec.nc && GC(r - 1, 1) == 4 && GC(r - 1, 5) == Rec.names ? lb_(n) : NONE; }
  if (k > K_PI && k != K_LET && k != K_PROJ) return NONE;
  if (tabget(t, KEY(M_XF, tag)) != NONE) return NONE;
  tabput(t, KEY(M_XF, tag), 0);
  if (k == K_PROJ) return reclevels(projof(t).c, tag);
  if (k == K_LET) { const Triple l = letof(t); u32 r = reclevels(l.a, tag); if (r == NONE) r = reclevels(l.b, tag); return r == NONE ? reclevels(l.c, tag) : r; }
  const u32 r = reclevels(na_(n), tag);
  return r == NONE ? reclevels(nb_(n), tag) : r;
}
// Whether a count or the name of a constructor in the record is not the one of the block.
static int miscounted(void) {
  const u32 q = Z.q0;
  for (u32 g = 0, k = 0; g <= Z.ninst; g++) {
    const u32 G = g ? instcell(g - 1) : q;
    for (u32 s = 0; s < B[G + 3]; s++, k++) {
      const u32 y = B[G + 4] + 16 * s, V = recrow(k), n = GC(V, 7);
      if (GC(V, 8) != Rec.np || GC(V, 9) != B[y + 1] || GC(V, 11) != Rec.nc || GC(V, 12) != B[Rec.X + Rec.nc] || (n && n != B[y + 3])) return 1;
      for (u32 i = 0; i < B[y + 3]; i++) {
        const u32 c = B[y + 4] + 16 * i;
        const cell32 *const r = gr + 4ull * (GC(V, 4) + i);
        if (n && (r[0] != GC(B[c + 12], 0) || r[1] != B[c])) return 1;
      }
    }
  }
  for (u32 s = 0; s < Z.nt0; s++) if (GC(B[B[q + 4] + 16 * s + 11], 7) != Rec.nc - Z.nt0) return 1;
  return 0;
}
static void recterms(void) {
  const u32 q = Z.q0, F = recrow(0), ng = Z.ninst + 1;
  Rec.names = GC(F, 5); Rec.np = Z.np0; Rec.nc = Z.nmot; Rec.X = B[q + 16];
  Rec.nb = Rec.np + Rec.nc + B[Rec.X + Rec.nc];
  if (seeking) clashing |= miscounted();
  const u32 A = B[q + 19] = room(4), H = B[A + 1] = room(ng);
  Rec.T = B[A] = room(Rec.nb);
  u32 t = GC(F, 6);
  nbound = 0;
  for (u32 i = 0; i < Rec.nb && !Z.bfail; i++) { const Triple b = parts(t, K_PI); B[Rec.T + i] = b.a; entered(b.a); t = b.b; }
  if (Z.bfail) return;
  u32 lr = NONE;
  const u32 tag = ++Z.xftag;
  for (u32 k = 0; k < Rec.nc && lr == NONE; k++) for (u32 i = 0; i < GC(recrow(k), 7) && lr == NONE; i++) lr = reclevels((u32)gr[4ull * (GC(recrow(k), 4) + i) + 2], tag);
  B[A + 2] = lr;
  for (t = B[Rec.T + Rec.np]; kindof(ND(t)) == K_PI;) t = nb_(ND(t));
  B[A + 3] = t;
  const u32 W0 = B[B[q + 14] + Rec.np];
  B[H] = leafnode(K_CONST, GC(B[B[q + 4] + 11], 0), B[q + 15]);
  for (u32 g = 1, first = Z.nt0; g < ng; first += B[instcell(g - 1) + 3], g++) B[H + g] = Z.raw[first];
  if (Z.bfail) return;
  nbound = 0;
  side(K_PI, GC(B[B[q + 4] + 11], 6), GC(F, 6), hinted(recframe(W0, 0, 0, NOTERM, 0)), Rec.np);
  for (u32 pass = 0; pass < 2; pass++) for (u32 g = 0, k = 0; g < ng; g++) {
    const u32 G = g ? instcell(g - 1) : q;
    for (u32 s = 0; s < B[G + 3] && !Z.bfail; s++, k++) {
      const u32 y = B[G + 4] + 16 * s, V = recrow(k), m = B[y + 4];
      Cls = (Class){g, y, g ? B[H + g] : W0, g ? B[G] : B[H], B[G + 1], Z.nt0 + (g ? B[G + 3] : 0), B[y + 1], k};
      if (g) for (u32 i = Cls.n, w = Cls.W; i--; w = na_(ND(w))) hintnum(row(B[B[G + 2] + i], nb_(ND(w)), B[q + 13], 0, 0, 3));
      if (!pass) {
        nbound = Rec.np + k;
        major(&Cls, B[Rec.T + Rec.np + k], k);
        for (u32 i = 0; i < B[y + 3] && !Z.bfail; i++) minorpremise(&Cls, m + 16 * i, B[Rec.X + k] + i);
      } else {
        nbound = Rec.nb;
        const u32 u = major(&Cls, below(GC(V, 6), Rec.nb), Rec.nb - Rec.np);
        leads_with(variables(u, Cls.nidx + 1, 0), Cls.nidx + Rec.nb - Rec.np - k);
        for (u32 i = 0; i < GC(V, 7) && !Z.bfail; i++) rule(&Cls, m + 16 * i, B[Rec.X + k] + i, (u32)gr[4ull * (GC(V, 4) + i) + 2]);
      }
    }
  }
}
static void fresh(void) {
  Z.bfail = 0; Z.bsn = 2; Z.walk = seeking ? ASKED : WALKS;
  Z.tabBits = 10; Z.tabUsed = 0; Z.tabHalf = 0;
  Z.tabStamp++;
}
static void fillblock(u32 at) {
  const u32 r = at - 1, T0 = GC(r, 0);
  fresh();
  Z.q0 = BLOCKAT;
  Z.bsn = 40;
  Z.nterms = Z.nhint = Z.nrow = Z.nframe = 0;
  Z.nenv = Z.nlsub = Z.nplev = 1; Z.nstk = Z.nlval = Z.nproj = 0;
  for (u32 k = 0; k < 40; k++) B[k] = 0;
  Z.np0 = COUNT(r, 8); Z.nt0 = dw[GC(r, 3)];
  Z.plist = GC(r, 5);
  u32 last = r;
  while (GC(last, 1) != 4) if (++last == GL(145)) { BFAIL("no recursor", T0); return; }
  const u32 firstRec = last;
  Z.theRec = GC(last, 6);
  Z.nmot = COUNT(last, 11);
  B[Z.q0] = GC(r, 5); B[Z.q0 + 1] = Z.np0; B[Z.q0 + 3] = Z.nt0;
  const u32 p = B[Z.q0 + 4] = room(16 * Z.nt0);
  links(p, Z.nt0, T0);
  const u32 P = B[Z.q0 + 2] = tele(GC(r, 6), Z.np0);
  if (Z.nt0 > MAXTARGETS / 2) { BFAIL("types", Z.nt0); return; }
  u32 m = below(Z.theRec, Z.np0);
  Z.sort0 = NONE;
  const u32 flags = GC(r, 10);
  for (u32 s = 0; s < Z.nt0 && !Z.bfail; s++, m = below(m, 1)) {
    const u32 k = p + 16 * s, ni = B[k + 1], U = GC(B[k + 11], 0);
    u32 y = STATED(U);
    for (u32 j = 0; j < Z.np0 && !Z.bfail; j++) { if (domain_(y) != B[P + 2 * j]) { B[k + 15] = 1; typedterm(domain_(y)); } y = below(y, 1); }
    u32 z = y, n = 0;
    while (n < ni && kindof(ND(z)) == K_PI) { z = nb_(ND(z)); n++; }
    if (n == ni && kindof(ND(z)) == K_SORT) { if (Z.sort0 == NONE) Z.sort0 = z; }
    else {
      typedterm(y);
      if (Z.sort0 == NONE) Z.sort0 = endsort(STATED(U), Z.np0 + ni);
      Xf *X = newxf(2, 0, 0, 0);
      segment(X, 0, s, NONE); segment(X, 1, Z.np0, 0);
      u32 d = domain_(m), a = room(ni);
      for (u32 j = 0; j < ni; j++) { B[a + j] = xf(X, domain_(d), j); d = below(d, 1); }
      y = Z.sort0;
      for (u32 j = ni; j--;) y = pairnode(K_PI, B[a + j], y);
    }
    B[k] = y;
    B[k + 2] = tele(y, ni);
    B[k + 5] = flags & 4 ? flags >> 6 & 1 : B[k + 3] == 1 && !ni && !(flags & 2);
  }
  B[Z.q0 + 5] = Z.sort0;
  if (Z.bfail) return;
  Z.anyFrame = frame(Z.sort0, 0, 0, Z.plist, NOTERM, 0);
  splits(Z.q0, 1);
  if (Z.bfail) return;
  for (u32 s = 0; s < Z.nt0; s++) target(&Z.tg[s], GC(B[p + 16 * s + 11], 0), Z.np0, B[B[Z.q0 + 14] + Z.np0 + s], Z.nt0 - 1 - s);
  for (u32 s = 0; s < Z.nt0 && !Z.bfail; s++) for (u32 i_ = 0; i_ < B[p + 16 * s + 3] && !Z.bfail; i_++) {
    const u32 k = B[p + 16 * s + 4] + 16 * i_;
    u32 y = GC(B[k + 12], 6);
    for (u32 j = 0; j < Z.np0; j++) { if (domain_(y) != B[P + 2 * j]) { B[k + 14] = 1; typedterm(domain_(y)); } y = below(y, 1); }
    B[k] = COUNT(B[k + 12], 12);
    B[k + 1] = tele(B[k + 6], B[k]);
    B[k + 3] = Z.rest;
  }
  Z.ninst = Z.twins = Z.nheads = 0;
  if (Z.nmot > Z.nt0) instances();
  if (Z.bfail) return;
  for (u32 j = 0; j < Z.np0; j++) B[P + 2 * j + 1] = sortof(B[P + 2 * j], j, 1);
  for (u32 s = 0; s < Z.nt0 && !Z.bfail; s++) { const u32 k = p + 16 * s; for (u32 j = 0; j < B[k + 1] && !Z.bfail; j++) B[B[k + 2] + 2 * j + 1] = sortof(B[B[k + 2] + 2 * j], Z.np0 + j, 1); }
  const u32 codes = B[Z.q0 + 8] = room(Z.np0 + Z.nt0);
  for (u32 s = 0; s < Z.nt0; s++) B[codes + Z.np0 + s] = 1 << 16 | s;
  bindtypes(p, Z.nt0, codes, Z.np0, Z.np0);
  const u32 d = Z.np0 + Z.nt0;
  Z.minor = 0;
  forms(p, Z.nt0, codes, d);
  for (u32 g = 0; g < Z.ninst && !Z.bfail; g++) container(g, codes, d);
  places(p, Z.nt0, d);
  for (u32 g = 0; g < Z.ninst && !Z.bfail; g++) places(B[instcell(g) + 4], B[instcell(g) + 3], d + B[instcell(g) + 3]);
  if (Z.bfail) return;
  // In the old format the eta flag is derived; a proposition has eta when its fields are proofs.
  if (!(flags & 4) && isproof(Z.sort0)) for (u32 s = 0; s < Z.nt0 && !Z.bfail; s++) if (B[p + 16 * s + 5]) {
    const u32 k = B[p + 16 * s + 4];
    for (u32 j = 0; j < B[k]; j++) if (!isproof(B[B[k + 1] + 2 * j + 1])) B[p + 16 * s + 5] = 0;
  }
  for (u32 s = 0; s < Z.nt0 && !Z.bfail; s++) if (B[p + 16 * s + 5]) {
    if (B[p + 16 * s + 3] != 1) { BFAIL("eta without one constructor", s); return; }
    const u32 k = B[p + 16 * s + 4], n = B[k], a = B[k + 15] = room(n);
    for (u32 j = 0; j < n; j++) B[a + j] = B[B[B[k + 2] + j] + 10];
  }
  if (Z.bfail) return;
  const u32 nr = B[Z.q0 + 9] = (u32)gd[8ull * GC(r, 13) + 9] - firstRec, R = B[Z.q0 + 10] = room(16 * nr);
  for (u32 k = 0; k < nr; k++) {
    const u32 j = classof(GC(firstRec + k, 0), p, T0);
    if (j >= nr || B[R + 16 * j + 2]) { BFAIL("name of a recursor", GC(firstRec + k, 0)); return; }
    B[R + 16 * j + 2] = firstRec + k;
  }
  second(GC(B[R + 2], 0));
  for (u32 g = 0; g < Z.ninst && !Z.bfail; g++) listterms(instcell(g));
  if (!Z.bfail) listterms(Z.q0);
  if (!Z.bfail) needlist();
  if (Z.bfail) return;
  notes();
  B[6] = Z.q0;
  if (!Z.bfail) recursors();
  if (!Z.bfail) recterms();
  if (Z.bfail == Differs) Z.bfail = 0;
  B[5] = room(Z.nhint);
  for (u32 i = 0; i < Z.nhint; i++) B[B[5] + i] = Z.hint[i];
  B[7] = at;
}
static void unplan(u32 to) {
  Z.nplan = Z.atPlan = Z.cellAt = Z.rowAt = Z.frameAt = Z.nstage = Z.nnew = Z.nlevel = 0;
  Z.base = (u32)GL(37); Z.lbase = (u32)GL(35); Z.runEnd = to;
}
// A block that fails alone has failed; behind another it may lack room and gets its own plan.
void planrun(u32 from, u32 to) {
  unplan(to);
  u32 b = from;
  while (b < to && ck[b] != D_IND) b++;
  if (b < to) for (u32 l = Z.lbase; l < GL(FURTHER); l++) { const u64 n = rl[l]; newlevel((u32)(n >> 62), na_(n), nb_(n)); }
  for (u32 r = from; r < to && Z.nplan < MAXPLAN; r++) if (ck[r] == D_IND) {
    const u32 stage = Z.nstage, new = Z.nnew, level = Z.nlevel;
    fillblock(r);
    if (Z.bfail) { Z.nstage = stage; Z.nnew = new; Z.nlevel = level; break; }
    Z.plan[Z.nplan++] = (Plan){r, Z.cellAt, Z.bsn, Z.rowAt, Z.nrow, Z.frameAt, Z.nframe};
    Z.cellAt += Z.bsn; Z.rowAt += Z.nrow; Z.frameAt += Z.nframe;
  }
  if (Z.nstage) op_nodes();
}
static void store(const Plan *p) {
  Z.cellAt = p->cellAt;
  W_bclear();
  for (u32 i = 0; i < p->nframe; i++) { const u32 *f = Z.frame[p->frameAt + i]; W_benv(f[0], f[1], f[2], f[3], f[4], f[5]); }
  for (u32 i = 0; i < p->nrow; i++) { const Row *w = Z.row + p->rowAt + i; W_bcmp(w->g, w->t, (u64)w->e << 32 | w->d << 17 | w->s << 2 | w->x, w->p, w->q, w->r, w->note); }
  for (u32 i = 0; i < p->ncell; i++) W_note(1, i, B[i]);
  for (u32 i = 0; i < B[1]; i++) W_note(2, B[B[2] + 4 * i], i);
}
// Whether a part of t, which should have type T, has another type. The proved check has no room for a variable at FAR.
static void misfits(u32 T, u32 t) {
  const u32 outer = nbound;
  if (spent(t)) return;
  for (; T = opened(T), kindof(ND(t)) == K_LAM && kindof(ND(T)) == K_PI; t = nb_(ND(t)), T = nb_(ND(T))) {
    clashing |= clash(na_(ND(T)), na_(ND(t)), 0, 0, 1);
    entered(na_(ND(t)));
  }
  const u32 h = headof(t), i = la_(ND(h));
  u32 F = kindof(ND(h)) == K_BVAR && i < nbound && nbound <= MAXBOUND ? lifts(Bound[nbound - 1 - i], i + 1) : kindof(ND(h)) == K_CONST && ci[i] ? blurred(STATED(i), 0, 0) : NONE;
  for (u32 n = Z.argc; F != NONE && n-- && !Z.bfail && !clashing;) {
    static u32 a;
    F = opened(F);
    if (kindof(ND(F)) != K_PI) F = NONE;
    else { misfits(na_(ND(F)), nb_(ND(strip(t, n)))); a = nb_(ND(strip(t, n))); F = put(++Z.xftag, nb_(ND(F)), 0, &a, 1); }
  }
  if (F != NONE && !Z.bfail) clashing |= clash(F, T, 0, 0, 1);
  nbound = outer;
}
int clashes(u32 r, u32 T, u32 t) {
  static u32 used;  // steps of all comparisons of a process
  const u32 end = Z.runEnd;
  if (used >= ASKED) return 0;
  unplan(end);
  seeking = 1; clashing = 0;
  if (ck[r] == D_IND) fillblock(r);
  else if (t != NONE) { fresh(); nbound = 0; misfits(T, t); }
  seeking = 0;
  used += ASKED - Z.walk;
  unplan(end);
  return clashing;
}
static void outside(u32 at) {
  const u32 p = B[Z.q0 + 4], nt = B[Z.q0 + 3];
  for (u32 s = 0; s < nt; s++) for (u32 i = 0; i <= B[p + 16 * s + 3]; i++) {
    W_note(1, 8, s); W_note(1, 9, i);
    if (route(GC(B[i ? B[p + 16 * s + 4] + 16 * i - 4 : p + 16 * s + 11], 6), at)) return;
  }
}
// Whether a field surely lies in a universe above that of its type, which only `isImpredicative` allows.
int outgrown(u32 r) {
  u32 t = (u32)ct[r];
  while (kindof(nd[t]) == K_PI) t = nb_(nd[t]);
  if (Z.atPlan >= Z.nplan || Z.plan[Z.atPlan].row != r || kindof(nd[t]) != K_SORT || GC(r - 1, 10) & 1 << 3) return 0;
  const u32 p = B[Z.q0 + 4];
  for (u32 s = 0; s < B[Z.q0 + 3]; s++) for (u32 i = 0; i < B[p + 16 * s + 3]; i++) {
    const u32 k = B[p + 16 * s + 4] + 16 * i;
    for (u32 j = 0; j < B[k]; j++) for (u32 v = 0; v < ASSIGNMENTS; v++)
      if (valued(la_(nd[B[B[k + 1] + 2 * j + 1]]), 0, 0, v) > valued(la_(nd[t]), 0, 0, v)) return 1;
  }
  return 0;
}
// Whether the text has a term or a level in two rows. The plan compares numbers and would take them for two things.
enum { OFLEVEL = 1u << 31, TWINBITS = 23 };
// Whether the word of a term says all about it; a number below 2^31 has no limbs.
static int plainword(u64 n) { return kindof(n) < K_CONST || (kindof(n) == K_NAT && !lb_(n)); }
static u64 stirred(u64 h, u64 x) { h = (h ^ x) * K1; return h ^ h >> 29; }
static const cell32 *triple(u32 t, u32 k) { return (k == K_LET ? t & WINTAG ? wt : lt : t & WINTAG ? jw : jt) + 3ull * la_(nd[t]); }
static u32 itemof(u32 k, u32 at, u32 i) { return k == K_CONST ? (u32)dw[at + 1 + i] : k == K_NAT ? (u32)ld[at + i] : (u32)nb[at + i]; }
static u64 content(u32 t) {
  if (t & OFLEVEL) return stirred(1, rl[t ^ OFLEVEL]);
  const u64 n = nd[t];
  const u32 k = kindof(n), at = k == K_CONST ? lb_(n) : la_(n), len = k == K_CONST ? (u32)dw[at] : k > K_PROJ ? lb_(n) : 0;
  if (plainword(n)) return stirred(0, n);
  u64 h = stirred(k, k == K_CONST ? la_(n) : len);
  if (k == K_LET || k == K_PROJ) for (u32 i = 0; i < 3; i++) h = stirred(h, triple(t, k)[i]);
  for (u32 i = 0; i < len; i++) h = stirred(h, itemof(k, at, i));
  return h;
}
static int alikerows(u32 s, u32 t) {
  if ((s ^ t) & OFLEVEL) return 0;
  if (t & OFLEVEL) return rl[s ^ OFLEVEL] == rl[t ^ OFLEVEL];
  const u64 m = nd[s], n = nd[t];
  const u32 k = kindof(n);
  if (k != kindof(m) || plainword(m) || plainword(n)) return m == n;
  if (k == K_LET || k == K_PROJ) { const cell32 *p = triple(s, k), *q = triple(t, k); return p[0] == q[0] && p[1] == q[1] && p[2] == q[2]; }
  const u32 a = k == K_CONST ? lb_(m) : la_(m), b = k == K_CONST ? lb_(n) : la_(n), len = k == K_CONST ? (u32)dw[b] : lb_(n);
  if (k == K_CONST ? la_(m) != la_(n) || dw[a] != len : lb_(m) != len) return 0;
  for (u32 i = 0; i < len; i++) if (itemof(k, a, i) != itemof(k, b, i)) return 0;
  return 1;
}
int doubled(u32 run) {
  const u32 from[3] = {0, WINTAG, OFLEVEL | 1}, to[3] = {(u32)(GL(36) - st[MADE]), WINTAG + (u32)(pt[5ull * run] - pt[5ull * run - 5]), OFLEVEL | (u32)GL(157)};
  const u64 rows = (u64)to[0] + (to[1] - WINTAG) + (to[2] ^ OFLEVEL);
  const u32 parts = (u32)(rows >> (TWINBITS - 1)) + 1;
  u32 bits = 10;
  while (bits < TWINBITS && rows >> (bits - 1)) bits++;
  u32 *const slot = Z.visit;
  for (u32 part = 0; part < parts; part++) {
    for (u32 i = 0; i < 1u << bits; i++) slot[i] = NONE;
    for (u32 z = 0; z < 3; z++) for (u32 t = from[z]; t < to[z]; t++) {
      if (!(t & OFLEVEL) && !nd[t]) continue;
      const u64 h = content(t);
      if ((h >> 32) * parts >> 32 != part) continue;
      u32 s = (u32)h & ((1u << bits) - 1);
      for (; slot[s] != NONE; s = (s + 1) & ((1u << bits) - 1)) if (alikerows(slot[s], t)) return 1;
      slot[s] = t;
    }
  }
  return 0;
}
int block(u32 r) {
  nblocks++;
  inblock = 1;
  while (Z.atPlan < Z.nplan && Z.plan[Z.atPlan].row < r) Z.atPlan++;
  if (Z.atPlan == Z.nplan || Z.plan[Z.atPlan].row != r) {
    planrun(r, Z.runEnd); forget();
  }
  if (!Z.nplan) { inblock = 0; blksay(r, Z.bfail, Z.bfailAt); return 0; }
  store(Z.plan + Z.atPlan);
  if (co[r]) outside(r);
  op_block();
  inblock = 0;
  npassed++;
  return 1;
}
