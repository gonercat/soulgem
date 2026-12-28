/-! The search: which rule to try for two values. -/

namespace Soulgem.Search

def steps : String := r#"
// Decides which rule to try, over the columns of R. It reads facts, calls operations, and writes nothing but its own block of memory.

enum { NO, YES, OPEN, NODEF };
static void ask(u32 a, u32 b) {
  if (conv(a, b) || isasked(a, b)) return;
  if (LOW->nasked > ASKSLOTS / 2) { LOW->lost = 1; for (u32 i = 0; i < ASKSLOTS; i++) LOW->asked[i] = 0; LOW->nasked = 0; }
  u64 k = pairkey(a, b);
  u32 s = (u32)(k * K1 >> 50);
  while (LOW->asked[s]) s = (s + 1) & (ASKSLOTS - 1);
  LOW->asked[s] = k;
  LOW->nasked++;
}
// They lie in LOW, one behind the other: a store through a pointer may not go to the stack.
static Two *two(u32 a, u32 b) {
  if (LOW->ntwo == TWOS) W_mark(0);
  Two *g = &LOW->two[LOW->ntwo++];
  *g = (Two){0, {a, b}};
  return g;
}
inline int leave(int r) { LOW->ntwo--; return r; }
inline int reducible(u32 v) { u32 k = KIND(v); return k >= V_CAPP && k < V_TYLAM; }
// The first KEPTS places written are listed, so that `clear` need not go over the tables.
inline void keep(u32 at) { if (LOW->kept > KEPTS) return; if (LOW->kept < KEPTS) LOW->kepts[LOW->kept] = at; LOW->kept++; }
inline void failedpair(u32 no, u64 key) { LOW->nok[no] = key; keep(no); }
inline u32 stillat(u32 v, u32 how) { return (how == GO_CORE ? STILLSLOTS : 0) + (v & (STILLSLOTS - 1)); }
// The last pair noted by a reduction is final if `never` holds: the rule for K then keeps its results.
enum { TOLD = 4, NEVERDEEP = 6, GO_FINAL = 16 };
static u32 slowgo(Two *g, u32 side, u32 how) {
  if (!g->k) {
    if (g->s[0] == g->s[1]) return g->s[side];
    if (!(g->k = (u32)W_eqpush(g->s[0], g->s[1]))) return 0;
  }
  u64 sure = 0;
  for (u32 told = 0, final = 0;;) {
    const u32 r = (u32)W_eqgo(g->k, side, how + final), a = (u32)st[GAP], b = (u32)st[GAP + 1];
    final = 0;
    if (r) g->s[side] = r;
    if (LIKELY(!a)) return r;
    if (isasked(a, b)) {
      if (sure == pairkey(a, b)) { sure = 0; final = GO_FINAL; continue; }
      if (told++ == TOLD || !never(a, b, NEVERDEEP)) return r;
      sure = pairkey(a, b);  // `never` may clear the noted pair.
      continue;
    }
    ask(a, b);
    if (r && how > GO_WHNF) { if (how > GO_DELTA) return r; how = GO_CHEAP; }
  }
}
inline u32 go(Two *g, u32 side, u32 how) {
  const u32 v = g->s[side];
  if (!reducible(v) || (how == GO_WHNF ? FULL(v) == v && !st[NOTED] : (KIND(v) == V_CAPP && !rank_((u32)VA(v), 0)) || LOW->still[stillat(v, how)] == v)) return v;
  if (slowgo(g, side, how) && how != GO_WHNF) { const u32 s = stillat(g->s[side], how); LOW->still[s] = g->s[side]; keep(NOKSLOTS + s); }
  return g->s[side];
}
inline u32 unfold(Two *g, u32 side, u32 how) { slowgo(g, side, how); return g->s[side]; }
inline int done(const Two *g) { return !g->k || W_eqclose(g->k); }
enum { PROOF, BIND, EXT, STRUCT, ONE };
inline u32 pairop(int op, u32 a, u32 b) {
  return (u32)(op == PROOF ? W_eqproof(a, b) : op == BIND ? W_eqbind(a, b) : op == EXT ? W_eqext(a, b) : op == STRUCT ? W_eqstruct(a, b) : W_eqone(a, b));
}
static u32 waited(int op, u32 a, u32 b) {
  for (;;) {
    const u32 x = (u32)st[GAP], y = (u32)st[GAP + 1];
    if (!x || isasked(x, y)) return 0;
    ask(x, y);
    const u32 r = pairop(op, a, b);
    if (r) return r;
  }
}
inline u32 onpair(int op, u32 a, u32 b) { const u32 r = pairop(op, a, b); return r || !st[GAP] ? r : waited(op, a, b); }
inline int proofs2(u32 a, u32 b) { return onpair(PROOF, a, b) != 0; }

inline u32 delta(u32 v) { return KIND(v) == V_CAPP && ck[rowof((u32)VA(v))] == D_DEF ? (u32)VA(v) : NONE; }
static u64 projlook(u32 a) {
  u32 t = (u32)cp[rowof(a)] - 1, n = 0;
  while (nd[t] >> 62 == K_LAM) t = nb_(nd[t]), n++;
  if (!n || kindof(nd[t]) != K_PROJ) return 0;
  const u32 of = projpart(t, 2);
  return kindof(nd[of]) == K_BVAR && !la_(nd[of]) ? (u64)t << 32 | n : 0;
}
inline u64 projfn(u32 a) {
  u64 *k = &LOW->projfn[2 * (a & (DATASLOTS / 2 - 1))];
  if (*k != a + 1ull) { k[0] = a + 1ull; k[1] = projlook(a); }
  return k[1];
}
inline u64 skipped(u32 a, u32 n) { return KIND(a) == V_CAPP && n ? pr[rowof((u32)VA(a))] & P_ARGS : 0; }
static int convargs(u32 a, u32 b) {
  u32 n = NARGS(a);
  u64 m = skipped(a, n);
  for (u32 i = 0; i < n; i++, m >>= 1) if (!(m & 1) && !conv(arg(a, i), arg(b, i))) return 0;
  return 1;
}
static int convargslast(u32 a, u32 b) {
  u32 n = NARGS(a);
  u64 m = skipped(a, n);
  for (u32 i = n; i-- > 0;) if (!(i < 48 && m >> i & 1) && !conv(arg(a, i), arg(b, i))) return 0;
  return 1;
}
inline int cong(u32 a, u32 b) { return W_eqcong(a, b) != 0; }
static int prove(u32 k) {
  if (!k) return 0;
  for (u32 i = 0, n = pairs(k); i < n; i++) {
    u32 a = goalpair(k, i, 0), b = goalpair(k, i, 1);
    if ((a != b || KIND(a) == V_TYLAM) && !conv(a, b)) { W_eqclose(k); return 0; }
  }
  return W_eqclose(k) != 0;
}
static int binder(u32 a, u32 b) {
  if (KIND(a) == KIND(b) && KIND(a) != V_TYLAM && VA(a) == VA(b) && VB(a) == VB(b) && convargs(a, b) && cong(a, b)) return 1;
  return prove(onpair(BIND, a, b));
}
static int ext(u32 a, u32 b) { return prove(onpair(EXT, a, b)); }

static u32 structname(u32 a) {
  if (!TYPEOF(a)) { proofs2(a, a); if (!TYPEOF(a)) return NONE; }
  u32 T = TYPEOF(a);
  if (reducible(T)) {
    Two *g = two(T, BLANK);
    T = go(g, 0, GO_WHNF);
    done(g);
    leave(0);
  }
  return KIND(T) == V_CAPP && isstruct((u32)VA(T)) ? (u32)VA(T) : NONE;
}
static int onestruct(u32 a, u32 b) { const u32 s = structname(a); return s != NONE && structname(b) == s; }
// At most one element: every field is a proof or of such a type. (T, T) in nok: T is not.
static int unit(u32 a, u32 b) {
  u32 k, no = NONE;
  u64 key = 0;
  if (same(a, b) || (!noproof(a) && proofs2(a, b))) return 1;
  if (onestruct(a, b)) {
    key = pairkey(TYPEOF(a), TYPEOF(a)); no = (u32)(key * K1 >> 48);
    if (LOW->nok[no] == key) return 0;
    k = (u32)(KIND(a) == V_VAR && KIND(b) == V_VAR ? onpair(STRUCT, a, b) : onpair(ONE, a, b));
  } else k = onpair(EXT, a, b);
  if (!k) return 0;
  for (u32 i = 1, n = pairs(k); i < n; i++) if (!unit(goalpair(k, i, 0), goalpair(k, i, 1))) {
    W_eqclose(k);
    if (no != NONE && TYPEOF(a) == TYPEOF(b)) failedpair(no, key);
    return 0;
  }
  return prove(k);
}
static int etastruct(u32 a, u32 b) {
  if (KIND(b) != V_CAPP) return 0;
  const u32 *c = cells((u32)VA(b));
  if (c[1] != C_CTOR || !isstruct((u32)c[3])) return 0;
  if (NARGS(b) < c[8] + c[12]) return ext(a, b);
  return onestruct(a, b) && prove(onpair(STRUCT, a, b));
}
static int etarec(u32 a, u32 b) {
  if (KIND(b) != V_CAPP) return 0;
  const u32 *c = cells((u32)VA(b));
  if (c[1] != C_REC || NARGS(b) >= c[8] + c[9] + c[11] + c[12] + 1) return 0;
  return rank_((u32)VA(b), 3) & 3 && ext(a, b);
}
static int eta(u32 a, u32 b) {
  if (KIND(a) != V_LAM) return etarec(a, b);
  return KIND(b) != V_LAM && ext(a, b);
}
inline int quick(u32 a, u32 b) {
  if (a == b) return YES;
  u32 k = KIND(a), l = KIND(b);
  if (k != l) return ispi(a) && ispi(b) ? binder(a, b) : OPEN;
  if (k > V_BYTES) return k == V_LAM || ispi(a) ? binder(a, b) : OPEN;
  if (k == V_LIT && VB(a) && VB(b)) return cong(a, b);
  return (k == V_STR || k == V_BYTES) && VB(a) == VB(b) && cong(a, b);
}
// Abbreviations unfold first, then the greater height, opaque hints last.
inline u64 weight(u32 a) { const u32 h = (u32)cells(a)[2]; return h == 1 ? 1ull << 33 : h ? h - 1ull : 0; }
inline int samefield(u32 s, u32 t) { return projpart(s, 0) == projpart(t, 0) && projpart(s, 1) == projpart(t, 1); }
inline int sameproj(u32 b, u32 a) { const u64 p = projfn(a); return p && KIND(b) == V_PROJ && projpart((u32)(p >> 32), 0) == VA(b) && projpart((u32)(p >> 32), 1) == VB(b); }
inline int isctor(u32 v) { return KIND(v) == V_CAPP && cells((u32)VA(v))[1] == C_CTOR; }
inline int projhead(u32 v) { return KIND(KIND(v) == V_HAPP ? VA(v) : v) == V_PROJ; }
enum { REACH = 64 };
inline u32 known(u32 a) {
  if (!reducible(a)) return 0;
  const u32 r = STEP(a);
  return r == a ? 0 : r;
}
inline int reaches(Two *g, u32 side, u32 a, u32 b) {
  u32 x = known(a), n = 1;
  if (LIKELY(!x)) return 0;
  while (x != b) { if (n++ == REACH) return 0; x = known(x); if (!x) return 0; }
  while (n--) if (!slowgo(g, side, GO_KNOWN)) return 0;
  return g->s[side] == b;
}
// A pair that comes back comes back for ever; it is noted at each power of two (Brent).
typedef struct { u32 a, b, n; } Round;
inline int again(Round *w, const Two *g) {
  if (w->n && w->a == g->s[0] && w->b == g->s[1]) return 1;
  if (!(w->n & (w->n + 1))) w->a = g->s[0], w->b = g->s[1];
  w->n++;
  return 0;
}
static int lazystep(Two *g) {
  u32 a = g->s[0], b = g->s[1], r;
  const u32 c = delta(a), d = delta(b);
  if (c == NONE && d == NONE) return NODEF;
  if (d == NONE) {
    if (projhead(b) && (r = go(g, 1, GO_CORE)) != b) b = r;
    else a = unfold(g, 0, sameproj(b, c) ? GO_UNFOLD : GO_DELTA);
  } else if (c == NONE) {
    if (projhead(a) && (r = go(g, 0, GO_CORE)) != a) a = r;
    else b = unfold(g, 1, sameproj(a, d) ? GO_UNFOLD : GO_DELTA);
  } else {
    const u64 x = weight(c), y = weight(d), p = projfn(c), q = projfn(d);
    if (c == d && VB(a) == VB(b) && NARGS(a) == NARGS(b) && NARGS(a) && (p ? NARGS(a) >= (u32)p && structs(arg(a, (u32)p - 1), arg(b, (u32)p - 1)) : cells(c)[2] > 1) &&
        convargslast(a, b) && cong(a, b)) return YES;
    if (p && q && NARGS(a) == (u32)p && NARGS(b) == (u32)q && samefield((u32)(p >> 32), (u32)(q >> 32))) {
      a = unfold(g, 0, GO_UNFOLD);
      b = unfold(g, 1, GO_UNFOLD);
    } else {
      if (x >= y) a = unfold(g, 0, GO_DELTA);
      if (x <= y) b = unfold(g, 1, GO_DELTA);
    }
  }
  if (a == g->s[0] && b == g->s[1] && a == b) return YES;
  return quick(a, b);
}
static int structs(u32 x, u32 y) {
  if (x == y) return 1;
  Two *j = two(x, y);
  int r = NODEF;
  for (Round w = {0}; !again(&w, j) && (r = lazystep(j)) == OPEN;) {}
  x = j->s[0];
  y = j->s[1];
  if (r == NODEF && !(isctor(x) && isctor(y))) r = conv(x, y);
  return leave(done(j)) && r == YES;
}
inline int issucc(u32 v) { return KIND(v) == V_CAPP && VA(v) == nSucc && NARGS(v) == 1; }
inline int openarg(u32 v) { for (u32 i = 0; i < NARGS(v); i++) if (KIND(arg(v, i)) != V_LIT) return 1; return 0; }
inline int nonzero(u32 v) { return KIND(v) == V_LIT && (VA(v) || VB(v)); }
static int samehead(u32 a, u32 b) {
  if (a == b) return 1;
  if (KIND(a) != V_PROJ || KIND(b) != V_PROJ || VA(a) != VA(b) || VB(a) != VB(b)) return 0;
  u32 x = VC(a), y = VC(b);
  if (KIND(x) != V_CAPP || KIND(y) != V_CAPP || VA(x) != VA(y) || VB(x) != VB(y) || NARGS(x) != NARGS(y)) return 0;
  return cells((u32)VA(x))[1] == C_REC && convargslast(x, y) && cong(x, y) && cong(a, b);
}
inline int natop(u32 v) { return KIND(v) == V_CAPP && na[VA(v)]; }
static int positive(u32 l) {
  while (l) {
    u64 n = rl[l];
    u32 k = (u32)(n >> 62);
    if (k < 2) return !k;
    if (k == 2 && positive(na_(n))) return 1;
    l = nb_(n);
  }
  return 0;
}
static int endsinsort(u32 t) {
  u64 n;
  while ((n = nd[t]) >> 62 == K_PI) t = nb_(n);
  return kindof(n) == K_SORT && positive(la_(n));
}
static u32 datalook(u32 c) {
  u64 n;
  u32 t = (u32)ct[rowof(c)], k = 0;
  while ((n = nd[t]) >> 62 == K_PI) t = nb_(n), k++;
  u32 r = k + 1;
  if (kindof(n) == K_SORT) return r;
  while (n >> 62 == K_APP) n = nd[na_(n)];
  if (kindof(n) == K_CONST) { u32 h = la_(n); return rowof(h) && endsinsort((u32)ct[rowof(h)]) ? r : 0; }
  if (kindof(n) != K_BVAR || la_(n) >= k) return 0;
  k -= la_(n) + 1;
  for (t = (u32)ct[rowof(c)]; k; k--) t = nb_(nd[t]);
  return endsinsort(na_(nd[t])) ? r : 0;
}
inline int data(u32 a) {
  if (KIND(a) != V_CAPP) return 0;
  u32 c = VA(a), s = c & (DATASLOTS - 1);
  u64 e = LOW->data[s];
  if (UNLIKELY(e >> 32 != c + 1)) {
    if (!rowof(c)) return 0;
    LOW->data[s] = e = (c + 1ull) << 32 | datalook(c);
  }
  return NARGS(a) < (u32)e;
}
inline int noproof(u32 a) {
  if (data(a)) return 1;
  u32 K = TYPEOF(a) ? TYPEOF(TYPEOF(a)) : 0;
  if (K && KIND(K) != V_SORT) K = FULL(K);
  return K && KIND(K) == V_SORT && VA(K);
}
// Values that no fact learned later can make equal: constructors, numbers or variables that differ, outside of proofs. Reads known forms only.
static u32 formed(u32 v) {
  for (u32 i = 0; i < REACH && reducible(v); i++) {
    const u32 to = FULL(v) ? FULL(v) : STEP(v);
    if (!to || to == v) break;
    v = to;
  }
  const u32 k = KIND(v);
  if (k == V_CAPP) return isctor(v) || cells((u32)VA(v))[1] == C_TYPE ? v : 0;
  return k == V_HAPP ? KIND(VA(v)) == V_VAR ? v : 0 : k == V_PROJ || k >= V_TYLAM ? 0 : v;
}
inline int isvar(u32 v) { return KIND(v) == V_VAR || KIND(v) == V_HAPP; }
static int several(u32 v) {
  const u32 T = TYPEOF(v) ? formed(TYPEOF(v)) : 0;
  if (!T || KIND(T) != V_CAPP) return T && KIND(T) == V_SORT;
  const u32 *c = cells((u32)VA(T));
  return c[1] == C_TYPE && dw[c[4]] > 1 && noproof(v);
}
inline int isnumber(u32 v) { return KIND(v) == V_LIT && !VB(v); }
static int never(u32 a, u32 b, u32 deep) {
  if (!deep || a == BLANK || b == BLANK) return 0;
  const u32 x = formed(a), y = formed(b);
  if (!x || !y || same(x, y)) return 0;
  if (isnumber(x) && isnumber(y)) return 1;
  if ((isnumber(x) && !VA(x) && issucc(y)) || (isnumber(y) && !VA(y) && issucc(x))) return 1;
  const int vx = isvar(x), vy = isvar(y);
  if (vx && vy && (KIND(x) == V_VAR ? x : (u32)VA(x)) == (KIND(y) == V_VAR ? y : (u32)VA(y))) return 0;
  if (vx || vy) return (vx && vy) || isnumber(x) || isnumber(y) || isctor(x) || isctor(y) ? several(vx ? x : y) : 0;
  if (KIND(x) == V_LAM && KIND(y) == V_LAM) {
    const u32 k = (u32)W_eqbind(x, y), n = k ? pairs(k) : 0;
    const int r = n > 1 && same(goalpair(k, 0, 0), goalpair(k, 0, 1)) && never(goalpair(k, n - 1, 0), goalpair(k, n - 1, 1), deep - 1);
    if (k) W_eqclose(k);
    return r;
  }
  if (KIND(x) != V_CAPP || KIND(y) != V_CAPP) return 0;
  const u32 k = (u32)cells((u32)VA(x))[1], l = (u32)cells((u32)VA(y))[1];
  if (k != l || !(k == C_TYPE || (k == C_CTOR && noproof(x) && noproof(y)))) return 0;
  if (VA(x) != VA(y)) return 1;
  const u32 n = NARGS(x);
  if (n != NARGS(y)) return 0;
  const u64 m = skipped(x, n);
  for (u32 i = 0; i < n && i < 48; i++) if (!(m >> i & 1) && never(arg(x, i), arg(y, i), deep - 1)) return 1;
  return 0;
}
static int istrue(u32 a, u32 t) { Two *g = two(a, t); return leave(go(g, 0, GO_WHNF) == t && done(g)); }
inline int conv1(Two *g, u32 a, u32 b) {
  int r;
  u32 v, eager = LOW->eager;
  if (KIND(b) == V_CAPP && VA(b) == nTrue && (!BOUND(a) || eager) && istrue(a, b)) return 1;
  if (KIND(a) == V_CAPP && VA(a) == nTrue && (!BOUND(b) || eager) && istrue(b, a)) return 1;
  if (!noproof(a) && proofs2(a, b)) return 1;
  if (KIND(a) == V_HAPP && KIND(b) == V_HAPP && NARGS(a) == NARGS(b) && samehead(VA(a), VA(b)) && convargslast(a, b) && cong(a, b)) return 1;
  u32 a1 = go(g, 0, GO_CHEAP), b1 = go(g, 1, GO_CHEAP);
  if ((a1 != a || b1 != b) && (r = quick(a1, b1)) != OPEN) return r;
  for (Round w = {0}; !again(&w, g);) {
    if (nonzero(a1) && issucc(b1) && (v = slowgo(g, 0, GO_PRED))) { a1 = v; return conv(arg(a1, 0), arg(b1, 0)) && cong(a1, b1); }
    if (nonzero(b1) && issucc(a1) && (v = slowgo(g, 1, GO_PRED))) { b1 = v; return conv(arg(a1, 0), arg(b1, 0)) && cong(a1, b1); }
    if ((!BOUND(a1) && !BOUND(b1)) || eager) {
      if (issucc(a1) && (v = slowgo(g, 0, GO_NATLIT))) return conv(v, b1);
      if (issucc(b1) && (v = slowgo(g, 1, GO_NATLIT))) return conv(a1, v);
      if (natop(a1) && KIND(b1) == V_CAPP && VA(a1) == VA(b1) && NARGS(a1) == NARGS(b1) && openarg(a1) && openarg(b1) && convargs(a1, b1) && cong(a1, b1)) return 1;
      if (natop(a1)) {
        if (!natop(b1) && delta(b1) != NONE && openarg(a1) && (v = unfold(g, 1, GO_DELTA)) != b1) { b1 = v; if ((r = quick(a1, b1)) != OPEN) return r; continue; }
        if ((v = slowgo(g, 0, GO_NATRED))) return conv(v, b1);
      }
      if (natop(b1)) {
        if (!natop(a1) && delta(a1) != NONE && openarg(b1) && (v = unfold(g, 0, GO_DELTA)) != a1) { a1 = v; if ((r = quick(a1, b1)) != OPEN) return r; continue; }
        if ((v = slowgo(g, 1, GO_NATRED))) return conv(a1, v);
      }
    }
    if (reaches(g, 0, a1, b1) || reaches(g, 1, b1, a1)) return 1;
    r = lazystep(g);
    a1 = g->s[0];
    b1 = g->s[1];
    if (r < OPEN) return r;
    if (r == NODEF) break;
  }
  u32 ka = KIND(a1), kb = KIND(b1);
  if (ka == V_PROJ && kb == V_PROJ && VA(a1) == VA(b1) && VB(a1) == VB(b1)) {
    if (structs(VC(a1), VC(b1))) return cong(a1, b1);
  }
  u32 a2 = go(g, 0, GO_CORE), b2 = go(g, 1, GO_CORE);
  if (a2 != a1 || b2 != b1) return conv(a2, b2);
  if (ka == kb && NARGS(a1) == NARGS(b1)) {
    if (ka == V_CAPP && VA(a1) == VA(b1) && VB(a1) == VB(b1) && convargs(a1, b1) && cong(a1, b1)) return 1;
    if (ka == V_HAPP && conv(VA(a1), VA(b1)) && convargs(a1, b1) && cong(a1, b1)) return 1;
  }
  return eta(a1, b1) || eta(b1, a1) || etastruct(a1, b1) || etastruct(b1, a1) || unit(a1, b1);
}
static int conv(u32 a, u32 b) {
  if (same(a, b)) return 1;
  if ((u32)GL(0) > LOW->room) return 0;
  if (UNLIKELY(a == BLANK || b == BLANK)) return proofs2(a, b);
  int r = quick(a, b);
  if (r != OPEN) return r;
  const u64 key = pairkey(a, b);
  const u32 no = (u32)(key * K1 >> 48);
  if (LOW->nok[no] == key) return 0;
  if (KIND(a) == V_CAPP && KIND(b) == V_CAPP && VA(a) == VA(b) && NARGS(a) == NARGS(b)) {
    u32 k = (u32)cells((u32)VA(a))[1];
    if (k == C_CTOR || k == C_TYPE) {
      if (VB(a) == VB(b) && convargs(a, b) && cong(a, b)) return 1;
      if (k == C_TYPE) { failedpair(no, key); return 0; }
    }
  }
  Two *g = two(a, b);
  int yes = conv1(g, a, b);
  if (leave(done(g)) && yes) return 1;
  failedpair(no, key);
  return 0;
}
// Two values differ: heads of their normal forms that no rule joins, or parts that are apart.
static u32 formof(u32 a) {
  if (!reducible(a) || FULL(a) == a) return a;
  Two *g = two(a, BLANK);
  const u32 to = slowgo(g, 0, GO_WHNF) ? g->s[0] : 0;
  done(g);
  leave(0);
  return to;
}
static u32 typeform(u32 a) {
  if (!TYPEOF(a)) proofs2(a, a);
  return formof(TYPEOF(a));
}
static int lone(u32 a) {
  const u32 T = typeform(a);
  if (!T || KIND(T) != V_CAPP) return !T;
  const u32 *c = cells((u32)VA(T));
  return c[1] == C_TYPE && dw[c[4]] == 1 && !(c[10] & 4);
}
static u64 heads(u32 a, u32 b) {
  Two *g = two(a, b);
  const int ok = (FULL(a) == a || !reducible(a) || slowgo(g, 0, GO_WHNF)) && (FULL(b) == b || !reducible(b) || slowgo(g, 1, GO_WHNF));
  const u64 both = (u64)g->s[0] << 32 | g->s[1];
  done(g);
  return leave(ok) ? both : 0;
}
// The rule for K met a final pair at v.
static int settled(u32 v) {
  const u32 k = (u32)W_eqpush(v, v);
  if (!k) return 0;
  W_eqgo(k, 0, GO_CORE);
  const int met = st[GAP + 2] != 0;
  W_eqclose(k);
  return met;
}
static int firm(u32 v) {
  u32 m;
  if (KIND(v) == V_HAPP) v = (u32)VA(v);
  switch (KIND(v)) {
    case V_VAR: return 1;
    case V_PROJ: m = (u32)VC(v); break;
    case V_CAPP: {
      const u32 c = (u32)VA(v), kind = (u32)ck[rowof(c)], at = rank_(c, 0), sort = (u32)cells(c)[1];
      if (kind == D_AXIOM || kind == 5 || kind == 7 || sort == C_TYPE || sort == C_CTOR || (sort == C_QUOT && !at)) return 1;
      if (!at || (sort != C_REC && sort != C_QUOT) || NARGS(v) < at) return 0;
      m = arg(v, at - 1);
      if (sort == C_REC && !(rank_(c, 3) & 3) && (m == BLANK || lone(m))) return 0;
      break;
    }
    default: return 0;
  }
  if (m == BLANK) return KIND(v) == V_CAPP && cells((u32)VA(v))[1] == C_REC && (rank_((u32)VA(v), 3) & 3) == 2 && (FULL(v) != v || settled(v));
  if (!(m = formof(m))) return 0;
  return !(KIND(m) == V_CAPP && (cells((u32)VA(m))[1] == C_CTOR || cells((u32)VA(m))[1] == C_QUOT)) && firm(m);
}
static int argsapart(u32 x, u32 y) {
  const u32 n = NARGS(x);
  if (n != NARGS(y)) return 0;
  const u64 m = skipped(x, n);
  for (u32 i = 0; i < n; i++) if (!(i < 48 && m >> i & 1) && apart(arg(x, i), arg(y, i))) return 1;
  return 0;
}
static int partsapart(u32 k) {
  int r = 0;
  const u32 a = goalpair(k, 0, 0), b = goalpair(k, 0, 1), typed = (a == b && KIND(a) != V_TYLAM) || conv(a, b);
  if (!typed) r = apart(a, b);
  else for (u32 i = 1, n = pairs(k); i < n && !r; i++) r = apart(goalpair(k, i, 0), goalpair(k, i, 1));
  W_eqclose(k);
  return r;
}
inline int istype(u32 v) { return KIND(v) == V_SORT || ispi(v) || (KIND(v) == V_CAPP && cells((u32)VA(v))[1] == C_TYPE); }
static int neutralsapart(u32 x, u32 y) {
  const int hx = KIND(x) == V_HAPP, hy = KIND(y) == V_HAPP;
  const u32 p = hx ? VA(x) : x, q = hy ? VA(y) : y;
  if (KIND(p) != KIND(q) || hx != hy) return 1;
  if (KIND(p) == V_CAPP) return VA(p) != VA(q) || VB(p) != VB(q) || argsapart(p, q);
  if (KIND(p) == V_VAR && p != q) return 1;
  if (KIND(p) == V_PROJ) {
    if (VA(p) != VA(q) || VB(p) != VB(q)) return 1;
    const u64 w = VC(p) == VC(q) ? 0 : heads((u32)VC(p), (u32)VC(q));
    if (w && neutralsapart(w >> 32, (u32)w)) return 1;
  }
  return hx && argsapart(x, y);
}
static int apart1(u32 a, u32 b) {
  const u64 w = heads(a, b);
  u32 x = w >> 32, y = (u32)w, k;
  if (!w || same(x, y)) return 0;
  const u32 kx = KIND(x), ky = KIND(y);
  if (kx == V_LAM && ky == V_LAM) return (k = (u32)W_eqbind(x, y)) && partsapart(k);
  if (istype(x) && istype(y)) {
    if (ispi(x) && ispi(y)) return (k = (u32)W_eqbind(x, y)) && partsapart(k);
    if (kx != ky || kx == V_SORT || VA(x) != VA(y) || VB(x) != VB(y)) return 1;
    return argsapart(x, y);
  }
  if (istype(x)) return firm(y);
  if (istype(y)) return firm(x);
  if (proofs2(x, y) || !(noproof(x) || noproof(y))) return 0;
  if (kx == ky && kx >= V_LIT && kx <= V_BYTES) return !cong(x, y);
  if ((nonzero(x) && issucc(y)) || (nonzero(y) && issucc(x))) {
    Two *g = two(x, y);
    const u32 ok = slowgo(g, (u32)issucc(x), GO_PRED);
    x = g->s[0];
    y = g->s[1];
    done(g);
    if (!leave(ok != 0)) return 0;
  }
  k = onestruct(x, y) ? (u32)W_eqstruct(x, y) : (u32)W_eqext(x, y);
  if (k) return partsapart(k);
  if (lone(x) || ispi(typeform(x))) return 0;
  if (KIND(x) == V_LIT) return firm(y);
  if (KIND(y) == V_LIT) return firm(x);
  return firm(x) && firm(y) && neutralsapart(x, y);
}
// Numbers with different remainders by m are not equal; NOREST for other values.
enum { PRIME = 4294967291u, NOREST = 4294967295u, NADD = 1, NMUL = 6, NPOW = 9 };
static u32 mod(u64 x, u32 m) {
  while (x >> 32) x = (x >> 32) * (u32)-m + (u32)x;
  return x >= m ? (u32)x - m : (u32)x;
}
static u32 rest(u32 v, u32 m) {
  if (!LOW->looks) return NOREST;
  LOW->looks--;
  if (KIND(v) == V_LIT) {
    if (!VB(v)) return mod(VA(v), m);
    if (VB(v) >> 31) return NOREST;
    u64 r = 0;
    for (u32 i = VB(v); i--;) r = mod(r << 32 | av[VA(v) + i], m);
    return (u32)r;
  }
  if (KIND(v) != V_CAPP) return NOREST;
  if (issucc(v)) { const u32 r = rest(arg(v, 0), m); return r == NOREST ? r : mod(r + 1ull, m); }
  const u32 op = (u32)na[VA(v)];
  if (NARGS(v) != 2 || !(op == NADD || op == NMUL || (op == NPOW && m == PRIME))) return NOREST;
  const u32 x = arg(v, 0), y = arg(v, 1), a = rest(x, m);
  u32 b = rest(y, op == NPOW ? m - 1 : m);
  if (a == NOREST || b == NOREST) return NOREST;
  if (op != NPOW) return mod(op == NADD ? (u64)a + b : (u64)a * b, m);
  if (!a) return nonzero(y) ? 0 : KIND(y) == V_LIT ? 1 : NOREST;
  u64 r = 1;
  for (u64 p = a; b; b >>= 1, p = mod(p * p, m)) if (b & 1) r = mod(r * p, m);
  return (u32)r;
}
static int othernumber(u32 a, u32 b) {
  const u32 x = rest(a, PRIME), y = x == NOREST ? x : rest(b, PRIME);
  return y != NOREST && x != y;
}
static int apart(u32 a, u32 b) {
  if (a == BLANK || b == BLANK || same(a, b) || !LOW->looks || (u32)GL(0) > LOW->room) return 0;
  const u64 key = pairkey(a, b), at = key * K1 >> 52;
  if (LOW->near[at] == key) return 0;
  LOW->looks--;
  if (othernumber(a, b) || apart1(a, b)) return 1;
  LOW->near[at] = key;
  return 0;
}
// LOW->why outlives the store: kind in the upper half, cell va below, FAULTY, or 0 for a bound.
static u32 krefused(u64 why) { const u32 a = (u32)why; return why >> 32 == V_CAPP && cells(a)[1] == C_REC && (rank_(a, 3) & 3) == 2 ? a : NONE; }
static int misformed(void) {
  const u32 k = (u32)(LOW->why >> 32), a = (u32)LOW->why;
  if (k != V_CAPP) return LOW->why == FAULTY || (k >= V_SORT && k <= V_PI) || k == V_TYLAM || (k == V_HAPP && KIND(a) == V_VAR);
  const u32 kind = (u32)ck[rowof(a)], sort = (u32)cells(a)[1];
  if (krefused(LOW->why) != NONE) return stuck(a);
  return kind == D_AXIOM || kind == 5 || kind == 7 || sort == C_TYPE || sort == C_CTOR;
}
enum { IRREGULAR = 4 };
static int ready(void) {
  LOW->looks = LOOKS;
  LOW->room = (u32)GL(0) + ROOMVALS;
  for (u32 i = 0; i < NEARSLOTS; i++) LOW->near[i] = 0;
  return !(nTrue != NONE && dw[cells(nTrue)[5]]) && !(GL(258) & IRREGULAR);
}
static int reasoned(void) {
  if (!LOW->badA) { if (misformed()) return 1; if (!owing()) return 0; }
  if (LOW->lost || !apart(LOW->badA, LOW->badB)) return 0;
  u32 n;
  do {
    n = LOW->nasked;
    for (u32 i = 0; n && i < ASKSLOTS; i++) if (LOW->asked[i] && !apart((u32)(LOW->asked[i] >> 32), (u32)LOW->asked[i])) return 0;
  } while (n != LOW->nasked);
  return !LOW->lost;
}
static int judged(u32 r) {
  if (ck[r] != D_IND) return names((u32)ct[r], r) || names(valueof(r), r) || circle(r) || reasoned() || clashes(r, (u32)ct[r], valueof(r));
  if (blocknames(r) || misshaped(r) || circle(r)) return 1;
  return ((st[GAP + 8] == 2ull * r && GL(147) == 320) || outgrown(r) || clashes(r, (u32)ct[r], valueof(r))) && !doubled(running());
}
static void prove_(u32 a, u32 b, u32 eager) { LOW->eager = eager; conv(a, b); }
static void clear(void) {
  if (LOW->kept <= KEPTS) for (u32 i = 0; i < LOW->kept; i++) { const u32 s = LOW->kepts[i]; if (s < NOKSLOTS) LOW->nok[s] = 0; else LOW->still[s - NOKSLOTS] = 0; }
  else {
    for (u32 i = 0; i < NOKSLOTS; i++) LOW->nok[i] = 0;
    for (u32 i = 0; i < 2 * STILLSLOTS; i++) LOW->still[i] = 0;
  }
  if (LOW->nasked) for (u32 i = 0; i < ASKSLOTS; i++) LOW->asked[i] = 0;
  LOW->nasked = LOW->ntwo = LOW->lost = LOW->kept = 0;
}
void forget(void) { W_reset(); clear(); }
// A walk from t to a constant of the wanted sort that meets each node once.
enum { OUTSIDE, MEMBERS, MOVING, LATER, NUMBER, WRONG, TYPES, CTORS };
static int made(u32 a) {
  const u32 *n = nm + 4ull * a, *q = n[1] ? nm + 4ull * n[1] : n;
  if (n[0] != 1) return 0;
  const u8 *s = nb + n[2], *t = nb + q[2];
  if (n[3] >= 3 && s[0] == 'r' && s[1] == 'e' && s[2] == 'c') return 1;
  return q[0] == 1 && !q[1] && q[3] == 4 && t[0] == 'Q' && t[1] == 'u' && t[2] == 'o' && t[3] == 't';
}
inline u32 recordof(u32 q) { return (u32)gc[16ull * q - 3]; }
inline int ofrecord(u32 name, u32 r) { return rowof(name) && recordof(rowof(name)) == recordof(r) && cells(name)[1] == C_TYPE; }
enum { LATERS = 1024 };
static u32 laters[LATERS], nlater;
static int inside;
static int later(u32 q, u32 r) {
  if (!q || (inside && recordof(q) == recordof(r))) return 0;
  if (recordof(q) == recordof(r)) return 1;
  if (q < r || nlater == LATERS) return 0;
  for (u32 i = 0; i < nlater; i++) if (laters[i] == q) return 0;
  laters[nlater++] = q;
  return 0;
}
static int wanted(u32 name, u32 r, u32 which) {
  const u32 q = rowof(name);
  if (which == NUMBER) return 0;
  if (which == MEMBERS) return ofrecord(name, r);
  if (which == MOVING) return !q || (ck[q] != D_AXIOM && cells(name)[1] != C_TYPE && cells(name)[1] != C_CTOR);
  if (which == OUTSIDE) return q && q < r && co[q];
  if (which == LATER) return later(q, r);
  return !q ? !made(name) : recordof(q) == recordof(r) && !(which == CTORS && ofrecord(name, r));
}
enum { ISREC = 1 << 1, PROJS = 1 << 5, ETA = 1 << 6, NATWRONG = 1, STRWRONG };
static int untyped(u32 kind, u32 name) {
  if (kind == K_PROJ) return GL(147) == 320 && rowof(name) && !(cells(name)[10] & PROJS);
  return kind == K_STR && GL(258) & STRWRONG;
}
static int walk(u32 t, u32 r, u32 which, u32 bits) {
  const u32 slots = 1u << bits;
  const u64 mark = (u64)++LOW->walks << 32;  // on the slots of this walk
  u32 n = 1, left = slots / 2;
  LOW->npath[1] = 0;
  LOW->way[1] = t;
  while (n) {
    const u32 at = LOW->way[n], k = LOW->npath[n];
    const u64 x = nd[at];
    const u32 kind = kindof(x);
    u32 next = NONE, name = NONE;
    if (!k) {
      u32 s = at * 2654435761u >> (32 - bits);
      while (LOW->met[s] > mark && LOW->met[s] != mark + at + 1) s = (s + 1) & (slots - 1);
      if (LOW->met[s] <= mark && !left) return 2;
      if (LOW->met[s] > mark) { if (--n) LOW->npath[n]++; continue; }
      LOW->met[s] = mark + at + 1;
      left--;
    }
    if (kind <= K_PI) { if (k < 2) next = k ? nb_(x) : na_(x); }
    else if (kind == K_CONST) name = la_(x);
    else if (kind == K_LET) next = k < 3 ? letpart(at, k) : NONE;
    else if (kind == K_PROJ) { if (!k) name = projpart(at, 0); else if (k == 1) next = projpart(at, 2); }
    if (which == MOVING && (kind == K_LET || kind == K_PROJ || (kind == K_APP && kindof(nd[na_(x)]) == K_LAM))) return 1;
    if (which == NUMBER && kind == K_NAT) return 1;
    if (which >= WRONG && (name != NONE || kind >= K_NAT) && untyped(kind, name)) return 1;
    if (name != NONE && wanted(name, r, which)) { for (u32 i = 1; which == OUTSIDE && i <= n; i++) W_note(0, i, LOW->npath[i]); return 1; }
    if (kind == K_PROJ && !k) { LOW->npath[n] = 1; continue; }
    if (next == NONE || n + 1 == PATH) { if (--n) LOW->npath[n]++; continue; }
    n++;
    LOW->way[n] = next;
    LOW->npath[n] = 0;
  }
  return 0;
}
static int sought(u32 t, u32 r, u32 which) {
  int got = 2;
  for (u32 bits = 14; got == 2 && 1u << bits <= SEEN; bits += 4) got = walk(t, r, which, bits);
  return got;
}
static int leads(u32 t, u32 r, u32 which) { return t != NONE && sought(t, r, which) == 1; }
static int still(u32 t, u32 r) { return !sought(t, r, MOVING); }
int route(u32 t, u32 r) { return leads(t, r, OUTSIDE); }
static int names(u32 t, u32 r) { return leads(t, r, WRONG); }
inline u32 valueof(u32 r) { return ck[r] == 6 || !cp[r] ? NONE : (u32)cp[r] - 1; }
// Whether a safe declaration uses a number literal.
static int numbered(u32 r) {
  return !(gc[16ull * r - 6] & 1) && (leads((u32)ct[r], r, NUMBER) || leads(valueof(r), r, NUMBER));
}
static int needs(u32 t, u32 q, u32 r) { return t != NONE && !(t & WINTAG && recordof(q) != recordof(r)) && leads(t, r, LATER); }
static int circle(u32 r) {
  nlater = 0;
  for (u32 i = 0, q = r;; q = laters[i++]) {
    inside = !i && ck[r] == D_IND;
    while (q > 1 && recordof(q - 1) == recordof(q)) q--;
    for (u32 at = recordof(q); q <= GL(145) && recordof(q) == at; q++)
      if (gc[16ull * q - 15] < C_REC && (needs((u32)ct[q], q, r) || needs(valueof(q), q, r))) return 1;
    if (i == nlater) return 0;
  }
}
static int blocknames(u32 r) {
  for (u32 q = r; q <= GL(145) && recordof(q) == recordof(r); q++) {
    const u32 kind = (u32)gc[16ull * q - 15];
    if ((kind == C_TYPE || kind == C_CTOR) && leads((u32)ct[q], r, kind == C_TYPE ? TYPES : CTORS)) return 1;
  }
  return 0;
}
static int touches(u32 t, u32 d, u32 np, u32 in) {
  u32 vars = 0;
  for (u32 i = 0; i < np && i < 30; i++) if (in >> i & 1 && d - 1 - i < 30) vars += 1u << (d - 1 - i);
  return !(mk[t] >> 30 & 1) && mk[t] & vars;
}
static int spoils(u32 q, u32 r, u32 in, u32 deep) {
  const u32 e = recordof(q);
  while (q > 1 && recordof(q - 1) == e) q--;
  for (; q <= GL(145) && recordof(q) == e; q++) {
    const u32 np = (u32)gc[16ull * q - 8], kind = (u32)gc[16ull * q - 15];
    u32 t = (u32)ct[q];
    if (!still(t, r)) continue;
    if (kind != C_CTOR) continue;
    for (u32 d = 0; kindof(nd[t]) == K_PI; t = nb_(nd[t]), d++) if (d >= np) {
      u32 f = na_(nd[t]), at = d, n = 0, inner = 0;
      for (; kindof(nd[f]) == K_PI; f = nb_(nd[f]), at++) if (touches(na_(nd[f]), at, np, in)) return 1;
      u32 h = f;
      for (; nd[h] >> 62 == K_APP; n++) h = na_(nd[h]);
      if (kindof(nd[h]) != K_CONST || !rowof(la_(nd[h])) || cells(la_(nd[h]))[1] != C_TYPE) continue;
      const u32 p = (u32)cells(la_(nd[h]))[8], own = recordof(rowof(la_(nd[h]))) == e;
      for (u32 i = n; i--; f = na_(nd[f])) if (touches(nb_(nd[f]), at, np, in)) {
        if (i >= p) return 1;
        if (!own && i < 30 && kindof(nd[nb_(nd[f])]) != K_LAM && kindof(nd[nb_(nd[f])]) != K_LET) inner += 1u << i;
      }
      if (inner && deep < 8 && spoils(rowof(la_(nd[h])), r, inner, deep + 1)) return 1;
    }
  }
  return 0;
}
enum { ASSIGNMENTS = 64 };
inline u32 assigned(u32 name, u32 v) { return v < 3 ? v : (name * 2654435761u ^ v * 40503u) * 2654435761u >> 16 & 3; }
static u32 valued(u32 l, u32 of, u32 to, u32 v) {
  if (!l) return 0;
  const u64 x = rl[l];
  const u32 kind = (u32)(x >> 62);
  if (kind == 1) {
    for (u32 i = 1; of && i <= dw[of]; i++) if (dw[of + i] == na_(x)) return valued((u32)dw[to + i], 0, 0, v);
    return assigned(na_(x), v);
  }
  const u32 a = valued(na_(x), of, to, v);
  if (!kind) return a + 1;
  const u32 b = valued(nb_(x), of, to, v);
  return kind == 3 && !b ? 0 : a > b ? a : b;
}
static int othersort(u32 q, u32 to, u32 r) {
  u32 t = (u32)ct[q], b = (u32)ct[r];
  while (kindof(nd[t]) == K_PI) t = nb_(nd[t]);
  while (kindof(nd[b]) == K_PI) b = nb_(nd[b]);
  if (kindof(nd[t]) != K_SORT || kindof(nd[b]) != K_SORT) return 0;
  for (u32 v = 0; v < ASSIGNMENTS; v++) if (valued(la_(nd[t]), (u32)gc[16ull * q - 11], to, v) != valued(la_(nd[b]), 0, 0, v)) return 1;
  return 0;
}
enum { PLAIN, DIRECT, NESTED, UNKNOWN, FAULT };
static int occurrence(u32 t, u32 r, u32 d, u32 np) {
  // Lean 4.38 reduces a field only until an arrow is at its head, with no block type left of it.
  for (; kindof(nd[t]) == K_PI; t = nb_(nd[t]), d++) if (leads(na_(nd[t]), r, MEMBERS)) return FAULT;
  if (!still(t, r)) return UNKNOWN;
  if (!leads(t, r, MEMBERS)) return PLAIN;
  u32 h = t, n = 0;
  for (; nd[h] >> 62 == K_APP; n++) h = na_(nd[h]);
  if (kindof(nd[h]) == K_BVAR) return FAULT;
  if (kindof(nd[h]) != K_CONST || !rowof(la_(nd[h])) || cells(la_(nd[h]))[1] != C_TYPE) return UNKNOWN;
  const u32 *c = cells(la_(nd[h]));
  const u32 own = ofrecord(la_(nd[h]), r), p = (u32)c[8];
  if (own ? n != p + (u32)c[9] : n < p) return FAULT;
  int inside = 0, bound = 0;
  u32 in = 0;
  for (u32 i = n; i--; t = na_(nd[t])) {
    const u32 a = nb_(nd[t]);
    if (own && i < p) { if (kindof(nd[a]) != K_BVAR || la_(nd[a]) != d - 1 - i) return FAULT; continue; }
    const int here = leads(a, r, MEMBERS);
    if (i >= p && here) return FAULT;
    if (here && i < 30 && kindof(nd[a]) != K_LAM && kindof(nd[a]) != K_LET) in += 1u << i;
    if (i < p) { inside |= here; bound |= !(mk[a] >> 30 & 1) && d - np < 30 && mk[a] & ((1u << (d - np)) - 1); }
  }
  if (own) return DIRECT;
  const u32 q = rowof(la_(nd[h]));
  if (inside && (bound || othersort(q, (u32)nd[h] & 0x7ffffff, r))) return FAULT;
  return in && spoils(q, r, in, 0) ? FAULT : NESTED;
}
// Lean's kernel looks for containers in the text of a constructor, and puts their parameters into the text of theirs. `nested` and `brought` follow that text.
enum { STEPS = 1 << 18, ASKING = 1 << 8, DEEP = 8, GIVEN = 30 };
static u32 allowed, givens[300];  // GIVEN for each depth: the constants given as parameters, or NONE
static int afford(u32 n) { if (allowed < n) { allowed = 0; return 0; } allowed -= n; return 1; }
// The row of the container a if it has at most n parameters, else 0.
static u32 containerof(u32 a, u32 n, u32 r) {
  const u32 q = a == NONE ? 0 : rowof(a);
  return q && cells(a)[1] == C_TYPE && recordof(q) != recordof(r) && cells(a)[8] <= n && cells(a)[8] <= GIVEN ? q : 0;
}
// The constant that stands for b below d binders, np of them parameters with the constants at `givens + from`.
static u32 constantof(u32 b, u32 d, u32 np, u32 from) {
  if (kindof(nd[b]) == K_CONST) return la_(nd[b]);
  if (kindof(nd[b]) != K_BVAR || la_(nd[b]) >= d) return NONE;
  const u32 i = d - 1 - la_(nd[b]);
  return i < np && i < GIVEN ? givens[from + i] : NONE;
}
// Whether t, in a container's constructor whose parameters `in` hold a type of the block, has a container whose own type then names that type.
static int brought(u32 t, u32 r, u32 d, u32 np, u32 in, u32 deep) {
  if (!afford(1) || !touches(t, d, np, in)) return 0;
  const u64 x = nd[t];
  const u32 kind = kindof(x);
  if (kind == K_LAM || kind == K_PI) return brought(na_(x), r, d, np, in, deep) || brought(nb_(x), r, d + 1, np, in, deep);
  if (kind == K_LET) return brought(letpart(t, 0), r, d, np, in, deep) || brought(letpart(t, 1), r, d, np, in, deep) || brought(letpart(t, 2), r, d + 1, np, in, deep);
  if (kind == K_PROJ) return brought(projpart(t, 2), r, d, np, in, deep);
  if (kind != K_APP) return 0;
  u32 h = t, n = 0, inner = 0, solid = 1;
  for (; nd[h] >> 62 == K_APP; n++) h = na_(nd[h]);
  const u32 a = constantof(h, d, np, deep * GIVEN), q = containerof(a, n, r);
  if (q) for (u32 i = n, f = t; i--; f = na_(nd[f])) if (i < cells(a)[8]) {
    const u32 b = nb_(nd[f]);
    if (touches(b, d, np, in)) inner |= 1u << i;
    if (kindof(nd[b]) == K_LAM || kindof(nd[b]) == K_LET) solid = 0;
    givens[(deep + 1) * GIVEN + i] = constantof(b, d, np, deep * GIVEN);
  }
  if (inner) return solid && deep < DEEP && hidden(q, r, inner, deep + 1);
  return brought(na_(x), r, d, np, in, deep) || brought(nb_(x), r, d, np, in, deep);
}
static int hidden(u32 q, u32 r, u32 in, u32 deep) {
  const u32 e = recordof(q);
  while (q > 1 && recordof(q - 1) == e) q--;
  for (; q <= GL(145) && recordof(q) == e; q++) {
    const u32 np = (u32)gc[16ull * q - 8], kind = (u32)gc[16ull * q - 15];
    u32 t = (u32)ct[q], d = 0;
    for (; d < np && kindof(nd[t]) == K_PI; d++) t = nb_(nd[t]);
    if (d < np) continue;
    if (kind == C_TYPE && touches(t, np, np, in)) return 1;
    if (kind == C_CTOR && brought(t, r, np, np, in, deep)) return 1;
  }
  return 0;
}
// Whether t, below d binders of a constructor, has a container that Lean refuses. `in`: t stands in the parameters of one, where a type of the block has those of the block.
static int nested(u32 t, u32 r, u32 d, u32 np, int in) {
  if (!afford(1)) return 0;
  const u64 x = nd[t];
  const u32 kind = kindof(x);
  if (kind == K_CONST) return in && np && ofrecord(la_(x), r);
  if (kind == K_LAM || kind == K_PI) return nested(na_(x), r, d, np, in) || nested(nb_(x), r, d + 1, np, in);
  if (kind == K_LET) return nested(letpart(t, 0), r, d, np, in) || nested(letpart(t, 1), r, d, np, in) || nested(letpart(t, 2), r, d + 1, np, in);
  if (kind == K_PROJ) return nested(projpart(t, 2), r, d, np, in);
  if (kind != K_APP) return 0;
  u32 h = t, n = 0, inner = 0, own = 0, solid = 1, local = 0;
  for (; nd[h] >> 62 == K_APP; n++) h = na_(nd[h]);
  const u32 a = kindof(nd[h]) == K_CONST ? la_(nd[h]) : NONE;
  if (in && a != NONE && ofrecord(a, r)) {
    if (n < np) return 1;
    for (u32 i = n, f = t; i--; f = na_(nd[f])) {
      const u32 b = nb_(nd[f]);
      if (i >= np) { if (nested(b, r, d, np, 1)) return 1; }
      else if (kindof(nd[b]) != K_BVAR || la_(nd[b]) != d - 1 - i) return 1;
    }
    return 0;
  }
  const u32 q = in ? 0 : containerof(a, n, r);
  if (q) for (u32 i = n, f = t; i--; f = na_(nd[f])) if (i < cells(a)[8]) {
    const u32 b = nb_(nd[f]);
    if (!afford(ASKING)) return 0;
    if (leads(b, r, MEMBERS)) { own = 1; inner |= 1u << i; }
    if (!(mk[b] >> 30 & 1) && d - np < 30 && mk[b] & ((1u << (d - np)) - 1)) local = 1;
    if (kindof(nd[b]) == K_LAM || kindof(nd[b]) == K_LET) solid = 0;
    givens[i] = constantof(b, 0, 0, 0);
  }
  if (!own) return nested(na_(x), r, d, np, in) || nested(nb_(x), r, d, np, in);
  if (local) return 1;
  for (u32 i = n, f = t; i--; f = na_(nd[f])) if (i < cells(a)[8] && nested(nb_(nd[f]), r, d, np, 1)) return 1;
  return solid && hidden(q, r, inner, 0);
}
static int misshaped(u32 r) {
  int rec = 0, inner = 0, sure = 1;
  u32 q = r;
  allowed = STEPS;
  for (; q <= GL(145) && recordof(q) == recordof(r); q++) if (gc[16ull * q - 15] == C_CTOR) {
    const u32 np = (u32)gc[16ull * q - 8];
    u32 t = (u32)ct[q], d = 0;
    for (; kindof(nd[t]) == K_PI; t = nb_(nd[t]), d++) {
      if (d == np && nested(t, r, d, np, 0)) return 1;
      const int o = d >= np ? occurrence(na_(nd[t]), r, d, np) : PLAIN;
      if (o == FAULT) return 1;
      rec |= o != PLAIN;
      inner |= o == NESTED;
      sure &= o != UNKNOWN;
    }
    const int o = occurrence(t, r, d, np);
    if (o != UNKNOWN && (d < np || o != DIRECT)) return 1;
    sure &= o != UNKNOWN;
  }
  for (u32 k = r; sure && k < q; k++) if (gc[16ull * k - 15] == C_TYPE) {
    const u32 *c = gc + 16ull * k - 16;
    if (!(c[10] & ISREC) != !rec || !inner != !c[7]) return 1;
  }
  return 0;
}
static void show(u32 r) {
  if (ck[r] == 6 || ck[r] == 7) return;
  W_note(0, 0, 0);
  if (route((u32)ct[r], r)) return;
  W_note(0, 0, 1);
  if (cp[r]) route((u32)cp[r] - 1, r);
}
static int paid(void) {
  for (u32 k = 0; k < GL(8); k++) {
    const u32 a = (u32)oa[k], b = (u32)ob[k];
    if (same(a, b)) continue;
    LOW->owedA = a; LOW->owedB = b;
    prove_(a, b, 0);
    LOW->owedA = 0;
    if (!same(a, b)) { LOW->badA = a; LOW->badB = b; return 0; }
  }
  return 1;
}
static int typed(u32 q) {
  LOW->owedA = 0;
  W_typing(q);
  return paid();
}
static int finish(u32 r) {
  LOW->owedA = 0;
  if (!ck[r] || ck[r] == 8) return 1;
  if (ck[r] == D_IND) { if (!block(r)) return 0; } else { if (co[r]) show(r); W_record(r); }
  if (!paid()) return 0;
  W_mark(r);
  return 1;
}
"#

end Soulgem.Search
