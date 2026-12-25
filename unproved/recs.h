// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// Compares a block's recursors with Lean's, building nothing. `unsure`: no verdict.
enum { POOL = 1 << 19, KINDS = 1 << 10, TERM = 1u << 31, INNER = 1u << 30, FUEL = 1 << 22, SEEDS = 16 };
typedef struct { u32 from, n, sub, skip; } Env;
typedef struct { u32 t, e; } Bound;
typedef struct { u32 j, e, list, sub; } Kind;
typedef struct { u32 params, args, up; } Sub;
typedef struct { u32 i; Bound type; } Field;
typedef struct { u32 entry, env, bound, sub; } Mark;
static u32 entries[POOL], nentry, nenv, nbound, nkind, nown, nsub, nspine, fuel, motives, minors, np, large, rlist, tlist;
static int unsure, wrong, closed, isrec;
static Env env[POOL];
static Bound bound[POOL], spine[POOL];
static Kind kinds[KINDS];
static Sub subs[POOL];
static Field recs[POOL];
static u32 motive[KINDS], same_[2][POOL], nrec;
// Visited without result, so a shared part counts once; a slot counts only if the key matches.
enum { SEENBITS = 14, SEENS = 1 << SEENBITS };
typedef struct { u32 t, e, x, y; } Seen;
static Seen seens[SEENS];
static u32 seenat[SEENS], nseen, births, born[POOL];
static u32 seenplace(Seen k) { return (u32)((((u64)k.t << 32 | k.e) * 0x9e3779b97f4a7c15ull ^ ((u64)k.x << 32 | k.y)) * 0x9e3779b97f4a7c15ull >> (64 - SEENBITS)); }
static int gone(Seen k) {
  const u32 i = seenat[seenplace(k)];
  return i < nseen && seens[i].t == k.t && seens[i].e == k.e && seens[i].x == k.x && seens[i].y == k.y;
}
static void keepseen(Seen k) {
  if (nseen == SEENS) nseen = 0;
  seens[nseen] = k;
  seenat[seenplace(k)] = nseen++;
}
#define GIVE_UP(v) do { unsure = 1; return v; } while (0)
AI u32 kind_(u32 t) { const u32 k = (u32)(nd[t] >> 58); return k < BVAR ? (u32)(nd[t] >> 62) : k; }
AI u32 idx(u32 t) { return (u32)(nd[t] >> 27) & 0x7fffffff; }
AI u32 levels_(u32 t) { return (u32)nd[t] & ((1u << 27) - 1); }
AI int is(u32 t, u32 k) { return k < 3 ? nd[t] >> 62 == k : nd[t] >> 58 == k; }
AI Bound standsfor(u32 x) { return bound[x & ~TERM]; }
static int spent(void) { if (unsure || !fuel) { unsure = 1; return 1; } fuel--; return 0; }

AI Mark mark_(void) { return (Mark){nentry, nenv, nbound, nsub}; }
AI void release(Mark m) { nentry = m.entry; nenv = m.env; nbound = m.bound; nsub = m.sub; }
static u32 newenv(u32 from, u32 n, u32 sub, u32 skip) {
  if (nenv == POOL) GIVE_UP(0);
  born[nenv] = ++births;
  env[nenv] = (Env){from, n, sub, skip};
  return nenv++;
}
AI int fixedterm(u32 t, u32 e) { const u32 m = (u32)mk[t]; return !m || (m == PARAM && !env[e].sub); }
AI u32 bornof(u32 t, u32 e) { return !e || fixedterm(t, e) ? 0 : born[e]; }
static u32 room(u32 e, u32 more) {
  const u32 n = env[e].n + env[e].skip, from = nentry;
  if (n < env[e].skip || n > POOL || POOL - nentry < n + more) GIVE_UP(0);
  for (u32 i = 0; i < n; i++) entries[nentry++] = i < env[e].n ? entries[env[e].from + i] : INNER;
  nentry += more;
  return newenv(from, n, env[e].sub, 0);
}
// An environment that changes gets a new number: its variables then stand for other things.
static void push(u32 e, u32 x) { entries[env[e].from + env[e].n++] = x; born[e] = ++births; }
static void shorten(u32 e, u32 n) { env[e].n = n; born[e] = ++births; }
static u32 lookup(u32 e, u32 i, u32 in) {
  if (i < in) return INNER;
  i -= in;
  if (i < env[e].skip) return INNER;
  i -= env[e].skip;
  if (i >= env[e].n) GIVE_UP(INNER);
  return entries[env[e].from + env[e].n - 1 - i];
}
static u32 levelat(u32 l, u32 s, u32 seed) {
  if (!l || spent()) return 0;
  const u64 x = rl[l];
  const u32 a = (u32)(x >> 31) & 0x7fffffff, b = (u32)x & 0x7fffffff, k = (u32)(x >> 62);
  if (k == 1) {
    if (!s) return seed < 3 ? seed : (a * 2654435761u ^ seed * 40503u) * 2654435761u >> 16 & 3;
    const u32 p = subs[s].params;
    for (u32 i = 1; p && i <= dw[p]; i++) if (dw[p + i] == a) return levelat((u32)dw[subs[s].args + i], subs[s].up, seed);
    GIVE_UP(0);
  }
  if (!k) return levelat(a, s, seed) + 1;
  const u32 u = levelat(a, s, seed), v = levelat(b, s, seed);
  return k == 3 && !v ? 0 : u > v ? u : v;
}
static int samelevel(u32 a, u32 b) {
  if (a == b) return 1;
  if (!a || !b || spent()) return 0;
  const u64 x = rl[a], y = rl[b];
  const u32 k = (u32)(x >> 62);
  if (k != y >> 62) return 0;
  const u32 c = (u32)(x >> 31) & 0x7fffffff, d = (u32)(y >> 31) & 0x7fffffff;
  return k == 1 ? c == d : samelevel(c, d) && (!k || samelevel((u32)x & 0x7fffffff, (u32)y & 0x7fffffff));
}
// Lean may simplify `max` or `imax` at instantiation: only a difference of values counts.
static u32 soft;
static int otherlevel(u32 a, u32 s, u32 b) {
  while (s && a) {
    const u64 x = rl[a];
    const u32 k = (u32)(x >> 62), c = (u32)(x >> 31) & 0x7fffffff, p = subs[s].params;
    if (k > 1) {
      for (u32 seed = 0; seed < SEEDS; seed++) if (levelat(a, s, seed) != levelat(b, 0, seed)) return 1;
      soft = 1;
      return 0;
    }
    if (!k) {
      if (!b || rl[b] >> 62) return 1;
      a = c; b = (u32)(rl[b] >> 31) & 0x7fffffff;
      continue;
    }
    u32 i = 1;
    while (p && i <= dw[p] && dw[p + i] != c) i++;
    if (!p || i > dw[p]) GIVE_UP(0);
    a = (u32)dw[subs[s].args + i]; s = subs[s].up;
  }
  return !samelevel(a, b);
}
static int otherlevels(u32 o, u32 s, u32 p) {
  const u32 n = o ? (u32)dw[o] : 0;
  if (n != (p ? dw[p] : 0)) return 1;
  for (u32 i = 1; i <= n; i++) if (otherlevel((u32)dw[o + i], s, (u32)dw[p + i])) return 1;
  return 0;
}

static int otherown(u32 k, u32 p) {
  if (k >= nown) return otherlevels(kinds[k].list, kinds[k].sub, p);
  const u32 n = tlist ? (u32)dw[tlist] : 0;
  if (n != (p ? dw[p] : 0)) return 1;
  for (u32 i = 1; i <= n; i++) { const u64 l = rl[item(p, i)]; if (l >> 62 != 1 || ((u32)(l >> 31) & 0x7fffffff) != item(tlist, i)) return 1; }
  return 0;
}

static int differ1(u32 t, u32 e, u32 in, u32 u, u32 d, u32 k);
enum { ASTRAY = 1, APART = 2, HAS = 3, DIFFER = 5, VISIT = 6 };
static int differ(u32 t, u32 e, u32 in, u32 u, u32 d) {
  const int fixed = fixedterm(t, e);
  if (spent() || (t == u && fixed)) return 0;
  const u32 k = kind_(t);
  if (k == BVAR || k == SORT || k == CONST || in >> 12 || d >> 16) return differ1(t, e, in, u, d, k);
  const Seen key = {t, bornof(t, e), u, DIFFER << 28 | (fixed ? 0 : d << 12 | in)};
  if (gone(key)) return 0;
  const int r = differ1(t, e, in, u, d, k);
  if (!r && !unsure && !soft) keepseen(key);
  return r;
}
static int differ1(u32 t, u32 e, u32 in, u32 u, u32 d, u32 k) {
  if (k == BVAR) {
    const u32 x = lookup(e, idx(t), in);
    if (x & TERM) return differ(standsfor(x).t, standsfor(x).e, 0, u, d);
    if (!is(u, BVAR)) return 1;
    return x == INNER ? idx(u) != idx(t) : idx(u) != d - 1 - x;
  }
  if (k != kind_(u)) return 1;
  switch (k) {
    case APP: return differ(left(t), e, in, left(u), d) || differ(right(t), e, in, right(u), d);
    case PI: case LAM: return differ(left(t), e, in, left(u), d) || differ(right(t), e, in + 1, right(u), d + 1);
    case SORT: return otherlevel(idx(t), env[e].sub, idx(u));
    case CONST: return idx(t) != idx(u) || otherlevels(levels_(t), env[e].sub, levels_(u));
    case LET: {
      const u64 a = 3ull * idx(t), b = 3ull * idx(u);
      return differ((u32)lt[a], e, in, (u32)lt[b], d) || differ((u32)lt[a + 1], e, in, (u32)lt[b + 1], d) || differ((u32)lt[a + 2], e, in + 1, (u32)lt[b + 2], d + 1);
    }
    case PROJ: { const u64 a = 3ull * idx(t), b = 3ull * idx(u); return jt[a] != jt[b] || jt[a + 1] != jt[b + 1] || differ((u32)jt[a + 2], e, in, (u32)jt[b + 2], d); }
    default: if (nd[t] != nd[u]) unsure = 1; return 0;
  }
}
static u32 ownnumber(u32 a) { for (u32 i = 0; i < nown; i++) if (ROW(kinds[i].j, 0) == a) return i; return NONE; }
static int has1(u32 t, u32 e, u32 in, int asks);
static int has(u32 t, u32 e, u32 in, int asks) {
  const int fixed = fixedterm(t, e);
  if (spent() || (fixed && asks)) return 0;
  const Seen k = {t, bornof(t, e), fixed ? 0 : in, (HAS + (u32)asks) << 28};
  if (gone(k)) return 0;
  const int r = has1(t, e, in, asks);
  if (!r && !unsure) keepseen(k);
  return r;
}
static int has1(u32 t, u32 e, u32 in, int asks) {
  switch (kind_(t)) {
    case BVAR: {
      if (idx(t) < in) return 0;
      const u32 x = lookup(e, idx(t), in);
      return x & TERM ? has(standsfor(x).t, standsfor(x).e, 0, asks) : asks && (x == INNER || x >= np);
    }
    case APP: return has(left(t), e, in, asks) || has(right(t), e, in, asks);
    case PI: case LAM: return has(left(t), e, in, asks) || has(right(t), e, in + 1, asks);
    case CONST: return !asks && ownnumber(idx(t)) != NONE;
    case LET: { const u64 a = 3ull * idx(t); return has((u32)lt[a], e, in, asks) || has((u32)lt[a + 1], e, in, asks) || has((u32)lt[a + 2], e, in + 1, asks); }
    case PROJ: return has((u32)jt[3ull * idx(t) + 2], e, in, asks);
    default: return 0;
  }
}
static Bound lessmarked(u32 t, u32 e) {
  const Bound whole = {t, e};
  if (is(t, BVAR)) { const u32 x = lookup(e, idx(t), 0); return x & TERM ? standsfor(x) : whole; }
  u32 h = t, n = 0;
  for (; is(h, APP); h = left(h)) { t = right(h); n++; }
  const u32 j = n && is(h, CONST) ? constof(idx(h)) : NONE;
  u32 v = j != NONE ? definition(j) : NONE;
  if (v == NONE && j != NONE && ROW(j, 1) == 1) GIVE_UP(whole);
  for (u32 i = 0; v != NONE && i < n; i++) v = is(v, LAM) ? right(v) : NONE;
  return v == NONE || !isvar(v, n - 1) ? whole : (Bound){t, e};
}
static Bound unmarked(u32 t, u32 e) {
  for (Bound a = {t, e};;) {
    const Bound b = lessmarked(a.t, a.e);
    if (spent() || (a.t == b.t && a.e == b.e)) return a;
    a = b;
  }
}
static int othervar(u32 t, u32 e, u32 u, u32 d) {
  for (Bound a = {t, e};;) {
    if (!differ(a.t, a.e, 0, u, d)) return 0;
    const Bound b = lessmarked(a.t, a.e);
    if (a.t == b.t && a.e == b.e) return 1;
    a = b;
  }
}
static Bound unroll(u32 t, u32 e, u32 in) {
  u32 inner = in ? newenv(env[e].from, env[e].n, env[e].sub, env[e].skip + in) : e;
  for (;;) {
    if (is(t, APP)) {
      if (nspine == POOL) { unsure = 1; break; }
      spine[nspine++] = (Bound){right(t), inner};
      t = left(t);
    } else if (is(t, BVAR)) {
      const u32 x = lookup(inner, idx(t), 0);
      if (!(x & TERM)) break;
      t = standsfor(x).t; inner = standsfor(x).e;
    } else break;
  }
  return (Bound){t, inner};
}

static Bound reduced(u32 t, u32 e);
static u32 with(u32 e, u32 x) {
  const Env a = env[e];
  if (a.skip || a.from + a.n != nentry || nentry == POOL) e = room(e, 1);
  else { nentry++; e = newenv(a.from, a.n, a.sub, 0); }
  if (!unsure) push(e, x);
  return e;
}
static u32 bind(Bound b) {
  if (nbound == POOL) GIVE_UP(INNER);
  bound[nbound] = b;
  return TERM | nbound++;
}
enum { LITERALS = 1 << 16 };
static u32 nlit, typing;
AI int islit(u32 t) { return is(t, NAT) && !levels_(t); }
static u32 literal(u32 n) {
  if (!typing || nlit == LITERALS || kept + nlit >= TABLE) GIVE_UP(0);
  put_nd(kept + nlit, (u64)NAT << 58 | (u64)n << 27);
  return kept + nlit++;
}
static Bound fieldof(u32 t, u32 e) {
  const u32 at = nspine;
  const u64 a = 3ull * idx(t);
  const Bound h = reduced((u32)jt[a + 2], e);
  const u32 c = is(h.t, CONST) ? constof(idx(h.t)) : NONE, n = nspine - at;
  nspine = at;
  if (unsure || c == NONE || ROW(c, 1) != 3 || n != ROW(c, 8) + ROW(c, 12) || jt[a + 1] >= ROW(c, 12)) GIVE_UP(h);
  return spine[at + ROW(c, 12) - 1 - (u32)jt[a + 1]];
}
static u32 ruleof(u32 j, u32 at) {
  const u32 q = ROW(j, 8) + ROW(j, 11) + ROW(j, 12), n = ROW(j, 9), top = nspine;
  if (top - at <= q + n) return NONE;
  const u32 base = top - 1 - q - n;
  const Bound h = reduced(spine[base].t, spine[base].e);
  u32 c = is(h.t, CONST) ? constof(idx(h.t)) : NONE;
  if (islit(h.t) && nspine == top && recursorof(ROW(j, 0)) == ownid(OWN_Nat) && !unsure) {
    c = constof(ownid(idx(h.t) ? OWN_Nat_succ : OWN_Nat_zero));
    if (idx(h.t)) { if (nspine == POOL) GIVE_UP(NONE); spine[nspine++] = (Bound){literal(idx(h.t) - 1), 0}; }
  }
  if (unsure || c == NONE || ROW(c, 1) != 3 || nspine - top != ROW(c, 8) + ROW(c, 12)) GIVE_UP(NONE);
  const u32 f = ROW(c, 12), from = nspine;
  if (POOL - nspine < f + q) GIVE_UP(NONE);
  for (u32 i = 0; i < f + q; i++) spine[nspine++] = spine[i < f ? top + i : base + 1 + n + i - f];
  for (u32 i = 0; i < f + q; i++) spine[base + i] = spine[from + i];
  nspine = base + f + q;
  for (u32 k = 0; k < ROW(j, 7); k++) if (gr[4ull * (ROW(j, 4) + k)] == ROW(c, 0)) return (u32)gr[4ull * (ROW(j, 4) + k) + 2];
  GIVE_UP(NONE);
}
static Bound reduced(u32 t, u32 e) {
  const u32 at = nspine;
  for (;;) {
    const Bound h = unroll(t, e, 0);
    if (unsure || spent()) return h;
    t = h.t; e = h.e;
    if (is(t, LAM) && nspine > at) { e = with(e, bind(spine[--nspine])); t = right(t); continue; }
    if (is(t, LET)) { const u64 a = 3ull * idx(t); e = with(e, bind((Bound){(u32)lt[a + 1], e})); t = (u32)lt[a + 2]; continue; }
    if (is(t, PROJ)) { const Bound f = fieldof(t, e); if (unsure) return h; t = f.t; e = f.e; continue; }
    const u32 j = is(t, CONST) ? constof(idx(t)) : NONE, kind = j != NONE ? ROW(j, 1) : 0;
    const u32 v = kind == 4 ? ruleof(j, at) : j != NONE ? definition(j) : NONE;
    if (unsure) return h;
    if (v == NONE) {
      if (is(t, CONST) && (j == NONE || kind == 5 || (kind == 1 && gd[8ull * ROW(j, 13)] == DEF))) unsure = 1;
      return h;
    }
    if (nsub == POOL) { unsure = 1; return h; }
    subs[nsub] = (Sub){ROW(j, 5), levels_(t), env[e].sub};
    e = newenv(0, 0, nsub++, 0);
    t = v;
  }
}

static int othertype(u32 k, u32 u, u32 d) {
  const Env a = env[kinds[k].e];
  for (u32 i = a.n; i--; u = left(u)) {
    if (!is(u, APP)) return 1;
    const u32 x = entries[a.from + i];
    if (x & TERM ? differ(standsfor(x).t, standsfor(x).e, 0, right(u), d) : !isvar(right(u), d - 1 - x)) return 1;
  }
  return !is(u, CONST) || idx(u) != ROW(kinds[k].j, 0) || otherown(k, levels_(u));
}
static u32 depth;
static u32 overtype(u32 k, u32 n) {
  u32 u = motive[k];
  depth = np + k;
  for (u32 i = 0; i < n; i++, depth++) { if (!is(u, PI)) return NONE; u = right(u); }
  if (!is(u, PI)) return NONE;
  u = left(u);
  for (u32 i = 0; i < n; i++) { if (!is(u, APP)) return NONE; u = left(u); }
  return u;
}
static int othermotive(u32 k) {
  u32 f = motive[k], d = np + k, n = 0;
  const u32 e = room(kinds[k].e, ROW(kinds[k].j, 9) + 1), first = d;
  if (unsure) return 0;
  u32 t = ROW(kinds[k].j, 6);
  for (u32 i = 0; i < env[kinds[k].e].n; i++) { if (!is(t, PI)) GIVE_UP(0); t = right(t); }
  for (; is(t, PI); t = right(t), f = right(f), n++) {
    if (n == ROW(kinds[k].j, 9)) return 1;
    if (!is(f, PI) || othervar(left(t), e, left(f), d)) return 1;
    push(e, d++);
  }
  if (!is(t, SORT)) GIVE_UP(0);
  if (n != ROW(kinds[k].j, 9) || !is(f, PI)) return 1;
  u32 u = left(f);
  for (u32 i = n; i--; u = left(u)) if (!is(u, APP) || !isvar(right(u), d - 1 - (first + i))) return 1;
  if (othertype(k, u, d)) return 1;
  f = right(f);
  if (!is(f, SORT)) return 1;
  const u64 l = rl[idx(f)];
  return large ? l >> 62 != 1 || ((u32)(l >> 31) & 0x7fffffff) != item(rlist, 1) : idx(f) != 0;
}
static int isparam(u32 t, u32 e, u32 in, u32 i) {
  while (is(t, BVAR)) {
    const u32 x = lookup(e, idx(t), in);
    if (!(x & TERM)) return x == i;
    t = standsfor(x).t; e = standsfor(x).e; in = 0;
  }
  return 0;
}
static int misplaced(u32 t, u32 e, u32 in) {
  if (spent() || !has(t, e, in, 0)) return 0;
  const u32 k = kind_(t);
  u32 h = t, n = 0, bad = 0;
  for (; is(h, APP); h = left(h)) n++;
  if (is(h, CONST) && ownnumber(idx(h)) != NONE) {
    bad = n < np;
    for (u32 a = t, i = n; i-- && !bad; a = left(a)) bad = i < np ? !isparam(right(a), e, in, i) : misplaced(right(a), e, in);
    return bad;
  }
  switch (k) {
    case BVAR: { if (idx(t) < in) return 0; const u32 x = lookup(e, idx(t), in); return x & TERM ? misplaced(standsfor(x).t, standsfor(x).e, 0) : 0; }
    case APP: return misplaced(left(t), e, in) || misplaced(right(t), e, in);
    case PI: case LAM: return misplaced(left(t), e, in) || misplaced(right(t), e, in + 1);
    case LET: { const u64 a = 3ull * idx(t); return misplaced((u32)lt[a], e, in) || misplaced((u32)lt[a + 1], e, in) || misplaced((u32)lt[a + 2], e, in + 1); }
    case PROJ: return misplaced((u32)jt[3ull * idx(t) + 2], e, in);
    default: return 0;
  }
}
static u32 numberof(Bound h, u32 at) {
  if (!is(h.t, CONST)) return NONE;
  const u32 a = idx(h.t), j = constof(a), n = nspine - at;
  if (ownnumber(a) != NONE) return ownnumber(a);
  if (j == NONE || ROW(j, 1) != 2 || n < ROW(j, 8)) return NONE;
  const u32 p = ROW(j, 8);
  int nested = 0;
  for (u32 i = 0; i < p; i++) nested |= has(spine[nspine - 1 - i].t, spine[nspine - 1 - i].e, 0, 0);
  if (!nested || unsure) return NONE;
  for (u32 i = 0; i < p; i++) {
    const Bound a = spine[nspine - 1 - i];
    if ((has(a.t, a.e, 0, 1) || misplaced(a.t, a.e, 0)) && !unsure) { wrong = 1; return NONE; }
  }
  if (!safe(j)) GIVE_UP(NONE);
  const u32 from = nentry;
  if (POOL - nentry < p || POOL - nbound < p || nsub == POOL) GIVE_UP(NONE);
  for (u32 i = 0; i < p; i++) { bound[nbound] = spine[nspine - 1 - i]; entries[nentry++] = TERM | nbound++; }
  subs[nsub] = (Sub){ROW(j, 5), levels_(h.t), env[h.e].sub};
  const u32 e = newenv(from, p, nsub++, 0), all = ROW(j, 3);
  if (unsure || !all) GIVE_UP(NONE);
  const u32 k = nkind;
  for (u32 i = 1; i <= dw[all]; i++) {
    const u32 q = constof(item(all, i));
    if (q == NONE || ROW(q, 1) != 2 || ROW(q, 8) != p || nkind == KINDS) GIVE_UP(NONE);
    kinds[nkind++] = (Kind){q, e, levels_(h.t), env[h.e].sub};
  }
  u32 mine = k, found = NONE;
  while (mine < nkind && ROW(kinds[mine].j, 0) != a) mine++;
  if (mine == nkind) GIVE_UP(NONE);
  // Two motives can have one text: the tables drop binder names, kinds and annotations.
  for (u32 m = nown; m < motives; m++) {
    const u32 u = overtype(m, ROW(j, 9));
    soft = 0;
    if (u == NONE || othertype(mine, u, depth)) { if (unsure) return NONE; continue; }
    if (unsure || soft || found != NONE) GIVE_UP(NONE);
    found = m;
  }
  if (found < k) { nkind = k; return found; }
  if (closed) GIVE_UP(NONE);
  for (u32 i = k; i < nkind; i++) if (i >= motives || othermotive(i)) { wrong = 1; return NONE; }
  return mine;
}
static void visit(u32 t, u32 e, u32 in) {
  if (wrong || spent()) return;
  const Seen key = {t, bornof(t, e), fixedterm(t, e) ? 0 : in, VISIT << 28};
  if (gone(key)) return;
  keepseen(key);
  const u32 k = kind_(t);
  if (k == PI || k == LAM) { visit(left(t), e, in); visit(right(t), e, in + 1); return; }
  if (k == LET) { const u64 a = 3ull * idx(t); visit((u32)lt[a], e, in); visit((u32)lt[a + 1], e, in); visit((u32)lt[a + 2], e, in + 1); return; }
  if (k == PROJ) { visit((u32)jt[3ull * idx(t) + 2], e, in); return; }
  if (k != APP && k != BVAR) return;
  const u32 at = nspine, had = nkind;
  const Mark m = mark_();
  const Bound h = unroll(t, e, in);
  const u32 n = numberof(h, at);
  if (n == NONE || n < nown) {
    if (!is(h.t, CONST) && !is(h.t, BVAR)) visit(h.t, h.e, 0);
    for (u32 i = nspine; i-- > at;) visit(spine[i].t, spine[i].e, 0);
  }
  nspine = at;
  if (nkind == had) release(m);
}
static u32 recursive(u32 t, u32 e) {
  if (!has(t, e, 0, 0)) return NONE;
  const u32 at = nspine;
  Bound h = reduced(t, e);
  for (; !unsure && is(h.t, PI) && nspine == at; h = reduced(right(h.t), e)) { e = room(h.e, 1); if (unsure) break; push(e, np); }
  const u32 k = numberof(h, at), j = is(h.t, CONST) ? constof(idx(h.t)) : NONE;
  if (k == NONE && (j == NONE || ROW(j, 1) != 2)) unsure = 1;
  nspine = at;
  return k;
}

static u32 place_, below;
static int binder_(u32 kind, u32 t, u32 e) {
  if (!is(place_, kind) || othervar(t, e, left(place_), below)) return 1;
  place_ = right(place_); below++;
  return 0;
}
static u32 fields, fieldenv, result;
static int otherfields(u32 k, u32 c, u32 kind) {
  u32 t = ROW(c, 6);
  const u32 e = room(kinds[k].e, ROW(c, 12));
  if (unsure) return 0;
  for (u32 i = 0; i < env[kinds[k].e].n; i++) { if (!is(t, PI)) GIVE_UP(0); t = right(t); }
  fields = nrec = 0; fieldenv = e;
  for (; is(t, PI); t = right(t), fields++) {
    if (fields == ROW(c, 12)) GIVE_UP(0);
    const Bound a = unmarked(left(t), e);
    const u32 at = below;
    if (binder_(kind, left(t), e)) return 1;
    if (recursive(a.t, a.e) != NONE) recs[nrec++] = (Field){fields, a};
    if (unsure) return 0;
    push(e, at);
  }
  result = t;
  return 0;
}
static u32 rest_, whose;
static int otherindices(u32 t, u32 e, u32 u, u32 d) {
  const u32 at = nspine;
  const Bound h = reduced(t, e);
  const u32 k = numberof(h, at);
  if (k == NONE || unsure) { nspine = at; GIVE_UP(0); }
  const u32 p = env[kinds[k].e].n, n = nspine - at;
  if (n != p + ROW(kinds[k].j, 9)) { nspine = at; GIVE_UP(0); }
  int other = 0;
  for (u32 i = 0; !other && i < n - p; i++, u = left(u)) other = !is(u, APP) || differ(spine[at + i].t, spine[at + i].e, 0, right(u), d);
  nspine = at; rest_ = u; whose = k;
  return other;
}
static int otherhypothesis(u32 u, Field r, u32 kind) {
  const u32 from = below, f = entries[env[fieldenv].from + env[fieldenv].n - fields + r.i], behind = place_;
  u32 e = room(fieldenv, 0);
  if (unsure) return 0;
  shorten(e, env[e].n - (fields - r.i));
  place_ = u;
  const u32 at = nspine;
  u32 t = r.type.t;
  if (r.type.e != fieldenv) e = r.type.e;
  for (Bound b = reduced(t, e); is(b.t, PI) && nspine == at; b = reduced(t, e)) {
    const u32 level = below;
    e = room(b.e, 1);
    if (unsure) return 0;
    if (binder_(kind, left(b.t), e)) return 1;
    push(e, level);
    t = right(b.t);
  }
  nspine = at;
  const u32 d = below;
  u = place_; below = from; place_ = behind;
  if (unsure) return 0;
  if (!is(u, APP)) return 1;
  u32 v = right(u);
  for (u32 x = 0; x < d - from; x++, v = left(v)) if (!is(v, APP) || !isvar(right(v), x)) return 1;
  if (!isvar(v, d - 1 - f) || otherindices(t, e, left(u), d)) return 1;
  if (unsure) return 0;
  u32 h = rest_;
  if (kind == PI) return !isvar(h, d - 1 - np - whose);
  for (u32 x = np + motives + minors; x--; h = left(h)) if (!is(h, APP) || !isvar(right(h), d - 1 - x)) return 1;
  if (!is(h, CONST)) return 1;
  if (constof(idx(h)) == NONE) return 0;
  const u32 owner = recursorof(idx(h)), o = levels_(h);
  if (owner == NONE || (suffix ? nown + suffix - 1 : ownnumber(owner)) != whose || (o ? dw[o] : 0) != (rlist ? dw[rlist] : 0)) return 1;
  for (u32 x = 1; o && x <= dw[o]; x++) { const u64 l = rl[item(o, x)]; if (l >> 62 != 1 || ((u32)(l >> 31) & 0x7fffffff) != item(rlist, x)) return 1; }
  return 0;
}
static int othercase(u32 k, u32 c, u32 u, u32 d) {
  place_ = u; below = d;
  if (otherfields(k, c, PI)) return 1;
  for (u32 i = 0; i < nrec && !unsure; i++, place_ = right(place_), below++) if (!is(place_, PI) || otherhypothesis(left(place_), recs[i], PI)) return 1;
  if (unsure) return 0;
  if (!is(place_, APP) || otherindices(result, fieldenv, left(place_), below)) return 1;
  if (unsure) return 0;
  if (whose != k || !isvar(rest_, below - 1 - np - k)) return 1;
  u32 v = right(place_);
  for (u32 i = fields; i--; v = left(v)) if (!is(v, APP) || !isvar(right(v), below - 1 - (d + i))) return 1;
  const Env a = env[kinds[k].e];
  for (u32 i = a.n; i--; v = left(v)) {
    if (!is(v, APP)) return 1;
    const u32 x = entries[a.from + i];
    if (x & TERM ? differ(standsfor(x).t, standsfor(x).e, 0, right(v), below) : !isvar(right(v), below - 1 - x)) return 1;
  }
  return !is(v, CONST) || idx(v) != ROW(c, 0) || otherown(k, levels_(v));
}
static int otherfront(u32 u, u32 kind) {
  u32 t = ROW(kinds[0].j, 6), d = 0, m = 0;
  const u32 e = room(kinds[0].e, 0);
  if (unsure) return 0;
  for (shorten(e, 0); d < np; d++, t = right(t), u = right(u)) {
    if (!is(t, PI)) GIVE_UP(0);
    if (!is(u, kind)) return 1;
    if (same_[0][d] != left(u) + 1 && othervar(left(t), e, left(u), d)) return 1;
    same_[0][d] = left(u) + 1;
    push(e, d);
  }
  for (u32 k = 0; k < motives; k++, d++, u = right(u)) {
    if (!is(u, kind)) return 1;
    if (left(u) == motive[k]) continue;
    motive[k] = left(u);
    if (othermotive(k)) return 1;
  }
  for (u32 k = 0; k < nkind; k++) {
    const u32 o = ROW(kinds[k].j, 4);
    for (u32 i = 1; o && i <= dw[o]; i++, m++, d++, u = right(u)) {
      if (!is(u, kind)) return 1;
      const Mark before = mark_();
      if (same_[1][m] != left(u) + 1 && othercase(k, constof(item(o, i)), left(u), d)) return 1;
      if (unsure) return 0;
      release(before);
      same_[1][m] = left(u) + 1;
    }
  }
  place_ = u; below = d;
  return 0;
}
static int otherrule(u32 k, u32 c, u32 m, u32 u) {
  if (otherfront(u, LAM)) return 1;
  const u32 d = below;
  if (unsure || otherfields(k, c, LAM)) return 1;
  if (unsure) return 0;
  u32 v = place_;
  for (u32 i = nrec; i-- && !unsure; v = left(v)) if (!is(v, APP) || otherhypothesis(right(v), recs[i], LAM)) return 1;
  if (unsure) return 0;
  for (u32 i = fields; i--; v = left(v)) if (!is(v, APP) || !isvar(right(v), below - 1 - (d + i))) return 1;
  return !isvar(v, below - 1 - (np + motives + m));
}
static int otherrecursor(u32 j, u32 k) {
  const u32 n = ROW(kinds[k].j, 9), o = ROW(kinds[k].j, 4), count = large && o ? (u32)dw[o] : 0;
  if (ROW(j, 11) != motives || ROW(j, 12) != minors || !samelist(ROW(j, 5), rlist) || ROW(j, 9) != n || ROW(j, 7) != count) return 1;
  if (otherfront(ROW(j, 6), PI)) return 1;
  if (unsure) return 0;
  u32 u = place_, f = motive[k], d = below, m = 0;
  const u32 none = newenv(0, 0, 0, 0), e = room(none, np + k + n + 1);
  if (unsure) return 0;
  for (u32 i = 0; i < np + k; i++) push(e, i);
  for (u32 i = 0; i <= n; i++, u = right(u), f = right(f)) { if (!is(u, PI) || differ(left(f), e, 0, left(u), d)) return 1; push(e, d++); }
  for (u32 i = 0; i <= n; i++, u = left(u)) if (!is(u, APP) || !isvar(right(u), i)) return 1;
  if (!isvar(u, d - 1 - np - k)) return 1;
  for (u32 i = 0; i < k; i++) { const u32 q = ROW(kinds[i].j, 4); m += q ? (u32)dw[q] : 0; }
  for (u32 i = 0; i < count && !unsure; i++, m++) {
    const u64 g = 4ull * (ROW(j, 4) + i);
    const u32 c = constof(item(o, i + 1));
    const Mark before = mark_();
    if (gr[g] != item(o, i + 1) || gr[g + 1] != ROW(c, 12) || otherrule(k, c, m, (u32)gr[g + 2])) return 1;
    release(before);
  }
  return 0;
}
static int otherblock(u32 i) {
  const u64 b = 8ull * i;
  const u32 from = (u32)gd[b + 1], first = from + (u32)gd[b + 2] + (u32)gd[b + 3], n = (u32)gd[b + 4], all = ROW(from, 3);
  if (!n || !safe(from) || !all || dw[all] > KINDS) return 0;
  nentry = nenv = nbound = nkind = nsub = nspine = nseen = births = 0;
  unsure = wrong = closed = isrec = 0; fuel = FUEL;
  np = ROW(from, 8); large = ROW(from, 10) & LARGE; tlist = ROW(from, 5); rlist = ROW(first, 5); motives = ROW(first, 11);
  if (np > POOL / 2 || motives > KINDS || !safe(first)) return 0;
  subs[nsub++] = (Sub){0, 0, 0};
  for (u32 k = 0; k < np; k++) entries[nentry++] = k;
  const u32 e = newenv(0, np, 0, 0);
  nown = (u32)dw[all];
  for (; nkind < nown; nkind++) { const u32 j = constof(item(all, nkind + 1)); if (j == NONE || ROW(j, 1) != 2) return 0; kinds[nkind] = (Kind){j, e, 0, 0}; }
  u32 u = ROW(first, 6);
  for (u32 k = 0; k < np + motives; k++, u = right(u)) { if (!is(u, PI)) return 1; if (k >= np) motive[k - np] = left(u); }
  for (u32 k = 0; k < nown; k++) if (k >= motives || othermotive(k)) return !unsure;
  minors = 0;
  for (u32 k = 0; k < nkind; k++) {
    const u32 o = ROW(kinds[k].j, 4);
    for (u32 q = 1; o && q <= dw[o]; q++, minors++) {
      const u32 c = constof(item(o, q));
      if (c == NONE || ROW(c, 1) != 3) return 0;
      u32 t = ROW(c, 6), in = 0;
      for (u32 x = 0; x < env[kinds[k].e].n; x++) { if (!is(t, PI)) return 0; t = right(t); }
      visit(t, kinds[k].e, 0);
      for (; is(t, PI); t = right(t)) isrec |= has(left(t), kinds[k].e, in++, 0);
      if (unsure) return 0;
      if (wrong) return 1;
    }
  }
  closed = 1;
  if (motives != nkind || minors > POOL) return motives != nkind;
  for (u32 k = 0; k < nown; k++) if (ROW(kinds[k].j, 7) != nkind - nown || !(ROW(kinds[k].j, 10) & ISREC) != !isrec) return 1;
  for (u32 k = 0; k < np; k++) same_[0][k] = 0;
  for (u32 m = 0; m < minors; m++) same_[1][m] = 0;
  const Mark before = mark_();
  for (u32 j = first; j < first + n; j++) {
    const u32 t = recursorof(ROW(j, 0)), k = suffix ? nown + suffix - 1 : t != NONE ? ownnumber(t) : NONE;
    if (t == NONE || k >= nkind || otherrecursor(j, k)) return !unsure;
    if (unsure) return 0;
    release(before);
  }
  return 0;
}

#define NOTYPE NONE
#define SOMESORT (NONE - 1)
#define SOMEPI (NONE - 2)
enum { VARS = 1 << 12 };
static u32 nvar;
static Bound typed[VARS];
AI Bound plain_(u32 t) { return (Bound){t, 0}; }
static Bound known_(Bound a) { if (!unsure) return a; unsure = 0; return plain_(NOTYPE); }
static u32 fresh(u32 e, Bound type) {
  if (nvar == VARS) GIVE_UP(e);
  typed[nvar] = type;
  return with(e, nvar++);
}
static u32 sortof(u32 j) {
  u32 t = j != NONE ? kept_(ROW(j, 6)) : NONE;
  while (t != NONE && is(t, PI)) t = right(t);
  return t != NONE && is(t, SORT) ? idx(t) : NONE;
}
static int fixedsort(u32 j) { const u32 l = sortof(j); steps = 0; return l != NONE && always(l, 0); }
static int fixed(u32 j) {
  if (j == NONE) return 0;
  if (ROW(j, 1) == 1) return gd[8ull * ROW(j, 13)] == AXIOM && sortof(j) != NONE;
  return ROW(j, 1) == 2 || (ROW(j, 1) == 3 && fixedsort(constof(ROW(j, 3))));
}
static u32 variable(Bound h) {
  const u32 x = h.t < SOMEPI && is(h.t, BVAR) ? lookup(h.e, idx(h.t), 0) : NONE;
  if (unsure || x >= nvar) return NONE;
  u32 t = typed[x].t;
  while (t < SOMEPI && is(t, PI)) t = right(t);
  if (t < SOMEPI && is(t, SORT)) return x;
  const u32 at = nspine;
  const Bound g = typed[x].t < SOMEPI ? reduced(typed[x].t, typed[x].e) : plain_(NOTYPE);
  nspine = at;
  const u32 j = !unsure && g.t < SOMEPI && is(g.t, CONST) ? constof(idx(g.t)) : NONE;
  return j != NONE && ROW(j, 1) == 2 && ROW(j, 4) && dw[ROW(j, 4)] > 1 && fixedsort(j) ? x : NONE;
}
// The kind of head h of n arguments if no rule can change it: a sort, a function type, a literal, a fixed constant or a variable for types; else 0.
static u32 rigid(Bound h, u32 n) {
  if (h.t >= SOMEPI) return h.t == SOMESORT ? SORT : h.t == SOMEPI ? PI : 0;
  if (is(h.t, BVAR)) return variable(h) != NONE ? BVAR : 0;
  if (!is(h.t, CONST)) return !n && (is(h.t, SORT) || is(h.t, PI) || islit(h.t)) ? kind_(h.t) : 0;
  return fixed(constof(idx(h.t))) ? CONST : 0;
}
// The value of sort a, plus one, under assignment i; 0 if unknown.
static u32 sortat(Bound a, u32 i) {
  if (a.t == SOMESORT) return a.e ? levelat(a.e - 1, 0, i) + 2 : 0;
  return levelat(idx(a.t), env[a.e].sub, i) + 1;
}
static int apart(Bound a, Bound b) {
  if (a.t < SOMEPI && b.t < SOMEPI) {
    const Seen k = {a.t, bornof(a.t, a.e), b.t, bornof(b.t, b.e) | APART << 28};
    if ((a.t == b.t && k.e == bornof(b.t, b.e)) || gone(k)) return 0;
    keepseen(k);
  }
  const Mark m = mark_();
  const u32 at = nspine, had = nvar;
  const Bound f = a.t < SOMEPI ? known_(reduced(a.t, a.e)) : a;
  const u32 mid = nspine, k = rigid(f, mid - at);
  const Bound g = k && b.t < SOMEPI ? known_(reduced(b.t, b.e)) : b;
  const u32 n = nspine - mid, q = k ? rigid(g, n) : 0;
  int other = q && k != q && k != NAT && q != NAT;
  if (k == SORT && q == SORT) for (u32 i = 0; i < SEEDS; i++) { const u32 x = sortat(f, i), y = sortat(g, i); other |= x && y && x != y; }
  if (q && k == q && f.t < SOMEPI && g.t < SOMEPI) {
    if (k == NAT) other = idx(f.t) != idx(g.t);
    if (k == PI) {
      other = apart((Bound){left(f.t), f.e}, (Bound){left(g.t), g.e});
      const u32 e = other ? 0 : fresh(f.e, (Bound){left(f.t), f.e});
      if (!other && !unsure) other = apart((Bound){right(f.t), e}, (Bound){right(g.t), with(g.e, had)});
    }
    if (k == CONST || k == BVAR) {
      other = k == CONST ? idx(f.t) != idx(g.t) : variable(f) != variable(g);
      for (u32 i = 0; !other && n == mid - at && i < n; i++) other = apart(spine[at + i], spine[mid + i]);
    }
  }
  if (unsure) unsure = other = 0;
  nspine = at; nvar = had;
  release(m);
  return other;
}
static Bound pi_(Bound a) {
  const u32 at = nspine;
  const Bound f = a.t < SOMEPI ? known_(reduced(a.t, a.e)) : a;
  const u32 n = nspine - at;
  nspine = at;
  return f.t < SOMEPI && !n && is(f.t, PI) ? f : plain_(NOTYPE);
}
static Bound fieldtype(Bound s, u32 i) {
  const u32 at = nspine;
  const Bound h = s.t < SOMEPI ? known_(reduced(s.t, s.e)) : s;
  const u32 j = h.t < SOMEPI && is(h.t, CONST) ? constof(idx(h.t)) : NONE, o = j != NONE && ROW(j, 1) == 2 ? ROW(j, 4) : 0;
  const u32 c = o && dw[o] == 1 ? constof(item(o, 1)) : NONE, p = c != NONE ? ROW(c, 8) : 0, args = nspine - at;
  u32 t = c != NONE && args >= p && nsub < POOL ? kept_(ROW(c, 6)) : NOTYPE;
  u32 e = 0;
  if (t != NOTYPE) { subs[nsub] = (Sub){ROW(c, 5), levels_(h.t), env[h.e].sub}; e = newenv(0, 0, nsub++, 0); }
  for (u32 k = 0; t != NOTYPE && k < p + i; k++) {
    if (!is(t, PI)) { t = NOTYPE; break; }
    e = with(e, k < p ? bind(spine[at + args - 1 - k]) : INNER);
    t = right(t);
  }
  nspine = at;
  return t != NOTYPE && is(t, PI) ? known_((Bound){left(t), e}) : known_(plain_(NOTYPE));
}
static Bound typeof_(u32 v, u32 e) {
  const u32 at = nspine;
  Bound h = {v, e}, t = plain_(NOTYPE);
  for (;;) {
    h = unroll(h.t, h.e, 0);
    if (spent()) break;
    if (is(h.t, LAM) && nspine > at) { const u32 x = bind(spine[--nspine]); h = (Bound){right(h.t), with(h.e, x)}; }
    else if (is(h.t, LET)) { const u64 a = 3ull * idx(h.t); h = (Bound){(u32)lt[a + 2], with(h.e, bind((Bound){(u32)lt[a + 1], h.e}))}; }
    else break;
  }
  if (unsure) { nspine = at; return known_(t); }
  const u32 k = kind_(h.t);
  if (k == SORT) t = (Bound){SOMESORT, env[h.e].sub ? 0 : idx(h.t) + 1};
  else if (k == PI) t = plain_(SOMESORT);
  else if (k == LAM) t = plain_(SOMEPI);
  else if (k == NAT) t = plain_(kept);
  else if (k == BVAR) { const u32 x = lookup(h.e, idx(h.t), 0); if (x < nvar) t = typed[x]; }
  else if (k == PROJ) { const u64 a = 3ull * idx(h.t); t = fieldtype(typeof_((u32)jt[a + 2], h.e), (u32)jt[a + 1]); }
  else if (k == CONST && nsub < POOL) {
    const u32 j = constof(idx(h.t)), w = j == NONE ? NONE : kept_(ROW(j, 6));
    if (w != NONE) { subs[nsub] = (Sub){ROW(j, 5), levels_(h.t), env[h.e].sub}; t = (Bound){w, newenv(0, 0, nsub++, 0)}; }
  }
  while (nspine > at && t.t != NOTYPE) {
    const Bound f = pi_(t), a = spine[--nspine];
    t = f.t == NOTYPE ? f : known_((Bound){right(f.t), with(f.e, bind(a))});
  }
  nspine = at;
  return known_(t);
}
static int astray(u32 v, u32 e, Bound t) {
  const Mark m = mark_();
  const u32 had = nvar;
  int other = 0;
  while (!other && !unsure && !spent()) {
    const u32 k = kind_(v);
    const int typed_ = t.t < SOMEPI;
    const Seen key = {v, bornof(v, e), k == LAM ? t.t : 0, (k == LAM && typed_ ? bornof(t.t, t.e) : 0) | ASTRAY << 28};
    if (gone(key)) { other = k != LAM && apart(k == PI ? plain_(SOMESORT) : typeof_(v, e), t); break; }
    keepseen(key);
    if (k == LAM || k == PI) {
      const Bound f = k == LAM ? pi_(t) : plain_(NOTYPE), domain = {left(v), e};
      other = apart(plain_(k == LAM ? SOMEPI : SOMESORT), t) || astray(left(v), e, plain_(SOMESORT)) || (f.t != NOTYPE && apart(domain, (Bound){left(f.t), f.e}));
      const u32 x = nvar;
      e = fresh(e, domain); v = right(v);
      t = k == PI ? plain_(SOMESORT) : f.t == NOTYPE ? f : (Bound){right(f.t), with(f.e, x)};
    } else if (k == LET) {
      const u64 a = 3ull * idx(v);
      other = astray((u32)lt[a], e, plain_(SOMESORT)) || astray((u32)lt[a + 1], e, (Bound){(u32)lt[a], e});
      e = with(e, bind((Bound){(u32)lt[a + 1], e})); v = (u32)lt[a + 2];
    } else {
      other = apart(typeof_(v, e), t);
      for (; !other && is(v, APP); v = left(v)) {
        const Bound g = typeof_(left(v), e), f = pi_(g);
        other = apart(g, plain_(SOMEPI)) || astray(right(v), e, is(left(v), LAM) ? (Bound){left(left(v)), e} : f.t == NOTYPE ? f : (Bound){left(f.t), f.e});
      }
      if (!other && is(v, PROJ)) other = astray((u32)jt[3ull * idx(v) + 2], e, plain_(NOTYPE));
      else if (!other && (is(v, LAM) || is(v, LET))) other = astray(v, e, plain_(NOTYPE));
      break;
    }
  }
  unsure = 0;
  nvar = had;
  release(m);
  return other;
}
static u32 liesin(u32 v, u32 e, u32 i) {
  const Mark m = mark_();
  const u32 at = nspine, had = nvar;
  u32 x = 0;
  if (is(v, PI)) {
    const u32 a = liesin(left(v), e, i), d = fresh(e, (Bound){left(v), e}), b = unsure || spent() ? 0 : liesin(right(v), d, i);
    x = b == 1 || (a && b > a) ? b : b ? a : 0;
  } else {
    const Bound g = typeof_(v, e), f = g.t < SOMEPI ? known_(reduced(g.t, g.e)) : g;
    if (nspine == at && (f.t == SOMESORT || (f.t < SOMEPI && is(f.t, SORT)))) x = sortat(f, i);
  }
  if (unsure) unsure = x = 0;
  nspine = at; nvar = had;
  release(m);
  return x;
}
// Whether a field of constructor q surely lies in a universe above that of its type, which only `isImpredicative` (bit 3 of the flags) allows.
static int outgrown(u32 q) {
  const u32 j = constof(ROW(q, 3)), l = sortof(j);
  if (l == NONE || ROW(j, 10) & 1 << 3) return 0;
  u32 e = 0, n = 0;
  for (u32 t = kept_(ROW(q, 6)); t != NONE && is(t, PI) && !unsure; t = right(t), n++) {
    for (u32 i = 0; n >= ROW(q, 8) && i < SEEDS; i++) {
      const u32 limit = levelat(l, 0, i) + 1;
      if (!unsure && liesin(left(t), e, i) > limit) return 1;
    }
    e = fresh(e, (Bound){left(t), e});
  }
  unsure = 0;
  return 0;
}
static int mistyped(void) {
  int other = 0;
  fuel = 4 * FUEL; typing = 1;
  for (u32 i = 0; !other && i < gl[146]; i++) {
    const u64 b = 8ull * i;
    const u32 kind = (u32)gd[b], j = (u32)gd[b + 1], v = kind >= OPAQUE ? kept_((u32)gd[b + 5] | (kind == DEF ? 0 : PARAM)) : NONE;
    if (!safe(j) || (kind != IND && !distant)) continue;
    nentry = nbound = nspine = nvar = nseen = births = 0; nenv = nsub = 1; unsure = 0;
    env[0] = (Env){0, 0, 0, 0}; subs[0] = (Sub){0, 0, 0};
    put_nd(kept, ownid(OWN_Nat) != PARAM ? (u64)CONST << 58 | (u64)ownid(OWN_Nat) << 27 : (u64)BVAR << 58);
    nlit = 1;
    const u32 stated = kind == IND ? (u32)gd[b + 2] + (u32)gd[b + 3] : 1, t = kept_(ROW(j, 6));
    for (u32 q = j; t != NONE && !other && q < j + stated; q++) { other = astray(kept_(ROW(q, 6)), 0, plain_(SOMESORT)) || (ROW(q, 1) == 3 && outgrown(q)); nvar = 0; }
    other = other || (v != NONE && t != NONE && astray(v, 0, plain_(t)));
    while (nlit) put_nd(kept + --nlit, 0);
  }
  return other;
}
