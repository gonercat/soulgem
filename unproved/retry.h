// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// Asked again after a refusal: copies of the values, made anew by `make`; equal ones are one.
enum { COPIES = 1 << 16, FIRSTS = 64, C_INST = 4, C_LIST = 5, MAXVARS = 4095, HOLD = 1 << 18 };
typedef struct { u32 head, a, b, n, at; } Copy;
static Copy copy[COPIES];
static u32 ncopy, held[8 * COPIES], nheld, remade[COPIES], slots[2 * COPIES], first[FIRSTS][2], nfirst, showing, wides;
static u64 met[2 * COPIES][2];
static cell8 reads[MAXVARS];
static u32 hold[HOLD], nhold, nreads;  // A stack: no local of the image has an address.
static int nocopy;
static u32 cannot(void) { nocopy = 1; return 0; }
static int invalue(u32 k) { return k == V_VAR || k == V_HAPP || k == V_TYLAM; }
static u32 *spare(u32 n) { if (nhold + n > HOLD) { cannot(); return 0; } nhold += n; return hold + nhold - n; }
static u32 keepcopy(u32 head, u32 a, u32 b, u32 n, const u32 *in) {
  u64 h = ((u64)head << 32 | a) * K1 ^ b;
  for (u32 i = 0; i < n; i++) h = (h ^ h >> 29 ^ in[i]) * K1;
  u32 s = (u32)(h * K1 >> 47);
  for (; slots[s]; s = (s + 1) & (2 * COPIES - 1)) {
    const Copy *c = copy + slots[s];
    u32 i = 0;
    if (c->head == head && c->a == a && c->b == b && c->n == n) { while (i < n && held[c->at + i] == in[i]) i++; if (i == n) return slots[s]; }
  }
  if (ncopy == COPIES || nheld + n > 8 * COPIES) return cannot();
  copy[ncopy] = (Copy){head, a, b, n, nheld};
  for (u32 i = 0; i < n; i++) held[nheld++] = in[i];
  return slots[s] = ncopy++;
}
static u64 *seat(u64 key) { u32 s = (u32)(key * K1 >> 47); while (met[s][0] && met[s][0] != key) s = (s + 1) & (2 * COPIES - 1); return met[s]; }
static u32 note(u64 key, u32 c) { u64 *p = seat(key); p[0] = key; p[1] = c; return c; }
static u32 copylevel(u32 l) {
  if (!l || nocopy) return 0;
  const u64 key = 1ull << 32 | l, *p = seat(key), w = ln[l];
  if (p[0]) return (u32)p[1];
  const u32 k = (u32)(w >> 62), a = na_(w), b = nb_(w);
  return note(key, keepcopy(k, k == 1 ? a : copylevel(a), k < 2 ? 0 : copylevel(b), 0, 0));
}
static u32 copylist(u32 r) {
  if (!r || nocopy) return 0;
  const u32 n = (u32)li[r];
  u32 *in = spare(n);
  if (!in) return 0;
  for (u32 i = 0; i < n; i++) in[i] = copylevel((u32)li[r + 1 + i]);
  nhold -= n;
  return keepcopy(C_LIST, 0, 0, n, in);
}
static u32 copyinst(u32 i) { return i == 1 || nocopy ? 1 : keepcopy(C_INST, (u32)ip[i], copylist((u32)il[i]), 0, 0); }
static void readvar(u32 i, u32 under) {
  if (i < under) return;
  if ((i -= under) >= MAXVARS) { cannot(); return; }
  reads[i] = 1;
  if (i >= nreads) nreads = i + 1;
}
static void readvars(u32 t, u32 under) {
  const u64 m = mk[t], x = nd[t];
  if (!(m >> 30 & 1)) { for (u64 y = m & ((1u << 30) - 1); y; y &= y - 1) readvar((u32)__builtin_ctzll(y), under); return; }
  if (!wides || !--wides) { cannot(); return; }
  const u32 k = kindof(x);
  if (k == K_BVAR) readvar(la_(x), under);
  else if (k == K_APP) { readvars(na_(x), under); readvars(nb_(x), under); }
  else if (k == K_LAM || k == K_PI) { readvars(na_(x), under); readvars(nb_(x), under + 1); }
  else if (k == K_LET) { const cell32 *l = (t & WINTAG ? wt : lt) + 3ull * la_(x); readvars((u32)l[0], under); readvars((u32)l[1], under); readvars((u32)l[2], under + 1); }
  else if (k == K_PROJ) readvars((u32)projcells(t)[2], under);
}
static u32 textnode(u32 kind, u32 a, u32 b) {
  const u64 w = (u64)(kind == V_STR ? 54 : 55) << 58 | (u64)a << 27 | b;
  for (u32 t = (u32)GL(37); t-- > WINTAG;) if (nd[t] == w) return t;
  for (u32 t = (u32)GL(36); t-- > 0;) if (nd[t] == w) return t;
  return cannot();
}
static u32 numbernode(u32 v) {
  const u32 n = VB(v) & 0x7fffffff;
  const u32 *z = av + (VB(v) >> 31 ? (u32)RD_vm(v) : VA(v));
  for (u32 pass = 0; pass < 2; pass++) for (u32 low = pass ? 0 : WINTAG, t = (u32)GL(pass ? 36 : 37); t-- > low;) {
    if (nd[t] >> 58 != 53 || (nd[t] & 0x7ffffff) != n) continue;
    const u32 *y = ld + la_(nd[t]);
    u32 i = 0;
    while (i < n && y[i] == z[i]) i++;
    if (i == n) return t;
  }
  return cannot();
}
static u32 copyvalue(u32 v) {
  if (v == BLANK || nocopy) return 0;
  const u64 *p = seat(v);
  if (p[0]) return (u32)p[1];
  const u32 k = KIND(v), n = NARGS(v), a = VA(v), b = VB(v);
  u32 c = 0, *in;
  if (k == V_LAM || k == V_PI) {
    u32 j = 0;
    while (nreads) reads[--nreads] = 0;
    wides = 1 << 20;
    readvars(a, 0);
    const u32 top = nreads;
    if (!(in = spare(top))) return 0;
    for (u32 i = 0; i < top; i++) in[i] = reads[i];
    for (u32 i = 0; i < top; i++) if (in[i]) in[i] = copyvalue(args(v)[j++]);
    for (u32 i = 0; i < top / 2; i++) { const u32 x = in[i]; in[i] = in[top - 1 - i]; in[top - 1 - i] = x; }
    c = keepcopy(V_LAM << 28, a, copyinst(b), top, in);
    nhold -= top;
  } else if (k == V_STR || k == V_BYTES) c = keepcopy(V_LAM << 28, textnode(k, a, b), 1, 0, 0);
  else if (k == V_LIT && b) c = keepcopy(V_LAM << 28, numbernode(v), 1, 0, 0);
  else if (k == V_THK || !k || k > V_THK) c = cannot();
  else {
    if (!(in = spare(n))) return 0;
    for (u32 i = 0; i < n; i++) in[i] = copyvalue(args(v)[i]);
    c = keepcopy((k << 28) | BOUND(v), k == V_SORT ? copylevel(a) : invalue(k) ? copyvalue(a) : a, k == V_CAPP ? copylist(b) : b, n, in);
    nhold -= n;
  }
  return note(v, c);
}
static u32 listslot(u32 r) {
  if (!r) return 0;
  u64 h = li[r];
  for (u32 i = 1; i <= li[r]; i++) h = (h ^ li[r + i]) * K1, h ^= h >> 29;
  u32 s = (u32)(h * K1 >> 45);
  while (lx[s] && lx[s] != r) s = (s + 1) & ((1u << 19) - 1);
  return s;
}
static void remake(void) {
  remade[0] = 0; remade[1] = 1;
  for (u32 i = 2; i < ncopy; i++) {
    const Copy *c = copy + i;
    const u32 k = c->head >> 28, *in = held + c->at;
    u32 a = c->a, b = c->b;
    for (u32 j = 0; j < c->n; j++) W_note(0, j, c->head == C_LIST || in[j] ? remade[in[j]] : BLANK);
    if (!k) { if (c->head == C_LIST) a = c->n; else { if (c->head != 1 && c->head < C_INST) a = remade[a]; b = remade[b]; } }
    else { if (k == V_SORT || invalue(k)) a = remade[a]; if (k == V_CAPP || k == V_LAM) b = remade[b]; }
    remade[i] = (u32)W_make(c->head | (k ? c->n << 16 : 0), a, b, c->head == C_INST || k == V_CAPP ? listslot(b) : 0);
  }
}
static void copies(void) {
  ncopy = 2;
  nheld = nhold = 0;
  nocopy = 0;
  for (u32 i = 0; i < 2 * COPIES; i++) slots[i] = 0, met[i][0] = 0;
}
static int another(void) {
  const u32 a = (u32)st[GAP], b = (u32)st[GAP + 1];
  if (!a || nfirst == FIRSTS) return 0;
  if (!nfirst) { showing = 0; copies(); }
  nocopy = 0;
  nhold = 0;
  for (u32 i = 0; i < 2 * COPIES; i++) met[i][0] = 0;
  const u32 x = copyvalue(a), y = copyvalue(b);
  if (nocopy) return 0;
  for (u32 i = 0; i < nfirst; i++) if ((first[i][0] == x && first[i][1] == y) || (first[i][0] == y && first[i][1] == x)) return 0;
  for (u32 i = nfirst++; i > showing; i--) first[i][0] = first[i - 1][0], first[i][1] = first[i - 1][1];
  first[showing][0] = x; first[showing][1] = y;
  return 1;
}
enum { STORED = 1 << 20 };
// Numbers replace what the store held, so `stuck` finds only what the next attempt makes.
static void wash(void) {
  u32 n = 2;
  while (n < STORED && KIND(n)) n++;
  if (n < STORED) for (u32 i = 2; i < n; i++) W_make(V_LIT << 28, i, 0, 0);
  forget();
}
static int stuck(u32 a) {
  u32 n = 0;
  LOW->owedA = 0;
  copies();
  for (u32 v = 2; KIND(v); v++) {
    if (v == STORED) return 0;
    if (KIND(v) != V_CAPP || VA(v) != a || (FULL(v) && FULL(v) != v)) continue;
    const u32 c = copyvalue(v);
    if (nocopy || n == FIRSTS) return 0;
    first[n++][0] = c;
  }
  remake();
  u32 found = 0;
  for (u32 i = 0; i < n; i++) {
    const u32 v = remade[first[i][0]], k = (u32)W_eqpush(v, BLANK), x = k ? (u32)W_eqgo(k, 0, GO_WHNF) : 0, at = st[GAP] ? GAP : GAP + 2, p = (u32)st[at], q = (u32)st[at + 1];
    if (!k) return 0;
    W_eqclose(k);
    if (!p && x && !(KIND(x) == V_CAPP && VA(x) == a)) continue;
    if (!p || !apart(p, q)) return 0;
    found = 1;
  }
  return found;
}
static int owing(void) {
  if (!LOW->owedA) return 0;
  copies();
  const u32 x = copyvalue(LOW->owedA), y = copyvalue(LOW->owedB);
  LOW->owedA = 0;
  if (nocopy || !x || !y) return 0;
  remake();
  LOW->badA = remade[x];
  LOW->badB = remade[y];
  return 1;
}
static int retry(u32 r) {
  if (nfirst) remake();
  for (showing = 0; showing < nfirst; showing++) conv(remade[first[showing][0]], remade[first[showing][1]]);
  return finish(r);
}
