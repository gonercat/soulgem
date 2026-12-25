// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// For each table entry an id, for each item group the names to open. MISSING: not in the file.
enum { MISSING = 4294967294u, FOUND = 4000, PLACES = 1 << 13 };
static u32 variant;
#define TABLE_AT(n, i, u) ((i) < (u) ? n##U[i] : variant ? n##B[(i) - (u)] : n##A[(i) - (u)])
AI u32 hint(u32 e) { return (u32)st[HINT + e]; }
AI u32 rowof(u32 a) { return a <= lastname ? (u32)ci[a] : 0; }
static u32 valueof(u32 a) { const u32 r = rowof(a); return r && ck[r] == 4 && cp[r] ? (u32)cp[r] - 1 : MISSING; }
AI u32 leftof(u64 x) { return (u32)(x >> 31) & 0x7fffffff; }
AI u32 rightof(u64 x) { return (u32)x & 0x7fffffff; }
AI u32 indexof(u64 x) { return (u32)(x >> 27) & 0x7fffffff; }

static u32 namehint(u32 q, u32 n, u32 at) {
  if (q > lastname) return MISSING;
  for (u32 i = q ? heads[q - 1] : 0; i < heads[q]; i++) {
    const u32 a = (u32)n2[i];
    if (namecell(a, 0) != 1 || namecell(a, 3) != n) continue;
    const P s = nb + namecell(a, 2);
    u32 j = 0;
    while (j < n && s[j] == (u8)(TABLE_AT(byte, at + j / 4, UBYTES) >> 8 * (j % 4))) j++;
    if (j == n) return a;
  }
  return MISSING;
}
static int reached;
static u32 newnodes, newprojs, newwords;
static u32 termhint(u64 x, u32 mask) {
  for (u32 e = E_ZERO; ; e = E_SUCC) {
    const u32 r = rowof(hint(e));
    if (r && nd[ct[r]] == x) return (u32)ct[r];
    if (e == E_SUCC) break;
  }
  const u32 t = newnodes++;
  NEED(t < WIDE);
  put_nd(t, x); put_mk(t, mask);
  return t;
}
static u32 argument(u32 t, u32 f, u32 n, u32 k) {
  if (t == MISSING || f > lastname) return MISSING;
  while (nd[t] >> 62 == LAM) t = rightof(nd[t]);
  u32 c = 0;
  for (u32 s = t; nd[s] >> 62 == APP; s = leftof(nd[s])) c++;
  if (c < n) return MISSING;
  for (; c > k + 1; c--) t = leftof(nd[t]);
  const u32 a = rightof(nd[t]);
  while (nd[t] >> 62 == APP) t = leftof(nd[t]);
  return nd[t] >> 58 == CONST && indexof(nd[t]) == f ? a : MISSING;
}
static void holes(void) {
  const u32 gcd = valueof(hint(E_GCD)), bits = valueof(hint(E_BITS)), ops[3] = {E_LAND, E_LOR, E_XOR};
  for (u32 k = 0; k < 4; k++) { put_st(HINT + 1 + k, argument(gcd, hint(E_FIX), 4, k)); put_st(HINT + 6 + k, argument(bits, hint(E_FIX), 4, k)); }
  put_st(HINT + 5, bits != MISSING && nd[bits] >> 62 == LAM ? leftof(nd[bits]) : MISSING);
  for (u32 k = 0; k < 3; k++) put_st(HINT + 10 + k, argument(valueof(hint(ops[k])), hint(E_BITWISE), 1, 0));
}
static u32 entry(u32 e) {
  const u32 w = TABLE_AT(ent, e, UENTS), kind = w >> 28, a = w >> 14 & 0x3fff, b = w & 0x3fff, x = hint(a), y = hint(b);
  if (kind == 9 || kind == 12) return 0;
  if (kind == 3) return termhint((u64)BVAR << 58 | (u64)a << 27, 1u << a);
  if (kind == 6) return termhint((u64)NAT << 58 | (u64)(w & 0xfffffff) << 27, 0);
  if (x == MISSING) return MISSING;
  if (kind == 13) return namehint(x, b & 31, b >> 5);
  if (kind == 4) return termhint((u64)SORT << 58 | (u64)x << 27, 0);
  if (kind == 10) { for (u32 l = x + 1; l < gl[35]; l++) if (rl[l] >> 31 == x) return l; return MISSING; }
  if (kind == 11) {
    if (!b) return 0;
    const u32 o = newwords;
    NEED(o + b < 1u << 27);
    put_dw(o, b);
    for (u32 i = 1; i <= b; i++) put_dw(o + i, x);
    newwords += b + 1;
    return o;
  }
  if (y == MISSING) return MISSING;
  if (kind == 5 && !rowof(x)) return MISSING;
  if (kind == 5) return termhint((u64)CONST << 58 | (u64)x << 27 | y, 0);
  if (kind == 7) {
    const u32 r = newprojs++;
    put_jt(3ull * r, x); put_jt(3ull * r + 1, 0); put_jt(3ull * r + 2, y);
    return termhint((u64)PROJ << 58 | (u64)r << 27, (u32)mk[y]);
  }
  return termhint((u64)kind << 62 | (u64)x << 31 | y, (u32)mk[x] | (u32)mk[y] >> (kind != APP));
}

static u32 found[FOUND], from[FOUND], place[PLACES], nfound, opened, wanted[256], nwanted;
static u8 chosen[FOUND];
static u32 *spot(u32 a) { u32 s = a * 0x9e3779b1u >> 19; while (place[s] && found[place[s] - 1] != a) s = (s + 1) & (PLACES - 1); return &place[s]; }
static void meet(u32 a) {
  u32 *s = spot(a);
  if (*s || nfound == FOUND) return;
  found[nfound] = a; from[nfound] = opened; *s = ++nfound;
  const u32 r = rowof(a), o = r && ROW(r - 1, 1) == 2 ? ROW(r - 1, 4) : 0;
  for (u32 i = 1; o && i <= dw[o]; i++) meet((u32)dw[o + i]);
}
static void meetall(u32 t) {
  const u64 x = nd[t];
  if (x >> 62 < 3) { meetall(leftof(x)); meetall(rightof(x)); }
  else if (x >> 58 == CONST) meet(indexof(x));
  else if (x >> 58 == LET) for (u32 k = 0; k < 3; k++) meetall((u32)lt[3ull * indexof(x) + k]);
  else if (x >> 58 == PROJ) meetall((u32)jt[3ull * indexof(x) + 2]);
}
static void restart(u32 at, u32 n) {
  for (u32 i = 0; i < PLACES; i++) place[i] = 0;
  nfound = 0; opened = NONE;
  for (u32 i = 0; i < n; i++) meet(indexof(nd[hint(TABLE_AT(pair, at + i, UPAIRS))]));
}
static void open_(u32 i) {
  const u32 r = rowof(found[i]);
  opened = i;
  if (!r) return;
  if (ck[r] == 4 && cp[r]) meetall((u32)cp[r] - 1);
  meetall((u32)ct[r]);
}
static void want(u32 a) { for (u32 i = 0; i < nwanted; i++) if (wanted[i] == a) return; NEED(nwanted < 256); wanted[nwanted++] = a; }
static void wantall(u32 t) {
  const u64 x = nd[t];
  if (x >> 62 < 3) { wantall(leftof(x)); wantall(rightof(x)); }
  else if (x >> 58 == CONST) want(indexof(x));
  else if (x >> 58 == NAT) { want(hint(E_ZERO)); want(hint(E_SUCC)); }
  else if (x >> 58 == LET) for (u32 k = 0; k < 3; k++) wantall((u32)lt[3ull * indexof(x) + k]);
  else if (x >> 58 == PROJ) { want((u32)jt[3ull * indexof(x)]); wantall((u32)jt[3ull * indexof(x) + 2]); }
}
static u32 kin(u32 a) {
  const u32 r = rowof(a);
  if (r) for (u32 i = 0; i < nfound; i++) { const u32 q = rowof(found[i]); if (q && ROW(q - 1, 13) == ROW(r - 1, 13)) return i + 1; }
  return 0;
}
static u32 group(u32 at, u32 n, u32 cell) {
  restart(at, n);
  for (u32 i = 0; i < FOUND; i++) chosen[i] = 0;
  u32 left = 0;
  for (u32 i = 0; ; i++) {
    while (left < nwanted && kin(wanted[left])) left++;
    if (left == nwanted || i == nfound) break;
    open_(i);
  }
  if (left < nwanted) { reached = 0; return cell; }
  for (u32 k = 0; k < nwanted; k++) for (u32 i = from[kin(wanted[k]) - 1]; i != NONE && !chosen[i]; i = from[i]) chosen[i] = 1;
  u32 m = 0;
  for (u32 i = 0; i < nfound; i++) if (chosen[i]) { if (++m == 64) break; put_st(cell++, found[i] + 1); }
  return cell;
}
static int litctor(u32 j, u32 c, u32 n, u32 a) {
  if (j >= ncs || !safe(j) || ROW(j, 0) != c || dw[ROW(j, 5)]) return 0;
  u32 t = ROW(j, 6);
  for (; n; n--) { if (nd[t] >> 62 != PI) return 0; t = rightof(nd[t]); }
  return nd[t] >> 58 == CONST && indexof(nd[t]) == a && !dw[(u32)nd[t] & ((1u << 27) - 1)];
}
static int olderstring(u32 j) {
  if (j == NONE || !safe(j) || ROW(j, 1) != 2 || ROW(j + 1, 1) != 3) return 0;
  const u64 x = nd[ROW(j + 1, 6)];
  return x >> 62 == PI && nd[(u32)(x >> 31) & 0x7fffffff] >> 62 == APP && nd[rightof(x)] >> 58 == CONST;
}
// Counter 258: bit 0: `Nat` is not Lean's; bit 1: `String` is not. IRREGULAR: no reason for exit 1.
enum { IRREGULAR = 4 };
static void littypes(void) {
  static const struct { u32 type, ctor[2]; u8 binders[2]; } of[3] = {{E_NAT, {E_ZERO, E_SUCC}, {0, 1}}, {E_STRING, {E_OFBYTES, 0}, {2, 0}}, {E_BYTES, {E_MKBYTES, 0}, {1, 0}}};
  u32 wrong = 0;
  for (u32 i = 0; i < 3; i++) {
    const u32 a = hint(of[i].type), j = constof(a);
    int good = j != NONE && safe(j);
    for (u32 k = 0; good && k < 2 && of[i].ctor[k]; k++) good = litctor(j + 1 + k, hint(of[i].ctor[k]), of[i].binders[k], a);
    put_gl(16 + i, good ? a : 0);
    if (!i && j != NONE && !(good && gd[8ull * ROW(j, 13) + 7])) wrong = 1;
    if (i == 1 && j != NONE && !good && !olderstring(j)) wrong |= 2;
  }
  if (format == 320) put_gl(258, wrong);
}
static void hints(void) {
  variant = 1;
again:
  newnodes = (u32)gl[36]; newprojs = nprojs; newwords = words;
  for (u32 pass = 0; pass < 2; pass++) {
    if (pass) holes();
    for (u32 e = 0; e < ENTS; e++) { const u32 kind = TABLE_AT(ent, e, UENTS) >> 28; if (kind != 8 && (kind < 9) == pass) put_st(HINT + e, entry(e)); }
    if (variant && hint(E_LOOP) == MISSING) { variant = 0; goto again; }
  }
  put_st(FLAG, variant);
  reached = 1;
  u32 cell = HOP + 1024;
  for (u32 i = 0, k; i < ITEMSN; i = k) {
    const u32 g = TABLE_AT(item, i, UITEMS) & 0xff;
    int known = 1;
    for (u32 j = 0; j < (g & 3); j++) known &= hint(TABLE_AT(pair, (g >> 2) + j, UPAIRS)) != MISSING;
    nwanted = 0;
    for (k = i; k < ITEMSN && (k == i || !(TABLE_AT(item, k, UITEMS) & 3)); k++) {
      const u32 w = TABLE_AT(item, k, UITEMS), type = w >> 20, term = w >> 8 & 0xfff;
      if (hint(term) == MISSING || (type && hint(type) == MISSING)) { known = 0; continue; }
      wantall(hint(term));
      if (type) wantall(hint(type));
    }
    put_st(HOP + i, cell);
    if (known) cell = group(g >> 2, g & 3, cell);
    if (variant && !reached) { variant = 0; goto again; }
    put_st(cell++, 0);
    NEED(cell + 64 < FLAG);
  }
  littypes();
}
