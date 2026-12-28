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
// Terms made from the file's own definitions: each is a function of numbers x y z and proofs, without free variables.
_Static_assert(MADE == FLAG + 1, "cell of the count");
enum { MADEMAX = 1 << 12, WORK = 1 << 16, SPINE = 16, A_DEF = 4, A_TYPE = 2 };
static u32 part_of[SPINE], nparts, putin[SPINE], nputin, fornames, bylevels, effort, lists_[8];
static u32 make(u64 x, u32 mask) {
  for (u32 t = (u32)gl[36]; t < newnodes; t++) if (nd[t] == x) return t;
  return newnodes - (u32)gl[36] < MADEMAX ? termhint(x, mask) : MISSING;
}
static u32 pair_(u32 kind, u32 a, u32 b) {
  if (a == MISSING || b == MISSING || ((u32)mk[a] | (u32)mk[b]) >> 30) return MISSING;
  return make((u64)kind << 62 | (u64)a << 31 | b, (u32)mk[a] | (u32)mk[b] >> (kind != APP));
}
static u32 var(u32 k) { return k < 30 ? make((u64)BVAR << 58 | (u64)k << 27, 1u << k) : MISSING; }
static u32 constant(u32 a, u32 list) { return rowof(a) ? make((u64)CONST << 58 | (u64)a << 27 | list, 0) : MISSING; }
static u32 field(u32 at, u32 t) {
  if (t == MISSING || mk[t] >> 30) return MISSING;
  const u32 name = (u32)jt[3ull * at], i = (u32)jt[3ull * at + 1];
  for (u32 q = nprojs; q < newprojs; q++) if (jt[3ull * q] == name && jt[3ull * q + 1] == i && jt[3ull * q + 2] == t) return make((u64)PROJ << 58 | (u64)q << 27, (u32)mk[t]);
  put_jt(3ull * newprojs, name); put_jt(3ull * newprojs + 1, i); put_jt(3ull * newprojs + 2, t);
  return make((u64)PROJ << 58 | (u64)newprojs++ << 27, (u32)mk[t]);
}
static u32 raise_(u32 t, u32 by, u32 k) {
  if (t == MISSING || mk[t] >> 30 || !effort) return MISSING;
  if (!((u32)mk[t] >> k)) return t;
  effort--;
  const u64 x = nd[t];
  if (x >> 62 < 3) return pair_((u32)(x >> 62), raise_(leftof(x), by, k), raise_(rightof(x), by, k + (x >> 62 != APP)));
  return x >> 58 == BVAR ? var(indexof(x) + by) : x >> 58 == PROJ ? field(indexof(x), raise_((u32)jt[3ull * indexof(x) + 2], by, k)) : MISSING;
}
// Variable k becomes `by`, the later ones move down.
static u32 replacing(u32 t, u32 k, u32 by) {
  if (t == MISSING || by == MISSING || mk[t] >> 30 || !effort) return MISSING;
  if (!((u32)mk[t] >> k)) return t;
  effort--;
  const u64 x = nd[t];
  if (x >> 62 < 3) return pair_((u32)(x >> 62), replacing(leftof(x), k, by), replacing(rightof(x), k + (x >> 62 != APP), by));
  if (x >> 58 == BVAR) return indexof(x) > k ? var(indexof(x) - 1) : raise_(by, k, 0);
  return x >> 58 == PROJ ? field(indexof(x), replacing((u32)jt[3ull * indexof(x) + 2], k, by)) : MISSING;
}
// The value of a level under the names `fornames` with the levels `bylevels`.
static u32 height(u32 l) {
  const u64 w = l ? rl[l] : 0;
  const u32 a = leftof(w), b = rightof(w);
  if (!l) return 0;
  if (w >> 62 == 0) return height(a) + 1;
  if (w >> 62 == 1) { for (u32 i = 1; i <= dw[fornames]; i++) if (dw[fornames + i] == a && i <= dw[bylevels]) return rl[(u32)dw[bylevels + i]] >> 31 ? 2 : dw[bylevels + i] != 0; return 2; }
  const u32 x = height(a), y = height(b);
  return w >> 62 == 3 && !y ? 0 : x > y ? x : y;
}
static u32 listof(u32 o) {
  const u32 n = (u32)dw[o];
  u32 bits = 0, one = 1;
  if (!n) return 0;
  if (n > 2) return MISSING;
  for (u32 i = 1; i <= n; i++) { const u32 v = height((u32)dw[o + i]); if (v > 1) return MISSING; bits |= v << (i - 1); }
  while (one < gl[35] && rl[one] >> 31) one++;
  if (one >= gl[35]) return MISSING;
  u32 *const at = &lists_[(n - 1) * 4 + bits];
  if (!*at) {
    *at = newwords;
    NEED(newwords + n < 1u << 27);
    put_dw(newwords, n);
    for (u32 i = 0; i < n; i++) put_dw(newwords + 1 + i, bits >> i & 1 ? one : 0);
    newwords += n + 1;
  }
  return *at;
}
// The variables from k on are replaced by `putin`, the level names by their values.
static u32 fill(u32 t, u32 k) {
  if (t == MISSING || (mk[t] >> 30 & 1) || !effort) return MISSING;
  if (!(mk[t] >> 31) && !((u32)mk[t] >> k)) return t;
  effort--;
  const u64 x = nd[t];
  if (x >> 62 < 3) return pair_((u32)(x >> 62), fill(leftof(x), k), fill(rightof(x), k + (x >> 62 != APP)));
  if (x >> 58 == BVAR) { const u32 i = indexof(x); return i < k ? t : i - k < nputin ? raise_(putin[nputin - 1 - (i - k)], k, 0) : MISSING; }
  if (x >> 58 == PROJ) return field(indexof(x), fill((u32)jt[3ull * indexof(x) + 2], k));
  if (x >> 58 == LET) return replacing(fill((u32)lt[3ull * indexof(x) + 2], k + 1), 0, fill((u32)lt[3ull * indexof(x) + 1], k));
  if (x >> 58 != CONST) return MISSING;
  const u32 list = listof((u32)x & ((1u << 27) - 1));
  return list == MISSING ? MISSING : constant(indexof(x), list);
}
static int isconst(u32 t, u32 a) { return nd[t] >> 58 == CONST && indexof(nd[t]) == a; }
static u32 headof(u32 t) { while (nd[t] >> 62 == APP) t = leftof(nd[t]); return nd[t] >> 58 == CONST ? rowof(indexof(nd[t])) : 0; }
// `f a` with a definition f from numbers to numbers.
static int isfuel(u32 t) {
  if (nd[t] >> 62 != APP || nd[leftof(nd[t])] >> 58 != CONST) return 0;
  const u32 r = headof(t), nat = hint(E_NAT);
  if (!r || ck[r] != A_DEF) return 0;
  const u64 x = nd[ct[r]];
  return x >> 62 == PI && isconst(leftof(x), nat) && isconst(rightof(x), nat);
}
// Argument i of the head t is a proof about argument `fuel`: its type mentions that argument.
static int about(u32 t, u32 i, u32 fuel) {
  const u32 r = nd[t] >> 58 == CONST ? rowof(indexof(nd[t])) : 0;
  u32 a = r ? (u32)ct[r] : 0, n = nparts - 1;
  for (; a && nd[a] >> 62 == PI && n > i; n--) a = rightof(nd[a]);
  return a && nd[a] >> 62 == PI && fuel - i - 1 < 30 && mk[leftof(nd[a])] >> (fuel - i - 1) & 1;
}
static u32 smaller;
static u32 lessthan(u32 by, u32 a, u32 b) { return pair_(APP, by == MISSING ? MISSING : pair_(APP, by, a), b); }
// The loop of an operation that calls itself with fuel: `op x y` is unfolded until the fuel shows, and z takes its place.
static u32 fueled(u32 op) {
  u32 t = valueof(op), fuel = NONE;
  const u32 nat = constant(hint(E_NAT), 0);
  effort = WORK; part_of[0] = var(2); part_of[1] = var(3); nparts = 2;
  for (u32 step = 0; step < 64 && t != MISSING; step++) {
    for (; nd[t] >> 62 == APP; t = leftof(nd[t])) { if (nparts == SPINE) return MISSING; part_of[nparts++] = rightof(nd[t]); }
    for (u32 i = 0; i < nparts; i++) if (part_of[i] == MISSING) return MISSING; else if (isfuel(part_of[i])) fuel = i;
    if (fuel != NONE) break;
    fornames = bylevels = nputin = 0;
    if (nd[t] >> 58 == CONST) {
      const u32 a = indexof(nd[t]), j = constof(a), v = valueof(a);
      if (j == NONE || v == MISSING) return MISSING;
      fornames = ROW(j, 5); bylevels = (u32)nd[t] & ((1u << 27) - 1); t = v;
    } else if (nd[t] >> 62 != LAM) return MISSING;
    for (; nd[t] >> 62 == LAM && nparts; t = rightof(nd[t])) putin[nputin++] = part_of[--nparts];
    t = fill(t, 0);
  }
  if (fuel == NONE || t == MISSING) return MISSING;
  const u32 head = t;
  for (u32 i = nparts; i--; ) {
    t = pair_(APP, t, i == fuel ? var(1) : i < fuel && about(head, i, fuel) ? var(0) : part_of[i]);
    if (t == MISSING) return MISSING;
  }
  t = pair_(LAM, lessthan(smaller, var(2), var(0)), t);
  for (u32 i = 0; i < 3; i++) t = pair_(LAM, nat, t);
  return t;
}
// The loop of division: its type has the numbers x y z and the proofs of x < z and 0 < y, in some smaller.
static u32 divider(u32 op) {
  const u32 nat = hint(E_NAT);
  restart(0, 0); meet(op); effort = WORK;
  for (u32 i = 0; i < nfound && i < 256; i++) {
    const u32 r = rowof(found[i]), c = found[i];
    u32 t = r && ck[r] == A_DEF && !(mk[ct[r]] >> 31) ? (u32)ct[r] : 0, n = 0, x = NONE, y = NONE, z = NONE, l = MISSING, numbers = 0, proofs = 0;
    for (; t && nd[t] >> 62 == PI && n < 6; t = rightof(nd[t]), n++) {
      const u32 b = leftof(nd[t]);
      if (isconst(b, nat)) { numbers++; continue; }
      if (nd[b] >> 62 != APP || nd[leftof(nd[b])] >> 62 != APP) { n = 9; break; }
      const u32 v = rightof(nd[b]), u = rightof(nd[leftof(nd[b])]);
      proofs++;
      if (nd[v] >> 58 != BVAR) { n = 9; break; }
      if (nd[u] >> 58 == BVAR) { x = n - 1 - indexof(nd[u]); z = n - 1 - indexof(nd[v]); l = leftof(nd[leftof(nd[b])]); } else y = n - 1 - indexof(nd[v]);
    }
    if (n == 5 && numbers == 3 && proofs == 2 && isconst(t, nat) && x != NONE && y != NONE && x != y && y != z && x != z && !mk[l]) {
      u32 f = constant(c, 0);
      const u32 succ = constant(hint(E_SUCC), 0), zero = constant(hint(E_ZERO), 0), num = constant(nat, 0);
      t = (u32)ct[r];
      for (u32 k = 0; k < 5 && f != MISSING; k++, t = rightof(nd[t])) {
        const u32 b = leftof(nd[t]);
        f = pair_(APP, f, k == x ? var(4) : k == z ? var(2) : k == y ? pair_(APP, succ, var(3)) : nd[rightof(nd[leftof(nd[b])])] >> 58 == BVAR ? var(1) : var(0));
      }
      f = pair_(LAM, lessthan(l, zero, pair_(APP, succ, var(2))), f);
      f = pair_(LAM, lessthan(l, var(2), var(0)), f);
      for (u32 k = 0; k < 3; k++) f = pair_(LAM, num, f);
      if (smaller == MISSING) smaller = l;
      return f;
    }
    open_(i);
  }
  return MISSING;
}
// `n < n + 1` and `a < b -> a < b + 1`, from the type of `<=` with its two constructors.
static void ordering(void) {
  const u32 nat = hint(E_NAT), num = constant(nat, 0), succ = constant(hint(E_SUCC), 0);
  if (smaller == MISSING) return;
  restart(0, 0); meetall(smaller);
  for (u32 i = 0; i < nfound && i < 256; i++) {
    const u32 c = found[i], j = constof(c), o = j != NONE && ROW(j, 1) == A_TYPE ? ROW(j, 4) : 0;
    const u64 x = o && dw[o] == 2 ? nd[ROW(j, 6)] : 0;
    if (x >> 62 == PI && isconst(leftof(x), nat) && nd[rightof(x)] >> 62 == PI && isconst(leftof(nd[rightof(x)]), nat) && nd[rightof(nd[rightof(x)])] >> 58 == SORT && !dw[ROW(j, 5)]) {
      for (u32 k = 1; k <= 2; k++) {
        const u32 a = (u32)dw[o + k], q = constof(a), f = constant(a, 0);
        u32 n = 0;
        if (q == NONE) continue;
        for (u32 t = ROW(q, 6); nd[t] >> 62 == PI; t = rightof(nd[t])) n++;
        if (n == 1) put_st(HINT + 2, pair_(LAM, num, pair_(APP, f, pair_(APP, succ, var(0)))));
        if (n == 3) put_st(HINT + 3, pair_(LAM, num, pair_(LAM, num, pair_(LAM, lessthan(smaller, var(1), var(0)), pair_(APP, lessthan(f, pair_(APP, succ, var(2)), var(1)), var(0))))));
      }
      return;
    }
    open_(i);
  }
}
static void holes(void) {
  static const u32 ops[4] = {E_GCD, E_LAND, E_LOR, E_XOR};
  smaller = MISSING;
  for (u32 i = 0; i < 8; i++) lists_[i] = 0;
  for (u32 e = 1; e < 10; e++) put_st(HINT + e, MISSING);
  put_st(HINT + 4, divider(hint(E_DIV)));
  put_st(HINT + 5, divider(hint(E_MOD)));
  put_st(HINT + 1, smaller);
  ordering();
  for (u32 k = 0; k < 4; k++) put_st(HINT + 6 + k, fueled(hint(ops[k])));
  put_st(MADE, newnodes - gl[36]);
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
static int constat(u32 t, u32 a) { return nd[t] >> 58 == CONST && indexof(nd[t]) == a && !dw[(u32)nd[t] & ((1u << 27) - 1)]; }
static int litctor(u32 j, u32 c, u32 n, u32 a) {
  if (j >= ncs || !safe(j) || ROW(j, 0) != c || dw[ROW(j, 5)]) return 0;
  u32 t = ROW(j, 6);
  for (; n; n--) { if (nd[t] >> 62 != PI) return 0; t = rightof(nd[t]); }
  return constat(t, a);
}
static int olderstring(u32 j) {
  if (j == NONE || !safe(j) || ROW(j, 1) != 2 || ROW(j + 1, 1) != 3) return 0;
  const u64 x = nd[ROW(j + 1, 6)];
  return x >> 62 == PI && nd[(u32)(x >> 31) & 0x7fffffff] >> 62 == APP && nd[rightof(x)] >> 58 == CONST;
}
// Whether `Nat` is declared as in Lean, wherever the rows of its constructors stand.
static int leannat(u32 j, u32 z, u32 c, u32 nat) {
  if (j == NONE || z == NONE || c == NONE || !safe(j)) return 0;
  const u64 b = 8ull * ROW(j, 13), x = nd[ROW(j, 6)];
  const u32 l = indexof(x), o = ROW(j, 4), zero = hint(E_ZERO), succ = hint(E_SUCC);
  return gd[b] == IND && gd[b + 2] == 1 && gd[b + 3] == 2 && z - j - 1 < 2 && c - j - 1 < 2 && x >> 58 == SORT && l && !(l & PARAM) && !(rl[l] >> 31) &&
    dw[o] == 2 && item(o, 1) == zero && item(o, 2) == succ && litctor(z, zero, 0, nat) && litctor(c, succ, 1, nat) &&
    constat((u32)(nd[ROW(c, 6)] >> 31) & 0x7fffffff, nat);
}
// Counter 258: NATWRONG: `Nat` is not declared as in Lean, or absent; STRWRONG: `String` is not. IRREGULAR: no reason for exit 1 in a declaration's own check.
enum { NATWRONG = 1, STRWRONG = 2, IRREGULAR = 4 };
static void littypes(void) {
  const u32 nat = hint(E_NAT), str = hint(E_STRING), bytes = hint(E_BYTES), j = constof(nat), s = constof(str), l = constof(hint(E_OFLIST)), b = constof(bytes), z = constof(hint(E_ZERO));
  const int known = leannat(j, z, constof(hint(E_SUCC)), nat);
  const int strs = s != NONE && safe(s) && s + 1 < ncs && litctor(s + 1, (u32)ROW(s + 1, 0), 2, str);
  put_gl(16, known && z == j + 1 ? nat : 0);
  put_gl(17, strs && l != NONE && litctor(l, hint(E_OFLIST), 1, str) ? str : 0);
  put_gl(18, b != NONE && safe(b) && litctor(b + 1, hint(E_MKBYTES), 1, bytes) ? bytes : 0);
  put_gl(19, l);
  put_gl(258, (known ? 0 : NATWRONG) | (format == 320 && s != NONE && !strs && !olderstring(s) ? STRWRONG : 0) | (regular() ? 0 : IRREGULAR));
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
    reached = 1;
    if (known) cell = group(g >> 2, g & 3, cell);
    if (variant && i >= UITEMS && !reached) { variant = 0; goto again; }
    put_st(cell++, 0);
    NEED(cell + 64 < FLAG);
  }
  littypes();
}
