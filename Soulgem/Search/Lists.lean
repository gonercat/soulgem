/-! The loader, last part: tables of the operations, lists of levels, and the steps between two reads of the input. -/

namespace Soulgem.Search

def lists : String := r#"
// For each table entry an id, for each item group the names to open. MISSING: not in the file.
enum { MISSING = 4294967294u, FOUND = 4000, PLACES = 1 << 13 };
static u32 variant;
#define TABLE_AT(n, i, u) ((i) < (u) ? n##U[i] : variant ? n##B[(i) - (u)] : n##A[(i) - (u)])
inline u32 hint(u32 e) { return (u32)st[HINT + e]; }
inline u32 rowof(u32 a) { return a <= lastname ? (u32)ci[a] : 0; }
static u32 valueof(u32 a) { const u32 r = rowof(a); return r && ck[r] == 4 && cp[r] ? (u32)cp[r] - 1 : MISSING; }
inline u32 leftof(u64 x) { return (u32)(x >> 31) & 0x7fffffff; }
inline u32 rightof(u64 x) { return (u32)x & 0x7fffffff; }
inline u32 indexof(u64 x) { return (u32)(x >> 27) & 0x7fffffff; }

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

static u32 found[FOUND], from[FOUND], nfound, opened, wanted[256], nwanted;
static u64 place[PLACES], meeting;  // a place above `meeting` is taken
static u8 chosen[FOUND];
static u64 *spot(u32 a) { u32 s = a * 0x9e3779b1u >> 19; while (place[s] > meeting && found[(u32)(place[s] - meeting) - 1] != a) s = (s + 1) & (PLACES - 1); return &place[s]; }
static void meet(u32 a) {
  u64 *s = spot(a);
  if (*s > meeting || nfound == FOUND) return;
  found[nfound] = a; from[nfound] = opened; chosen[nfound] = 0; *s = meeting + ++nfound;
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
  meeting += FOUND;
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
static u32 common[3];  // the counters behind the entries that both variants have
static int hinted(void) {
  if (variant) { newnodes = (u32)gl[36]; newprojs = nprojs; newwords = words; }
  else { newnodes = common[0]; newprojs = common[1]; newwords = common[2]; }
  for (u32 pass = 0; pass < 2; pass++) {
    if (pass) holes();
    for (u32 e = variant || pass ? 0 : UENTS; e < ENTS; e++) {
      if (e == UENTS && !pass) { common[0] = newnodes; common[1] = newprojs; common[2] = newwords; }
      const u32 kind = TABLE_AT(ent, e, UENTS) >> 28; if (kind != 8 && (kind < 9) == pass) put_st(HINT + e, entry(e));
    }
    if (variant && hint(E_LOOP) == MISSING) return 0;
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
    if (variant && i >= UITEMS && !reached) return 0;
    put_st(cell++, 0);
    NEED(cell + 64 < FLAG);
  }
  return 1;
}
static void hints(void) {
  variant = 1;
  if (!hinted()) { variant = 0; hinted(); }
  littypes();
}
// The levels that the plan of a nested block writes where a recursor lacks a part of a container's text, a wrapper or a default value (`reput`):
// those in the types of a container, at the levels of the container. Every container stands in the block's recursors at its levels. A level
// that the file lacks stands behind the table, up to counter FURTHER; the plan adds these rows first, so that they get their numbers.
static u32 nmeet, nlevels, nputs, steps;
static u32 levelrow(u32 k, u32 a, u32 b) {
  const u64 x = (u64)k << 62 | (u64)a << 31 | b;
  const u32 deep = dp[b] > dp[a] ? dp[b] : (u32)dp[a] + !k;
  for (u32 l = 1; l < nlevels; l++) if (rl[l] == x) return l;
  NEED(nlevels < LEVELS);
  put_rl(nlevels, x);
  put_dp(nlevels, deep > 255 ? 255 : deep);
  return nlevels++;
}
#define KINDOF(l) ((u32)(rl[l] >> 62))
#define ISMAX(l, s) (KINDOF(l) == 2 && (leftof(rl[l]) == (s) || rightof(rl[l]) == (s)))
static int positive(u32 l) {
  if (!l || !steps) return 0;
  steps--;
  const u32 k = KINDOF(l);
  return !k || (k > 1 && positive(rightof(rl[l]))) || (k == 2 && positive(leftof(rl[l])));
}
static int closedlevel(u32 l) { return !l || (KINDOF(l) != 1 && closedlevel(leftof(rl[l])) && (!KINDOF(l) || closedlevel(rightof(rl[l])))); }
static u32 maxof(u32 s, u32 t) {
  if (!t || (s && ISMAX(s, t))) return s;
  if (!s || s == t || ISMAX(t, s)) return t;
  u32 a = s, b = t, m = 0, n = 0;
  while (a && !KINDOF(a)) { a = leftof(rl[a]); m++; }
  while (b && !KINDOF(b)) { b = leftof(rl[b]); n++; }
  return a != b ? levelrow(2, s, t) : n < m ? s : t;
}
// Level l with the levels of the list `to` for the names of the list `of`, simplified as Lean does.
static u32 putlevel(u32 l, u32 of, u32 to) {
  if (!steps || closedlevel(l)) return l;
  steps--;
  const u64 x = rl[l];
  const u32 k = KINDOF(l), a = leftof(x);
  if (k == 1) { for (u32 i = 1; i <= dw[of]; i++) if (dw[of + i] == a) return (u32)dw[to + i]; return l; }
  const u32 s = putlevel(a, of, to), t = k ? putlevel(rightof(x), of, to) : 0;
  if (!k) return levelrow(0, s, 0);
  if (k == 2 || positive(t)) return maxof(s, t);
  return !t || !s || s == t || !rl[s] ? t : levelrow(3, s, t);
}
#define levelsat(x) ((u32)(x) & ((1u << 27) - 1))
static u32 putlist(u32 o, u32 of, u32 to) {
  const u32 n = (u32)dw[o], at = words;
  NEED(at + (u64)n + 1 < 1u << 27);
  for (u32 i = 1; i <= n; i++) put_dw(at + i, putlevel((u32)dw[o + i], of, to));
  u32 p = 1, i = 0;
  for (; p < at; p += (u32)dw[p] + 1) {
    if (dw[p] != n) continue;
    for (i = 1; i <= n && dw[p + i] == dw[at + i]; i++) {}
    if (i > n) break;
  }
  if (p < at) for (i = 1; i <= n; i++) put_dw(at + i, 0);
  else { put_dw(at, n); words += n + 1; }
  return p;
}
// Notes the levels of a constant or sort x at the levels `to` for the names `of`.
static void putlevels(u64 x, u32 of, u32 to) {
  const int sort = x >> 58 == SORT;
  if (!sort && (x >> 58 != CONST || !dw[levelsat(x)])) return;
  const u32 o = sort ? OFSORT | indexof(x) : levelsat(x);
  u32 i = 0;
  while (i < nputs && (st[PUTS + 4 * i] != o || st[PUTS + 4 * i + 1] != of || st[PUTS + 4 * i + 2] != to)) i++;
  if (i == nputs) {
    put_st(PUTS + 4 * i, o); put_st(PUTS + 4 * i + 1, of); put_st(PUTS + 4 * i + 2, to);
    put_st(PUTS + 4 * i + 3, sort ? putlevel(indexof(x), of, to) : putlist(o, of, to));
    nputs++;
  }
  if (!sort) deepen(indexof(x), (u32)st[PUTS + 4 * i + 3]);
}
static void meetterm(u32 t, u8 bit) { if (t < gl[36] && !(tainted[t] & bit)) { NEED(nmeet < NODES); settaint(t, tainted[t] | bit); given[nmeet++] = t; } }
static void meetparts(u32 t, u8 bit) {
  u32 i = nmeet;
  for (meetterm(t, bit); i < nmeet; i++) {
    const u64 x = nd[given[i]];
    const u32 a = indexof(x);
    if (x >> 62 < 3) { meetterm(leftof(x), bit); meetterm(rightof(x), bit); }
    else if (x >> 58 == LET) for (u32 k = 0; k < 3; k++) meetterm((u32)lt[3ull * a + k], bit);
    else if (x >> 58 == PROJ) meetterm((u32)jt[3ull * a + 2], bit);
  }
}
static void unmeet(u32 from, u8 bit) { while (nmeet > from) { const u32 t = given[--nmeet]; settaint(t, tainted[t] & (u8)~bit); } }
// The number of arguments of the wrapper x, or 0.
static int arity(u64 x) {
  const u32 c = x >> 58 == CONST ? constof(indexof(x)) : NONE;
  return c != NONE && ck[c + 1] == 4 ? wraps((u32)cp[c + 1] - 1) : 0;
}
static void container(u32 k, u32 to) {
  const u32 from = nmeet;
  const u64 b = 8ull * ROW(k, 13);
  for (u32 j = (u32)gd[b + 1]; j < gd[b + 9]; j++) if (ROW(j, 1) != 4) meetparts((u32)ct[j + 1], 4);
  for (u32 i = from; i < nmeet; i++) {
    const u64 x = nd[given[i]], f = x >> 62 == APP ? nd[leftof(x)] : 0;
    if (arity(x)) putlevels(x, ROW(k, 5), to);
    if (f >> 62 != APP || !f || arity(nd[leftof(f)]) != 2) continue;
    const u32 at = nmeet;
    meetparts(rightof(x), 8);
    for (u32 j = at; j < nmeet; j++) putlevels(nd[given[j]], ROW(k, 5), to);
    unmeet(at, 8);
  }
  unmeet(from, 4);
}
static void lists(void) {
  nlevels = (u32)gl[35];
  steps = 1 << 24;
  for (u32 d = 0; d < gl[146]; d++) {
    const u64 b = 8ull * d;
    if (gd[b] != IND || gd[b + 4] <= gd[b + 2]) continue;
    for (u32 j = (u32)gd[b + 1]; j < gd[b + 9]; j++) if (ROW(j, 1) == 4) meetparts((u32)ct[j + 1], 2);
    const u32 n = nmeet;
    for (u32 i = 0; i < n; i++) {
      const u64 x = nd[given[i]];
      const u32 k = x >> 58 == CONST ? constof(indexof(x)) : NONE;
      if (k != NONE && ROW(k, 1) == 2 && ROW(k, 13) != d && dw[levelsat(x)]) container(k, levelsat(x));
    }
    unmeet(0, 2);
  }
  u32 l = (u32)gl[35];
  while (l < nlevels && dp[l] < 255) l++;
  put_gl(FURTHER, l); put_gl(NPUTS, nputs);
}
#define FORMAT "\"format\":{\"version\":\"3."
static u32 version(u64 n) {
  while (n && tx[n - 1] != '\n') n--;
  NEED(n);
  for (P p = tx; *p != '\n'; p++) if (IS(p, FORMAT "2.0\"")) certain = size <= LOOKED;
  P text = tx, e = tx + n;
  const P at = printed(tx, e);
  if (at < e || (strange && n == size)) {
    if (!formed(tx, at, e)) { odd = 1; put_rc(1ull << 31, 1); }
    cleanto = n;
    const u32 plain = form;
    if (strange && n == size) {
      if (renumber(clean, clean + plain, 1)) { cleanat = plain; odd = renumbers = 1; put_rc(1ull << 31, 2); } else form = plain;
    }
    text = clean + cleanat; e = clean + form;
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
static u64 finish(void) {
  put_gl(ASKED, 0); put_gl(CELL, 0);
  lists(); hints(); start(); return 0;
}
// Whether the cuts of a small file may part lines that only one run puts in order: uses of a name before its declaration, texts before what they need, the quotient's lines.
static int astray(void) {
  if (alike || trailing || moved) return 1;
  for (u32 i = 0, q = NONE; i < alld; i++) if (gd[8ull * i] == QUOT) { if (q != NONE && q + 1 != i) return 1; q = i; }
  for (u32 r = 1; r < nruns; r++) { const u32 i = alld - run[r].decl; if (i && i < alld && gd[8ull * i] == QUOT && gd[8ull * i - 8] == QUOT) return 1; }
  if (textrun == NONE) return 0;
  const u32 from = (u32)gd[8ull * (alld - run[textrun].decl + textdecl) + 1];
  findrests();
  for (u32 k = 3; k < 10; k++) { const u32 j = constof(restson[k]); if (j != NONE && j >= from) return 1; }
  return 0;
}
// A small file as one run.
static u64 asone(void) {
  NEED(nruns > 1);
  split = nruns;
  run[0] = (Run){.to = size};
  run[nruns = 1] = (Run){0};
  return readrun(JOINED, 0);
}
static u64 tables(void) {
  Run *z = &run[nruns];
  endruns();
  if (UNLIKELY(crossed)) { if (together) return asone(); split = nruns; join(); return readrun(JOINED, 0); }
  lastname = keptnames; ncs = allc;
  put_gl(35, z->level); put_gl(157, z->level); put_gl(137, size); put_gl(144, lastname);
  nodes();
  rows();
  sort(lastname, ncs);
  if (together && nruns > 1 && astray()) return asone();
  put_cu(0, nruns);
  // The workers of a small file share the room of one table; the first process takes it whole if one lacks room.
  if (together) for (u32 n = 1; n < nruns && n < LIVE; n *= 2) put_tx(TIGHT, tx[TIGHT] + 1);
  for (u32 r = 0; r <= nruns; r++) {
    Run *q = &run[r];
    q->decl = alld - q->decl;
    put_cu(r + 1, r < nruns ? q->from : size);
    put_pt(5 * r, q->node); put_pt(5 * r + 1, rank(q->node)); put_pt(5 * r + 2, q->name); put_pt(5 * r + 3, q->level); put_pt(5 * r + 4, q->decl);
  }
  if (UNLIKELY(alike) && !twins) { findtwins(lastname, z->name); undo(z->node, z->name); twins = 1; return runs(); }
  const int soil = records(z->decl);
  if (certain) faults();
  const u64 n = soil ? outsides() : 0;
  return n ? n : finish();
}
static u64 firstread(void) { foldends(); return readrun(FORESEE, 0); }
static u64 halve(void) {
  if (high - lower == 1) { size = high; return read(VERSION, 0, size <= LOOKED ? size : 1 << 18); }
  middle = lower + (high - lower) / 2;
  return read(HALVE, middle, 1);
}
// Stops the helpers and reads the run again.
static u64 alone(void) { tries = 1; phase = GATHER; return 0; }
static u64 rundone(int taken) {
  onerun(turn, taken);
  if (turn) return readnext(turn - 1);
  if (!helped) return tables();
  phase = GATHER;
  return 0;
}
// got: number of bytes read or written, as asked for by the call before; behind HELP it is the number of helpers in the first process, 31 if it cannot ask for them, and 32 more than its number in a helper.
// The answer 0 ends the loading, except in a helper and while helpers work: then all of these end.
u64 loader(u64 got) {
  if (phase == FIRST) return read(GROW, 0, 1);
  if (phase == HELPING) {
    if (got >= 32) return got - 32 < HELPERS ? readrun(EXTRACT, nruns - 2 - ((u32)got - 32)) : 0;
    if (got == 31) return rundone(0);
    count[0] = got;
    if (!got) return alone();
    helped = 1;
    return rundone(0);
  }
  if (phase == GATHER) {
    helped = 0;
    if (!tries) return tables();
    tries = 0;
    return readnext(turn);
  }
  NEED(got <= wanting);
  if (phase == GROW) {
    if (!got) { NEED(high); return halve(); }
    lower = high; high = high ? high * 2 : 1;
    NEED(high < 1ull << 46);
    return read(GROW, high, 1);
  }
  if (phase == HALVE) { if (got) lower = middle; else high = middle; return halve(); }
  if (phase == SLOTREAD) {
    if (got != wanting || slot[READY] != 2ull * turn + 1) {
      if (++tries < TRIES) return readnext(turn);
      return alone();
    }
    tries = 0;
    spare = (u32)(slot[NODECOUNT] + slot[WORDS] + slot[MEGABYTES] + slot[OTHERS] + slot[PARTS]);
    return transfer(RAWREAD, FROMFILE, (u64)raw, 8 * SLOT, 8ull * spare);
  }
  if (phase == ROOMREAD) {
    if (got == wanting && room[0] == 2ull * (turn + RING)) return transfer(RAWWRITTEN, TOFILE, (u64)raw, 8 * SLOT, 8ull * spare);
    return ++tries < TRIES && ++waits < WAITS ? findroom() : 0;
  }
  if (phase == COUNTREAD && !count[0]) return ++tries < TRIES ? counted() : 0;
  if (helped && got != wanting) return alone();
  NEED(got == wanting);
  if (phase == RAWREAD) return transfer(TEXTREAD, TEXTFROM, 0, 8ull * (SLOT + spare), slot[BYTESOF]);
  if (phase == ONERUN && !asked && !together && nruns >= 2 * HELPERS && !odd) { asked = 1; phase = HELPING; return (u64)HELP << 32; }
  if (phase == TEXTREAD) { slot[READY] = 2ull * turn; slot[ATWORK] = count[0]; return transfer(TAKEN, TOFILE, (u64)slot, 0, 8 * SLOT); }
  if (phase == ONERUN || phase == TAKEN) return rundone(phase == TAKEN);
  if (phase == EXTRACT) return extract();
  if (phase == RAWWRITTEN) return transfer(TEXTWRITTEN, TEXTTO, slot[WORDS] ? (u64)clean : 0, 8ull * (SLOT + spare), slot[BYTESOF]);
  if (phase == TEXTWRITTEN) { slot[READY] = 0; slot[ATWORK] = count[0]; return transfer(SLOTWRITTEN, TOFILE, (u64)slot, 0, 8 * SLOT); }
  if (phase == SLOTWRITTEN) { slot[READY] = 2ull * turn + 1; return transfer(MARKED, TOFILE, (u64)slot, 0, 8); }
  if (phase == MARKED && !count[0]) return counted();
  if (phase == MARKED || phase == COUNTREAD) return turn >= count[0] ? readrun(EXTRACT, turn - (u32)count[0]) : 0;
  if (phase == OUTSIDE) {
    outside(turn);
    do turn++; while (turn < nruns && run[turn].from == run[turn].to);
    return turn < nruns ? readrun(OUTSIDE, turn) : finish();
  }
  if (phase == VERSION) {
    format = version(got);
    put_gl(147, format);
    if (size <= CUT + CUT / 2) return read(FEWCUTS, 0, size);
    cutstep = size >> 13 > CUT ? size >> 13 : CUT;
    return nextcut();
  }
  if (phase == FEWCUTS) { fewcuts(); return firstread(); }
  if (phase == CUTS) { const u64 n = cuts(got); return n ? n : firstread(); }
  if (phase == FORESEE) { foresee(); return runs(); }
  earlynames(reading(0), end);
  undo(run[split].node, run[split].name);
  return runs();
}
"#

end Soulgem.Search
