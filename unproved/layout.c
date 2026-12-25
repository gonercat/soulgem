// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// Finds the text of the report as nodes for the program that prints it. Nothing here is trusted.
#define LAYOUT
#include "cells.h"
enum { HASHBITS = 26, FAILED = 0xffffffff };
enum { T_NUMBER = 1, T_BYTES, T_NAME, T_TYPE = 5, T_SPELLS, T_CTX, T_VAR, T_TERM, T_LINES, T_REPORT, T_WORD, T_NUMERAL, T_TOKEN = 20 };
typedef struct { u64 key; u32 node; } Known;
typedef struct { u64 row[NODECELLS], power[20]; u32 bits, used, depth, refs[64][3], hash[1u << HASHBITS]; Known known[1u << (HASHBITS - 2)]; } Lay;
#define LAY ((Lay *)LAYBASE)
#define K1 0x9e3779b97f4a7c15ull
AI u64 fieldA(u32 n) { return nodeCells[16ull * n + 11]; }
AI u64 fieldB(u32 n) { return nodeCells[16ull * n + 12]; }
AI u64 fieldC(u32 n) { return nodeCells[16ull * n + 13]; }
AI u64 fieldD(u32 n) { return nodeCells[16ull * n + 14]; }
AI u64 fieldE(u32 n) { return nodeCells[16ull * n + 15]; }
AI u64 itemof(u32 n, u32 p) { return nodeCells[16ull * n + p]; }
static u64 rowhash(const u64 *r) { u64 h = 0; for (u32 i = 0; i < NODECELLS; i++) h = (h ^ r[i]) * K1, h ^= h >> 32; return h; }
static void grow(void) {
  LAY->bits++;
  for (u32 i = 0; i < 1u << LAY->bits; i++) LAY->hash[i] = 0;
  for (u32 n = 128; n < nodeCount; n++) {
    u32 s = (u32)(rowhash(nodeCells + 16ull * n) >> (64 - LAY->bits));
    while (LAY->hash[s]) s = (s + 1) & ((1u << LAY->bits) - 1);
    LAY->hash[s] = n;
  }
}
static u32 node(void) {
  const u32 mask = (1u << LAY->bits) - 1;
  u32 s = (u32)(rowhash(LAY->row) >> (64 - LAY->bits));
  for (; LAY->hash[s]; s = (s + 1) & mask) {
    const u64 *q = nodeCells + 16ull * LAY->hash[s];
    u64 d = 0;
    for (u32 i = 0; i < NODECELLS; i++) d |= q[i] ^ LAY->row[i];
    if (!d) return LAY->hash[s];
  }
  const u32 n = op_node();
  if (!n) return 0;
  LAY->hash[s] = n;
  if (++LAY->used > mask / 2 && LAY->bits < HASHBITS) grow();
  return n;
}
#define R(i) LAY->row[i]
AI void items(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f, u64 g, u64 h, u64 i, u64 j) { R(0) = a; R(1) = b; R(2) = c; R(3) = d; R(4) = e; R(5) = f; R(6) = g; R(7) = h; R(8) = i; R(9) = j; }
AI u32 made(u32 kind, u64 a, u64 b, u64 c, u64 d, u64 e) { R(10) = kind; R(11) = a; R(12) = b; R(13) = c; R(14) = d; R(15) = e; return node(); }
AI void none(void) { items(0, 0, 0, 0, 0, 0, 0, 0, 0, 0); }
static Known *slot(u32 tag, u32 g, u32 e) {
  const u64 key = (u64)tag << 60 | (u64)g << 30 | e;
  Known *k = &LAY->known[key * K1 >> (64 - HASHBITS + 2)];
  if (k->key != key) { k->key = key; k->node = 0; }
  return k;
}
static u32 keep(u32 tag, u32 g, u32 e, u32 n) { slot(tag, g, e)->node = n ? n : FAILED; return n; }
static u32 number(u64 v) {
  // No division: the isolation check has no such instruction.
  u64 *const power = LAY->power, a = 0;
  power[0] = 1;
  u32 up = 0, k = 0;
  while (k < 19 && v - power[k] >= 9 * power[k] && v >= power[k]) k++, power[k] = 10 * power[k - 1];
  for (k++; k--;) {
    u64 d = 0;
    for (; v >= power[k]; v -= power[k]) d++;
    a = 10 * a + d;
    if (a < 10) items(d + 48, 0, 0, 0, 0, 0, 0, 0, 0, 0); else items(up, d + 48, 0, 0, 0, 0, 0, 0, 0, 0);
    if (!(up = made(T_NUMBER, a, d, 0, 0, 0))) return 0;
  }
  return up;
}
static u32 bytes(u32 at, u32 len) {
  none();
  u32 n = made(T_BYTES, at, 0, 0, 0, 0);
  for (u32 i = 0; i < len && n; i++) {
    const u32 c = nameBytes[at + i], h = c >> 4, l = c & 15;
    if (c > 32 && c < 127 && c != '#' && c != '%' && c != '.') items(n, c, 0, 0, 0, 0, 0, 0, 0, 0);
    else items(n, '%', h + (h < 10 ? 48 : 55), l + (l < 10 ? 48 : 55), 0, 0, 0, 0, 0, 0);
    n = made(T_BYTES, at, i + 1, 0, 0, 0);
  }
  return n;
}
static u32 name(u32 w) {
  const u32 kind = nameRows[w].kind;
  u32 a = 0, b = 0;
  if (kind) {
    if (!(a = name(nameRows[w].up)) || !(b = kind == 1 ? bytes(nameRows[w].at, nameRows[w].len) : number(nameRows[w].at))) return 0;
  }
  items(a, kind ? kind == 1 ? '.' : '#' : 0, b, 0, 0, 0, 0, 0, 0, 0);
  return made(T_NAME, w, 0, 0, 0, 0);
}
AI void chars(u64 a, u32 b) { items(a & 255, a >> 8 & 255, a >> 16 & 255, a >> 24 & 255, a >> 32 & 255, a >> 40 & 255, a >> 48 & 255, a >> 56, b & 255, b >> 8); }
#define S4(a, b, c, d) ((u64)(a) | (u64)(b) << 8 | (u64)(c) << 16 | (u64)(d) << 24)
#define S8(a, b, c, d, e, f, g, h) (S4(a, b, c, d) | S4(e, f, g, h) << 32)
enum { W_UNPROVED, W_ACCEPT, W_BYTES, W_LINES, W_FUN, W_FORALL, W_REC, W_COLON, W_ARROW, W_COMMA, W_CLOSE, W_EXISTS };
static u32 token(u32 t) {
  switch (t) {
    case W_UNPROVED: chars(S8('U', 'N', 'P', 'R', 'O', 'V', 'E', 'D'), ' '); break;
    case W_ACCEPT: chars(S8('A', 'C', 'C', 'E', 'P', 'T', ' ', 0), 0); break;
    case W_BYTES: chars(S8(' ', 'B', 'Y', 'T', 'E', 'S', ' ', 0), 0); break;
    case W_LINES: chars(S8(' ', 'L', 'I', 'N', 'E', 'S', '\n', 0), 0); break;
    case W_FUN: chars(S8('f', 'u', 'n', ' ', 'x', 0, 0, 0), 0); break;
    case W_FORALL: chars(S8('f', 'o', 'r', 'a', 'l', 'l', ' ', 'x'), 0); break;
    case W_REC: chars(S8('(', ' ', 'r', 'e', 'c', ' ', 0, 0), 0); break;
    case W_COLON: chars(S8(' ', ':', ' ', 0, 0, 0, 0, 0), 0); break;
    case W_ARROW: chars(S8('=', '>', ' ', 0, 0, 0, 0, 0), 0); break;
    case W_COMMA: chars(S8(',', ' ', 0, 0, 0, 0, 0, 0), 0); break;
    case W_CLOSE: chars(S8(')', ' ', 0, 0, 0, 0, 0, 0), 0); break;
    default: chars(S8('e', 'x', 'i', 's', 't', 's', ' ', 'x'), 0);
  }
  return made(T_TOKEN + t, 0, 0, 0, 0, 0);
}
static u32 prop(void) { chars(S8('P', 'r', 'o', 'p', ' ', 0, 0, 0), 0); return made(T_TYPE, 0, 0, 0, 0, 0); }
static u32 nat(void) { chars(S8('N', 'a', 't', ' ', 0, 0, 0, 0), 0); return made(T_TYPE, 0, 0, 0, 0, 0); }
static u32 arrow(u32 a, u32 b) { items('(', ' ', a, '-', '>', ' ', b, ')', ' ', 0); return made(T_TYPE, 0, 0, 0, 0, 0); }
enum { APP, LAM, PI, BVAR = 48, SORT, CONST };
AI u32 kindat(u32 e) { const u64 n = term(e); return n >> 62 == 3 ? (u32)(n >> 58) : (u32)(n >> 62); }
AI u32 left(u32 e) { return (u32)(term(e) >> 31) & 0x7fffffff; }
AI u32 right(u32 e) { return (u32)term(e) & 0x7fffffff; }
AI u32 index_(u32 e) { return (u32)(term(e) >> 27) & 0x7fffffff; }
static int isown(u32 e, u32 i) { return kindat(e) == CONST && index_(e) == ownCell[i] && (term(e) & 0x7ffffff) == (i == O_REC || i == O_EQ ? ownCell[6] : 0); }
static u32 spells(u32 e) {
  const u32 k = kindat(e), old = slot(1, 0, e)->node;
  if (old) return old == FAILED ? 0 : old;
  u32 t = 0, a = 0, b = 0;
  if (k == SORT) t = prop();
  else if (isown(e, O_NAT)) t = nat();
  else if (k == PI && (a = spells(left(e))) && (b = spells(right(e)))) t = arrow((u32)fieldB(a), (u32)fieldB(b));
  if (!t) return keep(1, 0, e, 0);
  none();
  return keep(1, 0, e, made(T_SPELLS, e, t, a, b, 0));
}
static u32 context(u32 g, u32 t) { none(); return made(T_CTX, g, t, fieldC(g) + (t != 0), 0, 0); }
static u32 variable(u32 g, u32 i) {
  if (!g) return 0;
  const u32 up = (u32)fieldA(g), t = (u32)fieldB(g);
  if (!i) {
    none();
    return t ? made(T_VAR, g, 0, t, fieldC(up), 0) : 0;
  }
  const u32 v = variable(up, i - 1);
  none();
  return v ? made(T_VAR, g, i, fieldC(v), fieldD(v), v) : 0;
}
static const char *fits(const char *p, u32 e, u32 d) {
  const char c = *p++;
  const u32 k = kindat(e);
  if (c == '@') { LAY->refs[d][*p & 3] = e; return p + 2; }
  if (c == 'A' || c == 'L' || c == 'P') return k == (c == 'A' ? APP : c == 'L' ? LAM : PI) && (p = fits(p, left(e), d)) ? fits(p, right(e), d) : 0;
  if (c >= '0' && c <= '9') return k == BVAR && index_(e) == (u32)(c - '0') ? p : 0;
  if (c == 'T') return k == SORT ? p : 0;
  return isown(e, c == 'N' ? O_NAT : c == 'Z' ? O_ZERO : c == 'S' ? O_SUCC : c == 'R' ? O_REC : c == 'F' ? O_FALSE : O_EQ) ? p : 0;
}
static u32 word(u32 e) {
  const u32 k = kindat(e), old = slot(2, 0, e)->node, d = LAY->depth;
  if (k != LAM && k != APP) return 0;
  if (old) return old == FAILED ? 0 : old;
  if (d == 64) return 0;
  u32 found = 0;
  for (u32 w = 0; w < WORDS && !found; w++) {
    const char *p = wordPattern[w];
    if (!fits(p, e, d)) continue;
    u32 n[3];
    int ok = 1;
    n[0] = n[1] = n[2] = 0;
    LAY->depth++;
    for (; *p; p++) if (*p == '@') {
      const u32 i = p[1] & 3, sub = word(LAY->refs[d][i]);
      if (!sub || fieldB(sub) != (u64)(p[2] - 'a')) ok = 0;
      if (i == 0) n[0] = sub; else if (i == 1) n[1] = sub; else n[2] = sub;
    }
    LAY->depth--;
    if (!ok) continue;
    const char *s = wordName[w];
    u64 a = 0;
    u32 b = 0, len = 0;
    for (; s[len]; len++) if (len < 8) a |= (u64)(u8)s[len] << (8 * len); else b |= (u32)(u8)s[len] << (8 * (len - 8));
    chars(a, b);
    found = made(T_WORD, e, w, n[0], n[1], n[2]);
  }
  return keep(2, 0, e, found);
}
static u32 numeral(u32 e) {
  u32 k = 0;
  for (u32 x = e; !isown(x, O_ZERO); x = right(x), k++) if (kindat(x) != APP || !isown(left(x), O_SUCC)) return 0;
  const u32 old = slot(3, 0, e)->node;
  if (old && old != FAILED) return old;
  u32 q = 0;
  if (k && !(q = numeral(right(e)))) return 0;
  none();
  return keep(3, 0, e, made(T_NUMERAL, e, k, q, 0, 0));
}
static u32 sentence(u32 g, u32 e);
static u32 operand(u32 g, u32 e) {
  const u32 t = sentence(g, e);
  if (!t || fieldE(t) != 1) return t;
  items('(', ' ', t, ')', ' ', 0, 0, 0, 0, 0);
  return made(T_TERM, g, e, fieldC(t), 0, 2);
}
static u32 binder(u32 g, u32 e, u32 kind, u32 a, u32 b) {
  const u32 s = spells(a);
  if (!s) return 0;
  const u32 t = (u32)fieldB(s), h = context(g, t);
  if (!h) return 0;
  const u32 body = sentence(h, b);
  if (!body) return 0;
  const u32 c = kind == W_FUN ? arrow(t, (u32)fieldC(body)) : prop();
  const u32 x = token(kind), i = number(fieldC(g)), y = token(W_COLON), z = token(kind == W_FUN ? W_ARROW : W_COMMA);
  if (!c || !x || !i || !y || !z) return 0;
  items(x, i, y, t, z, body, 0, 0, 0, 0);
  return made(T_TERM, g, e, c, s, 1);
}
static u32 ofpi(u32 g, u32 e) {
  const u32 a = left(e), b = right(e);
  u32 r, x, y, h;
  if (isown(b, O_FALSE)) {
    if (kindat(a) == PI && kindat(right(a)) == PI && isown(right(right(a)), O_FALSE) && (r = binder(g, e, W_EXISTS, left(a), left(right(a))))) return r;
    if (!(x = operand(g, a)) || !(y = prop())) return 0;
    items('n', 'o', 't', ' ', x, 0, 0, 0, 0, 0);
    if ((r = made(T_TERM, g, e, y, 0, 0))) return r;
  }
  if ((r = binder(g, e, W_FORALL, a, b))) return r;
  if (!(x = operand(g, a)) || !(h = context(g, 0)) || !(y = operand(h, b)) || !(r = prop())) return 0;
  items('(', ' ', x, '-', '>', ' ', y, ')', ' ', 0);
  return made(T_TERM, g, e, r, 0, 0);
}
static u32 ofapp(u32 g, u32 e) {
  const u32 a = left(e), b = right(e);
  u32 r, x, y, w, s;
  if (isown(a, O_SUCC)) {
    if (!(x = operand(g, b)) || !(y = nat())) return 0;
    items('(', ' ', 's', 'u', 'c', 'c', ' ', x, ')', ' ');
    return made(T_TERM, g, e, y, 0, 0);
  }
  if ((w = word(a)) && fieldB(w) == 10) {
    if (!(x = operand(g, b)) || !(y = prop())) return 0;
    items(w, x, 0, 0, 0, 0, 0, 0, 0, 0);
    if ((r = made(T_TERM, g, e, y, 0, 0))) return r;
  }
  if (kindat(a) == APP) {
    const u32 f = left(a), c = right(a);
    if ((w = word(f)) && fieldB(w) < 13 && fieldB(w) != 10) {
      if (!(x = operand(g, c)) || !(y = operand(g, b)) || !(s = fieldB(w) < 7 ? nat() : prop())) return 0;
      items('(', ' ', x, w, y, ')', ' ', 0, 0, 0);
      if ((r = made(T_TERM, g, e, s, 0, 0))) return r;
    }
    if (kindat(f) == APP && isown(left(f), O_EQ)) {
      if (!(s = spells(right(f))) || !(x = operand(g, c)) || !(y = operand(g, b)) || !(w = prop())) return 0;
      if (fieldB(s) == w) items('(', ' ', x, '<', '-', '>', ' ', y, ')', ' ');
      else items('(', ' ', x, '=', ' ', y, ')', ' ', 0, 0);
      return made(T_TERM, g, e, w, s, 0);
    }
    if (kindat(f) == APP && kindat(left(f)) == APP && isown(left(left(f)), O_REC) && kindat(right(left(f))) == LAM) {
      if (!(s = spells(right(right(left(f))))) || !(x = operand(g, right(f))) || !(y = operand(g, c)) || !(w = operand(g, b))) return 0;
      const u32 q = token(W_REC), z = token(W_CLOSE);
      if (!q || !z) return 0;
      items(q, x, y, w, z, 0, 0, 0, 0, 0);
      return made(T_TERM, g, e, fieldB(s), s, 0);
    }
  }
  if (!(x = operand(g, a)) || !(y = operand(g, b))) return 0;
  items('(', ' ', x, '$', ' ', y, ')', ' ', 0, 0);
  return made(T_TERM, g, e, itemof((u32)fieldC(x), 6), 0, 0);
}
static u32 sentence(u32 g, u32 e) {
  const u32 old = slot(4, g, e)->node, k = kindat(e);
  if (old) return old == FAILED ? 0 : old;
  u32 r = 0, x, y;
  if (k == BVAR) {
    if ((x = variable(g, index_(e))) && (y = number(fieldD(x)))) {
      items('x', y, ' ', 0, 0, 0, 0, 0, 0, 0);
      r = made(T_TERM, g, e, fieldC(x), x, 0);
    }
  } else if (isown(e, O_FALSE)) {
    if ((x = prop())) { chars(S8('F', 'a', 'l', 's', 'e', ' ', 0, 0), 0); r = made(T_TERM, g, e, x, 0, 0); }
  } else if (k == LAM) r = binder(g, e, W_FUN, left(e), right(e));
  else if (k == PI) r = ofpi(g, e);
  else if ((x = numeral(e))) {
    if ((y = nat()) && (r = number(fieldB(x)))) { items(r, ' ', 0, 0, 0, 0, 0, 0, 0, 0); r = made(T_TERM, g, e, y, x, 3); }
  } else if (k == APP) r = ofapp(g, e);
  return keep(4, g, e, r);
}
u32 layout(void) {
  LAY->bits = 12;
  none();
  u32 l = made(T_LINES, 0, 0, 0, 0, 0), last = 0, k = 0;
  for (u32 i = 0; i < nentries && l; i++) {
    const u32 t = token(W_UNPROVED), n = name(entries[i].name);
    if (!t || !n) return 0;
    last = entries[i].id;
    items(l, t, n, ' ', ';', '\n', 0, 0, 0, 0);
    k++;
    l = made(T_LINES, last, k, k, last - 1, 0);
  }
  const u32 named = k;
  for (u32 i = 0; i < PHI(nthms) && l; i++) {
    const u32 r = PHI(thms)[i].name, t = ISOUT(r) ? 0 : sentence(0, PHI(thms)[i].type);
    if (!t) continue;
    items(l, 'T', 'R', 'U', 'E', ' ', t, ';', '\n', 0);
    const u32 n = made(T_LINES, last, k + 1, named, r, 0);
    if (n) { l = n; k++; }
  }
  if (!l) return 0;
  const u32 a = token(W_ACCEPT), b = number(inputLength), c = token(W_BYTES), d = number(k), e = token(W_LINES);
  if (!a || !b || !c || !d || !e) return 0;
  items(l, a, b, c, d, e, 0, 0, 0, 0);
  return made(T_REPORT, 0, 0, 0, 0, 0);
}
