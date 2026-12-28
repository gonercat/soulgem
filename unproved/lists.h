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
