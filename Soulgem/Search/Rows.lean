/-! The search: the rows of a run, one after another. -/

namespace Soulgem.Search

def rows : String := r#"
inline u32 firstrow(u64 k) { return (u32)gd[8 * pt[5 * k + 4] + 1] + 1; }
static int spelled(u32 a, u32 n, const char *s) {
  if (nm[4ull * a] != 1 || nm[4ull * a + 3] != n) return 0;
  for (u32 i = 0; i < n; i++) if (nb[(u32)nm[4ull * a + 2] + i] != (u8)s[i]) return 0;
  return 1;
}
static u32 findtrue(void) {
  for (u32 a = 1; a <= gl[144]; a++) if (spelled(a, 4, "true") && ci[a]) { const u32 p = (u32)nm[4ull * a + 1]; if (p && spelled(p, 4, "Bool") && !nm[4ull * p + 1]) return a; }
  return NONE;
}
// The row asked: `at`, or for `asking` one of the types that a refused block states.
static int answered(void) { return asking ? typed(at + asking - 1) : retry(at); }
enum { REASON = 1, CRAMPED };
// Unmarked, the run is refused by `owed`.
static int fail(void) {
  judging = 1;
  if ((GL(258) & NATWRONG && numbered(at)) || (ready() && (asking ? reasoned() : judged(at)))) return REASON;
  judging = 0;
  LOW->room = NONE;
  forget();
  return 0;
}
static void next(int failed) {
  const u32 q = at + asking;
  tried = washed = nfirst = 0;
  if ((asking || (failed && ck[at] == D_IND)) && q <= GL(145) && recordof(q) == recordof(at) && gc[16ull * q - 15] <= C_REC) asking++;
  else { asking = 0; at++; }
}
// 25000 values and the tables beside them fit a core's second cache (1 MB, AMD Zen 4).
enum { LEASTVALUES = 25000, MOSTVALUES = 1600000 };
static u32 limit, rowsin, half;
static void empty(void) { forget(); limit = LEASTVALUES; rowsin = half = 0; }
// Empties a full store. If its first half took few rows and its second many, the rows share values, and it may double instead.
static void makeroom(void) {
  const u32 n = GL(0) + (tx[TIGHT] ? 0 : GL(1) >> 3);
  if (n <= limit / 2) half = rowsin;
  while (n > limit && limit < MOSTVALUES && rowsin > 3 * half) { limit *= 2; half = rowsin - 1; }
  if (n > limit || (GL(97) == GL(4) && !co[at])) empty();
  rowsin++;
}
// REASON, CRAMPED, or 0 when the rows of the run are done.
u64 search(u64 k_) {
  const u32 k = mine = (u32)k_, end = firstrow(k);
  const int noroom = now == k && GL(WHY) == NOROOM;
  // A worker of a small file has a smaller table; the first process then does the file again with the whole one.
  if (noroom && tx[TIGHT]) return CRAMPED;
  if (now) clear();
  LOW->room = NONE;
  if (now != k) {
    if (!now) LOW->ntrue = findtrue();
    W_reset(); now = k; at = firstrow(k - 1); tried = 0;
    planrun(at, end);
    empty();
  }
  else if (planned) { planned = 0; if (GL(37) != Z.base + Z.nnew || GL(35) != Z.lbase + Z.nlevel) return 0; }
  else if (judging) { judging = 0; next(1); }
  else if (!asking && !washed && another()) ;
  else if (!tried && krefused(GL(WHY)) != NONE) { nfirst = 0; tried = washed = 1; wash(); }
  else if (nfirst = 0, asking || tried++) { LOW->badA = 0; LOW->why = GL(WHY); if (!noroom && fail()) return REASON; next(1); }
  while (at < end) {
    makeroom();
    LOW->badA = 0;
    LOW->why = 0;
    const int failed = !answered();
    if (failed && fail()) return REASON;
    next(failed);
  }
  return 0;
}
"#

end Soulgem.Search
