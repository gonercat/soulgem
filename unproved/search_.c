// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#include "blk.h"
#undef Z
#define Z (*(Fill *)0x80000000ull)
enum { WHY = 257 };
static u32 now, at, tried, planned, judging, washed, asking;
u32 nblocks, npassed, inblock;
void blksay(u32 r, const char *what, u32 t) { (void)r; (void)what; (void)t; }
AI void lost(u32 a, u32 b) { (void)a; (void)b; }
AI void traced(u32 k, u32 s, u32 h, u32 r) { (void)k; (void)s; (void)h; (void)r; }
extern u64 W_nodes(u64), W_bblock(void);
void op_nodes(void) {
  for (u32 i = 0; i < Z.nstage; i++) { const Stage *s = Z.stage + i; W_note(0, 4ull * i, s->kind); W_note(0, 4ull * i + 1, s->a); W_note(0, 4ull * i + 2, s->b); W_note(0, 4ull * i + 3, s->c); }
  planned = 1;
  W_nodes(Z.nstage);
}
void op_block(void) { W_bblock(); }
_Static_assert(sizeof(Low) <= 0x0f000000 && sizeof(Fill) <= 0x80000000, "LOW ends at .bss, Z at 4 GiB");
#include "search0.c"
__attribute__((always_inline)) inline u64 bcmp7(u64 g, u64 t, u64 key, u64 p, u64 q, u64 r, u64 note) {
  register u64 a1 __asm__("rdi") = g, a2 __asm__("rsi") = t, a3 __asm__("rdx") = key, a4 __asm__("rcx") = p, a5 __asm__("r8") = q, a6 __asm__("r9") = r, a7 __asm__("r10") = note, to __asm__("rax");
  __asm__ volatile("call W_bcmp" : "=r"(to), "+r"(a1), "+r"(a2), "+r"(a3), "+r"(a4), "+r"(a5), "+r"(a6), "+r"(a7) : : "r11", "cc", "memory");
  return to;
}
#define W_bcmp bcmp7
AI u32 zeros(u32 m) { for (u32 i = 1; i < 32; i *= 2) m |= m >> i; return 32 - (u32)__builtin_popcount(m); }
#define __builtin_clz zeros
#include "blkfill.c"
AI u32 firstrow(u64 k) { return (u32)gd[8 * pt[5 * k + 4] + 1] + 1; }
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
// Exit 1 only with a reason. Unmarked, the run is refused by `owed`.
static void fail(void) {
  judging = 1;
  if (!full() && ((GL(258) & NATWRONG && numbered(at)) || (ready() && (asking ? reasoned() : judged(at))))) over();
  judging = 0;
  LOW->room = NONE;
  forget();
}
static void next(int failed) {
  const u32 q = at + asking;
  tried = washed = nfirst = 0;
  if ((asking || (failed && ck[at] == D_IND)) && q <= GL(145) && recordof(q) == recordof(at) && gc[16ull * q - 15] <= C_REC) asking++;
  else { asking = 0; at++; }
}
void search(void) {
  const u32 k = (u32)*(const volatile u64 *)SP, end = firstrow(k);
  if (now) clear();
  LOW->room = NONE;
  if (now != k) {
    if (!now) LOW->ntrue = findtrue();
    W_reset(); now = k; at = firstrow(k - 1); tried = 0;
    planrun(at, end);
    forget();
  }
  else if (planned) { planned = 0; if (GL(37) != Z.base + Z.nnew || GL(35) != Z.lbase + Z.nlevel) return; }
  else if (judging) { judging = 0; next(1); }
  else if (!asking && !washed && another()) ;
  else if (!tried && krefused(GL(WHY)) != NONE) { nfirst = 0; tried = washed = 1; wash(); }
  else if (nfirst = 0, asking || tried++) { LOW->badA = 0; LOW->why = GL(WHY); fail(); next(1); }
  while (at < end) {
    if (GL(0) > MAXVALUES || (GL(97) == GL(4) && !co[at])) forget();
    LOW->badA = 0;
    LOW->why = 0;
    const int failed = !answered();
    if (failed) fail();
    next(failed);
  }
}
