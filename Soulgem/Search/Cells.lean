/-! Types, and cells that the loader and the search share. -/

namespace Soulgem.Search

def cells : String := r#"
#define LIKELY(x) __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)
// Counters of `lists`, and its table in st: a list (or OFSORT and a level), the names and the levels put for them, and what this gives.
enum { FURTHER = 259, NPUTS = 260, FLAWED = 261, ASKED = 262, CELL = 263, PUTS = 1u << 31 | 1 << 20, OFSORT = 1u << 31 };
enum { TIGHT = (1 << 28) - 1 };  // cell of tx: how often the largest table of values is halved
enum { MADE = 2147614721u };  // cell of st: how many terms the loader has put behind those of the text
"#

end Soulgem.Search
