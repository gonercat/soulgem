// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#define IMAGE
#include "place.h"
extern __attribute__((noreturn)) void over(void);
extern __attribute__((noreturn)) void bad(void);
