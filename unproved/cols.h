// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
#pragma once
#include "image.h"
#include <stdint.h>
#include <stddef.h>
typedef uint8_t u8, cell8;
typedef uint32_t u32, cell32;
typedef uint64_t u64, cell64;
#define AI static inline __attribute__((always_inline))
#define NI static __attribute__((noinline))
#define LIKELY(x) __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)
#ifndef LOW
#define LOW 0x20000000ull
#endif
#define ROW(n, b, s) extern void put_##n(u64 i, u64 v); AI const u32 *at_##n(u64 i) { return (const u32 *)(b + (u64)(u32)i * s); } AI u64 RD_##n(u64 i) { return *at_##n(i); }
#define COL(n, b, s) static const cell##s *const n = (const cell##s *)b; extern void put_##n(u64 i, u64 v); AI u64 RD_##n(u64 i) { return n[(u32)i]; }
#include "cols.inc"
extern u64 fetch(u64 from, u64 n);
AI __attribute__((noreturn)) void stop_(void) { fetch(0, LIM); for (;;); }
#define stop() stop_()
#define refused(line) bad()
