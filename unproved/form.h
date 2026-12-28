// Not proved: the proof only confines this code (where it writes and jumps), and the theorems hold whatever values it writes. See tools/rebuild.py.
// Lines in the printer's form: no white space, keys in order, the printer's escapes.
enum { KEYS = 32, DEPTH = 24 };
static u32 form;
AI void out(u32 c) { NEED(form < CLEAN); clean[form++] = (u8)c; }
AI P blanks(P p) { while (*p == ' ' || *p == '\t' || *p == '\r') p++; return p; }
static u32 code(P p) {
  u32 x = 0;
  for (u32 i = 0; i < 4; i++) { const u8 c = p[i] | 32; NEED(digit(p[i]) || (c >= 'a' && c <= 'f')); x = x << 4 | hex(p[i]); }
  return x;
}
static void character(u32 c) {
  if (c < 0x80) {
    if (c == '"' || c == '\\') out('\\');
    else if (c == '\n' || c == '\r') { out('\\'); c = c == '\n' ? 'n' : 'r'; }
    else if (c < ' ') { out('\\'); out('u'); out('0'); out('0'); out('0' + (c >> 4)); c = (u8)"0123456789abcdef"[c & 15]; }
    out(c);
    return;
  }
  if (c < 0x800) out(0xc0 | c >> 6);
  else {
    if (c < 0x10000) out(0xe0 | c >> 12); else { out(0xf0 | c >> 18); out(0x80 | (c >> 12 & 63)); }
    out(0x80 | (c >> 6 & 63));
  }
  out(0x80 | (c & 63));
}
static P quoted(P p) {
  out('"');
  while (*p != '"') {
    u32 c = *p++;
    NEED(c >= ' ');
    if (LIKELY(c != '\\')) {
      if (UNLIKELY(c >= 0x80)) { const P q = utf8(p - 1); if (!q) marred = 1; else while (p < q) { out(c); c = *p++; } }
      out(c);
      continue;
    }
    c = *p++;
    if (c == 'u') {
      c = code(p);
      p += 4;
      if (c >> 11 == 0xd800 >> 11) {
        const u32 d = c >> 10 == 0xd800 >> 10 && p[0] == '\\' && p[1] == 'u' ? code(p + 2) : 0;
        if (d >> 10 == 0xdc00 >> 10) { c = 0x10000 + ((c & 1023) << 10 | (d & 1023)); p += 6; } else fault();
      }
    } else c = c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c == 'b' ? '\b' : c == 'f' ? '\f' : c;
    character(c);
  }
  out('"');
  return p + 1;
}
AI int before(u32 a, u32 b) { while (clean[a] == clean[b] && clean[a] != ':') a++, b++; return clean[a] < clean[b]; }
static P value(P p, u32 depth);
// Rows by depth: the image has no stores through an index into the frame.
static struct Span { u32 from, to; } spans[DEPTH][KEYS];
static u32 orders[DEPTH][KEYS];
static P members(P p, u32 depth) {
  struct Span *const m = spans[depth];
  u32 *const order = orders[depth], n = 0, ordered = 1;
  const u32 from = form;
  for (p = blanks(p); n || *p != '}'; p = blanks(p + 1)) {
    NEED(n < KEYS && *p == '"');
    m[n].from = form;
    p = blanks(quoted(p + 1));
    NEED(*p == ':');
    out(':');
    p = blanks(value(blanks(p + 1), depth));
    m[n].to = form;
    u32 i = n++;
    for (; i && before(m[n - 1].from, m[order[i - 1]].from); i--) { order[i] = order[i - 1]; ordered = 0; }
    order[i] = n - 1;
    if (*p != ',') break;
    out(',');
  }
  NEED(*p == '}');
  if (!ordered) {
    const u32 copy = form;
    for (u32 i = 0; i < n; i++) { if (i) out(','); for (u32 k = m[order[i]].from; k < m[order[i]].to; k++) out(clean[k]); }
    const u32 len = form - copy;
    for (u32 i = 0; i < len; i++) clean[from + i] = clean[copy + i];
    form = from + len;
  }
  out('}');
  return p + 1;
}
static P value(P p, u32 depth) {
  if (*p == '"') return quoted(p + 1);
  if (*p == '{') { NEED(depth); out('{'); return members(p + 1, depth - 1); }
  if (*p == '[') {
    NEED(depth);
    out('[');
    p = blanks(p + 1);
    while (*p != ']') {
      p = blanks(value(p, depth - 1));
      if (*p == ',') { out(','); p = blanks(p + 1); NEED(*p != ']'); } else NEED(*p == ']');
    }
    out(']');
    return p + 1;
  }
  const P q = p;
  while (digit(*p) || (*p >= 'a' && *p <= 'z')) out(*p++);
  NEED(p > q);
  return p;
}
static P asis(P p, u32 depth) {
  if (*p == '"') {
    for (p++; *p != '"'; p++) {
      if (UNLIKELY((int8_t)*p < ' ')) { if (*p < ' ') return 0; const P q = utf8(p); if (q) p = q - 1; else marred = 1; continue; }
      if (UNLIKELY(*p == '\\') && *++p != '"' && *p != '\\' && *p != 'n' && *p != 'r') return 0;
    }
    return p + 1;
  }
  if (*p == '{') {
    if (!depth || *++p == '}') return 0;
    P last = p;
    for (u32 n = 0; n < KEYS; n++) {
      const P key = p;
      if (*p != '"' || !(p = asis(p, 0)) || *p != ':') return 0;
      if (n) {
        P a = key, b = last;
        while (*a == *b && *a != ':') a++, b++;
        if (*a < *b) return 0;
        last = key;
      }
      if (!(p = asis(p + 1, depth - 1))) return 0;
      if (*p == '}') return p + 1;
      if (*p++ != ',') return 0;
    }
    return 0;
  }
  if (*p == '[') {
    if (!depth) return 0;
    if (*++p == ']') return p + 1;
    for (;; p++) {
      if (!(p = asis(p, depth - 1))) return 0;
      if (*p == ']') return p + 1;
      if (*p != ',') return 0;
    }
  }
  const P q = p;
  while (digit(*p) || (*p >= 'a' && *p <= 'z')) p++;
  return p > q ? p : 0;
}
AI P little(P p, u32 *n) { u32 x = 0, k = 0; for (; digit(*p); p++, k++) x = 10 * x + (*p - '0'); *n = x; return k && k < 10 ? p : 0; }
AI P appline(P p, u32 *a, u32 *f, u32 *i) {
  if (!IS(p, "{\"app\":{\"arg\":") || !(p = little(p + LEN("{\"app\":{\"arg\":"), a))) return 0;
  if (!IS(p, ",\"fn\":") || !(p = little(p + LEN(",\"fn\":"), f))) return 0;
  if (!IS(p, "},\"ie\":") || !(p = little(p + LEN("},\"ie\":"), i))) return 0;
  return IS(p, "}\n") ? p + 2 : 0;
}
// Looks at the digits of a byte literal, if the line at p has one.
AI void digits(P p) {
  if (!IS(p, "{\"byteArrayVal\":\"")) return;
  for (p += LEN("{\"byteArrayVal\":\""); *p != '"'; p += 2) if (!xdigit(p[0]) || !xdigit(p[1])) { marred = 1; return; }
}
// The first line from p on that is not in the printer's form, or e.
static P printed(P p, P e) {
  u32 a, f, i;
  for (P q; p < e; p = q) if (!(q = appline(p, &a, &f, &i))) {
    q = asis(p, DEPTH);
    if (!q || *q++ != '\n') return p;
    digits(p);
  }
  return p;
}
// Whether the text is in the printer's form; `clean` gets it in that form. The lines before `at` are known to be so.
NI int formed(P p, P at, P e) {
  int same = 1;
  form = 0;
  for (;;) {
    const u64 n = (u64)(at - p);
    NEED(form + n + 8 <= CLEAN);
    for (u64 i = 0; i < n; i += 8) __builtin_memcpy(clean + form + i, p + i, 8);
    form += (u32)n;
    if (at >= e) return same;
    const u32 from = form;
    p = blanks(value(blanks(at), DEPTH));
    NEED(*p == '\n');
    out('\n');
    p++;
    same &= form - from == (u64)(p - at);
    for (u32 i = from; same && i < form; i++) same = clean[i] == at[i - from];
    digits(clean + from);
    at = printed(p, e);
  }
}
