"""expect.py FILE: the UNPROVED and TRUE lines that an accepted export should have, computed from its text alone.
UNPROVED: `File.Unproved` of STATEMENT.lean, with `File.Needs` and `File.Standard`.
TRUE: the statement of a proved theorem is the raw term of a `Plain` (Soulgem/Statement/Sentence.lean) over Lean's own `Nat`, `Eq` and `False`
(Usual.lean), written as `Tm.words` does (TrueLine.lean). A line with # is a sentence for which there is no line, with the reason.
It is made for the files of cases/, not for every file: a deep term ends it with a RecursionError, it gives a line for some sentences that the
program leaves out, such as `(∀ _ : Prop, False) → ∀ _ : Prop, False`, and it does not know a word such as `or` for a term written out.
It ends with an error at a kind of line that it does not know."""
import json, sys
sys.stdout.reconfigure(encoding='utf-8', newline='\n')
def shown(s): return ''.join(chr(c) if 33 <= c < 127 and c not in b'#%.' else '%%%02X' % c for c in s.encode('utf-8', 'surrogatepass'))

# Terms as (kind, a, b). `usual` is File.usual of STATEMENT.lean, one `Stated` per entry: kind and constants (name, level parameters, type).
def var(i): return 'var', i, 0
def sort(u): return 'sort', u, 0
def const(n, *us): return 'const', n, us
def pi(a, *b): return ('pi', a, pi(*b)) if b else a
def app(f, *xs): return app(('app', f, xs[0]), *xs[1:]) if xs else f
def usual(v, q):
    u, b, prop = '?' + v, var, sort('0')
    def eq(l, A, x, y): return app(const('.Eq', l), A, x, y)
    def iff(p, r): return app(const('.Iff'), p, r)
    def nonempty(A): return app(const('.Nonempty', u), A)
    def quot(A, r): return app(const('.Quot', u), A, r)
    def mk(A, r, x): return app(const('.Quot.mk', u), A, r, x)
    nat, rel = const('.Nat'), pi(b(0), b(1), prop)
    return [
        ('type', [('.False', [], prop)]),
        ('type', [('.Nat', [], sort('0+')), ('.Nat.zero', [], nat), ('.Nat.succ', [], pi(nat, nat))]),
        ('type', [('.Eq', [v], pi(sort(u), b(0), b(1), prop)), ('.Eq.refl', [v], pi(sort(u), b(0), eq(u, b(1), b(0), b(0))))]),
        ('type', [('.Iff', [], pi(prop, prop, prop)),
                  ('.Iff.intro', [], pi(prop, prop, pi(b(1), b(1)), pi(b(1), b(3)), iff(b(3), b(2))))]),
        ('type', [('.Nonempty', [v], pi(sort(u), prop)), ('.Nonempty.intro', [v], pi(sort(u), b(0), nonempty(b(1))))]),
        ('quot', [('.Quot', [v], pi(sort(u), rel, sort(q)))]),
        ('quot', [('.Quot.mk', [v], pi(sort(u), rel, b(1), quot(b(2), b(1))))]),
        ('axiom', [('.propext', [], pi(prop, prop, iff(b(1), b(0)), eq('0+', prop, b(2), b(1))))]),
        ('axiom', [('.Classical.choice', [v], pi(sort(u), nonempty(b(0)), b(1)))]),
        ('axiom', [('.Quot.sound', [v], pi(sort(u), rel, b(1), b(2), app(b(2), b(1), b(0)),
                                           eq(q, quot(b(4), b(3)), mk(b(4), b(3), b(2)), mk(b(4), b(3), b(1)))))])]
STANDARD = {cs[0][0]: cs[0][2] for k, cs in usual('', '') if k == 'axiom'}
OWN = {n for _, cs in usual('', '') for n, _, _ in cs} | {'.Nat.rec'}
def consts(t): return {t[1]} if t[0] == 'const' else consts(t[1]) | consts(t[2]) if t[0] in ('app', 'pi') else set()
def same(i, t):
    if i not in kept or kept[i][0] != t[0]: return False
    if t[0] in ('app', 'pi'): return same(kept[i][1], t[1]) and same(kept[i][2], t[2])
    return kept[i] == t
def is_usual(kind, cs):
    """`cs`: (name, level parameters, node of the type) of each constant of a declaration."""
    v = cs[0][1][0] if cs and cs[0][1] else ''
    return any(k == kind and len(es) == len(cs) and all(c[:2] == e[:2] and same(c[2], e[2]) for c, e in zip(cs, es))
               for q in ('?' + v, 'max(0+,?%s)' % v) for k, es in usual(v, q))
def standard(a, unusual): return a in STANDARD and not ({a} | consts(STANDARD[a])) & unusual

# `Literal.names`
def number(positive): return ['.Nat.zero', '.Nat.succ'] if positive else ['.Nat.zero']
def literal(kind, s):
    if kind == 'natVal': return number(s.strip('0') != '')
    if kind == 'strVal':
        return ['.String.ofList', '.List.nil', '.Char'] + (['.List.cons', '.Char.ofNat'] + number(s.strip('\0') != '') if s else [])
    b = bytes.fromhex(s)
    return ['.ByteArray.mk', '.Array.mk', '.UInt8', '.List.nil'] + (['.List.cons', '.UInt8.ofNat'] + number(any(b)) if b else [])

class No(Exception): pass
def ty(i):
    """The type (`Ty`) whose raw term node i is, or None."""
    k, a, b = kept[i]
    if k == 'sort': return 'Prop' if a == '0' else None
    if k == 'const': return 'Nat' if (a, b) == ('.Nat', ()) else None
    if k != 'pi': return None
    a, b = ty(a), ty(b)
    return a and b and (a, b)
def tyword(t): return t if isinstance(t, str) else '( %s -> %s )' % (tyword(t[0]), tyword(t[1]))
def spine(i):
    xs = []
    while kept[i][0] == 'app': xs.append(kept[i][2]); i = kept[i][1]
    return kept[i], xs[::-1]
def isfalse(i): return kept[i] == ('const', '.False', ())
def need(c):
    if not c: raise No
def words(i, ctx, operand=True):
    """Type and text of node i. `ctx` has a type and a level for each variable, or None for the proof that an implication binds."""
    k, a, b = kept[i]
    depth = sum(v is not None for v in ctx)
    def bind(word, t, body, sep):
        u, w = words(body, [(t, depth)] + ctx, False)
        w = '%s x%d : %s %s %s' % (word, depth, tyword(t), sep, w)
        return u, '( %s )' % w if operand else w
    if k == 'var':
        need(a < len(ctx) and ctx[a])
        return ctx[a][0], 'x%d' % ctx[a][1]
    if k == 'lam':
        t = ty(a); need(t)
        u, w = bind('fun', t, b, '=>')
        return (t, u), w
    if k == 'pi':
        t = ty(a)
        if t:
            u, w = bind('forall', t, b, ','); need(u == 'Prop')
            return u, w
        if isfalse(b) and kept[a][0] == 'pi':
            c, d = kept[a][1:]
            if ty(c) and kept[d][0] == 'pi' and isfalse(kept[d][2]) and not ty(kept[d][1]):
                u, w = bind('exists', ty(c), kept[d][1], ','); need(u == 'Prop')
                return u, w
        u, p = words(a, ctx); need(u == 'Prop')
        if isfalse(b): return u, 'not ' + p
        u, q = words(b, [None] + ctx); need(u == 'Prop')
        return u, '( %s -> %s )' % (p, q)
    (k, c, us), xs = spine(i)
    if k == 'const':
        if (c, us) == ('.Nat.zero', ()) and not xs: return 'Nat', '0'
        if (c, us) == ('.False', ()) and not xs: return 'Prop', 'False'
        if (c, us) == ('.Nat.succ', ()) and len(xs) == 1:
            u, w = words(xs[0], ctx); need(u == 'Nat')
            return u, str(int(w) + 1) if w.isdigit() else '( succ %s )' % w
        if (c, us) == ('.Eq', ('0+',)) and len(xs) == 3:
            t = ty(xs[0]); need(t)
            (u, x), (v, y) = words(xs[1], ctx), words(xs[2], ctx); need(u == v == t)
            return 'Prop', '( %s %s %s )' % (x, '<->' if t == 'Prop' else '=', y)
        need((c, us) == ('.Nat.rec', ('0+',)) and len(xs) >= 4 and kept[xs[0]][0] == 'lam' and ty(kept[xs[0]][1]) == 'Nat')
        if len(xs) == 4:
            t = ty(kept[xs[0]][2]); need(t)
            (u, z), (v, s), (n, m) = (words(x, ctx) for x in xs[1:]); need(u == t and v == ('Nat', (t, t)) and n == 'Nat')
            return t, '( rec %s %s %s )' % (z, s, m)
    need(kept[i][0] == 'app')
    (u, f), (v, x) = words(a, ctx), words(b, ctx); need(isinstance(u, tuple) and u[0] == v)
    return u[1], '( %s $ %s )' % (f, x)
def uses(i):
    k, a, b = kept[i]
    return {a} if k == 'const' else set() if k in ('var', 'sort') else uses(a) | uses(b)
def sentence(i):
    if i not in kept: return None
    try: u, w = words(i, [], False)
    except No: return None
    return w if u == 'Prop' else None
def unknown(what, line): sys.exit('expect.py: not supported: %s in %r' % (what, line[:200]))
def pair(k, i, a, b):
    """A node of the kind app, lam or pi, with the children a and b."""
    node[i] = node[a] or node[b]
    if a in kept and b in kept: kept[i] = (k, a, b)

def term(i, k, v, line):
    """A node from its JSON value. node[i]: its constants or literals name a member of `bad`."""
    if k == 'app': pair('app', i, v['fn'], v['arg'])
    elif k in ('lam', 'forallE'): pair('lam' if k == 'lam' else 'pi', i, v['type'], v['body'])
    elif k == 'bvar': node[i] = False; kept[i] = var(v)
    elif k == 'sort': node[i] = False; kept[i] = sort(level[v])
    elif k == 'const':
        n = name[v['name']]
        node[i] = n in bad
        if n in OWN: kept[i] = const(n, *(level[u] for u in v['us']))
    elif k == 'letE': node[i] = node[v['type']] or node[v['value']] or node[v['body']]
    elif k == 'proj': node[i] = node[v['struct']] or name[v['typeName']] in bad
    elif k in ('natVal', 'strVal', 'byteArrayVal'): node[i] = any(n in bad for n in literal(k, v))
    elif k == 'mdata':
        node[i] = node[v['expr']]
        if v['expr'] in kept: kept[i] = kept[v['expr']]
    else: unknown('term ' + k, line)

def read():
    """One pass over the file. `bad`, the names that bad an axiom that is not standard, grows by what this pass finds."""
    unsafe, axioms, unusual, said, size = set(), set(), set(), [], 0
    for line in open(sys.argv[1], 'rb'):
        size += len(line)
        x = json.loads(line)
        if 'meta' in x: continue
        table = next((t for t in ('ie', 'in', 'il') if t in x), None)
        i = x.pop(table) if table else None
        (k, v), = x.items()
        if table == 'ie': term(i, k, v, line)
        elif table == 'in':
            if k not in ('str', 'num'): unknown('name ' + k, line)
            name[i] = name[v['pre']] + ('.' + shown(v['str']) if k == 'str' else '#%d' % v['i'])
        elif table == 'il':
            if k == 'succ': level[i] = level[v] + '+'
            elif k == 'param': level[i] = '?' + name[v]
            elif k in ('max', 'imax'):
                w = '%s(%s,%s)' % (k, level[v[0]], level[v[1]])
                level[i] = w if len(w) < 1000 else k
            else: unknown('level ' + k, line)
        else:
            if k not in ('axiom', 'def', 'opaque', 'thm', 'quot', 'inductive'): unknown('declaration ' + k, line)
            cs = v['types'] + v['ctors'] if k == 'inductive' else [v]
            members = cs + v['recs'] if k == 'inductive' else cs
            ds = [name[c['name']] for c in members]
            roots = [c['type'] for c in members] + [r['rhs'] for c in members for r in c.get('rules', ())]
            if 'value' in v: roots.append(v['value'])
            if any(node[t] for t in roots): bad.update(ds)
            if any(c.get('isUnsafe') or c.get('safety', 'safe') != 'safe' for c in members): unsafe.update(ds)
            if k == 'axiom': axioms.update(ds)
            stated = [(name[c['name']], [name[p] for p in c['levelParams']], c['type']) for c in cs]
            if not is_usual('type' if k == 'inductive' else k, stated): unusual.update(ds)
            if k in ('thm', 'def', 'opaque'):
                w = sentence(v['type'])
                if w: said.append((w, k, ds[0], uses(v['type'])))
    return unsafe, axioms, unusual, said, size

name, level, kept, node, bad = {0: ''}, {0: '0'}, {}, {}, set()
while True:
    known = len(bad)
    kept.clear()
    unsafe, axioms, unusual, said, size = read()
    bad |= {a for a in axioms if not standard(a, unusual)}
    if len(bad) == known: break
unproved = bad | unsafe
for s in sorted('UNPROVED ' + d + ' ;' for d in unproved): print(s)
out = []
for w, k, d, cs in said:
    why = 'unproved' if d in unproved else 'altered constants' if cs & unusual else '' if k == 'thm' else k
    out.append(('# %s, %s: ' % (why, d) if why else '') + 'TRUE ' + w + ' ;')
for s in sorted(out): print(s)
print('BYTES', size)
