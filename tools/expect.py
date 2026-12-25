"""expect.py FILE: the UNPROVED and TRUE lines that an accepted export should have, computed from its text alone.
TRUE: the statement of a proved theorem is the raw term of a `Plain` (Soulgem/Statement/Sentence.lean) over Lean's own `Nat`, `Eq` and `False`
(Usual.lean), written as `Tm.words` does (TrueLine.lean). A line with # is a sentence for which there is no line, with the reason."""
import json, re, sys
sys.stdout.reconfigure(encoding='utf-8', newline='\n')
STANDARD = {'.propext', '.Classical.choice', '.Quot.sound'}
name, bad, order, node = {0: ''}, set(), [], bytearray(1 << 20)
def shown(s): return ''.join(chr(c) if 33 <= c < 127 and c not in b'#%.' else '%%%02X' % c for c in s.encode('utf-8', 'surrogatepass'))
def put(i, v):
    if i >= len(node): node.extend(bytes(max(len(node), i + 1 - len(node))))
    node[i] = v
app = re.compile(rb'\{"app":\{"arg":(\d+),"fn":(\d+)\},"ie":(\d+)\}')
bind = re.compile(rb'\{(?:"ie":(\d+),"lam"|"forallE"):\{"binderInfo":"\w+","body":(\d+),"name":\d+,"type":(\d+)\}(?:,"ie":(\d+))?\}')
def terms(x, out):
    if isinstance(x, dict):
        for k, v in x.items():
            if k in ('type', 'value', 'rhs') and isinstance(v, int): out.append(v)
            else: terms(v, out)
    elif isinstance(x, list):
        for v in x: terms(v, out)
    return out
def names(x, out):
    if isinstance(x, dict):
        if 'type' in x and isinstance(x['type'], int): out.append(x['name'])
        for v in x.values(): names(v, out)
    elif isinstance(x, list):
        for v in x: names(v, out)
    return out
def flagged(x):
    if isinstance(x, dict): return x.get('isUnsafe') is True or x.get('safety', 'safe') != 'safe' or any(map(flagged, x.values()))
    return isinstance(x, list) and any(map(flagged, x))
# Nodes and levels that a sentence or the declarations of its constants can have; other nodes are absent.
OWN = {'.False', '.Nat', '.Nat.zero', '.Nat.succ', '.Nat.rec', '.Eq', '.Eq.refl'}
kept, level, own, said = {}, {0: '0'}, {c: False for c in OWN}, []
def raw(i):
    k, a, b = kept[i]
    return str(a) if k == 'var' else 'S' + a if k == 'sort' else a + b if k == 'const' else '%s(%s,%s)' % (k, raw(a), raw(b))
P = '[%s]'
USUAL = {('.False',): ['S0'], ('.Nat', '.Nat.zero', '.Nat.succ'): ['S0+', '.Nat[]', 'pi(.Nat[],.Nat[])'],
    ('.Eq', '.Eq.refl'): ['pi(Su,pi(0,pi(1,S0)))', 'pi(Su,pi(0,app(app(app(.Eq[u],1),0),0)))']}
def usual(x):
    cs = x['types'] + x['ctors']
    want, us = USUAL.get(tuple(name[c['name']] for c in cs)), cs[0]['levelParams']
    if not want or len(us) != (len(want) == 2) or any(c['levelParams'] != us or c['type'] not in kept for c in cs): return False
    return [raw(c['type']).replace('?%d?' % us[0] if us else '?', 'u') for c in cs] == want
class No(Exception): pass
def ty(i):
    """The type (`Ty`) whose raw term node i is, or None."""
    k, a, b = kept[i]
    if k == 'sort': return 'Prop' if a == '0' else None
    if k == 'const': return 'Nat' if a + b == '.Nat[]' else None
    if k != 'pi': return None
    a, b = ty(a), ty(b)
    return a and b and (a, b)
def tyword(t): return t if isinstance(t, str) else '( %s -> %s )' % (tyword(t[0]), tyword(t[1]))
def spine(i):
    xs = []
    while kept[i][0] == 'app': xs.append(kept[i][2]); i = kept[i][1]
    return kept[i], xs[::-1]
def isfalse(i): return kept[i] == ('const', '.False', '[]')
def need(c):
    if not c: raise No
def term(i, ctx, operand=True):
    """Type and text of node i. `ctx` has a type and a level for each variable, or None for the proof that an implication binds."""
    k, a, b = kept[i]
    depth = sum(v is not None for v in ctx)
    def bind(word, t, body, sep):
        u, w = term(body, [(t, depth)] + ctx, False)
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
        u, p = term(a, ctx); need(u == 'Prop')
        if isfalse(b): return u, 'not ' + p
        u, q = term(b, [None] + ctx); need(u == 'Prop')
        return u, '( %s -> %s )' % (p, q)
    (k, c, us), xs = spine(i)
    if k == 'const':
        if c + us == '.Nat.zero[]' and not xs: return 'Nat', '0'
        if c + us == '.False[]' and not xs: return 'Prop', 'False'
        if c + us == '.Nat.succ[]' and len(xs) == 1:
            u, w = term(xs[0], ctx); need(u == 'Nat')
            return u, str(int(w) + 1) if w.isdigit() else '( succ %s )' % w
        if c + us == '.Eq[0+]' and len(xs) == 3:
            t = ty(xs[0]); need(t)
            (u, x), (v, y) = term(xs[1], ctx), term(xs[2], ctx); need(u == v == t)
            return 'Prop', '( %s %s %s )' % (x, '<->' if t == 'Prop' else '=', y)
        need(c + us == '.Nat.rec[0+]' and len(xs) >= 4 and kept[xs[0]][0] == 'lam' and ty(kept[xs[0]][1]) == 'Nat')
        if len(xs) == 4:
            t = ty(kept[xs[0]][2]); need(t)
            (u, z), (v, s), (n, m) = (term(x, ctx) for x in xs[1:]); need(u == t and v == ('Nat', (t, t)) and n == 'Nat')
            return t, '( rec %s %s %s )' % (z, s, m)
    need(kept[i][0] == 'app')
    (u, f), (v, x) = term(a, ctx), term(b, ctx); need(isinstance(u, tuple) and u[0] == v)
    return u[1], '( %s $ %s )' % (f, x)
def uses(i):
    k, a, b = kept[i]
    return {a} if k == 'const' else set() if k in ('var', 'sort') else uses(a) | uses(b)
def sentence(i):
    if i not in kept: return None
    try: u, w = term(i, [], False)
    except No: return None
    return w if u == 'Prop' else None
size = 0
for line in open(sys.argv[1], 'rb'):
    size += len(line)
    m = app.match(line)
    if m:
        a, f, i = map(int, m.groups())
        put(i, node[a] | node[f])
        if a in kept and f in kept: kept[i] = ('app', f, a)
        continue
    m = bind.match(line)
    if m:
        i, b, a = int(m[1] or m[4]), int(m[2]), int(m[3])
        put(i, node[a] | node[b])
        if a in kept and b in kept: kept[i] = ('lam' if m[1] else 'pi', a, b)
        continue
    x = json.loads(line)
    if 'in' in x:
        if 'str' in x: name[x['in']] = name[x['str']['pre']] + '.' + shown(x['str']['str'])
        else: name[x['in']] = name[x['num']['pre']] + '#' + str(x['num']['i'])
    elif 'ie' in x:
        i = x['ie']
        if 'const' in x: v = x['const']['name'] in bad
        elif 'proj' in x: v = x['proj']['typeName'] in bad or node[x['proj']['struct']]
        elif 'letE' in x: v = node[x['letE']['type']] | node[x['letE']['value']] | node[x['letE']['body']]
        else: v = 0
        put(i, int(v))
        if 'bvar' in x: kept[i] = ('var', x['bvar'], 0)
        elif 'sort' in x: kept[i] = ('sort', level[x['sort']], 0)
        elif 'const' in x and name[x['const']['name']] in OWN: kept[i] = ('const', name[x['const']['name']], P % ','.join(level[u] for u in x['const']['us']))
    elif 'il' in x:
        if 'succ' in x: level[x['il']] = level[x['succ']] + '+'
        elif 'param' in x: level[x['il']] = '?%d?' % x['param']
        else: level[x['il']] = 'max'
    elif 'meta' in x: pass
    else:
        ds = names(x, [])
        if flagged(x) or ('axiom' in x and name[ds[0]] not in STANDARD) or any(node[t] for t in terms(x, [])):
            for d in ds:
                if d not in bad: bad.add(d); order.append(d)
        if 'inductive' in x and usual(x['inductive']):
            for d in ds: own[name[d]] = True
        for k in ('thm', 'def', 'opaque'):
            w = sentence(x[k]['type']) if k in x else None
            if w: said.append((w, k, ds[0], uses(x[k]['type'])))
for s in sorted('UNPROVED ' + name[d] + ' ;' for d in order): print(s)
out = []
for w, k, d, cs in said:
    why = 'unproved' if d in bad else 'altered constants' if not all(own[c] for c in cs) else '' if k == 'thm' else k
    out.append(('# %s, %s: ' % (why, name[d]) if why else '') + 'TRUE ' + w + ' ;')
for s in sorted(out): print(s)
print('BYTES', size)
