#!/usr/bin/env python3
"""show.py PROOF KNOWN NAME...: what the theorem or definition NAME of the exported proof PROOF says, read from that file alone.

Prints them, the axioms of the file and every definition behind them, each after one that uses it, but for the records that
KNOWN has as well. Exit 0 if KNOWN has them all. KNOWN is an export made by the reader, or - for none:
  of a Lean file with the same definitions, theorems ending in `sorry`: then nothing may be left;
  of Lean's library: then what this project defines is left.
Two records are the same if type, value and all else agree. These do not count: names of bound variables and universes, unfolding
hints, the module in a private name, the name of a definition with the same content, and which proof a definition contains. `sorry` in
PROOF is never the same.

A program, a definition put together from pieces `bytesOf N n` by `List.append`, is given by its length and sha256, to compare with the
file. Two such definitions are the same here, so the reader's file may have any other bytes.

In the text every argument is shown and no notation; xN is the variable that N binders surround. `with` begins hints, permissions and
what a type lacks. Recursors are left out, a checker derives them, and so are proofs inside definitions."""
import hashlib
import json
import re
import sys
from array import array

WORDS = re.compile(r'x?\d+|fun|forall|let|in|max|imax|Sort|param|proj|with|number')
TERM = re.compile(rb'"ie":(\d+)')
BYTES, APPEND = ('Soulgem', 'X86', 'bytesOf'), ('List', 'append')
STR = 'String.ofList Char.ofNat List Char String Nat'.split()


def escaped(s, more=''):
    return ''.join(c if '!' <= c <= '~' and c not in more else ''.join(f'%{b:02X}' for b in c.encode()) for c in s)


def shown(n):
    t = ''.join(f'#{s}' if isinstance(s, int) else '.' + escaped(s, '#%.(){}:=>,"+|') for s in n)
    return t[1:] if t[1:2] not in ('', '.', '#') and t[0] == '.' and not WORDS.fullmatch(t[1:]) else t or '.'


def number(n):
    if n < 10 ** 40:
        return str(n)
    b = n.to_bytes((n.bit_length() + 7) // 8, 'little')
    return f'(number of {digest(b)}, lowest first)'


def digest(b):
    return f'{len(b)} bytes, sha256 {hashlib.sha256(b).hexdigest()}'


def once(pairs):
    o = dict(pairs)
    return o if len(o) == len(pairs) else sys.exit(f'a key twice in {pairs}')


class File:
    def __init__(s, path):
        s.file, s.at, s.cache = open(path, 'rb'), array('Q'), {}
        s.N, s.L, s.decl = {0: ()}, {0: {'zero': 0}}, {}
        place = len(s.file.readline())
        for line in s.file:
            if m := TERM.search(line):
                if int(m[1]) != len(s.at):
                    sys.exit(f'term {int(m[1])} where {len(s.at)} should stand')
                s.at.append(place)
            else:
                s.read(json.loads(line, object_pairs_hook=once))
            place += len(line)

    def read(s, o):
        for t, tag in (s.N, 'in'), (s.L, 'il'):
            if o.get(tag) in t:
                sys.exit(f'{tag} {o[tag]} is given twice')
        if 'in' in o:
            p = o.get('str') or o['num']
            s.N[o['in']] = s.N[p['pre']] + (p['str'] if 'str' in p else p['i'],)
        elif 'il' in o:
            s.L[o.pop('il')] = o
        else:
            (k, c), = o.items()
            for x in c['types'] + c['ctors'] + c['recs'] if k == 'inductive' else [c]:
                if s.N[x['name']] in s.decl:
                    sys.exit(f'{shown(s.N[x["name"]])} is declared twice')
                s.decl[s.N[x['name']]] = k, c

    def kind(s, n):
        return s.decl.get(n, ('absent',))[0]

    def node(s, i):
        """Kind and content of the term i, without metadata."""
        if i not in s.cache:
            s.file.seek(s.at[i])
            o = json.loads(s.file.readline(), object_pairs_hook=once)
            if o.pop('ie') != i:
                sys.exit(f'term {i} has another number')
            s.cache[i], = o.items()
        k, x = s.cache[i]
        return s.node(x['expr']) if k == 'mdata' else (k, x)

    def spine(s, i):
        """What the term i applies, and the arguments."""
        args = []
        while (t := s.node(i))[0] == 'app':
            args.append(t[1]['arg'])
            i = t[1]['fn']
        return i, args[::-1]

    def unfold(s, i, used):
        """What the term i applies, and the arguments; a name without arguments stands for its definition."""
        while True:
            i, args = s.spine(i)
            k, x = s.node(i)
            name = s.N[x['name']] if k == 'const' else (k,)
            if args or s.kind(name) != 'def':
                used[name] = 1
                return name, args, x
            i = s.decl[name][1]['value']

    def number(s, i, used):
        name, args, x = s.unfold(i, used)
        if name == ('natVal',):
            return int(x)
        if name not in (('Nat', 'add'), ('Nat', 'shiftLeft')) or len(args) != 2:
            raise ValueError
        a, b = (s.number(j, used) for j in args)
        return a + b if name[1] == 'add' else a << b

    def program(s, n):
        """The bytes of the program that the definition n is, and the names that say how; or None. `++`, `+` and `<<<` are not
        read, since an instance decides what they do."""
        out, used, todo = [], {}, [s.decl[n][1]['value']] if s.kind(n) == 'def' else []
        while todo:
            name, args, _ = s.unfold(todo.pop(), used)
            if name == APPEND and len(args) == 3:
                todo += [args[2], args[1]]
            elif name == BYTES and len(args) == 2:
                try:
                    size = s.number(args[1], used)
                    out.append((s.number(args[0], used) % 256 ** size).to_bytes(size, 'little'))
                except ValueError:
                    return None
            else:
                return None
        used.pop(('natVal',), 0)
        return (b''.join(out), used) if out else None

    def level(s, i):
        (k, x), = s.L[i].items()
        if k == 'zero':
            return '0'
        if k == 'param':
            return shown(s.N[x])
        if k == 'succ':
            return str(int(b) + 1) if (b := s.level(x)).isdigit() else f'({b} + 1)'
        return f'({k} {s.level(x[0])} {s.level(x[1])})'

    def term(s, i, d, used):
        k, x = s.node(i)
        if k == 'bvar':
            return f'x{d - 1 - x}' if x < d else sys.exit('loose variable')
        if k == 'sort':
            return f'Sort.{{{s.level(x)}}}'
        if k == 'const':
            used[s.N[x['name']]] = 1
            return shown(s.N[x['name']]) + ('.{' + ', '.join(map(s.level, x['us'])) + '}' if x['us'] else '')
        if k == 'app':
            f, args = s.spine(i)
            return ' '.join(s.arg(a, d, used) for a in [f, *args])
        if k in ('lam', 'forallE', 'letE'):
            w, sep = {'lam': ('fun', ' =>'), 'forallE': ('forall', ','), 'letE': ('let', ' in')}[k]
            t = s.arg(x['type'], d, used) + (f' := {s.arg(x["value"], d, used)}' if k == 'letE' else '')
            return f'{w} x{d} : {t}{sep} {s.term(x["body"], d + 1, used)}'
        if k == 'proj':
            used[s.N[x['typeName']]] = 1
            return f'proj {shown(s.N[x["typeName"]])} {x["idx"]} {s.arg(x["struct"], d, used)}'
        if k == 'natVal':
            used['Nat',] = 1
            return number(int(x))
        if k == 'strVal':
            used.update((tuple(n.split('.')), 1) for n in STR)
            return '"' + escaped(x, '"%') + '"'
        sys.exit(f'unknown term {k}')

    def arg(s, i, d, used):
        t = s.term(i, d, used)
        return f'({t})' if s.node(i)[0] in ('app', 'lam', 'forallE', 'letE', 'proj') else t

    def title(s, c):
        return shown(s.N[c['name']]) + ('.{' + ', '.join(shown(s.N[n]) for n in c['levelParams']) + '}' if c['levelParams'] else '')

    def group(s, c, used):
        ts, cs = ({x['name']: x for x in c[p]} for p in ('types', 'ctors'))
        rs = {s.N[r['name']]: r for r in c['recs']}
        lead = c['types'][0]
        order, bad = lead['all'], any(x['isUnsafe'] for x in c['types'] + c['ctors'] + c['recs'])
        first = shown(s.N[order[0]])
        if sorted(order) != sorted(ts) or sorted(n for t in ts.values() for n in t['ctors']) != sorted(cs):
            sys.exit(f'the group of {first} does not list its own members')
        names = [s.N[n] + ('rec',) for n in order]
        names += [s.N[order[0]] + (f'rec_{i + 1}',) for i in range(lead['numNested'])]
        same = [(x['all'], order) for x in c['types'] + c['recs']] + [(x['numNested'], lead['numNested']) for x in c['types']]
        same += [(x['numParams'], lead['numParams']) for x in c['types'] + c['ctors'] + c['recs']]
        same += [((cs[m]['cidx'], cs[m]['induct']), (i, n)) for n in order for i, m in enumerate(ts[n]['ctors'])]
        if any(a != b for a, b in same):
            sys.exit(f'the group of {first} contradicts itself')
        if rs.keys() - set(names):
            sys.exit(f'a recursor of {first} has another name')
        words = [f'no {shown(n)}' for n in names if n not in rs]
        words += [f'K {shown(n)}' for n in names if n in rs and rs[n]['k']]
        words += [f'no rules {shown(n)}' for n in names if n in rs and cs and not rs[n]['rules']]
        out = []
        for n in order:
            t = ts[n]
            tail = [f for f in sorted(t) if t[f] is True and f not in ('isUnsafe', 'isRec')] + words
            out.append(f'{"unsafe " * bad}inductive {s.title(t)} param {t["numParams"]} : {s.term(t["type"], 0, used)}'
                       + (f' with {", ".join(tail)}' if tail else ''))
            out += [f'  | {s.title(cs[m])} : {s.term(cs[m]["type"], 0, used)}' for m in t['ctors']]
            words = []
        return '\n'.join(out)

    def record(s, n):
        """The text of a record, and the names in it."""
        used = {}
        k, c = s.decl[n]
        if p := s.program(n):
            return f'def {s.title(c)} : {s.term(c["type"], 0, used)}\n  := (program of {digest(p[0])})', {**used, **p[1]}
        if k == 'inductive':
            return s.group(c, used), used
        safety = c.get('safety', 'unsafe' if c.get('isUnsafe') else 'safe')
        t = ('' if safety == 'safe' else safety + ' ') + f'{"theorem" if k == "thm" else k} {s.title(c)} : {s.term(c["type"], 0, used)}'
        if 'kind' in c:
            t += f' with {c["kind"]}'
        if k == 'def':
            t += f'\n  := {s.term(c["value"], 0, used)}'
        return t, used


class Same:
    """Compares records of the files f and g one by one; the pairs of records that they name are left in `todo`."""
    def __init__(s, f, g):
        s.f, s.g, s.todo, s.there, s.back = f, g, [], {}, {}

    def names(s, m, n):
        s.todo.append((m, n))
        if s.f.kind(m) == s.g.kind(n) == 'def':
            return True
        a, b = (x[x.index(0) + 1:] if x[:1] == ('_private',) and 0 in x else x for x in (m, n))
        return a == b and s.there.setdefault(m, n) == n and s.back.setdefault(n, m) == m

    def level(s, a, b, p, q):
        ((k, x),), ((l, y),) = s.f.L[a].items(), s.g.L[b].items()
        if k != l:
            return False
        if k == 'param':
            return p.index(x) == q.index(y)
        return k == 'zero' or (s.level(x, y, p, q) if k == 'succ' else s.levels(x, y, p, q))

    def levels(s, a, b, p, q):
        return len(a) == len(b) and all(s.level(c, d, p, q) for c, d in zip(a, b))

    def proves(s, h, i, omitted):
        """Whether the term i, under its binders, is a theorem with arguments, or `sorryAx.{0} P _` where that is allowed."""
        i, args = h.spine(i)
        while not args and h.node(i)[0] == 'lam':
            i, args = h.spine(h.node(i)[1]['body'])
        k, x = h.node(i)
        n = h.N[x['name']] if k == 'const' else ()
        return h.kind(n) == 'thm' or omitted and n == ('sorryAx',) and len(args) > 1 and h.L[x['us'][0]] == {'zero': 0}

    def term(s, i, j, p, q):
        todo, seen = [(i, j)], set()
        while todo:
            t = todo.pop()
            if t in seen:
                continue
            seen.add(t)
            (i, a), (j, b) = s.f.spine(t[0]), s.g.spine(t[1])
            (k, x), (l, y) = s.f.node(i), s.g.node(j)
            m, n = (h.N[z['name']] if o == 'const' else () for h, o, z in ((s.f, k, x), (s.g, l, y)))
            if s.proves(s.g, t[1], True) and (s.proves(s.f, t[0], False) or n == ('sorryAx',)):
                continue
            if k != l or len(a) != len(b):
                return False
            if k == 'sort':
                ok = s.level(x, y, p, q)
            elif k == 'const':
                ok = s.names(m, n) and s.levels(x['us'], y['us'], p, q)
            elif k == 'proj':
                ok = s.names(s.f.N[x['typeName']], s.g.N[y['typeName']]) and x['idx'] == y['idx']
            else:
                ok = isinstance(x, dict) or x == y
            if not ok:
                return False
            todo += zip(a, b)
            if isinstance(x, dict):
                todo += [(x[c], y[c]) for c in ('type', 'value', 'body', 'struct') if c in x]
        return True

    def value(s, k, key, x, y, p=(), q=()):
        """Compares the member `key` of two records of kind k."""
        if key == 'hints' or k in ('def', 'thm') and key in ('name', 'all') or k == 'thm' and key == 'value':
            return True
        if isinstance(x, dict):
            p, q = x.get('levelParams', p), y.get('levelParams', q)
            return x.keys() == y.keys() and all(s.value(k, a, x[a], y[a], p, q) for a in x)
        if key == 'levelParams':
            return len(x) == len(y)
        if isinstance(x, list):
            return len(x) == len(y) and all(s.value(k, key, a, b, p, q) for a, b in zip(x, y))
        if key in ('name', 'induct', 'ctor', 'all', 'ctors'):
            return s.names(s.f.N[x], s.g.N[y])
        return s.term(x, y, p, q) if key in ('type', 'value', 'rhs') else x == y

    def record(s, m, n):
        s.todo = []
        if (a := s.f.program(m)) and s.g.program(n):
            s.todo = [(x, x) for x in a[1]]
            return s.names(m, n)
        return m != ('sorryAx',) and s.f.kind(m) == s.g.kind(n) and s.value(s.f.kind(m), '', s.f.decl[m][1], s.g.decl[n][1])


def main(proof, known, *names):
    f = File(proof)
    g = File(known) if known != '-' else None
    names = [tuple(a.split('.')) for a in names]
    axioms = [n for n in f.decl if f.kind(n) == 'axiom']
    same = Same(f, g)
    todo, seen, records, new, opaque, programs = [(n, n) for n in (names + axioms)[::-1]], set(), set(), {}, [], {}
    while todo:
        m, n = todo.pop()
        if m not in f.decl:
            sys.exit(f'{proof} has no {shown(m)}')
        k, c = f.decl[m]
        if (id(c), n) in seen or k == 'thm' and m not in names:
            continue
        seen.add((id(c), n))
        if k == 'opaque' and id(c) not in records:
            opaque.append(m)
        records.add(id(c))
        if p := f.program(m):
            programs[m] = digest(p[0])
        if g and same.record(m, n):
            todo += same.todo[::-1]
        elif id(c) not in new:
            new[id(c)], used = f.record(m)
            todo += [(u, u) for u in reversed(used)]
    print(', '.join(f'{"theorem" if f.kind(n) == "thm" else f.kind(n)} {shown(n)}' for n in names))
    for n, text in programs.items():
        print(f'program: {shown(n)}, {text}')
    print(f'axioms of the file: {", ".join(map(shown, axioms)) or "none"}')
    print(f'opaque, only the type is known in the proof: {", ".join(map(shown, opaque)) or "none"}')
    print(f'{len(records)} records, {len(records) - len(new)} of them the same in {known}, {len(new)} printed: '
          f'{sum(r.count(chr(10)) + 1 for r in new.values())} lines, {sum(map(len, new.values()))} characters')
    for text in new.values():
        print('\n' + text)
    return bool(new)


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf8', newline='\n')
    sys.setrecursionlimit(100000)
    sys.set_int_max_str_digits(0)
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    sys.exit(main(*sys.argv[1:]))
