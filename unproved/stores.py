"""stores.py IN.s OUT.s: the 32-bit address prefix on every store outside the stack frame, a look at the stack in every recursive function; counts. Ends with 1 at a store that the prefix would send elsewhere."""
import re, sys, collections
sys.argv, a = ['x'], sys.argv
R64 = ['rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rbp', 'rsp'] + ['r%d' % i for i in range(8, 16)]
W = {}
for r in R64: W[r] = (r, 8)
for r in ['ax', 'bx', 'cx', 'dx', 'si', 'di', 'bp', 'sp']:
    W['e'+r] = ('r'+r, 4); W[r] = ('r'+r, 2); W[r+'l'] = ('r'+r, 1)
for r in 'abcd': W[r+'l'] = ('r'+r+'x', 1); W[r+'h'] = ('r'+r+'x', 1)
for i in range(8, 16):
    W['r%dd' % i] = ('r%d' % i, 4); W['r%dw' % i] = ('r%d' % i, 2); W['r%db' % i] = ('r%d' % i, 1)
MEM = re.compile(r'^(-?\d+|[.\w$+-]+)?\((%\w+)?(?:,(%\w+)(?:,(\d))?)?\)$')
SUF = {'b': 1, 'w': 2, 'l': 4, 'q': 8}
VMOV = ('movups', 'movaps', 'movdqu', 'movdqa', 'movupd', 'movapd')
def split(o):
    out = []; d = 0; c = ''
    for ch in o:
        if ch == '(': d += 1
        elif ch == ')': d -= 1
        if ch == ',' and d == 0: out.append(c.strip()); c = ''
        else: c += ch
    if c.strip(): out.append(c.strip())
    return out
def opnd(x):
    if x[0] == '*': return ('l', x)
    if x[0] == '$':
        try: return ('i', int(x[1:], 0))
        except ValueError: return ('sym', x)
    if x[0] == '%':
        n = x[1:]
        return ('r',) + W[n] if n in W else ('x', n)
    m = MEM.match(x)
    if m:
        b, i = m[2] and m[2][1:], m[3] and m[3][1:]
        try: return ('m', int(m[1]) if m[1] else 0, b, i, int(m[4] or 1), None)
        except ValueError: return ('m', None, b, i, int(m[4] or 1), m[1])
    if re.match(r'^-?\d+$', x): return ('m', int(x), None, None, 1, None)
    return ('l', x)
def store_ops(op, o):
    if not o or o[-1][0] != 'm' or op.startswith(('cmp', 'test', 'j', 'call', 'push', 'lea', 'bt', 'prefetch', 'nop')) or op in ('mulq', 'divq'): return None
    if op in VMOV: return o[-1], 16
    if op.startswith('set'): return o[-1], 1
    return o[-1], SUF.get(op[-1], 16)
st=collections.Counter(); out=[]; bad=[]
NR={'lc_abort','over','bad'}; fn={}; cur=None
for l in open(a[1]).read().split('\n'):
    t=l.split('#',1)[0].strip(); m=re.match(r'^([A-Za-z_]\w*):$',t)
    if m: cur=fn.setdefault(m[1],[False,False])
    elif cur and (t in('retq','ret') or re.match(r'^jmpq?\s+[A-Za-z_*]',t)): cur[0]=True
    elif cur and t and t[0]!='.' and not t.endswith(':'): cur[1]=True
NR|={f for f,(r,b) in fn.items() if b and not r}
print('no return functions',len(NR))
def bits(src):
    for l in src.split('\n'):
        m=re.match(r'^\s*bt([scr])q\s+\$(\d+), (%r\w+)\s*(#.*)?$',l)
        if not m: yield l; continue
        st['bit set, flipped or cleared']+=1
        yield from ('\trolq $%d, %s'%(64-int(m[2]),m[3]),'\t%sq $%s, %s'%({'s':'or','c':'xor','r':'and'}[m[1]],-2 if m[1]=='r' else 1,m[3]),'\trolq $%s, %s'%(m[2],m[3]))
NOT={'o':'no','b':'ae','e':'ne','be':'a','s':'ns','l':'ge','le':'g'}; NOT.update({v:k for k,v in NOT.items()})
def moves(ls):
    for l in ls:
        m=re.match(r'^\s*cmov(\w+?)([lq])\s+([^%\s][^,]*|[^,]*\(.*\)), (%\w+)\s*(#.*)?$',l)
        if not m:
            if re.match(r'^\s*cmov.*\(',l): raise SystemExit('cmov from memory: '+l)
            yield l; continue
        c,q,mem,r=m.groups()[:4]
        if not re.match(r'^-?\d*\(%rsp\)$',mem): raise SystemExit('cmov from memory outside the frame: '+l)
        st['cmov from memory']+=1; n=st['cmov from memory']
        if q=='l': yield '\tmovl %s, %s'%(r,r)
        yield from ('\tj%s .Lcm%d'%(NOT[c],n),'\tmov%s %s, %s'%(q,mem,r),'.Lcm%d:'%n)
for no,l in enumerate(moves(bits(open(a[1]).read())),1):
    t=l.split('#',1)[0].strip()
    if t and not t.endswith(':') and t[0]!='.' and '"' not in t:
        p=t.split(None,1); o=[opnd(x) for x in split(p[1])] if len(p)>1 else []; op=p[0]
        if op.startswith('bt') and o[-1][0]=='m': bad.append((no,'no such instruction in the processor model',t))
        if any(x[0]=='m' and x[2]=='rsp' and op.startswith('lea') and o[-1][1]!='rsp' for x in o): bad.append((no,'address of a local',t))
        if op.startswith('lea') and o[-1][1]=='rsp': st['lea rsp']+=1
        if op.startswith('mov') and o[0][:2]==('r','rsp') and o[-1][:2]!=('r','rsp'): bad.append((no,'copy of rsp',t))
        if op.startswith(('lzcnt','bsr','bsf','bswap','shld','shrd','mulx','andn','bzhi','ror','rcl','rcr','sarx','shlx','shrx','div','idiv')): bad.append((no,'no such instruction in the processor model',t))
        m=None if op.startswith(('div','idiv','mul')) else store_ops(op,o)
        if o and o[-1][0]=='l' and re.match(r'^[A-Za-z_]\w*([+-]\d+)?$',t.rsplit(None,1)[-1].split(',')[-1]) and not op.startswith(('j','call','cmp','test','lea')) and op[:2]!='bt': m=(('m',0,None,None,1,None),0)
        if m and m[0][2]=='rsp' and m[0][3] is not None: bad.append((no,'store beside rsp with an index',t))
        if m:
            if m[0][2]=='rsp' and m[0][3] is None: st['stack store']+=1
            else: st['prefixed store']+=1; l='\taddr32\n'+l if False else '\taddr32 '+l.strip()
        elif op.startswith(('inc','dec','neg','not')) and o[0][0]!='r': st['?'+t]+=1
    out.append(l)
    if t.split()[:1]==['callq'] and t.split()[1] in NR: st['no return']+=1; out.append('.Lnr%d:\n\tjmp .Lnr%d'%(st['no return'],st['no return']))
# With the prefix a store through the stack pointer would go to the low half of the address.
if bad:
    for no,why,t in bad: print('%s, line %d after the rewriting of bits: %s: %s'%(a[1],no,why,t),file=sys.stderr)
    sys.exit(1)
calls={f:set() for f in fn}; cur=None
for l in '\n'.join(out).split('\n'):
    t=l.split('#',1)[0].strip(); m=re.match(r'^([A-Za-z_]\w*):$',t); g=re.match(r'^(?:call|j[a-z]+?)q?\s+([A-Za-z_]\w*)$',t)
    if m: cur=m[1]
    elif g and cur and g[1] in fn: calls[cur].add(g[1])
def reach(f):
    seen=set(); work=list(calls[f])
    while work:
        g=work.pop()
        if g not in seen: seen.add(g); work+=calls[g]
    return seen
deep={f+':' for f in fn if f in reach(f)}; st['recursive']=len(deep)
spare=int(re.search(r'#define SPARE (\d+)',open('place.h').read())[1])
out=[l+'\n\tcmpl $%d, %%esp\n\tjb W_quit'%spare if l.split('#',1)[0].strip() in deep else l for l in out]
open(a[2],'w').write('\n'.join(out)); print(a[1],dict(st))
