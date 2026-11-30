"""Canonical compact encoding, profile catalogues and exports for the AN3 certificate."""
import json
from collections import defaultdict, Counter
from pathlib import Path
import policy_search as search
from policy_search import sieve, arithmetic_search

HERE = Path(__file__).resolve().parent
NAME = 'Sub5535TypeI2Centered1Plus1'
LEAN = HERE.parents[1] / 'lean' / NAME / NAME
UNIT = 10**12
WIDTH = 32768
THRESHOLD = 2500000
class Gather(sieve.Arcs):
    def __init__(self,s,z,mesh):
        self.points=defaultdict(set); self.freq=Counter();self.mesh=mesh
        super().__init__(s,z)
        self.points.clear();self.freq.clear()
        self.use_continuous=self.average=True
    def note(self,kind,row):
        self.points[kind].add(tuple(row));self.freq[kind]+=1
    def basic_narrow(self,m,n,l,used=None):
        if self.legacy(m,n,l):return True
        row=self.level3(m,n)
        if row is None:return False
        self.note('scalar',tuple(sorted([m[0]//60,n[0]//60,max(0,60000-m[1]-n[1])//60])))
        return True
    def multi(self,xs,used=None):
        if not super().multi(xs):return False
        self.note('oldMulti',sorted(max(0,x)//240 for x in [a for a,b in xs]+[60000-sum(b for a,b in xs)]))
        return True
    def hybrid(self,xs,tag):
        lo,hi=arithmetic_search.combine(xs); full=len(lo)-1
        if not tag:
            assert len(xs) in (3,4)
            self.note('hybridMulti',sorted(x//self.mesh for x in [a for a,b in xs]+[max(0,60000-sum(b for a,b in xs))]))
        else:
            i,j=divmod(tag,64)
            assert 0<i<full and 0<j<full and i&j==0 and i+j<full
            self.note('hybridThree',sorted(max(0,lo[m])//self.mesh for m in (i,j,full-i-j)))
        return True
    def witness(self,xs,top,code,used=None):
        if 10000<=code<16384:return self.hybrid(xs,code-10000)
        return super().witness(xs,top,code,used)
    def five(self,xs,code,used=None):
        if 175000<=code<262144:return self.hybrid(xs,code-175000)
        return super().five(xs,code,used)

def strip_extra(tree):
    if tree[0] == 'f':
        return ['f', *(strip_extra(child) for child in tree[1:])]
    return tree[1] if tree[0]=='x' else tree

def sortkeys(rows, exact):
    if exact:
        return sorted(rows)
    upper = {}
    for row in rows:
        prev = upper.get(row[:-1])
        upper[row[:-1]] = row[-1] if prev is None else min(prev,row[-1])
    return sorted((*key,last) for key,last in upper.items())

def fold_key(row):
    key=1
    for value in row:
        assert 0<=value<1024
        key=key*1024+value
    return key

def pack(data,bits,n):
    assert all(0<=value<1<<bits for value in data)
    return [sum(v<<(bits*j) for j,v in enumerate(data[i:i+n])) for i in range(0,len(data),n)]

def collect(tree,s,z,mesh):
    arc=Gather(s,z,mesh)
    assert arc.gamma_bounds()==(arc.gamma_start,arc.gamma)
    total,stats,_=sieve.replay(arc,tree,THRESHOLD)
    keys={k:sortkeys(v,k=='oldMulti') for k,v in arc.points.items()}
    return arc,total,stats,keys

def encode(node):
    kind=node[0]
    if kind=='o': return [0]
    if kind=='p': return [1]
    if kind=='d': return [2,node[1]]
    def steps(xs):return [len(xs),*(x for row in xs for x in row)]
    if kind=='s':return [3,*steps(node[1])]
    if kind=='e':return [4,node[2],*steps(node[1]),*steps(node[3])]
    assert kind=='f'
    return [5,*(v for child in node[1:] for v in encode(child))]

def chunks(arc,tree):
    result=[]
    def tiles(node,a,b,w,path):
        if node[0]=='f' and len(encode(node))>800:
            h=w//2
            for i,child in enumerate(node[1:]):
                tiles(child,a+(i//2)*h,b+(i%2)*h,h,4*path+i)
            return
        def price(n,x,y,width):
            if n[0]!='f':return sieve.local_cost(arc,n,x,y,width,refine_above=THRESHOLD)
            h=width//2
            return sum(price(c,x+(i//2)*h,y+(i%2)*h,h) for i,c in enumerate(n[1:]))
        tokens=encode(node)
        charge=price(node,a,b,w)
        result.append(dict(path=path,a=a,b=b,width=w,charge=charge,
                           tokens=len(tokens),words=[hex(v) for v in pack(tokens,20,32)]))
    tiles(tree,arc.z,arc.z,WIDTH,1)
    return result

def literals(words):
    return '#['+','.join(hex(w) if isinstance(w,int) else w for w in words)+']'

def grid_inputs(keys):
    lines=['import Sub5535TypeI2Centered1Plus1.CatalogCore','','namespace AN3Data']
    for k,rows in sorted(keys.items()):
        raw=sorted(fold_key(z) if k=='oldMulti' else (fold_key(z[:-1])<<11)+z[-1] for z in rows)
        lines.append(f'def {k}Table : Table := ⟨{len(raw)}, {literals(pack(raw,64,32))}⟩')
    lines.extend(['','def scalar (a b c : Nat) := scalarTable.threshold (knots3 (a/60) (b/60) (c/60))',
        'def hybridThree (a b c : Nat) := hybridThreeTable.threshold (knots3 (a/mesh) (b/mesh) (c/mesh))',
        'def oldMulti (xs : List Nat) := oldMultiTable.exact (key xs)',
        'def hybridMulti (xs : List Nat) := hybridMultiTable.threshold xs','end AN3Data',''])
    return '\n'.join(lines)

def tile_inputs(tiles):
    lines=['import Sub5535TypeI2Centered1Plus1.Decode','','namespace AN3Sieve.Grid']
    for i,tile in enumerate(tiles):
        nums=[tile[k] for k in ('path','a','b','width','charge','tokens')]
        lines.append(f'def tile{i} : Tile := ⟨'+', '.join(map(str,nums))+', '+literals(tile['words'])+'⟩')
    groups=[]
    for start in range(0,len(tiles),32):
        name=f'block{len(groups)}'
        groups.append(name)
        lines.append('def '+name+' : List Tile := ['+','.join(f'tile{i}' for i in range(start,min(start+32,len(tiles))))+']')
    lines+=['def blocks : List (List Tile) := ['+','.join(groups)+']','end AN3Sieve.Grid','']
    return '\n'.join(lines)
