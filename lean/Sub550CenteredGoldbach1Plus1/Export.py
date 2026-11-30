"""Encode profile proofs and split independently replayable Lean modules."""
import ctypes
import numpy as np
import json
import os
import re
from pathlib import Path
import subprocess
from functools import lru_cache
from collections import defaultdict
from itertools import islice

from sub550_centered_lab import PKG,SCRATCH,I32,D,THRESHOLD,decode,auditor,sv,slabs,children,price,pricing

NAME=PKG.name
SRC=PKG/NAME
AN=PKG.parent/'Sub5535TypeI2Centered1Plus1'/'Sub5535TypeI2Centered1Plus1'


def kernel_declarations(rel,body):
    """Keep certificate bodies transparent to the kernel and omit executable copies."""
    if rel.endswith('/Parameters'):
        return body
    return re.sub(r'(?m)^((?:private |protected )?)def ',r'\1noncomputable def ',body)


def write(rel,body):
    body=kernel_declarations(rel,body)
    f=SRC/(rel+'.lean')
    f.parent.mkdir(parents=True,exist_ok=True)
    if not f.exists() or f.read_text()!=body:
        f.write_text(body)


def witnesses():
    SCRATCH.mkdir(exist_ok=True)
    lib=SCRATCH/'libwitness.so'
    if not lib.exists() or lib.stat().st_mtime<(PKG/'Witness.cpp').stat().st_mtime:
        temporary=lib.with_suffix(f'.{os.getpid()}.tmp')
        subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(PKG/'Witness.cpp'),'-o',str(temporary)],check=True)
        temporary.replace(lib)
    return ctypes.CDLL(str(lib))


def natlist(xs):
    return '['+','.join(map(str,xs))+']'


def imports(files):
    return ''.join(f'import {NAME}.{f}\n' for f in files)


def compact_proof(words):
    it=iter(words)
    def rec():
        op=next(it)
        if op in (1,2):
            x=rec();y=rec()
            return '(.%s %s %s)' % ('heights' if op==1 else 'levels',x,y)
        if op==3:return '.vac'
        assert op==4
        d,n=next(it),next(it)
        tags=list(islice(it,n))
        assert len(tags)==n and 1<=n<=8
        w=sum(tag<<(16*i) for i,tag in enumerate(tags))
        return f'(.cell {d} {hex(w)})'
    ans=rec()
    assert next(it,None) is None
    return ans


def compile_index(kind,keys,row,namespace,lib):
    far=kind.startswith('h')
    lib.witness_init(row['s'],int(far),int(row['cgl']),row['hs'] if far else 120,row['rs'] if far else 120)
    unit={'ns':60,'nm':240,'hs':row['mesh'],'hm':row['mesh']}[kind]
    par='far' if far else 'near'
    prefix=namespace+kind.upper()
    @lru_cache(None)
    def prove(coord):
        size=lib.witness(len(coord),(I32*len(coord))(*coord))
        if size<0:return None
        buf=(I32*size)()
        lib.witness_copy(buf)
        return compact_proof(buf)
    entries=[]
    counter=0
    fronts={}
    origins={}
    @lru_cache(None)
    def leaf_def(coords):
        arity=len(coords)
        if arity not in fronts:
            fronts[arity]=np.empty((65536,arity),dtype=np.int32)
            origins[arity]=[]
        front,ids=fronts[arity],origins[arity]
        if ids:
            dominated=np.nonzero(np.all(front[:len(ids)]<=coords,axis=1))[0]
            if len(dominated):return f'(.leaf {kind}E{ids[int(dominated[0])]})'
        return new_leaf(coords,front,ids)
    def new_leaf(coords,front,ids):
        nonlocal counter
        proof=prove(coords)
        if proof is None:return None
        # Enlarge a certified orthant. Every coordinate comparison is repeated in Lean.
        for stride in (960,240,60):
            for axis in reversed(range(len(coords))):
                candidate=list(coords)
                candidate[axis]=max(0,candidate[axis]-stride)
                candidate=tuple(candidate)
                if candidate==coords:continue
                lower=prove(candidate)
                if lower is not None:coords,proof=candidate,lower
        i=counter;counter+=1
        front[len(ids)]=coords
        ids.append(i)
        entries.append(f'def {kind}E{i} : Entry {par} := ⟨{natlist(coords)}, {proof}, rfl⟩\n')
        return f'(.leaf {kind}E{i})'
    def pack(points):
        coords=tuple(map(min,zip(*points)))
        hit=leaf_def(coords)
        if hit is not None:return hit
        if len(points)==1:raise ValueError(f'No exact endpoint proof for {kind} {coords}')
        peak=list(map(max,zip(*points)))
        # Cut on the widest varying coordinate. Rows meeting the pivot stay on the right.
        # The last component was minimized at fixed prefix. Every larger
        # value of that component must follow its representative's path.
        i=max(range(len(coords)-1),key=lambda i:peak[i]-coords[i])
        seq=sorted(points,key=lambda p:p[i])
        pivot=seq[len(seq)//2][i]
        if pivot==coords[i]:pivot=next(p[i] for p in seq if p[i]>pivot)
        low=[p for p in seq if p[i]<pivot];high=seq[len(low):]
        return f'(.split {i} {pivot} {pack(low)} {pack(high)})'
    by_size={}
    for n in sorted(set(map(len,keys))):
        values=sorted(set(tuple(x*unit for x in k) for k in keys if len(k)==n))
        # With the first n-1 coordinates fixed, the smallest final knot suffices.
        minimal={}
        for v in values:minimal.setdefault(v[:-1],v)
        by_size[n]=pack(list(minimal.values()))
    print(namespace,kind,'used',len(keys),'closed profiles',counter,flush=True)
    header=f'namespace AO2.{namespace}\nopen AO2.Profile\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    names=[]
    for i in range(0,len(entries),18):
        mod=f'{namespace}.Rows.{kind.upper()}{i//18:04d}'
        names.append(mod)
        write(mod.replace('.','/'),imports([namespace+'.Parameters'])+header+'\n'.join(entries[i:i+18])+f'end AO2.{namespace}\n')
    main=f'{namespace}.{kind.upper()}'
    head=imports(names or [namespace+'.Parameters'])+imports(['Dispatch'])+header
    write(main.replace('.','/'),dispatch(kind,par,namespace,by_size,head))
    return main


def dispatch(kind,par,ns,trees,head):
    """Named, short decision functions keep kernel reduction on the selected branch."""
    parts=[head]
    for n,tree in trees.items():
        args=[f'_x{j}' for j in range(n)]
        binder='('+' '.join(args)+' : Nat)'
        call=' '+' '.join(args)
        tokens=iter(re.findall(r'\.split ([0-9]+) ([0-9]+)|\.leaf (\w+)',tree))
        index=0
        def statement(depth):
            nonlocal index
            axis,pivot,leaf=next(tokens)
            if leaf:return leaf
            lo=statement(depth+1);hi=statement(depth+1)
            branch=f'(if _x{axis}<{pivot} then {lo} else {hi})'
            if depth%3:return branch
            name=f'{kind}Pick{n}b{index}';index+=1
            parts.append(f'def {name} {binder} : Entry {par} := {branch}\n')
            return name+call
        root=statement(0)
        assert next(tokens,None) is None
        parts.append(f'def {kind}Pick{n} {binder} : Entry {par} := {root}\n')
    parts.append(f'def {kind}Entry (xs : List Nat) : Option (Entry {par}) := match xs with\n')
    for n in trees:
        args=[f'_x{i}' for i in range(n)]
        parts.append(f'  | [{",".join(args)}] => some ({kind}Pick{n} {" ".join(args)})\n')
    parts.append('  | _ => none\n')
    parts.append(f'def {kind}OK (xs : List Nat) : Bool := ({kind}Entry xs).any (matchesEntry xs)\n')
    parts.append(f'theorem {kind}OK_sound (xs : List Nat) (ok : {kind}OK xs=true) :\n')
    parts.append(f'    ∃ e : Entry {par}, matchesEntry xs e=true ∧ check {par} e.lengths e.proof=true := by\n')
    parts.append(f'  unfold {kind}OK at ok\n  cases eq : {kind}Entry xs with\n')
    parts.append('  | none => simp [eq] at ok\n  | some e => exact ⟨e,by simpa [eq] using ok,e.checked⟩\n')
    parts.append(f'end AO2.{ns}\n')
    return ''.join(parts)


def params(row,ns):
    text=imports(['Profile'])+f'namespace AO2.{ns}\nopen AO2.Profile\n'
    for key,val in [('scale',60000),('window',row['s']),('z',row['z']),('gammaStart',row['gamma'][0]),('gammaEnd',row['gamma'][1]),('recoveryThreshold',THRESHOLD)]:
        text+=f'def {key} : Nat := {val}\n'
    cg=str(row['cgl']).lower()
    text+=f'def near : Params := ⟨{60000-row["s"]+2},false,{cg},120,120⟩\n'
    text+=f'def far : Params := ⟨{60000-row["s"]+8},true,{cg},{row["hs"]},{row["rs"]}⟩\n'
    write(ns+'/Parameters',text+f'end AO2.{ns}\n')


def gen_profiles(row,ns,keys):
    lib=witnesses()
    files=[compile_index(k,keys[k],row,ns,lib) for k in ('ns','nm','hs','hm')]
    write(ns+'/Catalog',imports(files))

def kernel_grid(row,ns):
    s=(AN/'Grid.lean').read_text()
    s=s[s.index('def unit'):]
    s=s[:s.index('end Grid\nend AN3Sieve')]
    s=s.replace('AN3Data.scalar m.lo n.lo (scale-(m.hi+n.hi))','nsOK (sortKnots [m.lo/60*60, n.lo/60*60, (scale-(m.hi+n.hi))/60*60])')
    a=s.index('def insertKnot');b=s.index('def multiLevels')
    sorting=s[a:b]
    s=s[:a]+s[b:]
    s=s.replace('def basicNarrow',sorting+'def basicNarrow',1)
    s=s.replace('AN3Data.oldMulti (sortKnots knots)','nmOK (sortKnots (knots.map (·*240)))')
    s=s.replace('(payload : Nat) : Bool :=\n  let full', '(payload : Nat) : Bool :=\n  let full') # retain AN3 micro/steer arities
    s=s.replace('def hybrid (coords : List Box) (payload : Nat)', 'def hybrid (coords : List Box) (payload : Nat) (radix : Nat := 64)')
    mesh=row['mesh']
    s=s.replace('AN3Data.hybridMulti (sortKnots (lengths.map fun m => m / AN3Data.mesh))',
                f'hmOK (sortKnots (lengths.map fun m => m / {mesh} * {mesh}))')
    s=s.replace('let i := payload/64','let i := payload/radix').replace('let j := payload%64','let j := payload%radix')
    s=s.replace('AN3Data.hybridThree (groupBox coords i).lo (groupBox coords j).lo\n        (groupBox coords (full-i-j)).lo',
                f'hsOK (sortKnots ([(groupBox coords i).lo,(groupBox coords j).lo,(groupBox coords (full-i-j)).lo].map fun m => m/{mesh}*{mesh}))')
    s=s.replace('guard (ordinary xs (2^(xs.length+1)) h.code && rest.all (separated h))', '''guard ((if 8388608≤h.code then hybrid xs (h.code-8388608) 128
      else ordinary xs (2^(xs.length+1)) h.code) && rest.all (separated h))''')
    if row.get('tail') in ('classical','three'):
        a=s.index('def fineTail ');b=s.index('def tailLoss ',a)
        short="""def fineTail (area a b c ch l h : Nat) : Nat :=
  let v := min h ((ch-l+1)/2)
  if v≤z then 0 else
    let coarse := if 4*h≤c then ceilDiv (area*(h-l)*(l*h-z*z)*4) (2*a*b*z*z*l*h*7)
      else ceilDiv (area*(h-l)*(l*h-z*z)) (2*a*b*z*z*l*h)
"""
        if row['tail']=='classical':short+='    coarse\n\n'
        else:short+="""
    let om := Buchstab.cap (c-(h+v)) v (ch-(l+z)) z 1
    min coarse (min (ceilDiv (area*(h-l)*(h+l-2*z)*om) (2*a*b*l*l*z*1000000))
      (ceilDiv (area*(h-l)*(v-z)*om) (a*b*l*v*z*1000000)))

"""
        s=s[:a]+short+s[b:]
    s=s.replace('| recover (steps : List (Nat × Nat))','| recover (steps : List (Nat × Nat)) (fine : Bool)')
    s=s.replace('(boxes : List DeepBox)\n','(boxes : List DeepBox) (fine : Bool)\n')
    s=s.replace('def recoveryQuadrature (fromPrice a b w : Nat) (steps : Steps) : Nat :=','def recoveryQuadrature (fine : Bool) (a b w : Nat) (steps : Steps) : Nat :=')
    s=s.replace('if fromPrice≤original && 1<w && w%2==0 then\n    min original (quadLayers (.recovered b (bisectSlabs b steps)) a b w 1)',
                'if fine && 1<w && w%2==0 then\n    quadLayers (.recovered b (bisectSlabs b steps)) a b w 1')
    s=s.replace('def recoverPrice (a b w : Nat) (ss : Option Steps)','def recoverPrice (a b w : Nat) (ss : Option Steps) (fine : Bool := false)')
    s=s.replace('return recoveryQuadrature recoveryThreshold a b w steps','return recoveryQuadrature fine a b w steps')
    s=s.replace('| .expand initial steps tail boxes => do','| .expand initial steps tail boxes fine => do')
    s=s.replace('if 64≤w && recoveryThreshold≤original then\n      min original (quadLayers (.expanded (bisectSlabs z tail)) a b w 1)',
                'if fine && 1<w && w%2==0 then\n      quadLayers (.expanded (bisectSlabs z tail)) a b w 1')
    s=s.replace('| .recover steps => recoverPrice a b w (some steps)','| .recover steps fine => recoverPrice a b w (some steps) fine')
    s=s.replace('| .boost ss boxes => do','| .boost ss boxes fine => do').replace('(← recoverPrice a b w ss) -','(← recoverPrice a b w ss fine) -')
    s=s.replace('| recover (steps : List (Nat × Nat)) (fine : Bool)','| recover (steps : List (Nat × Nat)) (fine : Bool) (mask : Nat)')
    s=s.replace('| boost (steps : Option (List (Nat × Nat))) (boxes : List DeepBox) (fine : Bool)',
                '| boost (steps : Option (List (Nat × Nat))) (boxes : List DeepBox) (fine : Bool) (mask : Nat)')
    s=s.replace('| recovered (origin : Nat) (slabs : Steps)','| recovered (origin : Nat) (slabs : Steps) (useRaw : Bool)')
    s=s.replace('| .recovered origin ss =>','| .recovered origin ss useRaw =>')
    s=s.replace('min (prime+avg v.1) (raw-v.2)','if useRaw then raw-v.2 else prime+avg v.1')
    a=s.index('def recoveryQuadrature');b=s.index('def recoverPrice',a)
    s=s[:a]+"""def recoveryQuadrature (fine : Bool) (a b w : Nat) (steps : Steps) (mask : Nat) : Nat :=
  let paid := fun (ss : Steps) (x y width index : Nat) =>
    rect (.recovered b ss (mask/2^index%2==1)) x y width
  if fine && 1<w && w%2==0 then
    let h := w/2
    let ss := bisectSlabs b steps
    paid ss a b h 0 + paid ss a (b+h) h 1 + paid ss (a+h) b h 2 + paid ss (a+h) (b+h) h 3
  else paid steps a b w 0

"""+s[b:]
    s=s.replace('(fine : Bool := false) : Option Nat','(fine : Bool := false) (mask : Nat := 0) : Option Nat')
    s=s.replace('return recoveryQuadrature fine a b w steps','return recoveryQuadrature fine a b w steps mask')
    s=s.replace('| .recover steps fine => recoverPrice a b w (some steps) fine',
                '| .recover steps fine mask => recoverPrice a b w (some steps) fine mask')
    s=s.replace('| .boost ss boxes fine => do','| .boost ss boxes fine mask => do').replace('(← recoverPrice a b w ss fine) -','(← recoverPrice a b w ss fine mask) -')
    if row.get('tail','full')=='full':
        s=diagnostic_grid(s)
    s+= '''
def firstLength (r : Nat) := (2*tau-(r+60))/2
def gammaCheck (r : Nat) : Bool :=
  let start := firstLength r
  let count := ((scale-r)/2-start)/60+1
  (List.range count).all fun i =>
    let m := start+60*i
    basicNarrow ⟨m,m+60⟩ ⟨scale-(m+r+120),scale-(m+r)⟩ ⟨r,r+60⟩

theorem strip_checked : (List.range ((gammaEnd-gammaStart)/60)).all
    (fun i => gammaCheck (gammaStart+60*i))=true := rfl

theorem strict_parameters : small gammaStart=true ∧ z+scale<2*window ∧
    gammaStart<gammaEnd ∧ (gammaEnd-gammaStart)%60=0 ∧ 21*scale<40*window := by decide
'''
    write(ns+'/Grid',imports(['Envelope',ns+'.Catalog'])+f'namespace AO2.{ns}\nopen AO2Sieve\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+s+f'end AO2.{ns}\n')


def diagnostic_grid(s):
    """Recompute the selected valid expanded-slab bound, including the six-piece bound."""
    a=s.index('def fineTail ');b=s.index('/-- Upper trapezoid',a)
    s=s[:a]+"""def fineTail (rule area a b c ch l h : Nat) : Nat :=
  let v := min h ((ch-l+1)/2)
  if v≤z then 0 else
    let om := Buchstab.cap (c-(h+v)) v (ch-(l+z)) z 1
    match rule%4 with
    | 0 => if 4*h≤c then ceilDiv (area*(h-l)*(l*h-z*z)*4) (2*a*b*z*z*l*h*7)
           else ceilDiv (area*(h-l)*(l*h-z*z)) (2*a*b*z*z*l*h)
    | 1 => ceilDiv (area*(h-l)*(h+l-2*z)*om) (2*a*b*l*l*z*1000000)
    | 2 => ceilDiv (area*(h-l)*(v-z)*om) (a*b*l*v*z*1000000)
    | _ => ((List.range 6).map (splitTail area a b c ch l h v)).sum

def tailLoss (area a b w c ch : Nat) : Nat → Steps → Nat → Nat
  | _, [], _ => 0
  | pos, (next,tag)::rest, rules =>
    let stop := min next (min (b+w) (ch-2*z))
    if tag==0 && pos<stop then
      fineTail (rules%4) area a b c ch pos stop + tailLoss area a b w c ch next rest (rules/4)
    else tailLoss area a b w c ch next rest rules

"""+s[b:]
    s=s.replace('| expand (initial : Nat) (steps tail : List (Nat × Nat)) (boxes : List DeepBox) (fine : Bool)',
                '| expand (initial : Nat) (steps tail : List (Nat × Nat)) (boxes : List DeepBox) (fine : Bool) (rules : List Nat)')
    s=s.replace('| expanded (slabs : Steps)','| expanded (slabs : Steps) (rules : Nat)')
    s=s.replace('| .expanded ss => avg (tailLoss area a b w c ch z ss)',
                '| .expanded ss rules => avg (tailLoss area a b w c ch z ss rules)')
    s=s.replace('def recoveryQuadrature (fine',"""def expansionQuadrature (fine : Bool) (a b w : Nat) (tail : Steps) (rules : List Nat) : Nat :=
  let paid := fun (ss : Steps) (x y width i : Nat) => rect (.expanded ss (rules[i]?.getD 0)) x y width
  if fine && 1<w && w%2==0 then
    let h := w/2
    let ss := bisectSlabs z tail
    paid ss a b h 0 + paid ss a (b+h) h 1 + paid ss (a+h) b h 2 + paid ss (a+h) (b+h) h 3
  else paid tail a b w 0

def recoveryQuadrature (fine""")
    s=s.replace('| .expand initial steps tail boxes fine => do','| .expand initial steps tail boxes fine rules => do')
    a=s.index('    let original := rect (.expanded tail) a b w')
    b=s.index('    if boxes.isEmpty',a)
    return s[:a]+'    let base := expansionQuadrature fine a b w tail rules\n'+s[b:]


def expansion_rules(steps,a,b,w,z,refine):
    def packed(slabs,x,y,width):
        if sv.outside(x,y,width):return 0
        ch=D-x-y;c=ch-2*width;area=sv.UNIT*width*width*D
        pos=z;rules=[]
        for stop,tag in slabs:
            l,h=pos,min(stop,y+width,ch-2*z)
            pos=stop
            if tag!=0 or h<=l:continue
            v=min(h,(ch-l+1)//2)
            best=sv.tail_cost(x,y,width,c,ch,z,l,h)
            n,den=(4,7) if 4*h<=c else (1,1)
            classic=sv.up(area*(h-l)*(l*h-z*z)*n,2*x*y*z*z*l*h*den)
            if v<=z or classic==best:
                rules.append(0)
                continue
            om=sv.omega.bounds(max(0,c-h-v),v,ch-l-z,z,1)[1]
            shape=sv.up(area*(h-l)*(h+l-2*z)*om,2*x*y*l*l*z*sv.omega.Q)
            box=sv.up(area*(h-l)*(v-z)*om,x*y*l*v*z*sv.omega.Q)
            rules.append(1 if shape==best else 2 if box==best else 3)
        return sum(rule<<(2*i) for i,rule in enumerate(rules))
    if not refine:return [packed(steps,a,b,w)]
    split=[];pos=z
    for stop,tag in steps:
        mid=(pos+stop)//2
        if pos<mid:split.append((mid,tag))
        split.append((stop,tag));pos=stop
    return [packed(split,x,y,width) for x,y,width in children(a,b,w)]


def recovery_mode(steps,a,b,w,z,origin):
    if sv.outside(a,b,w):return 1
    area=sv.UNIT*w*w*D
    ch=D-a-b;c=ch-2*w
    prime=sv.up(area,a*b*c) if c<=2*(b+w) else 0
    rough=0
    if 2*b<=ch:
        om=sv.omega.bounds(c,b+w,ch,b)[1]
        rough=min(sv.up(area*om,sv.omega.Q*a*b*b),sv.up(area*(ch-b),a*b*b*ch))
    raw=max(prime,rough)
    if sv.four_area(a,b,w)==4*w*w:
        if c>=2*(b+w):raw=sv.up(rough*(2*a+w)*b,2*(a+w)*(b+w))
        elif ch<=2*b:raw=sv.quadrature.integral_prime(area,a,b,w,c,ch)
        else:raw=sv.up(raw*(2*a+w)*(2*b+w),4*(a+w)*(b+w))
    pos=origin;credit=0
    for stop,tag in steps:
        lo=max(b+w,pos);hi=min(stop,c//2)
        pos=stop
        if not 1<tag<sv.FIVE or hi<=lo:continue
        n=area*(hi-lo);d=(a+w)*(b+w)*lo*hi
        om=sv.omega.bounds(c-hi,hi,ch-lo,lo,1)[0]
        credit+=max(n*om//(sv.omega.Q*d),n*lo//(d*(ch-lo)))
    candidate=sv.up(max(0,raw-credit)*sv.four_area(a,b,w),4*w*w)
    minimum=sv.integral(['s',steps,origin],a,b,w,z,sv.tail_cost,True)
    assert candidate>=minimum
    return int(candidate==minimum)


def recovery_modes(steps,a,b,w,z,refine):
    if not refine:return recovery_mode(steps,a,b,w,z,b)
    split=[];pos=b
    for end,tag in steps:
        mid=(pos+end)//2
        if pos<mid:split.append((mid,tag))
        split.append((end,tag));pos=end
    return sum(recovery_mode(split,x,y,width,z,b)<<i
               for i,(x,y,width) in enumerate(children(a,b,w)))


def plan_term(n,a=None,b=None,w=None,arc=None):
    kind=n[0]
    if kind=='f':return '(.fork '+' '.join(plan_term(c,*pos,arc) for c,pos in zip(n[1:],children(a,b,w),strict=True))+')'
    if kind=='o':return '.outside'
    if kind=='p':return '.plain'
    if kind=='d':return f'(.direct {n[1]})'
    boxes='[]'
    if kind=='x':
        n,bb=n[1:];kind=n[0]
        boxes='['+','.join('⟨['+','.join(f'⟨{a},{b}⟩' for a,b in box[:-1])+f'],{box[-1]}⟩' for box in bb)+']'
    def steps(rows):return '['+','.join(f'({h},{t})' for h,t in rows)+']'
    if kind=='p':return f'(.boost none {boxes} false 0)'
    full=sv.integral([*n,b] if kind=='s' else n,a,b,w,arc.z,sv.tail_cost,True)
    val=sv.local_cost(arc,n,a,b,w,refine_above=THRESHOLD)
    fine=str(val<full).lower()
    if kind=='s':
        mask=recovery_modes(n[1],a,b,w,arc.z,val<full)
        if boxes=='[]':return f'(.recover {steps(n[1])} {fine} {mask})'
        return f'(.boost (some {steps(n[1])}) {boxes} {fine} {mask})'
    assert kind=='e'
    hints=(' '+natlist(expansion_rules(n[3],a,b,w,arc.z,val<full)) if getattr(arc,'tail_hints',False) else '')
    return f'(.expand {n[2]} {steps(n[1])} {steps(n[3])} {boxes} {fine}{hints})'



def gen_tiles(row,ns,tree,arc):
    header=f'namespace AO2.{ns}.Certificate\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    chunks=[];pending=[];owners={};joins=defaultdict(list);scores={}
    def score(n):
        if n[0]=='f':v=sum(score(c) for c in n[1:])
        else:
            box_count=0
            base=n
            if n[0]=='x':base,boxes=n[1:];box_count=sum(1+len(box) for box in boxes)
            v=1+box_count
            if base[0]=='s':v+=len(base[1])
            if base[0]=='e':v+=len(base[1])+len(base[3])
        scores[id(n)]=v
        return v
    score(tree)
    def flush():
        if not pending:return
        name=ns+'.Tiles.B'+str(len(chunks)).zfill(4)
        chunks.append(name)
        write(name.replace('.','/'),imports([ns+'.Grid'])+header+'\n'.join(code for _,code in pending)+f'end AO2.{ns}.Certificate\n')
        for obj,_ in pending:owners[obj]=name
        pending.clear()
    def emit(n,a,b,w,path):
        name='t'+str(path)
        if n[0]=='f' and (w>256 or scores[id(n)]>470):
            kids=[emit(k,*q,4*path+j) for j,(k,q) in enumerate(zip(n[1:],children(a,b,w),strict=True))]
            joins[w].append((name,kids,f'def {name} : Checked {a} {b} {w} := join (by decide) '+' '.join(kids)+'\n'))
        else:
            term=plan_term(n,a,b,w,arc);v=price(arc,n,a,b,w)
            pending.append((name,f'def {name} : Checked {a} {b} {w} := ⟨{term},{v},rfl⟩\n'))
            if sum(len(code) for _,code in pending)>19000:flush()
        return name
    root=emit(tree,arc.z,arc.z,sv.ROOT,1);flush()
    for side in sorted(joins):
        parts=joins[side]
        for i in range(0,len(parts),95):
            block=parts[i:i+95]
            mod=f'{ns}.Joins.J{side}_{i//95:03}'
            deps=sorted({owners[k] for _,kids,_ in block for k in kids})
            write(mod.replace('.','/'),imports(deps)+header+''.join(code for _,_,code in block)+f'end AO2.{ns}.Certificate\n')
            for obj,_,_ in block:owners[obj]=mod
    bound=('theorem root_less : grid.value<unit := by rw [root_exact]; decide\n' if row['loss']<sv.UNIT
           else 'theorem root_exceeds : unit<grid.value := by rw [root_exact]; decide\n')
    result=[imports([owners[root]]),header,
            f'def grid : Checked z z rootWidth := {root}\n',
            f'theorem root_exact : grid.value={row["loss"]} := rfl\n',
            'theorem root_repriced : cost z z rootWidth grid.plan=some grid.value := grid.checked\n',
            f'theorem strict_cutoff_iff (n : Nat) : z+scale<2*n ↔ {(D+row["z"])//2+1}≤n := by unfold z scale; omega\n',
            bound,
            f'end AO2.{ns}.Certificate\n']
    write(ns+'/Certificate',''.join(result))
    print(ns,len(chunks),'tile modules',flush=True)


def assembly(row,ns):
    old=(AN/'Minorant.lean').read_text()
    selected=old.index('def selected');end=old.index('def properComposite')
    old=old[:selected]+'''def selected (x p q : Nat) : Nat × Grid.Cover :=
  let pi := exponentIndex x p
  let qi := exponentIndex x q
  if Grid.z≤pi && pi<Grid.z+Grid.rootWidth && Grid.z≤qi && qi<Grid.z+Grid.rootWidth then
    locate pi qi Grid.z Grid.z Grid.rootWidth Grid.Certificate.grid.plan
  else (0,.plain)

'''+old[end:]
    expansion='| .expand _ _ tail boxes _ _ =>' if row.get('tail','full')=='full' else '| .expand _ _ tail boxes _ =>'
    old=old.replace('| .expand _ _ tail boxes =>',expansion).replace('| .recover steps =>','| .recover steps _ _ =>').replace('| .boost steps boxes =>','| .boost steps boxes _ _ =>')
    old=old[old.index('def exponentIndex'):old.rindex('end AN3Sieve')].replace('Grid.',f'AO2.{ns}.')
    write(ns+'/Minorant',imports([ns+'.Certificate','Arithmetic'])+'import Init.Data.Nat.Sqrt.Lemmas\n'+
          f'namespace AO2.{ns}.Minorant\nopen AO2Sieve\n'+old+f'end AO2.{ns}.Minorant\n')
    pw=(AN/'PowerWindows.lean').read_text().replace('Sub5535TypeI2Centered1Plus1',NAME).replace('AN3Transfer','AO2Transfer')
    pw=pw.replace('import '+NAME+'.Parameters\n','')
    pw=pw[:pw.index('def analyticWindows')]+pw[pw.index('theorem almost_all_from_measured_at'):]
    pw=pw[:pw.index('theorem almost_all_from_measured_windows')]+'end AO2Transfer\n'
    pw=pw.replace('def windowRange := rangeAt AN3Data.numerator AN3Data.denominator\n','')
    pw=pw.replace('AN3Data.numerator/AN3Data.denominator','lower/den')
    write('PowerWindows',pw)
    old=(AN/'Physical.lean').read_text()
    head=old[old.index('attribute [local instance]'):old.index('theorem endpoint_parameters')]
    head=head.replace('Grid.unit','unit').replace('Grid.Certificate.rootCharge','Certificate.grid.value')
    body=old[old.index('theorem coefficient_positive'):old.index('theorem centered_power_windows')]
    body=body.replace('Grid.unit','unit').replace('Grid.Certificate.root_less','Certificate.root_less')
    end='''theorem centered_power_windows {n d : Nat}
    (estimates : measuredAt window scale n d (modelCoefficient:K) physical) : centeredAt window scale n d :=
  almost_all_from_measured_at coefficient_nonnegative estimates
    (fun _ _ height mult w nn bounds q hq => physical_minorant height q mult w nn (bounds q hq))
'''
    # The certificate is checked in this theorem's dependency chain via root_less.
    write(ns+'/Transfer',imports([ns+'.Minorant','PowerWindows'])+f'namespace AO2.{ns}\nopen Std Lean.Grind AO2Sieve AO2Transfer Minorant\n'+head+body+end+f'end AO2.{ns}\n')


def export(row,namespace,stage='all'):
    with pricing(row.get('tail','full')):
        export_priced(row,namespace,stage)


def export_priced(row,namespace,stage):
    params(row,namespace)
    arc,keys=auditor(*(row[k] for k in ('s','z','cgl','mesh','hs','rs')))
    assert arc.gamma_start==row['gamma'][0] and arc.gamma>=row['gamma'][1]
    arc.gamma=row['gamma'][1]
    arc.tail_hints=row.get('tail','full')=='full'
    tree=decode(row['tree'])
    val,st,_=sv.replay(arc,tree,THRESHOLD)
    assert val==row['loss'],(val,row['loss'])
    assert row.get('B',30000)==30000
    if namespace=='Diagnostic':
        assert row['s']==33000 and row['cgl'] and val>sv.UNIT
    else:
        assert val<sv.UNIT
    print('scalar replay',namespace,val,{k:len(x) for k,x in keys.items()},flush=True)
    if stage!='profiles':
        gen_tiles(row,namespace,tree,arc)
        if namespace!='Diagnostic':assembly(row,namespace)
        kernel_grid(row,namespace)
    if stage!='tiles':gen_profiles(row,namespace,keys)

if __name__=='__main__':
    import sys
    record=json.loads(Path(sys.argv[1]).read_text())
    namespace=sys.argv[2]
    if 'policies' in record:
        record=next(p for p in record['policies'] if p['label']==namespace)
    export(record,namespace,sys.argv[3] if len(sys.argv)>3 else 'all')
