"""Serialize numerical data as closed Lean declarations for kernel reduction."""
from pathlib import Path
import buchstab as om
import large_values as lv
from sieve import D,ROOT,local_cost

NAME='Sub55CenteredGoldbach1Plus1'
HERE=Path(__file__).resolve().parent
PKG=HERE.parents[1]/'lean'/NAME


def source(imports,space,body):
    return '\n'.join([*(f'import {NAME}.{n}' for n in imports),'',f'namespace {NAME}.{space}',
                      'set_option maxHeartbeats 0','set_option maxRecDepth 20000','',*body,'',f'end {NAME}.{space}',''])


def omega_file():
    cells,moments=om.envelope()
    rows=[]
    for i,(l,h) in enumerate(cells):
        if i<om.N:x=y=om.N*om.Q
        elif i>=len(cells)-1:x=y=0
        else:x,y=moments[i-om.N]
        rows.append(f'⟨{l},{h},{x},{y}⟩')
    return source(['Buchstab'],'Buchstab',['structure Row where','  lo : Nat','  hi : Nat',
                  '  left : Nat','  right : Nat','deriving Inhabited','',
                  'def rows : Array Row := #[\n  '+',\n  '.join(rows)+']',
                  'def row (j : Nat) : Row := rows[min 288 j - 64]!',
                  'def ends (lo hi cut : Nat) := min 288 (max (cut*64) (lo*64/hi))',
                  f'def fastHi (i : Nat) := ({hex(sum(h<<(20*i) for i,(l,h) in enumerate(cells)))} >>> (20*(i-64))) % 1048576',
                  f'def fastLo (i : Nat) := ({hex(sum(l<<(20*i) for i,(l,h) in enumerate(cells)))} >>> (20*(i-64))) % 1048576',
                  'def maxOn (lo hi : Nat) := max (max (fastHi lo) (fastHi hi)) (max (if lo≤176 && 176≤hi then 567158 else 0) (if lo≤271 && 271≤hi then 561664 else 0))',
                  'def minOn (lo hi : Nat) := min (min (fastLo lo) (fastLo hi)) (min (if lo≤128 && 128≤hi then 500000 else 1000000) (if lo≤222 && 222≤hi then 560684 else 1000000))',
                  'def cap (a b c d cut : Nat) := maxOn (ends a b cut) (ends c d cut)',
                  'def floorCap (a b c d cut : Nat) := minOn (ends a b cut) (ends c d cut)'])


def level_files(arc):
    tau=arc.t+2
    count=(tau+lv.LEVEL_STEP-1)//lv.LEVEL_STEP
    limit=(tau//lv.LENGTH_STEP+1)*lv.LENGTH_STEP
    lengths=sorted(set(range(0,limit+1,60))|set(range(0,limit+1,1000)))
    # Store a packed vector for each actual length knot. Other vector indices are zero.
    values={m:lv.packed(m,tau) for m in lengths}
    body=[f'def time : Nat := {tau}',f'def bands : Nat := {count}',f'def maxLength : Nat := {limit}',
          'def vectors : Array Nat := #[\n '+',\n '.join(hex(values.get(i,0)) for i in range(0,limit+1,20))+']',
          'def vec (length : Nat) := vectors[min length maxLength/20]!',
          'def triVec (m : Nat) := vec (60*(m/60))','def quadVec (m : Nat) := vec (1000*(m/1000))',
          f'def mask : Nat := {hex(lv.lanes(tau)[1])}',f'def pad : Nat := {hex(lv.lanes(tau)[0])}',
          'def enough (v : Nat) : Bool := ((v+pad) &&& mask) == mask',
          'theorem enough_eq (v : Nat) : enough v = pass bands v := by rfl']
    files={'Profiles.lean':source(['Levels'],'Levels',body)}
    # Distinct finite decisions, to bound the peak memory of a single reduction.
    checks=[]
    names=[]
    for i in range(0,limit//20+1,48):
        size=min(48,limit//20+1-i)
        name=f'Profiles.P{i//48:02d}'
        names.append(name)
        checks.append(f'p{i}')
        stmt=f'theorem p{i} : ∀ j : Fin {size}, rowOK (20*({i}+j.val)) time bands 0 (vectors[{i}+j.val]!) = true := by decide +kernel'
        files[name.replace('.','/')+'.lean']=source(['Profiles'],'Levels',[stmt])
    more=['def checkBlocks : Prop := '+' ∧ '.join(f'(∀ j : Fin {min(48,limit//20+1-i)}, rowOK (20*({i}+j.val)) time bands 0 (vectors[{i}+j.val]!) = true)' for i in range(0,limit//20+1,48)),
          'theorem all_profile_blocks : checkBlocks := ⟨'+','.join(checks)+'⟩']
    files['ProfileAudit.lean']=source(names,'Levels',more)
    return files


def parameters(arc,refine_above):
    return source([],'Grid',[f'def scale : Nat := {D}',f'def window : Nat := {arc.s}',
                f'def z : Nat := {arc.z}',f'def gammaStart : Nat := {arc.gamma_start}',
                f'def gammaEnd : Nat := {arc.gamma}',f'def recoveryThreshold : Nat := {refine_above}'])


def encode(node):
    def steps(xs):return '['+', '.join(f'({end},{tag})' for end,tag in xs)+']'
    tag=node[0]
    if tag=='o':return '.outside'
    if tag=='p':return '.plain'
    if tag=='d':return f'(.direct {node[1]})'
    if tag=='s':return '(.recover '+steps(node[1])+')'
    def boxes(items):
        rows=['⟨['+','.join(f'⟨{l},{h}⟩' for l,h in v[:-1])+f'],{v[-1]}⟩' for v in items]
        return '['+','.join(rows)+']'
    if tag=='e':return f'(.expand {node[2]} {steps(node[1])} {steps(node[3])} [])'
    if tag=='x':
        _,base,items=node
        if base[0]=='e':
            return f'(.expand {base[2]} {steps(base[1])} {steps(base[3])} {boxes(items)})'
        ss='none' if base[0]=='p' else '(some '+steps(base[1])+')'
        return '(.boost '+ss+' '+boxes(items)+')'
    assert tag=='f'
    return '(.fork '+' '.join(encode(t) for t in node[1:])+')'


def tree_files(arc,tree,refine_above=None):
    import slabs
    parts=[[]]
    sizes=[0]
    joins=[]
    def export(node,a,b,w):
        label=f't_{a}_{b}_{w}'
        text=encode(node)
        if node[0]=='f' and (w>512 or len(text)>7000):
            h=w//2
            sub=[export(t,a+i,b+j,h) for t,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
            joins.append(f'def {label} : Checked {a} {b} {w} := join (by decide) '+' '.join(k for k,v in sub))
            return label,sum(v for _,v in sub)
        def cost(t,x,y,width):
            if t[0]=='f':
                h=width//2
                return sum(cost(n,x+i,y+j,h) for n,(i,j) in zip(t[1:],((0,0),(0,h),(h,0),(h,h))))
            if t[0]=='x':
                _,base,boxes=t
                return max(0,local_cost(arc,base,x,y,width,refine_above=refine_above)-slabs.verify(arc,base,x,y,width,boxes,None))
            return local_cost(arc,t,x,y,width,refine_above=refine_above)
        price=cost(node,a,b,w)
        if sizes[-1]>45000:
            parts.append([]);sizes.append(0)
        parts[-1].append(f'def {label} : Checked {a} {b} {w} := ⟨{text}, {price}, by decide +kernel⟩')
        sizes[-1]+=len(text)+100
        return label,price
    root,charge=export(tree,arc.z,arc.z,ROOT)
    names=[f'Tiles.T{i:03d}' for i in range(len(parts))]
    files={n.replace('.','/')+'.lean':source(['Grid'],'Grid.Certificate',part) for n,part in zip(names,parts)}
    joins+=['def grid := '+root,f'theorem grid_value : grid.value = {charge} := rfl',
            f'theorem grid_cost : cost z z rootWidth grid.plan = some {charge} := grid.checked.trans (by rfl)',
            'theorem positive_budget : grid.value < unit := by rw [grid_value]; decide +kernel']
    files['Certificate.lean']=source(names,'Grid.Certificate',joins)
    return files


def fast_profiles(arc):
    """Closed bounded-depth access to the independently checked level vectors."""
    tau=arc.t+2
    cap=(tau//60+1)*60
    width=((tau+lv.LEVEL_STEP-1)//lv.LEVEL_STEP)*lv.BITS
    blocks=[]
    defs=[f'def laneWidth : Nat := {width}',f'def laneMask : Nat := {hex((1<<width)-1)}']
    for key,h in [('three',60),('four',1000)]:
        limit=(cap+h-1)//h
        blobs=[lv.packed(min(cap,h*j),tau) for j in range(limit+1)]
        for j in range(0,len(blobs),8):
            val=sum(b<<(width*i) for i,b in enumerate(blobs[j:j+8]))
            defs.append(f'def {key}B{j//8} : Nat := {hex(val)}')
        def tree(i,j):
            if j-i==1:return f'{key}B{i}'
            mid=(i+j)//2
            return f'(if block<{mid} then {tree(i,mid)} else {tree(mid,j)})'
        defs+= [f'def {key}Index (i : Nat) : Nat :=', '  let block := i/8',
                f'  ({tree(0,(len(blobs)+7)//8)} >>> (laneWidth*(i%8))) &&& laneMask',
                f'def {key} (m : Nat) := {key}Index (min (m/{h}) {limit})',
                f'theorem {key}_matches : ∀ i : Fin {limit+1}, {key}Index i.val = vec ({h}*i.val) := by decide +kernel']
    return source(['Profiles'],'Levels',defs)
