#!/usr/bin/env python3
"""Generate and independently verify the AN3 centered genuine-prime sieve certificate."""
import argparse
import hashlib
import json
import sys
from collections import Counter

sys.dont_write_bytecode = True
import certificate_data as c
import policy_search as search
from profile_audit import audit
import frontier_export
from retune import retune

FILE=c.HERE/'results.json'
AJ3_MODULES=('arithmetic_search.py','buchstab.py','large_values.py','quadrature.py','sieve.py','strip_recovery.py')
TRIALS=[
    [33000,5996,128,120,120,90,1236140845926],
    [33060,6116,128,120,120,90,1165052413507],
    [33100,6196,128,120,120,90,1136352909826],
    [33120,6236,128,120,120,90,1114544930274],
    [33180,6356,128,120,120,90,1063881630092],
    [33183,6362,128,120,120,90,1060615599944],
    [33200,6396,128,120,120,90,1054586758376],
    [33209,6414,256,160,120,90,1156391632663],
    [33209,6416,64,75,120,90,977331164612]]
RETUNED=[
    [33060,6119,1243228318888], [33086,6171,1154207550076],
    [33105,6209,1053070168107], [33107,6213,1049118782018],
    [33108,6215,1024805373628], [33109,6216,981631924764]]
FINE_SEED=[33110,6216,48,45,60,40,980321121587]

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def make(tree,s,z,side,inner,mesh,band):
    arc,v,stats,keys=c.collect(tree,s,z,mesh)
    return dict(numerator=s,denominator=60000,cutoff=z,mesh=mesh,h_band=band,rho_band=band,
        outer_side=side,inner_step=inner,gamma=[arc.gamma_start,arc.gamma],threshold=c.THRESHOLD,root_charge=v,
        unit=c.UNIT,shape=dict(stats),profile_uses=dict(arc.freq),catalogues=keys,tiles=c.chunks(arc,tree))

def metadata():
    return dict(format=2,trials=TRIALS,retuned_trials=RETUNED,fine_seed=FINE_SEED,
                baseline_sha256={f:digest(search.BASE/f) for f in AJ3_MODULES})

def write(data):
    FILE.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    (c.LEAN/'Catalog.lean').write_text(c.grid_inputs(data['catalogues']))
    (c.LEAN/'TileData.lean').write_text(c.tile_inputs(data['tiles']))
    for name,source in frontier_export.sources(data['frontier']).items():
        (c.LEAN/name).write_text(source)

def unpack(tile):
    raw=[int(v,16) for v in tile['words']]; length=tile['tokens']
    assert len(raw)==(length+31)//32 and all(0<=x<1<<640 for x in raw)
    assert raw[-1] >> (20*((length-1)%32+1))==0
    p=0
    def next_token():
        nonlocal p
        if p>=length:raise ValueError('truncated tile')
        value=(raw[p//32]>>(p%32*20))%2**20;p+=1
        return value
    def steps():return [[next_token(),next_token()] for _ in range(next_token())]
    def node(depth):
        assert depth>=0
        tag=next_token()
        if tag<2:return [['o'],['p']][tag]
        if tag==2:return ['d',next_token()]
        if tag==3:return ['s',steps()]
        if tag==4:
            code=next_token()
            return ['e',steps(),code,steps()]
        if tag!=5:raise ValueError('unknown tree tag')
        return ['f',*(node(depth-1) for _ in range(4))]
    result=node(tile['width'].bit_length()-1)
    assert p==length
    return result

def verify():
    if not __debug__:raise RuntimeError('Run without -O so all exact assertions execute')
    data=json.loads(FILE.read_text())
    assert [data[k] for k in ('numerator','denominator','cutoff','mesh','h_band','rho_band','threshold','unit')]==[33182,60000,6362,75,50,50,2500000,10**12]
    assert all(data[k]==v for k,v in metadata().items())
    assert (c.LEAN/'Catalog.lean').read_text()==c.grid_inputs(data['catalogues'])
    assert (c.LEAN/'TileData.lean').read_text()==c.tile_inputs(data['tiles'])
    fine=data['frontier']
    assert (fine['numerator'],fine['cutoff'],fine['mesh'],fine['h_band'],fine['rho_band'])==(33109,6216,60,40,40)
    assert fine['root_charge']==981631924764 and data['root_charge']==967291186280
    for name,source in frontier_export.sources(fine).items():
        assert (c.LEAN/name).read_text()==source, name
    for policy in (data,fine):verify_policy(policy)
    assert 33182*3600<1991*60000 and 6216+60000==2*(33109-1)
    print('results.json SHA-256',digest(FILE))

def verify_policy(data):
    count,small_margin,hybrid_margin=audit(data)
    print(f'{count} hybrid cells per profile, minimum strict numerator surpluses {small_margin} and {hybrid_margin}',flush=True)
    arc=c.Gather(data['numerator'],data['cutoff'],data['mesh']); arc.gamma_bounds()
    assert [arc.gamma_start,arc.gamma]==data['gamma']
    pending=iter(data['tiles']);stats=Counter()
    tile=next(pending,None)
    def visit(path,a,b,w):
        nonlocal tile
        if tile is None:raise ValueError('missing Morton tile')
        if tile['path']==path:
            assert (a,b,w)==(tile['a'],tile['b'],tile['width'])
            node=unpack(tile)
            def leaf(n,x,y,side):
                stats[n[0]]+=1
                if n[0]!='f':
                    c.sieve.check_leaf(arc,n,x,y,side,None)
                    return c.sieve.local_cost(arc,n,x,y,side,refine_above=data['threshold'])
                h=side//2;assert len(n)==5 and side>1 and side%2==0
                return sum(leaf(k,x+(i//2)*h,y+(i%2)*h,h) for i,k in enumerate(n[1:]))
            val=leaf(node,a,b,w)
            assert val==tile['charge'],f"wrong charge in tile {path}"
            tile=next(pending,None)
            return val
        assert w>1 and w%2==0
        stats['f']+=1; h=w//2
        return sum(visit(path*4+i,a+(i//2)*h,b+(i%2)*h,h) for i in range(4))
    price=visit(1,arc.z,arc.z,c.WIDTH)
    assert tile is None and dict(stats)==data['shape'] and dict(arc.freq)==data['profile_uses']
    audited={k:[list(r) for r in c.sortkeys(v,k=='oldMulti')] for k,v in arc.points.items()}
    assert audited==data['catalogues']
    assert price==data['root_charge']<c.UNIT
    print(f"s={data['numerator']}/60000, {len(data['tiles'])} chunks, {sum(stats.values())-stats['f']} leaves, root {price}/{c.UNIT}")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--verify',action='store_true')
    g.add_argument('--regenerate',action='store_true')
    g.add_argument('--trial',nargs=6,type=int,metavar=('S','Z','SIDE','INNER','MESH','BAND'))
    g.add_argument('--retuned-trials',action='store_true')
    args=ap.parse_args()
    if args.verify:verify()
    elif args.regenerate or args.retuned_trials:
        seed=search.generate(*FINE_SEED[:6])
        assert c.collect(seed,33110,6216,60)[1]==FINE_SEED[-1]
        if args.retuned_trials:
            for s,z,want in RETUNED:
                new=retune(seed,6216,s,z,60,40)
                found=c.collect(new,s,z,60)[1]
                assert found==want,(s,found,want)
                print(s,z,found,flush=True)
        else:
            coarse=(33182,6362,64,55,75,50)
            result=make(search.generate(*coarse),*coarse)
            result.update(metadata())
            fine=(33109,6216,48,45,60,40)
            result['frontier']=make(retune(seed,6216,33109,6216,60,40),*fine)
            write(result)
            verify()
    else:
        s,z,outer,inner,mesh,band=args.trial
        tree=search.generate(s,z,outer,inner,mesh,band)
        print(c.collect(tree,s,z,mesh)[1])

if __name__=='__main__':main()
