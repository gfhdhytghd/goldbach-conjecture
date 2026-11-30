#!/usr/bin/env python3
"""Generate and independently replay the AH3 signed-sieve tree."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
import os
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

sys.dont_write_bytecode = True
import arithmetic_search as search
import buchstab
import deep
import large_values as lv
import lean_export
import sieve

HERE=Path(__file__).resolve().parent
SELECTED=(33276,6550,16,54,85000)
TRIALS=[
    (SELECTED,1001376273030),
    ((33278,6480,16,60,95000),1003898658761),
    ((33280,6558,16,54,70000),998768277038),
    ((33290,6578,16,54,95000),993470514075),
]
TARGETS=(Fraction(14,25),Fraction(19,34),Fraction(67,120),Fraction(5,9))
REFINE_ABOVE=15_000_000
EXPECTED_CHARGE=999_050_651_742

def write_generated(path, source):
    """Readers see a complete source file, including during concurrent regeneration."""
    if path.is_file() and path.read_text(encoding='utf-8') == source:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(source.encode('utf-8'))
            stream.flush()
            os.fchmod(stream.fileno(), 0o644)
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)


def power_ok(m,tau,lo,hi,q,k):
    p=k*m
    if 2*k*q>lv.RATIO:return False
    if not lo:return 2*p>tau+2*hi
    end=(lo,hi)
    mv=all(2*k*q*r+tau*lv.RATIO<=(r+p)*lv.RATIO for r in end)
    hx=all(6*k*q*r+tau*lv.RATIO<=(r+2*p)*lv.RATIO for r in end)
    gm=all(20*k*q*r<=(5*r+2*p)*lv.RATIO and
           20*k*q*r+5*tau*lv.RATIO<=(5*r+8*p)*lv.RATIO for r in end)
    return mv or hx or gm


def audit_levels(arc,tickets):
    tau=arc.t+2
    cap=(tau//lv.LENGTH_STEP+1)*lv.LENGTH_STEP
    stats=Counter()
    example=None
    @lru_cache(None)
    def check(m):
        m=min(cap,m)
        prof=lv.profile(m,tau)
        assert len(prof)==(tau+lv.LEVEL_STEP-1)//lv.LEVEL_STEP
        for i,q in enumerate(prof):
            lo=i*lv.LEVEL_STEP
            hi=min(tau,lo+lv.LEVEL_STEP)
            assert 0<=q<=lv.RATIO//2
            assert q==0 or any(power_ok(m,tau,lo,hi,q,k) for k in range(1,9))
        return prof
    for m in sorted(set(range(0,cap+1,60))|set(range(0,cap+1,1000))):check(m)
    for row,weight in sorted(tickets.items()):
        m=tuple(i*(lv.LENGTH_STEP if len(row)==3 else 1000) for i in row)
        proof=[check(x) for x in m]
        assert all(sum(v)>lv.RATIO for v in zip(*proof))
        stats[f'{len(m)}_factor_witness_uses']+=weight
        if not lv.sufficient(m,tau,use_gm=False):
            stats['witness_uses_requiring_gm_in_this_test']+=weight
            if example is None and len(m)==3:
                for i,v in enumerate(zip(*(lv.profile(min(x,cap),tau,False) for x in m))):
                    if sum(v)<=lv.RATIO:
                        example=dict(length_numerators=m,cardinality_band=[i*lv.LEVEL_STEP,min((i+1)*lv.LEVEL_STEP,tau)],
                                     classical=list(v),with_guth_maynard=[p[i] for p in proof])
                        break
    return dict(time_numerator=tau,bands=(tau+lv.LEVEL_STEP-1)//lv.LEVEL_STEP,
                power_range=[1,8],ratio_denominator=lv.RATIO,stats=stats,example=example)


def generated(arc,tree):
    files=lean_export.level_files(arc)
    files.update(lean_export.tree_files(arc,tree,REFINE_ABOVE))
    files['Parameters.lean']=lean_export.parameters(arc,REFINE_ABOVE)
    files['OmegaData.lean']=lean_export.omega_file()
    files['FastProfiles.lean']=lean_export.fast_profiles(arc)
    return files


def finite_use(tree):
    kinds=Counter()
    def count(node):
        if node[0]=='f':
            for child in node[1:]:count(child)
        elif node[0]=='d':mark(node[1])
        elif node[0]=='e':
            mark(node[2])
            for end,tag in node[1]:mark(tag)
            for end,tag in node[3]:
                if tag>=sieve.EXACT_NEG:kinds['exact_negative_slabs']+=1;mark(tag-sieve.EXACT_NEG)
                elif tag:kinds['five_factor_slabs']+=1
        elif node[0]=='s' or (node[0]=='b' and node[1] is not None):
            for end,tag in node[1]:mark(tag)
    def mark(tag):
        if tag>=sieve.FIVE:kinds['five_factor_slabs']+=1
        elif tag>=sieve.STEER:kinds['steered']+=1
        elif tag>=sieve.FREE:kinds['microsift']+=1
        elif tag>1:kinds['ordinary']+=1
    count(tree)
    return kinds


def report(arc,tree):
    coarse,counts,levels=sieve.replay(arc,tree)
    price,check_counts,check_levels=sieve.replay(arc,tree,REFINE_ABOVE)
    assert check_counts==counts and check_levels==levels and coarse==dict(TRIALS)[SELECTED]
    assert price==EXPECTED_CHARGE
    refinement=sieve.finer_recovery(arc,tree,REFINE_ABOVE)
    refinement['upper_charge']=coarse-refinement['saved_units']
    assert 0<refinement['selected_cells']<=refinement['recovered_cells']
    assert refinement['selected_saved_units']==coarse-price
    assert 0<refinement['upper_charge']<=price<coarse and refinement['strictly_improved_cells']>0
    assert arc.gamma_bounds(levels)==(arc.gamma_start,arc.gamma)
    values,moments=buchstab.envelope()
    for i in range(len(values)):
        for j in range(i,len(values)):
            lo,hi=buchstab.range_bounds(64+i,64+j)
            assert lo==min(values[i][0],values[j][0],*(v for k,v in [(128,500000),(222,560684)] if i+64<=k<=j+64))
            assert hi==max(values[i][1],values[j][1],*(v for k,v in [(176,567158),(271,561664)] if i+64<=k<=j+64))
    levels_report=audit_levels(arc,levels)
    theta=Fraction(arc.s,sieve.D)
    assert price<sieve.UNIT and counts['six_boxes'] and counts['five_boxes']
    assert all(theta<t for t in TARGETS)
    return dict(exponent=str(theta),cutoff=str(Fraction(arc.z,sieve.D)),parameters=list(SELECTED),
                scale=sieve.D,unit=sieve.UNIT,root_charge=price,coarse_root_charge=coarse,
                recovery_refinement_threshold=REFINE_ABOVE,
                normalized_reference_floor=str(Fraction(sieve.UNIT-price,sieve.UNIT)),
                model_coefficient=str(Fraction(sieve.UNIT-price,2*sieve.UNIT)),
                gamma_strip=[arc.gamma_start,arc.gamma],counts=counts,arithmetic_witnesses=finite_use(tree),
                finer_recovered_quadrature=refinement,
                large_values=levels_report,
                buchstab=dict(first_index=64,last_finite_index=287,mesh_denominator=64,
                              bound_denominator=buchstab.Q,rows=values,moments=moments),
                target_certificates=[dict(theta=str(s),certified_at=str(theta),root_charge=price) for s in TARGETS],
                search_trials=[dict(parameters=list(params),coarse_charge=val) for params,val in TRIALS],
                formal_scope='finite kernel transfer with explicit AP and Fourier inputs',
                tree=tree)


def build_tree(params):
    s,z,side,step,penalty=params
    assert 0<side<=512 and not side&(side-1) and step>0 and penalty>=0
    arc=sieve.Arcs(s,z)
    tree,_,_=search.search_tree(arc,side,step,penalty)
    return arc,deep.add_boxes(arc,tree)


def deliver(arc,tree,expected=None):
    data=report(arc,tree)
    files=generated(arc,tree)
    base=lean_export.PKG/lean_export.NAME
    for name,src in files.items():
        if expected is not None:assert (base/name).read_text()==src,name
        else:write_generated(base/name,src)
    for folder in ('Profiles','Tiles'):
        wanted={k for k in files if k.startswith(folder+'/')}
        for path in (base/folder).glob('*.lean'):
            if path.relative_to(base).as_posix() in wanted:
                continue
            assert expected is None and folder=='Tiles' and path.stem[0]=='T' and path.stem[1:].isdigit(),path
            prefix=f'import {lean_export.NAME}.Grid\n\nnamespace {lean_export.NAME}.Grid.Certificate\n'
            assert path.read_text().startswith(prefix),path
            path.unlink()
        assert {f.relative_to(base).as_posix() for f in (base/folder).glob('*.lean')}==wanted
    assert json.loads((lean_export.PKG/'lake-manifest.json').read_text())['packages']==[]
    if expected is not None:
        assert expected==json.loads(json.dumps(data)), 'stored report differs from independent replay'
    else:
        write_generated(HERE/'results.json',json.dumps(data,separators=(',',':'))+'\n')
    print(json.dumps({k:data[k] for k in ('exponent','root_charge','model_coefficient','counts')},indent=2))


def main():
    if not __debug__:raise SystemExit('Verification requires enabled Python assertions.')
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--verify',action='store_true')
    mode.add_argument('--regenerate',action='store_true')
    mode.add_argument('--search',nargs=5,type=int,metavar=('S','Z','SIDE','INNER','PENALTY'))
    mode.add_argument('--sweep',action='store_true')
    args=p.parse_args()
    if args.sweep or args.search:
        for params,expect in TRIALS if args.sweep else [(args.search,None)]:
            arc,tree=build_tree(params)
            val,counts,_=sieve.replay(arc,tree)
            if expect is not None:assert val==expect
            row=dict(parameters=params,coarse_charge=val,counts=counts)
            if tuple(params)==SELECTED:
                row['root_charge']=sieve.replay(arc,tree,REFINE_ABOVE)[0]
            print(json.dumps(row),flush=True)
        return
    dst=HERE/'results.json'
    if args.verify:
        expected=json.loads(dst.read_text())
        arc=sieve.Arcs(*SELECTED[:2])
        tree=expected['tree']
    else:
        expected=None
        arc,tree=build_tree(SELECTED)
    deliver(arc,tree,expected)

if __name__=='__main__':main()
