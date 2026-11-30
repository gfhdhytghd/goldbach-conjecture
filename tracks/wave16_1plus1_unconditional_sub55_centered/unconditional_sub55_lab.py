#!/usr/bin/env python3
"""Generate the AJ3 tree and independently replay its analytic tickets and costs."""
import argparse
from collections import Counter
from fractions import Fraction
import json
import os
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

sys.dont_write_bytecode=True
import buchstab
import arithmetic_search
import joint_export
import large_values as lv
import lean_export as ex
import obstruction
import reticket
import sieve
import slabs
import strip_recovery

HERE=Path(__file__).resolve().parent
SEED=(33252,6500,8,40,50000)
SELECTED=(33251,6500,8,40,50000)
CHARGE=999891487529
REFINE=2500000
BOX_SEARCH=(125000,240,4)
BOX_CAP=40000
TRIALS={
    (33000,5994,32,65,95000):1210291670717,
    (32970,5934,64,120,95000):1261922969891,
}
FINE_LANDMARK=(33000,5994,*SELECTED[2:])
FINE_CHARGE=1188354876660


def store(path, text):
    if path.is_file() and path.read_text()==text:
        return
    path.parent.mkdir(parents=True,exist_ok=True)
    with NamedTemporaryFile(dir=path.parent,delete=False) as stream:
        tmp=Path(stream.name)
        try:
            stream.write(text.encode())
            stream.flush()
            os.fchmod(stream.fileno(),0o644)
            os.replace(tmp,path)
        finally:
            tmp.unlink(missing_ok=True)


def build_tree(params):
    s,z,side,step,penalty=SEED if params==SELECTED else params
    assert 0<side<=512 and not side&(side-1) and step>0 and penalty>=0
    arc=sieve.Arcs(s,z)
    tree,_,_=arithmetic_search.search_tree(arc,side,step,penalty)
    strip_recovery.improve(arc,tree,step,REFINE)
    slabs.add_boxes(arc,tree,*BOX_SEARCH,threshold=REFINE)
    slabs.retain_best(tree,z,BOX_CAP)
    arc.average=True
    if params==SELECTED:
        arc=sieve.Arcs(*SELECTED[:2])
        changed=reticket.lower_window(tree,arc,step,REFINE)
        assert changed==1053
    return arc,tree


def power_check(m,tau,lo,hi,q,k):
    p=k*m
    if 2*k*q>lv.RATIO:
        return False
    if lo==0:
        return 2*p>tau+2*hi
    endpoints=(lo,hi)
    mv=all(2*k*q*r+lv.RATIO*tau<=lv.RATIO*(r+p) for r in endpoints)
    hx=all(6*k*q*r+lv.RATIO*tau<=lv.RATIO*(r+2*p) for r in endpoints)
    gm=all(20*k*q*r<=lv.RATIO*(5*r+2*p) and
           20*k*q*r+5*lv.RATIO*tau<=lv.RATIO*(5*r+8*p) for r in endpoints)
    return mv or hx or gm


def audit_levels(arc,tickets):
    tau=arc.t+2
    limit=(tau//60+1)*60
    for length in sorted(set(range(0,limit+1,60))|set(range(0,limit+1,1000))):
        for i,q in enumerate(lv.profile(length,tau)):
            l=i*lv.LEVEL_STEP
            h=min(tau,l+lv.LEVEL_STEP)
            assert 0<=q<=lv.RATIO//2 and (not q or any(power_check(length,tau,l,h,q,k) for k in lv.POWERS))
    counts=Counter()
    for row,uses in tickets.items():
        if row==('continuous',):
            counts['continuous_strip_uses']+=uses
            continue
        if row[0]!='coupled':
            assert len(row)==3
            assert all(sum(v)>lv.RATIO for v in zip(*(lv.profile(min(60*x,limit),tau) for x in row)))
            counts['three_group_uses']+=uses
            continue
        key=row[1:]
        laws=joint_export.runs(key,tau)
        counts[f'{len(key)}_group_uses']+=uses
        counts[f'{len(key)}_group_keys']+=1
        pos=0
        for stop,multiplicity,masks in laws:
            assert pos<stop and multiplicity in (1,2)
            lens=[min(limit,240*sum(x for i,x in enumerate(key) if m&(1<<i))) for m in masks]
            assert all(sum((m>>i)&1 for m in masks)==multiplicity for i in range(len(key)))
            for j in range(pos,stop):
                assert sum(lv.profile(k,tau)[j] for k in lens)>multiplicity*lv.RATIO
            if multiplicity==2:counts['fractional_runs']+=1
            if any(m.bit_count()>1 for m in masks):counts['merged_runs']+=1
            pos=stop
        assert pos==(tau+lv.LEVEL_STEP-1)//lv.LEVEL_STEP
    return dict(counts)


def inner_examples():
    """Independent positive-band equalities at the two target times."""
    r=Fraction(3,10)
    def valid(p,t,v):
        return (r<=max(2*v,t-p+2*v) and r<=max(2*v,t-2*p+6*v)
                and 5*r<=max(10*v,20*v-2*p,5*t+20*v-8*p))
    for t in (Fraction(9,20),Fraction(901,2000)):
        for n in range(4):
            p=Fraction(n,8)
            if t>Fraction(9,20):p+=Fraction(n,10000)
            assert valid(p,t,3*Fraction(n,80))
    assert 2*Fraction(1201,3200)+Fraction(399,1600)==1
    assert 2*Fraction(9,80)+Fraction(3,40)==r
    for a,b in ((0,0),(1,0),(0,1)):
        assert valid(a*Fraction(1201,3200)+b*Fraction(399,1600),Fraction(901,2000),
                     a*Fraction(9,80)+b*Fraction(3,40))
    t=Fraction(901,2000)
    edge=1-5*t/3
    assert edge==Fraction(299,1200) and 2*(5*t/6)+edge==1 and 2*t/4+t/6==2*t/3
    bounds=obstruction.interval()
    assert bounds==[610079700444,628766315011]
    return {'rho':'3/10','eighth_words':[[3,3,2],[1,1,1,2,3],[1,1,1,1,1,1,2]],
            'sub55_triple':['1201/3200','1201/3200','399/1600'],'sharp_sub55_edge':str(edge),
            'terminal_triple_charge_bounds':bounds}


def report(arc,tree):
    arc.use_continuous=True
    arc.average=True
    price,counts,tickets=sieve.replay(arc,tree,REFINE)
    assert arc.gamma_bounds(tickets)==(arc.gamma_start,arc.gamma)
    assert price==CHARGE<sieve.UNIT
    assert counts['e_boxes_5'] and counts['e_boxes_6'] and counts['e_boxes_7']
    exponent=Fraction(arc.s,sieve.D)
    assert Fraction(21,40)<exponent<Fraction(2773,5000)
    rows,moments=buchstab.envelope()
    for i in range(len(rows)):
        left=right=None
        for j in range(i,len(rows)):
            x,y=rows[j]
            left=x if left is None else min(left,x)
            right=y if right is None else max(right,y)
            assert buchstab.range_bounds(64+i,64+j)==(left,right)
    metrics=audit_levels(arc,tickets)
    keys={k[1:] for k in tickets if k[0]=='coupled'}
    examples={}
    for row in ((23,34,64,129),(14,18,86,132),(12,12,19,74,133)):
        if lv.coupled(row,arc.t+2):
            examples[str(row)]=joint_export.runs(row,arc.t+2)
            keys.add(row)
    data=dict(parameters=list(SELECTED),scale=sieve.D,unit=sieve.UNIT,exponent=str(exponent),
              seed_parameters=list(SEED),reticketed_leaves=1053,
              cutoff=str(Fraction(arc.z,sieve.D)),root_charge=price,
              coarse_charge_without_extra_boxes=price+counts['applied_credit'],
              model_coefficient=str(Fraction(sieve.UNIT-price,2*sieve.UNIT)),
              refinement_threshold=REFINE,box_search=list(BOX_SEARCH),box_cap=BOX_CAP,
              counts=dict(counts),level_witnesses=metrics,bands=(arc.t+121)//120,
              power_max=12,group_mesh=lv.MULTI_STEP,balanced_strip=[arc.gamma_start,arc.gamma],
              obstructions=inner_examples(),example_duals=examples,buchstab=dict(rows=rows,moments=moments),
              target_trials=[dict(parameters=list(p),root_charge=c) for p,c in TRIALS.items()],
              formal_scope='finite arithmetic minorant and centered transfer with AP and Fourier inputs',
              tree=tree)
    return data,keys


def generated(arc,tree,keys):
    files=ex.level_files(arc)
    files.update(ex.tree_files(arc,tree,REFINE))
    files.update(joint_export.export(keys,arc.t+2))
    files['Parameters.lean']=ex.parameters(arc,REFINE)
    files['FastProfiles.lean']=ex.fast_profiles(arc)
    files['OmegaData.lean']=ex.omega_file()
    return files


def deliver(arc,tree,read_only):
    data,keys=report(arc,tree)
    pkg=ex.PKG/ex.NAME
    files=generated(arc,tree,keys)
    for name,src in files.items():
        if read_only:
            assert (pkg/name).read_text()==src,name
        else:
            store(pkg/name,src)
    for directory in ('Joint','Profiles','Tiles'):
        wanted={k for k in files if k.startswith(directory+'/')}
        actual={p.relative_to(pkg).as_posix() for p in (pkg/directory).glob('*.lean')}
        if not read_only:
            import re
            for old in actual-wanted:
                assert re.fullmatch(r'(Joint/J|Profiles/P|Tiles/T)[0-9]+\.lean',old)
                (pkg/old).unlink()
            actual=actual & wanted
        assert wanted==actual,(directory,actual-wanted,wanted-actual)
    assert json.loads((ex.PKG/'lake-manifest.json').read_text())['packages']==[]
    artifact=HERE/'results.json'
    if read_only:
        assert json.loads(artifact.read_text())==json.loads(json.dumps(data))
    else:
        store(artifact,json.dumps(data,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in data.items() if k in
                     ('exponent','root_charge','model_coefficient','counts','level_witnesses')},indent=2))


def main():
    if not __debug__:
        raise SystemExit('Use enabled assertions for verification.')
    parser=argparse.ArgumentParser(description=__doc__)
    actions=parser.add_mutually_exclusive_group(required=True)
    actions.add_argument('--regenerate',action='store_true')
    actions.add_argument('--verify',action='store_true')
    actions.add_argument('--target-trials',action='store_true')
    actions.add_argument('--fine-landmark',action='store_true',
                         help='check 11/20 with the selected outer and inner resolutions')
    args=parser.parse_args()
    if args.target_trials or args.fine_landmark:
        trials = [(FINE_LANDMARK,FINE_CHARGE)] if args.fine_landmark else TRIALS.items()
        for params,expect in trials:
            arc,tree=build_tree(params)
            price,counts,tickets=sieve.replay(arc,tree,REFINE)
            assert price==expect
            result=dict(parameters=params,root_charge=price,counts=counts)
            if args.fine_landmark:
                result['level_witnesses']=audit_levels(arc,tickets)
            print(json.dumps(result),flush=True)
    elif args.verify:
        arc=sieve.Arcs(*SELECTED[:2])
        deliver(arc,json.loads((HERE/'results.json').read_text())['tree'],True)
    else:
        arc,tree=build_tree(SELECTED)
        deliver(arc,tree,False)


if __name__=='__main__':
    main()
