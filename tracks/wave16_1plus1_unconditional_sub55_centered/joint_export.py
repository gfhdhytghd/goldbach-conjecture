"""Export only tuple keys occurring in the tree. Each key has a kernel proof."""
import large_values as lv
from lean_export import source


def runs(key,tau):
    totals=[0]
    for x in key:
        totals += [v+240*x for v in totals]
    cap=(tau//60+1)*60
    prof=[lv.profile(min(v,cap),tau) for v in totals]
    laws=lv.covers(len(key))
    gain=[tuple(sum(prof[m][i] for m in masks)>den*lv.RATIO for i in range(len(prof[0])))
          for den,masks in laws]
    pos=0
    path=[]
    while pos<len(prof[0]):
        def stop(i):
            j=pos
            while j<len(prof[0]) and gain[i][j]:j+=1
            return j
        end,i=max((stop(i),-i) for i in range(len(laws)))
        assert end>pos
        den,masks=laws[-i]
        assert all(sum((m>>k)&1 for m in masks)==den for k in range(len(key)))
        path.append((end,den,masks))
        pos=end
    return path


def keyval(row):
    acc=1
    for x in row:acc=257*acc+x
    return acc


def export(keys,tau):
    rows=sorted(set(keys),key=keyval)
    files={}
    allnames=[]
    # Long lists of declarations produce unnecessary elaboration overhead.
    for i in range(0,len(rows),18):
        group=rows[i:i+18]
        lines=[]
        for k in group:
            schedule=runs(k,tau)
            run='['+','.join(f'⟨{stop},⟨{d},{list(m)}⟩⟩' for stop,d,m in schedule)+']'
            lines.append(f'def row{keyval(k)} : Checked := ⟨{list(k)}, {run}, by decide +kernel⟩')
        name=f'Joint.J{i//18:03d}'
        files[name.replace('.','/')+'.lean']=source(['CoupledCore'],'Coupled',lines)
        allnames.append(name)
    def tree(rs):
        if not rs:return 'none'
        if len(rs)==1:
            key=keyval(rs[0])
            return f'(if i=={key} then some row{key} else none)'
        split=len(rs)//2
        return f'(if i<{keyval(rs[split])} then {tree(rs[:split])} else {tree(rs[split:])})'
    body=['def lookup (i : Nat) : Option Checked := '+(tree(rows) if rows else 'if i==0 then none else none'),
          'def accepts (knots : List Nat) : Bool :=',
          '  match lookup (key knots) with | some t => knots==t.knots | none => false',
          'theorem accepts_checked {knots : List Nat} (ok : accepts knots=true) :',
          '    ∃ t : Checked, knots=t.knots := by',
          '  unfold accepts at ok','  split at ok','  next t _ => exact ⟨t, of_decide_eq_true (by simpa using ok)⟩',
          '  next => contradiction']
    files['CoupledLookup.lean']=source(allnames or ['CoupledCore'],'Coupled',body)
    return files
