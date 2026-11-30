"""Retest a fixed geometric tree after lowering its window by one grid unit."""
import arithmetic_search
import sieve
import slabs


def lower_window(tree, arc, inner, threshold):
    arc.use_continuous=arc.average=True
    search=arithmetic_search.Search(arc,inner)
    changed=0

    def visit(node,a,b,w):
        nonlocal changed
        if node[0]=='f':
            h=w//2
            for child,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h))):
                visit(child,a+i,b+j,h)
            return
        base,boxes=(node[1],node[2]) if node[0]=='x' else (node,[])
        try:
            sieve.check_leaf(arc,base,a,b,w,None)
            if boxes:slabs.verify(arc,base,a,b,w,boxes,None)
            return
        except AssertionError:
            changed+=1

        direct=search.find([(a,a+w),(b,b+w)],b+w)
        if direct:
            node[:]=['d',direct]
            return
        choices=[['p'],search.recover(a,b,w),base]
        expanded=search.expand(a,b,w)
        if expanded is not None:choices.append(expanded)
        proposals=[]
        for candidate in choices:
            try:
                sieve.check_leaf(arc,candidate,a,b,w,None)
            except AssertionError:
                continue
            extra=[]
            if b+w<=a and 2*(a+w)<sieve.D and a+w+2*(b+w)<sieve.D:
                extra=slabs.find_boxes(arc,candidate,a,b,w,240,4)
            credit=slabs.verify(arc,candidate,a,b,w,extra,None) if extra else 0
            price=max(0,sieve.local_cost(arc,candidate,a,b,w,refine_above=threshold)-credit)
            proposals.append((price,len(extra),['x',candidate.copy(),extra] if extra else candidate.copy()))
        node[:]=min(proposals)[2]

    visit(tree,arc.z,arc.z,sieve.ROOT)
    return changed
