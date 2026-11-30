"""Reprice the existing subdivision with the continuous balanced strip."""
import arithmetic_search as ar
import sieve


def improve(arc, tree, inner, threshold):
    arc.use_continuous=True
    search=ar.Search(arc,inner)
    def visit(t,a,b,w):
        kind=t[0]
        if kind=='f':
            h=w//2
            for child,(i,j) in zip(t[1:],((0,0),(0,h),(h,0),(h,h))):
                visit(child,a+i,b+j,h)
            return
        if kind in ('o','d'):return
        xs=[(a,a+w),(b,b+w)]
        direct=search.find(xs,b+w)
        if direct:
            t[:]=['d',direct]
            return
        choices=[t.copy()]
        if kind=='e':
            updated=search.expand(a,b,w)
            if updated is not None:choices.append(updated)
        else:
            expanded=search.expand(a,b,w)
            if expanded is not None:choices.append(expanded)
            choices.append(search.recover(a,b,w))
        t[:]=min((sieve.local_cost(arc,x,a,b,w,refine_above=threshold),x) for x in choices)[1]
    visit(tree,arc.z,arc.z,sieve.ROOT)
