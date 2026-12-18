"""Finite checks for Exact alphabet spectra for undirected guessing games.
Python 3.9+ standard library. No randomness, data files or remote services.
"""
from itertools import combinations, product
from functools import reduce

def require(condition, context):
    if not condition:
        raise ValueError(context)

def verify(q):
    # Digits a+p*b stand for a+b*i. i^2=i+1 for q=4, i^2=-1 for q=9.
    p = {4:2, 9:3}.get(q,q)
    K = range(q)
    def add(x,y):
        return (x%p+y%p)%p + p*((x//p+y//p)%p)
    def mul(x,y):
        b,a = divmod(x,p)
        d,c = divmod(y,p)
        return (a*c + {4:1,9:-1}.get(q,0)*b*d)%p + p*((b*c+a*d+(q==4)*b*d)%p)
    def dot(u,v):
        return reduce(add,(mul(x,y) for x,y in zip(u,v)),0)
    for a in range(1,q):
        require(len({mul(a,b) for b in K}) == q, (q,a))
    if q==4:
        V = [a+(1^a[0]^a[1]^a[2],) for a in product(K,repeat=3)]
    else:
        V = [u for u in product(K,repeat=3) if dot(u,u) and next(x for x in u if x)==1]
    P = range(len(V))
    H = [{j for j in P if not dot(v,V[j])} for v in V]
    lines = {(i,j):set.intersection(*(H[k] for k in H[i]&H[j]))
             for i in P for j in H[i] if i<j and H[i]&H[j]}
    require((len(V),len(lines))=={4:(64,480),5:(25,60),7:(49,168),9:(81,360)}[q],q)
    def full(points):
        # Process each new point once. A pair is examined when its later
        # endpoint is processed, if not already examined earlier.
        active = set(points)
        todo = list(active)
        while todo:
            i = todo.pop()
            for j in list(H[i]&active):
                common = H[i]&H[j]
                for k in common&active:
                    if q!=4 or common&H[k]&active:
                        return True
                if common:
                    new = lines[min(i,j),max(i,j)]-active
                    active.update(new)
                    todo.extend(new)
        return False
    for x,y in product(P,repeat=2):
        if x!=y:
            require(any(y not in H[u] and full(H[u]|{y}) for u in H[x]), (q,x,y))
    if q==4:
        for i,j in combinations(P,2):
            require(full(H[i]|H[j]), ('union',i,j))
    print('PASS',q,len(P)*(len(P)-1),'ordered pairs,',2016 if q==4 else 0,'union tests')
    if q not in (5,9):
        return
    frame = {5:((0,1,1),(1,0,1),(2,2,0)),9:((0,5,6),(5,0,6),(4,4,2))}[q]
    def point(u):
        return tuple(dot(u,v) for v in zip(*frame))
    def retained(u):
        v = point(u)
        return dot(v,v)!=0
    require(len({point(u) for u in product(K,repeat=3)})==q**3,'basis')
    for a,b in product(K,repeat=2):
        if a or b:
            for u in [(a,b,0),(a,0,b),(0,a,b),(a,b,add(a,b))]+([(a,b,b)] if q==9 else []):
                require(retained(u),('line',u))
    for axis in frame:
        require(all(dot(axis,u) or dot(u,u) for u in product(K,repeat=3) if any(u)),axis)
    require(retained((1,1,1)),'R')
    if q==5:
        for a,b in [(1,2),(1,3),(3,3),(3,4),(4,3)]:
            require(retained((1,a,b)),(a,b))
    else:
        a = 1
        seen = set()
        for _ in range(8):
            seen.add(a)
            require(retained((1,a,mul(5,a))),a)
            a = mul(5,a)
        require(len(seen)==8 and a==1,'generator')
    print('PASS frame',q)

def parameters():
    for q,e,skip,pairs in [
        (11,1,5,[(2,6),(1,2),(2,3),(1,6),(1,4),(4,6),(2,9),(3,5)]),
        (13,2,8,[(1,7),(1,10),(2,6),(4,6),(3,4),(3,9),(1,3),(2,9),(1,4),(1,2)])]:
        require((-e)%q not in {x*x%q for x in range(q)},e)
        zs = [z for z in range(1,q-1) if z!=skip]
        require(len(pairs)==len(zs),q)
        for z,(a,b) in zip(zs,pairs):
            require(all((1+k*e*r*r)%q for k in (1,1+z) for r in (a,b)),z)
            require(((1+e*a*a)*(1+e*b*b)+z*e*a*b*(1+e*a*b))%q==0,z)
        print('PASS parameter table',q)

if __name__=='__main__':
    for order in (4,5,7,9):
        verify(order)
    parameters()
