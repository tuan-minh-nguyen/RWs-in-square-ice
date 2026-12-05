#!/usr/bin/env python3
"""Exact finite mathematical checks; not Lean verification."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations

def heights(vertices, M):
    adj = [[j for j,w in enumerate(vertices) if abs(v[0]-w[0])+abs(v[1]-w[1])==1] for v in vertices]
    out=[]
    def rec(h):
        i=len(h)
        if i==len(vertices):
            out.append(tuple(h)); return
        for a in range(-M,M+1):
            if (a-sum(vertices[i]))%2==0 and all(abs(a-h[j])==1 for j in adj[i] if j<i):
                rec(h+[a])
    rec([])
    return out,adj

def profile(h): return tuple(map(abs,h))
def components(x,adj):
    unseen={i for i,a in enumerate(x) if a>0}; n=0
    while unseen:
        n+=1; todo=[unseen.pop()]
        while todo:
            for j in adj[todo.pop()]:
                if j in unseen: unseen.remove(j); todo.append(j)
    return n

def dist(hs,v):
    return {a:F(n,len(hs)) for a,n in Counter(abs(h[v]) for h in hs).items()}

def quantile(p,q):
    l=sorted(p); r=sorted(q); i=j=0; a=p[l[0]]; b=q[r[0]]; out={}
    while i<len(l) and j<len(r):
        m=min(a,b)
        if m: out[l[i],r[j]]=m
        a-=m;b-=m
        if not a:
            i+=1
            if i<len(l): a=p[l[i]]
        if not b:
            j+=1
            if j<len(r): b=q[r[j]]
    assert i==len(l) and j==len(r)
    assert all(a<=b for a,b in out)
    assert all(sum(w for (x,y),w in out.items() if x==a)==p[a] for a in l)
    assert all(sum(w for (x,y),w in out.items() if y==b)==q[b] for b in r)
    return out

def run_check(vertices,M):
    hs,adj=heights(vertices,M); n=len(vertices); cnt=Counter(map(profile,hs)); pairs=0; comps=0
    for x,k in cnt.items():
        assert k==2**components(x,adj); comps+=1
    for m in range(n):
        for S in combinations(range(n),m):
            fibers=defaultdict(list)
            for h in hs: fibers[tuple(abs(h[v]) for v in S)].append(h)
            for a,b in product(fibers,repeat=2):
                if not all(x<=y for x,y in zip(a,b)): continue
                for v in set(range(n))-set(S):
                    p,q=dist(fibers[a],v),dist(fibers[b],v)
                    for k in range(M+1):
                        assert sum(p[x] for x in p if x<=k)>=sum(q[x] for x in q if x<=k)
                    quantile(p,q); pairs+=1
    # Start from charged ordered observations and select sites adaptively.
    v0=0; a,b=min(abs(h[v0]) for h in hs),max(abs(h[v0]) for h in hs)
    left=[h for h in hs if abs(h[v0])==a]; right=[h for h in hs if abs(h[v0])==b]
    states={( (v0,), (a,), (b,) ):F(1)}; stages=0
    def fibre(S,a): return [h for h in hs if tuple(abs(h[v]) for v in S)==a]
    for depth in range(n):
        ml=defaultdict(F); mr=defaultdict(F); new=defaultdict(F)
        for (S,a,b),w in states.items():
            L,R=fibre(S,a),fibre(S,b)
            for h in L: ml[h]+=w/len(L)
            for h in R: mr[h]+=w/len(R)
            free=sorted(set(range(n))-set(S))
            if not free or (len(S)>1 and (sum(a)+sum(b))%3==0):
                new[S,a,b]+=w; continue
            v=free[(sum(a)+sum(b))%len(free)]
            for (x,y),p in quantile(dist(L,v),dist(R,v)).items():
                new[S+(v,),a+(x,),b+(y,)]+=w*p
        assert dict(ml)=={h:F(1,len(left)) for h in left}
        assert dict(mr)=={h:F(1,len(right)) for h in right}
        assert sum(new.values())==1
        stages+=1; states=new
    print(f'{vertices}: {len(hs)} signed heights, {comps} profile counts, {pairs} exact ordered next-value checks, {stages} adaptive marginal checks, {len(states)} final histories')

if __name__=='__main__':
    run_check([(i,j) for i in range(2) for j in range(2)],3)
    run_check([(i,j) for i in range(3) for j in range(2)],3)
    hs,_=heights([(0,0),(1,0)],3)
    assert any(h[0]==0 for h in hs if abs(h[0])<=2)
    assert all(h[0]!=0 for h in hs if abs(h[0])==2)
    # A static ordered joint law can bias the individual posterior on revealing both values.
    J=[((a,b),(b-1,a-1)) for a,b in product((1,2),repeat=2)]
    assert all(all(x>=y for x,y in zip(H,L)) for H,L in J)
    assert {H[1] for H,L in J if H[0]==1}=={1,2}
    assert {H[1] for H,L in J if H[0]==1 and L[0]==0}=={1}
    print('Both counterexamples reproduced.')
