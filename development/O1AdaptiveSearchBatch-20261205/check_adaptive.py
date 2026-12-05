#!/usr/bin/env python3
"""Exact finite regression of ordered maximal-domain exploration and splicing.
No claim of Lean elaboration or of a general probability estimate is made.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product

root=(0,0)
def nbr(v):
    x,y=v
    return {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
def diamond(n): return frozenset((x,y) for x in range(-n,n+1) for y in range(-n,n+1) if abs(x)+abs(y)<=n)
def rad(v): return abs(v[0])+abs(v[1])
def bd(E): return frozenset(v for v in E if nbr(v)-E)
def reach(E,v):
    seen={v}; todo=[v]
    while todo:
        for w in nbr(todo.pop()) & E - seen:
            seen.add(w);todo.append(w)
    return seen
D=diamond(4); F=diamond(2); B=bd(F); inner=F-B
frame=frozenset(product(range(-5,6),repeat=2))
V=sorted(D); idx={v:i for i,v in enumerate(V)}
edges=[(idx[v],idx[w]) for v in D for w in nbr(v)&D if v<w]
Flist=sorted(F); Bl=sorted(B)
candidates=[]
for mask in range(1<<len(Flist)):
    E=frozenset(v for i,v in enumerate(Flist) if mask>>i&1)
    if root not in E or reach(E,root)!=E: continue
    if reach(frame-E,(-5,-5))!=frame-E: continue
    if any(rad(v)%2 for v in bd(E)): continue
    candidates.append((E,bd(E)))
assert len(candidates)==16

@lru_cache(None)
def components(a):
    unseen={v for v in D if a[idx[v]]>0}; cs=[]
    while unseen:
        C=reach(unseen,next(iter(unseen)))
        cs.append(frozenset(C));unseen-=C
    return tuple(cs)

def profiles(bound):
    outside={v:rad(v)%2 for v in D-inner}
    outside.update(dict(zip(Bl,bound)))
    I=sorted(inner)
    ranges=[range(rad(v)%2,5-rad(v),2) for v in I]
    ans={}
    for vals in product(*ranges):
        a=outside|dict(zip(I,vals)); t=tuple(a[v] for v in V)
        if all(abs(t[i]-t[j])==1 for i,j in edges): ans[t]=2**len(components(t))
    total=sum(ans.values());assert total>0
    return {x:Q(w,total) for x,w in ans.items()}

def possible(S, h, allow, cap=F):
    es=[(E,C) for E,C in candidates if E<=cap and C<=allow and all(h[v]==0 for v in C&S)]
    if not es: return None
    E,C=max(es,key=lambda ec:len(ec[0]));assert all(G<=E for G,_ in es)
    return E,C

def restriction(a,S): return {v:a[idx[v]] for v in S}
def fibre(q,v):
    out=defaultdict(dict)
    for x,w in q.items(): out[x[idx[v]]][x]=w
    mass={z:sum(sub.values()) for z,sub in out.items()}
    return mass,{z:{x:w/mass[z] for x,w in sub.items()} for z,sub in out.items()}

def quantile(p,q):
    lo=Q(0)
    for a,pa in sorted(p.items()):
        hi=Q(0)
        for b,qb in sorted(q.items()):
            w=max(Q(0),min(lo+pa,hi+qb)-max(lo,hi))
            if w:
                assert a<=b
                yield a,b,w
            hi+=qb
        lo+=pa

@lru_cache(None)
def interiors(E):
    C=bd(E); I=sorted(E-C)
    vals=[]
    for ns in product(*(range(-4+(rad(v)%2),5,2) for v in I)):
        h={v:0 for v in C}|dict(zip(I,ns))
        if all(abs(h[v]-h[w])==1 for v in E for w in nbr(v)&E): vals.append(h)
    return vals

def signed_exterior(a,R,alternating):
    h={v:0 for v in R}
    for i,C in enumerate(components(a)):
        sig=-1 if alternating and i%2 else 1
        for v in C&R: h[v]=sig*a[idx[v]]
    return h

def count_signed(q,ext):
    ans=0
    for a in q:
        if any(a[idx[v]]!=abs(z) for v,z in ext.items()): continue
        free=0; valid=True
        for C in components(a):
            s={1 if ext[v]>0 else -1 for v in C&ext.keys()}
            if len(s)>1: valid=False;break
            if not s: free+=1
        if valid: ans+=2**free
    return ans

checks=defaultdict(int)
lo0=profiles((0,)*len(Bl))
all_high={}; all_reconstructed=defaultdict(Q); total_high=0
for bound in product((0,2),repeat=len(Bl)):
    hi0=profiles(bound); checks['initial pairs']+=1
    raw={x:2**len(components(x)) for x in hi0}
    assert not (raw.keys() & all_high.keys())
    all_high.update(raw); record_mass=sum(raw.values()); total_high+=record_mass
    lo_total=defaultdict(Q); hi_total=defaultdict(Q)
    def terminal(S,lo,hi,mass,E,success):
        checks['charged terminal histories']+=1
        for q,acc in [(lo,lo_total),(hi,hi_total)]:
            for a,w in q.items(): acc[a]+=mass*w
        if E is None: return
        C=bd(E)
        assert C<=S
        assert not ((S-B)&(E-C))
        for a in hi:
            assert all(a[idx[v]]==0 for v in C)
        if success:
            assert root in E-C
            for a in lo: assert all(a[idx[v]]==0 for v in C)
        # Complete the lower search on its own field on failure of first attempt.
        for q,domain in [(hi,E),(lo,E)]:
            for a in q:
                g=domain
                if q is lo and not success:
                    cand=possible(F,restriction(a,F),F,cap=E)
                    if cand is None: continue
                    g=cand[0]
                c=bd(g); assert not ((S-B)&(g-c))
                if any(a[idx[v]]!=0 for v in c): continue
                R=D-(g-c)
                for altern in (False,True):
                    ext=signed_exterior(a,R,altern)
                    ins=interiors(g)
                    assert count_signed(q,ext)==len(ins)
                    for k in ins:
                        h=ext|k
                        assert all(abs(h[V[i]]-h[V[j]])==1 for i,j in edges)
                        assert tuple(abs(h[v]) for v in V) in q
                        if q is hi or not success:
                            acap=F if q is hi else E
                            ap=F-{root} if q is hi and success else F
                            selected=possible(F,{v:abs(h[v]) for v in F},ap,cap=acap)
                            assert selected is not None and selected[0]==g
                            checks['stable maximal-domain splices']+=1
                    checks['signed exterior fibre identities']+=1
    def visit(S,lo,hi,mass,attempt):
        checks['charged histories']+=1
        high=restriction(next(iter(hi)),S)
        assert all(restriction(a,S)==high for a in hi)
        low=restriction(next(iter(lo)),S)
        assert all(restriction(a,S)==low for a in lo)
        assert all(low[v]<=high[v] for v in S)
        allow=F-{root} if attempt else F
        found=possible(S,high,allow)
        if found is None:
            if attempt:
                assert root not in S
                return visit(S,lo,hi,mass,False)
            return terminal(S,lo,hi,mass,None,False)
        E,C=found
        unknown=C-S
        if not unknown:
            return terminal(S,lo,hi,mass,E,attempt)
        v=min(unknown)
        if attempt: assert v!=root
        for a in hi:
            act=possible(F,restriction(a,F),allow)
            if act: assert v not in act[0]-act[1]
        p,ql=fibre(lo,v);q,qh=fibre(hi,v)
        for x,y,w in quantile(p,q):
            checks['ordered positive transitions']+=1
            visit(S|{v},ql[x],qh[y],mass*w,attempt)
    visit(B,lo0,hi0,Q(1),True)
    assert dict(lo_total)==lo0 and dict(hi_total)==hi0
    checks['exact reconstructed marginal pairs']+=1
    for x,w in hi_total.items(): all_reconstructed[x]+=record_mass*w
assert dict(all_reconstructed)==all_high
print(f'Complete high law: {len(all_high)} absolute profiles, {total_high:,} signed heights, exact exterior mixture')
for k,v in checks.items(): print(f'{k}: {v}')
print('All exact rational and signed-fibre checks passed; not Lean verification.')
