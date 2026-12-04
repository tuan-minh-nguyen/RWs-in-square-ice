"""Finite deterministic checks of the cross-potential argument; not Lean verification."""
from collections import deque
from random import Random
import json

DIRS = ((1,0),(-1,0),(0,1),(0,-1))
DIAGS = ((1,1),(-1,1),(1,-1),(-1,-1))


def check(h):
    V = set(h)
    odd = {p for p in V if sum(p)%2}
    ev = {p for p in V if not sum(p)%2}
    sigma = {p:(-1 if (h[p]//2)%2 else 1) for p in ev}
    adj = {p: [(p[0]+a,p[1]+b) for a,b in DIRS if (p[0]+a,p[1]+b) in V] for p in V}
    assert all(abs(h[p]-h[q])==1 for p in V for q in adj[p])
    comps = []
    seen = set()
    for r in sorted(odd):
        if r in seen: continue
        c = {r}; stack = [r]; seen.add(r)
        while stack:
            p = stack.pop()
            for a,b in DIAGS:
                q = (p[0]+a,p[1]+b)
                if q not in odd or q in seen: continue
                if sigma[(p[0]+a,p[1])] != sigma[(p[0],p[1]+b)]:
                    seen.add(q); c.add(q); stack.append(q)
        comps.append(c)
    anchor = min(ev)
    potential=[]; fills=[]; reps=[]; stars=[]; signs=[]
    for c in comps:
        r=min(c); reps.append(r)
        def increment(p,q):
            if p in ev: return sigma[p] if q in c else 0
            return -sigma[q] if p in c else 0
        chi={anchor:0}; queue=deque([anchor])
        while queue:
            p=queue.popleft()
            for q in adj[p]:
                val=chi[p]+increment(p,q)
                if q in chi: assert chi[q]==val
                else: chi[q]=val; queue.append(q)
        e={anchor}; queue=deque([anchor])
        while queue:
            p=queue.popleft()
            for q in adj[p]:
                if q not in e and increment(p,q)==0:
                    e.add(q); queue.append(q)
        f=V-e; k=chi[r]
        assert k in (-1,1) and c<=f
        assert all(val in (0,k,2*k) for val in chi.values())
        assert all(chi[p] in (0,2*k) for p in ev)
        assert all(chi[p]==0 for p in e)
        potential.append(chi); fills.append(f); signs.append(k)
        stars.append(c|{q for p in c for q in adj[p]})
    counts={'configurations':1,'components':len(comps),'active_pairs':0,'same_sign_active_pairs':0,'consecutive_pairs':0,'max_active_depth':0,'cross_nonzero_pairs':0}
    for i,c in enumerate(comps):
        ci=potential[i]
        for j,d in enumerate(comps):
            if i==j: continue
            val=ci[reps[j]]
            assert all(ci[z]==val for z in stars[j])
            if val:
                counts['cross_nonzero_pairs']+=1
                assert fills[j]<fills[i]
                assert potential[j][reps[i]]==0
    for x in V:
        active=[i for i,chi in enumerate(potential) if chi[x]]
        active.sort(key=lambda i:len(fills[i]))
        counts['max_active_depth']=max(counts['max_active_depth'],len(active))
        for k,i in enumerate(active):
            for j in active[k+1:]:
                counts['active_pairs']+=1
                counts['same_sign_active_pairs']+=int(signs[i]==signs[j])
                assert fills[i]<fills[j]
                assert potential[j][reps[i]]==potential[j][x]!=0
                assert potential[i][reps[j]]==0
        for i,j in zip(active,active[1:]):
            counts['consecutive_pairs']+=1
            assert signs[i]==-signs[j]
    return counts


def sample(L, rng, steps):
    h={(i,j):(i+j)%2 for i in range(-L-2,L+3) for j in range(-L-2,L+3)}
    for _ in range(steps):
        x,y=rng.randrange(-L+1,L),rng.randrange(-L+1,L)
        v=[h[x+a,y+b] for a,b in DIRS]
        if len(set(v))==1: h[x,y]=v[0]+rng.choice((-1,1))
    origin=h[0,0]
    return {p:v-origin for p,v in h.items()}


def tent(L,H):
    h={(i,j):max(H-abs(i)-abs(j),(i+j)%2) for i in range(-L,L+1) for j in range(-L,L+1)}
    return {p:v-H for p,v in h.items()}

if __name__=='__main__':
    rng=Random(12304)
    total={}
    cases=[sample(7,rng,6000) for _ in range(12)] + [tent(12,H) for H in (4,8,10,12)]
    for h in cases:
        result=check(h)
        for key,v in result.items():
            total[key]=max(total.get(key,0),v) if key=='max_active_depth' else total.get(key,0)+v
    print(json.dumps(total,indent=2))
