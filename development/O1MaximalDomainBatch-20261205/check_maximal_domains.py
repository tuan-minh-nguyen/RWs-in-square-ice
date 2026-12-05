#!/usr/bin/env python3
from itertools import product
from random import Random

steps = ((1,0),(-1,0),(0,1),(0,-1))
def nbr(v):
    return {(v[0]+i,v[1]+j) for i,j in steps}
def conn(S):
    if not S: return False
    reached={next(iter(S))}
    q=list(reached)
    while q:
        v=q.pop()
        for w in (nbr(v)&S)-reached:
            reached.add(w);q.append(w)
    return reached==S
def reach(S,a):
    reached={a}; q=[a]
    while q:
        for w in (nbr(q.pop())&S)-reached:
            reached.add(w);q.append(w)
    return reached
def bd(S): return {v for v in S if nbr(v)-S}
def subsets(S):
    L=list(S)
    for mask in range(1<<len(L)):
        yield frozenset(v for i,v in enumerate(L) if mask>>i&1)
def diamond(r): return {(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if abs(x)+abs(y)<=r}
F=diamond(2); frame={(x,y) for x in range(-3,4) for y in range(-3,4)}; anchor=(3,3); root=(0,0)
even={v for v in F if sum(v)%2==0}; Evs=sorted(even)
def fill(U): return frozenset(frame-reach(frame-U,anchor))
D=[E for E in subsets(F) if root in E and conn(E) and conn(frame-E) and bd(E)<=even]
Dset=set(D); boundaries={E:bd(E) for E in D}
for E in D:
    for G in D:
        H=fill(E|G)
        assert H in Dset and E|G<=H
        assert boundaries[H]<=boundaries[E]|boundaries[G]
print(f"All {len(D)**2} filled-union pairs of {len(D)} admissible domains passed.")

def search(permitted,good,S):
    actual=[E for E in D if boundaries[E]<=permitted&good]
    initial=set(S); queries=[]
    while True:
        possible=[E for E in D if boundaries[E]<=permitted and not(boundaries[E]&S-good)]
        if not possible:
            assert not actual
            return queries
        E=max(possible,key=len)
        assert all(G<=E for G in possible)
        unknown=boundaries[E]-S
        if not unknown:
            assert E in actual and all(G<=E for G in actual)
            assert all(not (set(queries)&(G-boundaries[G])) for G in actual)
            return queries
        v=min(unknown)
        assert v in permitted and v not in S
        assert all(v not in G or v in boundaries[G] for G in actual)
        queries.append(v);S.add(v)
        assert len(queries)<=len(F-initial)

count=0; maximum=0
for states in product(range(3),repeat=len(Evs)):
    permitted={v for v,s in zip(Evs,states) if s!=0}
    good={v for v,s in zip(Evs,states) if s==2}
    q=search(permitted,good,set())
    count+=1;maximum=max(maximum,len(q))
print(f"All {count} ternary allowed/good boundary assignments passed exact search; max {maximum} queries.")
rng=Random(20261205)
for _ in range(2000):
    permitted={v for v in even if rng.randrange(2)}
    good={v for v in even if rng.randrange(2)}
    observed={v for v in F if rng.randrange(2)}
    search(permitted,good,observed)
print("2,000 initial-observation tests passed.")
# Exact fair-sign return witness: for each parity, the alternating path
# has return zero at the first even time after the outside count.
for j in range(1001):
    n=j+1+(j%2==0)
    assert j<n<=j+2 and n%2==0
    assert sum(1 if i%2==0 else -1 for i in range(n))==0
print("1,001 corrected return times checked (not a probability proof).")

# For every finite enclosed set containing the target, use its target
# component and fill it. The resulting boundary is a subset of the original
# boundary, even if the original enclosed set has disconnected parts.
count = 0
for U in subsets(F):
    if root not in U:
        continue
    C = reach(U, root)
    H = fill(C)
    assert C <= H <= F and conn(H) and conn(frame-H)
    assert bd(H) <= bd(C) <= bd(U)
    assert not (bd(H) & (C-bd(U)))
    if bd(U) <= even:
        assert H in Dset
    count += 1
print(f"{count:,} finite target-component and fill boundary checks passed.")
