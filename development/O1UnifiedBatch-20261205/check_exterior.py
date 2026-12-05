#!/usr/bin/env python3
from itertools import product
from fractions import Fraction

def diamond(n):
    return {(x,y) for x in range(-n,n+1) for y in range(-n,n+1) if abs(x)+abs(y)<=n}
def radius(v): return abs(v[0])+abs(v[1])
def adj(v):
    x,y=v
    return [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]
def boundary(D): return {v for v in D if any(w not in D for w in adj(v))}
def edges(D): return [(v,w) for v in D for w in adj(v) if w in D and v<w]
def valid(D,h,H=0): return all(h[v]==H for v in boundary(D)) and all(abs(h[v]-h[w])==1 for v,w in edges(D))
def comps(D,a):
    left={v for v in D if a[v]>0}; n=0
    while left:
        todo=[left.pop()]; n+=1
        while todo:
            for w in adj(todo.pop()):
                if w in left: left.remove(w);todo.append(w)
    return n
E=diamond(2); D=diamond(6); B=boundary(E)
# Boundary absolute observations: two nonzero opposite vertices, all other
# boundary vertices zero. Exterior is connected through the radius-four ring.
base={v:(0 if radius(v) in (2,6) else 2 if radius(v)==4 else 1) for v in D}
base[(2,0)]=base[(-2,0)]=2
for v in E-B: base[v]=1 if radius(v)==1 else 0
profiles=[]
for z in [0,2]:
    a=base|{(0,0):z}
    assert all(abs(a[v]-a[w])==1 for v,w in edges(D))
    profiles.append(a)
weights=[2**comps(D,a) for a in profiles]
free=[2**comps(E,a) for a in profiles]
assert weights==[8,2] and free==[16,2]
assert Fraction(weights[1],sum(weights))==Fraction(1,5)
assert Fraction(free[1],sum(free))==Fraction(1,9)
print('Absolute exterior wiring: exact conditional probabilities 1/5 versus 1/9; PASS')
# Signed boundary conflict: the two opposite boundary points force adjacent
# interior odd values +1 and -1, forcing the centre to zero.
D4=diamond(4); h={v:0 for v in D4}
h[(2,0)]=2;h[(-2,0)]=-2
for v in D4:
    if radius(v)%2:
        ns=[h[w] for w in adj(v) if w in D4]
        vals=[z for z in [-1,1] if all(abs(z-y)==1 for y in ns)]
        assert vals; h[v]=vals[0]
assert valid(D4,h)
assert h[(1,0)]==1 and h[(-1,0)]==-1
possible=[z for z in [-2,0,2] if abs(z-1)==abs(z+1)==1]
assert possible==[0]
print('Signed exterior domination obstruction: actual radius-four extension; PASS')
# Enumerate the entire radius-two zero-boundary law.
small=[]
odd=sorted(v for v in E if radius(v)==1)
for signs in product([-1,1],repeat=len(odd)):
    for z in [-2,0,2]:
        x={v:0 for v in E}|dict(zip(odd,signs))|{(0,0):z}
        if valid(E,x): small.append(x)
assert len(small)==18
assert Fraction(sum(abs(x[(0,0)])==2 for x in small),len(small))==Fraction(1,9)
print('Zero-boundary smaller law has 18 signed heights; PASS')
# Verify the exact bijection on the entire padded radius-four carrier.
outerodd=sorted(v for v in D4-E if radius(v)%2)
EE=edges(D4); BB=boundary(D4); allv=sorted(D4); seen=set()
for x in small:
    for signs in product([-1,1],repeat=len(outerodd)):
        y={v:0 for v in D4-E}|dict(zip(outerodd,signs))|x
        assert all(y[v]==0 for v in BB)
        assert all(abs(y[v]-y[w])==1 for v,w in EE)
        assert all(abs(y[v])==radius(v)%2 for v in (D4-E)|B)
        assert {v:y[v] for v in E}==x
        assert tuple(y[v] for v in outerodd)==signs
        seen.add(tuple(y[v] for v in allv))
assert len(seen)==18*2**len(outerodd)==73728
print(f'Padding: {len(seen)} distinct heights, exact constant multiplicity {2**len(outerodd)}; PASS')
# Test signed splicing at level six: nested tent on diamond radius ten.
D10=diamond(10); E2=diamond(2); ext={v:min(6+abs(radius(v)-2),10-radius(v)) for v in D10}
assert valid(D10,ext)
assert all(ext[v]==6 for v in B)
for x in small:
    y=ext|{v:z+6 for v,z in x.items()}
    assert valid(D10,y)
    assert all(y[v]==ext[v] for v in (D10-E2)|B)
    assert {v:y[v]-6 for v in E2}==x
    assert all(y[v]%3==x[v]%3 for v in E2)
print('Signed splice: all 18 normalized interiors at level six; PASS')
# Explore only from revealed nonzero-mod-six sites. A genuine separating
# boundary cannot be crossed, even though some boundary sites can be hidden.
for x in small:
    y=ext|{v:z+6 for v,z in x.items()}
    S=set(D10-E2)
    while True:
        nxt={w for v in S if y[v]%6 for w in adj(v) if w in D10-S}
        if not nxt: break
        S|=nxt
        assert not (S & (E2-B))
    assert not (S & (E2-B))
print('Outside exploration: 18 actual nested level-boundary examples; PASS')
