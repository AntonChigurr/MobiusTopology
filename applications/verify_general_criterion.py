"""Finite certificate checks for the girth >= 5 application; stdlib only."""
from itertools import combinations
from math import comb

def verify(m, edges):
    V=set(range(m)); edges={frozenset(e) for e in edges}
    full=(1<<m)-1
    def mask(s): return sum(1<<v for v in s)
    def adjacent(u,v): return frozenset((u,v)) in edges
    N={u:{v for v in V if adjacent(u,v)} for u in V}
    if any(adjacent(v,w) for u in V for v,w in combinations(N[u],2)): return None
    if any(len(N[u]&N[v])>1 for u,v in combinations(V,2)): return None
    triples=[t for t in combinations(V,3) if sum(adjacent(u,v) for u,v in combinations(t,2))>=2]
    if len(triples)==comb(m,3): return None
    bad=[mask(t) for t in combinations(V,3) if t not in triples]
    K={s for s in range(full+1) if any(s&b==0 for b in bad)}
    D={s for s in range(full+1) if full^s not in K}
    def collapse(C,l,h):
        assert l in C and h in C and h.bit_count()==l.bit_count()+1
        assert {s for s in C if s!=l and s&l==l}=={h}
        C.remove(l); C.remove(h)
    for t in triples:
        endpoints=[u for u in t if sum(adjacent(u,v) for v in t)==1]
        collapse(D,mask(endpoints),mask(t))
    H={frozenset(e) for e in combinations(V,2) if mask(e) in D}
    assert D=={0}|{1<<v for v in V}|{mask(e) for e in H}
    a=0; visited={a}; queue=[a]; parents={}; T=set()
    for u in queue:
        for v in sorted(V-visited):
            e=frozenset((u,v))
            if e in H:
                visited.add(v); queue.append(v); parents[v]=u; T.add(e)
    assert visited==V
    J={s for s in range(full+1) if full^s not in D}
    for u in queue[1:]:
        p=parents[u]
        if p!=a: collapse(J,full^mask((a,u,p)),full^mask((a,u)))
    for e in combinations(V-{a},2):
        if frozenset(e) not in H: collapse(J,full^mask((a,*e)),full^mask(e))
    C={s for s in range(full+1) if (s&~(1<<a)).bit_count()<=m-4}
    critical={full^mask((a,*e)) for e in H-T}
    assert J==C|critical
    r=comb(m,2)-sum(comb(len(N[u]),2) for u in V)-m+1
    assert len(critical)==r
    return r

if __name__=='__main__':
    for m in (5,6):
        possible=list(combinations(range(m),2)); count=0
        for s in range(1<<len(possible)):
            r=verify(m,[e for i,e in enumerate(possible) if s>>i&1])
            if r is not None: count+=1
        print(f'm={m}: {count} eligible labeled graphs, all certificates PASS')
    petersen=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]
    assert verify(10,petersen)==6
    print('Petersen: r=6; certificate PASS')
