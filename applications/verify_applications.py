"""Definition-based checks and explicit dual collapse replay; Python 3, stdlib only."""
from itertools import combinations
from math import comb


def check(n):
    m = 2*n
    V = set(range(m))
    full = (1 << m)-1
    def mask(xs):
        return sum(1 << x for x in set(xs))
    def adj(x,y):
        return (y-x)%m in (1,m-1,n)
    def connected(t):
        return sum(adj(x,y) for x,y in combinations(t,2)) >= 2
    triples = [t for t in combinations(range(m),3) if not connected(t)]
    facets = [full ^ mask(t) for t in triples]
    # Enumerate subfaces of each facet, independent of the dual classification.
    K = set()
    for f in facets:
        s = f
        while True:
            K.add(s)
            if not s: break
            s = (s-1)&f
    D = {s for s in range(full+1) if full^s not in K}
    b = [sum(s.bit_count()==j for s in D) for j in range(m+1)]
    assert b == [1,m,comb(m,2),6*n,n]+[0]*(m-4)
    a = [sum(s.bit_count()==j for s in K) for j in range(m+1)]
    assert a == [comb(m,j)-b[m-j] for j in range(m+1)]
    assert len(facets)==comb(m,3)-6*n
    assert len(K)==2**m-(2*n*n+8*n+1)
    def P(c): return mask([(c-1)%m,c,(c+1)%m])
    def L(c): return mask([(c-1)%m,c,(c+n)%m])
    def R(c): return mask([c,(c+1)%m,(c+n)%m])
    A = list(range(1,n+1)); B = [0]+list(range(n+1,m))
    schedule = [(L(i+1),mask([i,i+1,i+n,(i+n+1)%m])) for i in range(n)]
    schedule += [(mask([(c-1)%m,(c+1)%m]),P(c)) for c in A]
    schedule += [(mask([c,c+1]),R(c)) for c in range(1,n)]
    schedule += [(mask([0,n+1]),R(n))]
    schedule += [(mask([(c-1)%m,(c+1)%m]),P(c)) for c in B]
    schedule += [(mask([n,n+1] if c==n+1 else [(c-1)%m,(c+n)%m]),L(c)) for c in B]
    schedule += [(mask([0,1] if c==0 else [(c+1)%m,(c+n)%m]),R(c)) for c in B]
    H = D.copy()
    for idx,(lower,upper) in enumerate(schedule):
        assert lower in H and upper in H and lower & upper == lower, (n,idx,lower,upper)
        assert upper.bit_count()==lower.bit_count()+1
        assert {s for s in H if s!=lower and s&lower==lower}=={upper}
        H.remove(lower); H.remove(upper)
    assert len(schedule)==6*n
    def deleted(u,v):
        return (v-u in (2,m-2) or (v-u==1 and u<=n)
                or (v-u==n-1 and 2<=u<=n)
                or (v-u==n+1 and u<n-1) or (u==0 and v==n-1))
    edges = [(u,v) for u,v in combinations(range(m),2) if not deleted(u,v)]
    assert H == {0}|{1<<v for v in V}|{mask(e) for e in edges}
    reached={0}
    while True:
        new=reached|{v for u,v in edges if u in reached}|{u for u,v in edges if v in reached}
        if new==reached: break
        reached=new
    assert reached==V
    r=2*n*n-8*n+1
    assert len(edges)-m+1==r
    result='not computed'
    if n<=6:
        # rank of boundary C_i -> C_(i-1) over F_2 using bit vectors
        groups=[sorted(s for s in K if s.bit_count()==j) for j in range(1,m+1)]
        ranks=[0]*(m+1)
        for i in range(1,m):
            row={s:j for j,s in enumerate(groups[i-1])}
            pivots={}
            for s in groups[i]:
                col=0
                for v in V:
                    if s&(1<<v): col ^= 1<<row[s^(1<<v)]
                while col:
                    p=col.bit_length()-1
                    if p not in pivots:
                        pivots[p]=col; break
                    col ^= pivots[p]
            ranks[i]=len(pivots)
        betti=[len(groups[i])-ranks[i]-ranks[i+1]-(i==0) for i in range(m)]
        assert betti==[r if i==m-4 else 0 for i in range(m)]
        result=str({i:b for i,b in enumerate(betti) if b})
    print(f'n={n}: K={len(K)}, D={len(D)}, pairs={len(schedule)}, edges={len(edges)}, r={r}, reduced F2 Betti={result}; PASS')

if __name__=='__main__':
    for n in range(4,9): check(n)
