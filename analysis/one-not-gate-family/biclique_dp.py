"""biclique_dp.py <edge list as 0,3,1,4,...> -- exact minimum AND/OR fan-in-two circuit over all-1 biclique
terms for the edge function of a graph, with a verification of the built circuit on all 2**V inputs.

A term is (P, L): the AND of (OR of the vertices in P) and (OR of the vertices in L); it is usable only if every
cross pair is an edge (all-1 biclique).  Cost is (|P|-1) + (|L|-1) + 1 gates, and the terms are chained with ORs by a
Dijkstra over covered-edge masks.  The result is an upper bound that is exact inside the biclique-DNF class, which is
where every "one NOT gate" unit of the L-meta family lives (see README.md).

History: the gate-wire numbering and the verification loop were hardcoded to 8 vertices until 2026-11-29; both now use
V from the edge list, so 11-vertex graphs are verified on all 2048 inputs instead of the first 256.
"""
import itertools, sys, heapq
EP=[int(x) for x in sys.argv[1].split(',')]
E=[(min(EP[2*i],EP[2*i+1]),max(EP[2*i],EP[2*i+1])) for i in range(len(EP)//2)]
ES=set(E); idx={e:i for i,e in enumerate(E)}; NE=len(E); FULL=(1<<NE)-1
V=1+max(max(e) for e in E)
cands={}
for a in range(1,V+1):
    for b in range(a,V+1):
        for P in itertools.combinations(range(V),a):
            for L in itertools.combinations(range(V),b):
                if set(P)&set(L): continue
                if all((min(p,l),max(p,l)) in ES for p in P for l in L):
                    cov=0
                    for p in P:
                        for l in L: cov|=1<<idx[(min(p,l),max(p,l))]
                    cost=(a-1)+(b-1)+1
                    if cov not in cands or cost<cands[cov][0]: cands[cov]=(cost,(P,L))
items=sorted(cands.items(), key=lambda kv:(kv[1][0], -bin(kv[0]).count('1')))
keep=[]
for cov,(cost,pl) in items:
    if any((cov|c2)==c2 and k2<=cost and (c2!=cov or k2<cost) for c2,(k2,_) in keep): continue
    keep.append((cov,(cost,pl)))
dist={0:(0,[])}; pq=[(0,0)]
best=None
while pq:
    d,mask=heapq.heappop(pq)
    if dist.get(mask,(None,))[0]!=d: continue
    if mask==FULL: best=dist[mask]; break
    for cov,(cost,pl) in keep:
        if cov & ~mask == 0: continue
        nm=mask|cov; nd=d+cost+1
        if nm not in dist or nd<dist[nm][0]:
            dist[nm]=(nd, dist[mask][1]+[pl]); heapq.heappush(pq,(nd,nm))
terms=best[1]
def build(terms):
    g=[]
    def add(op,ins):
        g.append((op,ins)); return V+len(g)-1
    tg=[]
    for P,L in terms:
        cur=P[0]
        for p in P[1:]: cur=add('or',[cur,p])
        cur2=L[0]
        for l in L[1:]: cur2=add('or',[cur2,l])
        tg.append(add('and',[cur,cur2]))
    cur=tg[0]
    for t in tg[1:]: cur=add('or',[cur,t])
    return g,cur
g,o=build(terms)
def ev(gg,oo,x):
    w=list(x)
    for op,ins in gg:
        vals=[w[i] if i<len(w) else False for i in ins]
        w.append(all(vals) if op=='and' else any(vals))
    return w[oo] if oo<len(w) else False
f=lambda S: any((min(u,v),max(u,v)) in ES for u in S for v in S if u!=v)
bad=[r for r in range(1<<V) if ev(g,o,[bool((r>>i)&1) for i in range(V)]) != f({i for i in range(V) if (r>>i)&1})]
print("terms:",terms)
print("size:",len(g),"mismatches:",len(bad),"fan-in ok:",all(len(i)<=2 for _,i in g))
