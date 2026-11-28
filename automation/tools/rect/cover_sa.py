# Search for a cover of the target-colour entries by k monochromatic rectangles (simulated annealing over maximal rectangles).
# usage: python3 cover_sa.py <desk.json> <k> <seed> <iters>   (finding a cover with k <= K refutes a negated desk row)
# maximal rectangles are enumerated over subsets of the smaller side (fine up to ~25 rows/cols).
import sys, json, re, math, time, random
import numpy as np
d=json.load(open(sys.argv[1])); st=d['gap']['statement'] if 'gap' in d else d['statement']
k=int(sys.argv[2]); seed=int(sys.argv[3]); iters=int(sys.argv[4]); T0=1.0
R,C=map(int,re.search(r'Finset \(Fin (\d+)\) × Finset \(Fin (\d+)\)',st).groups())
rows=[int(x) for x in re.search(r'\(\[([0-9, ]+)\] : List ℕ\)',st).group(1).split(',')]
col=re.search(r'testBit j\.val = (true|false)\)',st).group(1)=='true'
T=[[1 if (((rows[i]>>j)&1 if i<len(rows) else 0)==1)==col else 0 for j in range(C)] for i in range(R)]
tr=R>C
A=T if not tr else [[T[i][j] for i in range(R)] for j in range(C)]
n,m=len(A),len(A[0])
bad=[sum((1-A[i][j])<<i for i in range(n)) for j in range(m)]
good=[sum(A[i][j]<<i for i in range(n)) for j in range(m)]
FULL=(1<<n)-1; CH=1<<min(n,21); rects=[]
for s in range(1,1<<n,CH):
    P=np.arange(s,min(s+CH,1<<n),dtype=np.int64)
    Q=np.zeros(len(P),dtype=np.int64); cl=np.full(len(P),FULL,dtype=np.int64)
    for j in range(m):
        ok=(P&bad[j])==0
        Q|=np.where(ok,1<<j,0); cl&=np.where(ok,good[j],FULL)
    mx=(P==cl)&(Q>0)
    rects+=list(zip(P[mx].tolist(),Q[mx].tolist()))
zid={}
for i in range(n):
    for j in range(m):
        if A[i][j]: zid[(i,j)]=len(zid)
cells=[np.array([zid[(i,j)] for i in range(n) if P>>i&1 for j in range(m) if Q>>j&1],dtype=np.int32) for P,Q in rects]
inv=[[] for _ in zid]
for r,c in enumerate(cells):
    for z in c: inv[z].append(r)
print('maximal rectangles',len(rects),'entries',len(zid),flush=True)
rng=random.Random(seed); NZ=len(zid)
cnt=np.zeros(NZ,dtype=np.int32); cur=[rng.randrange(len(rects)) for _ in range(k)]
for r in cur: cnt[cells[r]]+=1
unc=int((cnt==0).sum()); best=unc
for it in range(iters):
    Tt=T0*(1-it/iters)+0.05
    zs=np.nonzero(cnt==0)[0]
    if len(zs)==0: break
    z=int(zs[rng.randrange(len(zs))]); r=inv[z][rng.randrange(len(inv[z]))]
    cr=cells[r]; gain=int((cnt[cr]==0).sum()); cnt[cr]+=1
    losses=[int((cnt[cells[q]]==1).sum()) for q in cur]
    mn=min(losses); j=rng.choice([t for t in range(k) if losses[t]==mn]); delta=losses[j]-gain
    if delta<=0 or rng.random()<math.exp(-delta/Tt):
        cnt[cells[cur[j]]]-=1; cur[j]=r; unc+=delta; best=min(best,unc)
    else: cnt[cr]-=1
    if it%100000==0: print(it,unc,best,flush=True)
if unc==0:
    out=[]
    for r in cur:
        P,Q=rects[r]; Pi=[i for i in range(n) if P>>i&1]; Qj=[j for j in range(m) if Q>>j&1]
        out.append((Pi,Qj) if not tr else (Qj,Pi))
    print('COVER',k,out)
else: print('no cover found; best uncovered',best)
