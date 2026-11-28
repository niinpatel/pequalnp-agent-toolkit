# Rectangle-cover desk rows: analyze a statement of the form
#   [not] exists L : List (Finset (Fin R) x Finset (Fin C)), L.length <= K and all rects monochromatic (testBit = c) and cover all c-entries
# usage: PYTHONPATH=$PNP_PYLIB python3 analyze.py <desk.json> [--sa-seconds N]
# prints: #target entries, max monochromatic rectangle area (exact, enumerates subsets of the smaller side, <= 2^26),
#         area lower bound ceil(#entries/maxarea), whether a fooling set of size K+1 exists (SAT), and SA cover search results.
import sys, json, re, math, time, random
import os; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('..',)]
from pnp_config import PYLIB
sys.path.insert(0, PYLIB)
import numpy as np
d=json.load(open(sys.argv[1]))
st=d['gap']['statement'] if 'gap' in d else d['statement']
R,C=map(int,re.search(r'Finset \(Fin (\d+)\) × Finset \(Fin (\d+)\)',st).groups())
K=int(re.search(r'L\.length ≤ (\d+)',st).group(1))
rows=[int(x) for x in re.search(r'\(\[([0-9, ]+)\] : List ℕ\)',st).group(1).split(',')]
col=re.search(r'testBit j\.val = (true|false)\)',st).group(1)=='true'
neg=st.strip().lstrip('(').startswith('¬')
M=[[(rows[i]>>j)&1 if i<len(rows) else 0 for j in range(C)] for i in range(R)]
T=[[1 if (M[i][j]==1)==col else 0 for j in range(C)] for i in range(R)]   # target entries
Z=[(i,j) for i in range(R) for j in range(C) if T[i][j]]
print('dims',R,C,'K',K,'colour',int(col),'negated',neg,'target entries',len(Z))
# max area: enumerate subsets of the smaller side
tr = R>C
A=[[T[i][j] for j in range(C)] for i in range(R)] if not tr else [[T[i][j] for i in range(R)] for j in range(C)]
n,m=len(A),len(A[0])
bad=[sum((1-A[i][j])<<i for i in range(n)) for j in range(m)]   # column j cannot be used if subset meets bad[j]
best=0; FULL=(1<<n)-1; CH=1<<min(n,21)
pc=np.array([bin(i).count('1') for i in range(1<<13)],dtype=np.int64)
for s in range(0,1<<n,CH):
    P=np.arange(s,min(s+CH,1<<n),dtype=np.int64)
    q=np.zeros(len(P),dtype=np.int64)
    for j in range(m): q+=((P&bad[j])==0)
    a=(pc[P&8191]+pc[(P>>13)&8191]+pc[(P>>26)&8191])*q
    best=max(best,int(a.max()))
print('max rectangle area',best,'area bound >=',-(-len(Z)//best),'(need',K+1,')')
# fooling set of size K+1
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
v={z:k+1 for k,z in enumerate(Z)}
cl=[]
for a in range(len(Z)):
    i,j=Z[a]
    for b in range(a+1,len(Z)):
        i2,j2=Z[b]
        if T[i][j2] and T[i2][j]: cl.append([-v[Z[a]],-v[Z[b]]])
enc=CardEnc.atleast(lits=list(v.values()),bound=K+1,top_id=len(Z),encoding=EncType.seqcounter)
s=Solver(name='cadical195',bootstrap_with=cl+enc.clauses)
t=time.time(); r=s.solve()
print('fooling set of size',K+1,':',r,round(time.time()-t,1),'s')
if r:
    mod=set(x for x in s.get_model() if x>0)
    print('FOOLING',[z for z in Z if v[z] in mod])
