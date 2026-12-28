"""Independent finite check via coefficient vectors and all seeds in small bases."""
from itertools import product
import json
from pathlib import Path
c=json.loads(Path(__file__).with_name('certificate.json').read_text())
def require(ok):
    if not ok: raise ValueError("failed comparison")
def coeff(k,t):
    rows=[tuple(int(i==j) for i in range(k)) for j in range(k)]
    for i in range(t):
        rows.append(tuple(map(sum,zip(*rows[-k:]))))
    return rows[k:]
for b,kmax,M in [(2,11,4),(3,8,5),(10,5,7)]:
    hits=[]
    for k in range(2,kmax+1):
        W=coeff(k,2*(b**k).bit_length()+3)
        # Adjacent coefficient differences constitute the penalty for
        # increasing an earlier digit when total digit sum is unchanged.
        for row in W:
            N=row[-1]
            penalty=[N-x for x in row]
            require(all(x>=sum(penalty[i+1:]) for i,x in enumerate(penalty)))
            require(max(row)<=2*min(row))
        for i in range(len(W)-M):
            require(min(W[i+M])>=b*max(W[i]))
        require(min(W[-1])>=b**k)
        keys=set()
        for ds in product(range(b),repeat=k):
            if ds[0]==0:continue
            n=0
            for d in ds:n=b*n+d
            for j,w in enumerate(W,1):
                s=sum(map(int.__mul__,ds,w))
                if s>=n:
                    if s==n:
                        key=(tuple(x//2 for x in ds),sum(ds),j%M)
                        require(key not in keys)
                        keys.add(key);hits.append(n)
                    break
    if b==10: require(hits==c['decimal_prefix_through_99999'])
    print('base',b,'through',kmax,'digits, hits',len(hits))
