"""Check local algebraic implications of the proof and the small-case data.
This is not a formal verification of the universal quantifiers."""
import json
from pathlib import Path
def read():return json.loads(Path(__file__).with_name('certificate.json').read_text())
def check(p):
    if not p: raise ValueError('incorrect proof data')
def algebra(c):
    check(c['scope']=='base b >= 2, k >= 2. At most M*(k+1)*ceil(b/2)^k when F_(M+1)>=2b')
    check(c['instances']==[[2,4,1],[3,5,2],[10,7,5]])
    g=c['growth']
    check(len(g)==8 and g[:2]==[1,1] and all(a+b==d for a,b,d in zip(g,g[1:],g[2:])))
    w,f=c['pair_width'],c['same_sum_comparison_factor']
    check(w==2 and f==2)
    for b,m,q in c['instances']:
        check(g[m]>=b*f and max(i//w for i in range(b))+1==q<b)
        check(all(abs(i-j)<=1 for i in range(b) for j in range(b) if i//w==j//w))
    # Columns are coefficients of constant and variable respectively.
    # D'=2D-delta, D=-1-h, h>=0 and delta=-1+u, u>=0.
    # -(D'-D)=h+u, so a gap persists. Check on a basis.
    r=c['residuals']
    check(r['after_first_difference']==[2*0-1,0])
    p,q=r['persistence']
    check(p>=0 and q>=0)
    for h,u in ((0,0),(1,0),(0,1)):
        D=-1-h
        check(D-(2*D-(-1+u))==p*h+q*u)
    # If t>=2 then S + sum_{i=2}^{t-1} S*2^(i-2) = S*2^(t-2).
    # For normalized S=1 and z=2^(t-2), check the two affine expressions.
    a,b=r['lower_initial']; p,q=r['upper_initial']
    for z in (1,2):
        check(a+b*(z-1)==z and p*z+q==2*z)
    check(c['decimal_prefix_through_99999']==sorted(set(c['decimal_prefix_through_99999'])))
def hits():
    for n in range(10,100000):
        w=list(map(int,str(n)))
        t=1
        while sum(w)<n:
            w=w[1:]+[sum(w)]
            t+=1
        if sum(w)==n: yield n
if __name__=='__main__':
    c=read();algebra(c);check(list(hits())==c['decimal_prefix_through_99999'])
    print('local algebra OK; decimal < 100000:',len(c['decimal_prefix_through_99999']))
