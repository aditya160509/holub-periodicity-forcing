"""Smallest words a^i bb a^k b a^l (three b's) whose status is not settled by the
manuscript's unconditional results. Encodes each theorem's hypotheses literally."""
from math import gcd
FAM={(0,1):7,(0,2):7,(0,3):12,(0,4):18,(0,5):22,(0,6):22,(1,1):7,(1,2):7,(1,3):13,
     (2,1):7,(2,2):7,(2,3):7,(2,4):7,(3,1):11,(3,2):7,(4,1):11}
def status(i,k,l):
    S=i+k+l
    # known nonforcing (equality words): B, C, D, sporadic 0010, CK length-5 words abbba, bbaab
    if (k,l)==(0,0) or (i,k)==(0,0) and l>0: return 'eq'          # B: a^m bbb, bbb a^m
    if k==l==i>0: return 'eq'                                     # C (n,0,n,n)
    if l==0 and k==2*i and i>0: return 'eq'                       # D (n,0,2n,0)
    if (i,k,l) in [(0,1,0),(1,0,1),(0,2,0)]: return 'eq'          # 0010, abbba, bbaab (CK)
    if S==0: return 'eq'
    if k==0: return 'pf' if i+l>=3 else 'eq?'                     # Hadravova-Holub a^i b^3 a^l
    if i==0 and l==0: return 'pf' if k>=3 else 'eq?'              # HH b^2 a^k b
    if max(i,k,l)<=6: return 'pf'                                 # paper: settled through exponent 6
    if l==0 and i>=1 and k!=2*i: return 'pf'                      # Thm 22(1)
    if i==0 and l>=1 and k>2*l: return 'pf'                       # Thm 22(2)
    if min(i,k,l)>=1 and 2*k>i+l and i+k>2*l: return 'pf'         # Thm 22(3)
    if min(i,k,l)>=1 and k>=2 and i+k>2*l and 2*k+2*l>i: return 'pf'  # Thm 22(4)
    if min(i,k,l)>=1 and i>2*(k+l): return 'pf'                   # leftdom
    if k==1 and l>=1 and i in (2*l,2*l+1): return 'pf'            # kone
    if i<k and l==2*k-i: return 'pf'                              # rightray
    if (i,k)==(0,l) or (i,l)==(k,0) or (i==2*k and k==l): return 'pf'  # rays
    if S%3==0:                                                    # balanced prefix (j=0)
        m=S//3
        if i==m or i<=2*m<=i+k: return 'pf'
    if i+k<2*l:
        if i<k==l: return 'pf'                                    # diagonal
        if 2*i>k+l: return 'pf'                                   # upper band
        if 2*k-i-l>=3: return 'pf'                                # seam + divisibility lemma
        c=i+l-2; m=i+l-2*k
        if c>0 and m!=0 and abs(m)<=c+1:
            a=min(3*i,S); b=3*k+min(0,2*m); s=3*k+max(m,2*m)
            if c*(a+b-s)>=3*(c+1): return 'pf'                    # windows
        if 2*i<=k+l and m!=0 and c>=abs(m) and c>=1:
            a=k+l-2*i; g=2*l-i-k; s=S; eta=2*i+2*l-k; g0=gcd(s,eta)
            if (eta-3-g0)*c>=3:
                if m>0 and (3*k>=g or 3*(k-1)>=a) and min(s,3*k,eta)>=g-g0: return 'pf'
                if m<0 and 3*(k-1)>=a and min(s,3*k,eta)>=a-g0: return 'pf'
    if (i,k) in FAM and l>=FAM[(i,k)]: return 'pf'
    return 'OPEN'
opens=sorted((i+k+l,i,k,l) for i in range(40) for k in range(40) for l in range(40)
             if i+k+l<=40 and status(i,k,l)=='OPEN')
for S,i,k,l in opens[:15]: print(S+3,(i,0,k,l),'a'*i+'bb'+'a'*k+'b'+'a'*l)
print('count S<=20:',sum(1 for o in opens if o[0]<=20))
