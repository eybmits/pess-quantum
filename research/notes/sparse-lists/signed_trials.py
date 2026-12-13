"""Small signed-list tests using two independent generators. Python 3.9+.
The trial uses a cap on each entire row, as allowed in Section 1.
Small moduli include 1 so that even very small cases exercise cancellations.
"""
from itertools import product, combinations
from math import comb
from random import Random
from list_check import labels, roles

def leaves(w,caps):
    n=len(w)
    def row(J,s):
        return tuple(s if i in J else 0 for i in range(n))
    def anchors(A,s):
        return [row(J,s) for k in range(len(A)+1) for J in combinations(A,k)]
    def extras(B,k):
        for d in range(k+1):
            for J in combinations(B,d):
                for v in product((-1,1), repeat=d):
                    m=dict(zip(J,v))
                    yield tuple(m.get(i,0) for i in range(n))
    for j,((A,B),k) in enumerate(zip(roles(n),caps)):
        s=1 if j<4 else -1
        D=sum(comb(len(B),i)*(2**i) for i in range(k+1))
        l=min(len(A),(len(A)+D.bit_length())//2)
        left=anchors(A[:l],s)
        right=[tuple(a+b for a,b in zip(u,v)) for u in anchors(A[l:],s) for v in extras(B,k)]
        for sub in [left,right]:
            yield [(sum(x*y for x,y in zip(w,v)),(v,)) for v in sub]

def merge(L,R,p,target,first=False):
    keyL=lambda x:x%p if p else x
    keyR=lambda x:(target-x)%p if p else -x
    L=sorted(L,key=lambda v:keyL(v[0]))
    R=sorted(R,key=lambda v:keyR(v[0]))
    start=0
    for y,Y in R:
        while start<len(L) and keyL(L[start][0])<keyR(y):
            start+=1
        i=start
        while i<len(L) and keyL(L[i][0])==keyR(y):
            x,X=L[i]
            rows=(tuple(a+b for a,b in zip(X[0],Y[0])),) if first else X+Y
            yield x+y,rows
            i+=1

def tree(w,caps,ps,labs):
    L=list(leaves(w,caps))
    for j,(p,lab) in enumerate(zip(ps,labs)):
        L=[list(merge(L[2*i],L[2*i+1],p,t,j==0)) for i,t in enumerate(lab)]
    matched=[rows for v,rows in merge(L[0],L[1],0,0) if v==0]
    assert len(set(matched))==len(matched)
    return set(matched)

def direct(w,caps,ps,labs):
    lists=[]
    for j,k in enumerate(caps):
        s=1 if j<4 else -1
        A=[i for i in range(len(w)) if j in (i%4,4+((i+i//4)%4))]
        rows=[]
        for v in product((-1,0,1),repeat=len(w)):
            if any(v[i]==-s for i in A):continue
            if sum(x!=0 for i,x in enumerate(v) if i not in A)>k:continue
            rows.append((v,sum(x*y for x,y in zip(w,v))))
        lists.append(rows)
    via=set()
    cnt=0
    for raw in product(*lists):
        cnt+=1
        if sum(x[1] for x in raw):continue
        for d,p,lab in zip((1,2,4),ps,labs):
            if any(sum(x[1] for x in raw[i*d:(i+1)*d])%p!=t for i,t in enumerate(lab)):break
        else:via.add(tuple(x[0] for x in raw))
    return via,cnt

def trials():
    rng=Random(92591)
    cases=tested=equal=valid=opposites=0
    for w in [[1,1,1],[1,2,3],[2,4,5,7],[1,2,4,7],[1,2,3,5,9]]:
        for selected in [(0,1),(3,6)]:
            caps=[int(j in selected) for j in range(8)]
            for ps in ((1,1,1),(1,3,1),(2,1,3),(3,5,7)):
                labs=[labels(p,m,rng) for p,m in zip(ps,(8,4,2))]
                result=tree(w,caps,ps,labs)
                brute,count=direct(w,caps,ps,labs)
                assert result==brute
                tested+=count;cases+=1;equal+=len(result)
                for X in result:
                    d=[sum(v) for v in zip(*X)]
                    if not any(d) or max(map(abs,d))>1:continue
                    a=[i for i,t in enumerate(d) if t==1]
                    b=[i for i,t in enumerate(d) if t==-1]
                    assert a and b and sum(w[i] for i in a)==sum(w[i] for i in b)
                    valid+=1
                    opposites+=any(X[0][i]!=0 and X[0][i]==-X[1][i]
                                   for i in range(len(w)) if i%4 not in (0,1))
    assert 0<opposites<valid<equal
    print('signed cases',cases,'assignments',tested,'matches',equal,'nonzero valid',valid,
          'with opposite extras in first pair',opposites)

def pair_test():
    # Reconstruct a pair solely from its sum and the ambiguity data in Section 7B.
    n=5
    count=0
    for X in product((-1,0,1),repeat=2*n):
        a,b=X[:n],X[n:]
        s=[x+y for x,y in zip(a,b)]
        split=[int(a[i]!=0) for i,v in enumerate(s) if abs(v)==1]
        opp={i:a[i] for i,v in enumerate(s) if v==0 and a[i]}
        assert len(split)+2*len(opp)<=sum(map(abs,X))
        it=iter(split)
        u=tuple(v//2 if abs(v)==2 else v*next(it) if v else opp.get(i,0)
                for i,v in enumerate(s))
        assert u==a and tuple(v-x for v,x in zip(s,u))==b
        count+=1
    print('signed pair reconstructions',count)
if __name__=='__main__':
    pair_test()
    trials()
