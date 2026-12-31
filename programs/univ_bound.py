"""Verify the exclusion of all primitive rational radices U/V with U >= 5.

Run with Python 3.9+ and standard library only. All calculations use integers.
The analytic bounds and the last two h=3 cases are proved in the paper.
"""
if not __debug__:
    raise RuntimeError('Run the verifier without optimization so assertions are enabled.')
from math import gcd,isqrt,lcm,prod
from functools import lru_cache
cache=lru_cache(None)

@cache
def div(n):
    return [j for j in range(1,n+1) if n%j==0]

@cache
def mu(n):
    return 1 if n==1 else -sum(mu(k) for k in div(n)[:-1])

def sf(n):
    for k in range(2,isqrt(n)+1):
        while n%(k*k)==0:n//=k*k
    return n

def disc(d):return d if d%4==1 else 4*d

@cache
def symbol(a,n):
    if gcd(a,n)>1:return 0
    if n%2==0:
        return (1 if a%8 in (1,7) else -1)*symbol(a,n//2)
    s=1
    while n!=1:
        a%=n
        while a%2==0:
            a//=2
            if n%8 in (3,5):s=-s
        if n%4==a%4==3:s=-s
        a,n=n,a
    return s

@cache
def ram(n,k):
    return sum(d*mu(n//d) for d in div(gcd(n,k)))

@cache
def gauss(D,L,k):
    T=L//D
    return sum(e*mu(T//e)*symbol(D,T//e)*symbol(D,k//e) for e in div(gcd(k,T)))

# Newton sums for the two integral polynomials with roots sqrt(UV) eta.

def halven(U,V,D,n):
    f=ph[n];uv=U*V;s=isqrt(uv*D)
    assert s*s==uv*D
    a=[0]+[uv**(k//2)*(ram(n,k//2) if k%2==0 else s*gauss(D,n if n%2 else 2*n,k)//(1 if n%2 else 2)) for k in range(1,f+1)]
    P=[1]
    for k in range(1,f+1):
        u=-sum(a[j]*P[k-j] for j in range(1,k+1))
        assert u%k==0
        P.append(u//k)
    P1=sum(p*V**(f-k) for k,p in enumerate(P))
    P2=sum(p*(-V)**(f-k) for k,p in enumerate(P))
    assert P1%V**(f//2)==P2%V**(f//2)==0
    return P1//V**(f//2),P2//V**(f//2)

def hom(U,V,n):
    return prod(U**d-V**d for d in div(n) if mu(n//d)==1)//prod(U**d-V**d for d in div(n) if mu(n//d)==-1)

def norms(U,V,D,n):
    T=hom(U,V,n)
    if issplit(D,n):
        x,y=halven(U,V,D,n)
        assert x>0 and y>0 and x*y==T,(U,V,D,n,x,y,T)
        return (x,y)
    return (T,)

def issplit(D,n):
    return (n if n%2 else 2*n)%D==0 and (n%2 or n%D!=0)

def C(U,V):
    k=((2*U-1)//(U-V)).bit_length()
    return max(4,(32*(7*k+5)+149)//150)

# For phi(n) >= 512 the lower norm bound already exceeds the sieve cutoff.
mx=2*512**2
ph=list(range(mx+1))
for p in range(2,mx+1):
    if ph[p]==p:
        for k in range(p,mx+1,p):ph[k]-=ph[k]//p
possible=[n for n in range(3,mx+1) if ph[n]<512 and 5**(ph[n]//2)<n*n*120*4**(ph[n]//2)]
assert len(possible)==282 and max(possible)==630
print('Initial angular orders',len(possible),'maximum',max(possible))

# For U >= 512 only squarefree classes 2 and 3 remain.

def pairs():
    for U in range(5,8192):
        a=sf(U)
        if U<512:vs=range(1,U)
        else:vs=[d*j*j for d in (2,3) for j in range(1,isqrt((U-1)//d)+1)]+[j*j for j in range(1,isqrt(U-1)+1)] if a in (1,2,3) else []
        for V in vs:
            if gcd(U,V)!=1:continue
            d=a*sf(V)
            if d==1 or U>=512 and d not in (2,3):continue
            yield U,V,disc(d)

# Include even the nonprimitive nonsquares. In particular the test q>n

# proves that no orbit with q=1 was discarded by the product bound.

def get():
    rows=[]
    for U,V,D in pairs():
        c=C(U,V);cand=[]
        for n,f in candns[U]:
            if not issplit(D,n) and U**f>=n*n*4*c*4**f:continue
            for T in norms(U,V,D,n):
                q=T//gcd(T,n)
                assert q>n, (U,V,n,T,q)
                if q<n*4*c:cand.append((n,q))
        if cand:rows.append((U,V,D,c,cand))
    return rows
candns=[[(n,ph[n]) for n in possible if U**(ph[n]//2)<n*n*4*C(U,U-1)*4**(ph[n]//2)] for U in range(8192)]
rows=get()
assert len(rows)==216 and max(x[0] for x in rows)==972
assert max(n for U,V,D,c,ns in rows for n,q in ns)==30
print('Pairs with admissible orders >=3',len(rows),'maximum U',972,'maximum n',30)

def primitive(a,b):
    for e in range(2,a.bit_length()+1):
        for u in range(2,isqrt(a)+1):
            if u**e>a:break
            if u**e==a and any(v**e==b for v in range(1,u)):return False
    return True

def oddpart(n):return n//(n&-n)

def copart(n,h):
    while (g:=gcd(n,h))>1:n//=g
    return n

def only2():
    for U in range(5,512):
        for V in range(1,U):
            if U+V>=16*C(U,V) or gcd(U,V)!=1 or not primitive(U,V):continue
            D=disc(sf(U)*sf(V))
            m=(U+V)//gcd(4,U+V)
            for h in range(m,4*C(U,V),m):
                if h%2 and (U+V)%8==0:continue
                if h>=copart(4,h)*C(U,V):continue
                yield U,V,D,h,2

# Enumerate all subsets. A subset containing comparable orders causes

# no loss, since only the actual maximal orders are needed for coverage.

def many():
    for U,V,D,c,ns in rows:
        if not primitive(U,V):continue
        found=set()
        def rec(d,E,i):
            if d>=2*E*c:return
            if d!=1:
                for h in range(d,2*E*c,d):
                    if h>=copart(2*E,h)*c:continue
                    found.add(h)
            for j in range(i,len(ns)):
                n,q=ns[j]
                rec(d*q,lcm(E,n),j+1)
        rec(1,2,0)
        for h in sorted(found):
            E=lcm(2,*(n for n,q in ns if not h%q))
            yield U,V,D,h,E

# Descend through all divisors, allowing interference from larger orders.

def allowed(U,V,D,h,E):
    ok=[]
    for n in div(E)[::-1]:
        ts=norms(U,V,D,n) if n>=3 else [U+V if n==2 else U-V]
        for j,T in enumerate(ts):
            q=T//gcd(n,T) if n>=3 else oddpart(T)
            for N,idx in ok:
                if N>n and N%n==0:q=copart(q,N//n)
            if h%q==0:ok.append((n,j))
    return ok
xs=list(only2())
ys=list(many())
assert len(xs)==249 and len(ys)==237
assert all(allowed(*triple) for triple in xs+ys)
print('Largest order 2, count, maximum U, maximum h',len(xs),max(u for u,v,d,h,e in xs),max(h for u,v,d,h,e in xs))
print('Larger orders, count, maximum U, maximum h',len(ys),max(u for u,v,d,h,e in ys),max(h for u,v,d,h,e in ys))

# Twice the k-th power sum over all allowed phases, divided by sqrt(D)

# for odd k. The symbol D denotes the positive fundamental discriminant.

def Sval(D,s,k):
    ans=0
    for n,j in s:
        if not issplit(D,n):
            if k%2==0:ans+=4*ram(n,k//2)
        else:
            if k%2==0:ans+=2*ram(n,k//2)
            else:ans+=(1-2*j)*(2*gauss(D,n,k) if n%2 else gauss(D,2*n,k))
    return ans

def floor_root(U,V,h,R):
    # Binary search using upward-rounded products, then verify by two integer powers.
    T=2**64;A=R*T
    a,b=0,R
    while b-a>1:
        y=(a+b)//2
        r,s,m=A,y*T,2*h
        while m:
            if m&1:r=(r*s+A-1)//A
            s=(s*s+A-1)//A
            m//=2
        if r*U<=V*A:a=y
        else:b=y
    assert U*a**(2*h)<=V*R**(2*h)<U*(a+2)**(2*h)
    return a

def exact(U,V,D,h,E):
    supp=allowed(U,V,D,h,E)
    N=2*h*E
    M=2*E
    z=[Sval(D,supp,k) for k in range(M)]
    d=z[0]//2
    assert d>0
    assert h>=2 and N%4==0
    # Every exact row, scaled by Q, lies in the integer intervals below.
    Q=1<<128
    R=Q<<96
    y=floor_root(U,V,h,R)
    k=1
    while U**k<2*V**k:k+=1
    L=2*h*k*136
    assert ((2*L*L+L)*(isqrt(D)+1)+L)*Q<R
    # R-scale lower bounds on the logarithmic sums in positive residues.
    F=[0]*N
    w=R
    for m in range(1,L+1):
        w=w*y//R
        F[m%N]+=w//m
    zz=isqrt(D*R*R)
    f=[[(F[i]+F[-i])*Q//R,(F[i]+F[-i])*zz*Q//(R*R)] for i in range(N)]
    # Interval row elimination. Each stored pivot row has nominal scale Q.
    piv=[]
    for t in range(1,N//2+1):
        if gcd(t,N)>1:continue
        choices=[symbol(D,t)] if N%D==0 else [1,-1]
        for sg in choices:
            row=[0]*d
            for j in range(M):
                s=f[(t*(1+h*j))%N]
                factor=sg if j%2 else 1
                for a in range(d):
                    v=(a-j)%M
                    row[a]+=s[v%2]*z[v]*factor
            err=8*d*M
            for b,v,r in piv:
                u=row[b]
                err=2*err+1+((abs(u)+err)*r+Q-1)//Q
                for a in range(d):row[a]-=u*v[a]//Q
            b=max(range(d),key=lambda a:abs(row[a]))
            p=abs(row[b])
            if p>err*10000:
                piv.append((b,[x*Q//row[b] for x in row],1+(2*Q*err+p-err-1)//(p-err)))
                if len(piv)==d:return None
    return len(piv),d,supp
exc2=[(x,r) for x in xs if (r:=exact(*x))]
exc3=[(x,r) for x in ys if (r:=exact(*x))]
assert not exc3 and exc2==[((5,1,5,3,2),(3,4,[(2,0),(1,0)])),((7,5,140,3,2),(3,4,[(2,0),(1,0)]))]
print('All rank certificates pass, except for the two analytic cases')
for (U,V,D,h,E),info in exc2:
    assert h==3 and E==2 and 12%D!=0
    ell=((U-V)&-(U-V)).bit_length()-1
    k=((U+V)&-(U+V)).bit_length()-1
    assert ell+k>abs(ell-k)
    print('Analytic case U V h l k',U,V,h,ell,k)
print('Other primitive rational radices verified.')

