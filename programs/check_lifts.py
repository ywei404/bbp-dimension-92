"""Checks for the cubic lifts in Section 19, using only the Python standard library."""
from fractions import Fraction as F
from pathlib import Path
import csv,sys,json
from cubic_verify import coeff,atan_bound
if not __debug__:raise RuntimeError('Use Python with assertions enabled.')
root=Path(__file__).resolve().parent
data=json.loads((root/'catalogue.json').read_text(encoding='utf8'))
assert len(data)==104 and len(set(r['id'] for r in data))==104
def row(s):
    R=next(r for r in data if r['id']==('R21' if s==1 else 'R22'))
    assert R['base']=='-1024' and R['length']==60 and R['h']=='3/512'
    a=dict(R['terms'])
    return [F(3,512)*a.get(j,0) for j in range(1,61)]
def norm_trig(s,j,sine):
    if (j-2*s)%3:return F(0)
    # sin(pi*j/4) or cos(pi*j/4), times 2^((2*s-j)/6).
    l=(2*s-j)//3
    k=j if sine else j+2
    if k%2:return F(2)**((l-1)//2)*(1 if k%8<4 else -1)
    return F(2)**(l//2)*[0,1,0,-1][(k//2)%4]
def old(s,j):
    return norm_trig(s,j,True)*(6-15*(j%5==0))
def shifted(s,j):
    a=row(s)
    k=j+30
    return 32*F(-1,1024)**((k-1)//60)*a[(k-1)%60]*(F(232,9) if j%5==0 else F(-16,3))
def small(s,k):
    if (k-s)%3:return F(0)
    return F(2)**((s-k)//3)*[ -136,28,-24,28 ][k%4]
def compare():
    for s in (1,2):
        a=row(s)
        assert all(old(s,j)==a[j-1] for j in range(1,61))
        v=[shifted(s,j) for j in range(1,61)]
        c=[small(s,k) for k in range(1,13)]
        print('s =',s,'; B (60):',[(j,str(b)) for j,b in enumerate(v,1) if b])
        print('s =',s,'; D (12):',[(j,str(d)) for j,d in enumerate(c,1) if d])
        assert sum(bool(b) for b in v)==15 and sum(bool(d) for d in c)==4
        for j in range(1,241):
            assert shifted(s,j)==norm_trig(s,j,False)*(32+200*(j%5==0))
            assert old(s,j+60)==-old(s,j)/1024 and shifted(s,j+60)==-shifted(s,j)/1024
            assert small(s,j+12)==small(s,j)/16
            assert coeff(j,s)==shifted(s,j)+(4*small(s,j//2) if j%2==0 else 0)
            # The angular derivative divided by j, after normalization.
            derivative=norm_trig(s,j,True)*(-32+80*(j%5==0))
            assert derivative==F(-16,3)*old(s,j)
        print('All signed periods, angular derivatives and coefficient identities passed.')
def enclose(B,N,terms,p,digits=108):
    # Exact fixed point. Every floor loses <1 unit before rescaling.
    scale=10**(digits+15)
    q=1
    n=0
    A=sum(abs(a) for _,a in terms)
    total=loss=0
    while abs(q)<scale*A:
        for j,a in terms:
            total+=a*scale*q.denominator//(q.numerator*(N*n+j)**p)
            loss+=1
        q*=B
        n+=1
    tail=F(A,1)/abs(q)/(1-1/abs(B))
    return F(total,scale)-tail,F(total+loss,scale)+tail
def screen():
    # Rational enclosures and exact nearest bounded-denominator fraction.
    x,y=atan_bound(5);w,z=atan_bound(239)
    p,q=16*x-4*z,16*y-4*w
    D=10**40
    results=[]
    for r in data:
        B,N=F(r['base']),r['length']
        l,h=enclose(B,N,r['terms'],1)
        a,b=enclose(B,N,r['terms'],2)
        assert l>0 or h<0
        v=[c/(d*e) for c in (a,b) for d in (l,h) for e in (p,q)]
        L,H=min(v),max(v)
        mid=(L+H)/2
        closest=mid.limit_denominator(D)
        assert abs(mid-closest)>(H-L)/2,r
        assert H-L<F(1,10**95)
        assert a>0 or b<0
        invL,invH=1/H,1/L
        t=(invL+invH)/2
        invnear=t.limit_denominator(D)
        assert abs(t-invnear)>(invH-invL)/2,r
        results.append((r['id'],r['group'],str(B),N,str((L*10**96).__floor__()),str((H*10**96).__ceil__()),closest.numerator,closest.denominator,invnear.numerator,invnear.denominator))
    print('Direct reuse test:',len(results),'rows passed, including',sum(r[1]<=22 for r in results),'main rows. Limit =',D)
    if '--csv' in sys.argv:
        with open(root/'direct_test.csv','w',newline='',encoding='ascii') as out:
            w=csv.writer(out)
            w.writerow(['row','group','base','length','floor_lower_times_10^96','ceil_upper_times_10^96','closest_numerator','closest_denominator','inverse_nearest_num','inverse_nearest_den'])
            w.writerows(results)
        with open(root/'mixed_coefficients.csv','w',newline='',encoding='ascii') as out:
            w=csv.writer(out);w.writerow(['s','offset','first_order_A60','degree_two_B60','degree_two_D12'])
            for s in (1,2):
                for j in range(1,61):w.writerow([s,j,str(old(s,j)),str(shifted(s,j)),str(small(s,j)) if j<=12 else ''])
if __name__=='__main__':
    from cubic_verify import dval
    assert dval(0)==(-312,0) and dval(8)==(-512,0) and dval(20)==(-328,0)
    assert sum(dval(j)[0] for j in range(40))==-52*40 and sum(dval(j)[1] for j in range(40))==0
    compare()
    screen()
    import odd_bounds
    odd_bounds.main()