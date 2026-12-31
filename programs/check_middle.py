"""Reconstruct the small searches and hand-written vectors in the period section.

Run python check_middle.py from the directory containing certify.py and
catalogue.json. Only Python's standard library and the exact arithmetic
routines shipped with this paper are used.
"""
import json
from itertools import combinations, product
from pathlib import Path
from certify import (Q, Ring, S, add, scale, argument, check, coefficients,
                     product_check, target)

TABLE = {r['id']:r for r in json.loads(
    Path(__file__).with_name('catalogue.json').read_text(encoding='utf-8-sig'))}


def signed(n, plus, minus):
    return [int(i in plus)-int(i in minus) for i in range(n)]


def weights(rid, M, e, a):
    """Recover the normalized coefficient tuple directly from a printed row."""
    K = Ring(M)
    W = []
    rec = TABLE[rid]
    n = rec['length']
    for j in range(n):
        w = ()
        for r, c in coefficients(rec).items():
            v, q = divmod(r-a,e)
            check(q in (0,e//2),rid,'radial exponent')
            val = K.root(r*(M*j//n + (M//(2*n) if Q(rec['base'])<0 else 0)),M)
            if q:
                val = K.times(val,K.radical(2))
            w = add(w,scale(val,-c*Q(2)**v/n))
        W.append(scale(w,2))
    return W


def eighth_angles():
    K = Ring(48)
    hits = []
    for t in combinations(range(12),3):
        v = K.radical(2)
        for a,b in combinations(t,2):
            v = add(v,K.root(-2*(a+b+1),48))
        if not v:
            hits.append(t)
    check(hits==[(0,8,10),(1,3,11)],'antipodal triples')
    E,D = [signed(24,[i+12 for i in t],t) for t in reversed(hits)]
    for rid,k,m,s in [('R17',3,-3,-1),('R18',15,9,1)]:
        W = [add(scale(K.root(k,48),a),scale(K.root(m,48),s*b)) for a,b in zip(E,D)]
        check(W==weights(rid,48,4,1),rid,'normalized weights')
    print('PASS: 220 triples and both eighth-angle vectors.')


def fourth_roots():
    K = Ring(24)
    e = [-2,1,0,1,0,-1,0,1,0,-1,0,-1]
    f = [0,1,0,-1,0,-1,-2,-1,0,-1,0,1]
    e += [-x for x in e]
    f += [-x for x in f]
    for a,rid,d in [(1,'R19',1),(3,'R20',-1)]:
        W = [add(scale((1,),d*u),scale(K.I,v)) for u,v in zip(e,f)]
        check(W==weights(rid,24,4,a),rid,'normalized weights')
    K = Ring(80)
    L = signed(40,[3,7,11,19,35],[15,23,27,31,39])
    choices = {'L':L,'K':[-x for x in reversed(L)]}
    for rid,letters in [('R95','KLKKK'),('R96','LK'),('R97','KL'),('R98','LKLLL')]:
        a,T = target(K,Q(2),4,TABLE[rid]['lambda_tex'])
        V = scale(K.times(K.I,T),-2)
        pairs = [(k,t) for k,t in enumerate(V) if t]
        check(len(pairs)==len(letters),rid,'power-basis length')
        W = [() for j in range(40)]
        for (k,t),letter in zip(pairs,letters):
            for j,x in enumerate(choices[letter]):
                W[j] = add(W[j],scale(K.powers[k],t*x))
        check(W==weights(rid,80,4,a),rid,'assigned logarithms')
    print('PASS: two fourth-root vectors and all four signed L,K assignments.')


def cube_roots():
    K = Ring(120)
    e = signed(60,[3,8,12,15,20,39,44,47,51,56],[0,11,23,24,27,32,35,36,48,59])
    f = signed(60,[0,19,24,27,31,36,43,48,52,55],[3,4,7,12,15,16,28,39,40,51])
    check(e==e[::-1],'conjugation of e')
    for row in (e,f):
        check(product_check(K,[2*j+1 for j in range(60)],3,scale(K.radical(2),Q(1,2)),
                            row+[0]), 'product at length 60')
    for sign,lower,upper in [(1,-277,-276),(-1,351,352)]:
        values = [argument(120,2*j+1,Q(2),6) for j,t in enumerate(f) if t==sign]
        lo,hi = map(sum,zip(*values))
        check(lower*S < lo*100 <= hi*100 < upper*S,'individual branch interval')
    for rid,a,d,b in [('R21',2,1,0),('R22',4,-1,1)]:
        W = [add(scale(K.powers[10],d*u),scale(K.I,v+b*u)) for u,v in zip(e,f)]
        check(W==weights(rid,120,6,a),rid,'normalized weights')
    print('PASS: two length-60 products, conjugation, separate intervals and both vectors.')


def gaussian():
    # Ring(4) represents a+bi by an ascending coefficient tuple.
    K = Ring(4)
    def times(v,w):
        out = [() for _ in range(5)]
        for j,s in enumerate(v):
            for k,t in enumerate(w):
                h = j+k
                out[h%5] = add(out[h%5],scale(K.times(s,t), Q(1,8) if h>=5 else 1))
        return out

    def powers(base):
        v = [(1,)]
        for a in range(1,6):
            v = times(v,base)
            yield a,v

    A = list(powers([(1,),(-1,-1)]))
    D = list(powers([(1,),(1,1)]))
    C = list(powers([(1,),(1,1),(0,2)]))
    hits = []
    for (a,u),(b,v),(c,w) in product(A,D,C):
        p = times(times(u,v),w)
        if all(len(K.times(s,tuple(x*(-1)**k for k,x in enumerate(t))))<=1
               for s,t in combinations(p,2)):
            hits.append(((a,b,c),p))
    check(hits==[((5,1,2),[(1,Q(-1,2)),(-2,1),(),(),(-8,4)])],'Gaussian box')
    for j,lower,upper in [(0,-722,-720),(1,535,536),(2,-93,-92)]:
        lo = hi = 0
        for k,m in [(3,5),(9,-1),(5,-2),(13,-2)]:
            for sign in (1,-1):
                x,y = argument(120,(-24*j-sign*5*k)%120,Q(2),10)
                lo += min(x*m*sign,y*m*sign)
                hi += max(x*m*sign,y*m*sign)
        check(lower*S < lo*100 <= hi*100 < upper*S,'phase',j)
    print('PASS: 125 Gaussian candidates and three phase enclosures.')


if __name__ == '__main__':
    eighth_angles()
    fourth_roots()
    cube_roots()
    gaussian()
