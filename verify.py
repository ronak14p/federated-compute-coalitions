"""Independent finite checks using exact arithmetic; run with assertions enabled."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Verification requires assertions")


def shapley(v, n):
    totals = [0]*n
    for order in permutations(range(n)):
        s = 0
        for i in order:
            t = s | (1 << i)
            totals[i] += v[t]-v[s]
            s = t
    return tuple(F(x, factorial(n)) for x in totals)


def pay(x, s):
    return sum(v for i, v in enumerate(x) if s & (1 << i))


def slacks(v, x):
    assert sum(x) == v[-1]
    return tuple(sorted(pay(x, s)-v[s] for s in range(1, len(v)-1)))


@lru_cache(None)
def lex3(v):
    # Eliminate z. In each cell of the slack ordering the objective is affine
    # coordinate by coordinate. Its lexicographic optimum occurs at a vertex.
    g = v[-1]
    planes = [(1, 0, -v[1]), (0, 1, -v[2]), (-1, -1, g-v[4]),
              (1, 1, -v[3]), (0, -1, g-v[5]), (-1, 0, g-v[6])]
    lines = [tuple(a-b for a, b in zip(i, j)) for i, j in combinations(planes, 2)]
    points = set()
    for (a,b,c),(d,e,f) in combinations(lines, 2):
        det = a*e-b*d
        if det:
            x,y = F(b*f-c*e,det), F(c*d-a*f,det)
            points.add((x,y,g-x-y))
    return max((slacks(v,x), x) for x in points)


def symmetric():
    count = 0
    for n,b,a in product(range(2,8), range(3), range(-2,33)):
        # Count directed pairs and ordered distinct triples.
        f = [10*k+a*k*(k-1)-b*k*(k-1)*(k-2) for k in range(n+1)]
        merges = [f[i+j]-f[i]-f[j] for i in range(1,n) for j in range(1,n-i+1)]
        increments = [y-x for x,y in zip(f,f[1:])]
        assert (max(merges)<=0) == (a<=0)
        assert (min(merges)>=0) == (2*a>=3*b*(n-2))
        assert (increments==sorted(increments)) == (a>=3*b*(n-2))
        mean = F(f[n],n)
        assert all(f[i]<=i*mean for i in range(n)) == (a>=2*b*(n-2))
        if n<=5:
            v = tuple(f[s.bit_count()] for s in range(1<<n))
            assert shapley(v,n)==(mean,)*n
            if n==3:
                assert lex3(v)[1]==(mean,)*n
        count += 1
    print("Symmetric size, marginal, merger and core tests:",count)


def tiers():
    count = 0
    for a in range(7):
        for b in range(1+a//2):
            for g in [F(k,2) for k in range(-4,6*a+5)]:
                v = (0,0,0,a,0,b,b,g)
                margins, nu = lex3(v)
                assert (margins[0]>=0)==(g>=a)==((g+2)/10>=F(a+2,10))
                sh = shapley(v,3)
                assert sh == (g/3+F(a-b,6),)*2+((g-a+b)/3,)
                assert (min(slacks(v,sh))>=0)==(g>=a+F(b,2))
                cv = all(v[i]+v[j]<=v[i|j]+v[i&j] for i,j in product(range(8),repeat=2))
                assert cv == (g>=a+b)
                if g>=a:
                    target = ((g+a)/4,)*2+((g-a)/2,) if g<=3*a else (g/3,)*3
                    assert nu==target and margins[0]==min((g-a)/2,g/3)
                    assert max(0,-min(slacks(v,sh)))==max(0,(2*a+b-2*g)/3)
                    if g<a+F(b,2):
                        assert -min(slacks(v,sh))+F(4,3)*margins[0]==F(b,3)
                count += 1
    print("Three-rank slack arrangements and permutation values:",count)


def thresholds():
    count=0
    for n in range(2,8):
        for m in range(1,n+1):
            v=tuple(8*int(s.bit_count()>=m) for s in range(1<<n))
            # Uniform balanced weights on minimal winning teams.
            teams=[s for s in range(1<<n) if s.bit_count()==m]
            degrees=[sum(bool(s & (1<<i)) for s in teams) for i in range(n)]
            assert len(set(degrees))==1
            K=F(len(teams),degrees[0])
            d=max(0,-min(slacks(v,(F(8,n),)*n)))
            assert d==8-8/K==8-F(8*m,n)
            if n<=6:
                assert shapley(v,n)==(F(8,n),)*n
            count+=1
    for c in product(range(1,5),repeat=3):
        for t in range(1,sum(c)+1):
            v=tuple(6*int(pay(c,s)>=t) for s in range(8))
            veto=[i for i in range(3) if not v[7^(1<<i)]]
            margins,x=lex3(v)
            assert (margins[0]>=0)==bool(veto)
            if veto:
                assert all(x[i]==0 for i in range(3) if i not in veto)
            if c==(1,1,2) and t==3:
                assert shapley(v,3)==(1,1,4) and x==(0,0,6)
            count+=1
    print("Quota, balanced certificate and weighted veto tests:",count)


def inspection():
    count=0
    for R,B,e,v,s in product(range(1,5),range(9),range(1,5),range(1,6),range(1,5)):
        T=R+B
        floor=max(0,e-R,F(v*e,s)-R)
        costs=[]
        for q in {F(0),F(1),F(e,T),F(s,v),F(1,2)}:
            if q>1:
                continue
            diff=R-e-((1-q)*R-q*B)
            assert (diff>=0)==(q>=F(e,T))
            if diff>=0:
                costs.append(v*q)
        if costs:
            assert min(costs)==F(v*e,T)
            assert (min(costs)>s)==(v>F(s*T,e))
        assert any(c<=s for c in costs)==(B>=floor)
        assert (min(F(s,v),1)>F(e,T))==(e<T and F(v*e,T)<s)
        L=6
        for p,q in product({F(0),F(1),F(v,L),F(3,4)},{F(0),F(1),min(F(1),F(e,T))}):
            honest,forge=R-e,(1-q)*R-q*B
            worker=(1-p)*honest+p*forge
            audit,skip=p*L-v,0
            coord=q*audit
            eq=worker==max(honest,forge) and coord==max(audit,skip)
            predicted=(p==F(v,L) and q==F(e,T)) if T>e else (
                q==1 and (p==1 if T<e else p>=F(v,L)))
            assert eq==predicted
        count+=1
    print("Audit, commitment, Nash and collateral tests:",count)


def rows():
    for r,g in [(F(1,2),3),(F(3,5),4),(F(13,20),F(9,2)),(F(7,10),5),(F(4,5),6)]:
        assert 10*r-2==g
    v=(0,0,0,4,0,2,2,F(9,2))
    assert shapley(v,3)==(F(11,6),F(11,6),F(5,6))
    assert lex3(v)[1]==(F(17,8),F(17,8),F(1,4))
    assert -min(slacks(v,shapley(v,3)))==F(1,3)
    assert [F(6,1+B) for B in (4,5,6)]==[F(6,5),1,F(6,7)]
    assert [max(0,e-R,F(v*e,s)-R) for R,e,v,s in [(1,2,3,1),(1,2,1,2),(3,2,1,2)]]==[5,1,0]
    assert [1-2-((1-q)-q*3) for q in (F(1,4),F(1,2),F(3,4))]==[-1,0,1]
    for g,live,stable,convex in [(3,False,False,False),(4,True,False,False),
          (F(9,2),True,False,False),(5,True,True,False),(6,True,True,True)]:
        v=(0,0,0,4,0,2,2,g)
        assert (lex3(v)[0][0]>=0)==live
        assert (min(slacks(v,shapley(v,3)))>=0)==stable
        assert all(v[i]+v[j]<=v[i|j]+v[i&j] for i,j in product(range(8),repeat=2))==convex
    print("PASS: exact manuscript examples and all rational grids")


if __name__=="__main__":
    symmetric()
    tiers()
    thresholds()
    inspection()
    rows()
