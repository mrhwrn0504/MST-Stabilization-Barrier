#!/usr/bin/env python3
"""Exact checks for the MST note. Python 3.9+, standard library, run without -O.

The symbolic checks certify each sampled Euclidean trace on a whole tail
of multiples. They do not establish the uniform analytic complexity bound.
"""
from fractions import Fraction as F
from math import gcd, lcm, floor, isqrt
from random import Random
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O because these regression tests use assert.")


def idem(a, b):
    return (a * (a - 1)) % b == 0


def check_bridge():
    # Exactly the five parameter triples, two witnesses and six lifts of the source.
    total = bad = 0
    for a1, a2, a3 in [(1,1,1), (3,5,2), (7,20,3), (20,100,1), (1,100,10)]:
        b = 1 + a3
        while b <= a2:
            b *= 1 + a3
        for u in [b**(a1+1), 1 + a3*b**a1]:
            assert u > b**a1 and idem(u,b)
            for lam in [a3, 2*a3, 5*a3]:
                for delta in [max(1,a1), max(1,a1)+1]:
                    x = lam*u**delta + b
                    assert (u | (x*(x-1))) != 0  # the old vacuous expression
                    assert gcd(x,u) == gcd(u,b)
                    assert (x*(x-1)) % u == (b*(b-1)) % u
                    total += 1
                    bad += int(not idem(x,u))
    assert total == bad == 60
    assert idem(4,2) and not idem(6,4)
    assert idem(9,2) and not idem(83,9)  # alpha1=2, alpha2=1, alpha3=1, delta=2
    valid = 0
    for a in range(2, 513):
        for b in range(1,a):
            if not idem(a,b):
                continue
            h = gcd(a,b)
            assert (h == 1) == ((a-1) % b == 0)
            assert b // h == gcd(a-1,b)
            assert h*(b//h) == b
            for d in (1, 2, h, h+1, b, a-1):
                assert (d % h == 0) == ((d*(a-1)) % b == 0)
            valid += 1
    print(f"GCD: {bad}/{total} lifted cases fail IDEM. Promise predicate checked on {valid} pairs.")


def check_witnesses():
    for m in range(1, 4097):
        for b in [1, 2, 5, 100, 10**6]:
            s = m * b
            z0 = s*s
            z1 = z0 + m
            assert b <= z0 < z1 < (s+1)**2 and isqrt(z1)**2 != z1
            assert z0 % m == z1 % m == 0
            k = max(m.bit_length(), b.bit_length()) + 1
            for i in (k,k+1):
                x = m*((1<<i)-1)
                assert x == ((m-1) << i) + ((1 << i)-m)
                assert x >= b and bin(x).count("1") == i
    print("Witnesses: 20480 square pairs and 20480 opposite digit-parity pairs.")


def check_case_b():
    count = 0
    for r in range(1, 5):
        d = 1 << r
        for s in range(1, 5):
            if d**s > 4096:
                continue
            goal = 1 << (d**s)
            for n in (goal*2, goal*2+1, 3*goal, 3*goal+5, goal*goal+1):
                p, m = n**d, 2
                # A native positive unimodular instance for every n.
                h, g, a, b = 1, n, 1, n+1
                assert h*b-g*a == 1 and n == g*h
                assert (h*b)**2-(h*b) == n*a*b
                for j in range(s):
                    assert n-m > m**d
                    m = p-(n-m)*(p//(n-m))
                    assert m == (1 << (d**(j+1)))
                assert m == goal
                assert n*n//(m*n+1) == (n-1)//m
                count += 1
    # Balanced positive SL2 family S1(K) with N=4K^2-2K, plus sharp period tests.
    for power in (4,8,16):
        m = 1 << power
        for k in (m,m+1,m+31,2*m+1):
            n = 4*k*k-2*k
            assert (2*k)*(2*k)-(2*k-1)*(2*k+1) == 1
            assert n*n//(m*n+1) == (n-1)//m
        for step in (m//2,m//4,1,3):
            # P(K+t)-P(K)=2t(4K+2t-1), the last factor is odd.
            for k in (0,1,2,5,21):
                n0,n1 = 4*k*k-2*k,4*(k+step)**2-2*(k+step)
                assert ((n1-n0)%m == 0) == (step % (m//2) == 0)
    print(f"Case B: {count} exact growth chains, 3 balanced-family period grids.")


# Polynomials over Q in ascending order. Zero is the empty tuple.
def poly(a):
    a = list(map(F, a))
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


ONE = (F(1),)


def scalar(a):
    return poly([a])


def add(p,q):
    return poly((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
                for i in range(max(len(p), len(q))))


def scale(p,s):
    return poly(a*s for a in p)


def sub(p,q):
    return add(p,scale(q,-1))


def mul(p,q):
    if not p or not q:
        return ()
    a = [F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            a[i+j] += x*y
    return poly(a)


def divrem(p,q):
    assert q
    a = ()
    while len(p) >= len(q):
        z = (F(0),)*(len(p)-len(q)) + (p[-1]/q[-1],)
        a, p = add(a,z), sub(p,mul(z,q))
    return a,p


def val(p,z):
    a = F(0)
    for b in reversed(p):
        a = a*z + b
    return a


def sign_cut(p):
    if not p:
        return 1
    return 1 + floor(sum(map(abs,p[:-1]))/abs(p[-1]))


def rank(rows):
    rows = [list(r) for r in rows]
    pivot = 0
    for col in range(len(rows[0])):
        j = next((j for j in range(pivot,len(rows)) if rows[j][col]),None)
        if j is None:
            continue
        rows[pivot],rows[j] = rows[j],rows[pivot]
        for j in range(pivot+1,len(rows)):
            s = rows[j][col]/rows[pivot][col]
            rows[j] = [a-s*b for a,b in zip(rows[j],rows[pivot])]
        pivot += 1
        if pivot == len(rows):
            break
    return pivot


def check_cramer(p,q,prev_deg,d):
    # Vanishing above degree d and unit coefficient at d uniquely fix A,B.
    ap, bq = len(q)-prev_deg, len(p)-prev_deg
    cols = [(F(0),)*i+p for i in range(ap)] + [(F(0),)*i+q for i in range(bq)]
    rows = [[a[j] if j < len(a) else F(0) for a in cols]
            for j in range(d,max(map(len,cols)))]
    assert rank(rows) == len(cols)


def certify_chain(p,q,steps,counters,cramer=False):
    """Return a modulus, threshold and exact symbolic quotients for the trace."""
    p,q = poly(p),poly(q)
    assert p and q
    if len(p)<len(q):
        p0,q0 = q,p
        a,b,c,d = F(0),p[-1],q[-1],F(0)
    else:
        p0,q0 = p,q
        a,b,c,d = p[-1],F(0),F(0),q[-1]
    u,v = scale(p0,1/p0[-1]),scale(q0,1/q0[-1])
    modulus,cut,trace = 1,1,[]
    num,den = p,q
    const_tail = False
    for _ in range(steps):
        assert a*d-b*c != 0 and den
        fnum = add(scale(u,a),scale(v,b))
        fden = add(scale(u,c),scale(v,d))
        assert fden and mul(num,fden) == mul(den,fnum)
        if c:
            assert len(u)>len(v)
            k = floor(a/c)
            if a/c == k and b*c-a*d < 0:
                k -= 1
                counters['below-integer'] += 1
            quot = scalar(k)
            a,b,c,d = c,d,a-k*c,b-k*d
            counters['finite-limit'] += 1
        else:
            w,r = divrem(u,v)
            ratio = a/d
            s = add(scale(w,ratio),scalar(b/d))
            s0 = s[0] if s else F(0)
            theta = s0 - floor(s0)
            if r and theta == 0 and ratio*r[-1] < 0:
                theta = F(1)
                counters['below-integer'] += 1
            quot = sub(s,scalar(theta))
            if r:
                if cramer:
                    check_cramer(p0,q0,len(v)-1,len(r)-1)
                a,b,c,d = F(1),F(0),theta,ratio*r[-1]
                u,v = v,scale(r,1/r[-1])
                counters['advance'] += 1
            elif theta:
                a,b,c,d = F(1),F(0),F(0),theta
                u,v = ONE,ONE
                const_tail = True
                counters['rational-tail'] += 1
        assert not quot or quot[0].denominator == 1
        for term in quot[1:]:
            modulus = lcm(modulus,term.denominator)
        # Independent exact polynomial inequalities prove 0 <= ratio - q < 1
        # on all sufficiently large multiples, including negative divisors.
        rem = sub(num,mul(quot,den))
        lo,hi = mul(rem,den),mul(sub(den,rem),den)
        assert (not lo or lo[-1] > 0) and hi and hi[-1] > 0
        cut = max(cut,sign_cut(den),sign_cut(lo),sign_cut(hi))
        trace.append(quot)
        num,den = den,rem
        if not den:
            counters['terminated'] += 1
            break
        if const_tail:
            assert len(u)==len(v)==1
    # Pointwise checks use only direct rational floor and Euclidean updates.
    start = (cut+modulus-1)//modulus
    for i in (start,start+1,start+19):
        x = modulus*i
        l,h = val(p,x),val(q,x)
        for quot in trace:
            assert h and floor(l/h) == val(quot,x)
            l,h = h,l-h*floor(l/h)
        assert (not h) == (not den)
    counters['quotients'] += len(trace)
    return modulus,cut,trace


def check_chains():
    rng = Random(20261212)
    stats = Counter()
    cases = [
        ((-1,0,1),(0,1)), ((1,0,1),(0,1)), ((1,-4),(1,2)),
        ((0,1),(1,0,1)), ((0,1),(0,2)), ((0,-3,2),(0,1)),
        ((0,0,1),(1,2)), ((0,1,1),(0,1,-1)), ((2,),(-3,)),
        ((0,1,0,0,0,1),(0,1,0,1)), ((2,4),(1,2)),
        ((1,2,1),(1,-3,2)), ((F(2,3),F(1,5)),(F(-1,3),F(1,7))),
    ]
    small = [v for v in product(range(-1,2),repeat=3) if any(v)]
    cases.extend(product(small,repeat=2))
    def random_poly():
        return [rng.randint(-5,5) for _ in range(rng.randint(0,7))] + [rng.choice([-5,-1,1,4])]
    for _ in range(250):
        cases.append((random_poly(),random_poly()))
    for p,q in cases:
        certify_chain(p,q,18,stats,True)
    assert all(stats[name] for name in ('below-integer','rational-tail','advance','finite-limit'))
    print(f"Euclid: {len(cases)} signed pairs (prefix <=18), {dict(sorted(stats.items()))}.")


# Sparse polynomials in N,E,R,w with E^2=E+NR. Matrices are flat row-major tuples.
def rr_add(x,y):
    z = x.copy()
    for i,a in y.items():
        z[i] = z.get(i,0)+a
        if z[i] == 0:
            del z[i]
    return z


def rr_mul(x,y):
    z = Counter()
    for (i,j,k,t),a in x.items():
        for (r,s,l,u),b in y.items():
            h = j+s
            z[(i+r,min(h,1),k+l,t+u)] += a*b
            if h==2:
                z[(i+r+1,0,k+l+1,t+u)] += a*b
    return {i:a for i,a in z.items() if a}


def rr_num(n):
    return {(0,0,0,0):n} if n else {}


def rr_scale(p,n):
    return {i:a*n for i,a in p.items()} if n else {}


def rr_sub(p,q):
    return rr_add(p,rr_scale(q,-1))


def rr_val(p,N,E,R,w=0):
    return sum(c*N**i*E**j*R**k*w**t for (i,j,k,t),c in p.items())


def rr_deg(p):
    return max([i+j+k for i,j,k,t in p]+[0])


def rr_weight(p):
    return max((2*i+j for i,j,k,_ in p),default=-1)


def rr_compose(p,variables):
    out = {}
    for exps,coef in p.items():
        t = rr_num(coef)
        for var,d in zip(variables,exps):
            for _ in range(d):
                t = rr_mul(t,var)
        out = rr_add(out,t)
    return out


NVAR,EVAR,RVAR,WVAR = [{tuple(int(i==j) for i in range(4)):1} for j in range(4)]


def rr_pull(lam):
    e = rr_add(EVAR,rr_scale(NVAR,lam))
    r = rr_add(RVAR,rr_add(rr_scale(rr_sub(rr_scale(EVAR,2),rr_num(1)),lam),rr_scale(NVAR,lam*lam)))
    return NVAR,e,r,WVAR


def rr_div(p,q,lam):
    d = rr_deg(q)
    lc = sum(b*lam**(j+2*k) for (i,j,k,_),b in q.items() if i+j+k==d)
    assert lc
    vs = rr_pull(lam)
    p,q = rr_compose(p,vs),rr_compose(q,vs)
    assert rr_weight(q)==2*d and q[d,0,0,0] == lc
    b,a,c = p,{},1
    while rr_weight(b)>=2*d:
        top = rr_weight(b)
        hi = {(i-d,j,k,t):coef for (i,j,k,t),coef in b.items() if 2*i+j==top}
        assert all(i>=0 for i,_,_,_ in hi)
        a = rr_add(rr_scale(a,lc),hi)
        b = rr_sub(rr_scale(b,lc),rr_mul(hi,q))
        c *= lc
        assert rr_weight(b)<top
    if c<0:
        c,a,b = -c,rr_scale(a,-1),rr_scale(b,-1)
    assert rr_deg(b)<=rr_deg(p) and (not a or rr_deg(a)<=rr_deg(p)-d)
    assert rr_weight(b)<2*d and rr_scale(p,c) == rr_add(rr_mul(a,q),b)
    return a,b,q,c,d


def rr_family(floors,old_mod,stats):
    lam = old_mod
    while True:
        if all(sum(b*lam**(j+2*k) for (i,j,k,_),b in q.items()
                   if i+j+k==rr_deg(q)) for _,q in floors):
            break
        stats["rejected-slope"] += 1
        lam += old_mod
    ds = [rr_div(p,q,lam) for p,q in floors]
    L,D,H = old_mod,1,1
    for p,q in floors:
        D = max(D,rr_deg(p),rr_deg(q))
    for a,b,q,c,d in ds:
        L = lcm(L,c)
        for p in [a,b,q]:
            H = max(H,sum(map(abs,p.values())))
    J = 16*L*H
    for x,y,z in product([L,2*L],repeat=3):
        h,g,aa,bb = 1+x*y,x+z*(1+x*y),y,1+y*z
        R = aa*bb
        w = J*R**D
        hh,gg = h+w*aa,g+w*bb
        N,E = hh*gg,hh*bb
        A,B = aa+lam*hh,bb+lam*gg
        assert hh*B-gg*A == 1 and hh%old_mod == 1%old_mod
        assert gg%old_mod == A%old_mod == 0 and B%old_mod==1%old_mod
        assert N >= (J**2)*R**(2*D+1)
        for r,t,out1,out2 in [(hh,A,h,aa),(gg,B,g,bb),(-hh,-A,-h,-aa)]:
            y1 = t-lam*r
            assert (r-w*y1,y1)==(out1,out2)
        for (p,q),(a,b,qw,c,d) in zip(floors,ds):
            P,Q = rr_val(p,hh*gg,hh*B,A*B),rr_val(q,hh*gg,hh*B,A*B)
            assert Q == rr_val(qw,N,E,R) != 0
            ac,bc = rr_val(a,N,E,R),rr_val(b,N,E,R)
            r = rr_val(a,0,1,0)%c
            assert ac%c == r
            assert 4*abs(bc)<abs(Q) and c*P==ac*Q+bc
            candidate = (ac-r)//c
            delta = P//Q - candidate
            assert delta in ((0,) if r else (0,-1))
            stats['nonzero-residue' if r else 'boundary'] += 1
            stats['downshift'] += (delta == -1)
            stats['negative-denominator'] += (Q<0)
            stats['nonzero-B'] += (bc!=0)


def check_idem_lift():
    rng = Random(55)
    stats = Counter()
    n,e,r = NVAR,EVAR,RVAR
    n2 = rr_mul(n,n)
    families = [[(n2,rr_scale(n,2)), (rr_num(-1),r)],
                [(e,n),(n,e),(n,rr_sub(e,rr_scale(n,2)))],
                [(rr_sub(n2,rr_num(1)),rr_scale(n,-3)),(rr_num(1),rr_num(-2))],
                [(rr_mul(e,n),rr_add(n,rr_num(1))),(rr_mul(e,r),n)],
                [(rr_mul(n2,r),e),(rr_sub(n2,rr_num(3)),rr_sub(r,n))]]
    def randpoly():
        ans = {}
        for _ in range(4):
            key = rng.choice([(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),
                              (2,0,0,0),(1,1,0,0),(0,1,1,0),(1,0,1,0)])
            ans = rr_add(ans,{key:rng.choice([-2,-1,1,2])})
        return ans or rr_num(-1)
    for _ in range(22):
        families.append([(randpoly(),randpoly()),(randpoly(),randpoly())])
    for i,fs in enumerate(families):
        rr_family(fs,2+i%2,stats)
    assert min(stats[k] for k in ('nonzero-residue','downshift','rejected-slope',
                                  'negative-denominator','nonzero-B'))>0
    print(f"IDEM: {len(families)} simultaneous lift families, {dict(sorted(stats.items()))}.")


def check_two_layers():
    """Two nested stages with a recovered shift and a variable divisor."""
    def step(mat,lam,J,D):
        h,g,a,b = mat
        w = J*(a*b)**D
        H,G = h+w*a,g+w*b
        return H,G,a+lam*H,b+lam*G

    def pi(mat):
        h,g,a,b = mat
        assert h*b-g*a == 1
        return h*g,h*b,a*b

    n,e,r = NVAR,EVAR,RVAR
    p2 = rr_add(n,rr_add(rr_scale(rr_mul(r,rr_sub(rr_scale(e,2),rr_num(1))),16),
                         rr_scale(rr_mul(rr_mul(r,r),r),256)))
    assert rr_deg(p2)==3
    A,B,Q,C,d = rr_div(p2,r,1)
    assert B==rr_sub(n,Q) and C==1 and d==1 and sum(map(abs,Q.values()))==5
    for x,y,z in product(range(1,6),repeat=3):
        base = 1+x*y,x+z*(1+x*y),y,1+y*z
        mid = step(base,1,80,3)
        top = step(mid,1,16,1)
        N,E,R = pi(top)
        q1 = E//N
        assert q1 == 1
        recovered_r = R - q1*(2*E-1) + q1*q1*N
        n0,e0,r0 = pi(mid)
        assert recovered_r == r0 and N == rr_val(p2,n0,e0,r0)
        q2 = N//recovered_r
        assert q2 == 16*(2*e0-1)+256*r0*r0
        ns,es,rs = pi(base)
        w = 80*rs**3
        after = ns+w*(2*es-1)+w*w*rs,es+w*rs,rs
        assert rr_val(A,*after)-1==q2 and rr_val(Q,*after)==r0
        assert rr_val(B,*after)+r0==N%r0
    print("IDEM: two nested lifts and a data-dependent second divisor on a 5 x 5 x 5 grid.")


def check_shear_cost():
    """Check the obstruction for matched, bounded-remainder shear blocks."""
    n,e,r = NVAR,EVAR,RVAR
    q = rr_sub(r,n)
    total = 0
    for lead in (n,r):
        p = rr_num(1)
        for d in range(1,10):
            p = rr_mul(p,lead)
            for lam in (2,3,4,7,19):
                # Even after adding lower-degree terms the top coefficient persists.
                poly_p = rr_add(p,rr_num(23))
                a,b,qw,c,_ = rr_div(poly_p,q,lam)
                if d==lam==2 and lead==n:
                    a0,t0,q0,c0,_ = rr_div(p,q,lam)
                    assert c0==27 and a0=={(1,0,0,0):9,(0,1,0,0):-12,(0,0,1,0):13,(0,0,0,0):6}
                    assert t0=={(0,1,1,0):-40,(0,0,2,0):-13,(0,0,1,0):20,(0,0,0,0):12}
                    assert q0==qw
                b0,b1 = b.get((0,0,d,0),0),b[0,1,d-1,0]
                assert b1 and rr_weight(b)==1 and rr_deg(b)==d
                for sign in (-1,1):
                    x = sign-lam
                    assert b0*x**(2*d) + b1*x**(2*d-1) == c
                if d>=3:
                    # A subcritical exponent d-2 gives a remainder ratio growing
                    # linearly in R. Check the normalized value against its limit.
                    tprev = None
                    for v in (1000, 10000):
                        ni,ei,t = v,1+2*v,2*(1+2*v)
                        w = 5*t**(d-2)
                        nn,ee = ni+w*(2*ei-1)+w*w*t,ei+w*t
                        bv,qv = rr_val(b,nn,ee,t),rr_val(qw,nn,ee,t)
                        if tprev is not None:
                            assert abs(F(bv,qv)) > 5*tprev
                        tprev = abs(F(bv,qv))
                        limit = F(b1,5*(lam**2-1))
                        assert abs(F(bv,qv*t)-limit) < abs(limit)/10
                total += 1
    # Actual dividend substitution including lower terms across two stages.
    p = rr_mul(n,n)
    for alpha,lam,J in ((1,2,5),(5,3,7)):
        d = rr_deg(p)
        assert alpha == d-1
        _,b,_,_,_ = rr_div(p,q,lam)
        assert b[0,1,d-1,0] != 0
        w = {(0,0,alpha,0):J}
        e0 = rr_add(e,rr_mul(w,r))
        n0 = rr_add(n,rr_mul(w,rr_add(rr_sub(rr_scale(e,2),rr_num(1)),rr_mul(w,r))))
        p = rr_compose(rr_compose(p,rr_pull(lam)),(n0,e0,r,WVAR))
        newd = d*(2*alpha+1)
        assert rr_deg(p)==newd
        assert [i for i in p if sum(i)==newd]==[(0,0,newd,0)]
    # Decode the whole triple without being given the shifts in three rounds.
    traces = 0
    for v,c in product((2,7,17,33),(2,4,10)):
        h,g,a,b = 1,v,c,1+c*v
        trace = []
        for alpha,lam,J in ((65,3,2),(5,4,3),(1,2,5)):
            w = J*(a*b)**alpha
            trace.append((lam,w,h*g,h*b,a*b))
            h,g = h+w*a,g+w*b
            a,b = a+lam*h,b+lam*g
        N,E,R = h*g,h*b,a*b
        top_n = N
        saved = N*N
        for lam,w,ni,ei,ri in reversed(trace):
            assert R > N and divmod(saved,R-N)[1]<R-N
            l = E//N
            z,t = E-l*N,R-l*(2*E-1)+l*l*N
            u = z//t
            N,E,R = N-u*(2*z-1)+u*u*t,z-u*t,t
            assert (l,u,N,E,R)==(lam,w,ni,ei,ri)
        assert top_n.bit_length() >= (3*11*131)*(R.bit_length()-1)
        traces += 1
    print(f"Shear cost: {total} top-coefficient cases, degrees 2 -> 6 -> 66, {traces} three-round decodings.")


if __name__ == '__main__':
    check_bridge()
    check_witnesses()
    check_case_b()
    check_chains()
    check_idem_lift()
    check_two_layers()
    check_shear_cost()
    print("All checks passed.")
