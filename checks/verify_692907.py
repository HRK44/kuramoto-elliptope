"""Check the two-circle and coin results for 0.692907706369586...

Run with Python 3.10+ and SymPy using python verify_692907.py
Add --albedo for the numerical transport calculation and a separate
one-sided variational bound. This option also requires NumPy and SciPy.
Set OPENBLAS_NUM_THREADS=1 for faster quadrature on some machines.

These are new deductions from the input polynomial. The cylinder calculation
checks a published coincidence in Table 9 of Siewert and Thomas (1985)
https://ces.math.ncsu.edu/pdfversions/168.pdf .
"""
import sys
from math import comb, gcd
import sympy as sp

def check():
    u,v,q,p,z,x=sp.symbols("u v q p z x")
    P=9*q**8 + 72*q**7 + 288*q**6 + 448*q**5 + 470*q**4 + 88*q**3 - 208*q**2 - 128*q - 15
    F=(u-1)**2+v**2-2
    G=(4+u*v)**2-2*((2-u)**2+(2+v)**2)
    R=sp.resultant(F,G,v)
    assert sp.cancel((1+q)**8 * R.subs(u,2*q/(1+q)) - 4*P)==0
    assert G.subs({u:0,v:1})==-10 and sp.expand(G.subs({u:1,v:sp.sqrt(2)}))==4
    assert sp.Poly(R,u).count_roots(0,1)==1
    assert sp.cancel(sp.solve((2-3*x)*(2-u)-(x-u),x)[0]-(4-u)/(7-3*u))==0
    assert sp.cancel(((4-u)/(7-3*u)).subs(u,2*q/(1+q))-(4+2*q)/(7+q))==0
    u0=sp.nroots(R,n=48,maxsteps=100)
    u0,=[a for a in u0 if a.is_real and 0<a<1]
    mu=(4-u0)/(7-3*u0)
    print("u =",u0," v =",sp.sqrt(2-(u0-1)**2))
    print("mu =",mu)
    M=sp.Poly(sp.cancel((3*p-1)**8*R.subs(u,(7*p-4)/(3*p-1))),p)
    print("Primitive polynomial in p:",M.as_expr())
    assert M.content()==1 and M.is_irreducible
    assert M.count_roots(0,1)==2 and M.count_roots(sp.Rational(69,100),sp.Rational(70,100))==1
    assert M.count_roots(sp.Rational(53,100),sp.Rational(54,100))==1
    assert gcd(*[int(a) for a in M.all_coeffs()[:-1]])==1
    assert M.eval(0)==13636 and M.eval(1)==8961
    H=sp.Poly(sp.cancel((1+z)**8*M.as_expr().subs(p,z/(1+z))),z)
    assert sp.cancel(64*H.as_expr()-(z+2)**8*P.subs(q,(3*z-4)/(z+2)))==0
    assert H.content()==1 and H.is_irreducible
    for prime,degrees in [(7,[1,7]),(11,[4,4])]:
        assert sorted(f.degree() for f,k in H.set_modulus(prime).factor_list()[1] for _ in range(k))==degrees
    c=[int(i) for i in reversed(H.all_coeffs())]
    print("Odds coefficients in ascending order:",c)
    assert all(a*(-1)**k>0 for k,a in enumerate(c))
    # At n=19 the constant and leading coefficients of H already
    # constrain a nonzero multiple to be a scalar times z**6 * H.
    for n in range(1,20):
        lo=min((k for k in range(n+1) if comb(n,k)>=abs(c[0])),default=n+1)
        hi=max((k for k in range(n+1) if comb(n,k)>=abs(c[-1])),default=-1)
        if hi-lo>=8:
            assert (n,lo,hi)==(19,6,14)
            assert abs(c[7])>comb(n,13)
    assert all(abs(a)<=comb(20,k) for k,a in enumerate(c,6))
    assert sp.cancel(sum(a*p**k*(1-p)**(20-k) for k,a in enumerate(c,6))
                     -p**6*(1-p)**6*M.as_expr())==0
    print("First possible tie between distinct count profiles: 20 tosses")
    print("Set sizes:",sum(c[::2]),-sum(c[1::2]))
    print("Common probability:",sum(c[k-6]*mu**k*(1-mu)**(20-k) for k in range(6,15,2)))
    # Optional independent number-field check on x=(1-q)/(1+q).
    J=sp.Poly(sp.cancel((1+x)**8*P.subs(q,(1-x)/(1+x))/64),x)
    _,disc=sp.polys.numberfields.round_two(J)
    print("Field discriminant:",disc)
    assert disc==-26009911296

if __name__=='__main__':
    check()
    if '--albedo' not in sys.argv:
        sys.exit(0)


"""Independent numerical check of Siewert & Thomas, 1985, Table 9.
Uses equations (15), (18)-(20): R=1, incoming intensity=1. The radial
angular mean F solves (I - omega K) F = (I - K) 1. Here K integrates
free flight e^(-s) up to the boundary, averaged over all directions.
The integrated transport equation gives A=1-2(1-omega) area_mean(F).

For radial functions the azimuth can be fixed. Use chords at impact b,
half length L=sqrt(1-b*b), integrating both positions over one chord.
Their separation v is between 0 and 2L. Their midpoint x ranges from
-H to H with H=L-v/2. Averaging the attenuation over axial directions
gives Ki_1(v)=pi/2-integral_0^v K_0(t)dt. Integrate b=sin(t), v=2L*y^4,
x=H*s by Gauss-Legendre quadrature, doubling for b<0. Shifted Legendre
polynomials of r^2 are orthonormal with respect to uniform disk area.
"""
import numpy as np
from scipy.special import roots_legendre, iti0k0
from numpy.polynomial.legendre import legvander

def cylinder(modes, omega=0.8):
    n = modes
    nodes, weights = roots_legendre(n*4+12)
    vs, vw = roots_legendre(n*8+30)
    s, ws = roots_legendre(2*n+1)
    K = np.zeros((n,n))
    norm = np.sqrt(np.arange(n)*2+1)
    for t,w in zip((nodes+1)*np.pi/4,weights*np.pi/4):
        b,L = np.sin(t),np.cos(t)
        y = (vs+1)/2
        v = 2*L*y**4
        H = L-v/2
        x = H[:,None]*s
        ww = H*(np.pi/2-iti0k0(v)[1])*vw*4*L*y**3 * (2/np.pi)*L*w
        P = legvander((2*(b**2+(x+v[:,None]/2)**2)-1).ravel(),n-1).reshape(len(v),len(s),n)*norm
        K += (P*(ww[:,None]*ws)[...,None]).reshape(-1,n).T @ P[:,::-1,:].reshape(-1,n)
    F = np.linalg.solve(np.eye(n)-omega*K,(np.eye(n)-K)[:,0])
    return 1-2*(1-omega)*F[0]


if __name__ == '__main__':
    for n in (8, 16, 24, 32):
        print('Cylinder albedo at order',n, 'is', format(cylinder(n), '.12f'))

    """A one-sided variational check by interval arithmetic for R=1, omega=4/5.
    Notation as in cylinder() above, with area-normalized inner product.
    K is self-adjoint by chord reversal. Its nonnegative kernel with row sums <=1
    gives ||K||<=1. For B=I-(4/5)K, we have A=1/2+(1/10)<1,B^-1 1>.
    Completing the square gives <1,B^-1 1> >= 2<1,g>-<g,g>+(4/5)<g,Kg>
    for any g. Choose the polynomial g below in u=1-r^2.

    On the chord put v=2Lt and x=L(1-t)z. Then u_{+/-}=L^2(1-((1-t)z+/-t)^2).
    <g,Kg>=(4/pi) integral_{0}^1 db L^2 integral_0^1 dt Ki_1(2Lt)
                   integral_{-1}^1 dz (1-t)g(u_+)g(u_-)
    with L=sqrt(1-b^2). The last integral is a polynomial in t and L^2.

    Use Ki_1(2u) = pi/2 - sum_{m>=0} 2u^(2m+1)/(m!^2 (2m+1))
                             *(H_m-EulerGamma+1/(2m+1)-log(u)).
    This follows by integrating the K_0 series at zero. For 0<=u<=1, m>=1,
    H_m<=m and u^p |log u|<=1/p. The omitted terms from m=N onwards are
    bounded in absolute value by 4 sum_{m>=N} 1/m!^2 <= 8/N!^2, uniformly.
    Here |g|<=6 on [0,1], so in <g,Kg> the bound is multiplied by at most
    (4/pi)*36*integral_0^1 L^2 db * integral_0^1 2(1-t) dt < 40.
    """
    from fractions import Fraction as F
    from math import factorial
    from mpmath import iv
    from sympy import Poly, symbols
    from functools import lru_cache

    iv.dps = 35
    def num(q):
        return iv.mpf(int(q.numerator))/int(q.denominator)

    @lru_cache(None)
    def J(a):
        # J_a = integral_0^1 L^a db and its logarithmic derivative d/da log J_a
        if a==0: return iv.mpf(1), iv.log(2)-1
        if a==1: return iv.pi/4, iv.mpf('0.5')-iv.log(2)
        v, d = J(a-2)
        return a*v/(a+1), d + iv.mpf(1)/(a*(a+1))

    t,z = symbols('t z')
    g=[F(c,100000) for c in (154576,119543,-128079,122736,-47154)]
    assert sum(map(abs,g))<6
    mean=sum(c/(i+1) for i,c in enumerate(g))
    square=sum(c*d/(i+j+1) for i,c in enumerate(g) for j,d in enumerate(g))
    A=Poly(1-((1-t)*z+t)**2,t,z)
    B=Poly(1-((1-t)*z-t)**2,t,z)
    C=[{} for _ in range(2*len(g)-1)]
    for i,c in enumerate(g):
        for j,d in enumerate(g):
            for (k,l),coef in ((A**i)*(B**j)*Poly(1-t,t,z)).terms():
                if l%2==0:
                    r=C[i+j]
                    r[k]=r.get(k,0)+2*c*d*int(coef)/int(l+1)

    N=12
    K=iv.mpf(0)
    for u,P in enumerate(C):
        a=2*u+2
        K+=iv.pi/2*J(a)[0]*num(sum(c/(k+1) for k,c in P.items()))
        h=F(0)
        for m in range(N):
            p=2*m+1
            j,logj=J(a+p)
            moment=num(sum(c/(k+p+1) for k,c in P.items()))
            logmoment=num(sum(c/(k+p+1)**2 for k,c in P.items()))
            K-=2*j/(p*factorial(m)**2)*((num(h+F(1,p))-iv.euler-logj)*moment+logmoment)
            h+=F(1,m+1)
    K=4*K/iv.pi+iv.mpf([-320,320])/factorial(N)**2
    lower=iv.mpf('0.5')+iv.mpf('0.1')*(num(2*mean-square)+iv.mpf('0.8')*K)
    print('Variational bound lies in',lower)
    assert lower > iv.mpf('0.69290792')
