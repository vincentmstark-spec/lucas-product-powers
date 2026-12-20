"""Independent check via python-flint 0.9.0. No calls to lucas_pilot.py.
Audit the constants with rational arithmetic, then test whole products directly."""
import json
from fractions import Fraction as Q
from math import factorial
import flint

def constants():
    assert Q(96,100)**8 * Q(4,3) < 1
    assert Q(73,100)**8 * 12 < 1
    assert Q(94,100)**2 < Q(8,9)
    gain = Q(2,3) * ((Q(96,100) + Q(73,100)) * Q(94,100) - 1)
    assert gain > Q(39,100)
    # exp(.7) > 2; 2.5 < e < 3, the upper bound by a geometric tail.
    assert sum(Q(7,10)**j / factorial(j) for j in range(5)) > 2
    assert Q(14,3)*Q(14,10) - 2 - Q(483,100) < 0
    assert 72*3 < Q(5,2)**6 and 24 < Q(5,2)**4 and 1100 < Q(5,2)**8
    assert 2 * (Q(3,2)-1)/(Q(3,2)+1) == Q(2,5)
    slope = (Q(39,100)-Q(1,3))*Q(2,5)
    margin = slope*1100 - 6 - Q(39,100)*(4+5*8)
    assert margin > 0 and slope > Q(39,100)*5/1100
    assert 1100 * Q(2,5) > 27
    return dict(mean_gain_strict_lower_bound=str(gain), endpoint_margin_lower_bound=str(margin))

def main(n=1100):
    const = constants()
    # Trace of the nth power of the Fibonacci matrix via F(n-1)+F(n+1).
    f = [flint.fmpz(0), flint.fmpz(1)]
    for _ in range(n):
        f.append(f[-1]+f[-2])
    a = [flint.fmpz(2)] + [f[k-1]+f[k+1] for k in range(1,n+1)]
    hits, count = [], 0
    for i in range(n):
        for j in range(i+1,n+1):
            x = a[i] * a[j]
            count += 1
            if x.is_perfect_power():
                hits.append([i,j,int(x)])
    assert hits == [[0,3,8],[0,6,36],[1,3,4]] and count == n*(n+1)//2
    print(json.dumps(dict(constants=const,python_flint=flint.__version__,last_index=n,
                          products_checked=count, hits=hits),indent=2))
if __name__=="__main__":
    main()
