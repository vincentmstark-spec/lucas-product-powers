"""One exact test per larger index. Python 3.10+, standard library, assertions on.

P is the product of earlier terms. For X=L_n, gcd(X,P^B) strips the full
prime powers with primes dividing P when 2^B > X. Any perfect-power product
L_m X with m<n would leave a perfect power or 1 after that stripping.
No factorization, primality test, spectral bound or floating-point step is used.
"""
from math import gcd
import json

if not __debug__:
    raise RuntimeError("Run Python without -O")

def is_power(x, k):
    """Compare with integer powers by maintaining lo**k <= x < hi**k."""
    lo, hi = 1, 1 << ((x.bit_length() + k - 1) // k)
    while hi - lo > 1:
        y = (lo + hi) // 2
        if y**k <= x:
            lo = y
        else:
            hi = y
    return lo**k == x

def run():
    terms, P = [2], 2
    exceptional, hits = [], []
    tests = 0
    for n in range(1, 1101):
        x = 1 if n == 1 else terms[-1] + terms[-2]
        r = x // gcd(x, pow(P, x.bit_length(), x))
        assert gcd(r, P) == 1
        if r == 1:
            exceptional.append(n)
            for m, v in enumerate(terms):
                a = x * v
                for k in range(2, a.bit_length()):
                    if is_power(a, k):
                        hits.append([m,n,a])
                        break
        else:
            for k in range(2, r.bit_length()):
                assert not is_power(r, k), (n, k)
                tests += 1
        terms.append(x)
        P *= x
    assert exceptional == [1,3,6]
    assert hits == [[0,3,8],[1,3,4],[0,6,36]]
    return dict(last_index=len(terms)-1, simultaneous_exclusions=1100-len(exceptional),
                exponent_tests_on_nontrivial_remainders=tests, exceptional_indices=exceptional,
                individual_pairs_at_exceptional_indices=sum(exceptional), hits=hits)

if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
