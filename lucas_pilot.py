"""Exact finite screen for MO 485037. Python 3.10+, no dependencies.
Run without -O. No assumed height inequality enters the finite check."""
from functools import cache
from math import gcd, isqrt
import json
import sys

def primes_through(n):
    return [i for i in range(2, n + 1) if all(i % j for j in range(2, isqrt(i) + 1))]

def root(x, k):
    if k == 2:
        return isqrt(x)
    lo, hi = 1, 1 << ((x.bit_length() + k - 1) // k)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= x:
            lo = mid
        else:
            hi = mid
    return lo

def remove_common(x, y):
    # Returns the full prime-power components of x whose primes do not divide y.
    while (g := gcd(x, y)) > 1:
        x //= g
        y = g
    return x

def check(bound=1100):
    L = [2, 1]
    for _ in range(2, bound + 1):
        L.append(L[-1] + L[-2])
    exponents = primes_through((L[-1] * L[-2]).bit_length() + 2)
    @cache
    def powers(x):
        if x == 1:
            return None
        # Any nontrivial exponent has a prime divisor, and 2^k <= x.
        return tuple(k for k in exponents if k < x.bit_length() and root(x, k)**k == x)
    hits = []
    excluded, tested = 0, 0
    for n in range(1, bound + 1):
        for m in range(n):
            # If AB is a kth power, the component of B coprime to A is too.
            v = powers(remove_common(L[n], L[m]))
            if v == ():
                excluded += 1
                continue
            x = L[m] * L[n]
            tested += 1
            for p in (powers(x) if v is None else v):
                b = root(x, p)
                if b >= 2 and b ** p == x:
                    hits.append(dict(m=m, n=n, value=x, base=b, prime_exponent=p))
    assert excluded + tested == bound * (bound + 1) // 2
    assert [(t['m'], t['n'], t['value']) for t in hits] == [(0,3,8),(1,3,4),(0,6,36)]
    return dict(last_index=bound, pairs=excluded + tested, excluded_by_coprime_component=excluded,
                tested_directly=tested, hits=hits)
if __name__ == '__main__':
    print(json.dumps(check(int(sys.argv[1]) if len(sys.argv)>1 else 1100), indent=2))
