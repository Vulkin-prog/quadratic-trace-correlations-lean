"""Independent replay of the delayed calendar for S empty through p=13.

Python 3.10+ standard library. The reference program in Lean uses rational
arithmetic and explicit double sums. This code reorganizes the same decisions
as a sparse collection of unordered pairs. It is not used in any Lean proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import json
from math import isqrt

PRIMES = (2, 3, 5, 7, 11, 13)
D = (-1, -2, 2)


@cache
def mask(n):
    """Bit q records whether the exponent of q is odd."""
    answer = 0
    d = 2
    while d*d <= n:
        while n % d == 0:
            answer ^= 1 << d
            n //= d
        d += 1
    return answer ^ (1 << n) if n > 1 else answer


def sign(bits):
    return 1 - 2*(bits.bit_count() % 2)


@cache
def inputs(H, n):
    x = n+2
    return tuple(mask((x+a)**2-d) for a in range(H) for d in D)


def readings(H, n, b):
    return tuple(sign(b & r) for r in inputs(H, n))


def masks(H, limit):
    # Walk through the nonempty subsets in Gray order.
    v = [0] * limit
    for i in range(1, 1 << (3*H)):
        bit = (i & -i).bit_length()-1
        for n in range(limit):
            v[n] ^= inputs(H, n)[bit]
        yield v


def small_direct(H, k, p, b, a):
    """Literal sum of squares grouped by equal words and remaining masks."""
    total = 0
    for v in masks(H, 1 << k):
        for j in range(k+1):
            buckets = Counter()
            for n, r in enumerate(v):
                buckets[n >> j, readings(H, n, b), r >> (p+1)] += sign(a & r)
            total += sum(x*x for x in buckets.values())
    return total


def plan():
    """Precompute multiplicities and all pairs which can change a decision."""
    counters = defaultdict(Counter)
    mult = Counter()
    for H in range(1, 5):
        for v in masks(H, 128):
            classes = Counter()
            early = Counter()
            possible = defaultdict(list)
            for n, mask_n in enumerate(v):
                # Batch 1 opens before 3. Frozen indices are 0, 1 and 2.
                classes[mask_n >> 3] += 1
                if H == 1 and n < 2:
                    early[mask_n] += 1
                    mult[0, 1, n] = max(mult[0, 1, n], max(early.values()))
                if (n+1) & n == 0:
                    k = (n+1).bit_length()-1
                    mult[1, H, k] = max(mult[1, H, k], max(classes.values()))
                bucket = possible[mask_n >> 14]
                for m in bucket:
                    diff = mask_n ^ v[m]
                    if not diff:
                        continue
                    p = diff.bit_length()-1
                    assert p in PRIMES
                    # The highest changed prime must be just the one chosen.
                    for k in range(n.bit_length(), 8):
                        cells = k+1 - (m ^ n).bit_length()
                        assert cells > 0
                        if p >= 3:
                            counters[1,H,k,p][n,m,diff] += 4*cells
                        if H == 1 and k <= 1:
                            counters[0,1,k,p][n,m,diff] += 4*cells
                bucket.append(n)
    return counters, mult


def decide(counters, mult, b):
    a = 0
    results = []
    for p in PRIMES:
        delta = Fraction(0)
        for (s,H,k), M in sorted(mult.items()):
            if 4**s-1 > p:
                continue
            z = sum(weight*sign(a & diff)
                    for (n,m,diff), weight in counters[s,H,k,p].items()
                    if readings(H,n,b) == readings(H,m,b))
            if H <= 2 and k <= 3:
                # Check the full score difference by a second summation.
                assert z == (small_direct(H,k,p,b,a) -
                             small_direct(H,k,p,b,a ^ (1 << p)))
            den = ((1 << (3*H))-1)*(k+1)*(1 << k)*M*(1 << H)*4*(8**s)
            delta += Fraction(z, den)
        if delta > 0:
            a |= 1 << p
        results.append(dict(p=p, keep_minus_flip=str(delta), f=sign(a & (1 << p)),
                            g=sign((a ^ b) & (1 << p))))
    return results


def main():
    counters, mult = plan()
    assert len(mult) == 34
    # S is empty. Under every possible input cylinder, the sole free pair
    # at 2 occurs exactly when the two one-shift input words coincide.
    hits = 0
    for t in range(32):
        b = sum(1 << p for j,p in enumerate(PRIMES[:5]) if t & (1 << j))
        z = small_direct(1,1,2,b,0)-small_direct(1,1,2,b,1 << 2)
        same = readings(1,0,b) == readings(1,1,b)
        assert z == 4*int(same) == 4*int((t & 9) == 0 and bool(t & 2) == bool(t & 16))
        hits += int(same)
    assert hits == 4
    flags = [True]*17427
    for q in range(2, isqrt(17426)+1):
        if flags[q]:
            for i in range(q*q,17427,q):
                flags[i] = False
    primes = [p for p in range(2,17427) if flags[p]]
    cases = {'constant_one': 0, 'liouville': sum(1 << p for p in primes),
             'negative_on_primes_3_mod_4': sum(1 << p for p in primes if p % 4 == 3)}
    report = dict(batch0=[mult[0,1,k] for k in range(2)],
                  batch1={str(H):[mult[1,H,k] for k in range(8)] for H in range(1,5)},
                  negative_first_sign_count=hits, input_cylinders=32,
                  paired_tests=sum(len(c) for c in counters.values()),
                  results={key:decide(counters,mult,b) for key,b in cases.items()})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
