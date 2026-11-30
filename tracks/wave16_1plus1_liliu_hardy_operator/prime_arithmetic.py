"""Integer prime-power enumeration and numerical diagnostic scales."""

import math
import numpy as np


def prime_mask(n):
    p = np.ones(n + 1, dtype=bool)
    p[:2] = False
    for d in range(2, math.isqrt(n) + 1):
        if p[d]:
            p[d * d :: d] = False
    return p


TWIN = 0.6601618158468695739


def factors(n):
    ans = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ans.append(n)
    return ans


def series(n):
    return 2 * TWIN * math.prod((p - 1) / (p - 2) for p in factors(n) if p > 2)


def mangoldt(limit, modulus):
    """Store the base prime, including for all proper powers, or zero."""
    prime = prime_mask(limit)
    base = np.zeros(limit + 1, dtype=np.int64)
    for p in np.flatnonzero(prime):
        p = int(p)
        if modulus % p:
            n = p
            while n <= limit:
                base[n] = p
                n *= p
    return base


def delta(n):
    return math.sqrt(series(n) / n) * math.log(n) ** 1.5
