"""Exact recursive moment recovery over Gaussian rationals.

This is an executable specialization of the recursive Prony proposition in PositiveProbe.tex:
the node coordinates and coefficients must all lie in Q(i). The paper's
exact-arithmetic result allows arbitrary complex coordinates. This code
does not perform numerical root finding or silently round near collisions.
"""
from sympy import Poly, QQ_I as Q, symbols


def cross(d, limit):
    """Indices a in N^d for which product(a_i+1) <= limit."""
    if d == 0:
        if limit >= 1:
            yield ()
        return
    for q in range(limit):
        for beta in cross(d-1, limit//(q+1)):
            yield beta + (q,)


def _recurrence(values):
    """Berlekamp--Massey over Q(i); C[0]=1, sum_j C[j] m[n-j]=0."""
    C, B = [Q.one], [Q.one]
    length, shift, last = 0, 1, Q.one
    for n, value in enumerate(values):
        discrepancy = value
        for j in range(1, length+1):
            discrepancy += C[j]*values[n-j]
        if not discrepancy:
            shift += 1
            continue
        old = C.copy()
        C += [Q.zero]*max(0, shift+len(B)-len(C))
        scale = discrepancy/last
        for j, coef in enumerate(B):
            C[shift+j] -= scale*coef
        if 2*length <= n:
            length = n+1-length
            B, last, shift = old, discrepancy, 1
        else:
            shift += 1
    return C[:length+1]


def _next(values):
    """Correct for a group of l nodes as soon as len(values) >= 2*l.

    Predictions for larger groups may be arbitrary. The residual step in
    recover() corrects all such errors before the next slice is processed.
    """
    C = _recurrence(values)
    if 2*(len(C)-1) > len(values):
        return Q.zero
    return -sum((C[j]*values[-j] for j in range(1,len(C))), Q.zero)


def _prony(values, limit):
    """Recover an exponential sum with at most limit nonzero nodes."""
    C = _recurrence(values)
    m = len(C)-1
    if m > limit:
        raise ValueError("Too many distinct nodes")
    if not m:
        return {}
    poly = Poly.from_list(C, symbols("X"), domain=Q)
    roots = [Q.convert(z) for z in poly.ground_roots()]
    if len(roots) != m or Q.zero in roots:
        raise ValueError("Example must have distinct nonzero roots in Q(i)")
    ans = {}
    # The Lagrange numerator for node z is poly(X)/(X-z).
    for z in roots:
        numerator = [Q.one]
        for c in C[1:m]:
            numerator.append(c + z*numerator[-1])
        denominator = Q.one
        for w in roots:
            if w != z:
                denominator *= (z-w)
        weight = sum((q*v for q,v in zip(reversed(numerator),values)), Q.zero)
        ans[(z,)] = weight/denominator
    return ans


def evaluate(terms, alpha):
    """Evaluate a dictionary mapping node tuples to weights."""
    value = Q.zero
    for node, weight in terms.items():
        term = weight
        for z, degree in zip(node, alpha):
            term *= z**degree
        value += term
    return value


def recover(samples, d, limit):
    """Given values indexed by cross(d, 2**d*limit), recover node weights.

    samples must be a mapping on the prescribed downward-closed set.
    The bounds and exact-arithmetic promises are as in the paper.
    """
    if d < 1 or limit < 1:
        raise ValueError("Dimension and node bound must be positive")
    if d == 1:
        return _prony([Q.convert(samples[(q,)]) for q in range(2*limit)], limit)

    groups = {}
    for q in range(2*limit):
        predicted = {prefix: _next(seq) for prefix,seq in groups.items()}
        bound = limit // (q//2+1)
        residual = {}
        for beta in cross(d-1, 2**(d-1)*bound):
            residual[beta] = Q.convert(samples[beta+(q,)]) - evaluate(predicted, beta)
        correction = recover(residual, d-1, bound)
        for prefix in correction:
            groups.setdefault(prefix, [Q.zero]*q)
        for prefix, seq in groups.items():
            seq.append(predicted.get(prefix,Q.zero)+correction.get(prefix,Q.zero))

    result = {}
    for prefix, seq in groups.items():
        for (last,), weight in _prony(seq, limit).items():
            result[prefix+(last,)] = weight
    return result

