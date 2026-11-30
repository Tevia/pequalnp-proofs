"""Restrictions f|x_i=b in the insertBit convention of essential_drop, and essentiality witnesses."""
def insert_bit(x, i, b):
    lo = x & ((1 << i) - 1); hi = x >> i
    return lo | (int(b) << i) | (hi << (i + 1))

def restrict(T, n, i, b):
    """Table of g(x) = f(insertBit i b x), g on n-1 inputs."""
    return sum(((T >> insert_bit(x, i, b)) & 1) << x for x in range(2 ** (n - 1)))

def essential_witness(T, n, i):
    """x0, x1 differing only at bit i with f(x0) != f(x1), or None."""
    for x in range(2 ** n):
        if not (x >> i) & 1:
            y = x | (1 << i)
            if ((T >> x) & 1) != ((T >> y) & 1): return x, y
    return None

def nonconst_witness(T, n):
    a = [x for x in range(2 ** n) if (T >> x) & 1]
    z = [x for x in range(2 ** n) if not (T >> x) & 1]
    return (z[0], a[0]) if a and z else None
