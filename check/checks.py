"""Finite spot checks of the manuscript's algebra. Run with Python 3.9+."""
from itertools import permutations, product
from random import Random


def mixture():
    p = 7
    inv = lambda x: pow(x, -1, p)
    count = 0
    for d0, d1, d2, d3, d4 in permutations(range(1, p), 5):
        for a, b in product(range(p), repeat=2):
            z = lambda d: (a + d*b) % p
            s = (d2-d1) * inv(d0-d1) * z(d0) % p
            r = (d2-d0) * inv(d1-d0) * z(d1) % p
            assert (s+r) % p == z(d2)
            assert (s*inv(d2-d1)+r*inv(d2-d0)) % p == b
            assert (-d1*s*inv(d2-d1)-d0*r*inv(d2-d0)) % p == a
            for j in (d3, d4):
                left = (j-d1)*inv(d2-d1) % p
                right = (j-d0)*inv(d2-d0) % p
                assert (left*s+right*r) % p == z(j)
                assert right*inv(left) % p == (d2-d1)*(j-d0)*inv((d2-d0)*(j-d1)) % p
            count += 1
    print(count, 'scalar tuples with both inverse and forward identities over F7')


def rank(rows, p):
    rows = [list(row) for row in rows]
    k = 0
    for j in range(len(rows[0]) if rows else 0):
        i = next((i for i in range(k,len(rows)) if rows[i][j]%p),None)
        if i is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        factor = pow(rows[k][j],-1,p)
        rows[k] = [(x*factor)%p for x in rows[k]]
        for i in range(k+1,len(rows)):
            pivot = rows[i][j]
            rows[i] = [(x-pivot*y)%p for x,y in zip(rows[i],rows[k])]
        k += 1
    return k


def graph():
    rng = Random(31122026)
    p = 7
    count = 0
    for m in range(1,9):
        for t in range(100):
            a, b = [[rng.randrange(p) for j in range(m)] for _ in range(2)]
            n = [[rng.randrange(p) for j in range(m)] for i in range(m)]
            n[-1] = [0]*m if t%2 else n[-1]
            comm = [[n[i][j]*(a[j]-b[i]) for j in range(m)] for i in range(m)]
            obs = [[int(i==j) for j in range(m)] +
                   [a[j]*int(i==j) for j in range(m)] for i in range(m)]
            obs += [n[i]+[b[i]*v for v in n[i]] for i in range(m)]
            assert rank(obs,p) == m + rank(comm,p)
            count += 1
    print(count, 'graph ranks with zero entries allowed, including singular maps')


def rank_erasure():
    count = 0
    for p, n in [(2,3),(3,2)]:
        for data in product(range(p),repeat=n*n):
            mat = [data[i*n:i*n+n] for i in range(n)]
            if rank(mat,p)!=n:
                continue
            total = 0
            for bits in product(range(2), repeat=2*n):
                sub = [[mat[i][j] for j in range(n) if bits[j]]
                       for i in range(n) if not bits[n+i]]
                total += rank(sub,p)
            assert 4*total >= n*4**n
            count += 1
    print(count, 'invertible matrices with all row and column erasure masks')


def cyclic():
    cases = 0
    for m in range(2,20):
        size = m*(m+1)
        for scale in [m,m+1]:
            noise = [(scale*i)%size for i in range(size)]
            assert len(set(noise)) == size//scale
            assert all(noise.count(v)==scale for v in set(noise))
            assert all((a+c)%size%scale == a for a in range(scale) for c in set(noise))
            cases += 1
    print(cases, 'cyclic maps with all preimages and coset representatives')


def loop_rows():
    """On a repeated question the two slots read one and the same answer."""
    count = 0
    for width in range(6):
        masks = range(1 << width)
        for u, v, answer in product(masks, repeat=3):
            # Directly evaluate the two slots, one bit at a time.
            value = sum(((u >> i & 1) + (v >> i & 1)) * (answer >> i & 1)
                        for i in range(width))
            for constant in (0, 1):
                combined = bin((u ^ v) & answer).count('1') + constant
                assert (value + constant) % 2 == combined % 2
                count += 1
    print(count, 'parity rows for repeated questions of widths zero through five')


if __name__ == '__main__':
    mixture()
    graph()
    rank_erasure()
    cyclic()
    loop_rows()
