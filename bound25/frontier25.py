"""A rational feasible point for one 25-input relaxation. It is not a code."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

from check_bounds import expand, kernel, read_row, require
from split_bounds import System


def check():
    s = System(25, ('w6',), 6)
    v = json.loads(Path(__file__).with_suffix('.json').read_text())
    require(len(v) == s.dim and all(type(x) is int and x >= 0 for x in v)
            and v[0] > 0, 'incorrect coset multiplicities')

    def value(row):
        return Fraction(sum(x*y for x, y in zip(row, v)), v[0])

    require(value(s.unit) == 1, 'missing zero word')
    columns = list(expand(s))
    for j in product(*(range(n+1) for n in s.sizes)):
        idx = ','.join(map(str, j))
        require(value(read_row(s, columns, None, 'M'+idx)) == 0, 'MacWilliams')
        require(value(read_row(s, columns, None, 'T'+idx)) >= 0, 'pure-state probability')

    a = [value(s.count(0, 2*j)) for j in range(13)]
    b = [value(s.count(1, 2*j+2)) for j in range(13)]
    require(a[0] == 1 and sum(a) == 4**12 and sum(b) == 3*4**12, 'total')
    require(all(z >= 0 and z % 3 == 0 for z in a[1:]+b), 'scalar orbits')
    require(a[1:4] == [0, 0, 216] and b[:3] == [0, 0, 180], 'low weights')

    def sphere(k):
        return sum(c*(-1)**j * 3**(12-j) * kernel(2, 25, k, 2*j)
                   for j, c in enumerate(a))

    # m=12. The common factor 3^13 cancels in the ratio of diagonal sums.
    x, y = 7*2**10, 2*2**10
    require(sphere(0) == x*x-x*y+y*y > 0, 'Eisenstein norm')
    require(18*sphere(3) >= 5*a[3]*sphere(0), 'triple inequality')
    margin = sum((3*u-w)*(-1)**j * 7**(12-j) for j, (u, w) in enumerate(zip(a, b)))
    require(margin == -2818572288, 'threshold margin')
    disjoint = value([sum(z for wt, z in col if wt == (0, 0, 6)) for col in columns])
    require(disjoint == Fraction(38736, 265), 'fractional count')
    print(f'25-input relaxation passes the linear tests. Margin {margin}.')
    print(f'This split would require {disjoint} disjoint weight-six words.')


if __name__ == '__main__':
    check()
