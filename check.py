"""Independent finite checks of the two most delicate local transformations."""
from itertools import combinations, permutations, product


def require(test):
    if not test:
        raise AssertionError("counterexample")


def splice():
    # Each inter-cut piece has specified first and last owners. States
    # at the three cuts are equal; all internal contributions cancel.
    count = 0
    for ranks in combinations(range(9), 6):
        for sign in (1, -1):
            a, b, c, z, y, x = ranks[::sign]
            for cuts in permutations(((a, x), (b, y), (c, z))):
                (p, u), (v, w), (r, s) = cuts
                new = [(p, w), (r, u), (v, s)]
                require(all(i != j for i, j in new))
                require(sum(i*j for i, j in cuts) < sum(i*j for i, j in new))
                count += 1
    print("oriented triples and cut orders:", count)


def buckets():
    # One target unary type; the first class owns the center (which
    # need not have the target type). Check the actual number outside.
    count = 0
    for a in product(range(7), repeat=6):
        h = [min(4, t) for t in a]
        predicted = sum(b*(min(4, h.count(b)) - int(h[0] == b))
                        for b in range(1, 5))
        for near in range(3):
            require((predicted > near) == (sum(a[1:]) > near))
        for local in range(4):
            require((h[0] > local) == (a[0] > local))
        count += 1
    print("six-class histograms:", count)


def masks():
    count = 0
    for n in range(1, 6):
        codes = ["1110" + "".join(b + "0" for b in bits)
                 for bits in product("01", repeat=n)]
        for x, y in product(codes, repeat=2):
            s = x + y + "000"
            require([i for i in range(len(s)) if s.startswith("111", i)]
                    == [0, len(x)])
            count += 1
    print("block pairs:", count)


if __name__ == "__main__":
    splice()
    buckets()
    masks()
