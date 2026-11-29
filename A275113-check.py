"""Enumerate fixed polyominoes and compare the two minimum wall sizes."""

from math import isqrt


FOUR = ((-1, 0), (1, 0), (0, -1), (0, 1))
BUFFER = tuple((x, y) for x in (-1, 0, 1) for y in (-1, 0, 1))


def expand(shape, steps):
    return {(x + dx, y + dy) for x, y in shape for dx, dy in steps}


def normalize(shape):
    x0 = min(x for x, _ in shape)
    y0 = min(y for _, y in shape)
    return frozenset((x - x0, y - y0) for x, y in shape)


def check(limit):
    shapes = {frozenset({(0, 0)})}
    for n in range(1, limit + 1):
        ordinary, buffered = [], []
        larger = set()
        for shape in shapes:
            wall = expand(shape, FOUR) - shape
            garden = expand(shape, BUFFER)
            ordinary.append(len(wall))
            buffered.append(len(expand(garden, FOUR) - garden))
            if n < limit:
                larger.update(normalize(shape | {cell}) for cell in wall)
        # For positive m, ceil(sqrt(m)) = 1 + isqrt(m - 1).
        expected = 3 + isqrt(8 * n - 5)
        assert min(ordinary) == expected and min(buffered) == expected + 8
        print(n, len(shapes), min(ordinary), min(buffered), flush=True)
        shapes = larger


if __name__ == "__main__":
    check(10)
