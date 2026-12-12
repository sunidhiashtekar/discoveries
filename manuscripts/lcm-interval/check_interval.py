"""Replay the descending-radix construction against the original LCM equation."""
from math import factorial, lcm
from random import Random


def prime_powers(k):
    value = factorial(k)
    remaining = value
    powers = []
    for p in range(2, k + 1):
        power = 1
        while remaining % p == 0:
            power *= p
            remaining //= p
        if power > 1:
            powers.append(power)
    assert remaining == 1
    return powers


def witness(k, d):
    fixed = prime_powers(k)
    slots = k - len(fixed)
    sizes = [1]
    for i in range(slots):
        sizes.append(sizes[-1] * (k - i))
    if not 0 <= d < sizes[-1]:
        raise ValueError("increment outside the proved interval")
    increment = d
    extra = []
    for P in reversed(sizes[:-1]):
        if increment < P:
            extra.append(1)
        else:
            digit, increment = divmod(increment + 1, P)
            extra.append(digit * P)
    numbers = fixed + extra
    assert len(numbers) == k and all(x > 0 for x in numbers)
    assert sum(numbers) == sum(fixed) + slots + d
    assert lcm(*numbers) == factorial(k)
    return numbers


if __name__ == "__main__":
    rng = Random(507228)
    checked = 0
    for k in range(3, 101):
        powers = prime_powers(k)
        slots = k - len(powers)
        width = factorial(k) // factorial(len(powers))
        test = range(width) if width <= 80000 else {0, 1, width-1, *(rng.randrange(width) for _ in range(120))}
        for d in test:
            witness(k, d)
            checked += 1
        if k in (8, 9, 10, 16, 32):
            least = sum(powers) + slots
            print(k, least, width, least + width - 1)
    print("directly verified witnesses", checked)
