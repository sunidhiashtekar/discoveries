"""Batch trial products in a fixed arithmetic progression using polynomial samples."""
from math import gcd, isqrt
from flint import fmpz, fmpz_mod_poly_ctx


def double_samples(ring, samples, width, needed):
    # For a degree-width polynomial f, (1-z)^(width+1) times its
    # sampled generating series is a polynomial of degree at most width.
    length = 2*needed
    denominator = ring([1, -1])**(width+1)
    numerator = ring(samples).mul_low(denominator, width+1)
    extended = numerator.mul_low(denominator.inverse_series_trunc(length), length)
    return [int(extended[2*i]*extended[2*i+1]) for i in range(needed)]


def next_sample_block(ring, modulus, width):
    # Evaluate the polynomial at width+1 through 2*width+1 from its
    # samples at 0 through width by the Lagrange interpolation formula.
    last = 2*width+1
    factorial = [fmpz(1)]
    for i in range(1,last+1):
        factorial.append(factorial[-1]*i % modulus)
    # The caller handles nonunits using the denominator-free recurrence.
    if gcd(factorial[-1], modulus) != 1:
        den = ring([1, -1])**(width+1)
        size = last+1
        inv = den.inverse_series_trunc(size)

        def advance(samples):
            numerator = ring(samples).mul_low(den, width+1)
            series = numerator.mul_low(inv, size)
            return [int(series[i]) for i in range(width+1, size)]
        return advance

    invfact = [fmpz(1)]*(last+1)
    invfact[-1] = pow(factorial[-1], -1, modulus)
    for i in range(last,0,-1):
        invfact[i-1] = invfact[i]*i % modulus
    weights = [(-1 if (width-i)%2 else 1)*invfact[i]*invfact[width-i] % modulus for i in range(width+1)]
    scale = [factorial[width+1+i]*invfact[i] % modulus for i in range(width+1)]
    kernel = ring([0]+[factorial[i-1]*invfact[i] % modulus for i in range(1,last+1)])

    def advance(samples):
        weighted = ring([v*w % modulus for v,w in zip(samples,weights,strict=True)])
        product = weighted.mul_low(kernel,last+1)
        return [int(fmpz(int(product[width+1+i]))*scale[i] % modulus) for i in range(width+1)]
    return advance


def progression_gcd(c, step, lower, upper, max_width=65536, progress=None):
    if max_width < 1 or max_width & (max_width-1):
        raise ValueError("max_width must be a positive power of two")
    start = (lower-1)//step+1
    count = (upper-1)//step-start+1
    if count <= 0:
        return 1
    width = min(max_width, 1<<isqrt(count-1).bit_length())
    blocks, tail = divmod(count, width)
    ring = fmpz_mod_poly_ctx(c)
    modulus = fmpz(c)
    samples = [1+step*start,1+step*(start+1)]
    d = 1
    while d < width:
        needed = min(2*d+1,blocks) if 2*d==width else 2*d+1
        samples = double_samples(ring,samples,d,needed)
        d *= 2
    advance = next_sample_block(ring,modulus,width) if blocks>width+1 else None
    done = 0
    while done<blocks:
        take = min(len(samples), blocks-done)
        value = fmpz(1)
        for v in samples[:take]:
            value = value*v % modulus
        g = gcd(value,c)
        if g>1:
            return g
        done += take
        if progress:
            progress(1+step*(start+done*width-1),upper)
        if done<blocks:
            samples = advance(samples)
    value = fmpz(1)
    for j in range(count-tail,count):
        value = value*(1+step*(start+j)) % modulus
    return gcd(value,c)
