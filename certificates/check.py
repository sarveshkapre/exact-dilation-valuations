"""Check binary-partition dilation claims by three exact-integer computations.

Use --check to compare with the bundled exact-integer report. Otherwise the
deterministic report is written to stdout. All calculations use the standard library.
"""
import argparse
from pathlib import Path
from itertools import zip_longest
from math import comb
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def order2(value):
    require(value != 0, "valuation of zero")
    return (value & -value).bit_length() - 1


def partition_product(colors, bound):
    """One unlimited geometric factor per (size, color)."""
    values = [1] + [0] * bound
    size = 1
    while size <= bound:
        for _ in range(colors):
            for n in range(size, bound + 1):
                values[n] += values[n - size]
        size *= 2
    return values


def logarithmic_coefficients(colors, bound):
    """Use xB'/B from the product, independently of the geometric-factor DP."""
    result = [1]
    divisor_sums = [0] + [(2 * (j & -j) - 1) for j in range(1, bound + 1)]
    for n in range(1, bound + 1):
        numerator = colors * sum(divisor_sums[j] * result[n-j] for j in range(1, n+1))
        value, remainder = divmod(numerator, n)
        require(remainder == 0, f"nonintegral coefficient at {(colors, n)}")
        result.append(value)
    return result


def convolve(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def linear_power(sign, exponent):
    return [sign**i * comb(exponent, i) for i in range(exponent+1)]


def seven_certificates():
    rows = [[1]]
    for j in range(1, 9):
        rows.append(convolve(rows[-1], linear_power(1, 7*j))[::2])
    result = []
    for level, exponent in ((5, 7), (6, 9), (7, 12)):
        lower = level - 1
        factor = 2**exponent
        cleared_lower = convolve(rows[lower], linear_power(-1, 14))
        delta = [a-b for a, b in zip_longest(rows[level+1], cleared_lower, fillvalue=0)]
        target = [0] + [factor*a for a in linear_power(-1, 7*lower+5)]
        for i, (a, b) in enumerate(zip_longest(delta, target, fillvalue=0)):
            require((a-b) % (2*factor) == 0, f"certificate error k={level}, coefficient={i}")
        result.append(dict(level=level, exponent=exponent, degree_checked=len(delta)-1,
                           nonzero_degrees=[i for i, a in enumerate(delta) if a % (2*factor)],
                           cleared_difference_coefficients=delta))
    return result


def section_rows_y(colors, depth):
    """F_l from the closed even-binomial expansion, in the y monomial basis.

    Precompute the same rows more efficiently via Newton's recurrence; compare
    every row through l=32 with the direct closed expansion.
    """
    max_power = colors*depth
    rows = [[1], [0, 1]]
    for _ in range(2, max_power+1):
        rows.append([0] + [2*a-b for a, b in zip_longest(rows[-1], rows[-2], fillvalue=0)])
    for power, row in enumerate(rows[:33]):
        check = [0]*(power+1)
        for j in range(power//2+1):
            for i in range(j+1):
                check[power-j+i] += comb(power, 2*j)*comb(j, i)*(-1)**(j-i)
        require(check == row, f"even-binomial expansion l={power}")
    row = [1]
    for _ in range(depth):
        previous = row
        row = [0]*(colors+len(previous))
        for i, a in enumerate(previous):
            if a:
                for j in range((colors+i+1)//2, colors+i+1):
                    row[j] += a*rows[colors+i][j]
    return previous, row


def anchor_checks():
    colors_checked = [*range(2, 34, 2), 48, 64]
    witnesses = {}
    for c in colors_checked:
        lower, higher = section_rows_y(c, c.bit_length()+1)
        delta = [hi-lo for hi, lo in zip_longest(higher, lower, fillvalue=0)]
        rho = 2**(order2(c)+1)
        require(sum(delta) == 0 and not any(delta[:c+1]), f"endpoints c={c}")
        for j, a in enumerate(delta[c+2:], start=2):
            modulus = rho*2**j
            require(a % modulus == (modulus//2 if j == 2 else 0), f"anchor c={c}, j={j}")
        if c in (2, 4, 6, 8):
            witnesses[str(c)] = delta[c:]
    return colors_checked, witnesses


def report():
    bound = 8192
    consecutive = two_step = seven = 0
    for c in [*range(2, 41, 2), 7, 1]:
        values = partition_product(c, bound)
        require(values[:97] == logarithmic_coefficients(c, 96), f"log derivative c={c}")
        if c == 1:
            require((values[4], values[16]) == (4, 36), "one-color check")
        elif c == 7:
            witness = [values[16], values[64], (values[64]-values[16]) % 1024]
            require(witness == [5586084, 346264420529188, 896], "seven-color witness")
            for k, e in ((5, 7), (6, 9), (7, 12)):
                for n in range(1 + (bound >> (k+1))):
                    delta = values[n << (k+1)] - values[n << (k-1)]
                    require((delta - (n << e)) % (2 << e) == 0, f"seven k={k}, n={n}")
                    seven += 1
        else:
            s = c.bit_length()
            loss = s - 1 - order2(c)
            for k in range(s, bound.bit_length()-1):
                for n in range(1, (bound >> (k+1))+1):
                    upper = values[n << (k+1)]
                    expected = k+1-loss+order2(n)
                    require(order2(upper-values[n << k]) == expected, f"one step {(c,k,n)}")
                    consecutive += 1
                    if k >= s+1:
                        require(order2(upper-values[n << (k-1)]) == expected-1,
                                f"two steps {(c,k,n)}")
                        two_step += 1
    colors_checked, initial_witnesses = anchor_checks()
    return dict(max_partition_index=bound, even_consecutive=consecutive, even_two_step=two_step,
                seven_product_cases=seven, seven_witness_b16_b64_remainder=witness,
                even_initial_rows=colors_checked, even_initial_witnesses=initial_witnesses,
                seven_polynomials=seven_certificates())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the bundled certificates")
    args = parser.parse_args()
    result = json.dumps(report(), indent=2) + "\n"
    if args.check:
        require(result == Path(__file__).with_name("expected.json").read_text(encoding="utf-8"),
                "bundled certificates do not match recomputation")
        print("All polynomial certificates and partition counts reproduced.")
    else:
        print(result, end="")
