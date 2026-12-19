import os
from _bisect import bisect_left, bisect_right
from itertools import accumulate


class SearchLimit(Exception):
    pass


def meet(items, cap, subset=False):
    # Store sums on the left and residual capacities on the right.
    # The low 46 bits encode values, complemented on the right. Since
    # 36 * 10**12 < 2**46, comparing a sum with a residual tests fit.
    mask = (1 << 46) - 1
    if subset:
        nums = sorted(w for w, v in items)
    else:
        nums = sorted((w << 46) + v for w, v in items)
        cap = (cap << 46) + mask
    remaining = sum(nums)
    mid = len(nums) // 2
    if min(cap, remaining - cap) * 3 < remaining:
        mid -= 1
    a = [0]
    for w in nums[:mid]:
        a += [x + w for x in a[:bisect_right(a, cap - w)]]
        a.sort()
    best = 0
    b = [cap]
    for w in reversed(nums[mid:]):
        b += [x - w for x in b[bisect_left(b, w):]]
        b.sort()
        # Finish any branch that can take all remaining items immediately.
        remaining -= w
        k = bisect_left(b, remaining)
        if k < len(b):
            if subset:
                value = cap - b[k] + remaining
            else:
                value = (remaining & mask) + mask - min(x & mask for x in b[k:])
            best = max(best, value)
            del b[k:]
    a.append(cap + 1)
    i = j = peak = 0
    if subset:
        # Only the smallest residual for each predecessor can win.
        while i < len(b):
            x = b[i]
            j = bisect_right(a, x, j)
            value = cap - (x - a[j - 1])
            if value > best:
                best = value
                if best == cap:
                    break
            i = bisect_left(b, a[j], i + 1)
    else:
        for x in b:
            while a[j] <= x:
                value = a[j] & mask
                if value > peak:
                    peak = value
                j += 1
            value = peak + (mask - (x & mask))
            if value > best:
                best = value
    return best


def by_density(items, cap, inverse, budget):
    # Distinct ratios differ by at least 10**-24. This key orders them exactly.
    items.sort(key=lambda p: (p[1] << 80) // p[0], reverse=True)
    w, v = zip(*items)
    pw = [0, *accumulate(w)]
    pv = [0, *accumulate(v)]
    n = len(w)
    best = max(v)

    def visit(i, room, value):
        nonlocal best, budget
        while i < n and w[i] > room:
            i += 1
        if i == n:
            return
        limit = room + pw[i]
        base = value - pv[i]
        j = bisect_right(pw, limit) - 1
        gain = base + pv[j]
        if gain > best:
            best = gain
        if j == n:
            return
        rem = limit - pw[j]
        if inverse:
            # When v = w - cost, improving on the heaviest prefix
            # requires paying for at least one more item.
            if gain + rem - inverse <= best:
                return
        elif rem * v[j] < (best - gain + 1) * w[j]:
            return
        budget -= j - i + 1
        if budget < 0:
            raise SearchLimit
        # Partition the search by the first item skipped in the prefix.
        for h in range(j, i - 1, -1):
            visit(h + 1, limit - pw[h], base + pv[h])

    visit(0, cap, 0)
    return best


def by_count(items, cap, delta, budget):
    n = len(items)
    high, low = delta[0], delta[-1]
    items.sort()
    w, v = zip(*items)
    pw = [0, *accumulate(w)]
    pv = [0, *accumulate(v)]
    k = bisect_right(pw, cap) - 1
    best = pv[k]
    bonus = [0, *accumulate(delta)]
    by_weight = 10 * high <= 11 * low

    # Start with a prefix of k items. The next omitted item h is replaced
    # by j, leaving only positions after h free for subsequent changes.
    def exchange(i, j, room, value):
        nonlocal best, budget
        budget -= 1
        if budget < 0:
            raise SearchLimit
        if room >= 0 and value > best:
            best = value
        if j == n:
            return
        if by_weight:
            if room < w[j] - w[j - 1]:
                return
            # All changes of the final slot can be handled together.
            end = bisect_right(w, room + w[j - 1], j + 1)
            gain = v[end - 1] if low == high else max(v[j:end])
            best = max(best, value - v[j - 1] + gain)
            h = j - 2
            limit = w[j] - room
        else:
            # Later replacements only increase cost. To improve on best,
            # the next swap must still leave enough score to reach best+1.
            h = j - 1
            limit = cost[j] - price * room + scale * (best + 1 - value)
        while h >= i and cost[h] >= limit:
            exchange(h + 1, j + 1, room + w[h] - w[j], value + v[j] - v[h])
            h -= 1

    cost = w
    if not by_weight:
        top = sorted(items, key=lambda p: -p[1])
    while k and cap + bonus[k] > best:
        weight, value = pw[k], pv[k]
        if not by_weight:
            over_v = sum(y for x, y in top[:k])
            if over_v <= best:
                break
            over_w = sum(x for x, y in top[:k])
            if over_w <= cap:
                return over_v
            # Price each unit of weight by the slope between a feasible
            # and an overweight k-set. Any nonnegative price is valid.
            # Refinement only tightens the bound used by exchange().
            fit_w, fit_v = weight, value
            for _ in range(4):
                scale, price = over_w - fit_w, over_v - fit_v
                cost, w, v = zip(*sorted((price * x - scale * y, x, y) for x, y in items))
                weight, value = sum(w[:k]), sum(v[:k])
                if weight == cap or (value - fit_v) * scale == (weight - fit_w) * price:
                    break
                if weight < cap:
                    fit_w, fit_v = weight, value
                else:
                    over_w, over_v = weight, value
        exchange(0, k, cap - weight, value)
        k -= 1
    return best


def solve_instance(items, cap, sw, sv):
    if sw <= cap:
        return sv
    n = len(items)
    if items.count(items[0]) == n:
        return cap // items[0][0] * items[0][1]
    delta = sorted((y - x for x, y in items), reverse=True)
    high, low = delta[0], delta[-1]
    if low >= 0 and high <= 2:
        # Each row is a bitset of attainable values for total bonus v-w.
        # Profit ceilings have values in units of 3. Subset sum uses one row.
        unit = 3 if high and all(y % 3 == 0 for x, y in items) else 1
        stride = sv // unit + 1
        if (sv - sw + 1) * stride > min(5000000, 350 << (n // 2)):
            return meet(items, cap, high == 0)
        bits = 1
        for shift in sorted((y - x) * stride + y // unit for x, y in items):
            bits |= bits << shift
        best = 0
        for d in range(sv - sw, -1, -1):
            limit = (cap + d) // unit
            if limit <= best:
                break
            row = (bits >> (d * stride)) & ((2 << limit) - 1)
            best = max(best, row.bit_length() - 1)
        return unit * best

    # The budget changes the algorithm only. The fallback considers every
    # feasible half-set, regardless of which branches have been visited.
    budget = min(6000, 1 << (n // 2))
    try:
        if low >= 0 and (10 * high <= 11 * low or 10 * high * n <= sw):
            return by_count(items, cap, delta, budget)
        return by_density(items, cap, -low if low == high else 0, budget)
    except SearchLimit:
        return meet(items, cap)


def main():
    indir = os.getenv('MAKEFUN_INPUT_DIR', '/input')
    outdir = os.getenv('MAKEFUN_OUTPUT_DIR', '/output')
    name = next(s for s in os.listdir(indir) if s.endswith('.in'))
    numbers = iter(map(int, open(indir + '/' + name, 'rb').read().split()))
    answers = []
    for _ in range(next(numbers)):
        n, cap = next(numbers), next(numbers)
        items = []
        sw = sv = 0
        for _ in range(n):
            w, v = next(numbers), next(numbers)
            if w <= cap:
                items.append((w, v))
                sw += w
                sv += v
        answers.append(str(solve_instance(items, cap, sw, sv)))
    with open(outdir + '/' + name[:-2] + 'out', 'w') as out:
        out.write('\n'.join(answers) + '\n')


if __name__ == '__main__':
    main()
