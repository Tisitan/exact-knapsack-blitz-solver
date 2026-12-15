import os
from _bisect import bisect_right, bisect_left

SH = 46
MASK = (1 << SH) - 1


def sort_ratio(items):
    items.sort(key=lambda x: x[1] / x[0], reverse=True)
    n = len(items)
    ws = [0] * n
    vs = [0] * n
    ok = True
    pw = pv = 0
    for i in range(n):
        w, v = items[i]
        if i:
            if v * pw > pv * w:
                ok = False
                break
        ws[i] = w
        vs[i] = v
        pw = w
        pv = v
    if not ok:
        from functools import cmp_to_key

        def cmp(a, b):
            l = a[1] * b[0]
            r = b[1] * a[0]
            return -1 if l > r else (1 if l < r else 0)

        items.sort(key=cmp_to_key(cmp))
        ws = [x[0] for x in items]
        vs = [x[1] for x in items]
    return ws, vs


def solve_subset(items, W, sw, sv):
    ws = [w for w, v in items]
    n = len(ws)
    g = ws[0]
    if g > 1:
        for w in ws[1:]:
            if g == 1:
                break
            a, b = g, w
            while b:
                a, b = b, a % b
            g = a
        if g > 1:
            ws = [w // g for w in ws]
            W //= g
    n = len(ws)
    if W <= 10000000 and n * W <= 6000 * (1 << (n >> 1)):
        mask = (1 << (W + 1)) - 1
        bits = 1
        for w in ws:
            bits |= (bits << w) & mask
        ans = bits.bit_length() - 1
        return ans * g if g > 1 else ans
    m = n >> 1
    A = [0]
    for w in ws[:m]:
        A += [x + w for x in A]
    B = [0]
    for w in ws[m:]:
        B += [x + w for x in B]
    A.sort()
    B.sort()
    la = bisect_right(A, W)
    lb = bisect_right(B, W)
    i = 0
    j = lb - 1
    best = 0
    while i < la and j >= 0:
        s = A[i] + B[j]
        if s <= W:
            if s > best:
                best = s
                if best == W:
                    break
            i += 1
        else:
            j -= 1
    return best * g if g > 1 else best


def solve_profit_bitset(items, W):
    n = len(items)
    arr = [(v - w, w) for w, v in items]
    arr.sort()
    mask = (1 << (W + 1)) - 1
    B = [0] * (2 * n + 1)
    B[0] = 1
    maxk = 0
    for d, w in arr:
        if d == 0:
            B[0] |= (B[0] << w) & mask
        else:
            for k in range(maxk, -1, -1):
                B[k + d] |= (B[k] << w) & mask
            maxk += d
    ans = 0
    for k in range(maxk + 1):
        b = B[k]
        if b:
            val = b.bit_length() - 1 + k
            if val > ans:
                ans = val
    return ans


def solve_mitm(items, W):
    n = len(items)
    m = n >> 1
    lim = (W + 1) << SH
    A = [0]
    sw_a = 0
    for w, v in items[:m]:
        sw_a += w
    if sw_a > W:
        for w, v in items[:m]:
            c = (w << SH) | v
            A += [y for x in A if (y := x + c) < lim]
    else:
        for w, v in items[:m]:
            c = (w << SH) | v
            A += [x + c for x in A]
    B = [0]
    sw_b = 0
    for w, v in items[m:]:
        sw_b += w
    if sw_b > W:
        for w, v in items[m:]:
            c = (w << SH) | v
            B += [y for x in B if (y := x + c) < lim]
    else:
        for w, v in items[m:]:
            c = (w << SH) | v
            B += [x + c for x in B]
    A.sort()
    B.sort()
    pa = [0]
    mv = 0
    for x in A:
        v = x & MASK
        if v > mv:
            mv = v
            pa.append(x)
    best = 0
    j = len(pa) - 1
    for x in B:
        wb = x >> SH
        if wb > W:
            break
        lm = W - wb
        t = (lm + 1) << SH
        while pa[j] >= t:
            j -= 1
        val = (x & MASK) + (pa[j] & MASK)
        if val > best:
            best = val
    return best


def solve_bnb(items, W, limit, C=0):
    ws, vs = sort_ratio(list(items))
    n = len(ws)
    pw = [0] * (n + 1)
    pv = [0] * (n + 1)
    s = 0
    t = 0
    for i in range(n):
        s += ws[i]
        t += vs[i]
        pw[i + 1] = s
        pv[i + 1] = t
    svs = [0] * (n + 1)
    for i in range(n + 1):
        svs[i] = t - pv[i]
    tw = 0
    tv = 0
    for i in range(n):
        if tw + ws[i] <= W:
            tw += ws[i]
            tv += vs[i]
    best = tv
    mv = max(vs)
    if mv > best:
        best = mv
    br = bisect_right
    si = [0] * (n + 2)
    sc = [0] * (n + 2)
    scur = [0] * (n + 2)
    si[0] = 0
    sc[0] = W
    scur[0] = 0
    top = 1
    nodes = 0
    while top:
        top -= 1
        i = si[top]
        c = sc[top]
        cur = scur[top]
        nodes += 1
        if nodes > limit:
            return best, True
        while i < n and ws[i] > c:
            i += 1
        if i >= n:
            if cur > best:
                best = cur
            continue
        pwi = pw[i]
        j = br(pw, pwi + c) - 1
        B = cur + pv[j] - pv[i]
        if B > best:
            best = B
        if j == n:
            continue
        rem = c - (pw[j] - pwi)
        if C:
            if rem > C:
                if B + rem - C <= best:
                    continue
            else:
                if B <= best:
                    continue
        else:
            g = best - B
            if rem * vs[j] < (g + 1) * ws[j]:
                continue
        w = ws[i]
        v = vs[i]
        ip1 = i + 1
        if cur + svs[ip1] > best:
            si[top] = ip1
            sc[top] = c
            scur[top] = cur
            top += 1
        si[top] = ip1
        sc[top] = c - w
        scur[top] = cur + v
        top += 1
    return best, False


def solve_card(items, W, limit=200000):
    ws, vs = sort_ratio(list(items))
    n = len(ws)
    sws = sorted(ws)
    total = 0
    k0 = 0
    for w in sws:
        if total + w <= W:
            total += w
            k0 += 1
        else:
            break
    pair = sorted(zip(ws, vs))
    seed = sum(v for _, v in pair[:k0])
    svals = sorted(vs, reverse=True)
    topV = [0] * (k0 + 1)
    a = 0
    for k in range(1, k0 + 1):
        a += svals[k - 1]
        topV[k] = a
    deltas = [vs[i] - ws[i] for i in range(n)]
    sd = sorted(deltas, reverse=True)
    topD = [0] * (k0 + 1)
    a = 0
    for k in range(1, k0 + 1):
        a += sd[k - 1]
        topD[k] = a
    swdesc = sorted(ws, reverse=True)
    topW = [0] * (k0 + 1)
    a = 0
    for k in range(1, k0 + 1):
        a += swdesc[k - 1]
        topW[k] = a
    pw = [0] * (n + 1)
    pv = [0] * (n + 1)
    s = 0
    t = 0
    for i in range(n):
        s += ws[i]
        t += vs[i]
        pw[i + 1] = s
        pv[i + 1] = t
    NEG = -10**30
    INF = 10**30
    TOP = [[0] * (k0 + 1) for _ in range(n + 1)]
    BOT = [[0] * (k0 + 1) for _ in range(n + 1)]
    prevT = [0] + [NEG] * k0
    prevB = [0] + [INF] * k0
    TOP[n] = prevT
    BOT[n] = prevB
    for i in range(n - 1, -1, -1):
        vi = vs[i]
        wi = ws[i]
        cT = [0] * (k0 + 1)
        cB = [0] * (k0 + 1)
        for r in range(1, k0 + 1):
            a = vi + prevT[r - 1]
            b = prevT[r]
            cT[r] = a if a > b else b
            a = wi + prevB[r - 1]
            b = prevB[r]
            cB[r] = a if a < b else b
        TOP[i] = cT
        BOT[i] = cB
        prevT = cT
        prevB = cB
    br = bisect_right
    best = seed
    nodes = 0
    si = [0] * (n + 4)
    sc = [0] * (n + 4)
    scur = [0] * (n + 4)
    sr = [0] * (n + 4)
    for k in range(k0, 0, -1):
        if k < k0:
            ubk = topV[k]
            tw = topW[k]
            if tw > W:
                tw = W
            ubw = tw + topD[k]
            if ubw < ubk:
                ubk = ubw
            if ubk <= best:
                break
        if BOT[0][k] > W:
            continue
        si[0] = 0
        sc[0] = W
        scur[0] = 0
        sr[0] = k
        top = 1
        while top:
            top -= 1
            i = si[top]
            c = sc[top]
            cur = scur[top]
            r = sr[top]
            nodes += 1
            if not (nodes & 255) and nodes > limit:
                return best, True
            while i < n and ws[i] > c:
                i += 1
            if n - i < r:
                continue
            ti = TOP[i]
            if cur + ti[r] <= best:
                continue
            pwi = pw[i]
            j = br(pw, pwi + c) - 1
            B = cur + pv[j] - pv[i]
            if j < n:
                rem = c - (pw[j] - pwi)
                if B <= best and rem * vs[j] < (best - B + 1) * ws[j]:
                    continue
            else:
                if B <= best:
                    continue
            if r == 1:
                kk = i
                nb = best
                while kk < n:
                    if ws[kk] <= c:
                        val = cur + vs[kk]
                        if val > nb:
                            nb = val
                    kk += 1
                best = nb
                continue
            w = ws[i]
            v = vs[i]
            ip1 = i + 1
            tip = TOP[ip1]
            bip = BOT[ip1]
            if n - ip1 >= r and bip[r] <= c and cur + tip[r] > best:
                si[top] = ip1
                sc[top] = c
                scur[top] = cur
                sr[top] = r
                top += 1
            if bip[r - 1] <= c - w:
                si[top] = ip1
                sc[top] = c - w
                scur[top] = cur + v
                sr[top] = r - 1
                top += 1
    return best, False


def solve_instance(items, W, sw, sv):
    n = len(items)
    if n == 0:
        return 0
    if sw <= W:
        return sv
    if n == 1:
        return items[0][1]
    w0, v0 = items[0]
    ident = True
    for w, v in items:
        if w != w0 or v != v0:
            ident = False
            break
    if ident:
        k = W // w0
        if k > n:
            k = n
        return k * v0
    if v0 == w0:
        is_subset = True
        for w, v in items:
            if v != w:
                is_subset = False
                break
        if is_subset:
            return solve_subset(items, W, sw, sv)
    d0 = (3 - w0 % 3) % 3
    if v0 - w0 == d0:
        is_profit = True
        for w, v in items:
            if v - w != (3 - w % 3) % 3:
                is_profit = False
                break
        if is_profit:
            if W <= 10000000 and n * n * W <= 100000000:
                return solve_profit_bitset(items, W)
            return solve_mitm(items, W)
    # nonnegative value-minus-weight: cardinality-bounded solver
    posdelta = True
    for w, v in items:
        if v < w:
            posdelta = False
            break
    if posdelta:
        ans, aborted = solve_card(items, W)
        if not aborted:
            return ans
    else:
        d0 = v0 - w0
        if d0 < 0:
            negconst = True
            for w, v in items:
                if v - w != d0:
                    negconst = False
                    break
            if negconst:
                limit = 5000 if n <= 24 else 8000 if n <= 26 else 15000 if n <= 28 else 25000 if n <= 30 else 60000
                ans, aborted = solve_bnb(items, W, limit, -d0)
                if not aborted:
                    return ans
    limit = 5000 if n <= 24 else 8000 if n <= 26 else 15000 if n <= 28 else 25000 if n <= 30 else 60000
    ans, aborted = solve_bnb(items, W, limit)
    if not aborted:
        return ans
    return solve_mitm(items, W)


def main():
    indir = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    outdir = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    name = None
    for f in os.listdir(indir):
        if f.endswith('.in'):
            name = f[:-3]
            break
    path = os.path.join(indir, name + '.in')
    it = iter(map(int, open(path, 'rb').read().split()))
    t = next(it)
    answers = []
    append = answers.append
    for _ in range(t):
        n = next(it)
        W = next(it)
        items = []
        sw = 0
        sv = 0
        for _j in range(n):
            w = next(it)
            v = next(it)
            if w <= W:
                items.append((w, v))
                sw += w
                sv += v
        append(solve_instance(items, W, sw, sv))
    out = '\n'.join(map(str, answers))
    with open(os.path.join(outdir, name + '.out'), 'w') as f:
        f.write(out + '\n')


if __name__ == '__main__':
    main()
