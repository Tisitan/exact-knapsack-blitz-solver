import os
from _bisect import bisect_right, insort_right
from itertools import accumulate

SH = 46
MASK = (1 << SH) - 1

# Tuning knobs (experiments)
SUBSET_BS_WCAP = 10000000
SUBSET_BS_COEF = 8000
PROFIT_BS_WCAP = 3000000
PROFIT_BS_COEF = 40000
CARD_LIMIT_BASE = 8000
BNB_LIMIT_BASE = 600
INVERSE_LIMIT = 2000
STRONG_LIMIT = 30000
PARETO_WORK_CAP = 40000
PARETO_MAXF_CAP = 12000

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


def solve_subset(items, W):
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
    # exact single-item fill
    if max(ws) == W:
        return W * g
    if W <= SUBSET_BS_WCAP and n * W <= SUBSET_BS_COEF * (1 << (n >> 1)):
        ws.sort()
        bits = 1
        total = 0
        mask = None
        for w in ws:
            total += w
            bits |= bits << w
            if total >= W:
                if total == W:
                    return W * g
                if mask is None:
                    mask = (1 << (W + 1)) - 1
                bits &= mask
                if bits.bit_length() > W:
                    return W * g
        ans = bits.bit_length() - 1
        return ans * g if g > 1 else ans
    # meet in the middle
    m = (n + 1) >> 1
    A = [0]
    s = 0
    for w in ws[:m]:
        s += w
        if s <= W:
            A += [x + w for x in A]
        else:
            A += [y for x in A if (y := x + w) <= W]
        A.sort()
    B = [0]
    s = 0
    for w in ws[m:]:
        s += w
        if s <= W:
            B += [x + w for x in B]
        else:
            B += [y for x in B if (y := x + w) <= W]
    br = bisect_right
    best = 0
    for b in B:
        v = A[br(A, W - b) - 1] + b
        if v > best:
            best = v
            if best == W:
                break
    return best * g if g > 1 else best


def solve_profit(items, W):
    n = len(items)
    g = items[0][0]
    if g > 1:
        for w, v in items[1:]:
            if g == 1:
                break
            a, b = g, w
            while b:
                a, b = b, a % b
            g = a
    Ws = W // g
    if Ws <= PROFIT_BS_WCAP and n * n * Ws <= PROFIT_BS_COEF * (1 << (n >> 1)):
        w0s = []
        w1s = []
        w2s = []
        if g == 1:
            for w, v in items:
                d = v - w
                if d == 0:
                    w0s.append(w)
                elif d == 1:
                    w1s.append(w)
                else:
                    w2s.append(w)
        else:
            for w, v in items:
                d = v - w
                ws_ = w // g
                if d == 0:
                    w0s.append(ws_)
                elif d == 1:
                    w1s.append(ws_)
                else:
                    w2s.append(ws_)
        w0s.sort()
        mask = (1 << (Ws + 1)) - 1
        B = [0] * (2 * n + 1)
        bits = 1
        total = 0
        msk = None
        for w in w0s:
            total += w
            bits |= bits << w
            if total > Ws:
                if msk is None:
                    msk = mask
                bits &= msk
        B[0] = bits
        maxk = 0
        for d, ws in ((1, w1s), (2, w2s)):
            for w in ws:
                for k in range(maxk, -1, -1):
                    B[k + d] |= (B[k] << w) & mask
                maxk += d
        best = 0
        if g == 1:
            for k in range(maxk + 1):
                b = B[k]
                if b:
                    val = b.bit_length() - 1 + k
                    if val > best:
                        best = val
        else:
            for k in range(maxk + 1):
                b = B[k]
                if b:
                    val = (b.bit_length() - 1) * g + k
                    if val > best:
                        best = val
        return best
    return solve_mitm_profit(items, W)

def solve_mitm_fast(items, W):
    n = len(items)
    m = n >> 1
    lim = (W + 1) << SH
    A = [0]
    s = 0
    for w, v in items[:m]:
        s += w
        c = (w << SH) | v
        if s <= W:
            A += [x + c for x in A]
        else:
            A += [y for x in A if (y := x + c) < lim]
        A.sort()
    B = [0]
    s = 0
    for w, v in items[m:]:
        s += w
        c = (w << SH) | v
        if s <= W:
            B += [x + c for x in B]
        else:
            B += [y for x in B if (y := x + c) < lim]
        B.sort()
    M = MASK
    pa = []
    mv = -1
    app = pa.append
    for x in A:
        vv = x & M
        if vv > mv:
            mv = vv
            app(x)
    pb = []
    mv = -1
    app = pb.append
    for x in B:
        vv = x & M
        if vv > mv:
            mv = vv
            app(x)
    br = bisect_right
    best = 0
    if len(pa) <= len(pb):
        for x in pa:
            w = x >> SH
            idx = br(pb, ((W - w + 1) << SH) - 1) - 1
            val = (x & M) + (pb[idx] & M)
            if val > best:
                best = val
    else:
        for x in pb:
            w = x >> SH
            idx = br(pa, ((W - w + 1) << SH) - 1) - 1
            val = (x & M) + (pa[idx] & M)
            if val > best:
                best = val
    return best


def solve_strong_const(items, W):
    # all items have v-w = c > 0 constant; ratio order = ascending weight
    c = items[0][1] - items[0][0]
    ws = sorted(w for w, v in items)
    n = len(ws)
    pw = [0] + list(accumulate(ws))
    br = bisect_right
    k0 = br(pw, W) - 1
    if k0 <= 0:
        return 0
    best = k0 * c + pw[k0]
    maxrem = [0] + [pw[n] - pw[n - r] for r in range(1, k0 + 1)]
    nodes = 0
    limit = STRONG_LIMIT
    for k in range(k0, 0, -1):
        maxk_w = pw[n] - pw[n - k]
        if maxk_w <= W:
            val = maxk_w + k * c
            if val > best:
                best = val
            break
        ub = W + k * c
        if ub <= best:
            break
        bestw = pw[k]
        si = [0] * (n + 2)
        sc = [0] * (n + 2)
        sr = [0] * (n + 2)
        si[0] = 0
        sc[0] = W
        sr[0] = k
        top = 1
        while top:
            top -= 1
            i = si[top]
            cc = sc[top]
            r = sr[top]
            nodes += 1
            if not (nodes & 127) and nodes > limit:
                return None
            if i >= n or ws[i] > cc:
                continue
            if n - i < r or pw[i + r] - pw[i] > cc:
                continue
            used = W - cc
            if used + maxrem[r] <= bestw:
                continue
            if r == 1:
                tot = used + ws[br(ws, cc) - 1]
                if tot > bestw:
                    bestw = tot
                    if bestw == W:
                        break
                continue
            w = ws[i]
            ip1 = i + 1
            si[top] = ip1
            sc[top] = cc - w
            sr[top] = r - 1
            top += 1
            si[top] = ip1
            sc[top] = cc
            sr[top] = r
            top += 1
        val = bestw + k * c
        if val > best:
            best = val
        if bestw == W:
            break
    return best

def solve_mitm_profit(items, W):
    n = len(items)
    m = (n + 1) >> 1
    lim = (W + 1) << SH
    A = [0]
    s = 0
    for w, v in items[:m]:
        s += w
        c = (w << SH) | v
        if s <= W:
            A += [x + c for x in A]
        else:
            A += [y for x in A if (y := x + c) < lim]
        A.sort()
    B = [0]
    s = 0
    for w, v in items[m:]:
        s += w
        c = (w << SH) | v
        if s <= W:
            B += [x + c for x in B]
        else:
            B += [y for x in B if (y := x + c) < lim]
        B.sort()
    M = MASK
    pa = []
    app = pa.append
    mv = -1
    for x in A:
        vv = x & M
        if vv > mv:
            mv = vv
            app(x)
    j = len(pa) - 1
    best = 0
    for x in B:
        limw = W - (x >> SH)
        while (pa[j] >> SH) > limw:
            j -= 1
        val = (x & M) + (pa[j] & M)
        if val > best:
            best = val
    return best


def build_frontier_enc(items, W, work_limit, maxf_limit):
    pts = [0]
    br = bisect_right
    M = MASK
    SHL = SH
    work = 0
    for w, v in items:
        c = (w << SHL) | v
        cut = br(pts, ((W - w + 1) << SHL) - 1)
        if cut == 0:
            continue
        arr = pts + [x + c for x in pts[:cut]]
        arr.sort()
        out = []
        app = out.append
        mv = -1
        for x in arr:
            vv = x & M
            if vv > mv:
                mv = vv
                app(x)
        pts = out
        work += len(arr)
        if work > work_limit or len(pts) > maxf_limit:
            return None, work
    return pts, work

def solve_pareto_fallback(items, W, work_limit=PARETO_WORK_CAP, maxf_limit=PARETO_MAXF_CAP):
    arr = sorted(items)
    Aitems = arr[::2]
    Bitems = arr[1::2]
    A, wa = build_frontier_enc(Aitems, W, work_limit, maxf_limit)
    if A is None:
        return None
    B, wb = build_frontier_enc(Bitems, W, work_limit - wa, maxf_limit)
    if B is None:
        return None
    br = bisect_right
    M = MASK
    best = 0
    if len(A) <= len(B):
        for x in A:
            w = x >> SH
            idx = br(B, ((W - w + 1) << SH) - 1) - 1
            val = (x & M) + (B[idx] & M)
            if val > best:
                best = val
    else:
        for x in B:
            w = x >> SH
            idx = br(A, ((W - w + 1) << SH) - 1) - 1
            val = (x & M) + (A[idx] & M)
            if val > best:
                best = val
    return best

def solve_bnb_general(items, W, limit=BNB_LIMIT_BASE):
    ws, vs = sort_ratio(list(items))
    n = len(ws)
    pw = [0] + list(accumulate(ws))
    pv = [0] + list(accumulate(vs))
    tot = pv[-1]
    svs = [tot - x for x in pv]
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
        if not (nodes & 63) and nodes > limit:
            return best, True
        while i < n and ws[i] > c:
            i += 1
        if i >= n:
            continue
        pwi = pw[i]
        j = br(pw, pwi + c) - 1
        B = cur + pv[j] - pv[i]
        if B > best:
            best = B
        if j == n:
            continue
        rem = c - (pw[j] - pwi)
        if rem * vs[j] < (best - B + 1) * ws[j]:
            continue
        w = ws[i]
        v = vs[i]
        ip1 = i + 1
        si[top] = ip1
        sc[top] = c
        scur[top] = cur
        top += 1
        si[top] = ip1
        sc[top] = c - w
        scur[top] = cur + v
        top += 1
    return best, False


def solve_bnb_const(items, W, limit, C):
    order = sorted(items, key=lambda x: -x[1])
    ws = [p[0] for p in order]
    vs = [p[1] for p in order]
    n = len(ws)
    pw = [0] + list(accumulate(ws))
    pv = [0] + list(accumulate(vs))
    tot = pv[-1]
    svs = [tot - x for x in pv]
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
        if not (nodes & 63) and nodes > limit:
            return best, True
        while i < n and ws[i] > c:
            i += 1
        if i >= n:
            continue
        pwi = pw[i]
        j = br(pw, pwi + c) - 1
        B = cur + pv[j] - pv[i]
        if B > best:
            best = B
        if j == n:
            continue
        rem = c - (pw[j] - pwi)
        if B + rem - C <= best:
            continue
        w = ws[i]
        v = vs[i]
        ip1 = i + 1
        si[top] = ip1
        sc[top] = c
        scur[top] = cur
        top += 1
        si[top] = ip1
        sc[top] = c - w
        scur[top] = cur + v
        top += 1
    return best, False


def solve_bnb(items, W, limit, C=0):
    if C:
        return solve_bnb_const(items, W, limit, C)
    return solve_bnb_general(items, W, limit)

def solve_card_general(items, W, limit=CARD_LIMIT_BASE):
    ws, vs = sort_ratio(list(items))
    n = len(ws)
    pairs = sorted(zip(ws, vs))
    sws = [p[0] for p in pairs]
    total = 0
    k0 = 0
    seed = 0
    for w, v in pairs:
        if total + w <= W:
            total += w
            k0 += 1
            seed += v
        else:
            break
    tw = 0
    tv = 0
    for w, v in zip(ws, vs):
        if tw + w <= W:
            tw += w
            tv += v
    if tv > seed:
        seed = tv
    topW = [0] + list(accumulate(reversed(sws[n - k0:])))
    NEG = -10**30
    INF = 10**30
    TOP = [None] * (n + 1)
    BOT = [None] * (n + 1)
    DT = [None] * (n + 1)
    TOP[n] = [0] + [NEG] * k0
    BOT[n] = [0] + [INF] * k0
    DT[n] = [0] + [NEG] * k0
    cT = []
    cB = []
    cD = []
    acc = accumulate
    for i in range(n - 1, -1, -1):
        vi = vs[i]
        wi = ws[i]
        insort_right(cT, vi)
        insort_right(cB, wi)
        insort_right(cD, vi - wi)
        ln = n - i
        mt = k0 if k0 < ln else ln
        pad = k0 - mt
        row = [0]
        row.extend(acc(reversed(cT) if mt == ln else reversed(cT[ln - mt:])))
        if pad:
            row.extend([NEG] * pad)
        TOP[i] = row
        row = [0]
        row.extend(acc(cB if mt == ln else cB[:mt]))
        if pad:
            row.extend([INF] * pad)
        BOT[i] = row
        row = [0]
        row.extend(acc(reversed(cD) if mt == ln else reversed(cD[ln - mt:])))
        if pad:
            row.extend([NEG] * pad)
        DT[i] = row
    topV = TOP[0]
    topD = DT[0]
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
            ti = TOP[i]
            if cur + ti[r] <= best:
                continue
            di = DT[i]
            if cur + c + di[r] <= best:
                continue
            if r == 1:
                kk = i
                nb = best
                add = cur
                while kk < n:
                    if ws[kk] <= c:
                        val = add + vs[kk]
                        if val > nb:
                            nb = val
                    kk += 1
                best = nb
                continue
            w = ws[i]
            v = vs[i]
            ip1 = i + 1
            bip = BOT[ip1]
            if bip[r] <= c:
                si[top] = ip1
                sc[top] = c
                scur[top] = cur
                sr[top] = r
                top += 1
            cw = c - w
            if bip[r - 1] <= cw:
                si[top] = ip1
                sc[top] = cw
                scur[top] = cur + v
                sr[top] = r - 1
                top += 1
    return best, False


def solve_card_weight_dt(items, W, limit=CARD_LIMIT_BASE):
    # items sorted by weight ascending: BOT closed form, only DT table needed
    arr = sorted(items)
    n = len(arr)
    ws = [x[0] for x in arr]
    vs = [x[1] for x in arr]
    pw = [0] + list(accumulate(ws))
    k0 = bisect_right(pw, W) - 1
    if k0 <= 0:
        return 0, False
    seed = sum(vs[:k0])
    topW = [0] + [pw[n] - pw[n - k] for k in range(1, k0 + 1)]
    svals = sorted(vs, reverse=True)
    topV = [0] + list(accumulate(svals[:k0]))
    NEG = -10**30
    DT = [None] * (n + 1)
    DT[n] = [0] + [NEG] * k0
    cD = []
    acc = accumulate
    for i in range(n - 1, -1, -1):
        insort_right(cD, vs[i] - ws[i])
        ld = len(cD)
        md = k0 if k0 < ld else ld
        row = [0]
        row.extend(acc(reversed(cD[ld - md:])))
        if md < k0:
            row.extend([NEG] * (k0 - md))
        DT[i] = row
    topD = DT[0]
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
        if pw[k] > W:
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
            if i >= n or ws[i] > c:
                continue
            if n - i < r:
                continue
            if pw[i + r] - pw[i] > c:
                continue
            # value upper bound: min(c, topW[r]) + DT[i][r]
            ub = cur + (c if c < topW[r] else topW[r]) + DT[i][r]
            if ub <= best:
                continue
            if r == 1:
                end = bisect_right(ws, c)
                if end > i:
                    val = cur + max(vs[i:end])
                    if val > best:
                        best = val
                continue
            w = ws[i]
            v = vs[i]
            ip1 = i + 1
            cw = c - w
            if n - ip1 >= r - 1 and pw[ip1 + r - 1] - pw[ip1] <= cw:
                si[top] = ip1
                sc[top] = cw
                scur[top] = cur + v
                sr[top] = r - 1
                top += 1
            if n - ip1 >= r and pw[ip1 + r] - pw[ip1] <= c:
                si[top] = ip1
                sc[top] = c
                scur[top] = cur
                sr[top] = r
                top += 1
    return best, False

def solve_generic(items, W):
    n = len(items)
    # adaptive BnB budget then Pareto then MITM
    limit = BNB_LIMIT_BASE
    ans, aborted = solve_bnb_general(items, W, limit)
    if not aborted:
        return ans
    ans2 = solve_pareto_fallback(items, W)
    if ans2 is not None:
        return ans2
    return solve_mitm_fast(items, W)


def solve_instance(items, W, sw, sv):
    n = len(items)
    if n == 0:
        return 0
    if sw <= W:
        return sv
    if n == 1:
        return items[0][1]
    if n == 2:
        w0, v0 = items[0]
        w1, v1 = items[1]
        if w0 + w1 <= W:
            return v0 + v1
        return v0 if v0 >= v1 else v1
    w0, v0 = items[0]
    ident = True
    subset = True
    profit = True
    pos = True
    d0 = v0 - w0
    dmin = d0
    dmax = d0
    negc = True
    for w, v in items:
        if ident and (w != w0 or v != v0):
            ident = False
        if subset and v != w:
            subset = False
        if profit and v != ((w + 2) // 3) * 3:
            profit = False
        if pos:
            dd = v - w
            if dd < 0:
                pos = False
            else:
                if dd < dmin:
                    dmin = dd
                if dd > dmax:
                    dmax = dd
                if negc and dd != d0:
                    negc = False
        elif negc and v - w != d0:
            negc = False
        if not (ident or subset or profit or pos or negc):
            break
    if ident:
        k = W // w0
        if k > n:
            k = n
        return k * v0
    if subset:
        return solve_subset(items, W)
    if profit:
        return solve_profit(items, W)
    if pos:
        if d0 > 0 and negc:
            a2 = solve_strong_const(items, W)
            if a2 is not None:
                return a2
            a2 = solve_pareto_fallback(items, W)
            if a2 is not None:
                return a2
            return solve_mitm_fast(items, W)
        if dmin > 0 and (dmax - dmin) * 20 <= dmin:
            ans, aborted = solve_card_weight_dt(items, W)
        else:
            ans, aborted = solve_card_general(items, W)
        if not aborted:
            return ans
        a2 = solve_pareto_fallback(items, W)
        if a2 is not None:
            return a2
        return solve_mitm_fast(items, W)
    if negc:
        ans, aborted = solve_bnb_const(items, W, INVERSE_LIMIT, -d0)
        if not aborted:
            return ans
        a2 = solve_pareto_fallback(items, W)
        if a2 is not None:
            return a2
        return solve_mitm_fast(items, W)
    return solve_generic(items, W)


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
