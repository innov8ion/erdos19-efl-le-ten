#!/usr/bin/env python3
"""Generate data for the kernel-checked proof of Erdős 19 (n < 10).

For each n: a list R of linear families of >=3-point lines on n points (as bitmasks),
closed under "add a line of minimal size, then relabel"; for each (r, candidate) a hint
(inverse permutation table + index of the target in R); and for each r a proper n-colouring
of r completed by all uncovered pairs.  The Lean checker re-verifies everything; nothing
here is trusted.
"""
import sys, json, time

# Hint format: each hint is a W-bit block holding (relabelling code) * IDX + (row index).
W, IDX = 64, 8192

def pc(x): return bin(x).count("1")

def cands(n, r):
    out = []
    pcs = [pc(x) for x in r]
    for c in range(1 << n):
        k = pc(c)
        if k < 3: continue
        ok = True
        for x, kx in zip(r, pcs):
            if k > kx or pc(c & x) > 1:
                ok = False; break
        if ok: out.append(c)
    return out

def linemat(n, s):
    M = [[0] * n for _ in range(n)]
    for l in s:
        pts = [i for i in range(n) if l >> i & 1]
        for a in pts:
            for b in pts:
                if a != b: M[a][b] = l
    return M

def pinv(n, s):
    return [tuple(sorted(pc(l) for l in s if l >> i & 1)) for i in range(n)]

def key(n, s):
    inv = pinv(n, s)
    # second-level refinement: for each point, the multiset of invariants of its neighbours per line
    inv2 = []
    for i in range(n):
        inv2.append((inv[i], tuple(sorted(tuple(sorted(inv[j] for j in range(n) if l >> j & 1 and j != i))
                                          for l in s if l >> i & 1))))
    return tuple(sorted(inv2)), inv2

def apply(tau, m, n):
    r = 0
    for i in range(n):
        if m >> i & 1: r |= 1 << tau[i]
    return r

def find_iso(n, s, inv_s, M_s, t, inv_t, M_t):
    """tau with {tau(l) : l in s} == t, or None."""
    tset = set(t)
    order = sorted(range(n), key=lambda i: (-len(inv_s[i][0]), inv_s[i]))
    tau = [-1] * n
    used = [False] * n
    def rec(k):
        if k == n:
            return set(apply(tau, l, n) for l in s) == tset
        a = order[k]
        for b in range(n):
            if used[b] or inv_t[b] != inv_s[a]: continue
            ok = True
            for kk in range(k):
                a2 = order[kk]; b2 = tau[a2]
                L = M_s[a][a2]; L2 = M_t[b][b2]
                if (L == 0) != (L2 == 0) or pc(L) != pc(L2): ok = False; break
                if L:
                    for k3 in range(k):
                        a3 = order[k3]
                        if (L >> a3 & 1) != (L2 >> tau[a3] & 1): ok = False; break
                    if not ok: break
            if not ok: continue
            tau[a] = b; used[b] = True
            if rec(k + 1): return True
            tau[a] = -1; used[b] = False
        return False
    return list(tau) if rec(0) else None

def lines_of(n, r):
    ps = []
    for i in range(n):
        for j in range(i):
            p = (1 << i) | (1 << j)
            if all((p & x) != p for x in r): ps.append(p)
    return list(r) + ps

def colour(n, lines):
    m = len(lines)
    adj = [[j for j in range(m) if j != i and lines[i] & lines[j]] for i in range(m)]
    col = [-1] * m
    sys.setrecursionlimit(10000)
    def rec(done, maxc):
        if done == m: return True
        best = -1; bk = None
        for v in range(m):
            if col[v] >= 0: continue
            sat = len({col[u] for u in adj[v] if col[u] >= 0})
            k = (sat, len(adj[v]))
            if bk is None or k > bk: bk = k; best = v
        v = best
        forb = {col[u] for u in adj[v] if col[u] >= 0}
        for c in range(min(maxc + 2, n)):
            if c in forb: continue
            col[v] = c
            if rec(done + 1, max(maxc, c)): return True
            col[v] = -1
        return False
    if not rec(0, -1): return None
    return col

def gen(n):
    R = [[]]
    byKey = {}
    k0, inv0 = key(n, [])
    info = [(inv0, linemat(n, []))]
    byKey[k0] = [0]
    H = []
    i = 0
    nh = 0
    while i < len(R):
        r = R[i]
        hp = 0
        for idx, c in enumerate(cands(n, r)):
            s = [c] + r
            ks, inv_s = key(n, s)
            M_s = linemat(n, s)
            found = None
            for j in byKey.get(ks, []):
                tau = find_iso(n, s, inv_s, M_s, R[j], info[j][0], info[j][1])
                if tau is not None: found = (j, tau); break
            if found is None:
                j = len(R); R.append(sorted(s)); info.append((inv_s, M_s))
                byKey.setdefault(ks, []).append(j)
                tau = list(range(n))
            else:
                j, tau = found
            h = [0] * n
            for a in range(n): h[tau[a]] = a
            code = sum(h[q] << (4 * q) for q in range(n))
            entry = code * IDX + j
            assert j < IDX and entry < 1 << W
            hp |= entry << (W * idx)
            nh += 1
        H.append(hp)
        i += 1
    C = []
    for r in R:
        ls = lines_of(n, r)
        col = colour(n, ls)
        assert col is not None, (n, r)
        C.append(sum(c << (4 * k) for k, c in enumerate(col)))
    return R, H, C, nh

# ---------- independent re-check mirroring the Lean checker ----------
def dig(code, j): return (code >> (4 * j)) & 15
def actF(n, code, m):
    r = 0
    for j in range(n):
        if m >> dig(code, j) & 1: r |= 1 << j
    return r
def check(n, R, H, C):
    assert [] in R
    for r, hp in zip(R, H):
        for idx, c in enumerate(cands(n, r)):
            entry = (hp >> (W * idx)) & ((1 << W) - 1)
            code, j = entry // IDX, entry % IDX
            seen = 0
            for q in range(n): seen |= 1 << dig(code, q)
            assert seen == (1 << n) - 1
            assert set(actF(n, code, m) for m in [c] + r) == set(R[j]), (n, r, c)
    for r, cert in zip(R, C):
        ls = lines_of(n, r)
        cs = [dig(cert, k) for k in range(len(ls))]
        assert all(c < n for c in cs)
        for a in range(len(ls)):
            for b in range(a):
                assert ls[a] & ls[b] == 0 or cs[a] != cs[b]

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    out = {}
    for n in range(lo, hi + 1):
        t = time.time()
        R, H, C, nh = gen(n)
        check(n, R, H, C)
        print(f"n={n}: |R|={len(R)} hints={nh} maxlines={max(len(r) for r in R)} "
              f"time={time.time()-t:.1f}s", file=sys.stderr)
        out[n] = {"R": R, "H": [hex(h) for h in H], "C": [hex(c) for c in C]}
    json.dump(out, open(sys.argv[3], "w"))
