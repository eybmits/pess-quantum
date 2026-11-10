"""
EXPLORATORY.  Classical simulation of the search predicate of a heuristic quantum algorithm
for random instances, mentioned in the section "Discussion and open problems".  The paper
claims nothing about this algorithm.

Instance: 5u items with i.i.d. uniform weights in [1, B].  Blocks B1, B2, B3 have u items
each, block B4 has 2u items; the first item of B4 is a selector bit z.
Classical lists (all of size about L = 2^u):
    L1, L2, L3    all subset sums of B1, B2, B3
    X4            `kx*L` random subsets of B4 with z = 0
    U   = {(x1,x2)        : s1 + s2 = c  (mod p1)}
    V   = {(x3,x4), x4∈X4 : s3 + s4 = c' (mod p1)}
    DU  = {(u,u') in U×U  : (s(u) - s(u'))/p1 = d (mod p2)}
Search space: Y4 = all subsets y4 of B4 with z = 1  (size L^2/2).
y4 is *marked* if some y3 in L3, v in V, (u,u') in DU give
    s(u) + s(v) = s(u') + s3(y3) + s4(y4),
which is a collision x != y of the instance (x4 and y4 differ in the selector bit).

A quantum computer finds a marked y4 with about sqrt(|Y4| / #marked) Grover iterations,
each using O(1) table look-ups in expectation.  This script only COUNTS the marked
elements, by brute force over Y4, to test the heuristic prediction that #marked is of
constant order when 2^(5u) is a constant multiple of the range of the sums.

usage: python3 avgcase_tree.py [u_min u_max trials rho kx pscale]
(primes are drawn from [pscale*L, 2*pscale*L); smaller primes mean longer lists)
"""
import sys, math
import numpy as np

def is_prime(m):
    if m < 2: return False
    if m % 2 == 0: return m == 2
    r = int(math.isqrt(m))
    for q in range(3, r + 1, 2):
        if m % q == 0: return False
    return True

def rand_prime(lo, hi, rng):
    while True:
        m = int(rng.integers(lo, hi))
        if is_prime(m): return m

def all_sums(w):
    s = np.zeros(1, dtype=np.int64)
    for x in w:
        s = np.concatenate([s, s + x])
    return s            # index = bitmask, bit k <-> item k of the block

def trial(u, rho, kx, rng, verify=True, pscale=1.0):
    L = 1 << u
    nitems = 5 * u
    # range of sums R ~ nitems * B / 2 ; density rho = 2^(5u) / R
    B = max(2, int(2 * (2.0 ** (5 * u)) / (rho * nitems)))
    w = rng.integers(1, B + 1, size=nitems).astype(np.int64)
    b1, b2, b3, b4 = w[:u], w[u:2*u], w[2*u:3*u], w[3*u:]
    L1, L2, L3, S4 = all_sums(b1), all_sums(b2), all_sums(b3), all_sums(b4)
    masks4 = np.arange(1 << (2 * u), dtype=np.int64)
    z0 = masks4[(masks4 & 1) == 0]; z1 = masks4[(masks4 & 1) == 1]
    X4 = rng.choice(z0, size=min(len(z0), kx * L), replace=False)
    plo = max(3, int(pscale * L)); p1 = rand_prime(plo, 2 * plo, rng); p2 = rand_prime(plo, 2 * plo, rng)
    c = int(rng.integers(0, p1)); cp = int(rng.integers(0, p1)); d = int(rng.integers(0, p2))

    # U
    T = L1[:, None] + L2[None, :]
    iu, ju = np.nonzero(T % p1 == c)
    Us = T[iu, ju]
    # V
    T = L3[:, None] + S4[X4][None, :]
    kv, lv = np.nonzero(T % p1 == cp)
    Vs = T[kv, lv]
    del T
    # DU
    Dm = Us[:, None] - Us[None, :]
    sel = ((Dm // p1) % p2) == d
    DUvals = np.unique(Dm[sel]); nDU = int(sel.sum())
    DUpairs = None
    if verify:
        a_, b_ = np.nonzero(sel); DUpairs = (a_, b_, Dm[a_, b_])
    del Dm, sel

    # candidates (y3, y4): s3 + s4 = c' (mod p1)
    s4 = S4[z1]; r4 = s4 % p1
    order = np.argsort(r4, kind='stable'); r4s = r4[order]
    cand_s, cand_y3, cand_y4 = [], [], []
    need = (cp - L3) % p1
    lo = np.searchsorted(r4s, need, side='left'); hi = np.searchsorted(r4s, need, side='right')
    for y3 in range(L):
        if hi[y3] > lo[y3]:
            idx = order[lo[y3]:hi[y3]]
            cand_s.append(L3[y3] + s4[idx]); cand_y3.append(np.full(len(idx), y3)); cand_y4.append(z1[idx])
    if not cand_s:
        return dict(u=u, B=B, U=len(Us), V=len(Vs), DU=nDU, cand=0, pairs=0, marked=0, sols=0)
    cand_s = np.concatenate(cand_s); cand_y3 = np.concatenate(cand_y3); cand_y4 = np.concatenate(cand_y4)

    # second level: v in V with (Vs - s')/p1 = -d (mod p2)
    beta = ((cand_s - cp) // p1 - d) % p2          # key required of alpha(v)
    alpha = ((Vs - cp) // p1) % p2
    ordc = np.argsort(beta, kind='stable'); bs = beta[ordc]
    lo = np.searchsorted(bs, alpha, side='left'); hi = np.searchsorted(bs, alpha, side='right')
    npairs = 0; marked = set(); nsols = 0; example = None
    for v in range(len(Vs)):
        if hi[v] > lo[v]:
            ci = ordc[lo[v]:hi[v]]
            delta = cand_s[ci] - Vs[v]             # must equal s(u) - s(u')
            npairs += len(ci)
            hit = np.isin(delta, DUvals)
            if hit.any():
                nsols += int(hit.sum())
                for t in ci[hit]:
                    marked.add(int(cand_y4[t]))
                    if example is None: example = (v, int(t))
    ok = True
    if verify and example is not None:
        v, t = example
        delta = int(cand_s[t] - Vs[v])
        a_, b_, dv = DUpairs
        k = int(np.nonzero(dv == delta)[0][0])
        uu, uu2 = int(a_[k]), int(b_[k])
        x = (int(iu[uu]), int(ju[uu]), int(kv[v]), int(X4[lv[v]]))
        y = (int(iu[uu2]), int(ju[uu2]), int(cand_y3[t]), int(cand_y4[t]))
        sx = int(L1[x[0]] + L2[x[1]] + L3[x[2]] + S4[x[3]]); sy = int(L1[y[0]] + L2[y[1]] + L3[y[2]] + S4[y[3]])
        ok = (sx == sy) and (x != y) and ((x[3] & 1) == 0) and ((y[3] & 1) == 1)
    return dict(u=u, B=B, U=len(Us), V=len(Vs), DU=nDU, cand=len(cand_s), pairs=npairs,
                marked=len(marked), sols=nsols, ok=ok)

if __name__ == '__main__':
    a = sys.argv[1:]
    umin = int(a[0]) if len(a) > 0 else 5
    umax = int(a[1]) if len(a) > 1 else 9
    trials = int(a[2]) if len(a) > 2 else 40
    rho = float(a[3]) if len(a) > 3 else 4.0
    kx = int(a[4]) if len(a) > 4 else 1
    pscale = float(a[5]) if len(a) > 5 else 1.0
    rng = np.random.default_rng(2026)
    print(f"density rho = 2^(5u)/R = {rho},  |X4| = {kx} L,  primes in [{pscale} L, {2*pscale} L)")
    print(f"{'u':>3} {'L':>6} {'|Y4|':>9} {'mean|U|/L':>10} {'mean|V|/L':>10} {'mean|DU|/L':>11} "
          f"{'mean #marked':>13} {'P[marked>=1]':>13} {'Grover iters/L':>15} {'all verified':>13}")
    for u in range(umin, umax + 1):
        L = 1 << u
        res = [trial(u, rho, kx, rng, pscale=pscale) for _ in range(trials)]
        m = np.array([r['marked'] for r in res], dtype=float)
        gro = np.mean([math.sqrt((L * L / 2) / r['marked']) for r in res if r['marked'] > 0]) / L if (m > 0).any() else float('nan')
        print(f"{u:>3} {L:>6} {L*L//2:>9} {np.mean([r['U'] for r in res])/L:>10.2f} {np.mean([r['V'] for r in res])/L:>10.2f} "
              f"{np.mean([r['DU'] for r in res])/L:>11.2f} {m.mean():>13.2f} {(m > 0).mean():>13.2f} {gro:>15.2f} "
              f"{str(all(r.get('ok', True) for r in res)):>13}")
