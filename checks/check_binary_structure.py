"""Finite diagnostics for the NEW sorted binary reductions; not a general proof."""
from itertools import combinations_with_replacement, combinations, product
from collections import Counter,defaultdict
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

stats=Counter()

def sums(a):
    vals=[0]
    for w in a:vals += [v+w for v in vals]
    return vals

def check(a):
    a=tuple(sorted(a)); n=len(a); N=1<<n; W=sum(a); vals=sums(a)
    freq=Counter(vals); F=N-len(freq); D=sum(abs(freq[v]-1) for v in range(W+1))
    A=sum(abs(w-(1<<i)) for i,w in enumerate(a))
    assert D==2*F+W+1-N
    assert A<=17*D,(a,A,D)
    stats['sorted_lists']+=1
    if W>=N-1:return
    stats['pess_lists']+=1
    assert 1<=A<34*F
    fiber=defaultdict(list)
    for rank,v in enumerate(vals):fiber[v].append(rank)
    assert all(max(rs)-min(rs)<=A for rs in fiber.values())
    if N<8*A:
        stats['original_box_fallback']+=1
        assert F*34**2*N>A*A
        return
    i=(8*A-1).bit_length();Q=1<<i;R=Q//2
    assert 8*A<=Q<16*A and i<=n
    pref=a[:i]; prefvals=sums(pref); Wpref=sum(pref)
    carries={}
    def lift(mask,j): # j is zero-based original carry-item index
        x=mask&(Q-1); z=mask>>i
        return x|(((1<<j)-(1<<i)) if not z else (1<<j))
    for j in range(i,n):
        b=sum(a[i:j]);c=a[j]-b;cv=sums(pref+(c,));copies=[lift(mask,j) for mask in range(2*Q)]
        assert abs(c-Q)<=A and c>0
        assert len(set(copies))==2*Q
        assert all(vals[dest]==b+cv[mask] for mask,dest in enumerate(copies))
        carries[j]=(c,cv)
        stats['carry_lifts_checked']+=2*Q
    if a[i-1]<R:
        stats['negative_digit_kernel']+=1;kv=sums(a[:i-1]);q=a[i-1]
        assert q<R and max(kv)<2*q
        def kernel_lift(x,y):
            d=kv[x]-kv[y]
            if d==q:y|=1<<(i-1)
            elif d==-q:x|=1<<(i-1)
            else:assert d==0
            return x,y
    elif Wpref<Q-1:
        stats['prefix_kernel']+=1;kv=prefvals;q=Wpref+1
        def kernel_lift(x,y):return x,y
    else:
        stats['carry_kernel']+=1;kv=prefvals
        slacks=[sum(a[:j])-(1<<j)+1 for j in range(1,n+1)]
        j=next(j for j in range(i,n) if slacks[j]<slacks[i-1]);q=carries[j][0]
        assert 0<q<Q and Wpref<2*q
        def kernel_lift(x,y):
            d=kv[x]-kv[y]
            if d==0:return x,y
            if d==q:x,y=y,x
            else:assert d==-q
            return lift(x+Q,j),lift(y,j)
    fibers=defaultdict(list)
    for mask,v in enumerate(kv):fibers[v%q].append(mask)
    assert len(kv)>q and len(kv)<16*A
    for masks in fibers.values():
        for x,y in combinations(masks,2):
            ox,oy=kernel_lift(x,y)
            assert ox!=oy and vals[ox]==vals[oy],(a,x,y,ox,oy)
            stats['kernel_collision_pairs_checked']+=1
    if i==n:
        stats['single_block_fallback']+=1
        assert F*34**2*N>A*A
        return
    K=N//Q; supports=[set(vals[b*Q:(b+1)*Q]) for b in range(K)]
    fb=[Q-len(s) for s in supports]; intersections=[len(supports[b]&supports[b+1]) for b in range(K-1)]
    assert F==sum(fb)+sum(intersections)
    for b in range(K):
        for c in range(b+2,K):assert not supports[b]&supports[c]
    e=[fb[b]+fb[b+1]+intersections[b] for b in range(K-1)]
    assert sum(e)>=F
    fc=[2*Q-len(set(cv)) for c,cv in carries.values()]
    assert max(fc)*N>F*Q and max(fc)*34**2*N>A*A
    stats['multi_block_core_families']+=1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-report', action='store_true', help='Refresh the deterministic finite-results report after reviewing changes.')
    args = parser.parse_args()
    for n in range(1,7):
        for a in combinations_with_replacement(range(1,13),n):
            check(a)
            stats['exhaustive_cases'] += 1
    # Near-place-value lists exercise the small-A nontrivial kernel/core branches.
    for n in range(3,11):
        base=[1<<i for i in range(n)]
        for positions in combinations(range(n),2):
            for perturbations in product(range(-2,3),repeat=2):
                a=base.copy()
                for pos,delta in zip(positions,perturbations):a[pos]+=delta
                if min(a)>0:
                    check(a)
                    stats['near_place_value_cases'] += 1
    check((1,2,4,7))
    stats['running_example_cases'] += 1
    assert stats['negative_digit_kernel'] and stats['prefix_kernel'] and stats['carry_kernel']
    assert stats['multi_block_core_families'] and stats['single_block_fallback']
    report = {
        'status':'PASS',
        'scope':'Finite exact diagnostics of sorted binary stability, kernel lifts and carry cores; not a general theorem, Lean certificate or quantum resource proof.',
        'domains': {
            'exhaustive':'All nondecreasing lists of length 1 through 6 with integer weights 1 through 12.',
            'near_place_values':'Lengths 3 through 10; choose two distinct positions, perturb each binary place value by -2 through 2, retain positive weights, and sort. Repeated lists count as separate test cases.',
            'running_example':[1,2,4,7]
        },
        'cases':dict(stats)
    }
    if args.write_report:
        (ROOT/'checks/binary_structure_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__ == '__main__':
    main()
