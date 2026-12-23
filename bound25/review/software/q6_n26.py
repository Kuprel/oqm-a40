"""Independent real-code test at full length 26 of the three exclusions (no6, unpaired, avoid) and of the
whole chain for those systems.  Random Hermitian self-dual codes of length 26 with a planted marked subcode
are enumerated completely (4^13 words, numpy, packed 2 bits per site).  When the code satisfies the
sub-case hypothesis (decided from the full word list, not from the construction), check that
  * every coset of the marked subcode that occurs is a column kept by refine.system(marks, 6, exclude),
  * every M row used by the certificate vanishes on the true coset counts, every T row is >= 0,
  * each certificate identity reproduces d * L_{s,k} with L computed directly from (A_j, B_j), and L >= 0."""
import gzip, json, random, sys, time
from collections import Counter
from math import comb
import numpy as np
import refine
from check_bounds import expand, read_row
from q5_realcodes import make_code, span, add, smul, group_weights

N = 26; m = 12
LOW = np.uint64((4**N-1)//3)

def pack(v): return sum(a << (2*j) for j, a in enumerate(v))

def run(idx, marks, exclude, rng, certrow, want):
    s = refine.system(marks, 6, exclude)
    kept = {ids: j for j, ids in enumerate(s.columns)}
    done = 0; attempts = 0
    while done < want and attempts < 12:
        attempts += 1
        gens, info, used = make_code(marks, N, rng)
        # lazy lookup tables: local pattern -> coset type index (filled for the patterns that occur)
        tables = []; shifts = []; masks = []; fillers = []
        for p, (st, size, dims, rows) in enumerate(info):
            U = span(rows, size)
            tab = np.full(4**size, -2, dtype=np.int64); cache = {}
            def fill(codes, tab=tab, cache=cache, U=U, dims=dims, size=size, p=p):
                for code in codes:
                    code = int(code)
                    r = tuple((code >> (2*j)) & 3 for j in range(size))
                    prof = tuple(sorted(Counter(group_weights(add(r, u), dims) for u in U).items()))
                    if prof not in cache:
                        hits = [i for i, col in enumerate(s.parts[p][1]) if tuple(sorted(dict(col).items())) == prof]
                        cache[prof] = hits[0] if len(hits) == 1 else -1
                    tab[code] = cache[prof]
            tables.append(tab); shifts.append(np.uint64(2*st)); masks.append(np.uint64(4**size-1)); fillers.append(fill)
        nloc = [len(cs) for _, cs in s.parts[:-1]]
        rest = N - used
        restmask = np.uint64(sum(1 << (2*j) for j in range(used, N)))
        # tetrads planted in block parts (weight-4 words of the block subcodes)
        tet = set()
        for (st, size, dims, rows) in info:
            brs = rows[1:] if marks[0][0] == 'c' and st == 0 else (rows if not (st == 0 and marks[0][0] in 'wp') else [])
            for u in span([(0,)*st + r + (0,)*(N-st-size) for r in brs], N):
                if sum(1 for t in u if t) == 4: tet.add(pack(u))
        xrest = np.uint64(sum(1 << (2*j) for j in range(1, 6)))
        blk = np.uint64(sum(1 << (2*j) for j in range(info[1][0], info[1][0]+info[1][1]))) if len(info) > 1 else np.uint64(0)
        inner = np.zeros(1, dtype=np.uint64)
        for g in gens[:10]:
            inner = np.concatenate([inner ^ np.uint64(pack(smul(c, g))) for c in range(4)])
        AB = np.zeros((2, N+1), dtype=np.int64)
        keysize = int(np.prod(nloc))*(rest+1)
        colcount = np.zeros(keysize, dtype=np.int64)
        w2 = 0; w4 = []; six_root = six_bad = 0
        for c in range(64):
            off = np.uint64(0)
            for t, g in enumerate(gens[10:]):
                off ^= np.uint64(pack(smul((c >> (2*t)) & 3, g)))
            w = inner ^ off
            live = (w | (w >> np.uint64(1))) & LOW
            wt = np.bitwise_count(live).astype(np.int64)
            root = (live & np.uint64(1)).astype(np.int64)
            AB += np.bincount(root*(N+1) + wt, minlength=2*(N+1)).reshape(2, N+1)
            w2 += int((wt == 2).sum())
            w4 += [int(x) for x in w[wt == 4]]
            sel = (wt == 6) & (root == 1)
            six_root += int(sel.sum())
            if exclude == 'unpaired':
                six_bad += int((np.bitwise_count(live[sel] & xrest) == 1).sum())
            elif exclude == 'avoid':
                six_bad += int(((live[sel] & blk) != 0).sum())
            elif exclude == 'no6':
                six_bad += int(sel.sum())
            key = np.zeros(len(w), dtype=np.int64)
            for tab, sh, mk, nl, fill in zip(tables, shifts, masks, nloc, fillers):
                pat = ((w >> sh) & mk).astype(np.int64)
                if c == 0 or (tab[pat] == -2).any():
                    u = np.unique(pat); fill(u[tab[u] == -2])
                loc = tab[pat]
                assert (loc >= 0).all(), 'restriction not orthogonal to the marked subcode'
                key = key*nl + loc
            key = key*(rest+1) + np.bitwise_count(live & restmask).astype(np.int64)
            colcount += np.bincount(key, minlength=keysize)
        hyp = (w2 == 0) and (set(w4) == tet) and six_bad == 0
        if not hyp:
            print(f'   [{marks} {exclude!r}] code {attempts}: hypothesis not met (w2={w2}, weight-4 words={len(w4)} vs planted {len(tet)}, forbidden weight-6 root words={six_bad}); skipped', flush=True)
            continue
        Usize = 1
        for (st, size, dims, rows) in info: Usize *= 4**len(rows)
        vec = [0]*s.dim; missing = []
        for key in np.flatnonzero(colcount):
            k = int(key); r = k % (rest+1); k //= (rest+1); ids = []
            for nl in reversed(nloc):
                ids.append(k % nl); k //= nl
            ids = tuple(reversed(ids)) + (r,)
            cnt = int(colcount[key]); assert cnt % Usize == 0
            if ids not in kept: missing.append((ids, cnt//Usize))
            else: vec[kept[ids]] = cnt//Usize
        if missing:
            print(f'!! [{marks} {exclude!r}] OCCURRING COSET TYPE NOT AMONG KEPT COLUMNS: {missing[:5]}', flush=True)
            done += 1; continue
        # rows and identities on the true counts
        columns = list(expand(s)); cache = {}; nM = nT = 0; minL = None
        for si, sign in enumerate((1, -1)):
            for k in range(m+1):
                L = sum(comb(m-j, k-j) * (-1)**j * 7**(m-j) * (3*int(AB[0, 2*j]) + sign*int(AB[1, 2*j+2])) for j in range(k+1))
                assert L >= 0, ('BOUND VIOLATED', marks, sign, k)
                minL = L if minL is None else min(minL, L)
                pr = certrow[4][si*(m+1)+k]; tot = 0
                for name, mult in pr[1:]:
                    if name not in cache:
                        val = sum(a*b for a, b in zip(read_row(s, columns, None, name), vec))
                        if name[0] == 'M': assert val == 0, ('M row nonzero on a real code', name); nM += 1
                        else: assert val >= 0, ('inequality row negative on a real code', name); nT += name[0] == 'T'
                        cache[name] = val
                    tot += mult*cache[name]
                assert tot == pr[0]*L, ('identity does not reproduce the true coefficient', marks, sign, k)
        done += 1
        print(f'   [{marks} {exclude!r}] code {attempts}: hypothesis met (weight-6 words through root: {six_root}); occurring column types {sum(1 for v in vec if v)}/{s.dim}; '
              f'all kept; {nM} M rows = 0, {nT} T rows >= 0, 26 identities reproduce L, min L = {minL}', flush=True)
    return done

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    want = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    cert = [json.loads(l) for l in gzip.open('bounds25.jsonl.gz', 'rt')]
    plans = list(refine.plans())
    sel = [int(a) for a in sys.argv[3:]] or [83, 84, 86, 87, 90, 91, 126]
    t0 = time.time()
    for idx in sel:
        marks, minimum, cap, exclude = plans[idx]
        assert minimum == 6 and cert[idx][:4] == [list(marks), 6, None, exclude]
        n = run(idx, marks, exclude, rng, cert[idx], want)
        print(f'system {idx} {marks} {exclude!r}: {n} codes checked  ({time.time()-t0:.0f}s)', flush=True)
