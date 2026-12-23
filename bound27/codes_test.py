"""The streamed counts in codes.py against the plain ones, on random codes of length 16 and 20."""
import random, time
import codes
import tree_test as T

for n, tops, seeds in ((15, [('w6',), ('c4_2',), ('c4_3',), ('w6', 'd4')], 6), (19, [('w6', 'd4'), ('c4_2', 'd4'), ('c6_3',), ('c5_3', 'd4')], 2)):
    codes.setup(n+1)
    same = skipped = 0
    slow = fast = 0
    for marks in tops:
        for seed in range(seeds):
            rng = random.Random(seed)
            basis = codes.complete(T.plant(marks, rng), rng)
            out = []
            for f in (codes.classify_plain, codes.classify):
                try:
                    comps, six, en = f(basis, 0)
                    out.append((sorted(map(repr, comps)), sorted(six), en))
                except codes.Skip as e:
                    out.append(str(e))
            assert out[0] == out[1], (marks, seed)
            if isinstance(out[0], str):
                skipped += 1
                continue
            sites = list(range(n+1))
            rng.shuffle(sites)
            cut = sorted(rng.sample(range(1, n), 3))
            groups = [(0,)] + [tuple(s for s in sites[a:b] if s) for a, b in zip([0]+cut, cut+[n+1])]
            for k in range(5):
                sub = basis[:k]
                t = time.time(); x = codes.coset_profiles_plain(basis, sub, groups); slow += time.time()-t
                t = time.time(); y = codes.coset_profiles(basis, sub, groups); fast += time.time()-t
                assert x == y, (marks, seed, k)
                same += 1
    print(f'length {n+1}: {same} coset counts equal, {skipped} codes skipped alike; plain {slow:.1f} s, streamed {fast:.1f} s')
