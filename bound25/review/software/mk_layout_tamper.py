import gzip, json, copy
ORIG = [l for l in gzip.open('bounds25.jsonl.gz', 'rt')]
R = [json.loads(l) for l in ORIG]
def dump(r): return json.dumps(r, separators=(',', ':')) + '\n'
# L1: raise the cap of ('s1','e5') from 0 to 1 in layouts25.json and in the certificate header
txt = open('layouts25.json').read()
assert '[["s1", "e5"], 0]' in txt
open('L1/layouts25.json', 'w').write(txt.replace('[["s1", "e5"], 0]', '[["s1", "e5"], 1]'))
rows = list(ORIG); r = copy.deepcopy(R[57]); assert r[0] == ['s1', 'e5'] and r[2] == 0; r[2] = 1; rows[57] = dump(r)
gzip.open('L1/c.jsonl.gz', 'wt').write(''.join(rows))
# L3: drop the first layout (root in D26) from layouts25.json and its certificate line
assert '[["d26"], null],\n' in txt
open('L3/layouts25.json', 'w').write(txt.replace('[["d26"], null],\n', ''))
gzip.open('L3/c.jsonl.gz', 'wt').write(''.join(ORIG[1:]))
