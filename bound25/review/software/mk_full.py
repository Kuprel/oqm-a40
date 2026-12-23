import gzip, json, copy
ORIG = [l for l in gzip.open('bounds25.jsonl.gz', 'rt')]
R = [json.loads(l) for l in ORIG]
def dump(r): return json.dumps(r, separators=(',', ':')) + '\n'
def write(name, lines):
    with gzip.open('full/'+name, 'wt') as f: f.write(''.join(lines))
# A: flip the sign of one T multiplier in system 84
rows = list(ORIG); r = copy.deepcopy(R[84])
k, j = next((k, j) for k, p in enumerate(r[4]) for j, (n, m) in enumerate(p[1:], 1) if n[0] == 'T')
r[4][k][j][1] *= -1; rows[84] = dump(r); write('A_Tflip.jsonl.gz', rows)
# B: last system, one M multiplier +1
rows = list(ORIG); r = copy.deepcopy(R[138])
k, j = next((k, j) for k, p in enumerate(r[4]) for j, (n, m) in enumerate(p[1:], 1) if n[0] == 'M')
r[4][k][j][1] += 1; rows[138] = dump(r); write('B_Mplus1.jsonl.gz', rows)
# C: delete line 100
rows = list(ORIG); del rows[100]; write('C_del100.jsonl.gz', rows)
# D: relabel exclusion of system 83 in the certificate header only
rows = list(ORIG); r = copy.deepcopy(R[83]); r[3] = ''; rows[83] = dump(r); write('D_relabel.jsonl.gz', rows)
# E: swap the proofs (not headers) of systems 88 and 89
rows = list(ORIG); a = copy.deepcopy(R[88]); b = copy.deepcopy(R[89]); a[4], b[4] = b[4], a[4]
rows[88] = dump(a); rows[89] = dump(b); write('E_swapproofs.jsonl.gz', rows)
