"""Tamper harness. Runs the real refine.check on a tampered file, but skips the (already verified)
expensive check for systems whose certificate line is byte-identical to the original and whose
plan tuple matches -- so only the changed systems are replayed with the real check_system.
Usage: tamper.py            (all experiments)
"""
import copy, gzip, json, os, sys, tempfile, traceback
import refine, check_bounds

ORIG = [l for l in gzip.open('bounds25.jsonl.gz', 'rt')]
ORIG_ROWS = [json.loads(l) for l in ORIG]
PLANS = list(refine.plans())
assert len(ORIG) == 139
real_check_system = check_bounds.check_system
DIMS = {}

def fast_check_system(n, marks, minimum, cap, proofs, system=None):
    # identical-to-original shortcut
    for i, (p, r) in enumerate(zip(PLANS, ORIG_ROWS)):
        if (tuple(marks), minimum, cap) == (p[0], p[1], p[2]) and proofs == r[4] and system.dim == DIMS.setdefault(i, system.dim):
            # also require same exclusion: compare the kept column set size via plan lookup
            if FAST_KEY.get('idx') == i:
                return 26, 26*system.dim
    return real_check_system(n, marks, minimum, cap, proofs, system)

FAST_KEY = {}

def run(lines, label):
    """lines: list of text lines for the tampered file."""
    fd, path = tempfile.mkstemp(suffix='.jsonl.gz', dir='.')
    os.close(fd)
    with gzip.open(path, 'wt') as f:
        f.write(''.join(lines))
    # wrap: track the plan index through refine.check by patching refine.system
    counter = {'i': -1}
    real_system = refine.system
    def system(marks, minimum, exclude):
        counter['i'] += 1
        FAST_KEY['idx'] = counter['i'] if (counter['i'] < 139 and PLANS[counter['i']] [0] == marks and PLANS[counter['i']][3] == exclude) else None
        return real_system(marks, minimum, exclude)
    refine.system = system
    refine.check_system = fast_check_system
    try:
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            refine.check(path)
        out = 'PASSED: ' + buf.getvalue().strip().replace('\n', ' | ')
    except Exception as e:
        out = f'REJECTED: {type(e).__name__}: {str(e)[:110]}'
    finally:
        refine.system = real_system
        os.remove(path)
    print(f'{label:70s} -> {out}', flush=True)
    return out

def dump(row):
    return json.dumps(row, separators=(',', ':')) + '\n'

def with_row(i, fn):
    rows = list(ORIG)
    r = copy.deepcopy(ORIG_ROWS[i])
    fn(r)
    rows[i] = dump(r)
    return rows

def first(proof, kind, pred=lambda m: True):
    for j, (name, mult) in enumerate(proof[1:], 1):
        if name[0] == kind and pred(mult):
            return j
    return None

def find_proof(i, kind, pred=lambda m: True):
    for k, pr in enumerate(ORIG_ROWS[i][4]):
        j = first(pr, kind, pred)
        if j is not None:
            return k, j
    raise LookupError

if __name__ == '__main__':
    # 0. control
    run(ORIG, 'control: untouched file')
    S = 84     # ('w6',) unpaired, dim 54
    S2 = 57    # ('s1','e5') cap 0, uses C
    S3 = 95    # c44_23
    k, j = find_proof(S, 'T')
    def t(r): r[4][k][j][1] = -r[4][k][j][1]
    run(with_row(S, t), f'sys {S} proof {k}: flip sign of T multiplier')
    def t(r): r[4][k][j][1] += 1
    run(with_row(S, t), f'sys {S} proof {k}: T multiplier +1')
    def t(r): r[4][k][j][1] = 0
    run(with_row(S, t), f'sys {S} proof {k}: T multiplier set to 0')
    def t(r): del r[4][k][j]
    run(with_row(S, t), f'sys {S} proof {k}: delete a T row')
    k, j = find_proof(S, 'M')
    def t(r): r[4][k][j][1] += 1
    run(with_row(S, t), f'sys {S} proof {k}: M multiplier +1')
    def t(r): r[4][k][j][1] = -r[4][k][j][1]
    run(with_row(S, t), f'sys {S} proof {k}: flip sign of M multiplier')
    k, j = find_proof(S, 'V')
    def t(r): r[4][k][j][1] = -r[4][k][j][1]
    run(with_row(S, t), f'sys {S} proof {k}: flip sign of V multiplier')
    def t(r): r[4][k][j][0] = 'V' + str(int(r[4][k][j][0][1:]) + 1)
    run(with_row(S, t), f'sys {S} proof {k}: V index shifted by one')
    def t(r): r[4][k][j][0] = 'V9999'
    run(with_row(S, t), f'sys {S} proof {k}: V index out of range')
    def t(r): r[4][k][j][0] = 'V-1'
    run(with_row(S, t), f'sys {S} proof {k}: V index -1')
    def t(r): r[4][3][0] += 1
    run(with_row(S, t), f'sys {S} proof 3: scale d+1')
    def t(r): r[4][3][0] = -r[4][3][0]
    run(with_row(S, t), f'sys {S} proof 3: scale -d')
    def t(r): r[4][3][0] = 0
    run(with_row(S, t), f'sys {S} proof 3: scale 0')
    def t(r): r[4][3] = [2*r[4][3][0]] + [[n, 2*m] for n, m in r[4][3][1:]]
    run(with_row(S, t), f'sys {S} proof 3: d and all multipliers doubled (still a valid proof)')
    def t(r): r[4][3][0] = float(r[4][3][0])
    run(with_row(S, t), f'sys {S} proof 3: scale as float')
    def t(r): r[4][3][0] = True
    run(with_row(S, t), f'sys {S} proof 3: scale true')
    def t(r): r[4][3][1][1] = float(r[4][3][1][1])
    run(with_row(S, t), f'sys {S} proof 3: multiplier as float')
    def t(r): r[4][3] = [1]
    run(with_row(S, t), f'sys {S} proof 3: empty proof [1]')
    def t(r): r[4][3], r[4][4] = r[4][4], r[4][3]
    run(with_row(S, t), f'sys {S}: swap proofs k=3 and k=4 (sign +1)')
    def t(r): r[4][3], r[4][16] = r[4][16], r[4][3]
    run(with_row(S, t), f'sys {S}: swap proofs of sign +1,k=3 and sign -1,k=3')
    def t(r): r[4] = r[4][13:] + r[4][:13]
    run(with_row(S, t), f'sys {S}: exchange the two sign halves')
    def t(r): r[4] = r[4][:-1]
    run(with_row(S, t), f'sys {S}: drop last proof (25 proofs)')
    def t(r): r[4] = r[4] + [r[4][-1]]
    run(with_row(S, t), f'sys {S}: append a 27th proof')
    def t(r): r[4][0] = r[4][1]
    run(with_row(S, t), f'sys {S}: proof k=0 replaced by copy of k=1')
    # header relabelling
    def t(r): r[3] = ''
    run(with_row(S, t), f'sys {S}: header exclusion unpaired -> ""')
    def t(r): r[3] = 'no6'
    run(with_row(S, t), f'sys {S}: header exclusion unpaired -> no6')
    def t(r): r[1] = 4
    run(with_row(S, t), f'sys {S}: header minimum 6 -> 4')
    def t(r): r[0] = ['s1']
    run(with_row(S, t), f'sys {S}: header marks w6 -> s1')
    def t(r): r[2] = 5
    run(with_row(S2, t), f'sys {S2}: header cap 0 -> 5')
    def t(r): r.append('junk')
    run(with_row(S, t), f'sys {S}: extra 6th field in the line (ignored by design?)')
    # C row abuse
    def t(r): r[4][0].append(['C', 1])
    run(with_row(S, t), f'sys {S} (no cap): add C row')
    kc, jc = find_proof(S2, 'C')
    def t(r): r[4][kc][jc][1] = -r[4][kc][jc][1]
    run(with_row(S2, t), f'sys {S2} proof {kc}: flip sign of C multiplier')
    def t(r): r[4][kc][jc][1] += 1
    run(with_row(S2, t), f'sys {S2} proof {kc}: C multiplier +1')
    def t(r): del r[4][kc][jc]
    run(with_row(S2, t), f'sys {S2} proof {kc}: delete C row')
    # names
    k, j = find_proof(S3, 'M')
    def t(r): r[4][k][j][0] = 'T' + r[4][k][j][0][1:]
    run(with_row(S3, t), f'sys {S3} proof {k}: rename an M row to T (same index)')
    k, j = find_proof(S3, 'T')
    def t(r): r[4][k][j][0] = 'M' + r[4][k][j][0][1:]
    run(with_row(S3, t), f'sys {S3} proof {k}: rename a T row to M (same index)')
    def t(r): r[4][k][j][0] = r[4][k][j][0] + ',0'
    run(with_row(S3, t), f'sys {S3} proof {k}: T index with one extra coordinate')
    def t(r): r[4][k][j][0] = 'X' + r[4][k][j][0][1:]
    run(with_row(S3, t), f'sys {S3} proof {k}: unknown row letter')
    def t(r):
        nm = r[4][k][j][0]; parts = nm[1:].split(','); parts[-1] = str(int(parts[-1]) + 1)
        r[4][k][j][0] = nm[0] + ','.join(parts)
    run(with_row(S3, t), f'sys {S3} proof {k}: T index last coordinate +1')
    # file-level
    rows = list(ORIG); rows[84], rows[85] = rows[85], rows[84]
    run(rows, 'swap certificate lines 84 and 85')
    rows = list(ORIG); rows[0], rows[1] = rows[1], rows[0]
    run(rows, 'swap certificate lines 0 and 1')
    rows = list(ORIG); del rows[84]
    run(rows, 'delete line 84')
    rows = list(ORIG); del rows[138]
    run(rows, 'delete last line')
    rows = list(ORIG); rows.append(rows[-1])
    run(rows, 'duplicate last line (140 lines)')
    rows = list(ORIG); rows.append('\n')
    run(rows, 'trailing blank line')
    # proofs transplanted between systems with identical headers impossible; transplant proofs of 85 into 84
    def t(r): r[4] = copy.deepcopy(ORIG_ROWS[85][4])
    run(with_row(S, t), f'sys {S}: proofs replaced by those of system 85')
    # transplant between two no6 systems
    def t(r): r[4] = copy.deepcopy(ORIG_ROWS[90][4])
    run(with_row(86, t), 'sys 86 (s1,d4 no6): proofs replaced by those of sys 90 (s1,r8 no6)')
