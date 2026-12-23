"""Corrected harness: a system is skipped only if its certificate LINE TEXT is byte-identical to the
original line at the same position (the first harness compared parsed lists, and 1.0 == 1 in Python)."""
import copy, gzip, json, os, sys, tempfile, io, contextlib
import refine, check_bounds

ORIG = [l for l in gzip.open('bounds25.jsonl.gz', 'rt')]
ORIG_ROWS = [json.loads(l) for l in ORIG]
real_check_system = check_bounds.check_system
real_system = refine.system
STATE = {}

def run(lines, label, raw=False):
    fd, path = tempfile.mkstemp(suffix='.jsonl.gz', dir='.')
    os.close(fd)
    with gzip.open(path, 'wt') as f:
        f.write(''.join(lines))
    STATE['i'] = -1
    STATE['replayed'] = []
    def system(marks, minimum, exclude):
        STATE['i'] += 1
        return real_system(marks, minimum, exclude)
    def fast(n, marks, minimum, cap, proofs, system=None):
        i = STATE['i']
        if i < len(lines) and i < 139 and lines[i] == ORIG[i]:
            return 26, 26*system.dim
        STATE['replayed'].append(i)
        return real_check_system(n, marks, minimum, cap, proofs, system)
    refine.system = system
    refine.check_system = fast
    try:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            refine.check(path)
        out = 'PASSED'
    except Exception as e:
        out = f'REJECTED: {type(e).__name__}: {str(e)[:100]}'
    finally:
        refine.system = real_system
        os.remove(path)
    print(f'{label:72s} -> {out}  [really replayed systems: {STATE["replayed"]}]', flush=True)
    return out

def dump(row):
    return json.dumps(row, separators=(',', ':'), ensure_ascii=False) + '\n'

def with_row(i, fn):
    rows = list(ORIG)
    r = copy.deepcopy(ORIG_ROWS[i])
    fn(r)
    rows[i] = dump(r)
    assert rows[i] != ORIG[i]
    return rows

def with_text(i, old, new, count=1):
    rows = list(ORIG)
    assert old in rows[i]
    rows[i] = rows[i].replace(old, new, count)
    assert rows[i] != ORIG[i]
    return rows

if __name__ == '__main__':
    S = 84
    # find a proof with d == 1 and a proof with a small multiplier
    d1 = [(i, k) for i in (83, 84, 85, 95) for k, p in enumerate(ORIG_ROWS[i][4]) if p[0] == 1]
    print('proofs with d == 1:', d1[:6])
    i, k = d1[0]
    def t(r): r[4][k][0] = 1.0
    run(with_row(i, t), f'sys {i} proof {k}: scale 1 -> 1.0 (float)')
    def t(r): r[4][k][0] = True
    run(with_row(i, t), f'sys {i} proof {k}: scale 1 -> true (bool)')
    def t(r): r[4][k][0] = "1"
    run(with_row(i, t), f'sys {i} proof {k}: scale 1 -> "1" (string)')
    # small multipliers
    small = [(i, k, j) for i in (83, 84, 85, 95) for k, p in enumerate(ORIG_ROWS[i][4]) for j, (n, m) in enumerate(p[1:], 1) if abs(m) < 2**50]
    print('small multipliers found:', len(small))
    if small:
        i, k, j = small[0]
        print('   using', i, k, ORIG_ROWS[i][4][k][j])
        def t(r): r[4][k][j][1] = float(r[4][k][j][1])
        run(with_row(i, t), f'sys {i} proof {k}: multiplier -> exactly representable float')
    ones = [(i, k, j) for i in range(83, 139) for k, p in enumerate(ORIG_ROWS[i][4]) for j, (n, m) in enumerate(p[1:], 1) if m == 1 and n[0] != 'M']
    print('non-M multipliers equal to 1:', len(ones))
    if ones:
        i, k, j = ones[0]
        def t(r): r[4][k][j][1] = True
        run(with_row(i, t), f'sys {i} proof {k}: multiplier 1 -> true (bool) on {ORIG_ROWS[i][4][k][j][0][0]} row')
    def t(r): r.append('junk')
    run(with_row(S, t), f'sys {S}: extra 6th field in the line')
    def t(r): r[4][3] = [2*r[4][3][0]] + [[n, 2*m] for n, m in r[4][3][1:]]
    run(with_row(S, t), f'sys {S} proof 3: d and all multipliers doubled (a valid proof)')
    # harmless renamings of the same row
    p = ORIG_ROWS[S][4][2]
    j = next(j for j, (n, m) in enumerate(p[1:], 1) if n[0] == 'T')
    def t(r): r[4][2][j][0] = r[4][2][j][0].replace(',', ', +')
    run(with_row(S, t), f'sys {S} proof 2: T name with spaces and plus signs (same row)')
    def t(r): r[4][2][j][0] = 'T' + ','.join(chr(0x660+int(c)) if c.isdigit() and len(c) == 1 else c for c in r[4][2][j][0][1:].split(','))
    run(with_row(S, t), f'sys {S} proof 2: T name with Arabic-Indic digits (same row)')
    # same row listed twice with split multiplier (valid)
    def t(r):
        n, m = r[4][2][j]
        if m > 1:
            r[4][2][j][1] = m - 1; r[4][2].append([n, 1])
    run(with_row(S, t), f'sys {S} proof 2: T row split into two entries (a valid proof)')
    # one M row negative + T: make T multiplier positive but wrong and compensate with fake row name 'Mfoo'
    def t(r): r[4][2].append(['M', 5])
    run(with_row(S, t), f'sys {S} proof 2: row named "M" with no index')
    def t(r): r[4][2].append(['', 5])
    run(with_row(S, t), f'sys {S} proof 2: row with empty name')
    def t(r): r[4][2].append(['C ', 5])
    run(with_row(57, t), 'sys 57 proof 2: row named "C " (trailing space)')
    def t(r): r[4][2].append(['V0', 0])
    run(with_row(S, t), f'sys {S} proof 2: V row with multiplier 0')
    def t(r): r[4][2].append(['V 0', 1]); 
    run(with_row(S, t), f'sys {S} proof 2: extra V row (multiplier 1) not compensated')
    # proofs as dict / string
    def t(r): r[4] = {str(q): p for q, p in enumerate(r[4])}
    run(with_row(S, t), f'sys {S}: proofs given as an object keyed "0".."25"')
    def t(r): r[4][3] = "1"
    run(with_row(S, t), f'sys {S} proof 3: proof replaced by a string')
    # whole-line: NaN
    run(with_text(S, '[[', '[[NaN,', 1) if False else with_row(S, lambda r: r[4][3].__setitem__(0, float('nan'))), f'sys {S} proof 3: scale NaN')
    # the last system, last proof: change
    def t(r): r[4][25][-1][1] += 1
    run(with_row(138, t), 'sys 138 proof 25 (last identity in file): last multiplier +1')
    def t(r): r[4][0][-1][1] += 1
    run(with_row(0, t), 'sys 0 proof 0 (first identity in file): last multiplier +1')
