"""Write Bound27/DDes modules for designs: one with the data and shape, one per chunk.

Usage: python3 -B gen/design_modules.py <jobs.txt> <set>:<name>:<system> ...
The part is the root part of system <system> of that set (data/b<set>/S<system>.json);
the design must have the same groups and its coset profiles must be among its types.
"""
import json, sys
from pathlib import Path

L = lambda xs: '[' + ', '.join(map(str, xs)) + ']'
LL = lambda xss: '[' + ', '.join(L(x) for x in xss) + ']'


def types(part):
    dd, ks, cs = part
    return sorted(tuple(sorted((tuple(k), c[t]) for k, c in zip(ks, cs) if c[t])) for t in range(len(cs[0])))


jobs = []
total = 0
for arg in sys.argv[2:]:
    setname, name, si = arg.split(':')
    d = json.load(open(f'data/designs/{setname}/{name}.json'))
    part = json.load(open(f'data/b{setname}/S{si}.json'))['parts'][0]
    dims, keys, counts = part
    assert dims == d['dims'], (name, dims, d['dims'])
    assert set(types(d['part'])) <= set(types(part)), name
    mod = f'S{setname}_{name}'
    k, rr = len(d['rows']), len(d['reps'])
    s = max(1, 32768 // 4 ** k)
    c = -(-4 ** rr // s)
    total += 4 ** (k + rr)
    Path(f'Bound27/DDes/{mod}.lean').write_text(f'''import Bound27.DesignCheck

/-! Design `{name}` of the {setname}-input bound (root part of system {si}). -/

namespace Bound27.DDes.{mod}
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dd : Data := ⟨{L(d['dims'])}, {LL(d['rows'])}, {LL(d['reps'])}, {L(d['pivots'])}⟩
def pp : Part := ⟨{L(dims)}, {LL(keys)}, {LL(counts)}⟩
/-- Representatives per chunk and number of chunks. -/
def chunkSize : ℕ := {s}
def chunks : ℕ := {c}
theorem shape : shapeOK dd pp = true := by decide +kernel
end Bound27.DDes.{mod}
''')
    jobs.append(f'Bound27.DDes.{mod}')
    for i in range(c):
        Path(f'Bound27/DDes/{mod}_C{i}.lean').write_text(f'''import Bound27.DDes.{mod}

namespace Bound27.DDes.{mod}
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chunk{i} : repsOK dd pp {i * s} {(i + 1) * s} = true := by decide +kernel
end Bound27.DDes.{mod}
''')
        jobs.append(f'Bound27.DDes.{mod}_C{i}')
Path(sys.argv[1]).write_text('\n'.join(jobs) + '\n')
print(len(jobs), 'modules', total, 'words')
