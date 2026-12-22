"""Validate scan coverage and the absence of strict gains, including split runs."""
from pathlib import Path
import re, sys

root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("results")
def rows(n):
    for line in (root/f"{n}.log").read_text().splitlines():
        m=re.match(r'^(?:batched )?read=(\d+) scanned=(\d+) quartets=(\d+) ties=(\d+) improved=(\d+) outsideHull=(\d+) ',line)
        if not m:raise ValueError(line)
        yield tuple(map(int,m.groups()))
classes=[0,0,1,1,2,4,11,26,101,440,3132,40457,1274068]
total=0
print('inputs       graphs         quartets       ties')
for n in range(2,13):
    data=list(rows(n))
    expected=classes[n]
    # For a sharded run the two complementary distance filters each
    # read the full catalogue. The shards within a filter partition it.
    if n==12 and len(data)==3:
        assert [q[0] for q in data]==[classes[12],195455,classes[12]]
        assert [q[1] for q in data]==[1078549,195455,64]
        assert all(q[2]==q[1]*n*(1<<(2*n-3)) for q in data)
    elif len(data)>1:
        assert n==11 and len(data)==5
        assert sum(q[0] for q in data[:2])==classes[n]
        assert sum(q[0] for q in data[2:])==classes[n]
        assert sum(q[1] for q in data[:2])==13707
    else:
        assert data[0][0]==classes[n]
    count,tests,ties,improved,outside=[sum(q[j] for q in data) for j in range(1,6)]
    assert count==expected and tests==expected*n*(1<<(2*n-3))
    assert not improved and not outside
    assert ties=={2:2,6:6,10:10}.get(n,0)
    total+=tests
    print(f'{n-1:6} {count:12,} {tests:16,} {ties:10}')
print(f'All classes through eleven inputs: {total:,} quartets')
