"""Construct the lower bound from scratch, independently of all solver logs."""
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
C={x for x in range(8192)if sum(j+1 for j in range(13) if (x>>j)&1)%14==0}
assert len(C)==586
for y in range(4096):
    s=f'{y:012b}'
    X={int(s[:j]+b+s[j:],2) for j in range(13) for b in '01'}
    assert len(X)==14 and len(X&C)==1
print('VT_0(13) lower bound verified by insertion. Size',len(C),'weights',sorted(Counter(x.bit_count() for x in C).items()))
