from copy import deepcopy
import verify as v
a=v.read(); n=0
def mutations(obj):
    if isinstance(obj,dict):
        for k in obj:
            for t in mutations(obj[k]): yield {**obj,k:t}
    elif isinstance(obj,list):
        for i,w in enumerate(obj):
            for t in mutations(w): yield obj[:i]+[t]+obj[i+1:]
    else: yield obj+1 if isinstance(obj,int) else obj+'?'
prefix=list(v.hits())
for bad in mutations(a):
    try:
        v.algebra(bad)
        v.check(prefix==bad['decimal_prefix_through_99999'])
    except ValueError: n+=1
    else:raise RuntimeError("tamper escaped")
print("rejected",n,"mutations")
