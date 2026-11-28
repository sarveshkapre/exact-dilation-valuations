"""Independent coefficient recurrence and adversarial tests at the claimed thresholds."""
import argparse
import json
from math import comb
from pathlib import Path

def counts(c, nmax):
    # (1-x)^c B_c(x) = B_c(x^2). Coefficient n>0 only uses previous entries.
    kernel = [(-1)**j * comb(c,j) for j in range(1,c+1)]
    b = [1]
    for n in range(1,nmax+1):
        previous = b[n//2] if n % 2 == 0 else 0
        b.append(previous - sum(w*b[n-i-1] for i,w in enumerate(kernel[:n])))
    return b

def valuation(x):
    if not x:
        raise ValueError("A claimed nonzero difference vanished.")
    return (x & -x).bit_length()-1

def require(test, message):
    if not test:
        raise ValueError(str(message))

def report():
    colors = [2,4,6,8,10,12,14,16,18,28,30,32,34,60,62,64,66,126,128,130]
    bound = 2048
    checks = 0
    boundary = []
    for c in colors:
        b = counts(c,bound)
        v,s = valuation(c),c.bit_length()
        d = (c >> v).bit_length()-1
        t = 1 << (s-1)
        before = (valuation(b[2*t]-b[t]), valuation(b[4*t]-b[t]))
        at = (valuation(b[4*t]-b[2*t]), valuation(b[8*t]-b[2*t]))
        require(before==(0,0) and at==(v+2,v+2), (c,before,at))
        boundary.append(dict(colors=c,s=s,d=d,before=list(before),at=list(at)))
        for k in range(s, bound.bit_length()-1):
            for n in [1,2,3,4,5,6,8,9,12]:
                hi = n << (k+1)
                if hi > bound: continue
                require(valuation(b[hi]-b[n << k]) == k+1-d+valuation(n),(c,k,n,"adjacent"))
                checks += 1
                if k>s:
                    require(valuation(b[hi]-b[n << (k-1)]) == k-d+valuation(n),(c,k,n,"two-step"))
                    checks += 1
    b = counts(7,bound)
    even_orders = [valuation(b[2 << (k+1)]-b[2 << (k-1)]) for k in (5,6)]
    require(even_orders==[9,12],"unexpected seven-color controls")
    return dict(coefficient_index_limit=bound,positive_formula_checks=checks,
                thresholds=boundary,seven_orders_at_n2_k5_k6=even_orders)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    args=ap.parse_args()
    data=json.dumps(report(),indent=2)+"\n"
    if args.check:
        require(Path(__file__).with_name("boundaries.json").read_text()==data,"boundary report mismatch")
        print("Boundary and off-by-one tests reproduced.")
    else: print(data,end="")
