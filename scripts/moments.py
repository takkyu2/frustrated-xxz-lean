#!/usr/bin/env python3
"""Generate exact finite linear combinations for the polynomial infrared price.

No numerical integration is used; the recurrence, base intervals, and
polynomial identities are all proved inside Lean.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

class Poly(dict):
    def __add__(self,p):
        h=Poly(self)
        for t,x in lift(p).items():
            h[t]=h.get(t,Q(0))+x
            if not h[t]:del h[t]
        return h
    __radd__=__add__
    def __neg__(self):
        return self*(-1)
    def __sub__(self,p):
        return self+(-p)
    def __rsub__(self,p):
        return -self+p
    def __mul__(self,p):
        h=Poly()
        for ((i,j),x),((k,l),y) in product(self.items(),lift(p).items()):
            h+=Poly({(i+k,j+l):x*y})
        return h
    __rmul__=__mul__
    def __pow__(self,n):
        return self*self**(n-1) if n else lift(1)
    def __truediv__(self,n):
        return self*Q(1,n)

def lift(p):
    return p if isinstance(p,Poly) else Poly({(0,0):Q(p)})

x=Poly({(1,1):Q(1)})
y=Poly({(2,0):Q(1),(0,2):Q(1)})-1
crown=len(sys.argv)==3 and sys.argv[2]=='crown'
W=(1+2*x+y)*(3*x-1)**2/16 if crown else (64*x**3+24*x**2-28*x*y-11*x+1)/50
P=Q(17,10)+Q(3,2)*x
B=(1-2*x+y)*(2*P-(1-x)*P**2)
H=(1-2*x+y)*(1-y)*P**2
rows=[('primary','filterW',W),('first','(fun x y => filterW x y*x)',x*W),
      ('side','(fun x y => filterW x y*y)',y*W),
      ('improve','(fun x y => filterW x y*Moment.base x y)',B*W),
      ('second','(fun x y => filterW x y*Moment.boost x y)',H*W)]

def fmt(t):
    return str(t.numerator) if t.denominator==1 else f'{t.numerator}/{t.denominator}'
def mul(v,k):
    return tuple(a*k for a in v)
def add(u,v):
    return tuple(a+b for a,b in zip(u,v))
var=[(0,0),(2,0),(2,2)]
base={k:tuple(Q(k==j) for j in var) for k in var}
bounds=[(1285764495,1285764499),(747951963,747951967),(467766052,467766055)]
def bound(v):
    l=sum(min(a*k,b*k) for k,(a,b) in zip(v,bounds))
    u=sum(max(a*k,b*k) for k,(a,b) in zip(v,bounds))
    return int(l//1)-1,int(-(-u//1))+1
def expr(v):
    return ' + '.join(f'({fmt(k)})*entry {i} {j}' for k,(i,j) in zip(v,var) if k) or '0'
def name(i,j):return f'm{i}_{j}'
lemmas=[]
@lru_cache(None)
def f(i,j):
    if (i,j) in base:return base[i,j]
    assert i>=0 and j>=0 and (i+j)%2==0
    if j>i:
        val=f(j,i)
        proof=f'  rw [Moment.symm {i} {j}]'
        if (j,i) not in base:proof+=f'\n  exact {name(j,i)}'
        else:proof+='\n  ring'
    else:
        if j==0:
            val=add(mul(f(i,2),3),mul(f(i-1,1),-2))
            args=[f'Moment.symm 0 {i}',f'Moment.symm 1 {i-1}',f'Moment.symm 2 {i}',name(i,2),name(i-1,1)]
            a,b=0,i-1
        elif i==1:
            val=mul(add(mul(f(2,2),3),mul(f(0,2),-1)),Q(1,2))
            args=[name(0,2)]
            a,b=0,1
        else:
            a,b=i-2,j-1
            terms=[(a,j,2*a+1),(i-1,b,2*(a+1))]
            if a:terms.append((a-1,b,-2*a))
            val=tuple(Q(0) for _ in var)
            args=[]
            for m,n,c in terms:
                val=add(val,mul(f(m,n),Q(c,2*a+3)))
                if (m,n) not in base:args.append(name(m,n))
        proof=f'  have h := recur {a} {b}\n  norm_num at h\n  linarith only [h,'+','.join(args)+']'
    lemmas.append(f'theorem {name(i,j)} : entry {i} {j} = {expr(val)} := by\n'+proof+'\n\n')
    return val

header="""module

public import J1J2.MomentDigits

@[expose] public section
noncomputable section

namespace FrustratedXXZ.Packet

open TorusFee TorusFee.Moment

"""
end='end FrustratedXXZ.Packet\n'

def make(label,pre,w):
    v=tuple(Q(0) for _ in var)
    h=[]
    refs=[]
    for (i,j),k in sorted(w.items()):
        v=add(v,mul(f(i,j),k))
        h.append(f'((Moment.mono {i} {j}).scale ({fmt(k)}))')
        if (i,j) not in base:refs.append(name(i,j))
    while len(h)>1:
        h=[f'({h[i]}.add\n    {h[i+1]})' if i+1<len(h) else h[i] for i in range(0,len(h),2)]
    lo,hi=bound(v)
    print(label,len(w),lo,hi)
    simpl='[takeGrid,filterW'+(',Moment.base,Moment.test' if label=='improve' else ',Moment.boost,Moment.test' if label=='second' else '')+']'
    return f"""def {label} : ℝ := {expr(v)}

set_option maxHeartbeats 5000000 in
theorem {label}_sum : Sums (takeGrid {pre}) {label} := by
  apply {h[0]}.congr
  · intro u v
    dsimp only {simpl}
    ring
  rw [{','.join(refs)},{label}]
  ring

theorem {label}_bound :
    {lo}/1000000000 ≤ {label} ∧ {label} ≤ {hi}/1000000000 := by
  unfold {label}
  constructor <;> linarith only [base00,base10,base11]

"""

if __name__=='__main__':
    p=Path(sys.argv[1]);p.mkdir()
    body=''.join(make(*r) for r in rows)
    ns='Crown' if crown else 'Packet'
    table='CrownTable' if crown else 'MomentTable'
    header=header.replace('FrustratedXXZ.Packet','FrustratedXXZ.'+ns)
    end=end.replace('FrustratedXXZ.Packet','FrustratedXXZ.'+ns)
    (p/(table+'.lean')).write_text(header+''.join(lemmas)+end)
    tag=f'public import J1J2.{table}\npublic import J1J2.{ns}Window'
    (p/(ns+'Moments.lean')).write_text(header.replace('public import J1J2.MomentDigits',tag)+body+
        "theorem totals : Totals filterW primary first side improve second :=\n"+
        "  ⟨primary_sum,first_sum,side_sum,improve_sum,second_sum⟩\n\n"+end)
