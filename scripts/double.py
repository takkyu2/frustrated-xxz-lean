#!/usr/bin/env python3
"""Emit finite light cones and candidate integer tables for kernel verification in Lean."""
import sys
from pathlib import Path

def nnb(pt,shape=0):
    x,y=pt
    for a,b in [(1,0),(-1,0),(0,1),(0,-1)]:
        if shape==0 or shape==1 and b==0 or shape==2 and a==0:yield (x+a,y+b)
def shape(diag,even):
    q=[(0,0),(1,int(diag))]
    k=sorted(set(q+[r for p in q for r in nnb(p)]))
    l=sorted(set(k+[r for p in k for r in nnb(p)]))
    idx=lambda v:(v[0]+2)*6+(v[1]+2)
    def bonds(S,i):
        R=set()
        for v in S:
            for w in nnb(v):
                R.add((idx(v),idx(w)) if sum(v)%2==i else (idx(w),idx(v)))
        return R
    outer=list(sorted(bonds(q,even)))
    inner=bonds(k,1-even)
    # Remove the least connected vertices first.
    core=set(map(idx,k))
    live=set(map(idx,l))
    order=[]
    while inner:
        by=lambda a:sum(a in e for e in inner)
        a=min((z for z in live if by(z)),key=lambda z:(z in core,by(z),z))
        nxt=sorted((e for e in inner if a in e),key=lambda e:(by(sum(e)-a),e))
        order.extend(nxt);inner.difference_update(nxt)
        live.remove(a)
    return idx(q[0]),idx(q[1]),outer,order
def evaluate(shape,bit,c1=99,s1=20,d1=101,c2=575,s2=48,d2=577):
    a,b,outer,inner=shape
    L=len(outer)+len(inner)
    count=[0,0]
    exists=[0]
    for i,j in inner[::-1]:exists.append(exists[-1]|(1<<i)|(1<<j))
    def loop(x,z,k):
        count[0]+=1
        if k==L:return int(x==0)
        if k>=len(outer):
            if x&exists[L-k]!=x:return 0
            i,j=inner[k-len(outer)]
            c,s,d=c1,s1,d1
        else:
            i,j=outer[k]
            c,s,d=c2,s2,d2
        if ((x>>i)^(z>>i)^(z>>j))&1:
            count[1]+=1
            yz=1-2*int(((z>>i)^(z>>j))&1)
            return c*loop(x,z,k+1)-s*yz*loop(x^(1<<i)^(1<<j),z^(1<<i),k+1)
        return d*loop(x,z,k+1)
    src=((1<<a)|(1<<b))
    u,v=loop(src*(bit!=2),src*(bit!=0),0),d2**len(outer)*d1**len(inner)
    return u,v,count

cases=[('across',0,1),('returning',0,0),('bright',1,1),('dark',1,0)]
profiles=[('gold',(99,20,101,575,48,577)),('blue',(143,24,145,783,56,785))]
head="""module

public import J1J2.DoubleWire

@[expose] public section

namespace FrustratedXXZ.Trial.Double

"""
end="end FrustratedXXZ.Trial.Double\n"
def stamp(a,b):
    return f"⟨{a},{b}⟩"
def listing(ls):
    return ",\n   ".join(",".join(stamp(a,b) for a,b in ls[i:i+6]) for i in range(0,len(ls),6))
def table():
    s=head
    for t,d,e in cases:
        i,j,l,k=shape(d,e)
        s+=f"def {t}1 : List (Wire 36) :=\n  [{listing(l)}]\n\ndef {t}2 : List (Wire 36) :=\n  [{listing(k)}]\n\n"
    for r,co in profiles:
        c1,s1,d1,c2,s2,d2=co
        s+=f"def {r}1 : Ratio := ⟨{c1},{s1},{d1}⟩\ndef {r}2 : Ratio := ⟨{c2},{s2},{d2}⟩\n\n"
    return s+end
def invoice(r,co):
    values=[]
    for t,d,e in cases:
        results=[evaluate(shape(d,e),j,*co) for j in range(3)]
        x,y,z=[k for k,den,c in results]
        den=results[0][1]
        assert all(v[1]==den for v in results)
        values.append("⟨"+str(x)+",\n    "+str(y)+",\n    "+str(z)+",\n    "+str(den)+"⟩")
    rows=",\n   ".join(values)
    s=head.replace('DoubleWire','DoubleCosts')
    s+=f"""def {r} : Estimates :=
  ⟨{rows}⟩

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

"""
    for i,(t,d,e) in enumerate(cases):
        v=('north','south','even','odd')[i]
        s+=f"""theorem {r}_{t} :
    Recorded {r}2 {r}1 {t}1 {t}2 14 {21 if d else 20} {r}.{v} := by
  unfold Recorded
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

"""
    return s+f"""theorem {r}_invoice : Invoice {r}2 {r}1 {r} :=
  ⟨{r}_across,{r}_returning,{r}_bright,{r}_dark⟩

"""+end
if __name__ == "__main__":
    p=Path(sys.argv[1])
    p.mkdir()
    (p/'DoubleTable.lean').write_text(table())
    for r,co in profiles:
        (p/('Double'+r.title()+'.lean')).write_text(invoice(r,co))
