#!/usr/bin/env python3
"""Generate kernel-checkable integer arithmetic for width-four strip trial states.

Only exact integer and rational computations enter the generated Lean code;
floating-point diagnostics are printed for inspection only and do not affect output.
"""
from pathlib import Path
import argparse, hashlib, json
import numpy as np

def read_tensor(path):
    o=json.loads(path.read_text())
    S=o['scale']
    z=np.array(o['columns'],dtype=object)
    p=np.array(o['mass'],dtype=object)
    n=len(p)
    assert o["width"]==4 and z.shape==(16,n,n)
    assert all(type(v)==int for v in [*p,*z.flat,S]) and sum(p)==S and min(p)>0
    u,v=o['ratio']
    c,s,m=v*v-u*u,2*u*v,u*u+v*v
    assert c>0 and c*c+s*s==m*m
    print('source',path.name,hashlib.sha256(path.read_bytes()).hexdigest())
    return n,S,z,p,(c,s,m)

def pack(values,width,stride):
    code=0
    for i,v in enumerate(values):
        a=int(v)+(1<<(width-1))
        assert 0<=a<(1<<width)
        code|=a<<(stride*i)
    return code

def tree(data,x='q'):
    def go(l,r):
        if r==l+1:return hex(data[l])
        p=(l+r)//2
        return f"(bif Nat.ble {x} {p-1} then {go(l,p)} else {go(p,r)})"
    return go(0,len(data))

def header(imports,label):
    return 'module\n\n'+''.join('public import '+s+'\n' for s in imports)+f"""
/- Generated from checked integer data by scripts/seam.py. -/
@[expose] public section

namespace FrustratedXXZ.Seam.Sample{label}

set_option maxRecDepth 8192
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 524288

"""
def close(label):
    return f"\nend FrustratedXXZ.Seam.Sample{label}\n"

def save(out,label,suffix,src):
    f=out/("Stream"+label+suffix+".lean")
    with f.open("x") as fp: fp.write(src+close(label))
    print(f.name,f.stat().st_size,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)

def generate_base(out,label,n,S,z,p,angle):
    E,R=10**7,128
    assert S<=min(p)*R**2
    X=z.reshape(-1,n)
    Y=z.transpose(1,0,2).reshape(n,-1)
    gram=Y@Y.T-np.eye(n,dtype=object)*S**2
    pushed=X.T@(np.tile(p,16)[:,None]*X)-S**2*np.diag(p)
    h=max(sum(abs(r)) for r in gram)*E
    k=max(sum(abs(r)) for r in pushed)*E*R**2
    print('relative budget gram',h/S**2,'flow',k/S**3)
    assert h<=S**2 and k<=S**3
    W,B,D=108,224,8
    assert 16*n<=2**D and 16*n*2**(2*W)<2**B
    src=header(['J1J2.SeamRepair'],label)
    src+=f"def mass (q : Nat) : Nat :=\n  {tree(list(map(int,p)))}\n\n"
    for name,data in [('rows',z),('cols',z.transpose(0,2,1)),('wt',z.transpose(0,2,1)*p)]:
        blocks=[pack((sign*v for v in a.flat),W,B) for sign in (1,-1) for a in data]
        src+=f"def {name} (q i : Nat) : Nat :=\n  Nat.shiftRight {tree(blocks)} (Nat.mul {n*B} i)\n\n"
    src+=f"""def input : Digits {n} := ⟨⟨{W},{B},{D}⟩,{S},mass,rows,cols,wt⟩

theorem packed : input.consistent = true := by decide +kernel

theorem good : input.Good :=
  ⟨packed,by decide +kernel,by decide +kernel⟩

theorem meets : input.limits {E} {R} = true := by decide +kernel
"""
    save(out,label,"Base",src)

def hits(e,w):
    (k,u),(l,v)=e
    return sum((i==k and b!='y') or (i==l and b!='x') for i,b in w)%2
def path():
    out=[]
    for x in (0,1):
        a,b=(x,2),(x,3)
        out.extend([((b,'y'),(a,'x')), ((a,'y'),(b,'x'))])
    return out
def lift(w,p):
    if not p:
        yield w
        return
    yield from lift(w,p[1:])
    e=p[0]
    if hits(e,w):
        yield from lift(w+e,p[1:])
def select(w,a):
    return tuple(((x,(y+1)%4),b) for ((x,y),b) in w if (y>=3)==a)
def col(w,x):
    return tuple((y,b) for ((i,y),b) in w if i==x)
def kind(w):
    x,z,s=0,0,0
    for i,b in w:
        bit=1<<i
        if b!='x': z^=bit
        if b!='z':
            s ^= int((z&bit)!=0); x^=bit
    return (x,z,s)
def rows():
    for k in range(4):
        for a,b in [((0,k),(1,k)),((0,k),(0,k+1)),((0,k),(1,k+1)),((0,k+1),(1,k))]:
            for c in 'xyz':
                yield k,a,b,c,tuple(lift(((a,c),(b,c)),path()))

def perm(w):
    x,z,s=kind(w)
    return sum(((i^x)+16*((s+(z&i).bit_count())%2))<<(5*i) for i in range(16))

def transfer(z,p,q,left):
    n=len(p)
    mat=np.zeros((n,n),dtype=object)
    for i in range(16):
        j=q>>(5*i)&31
        v=z[j%16] if j<16 else -z[j%16]
        mat+=(v.T@(p[:,None]*z[i]) if left else v@z[i].T)
    return mat

def generate_parts(out,label,n,S,z,p,angle):
    E=10**7
    W,B,D=168,352,9
    assert n*n <= 2**D and n*n*2**(2*W)<2**B
    allw=[w for *_,ws in rows() for w in ws]
    used=sorted({select(w,a) for w in allw for a in (0,1)})
    data=[{q:transfer(z,p,q,s==0) for q in sorted({perm(col(w,s)) for w in used})}
          for s in [0,1]]
    c,r,m=angle
    den=m**4*(E**4*S**5)**2
    def value(w):
        u,v=(t[perm(col(w,i))] for i,t in enumerate(data))
        return (E-1)**4 * (u*v).sum()
    def run(w,l):
        if not l:return value(select(w,False))*value(select(w,True))
        t=l[0]
        base=run(w,l[1:])
        if hits(t,w):return c*base+r*run(w+t,l[1:])
        return m*base
    fees=[0]*4
    for i,a,b,letter,_ in rows():
        t=run(((a,letter),(b,letter)),path())
        d=int(a[0]!=b[0] and a[1]!=b[1])
        if letter=='x':fees[2*d+1]+=t if d else -t
        else:fees[2*d]+=t if letter=='z' else -t
    print('a b c d',*(round(j/(32*den),12) for j in fees))
    print('XY score', (fees[0]-.305*fees[2])/(32*den))
    groups=[]
    covered=[]
    directories=[]
    for side,values in zip(('left','right'),data):
        li=[]
        names=[]
        for group,start in enumerate(range(0,len(values),8)):
            ps=list(values.items())[start:start+8]
            tag=side+str(group)
            suffix=tag.capitalize()
            groups.append('J1J2.Stream'+label+suffix)
            names.append(tag+'Table')
            li.append(tag+'Proof')
            src=header(['J1J2.SeamCache','J1J2.Stream'+label+'Base'],label)
            src+='open Digits\n\n'
            fmt=f"(⟨{W},{B},{D}⟩ : Lane.Layout)"
            recs=[]
            for j,(q,A) in enumerate(ps):
                h=tag+str(j)
                recs.append(f'({q},{h})')
                src+=f'def {h} : Nat := {hex(pack(A.flat,W,B))}\n\n'
                src+=f'theorem {h}Ok : matched {fmt} {n} input.{side} {q} {h} = true := by decide +kernel\n\n'
            src+=f"def {tag}Table : Directory := [{','.join(recs)}]\n\n"
            src+=f"theorem {tag}Proof : Covered {fmt} {n} input.{side} {tag}Table := by\n"
            src+=f"  unfold {tag}Table\n"
            for j in range(len(ps)):src+=f"  apply add_entry {tag}{j}Ok\n"
            src+="  exact no_entries _ _ _\n"
            save(out,label,suffix,src)
        directories.append(" ++ ".join(names))
        term=li[0]
        for new in li[1:]:term=f"({term}.append {new})"
        covered.append(term)
    src=header(groups,label)
    src+=f"""open Digits Trial.Double

def cache : Cache :=
  ⟨⟨{W},{B},{D}⟩, {directories[0]}, {directories[1]}⟩

theorem verified : input.Verified cache :=
  ⟨by decide +kernel,{covered[0]},{covered[1]}⟩

def rotor : Ratio := ⟨{c},{r},{m}⟩

def sums : Terms := ⟨{','.join(str(int(v)) for v in fees)}⟩

theorem arithmetic : result rotor (input.sample cache {E}) = sums := by decide +kernel
"""
    save(out,label,"Sum",src)

    from fractions import Fraction as Q
    v=1-Q(E-1,E)**12
    terms=[]
    for index,value in enumerate(fees):
        correction=v/(2 if index%2==0 else 4)
        times=Q(int(value),32*den)
        if index<2:
            terms.append(int((times-correction)*10**9//1))
        else:
            terms.append(-int((-times-correction)*10**9//1))
    print('tested coefficients / 10^9',*terms,flush=True)
    zs=','.join(map(str,terms))
    src=header(["J1J2.Stream"+label+"Sum","J1J2.SeamQuote"],label)
    src+=f"""open XY Digits Trial.Double

noncomputable section

def price : Terms := ⟨{zs}⟩

theorem circle : Trial.Double.Circle rotor := by unfold Trial.Double.Circle; decide +kernel

theorem accuracy : Quote price sums (common rotor (input.measure {E})) {E} := by
  norm_num [Quote,price,sums,common,rotor,Digits.measure,input,shrink]

theorem lower {{K g : ℝ}} {{ω : State}}
    (hw : Minimizer (1/2) K g ω) (hk : 0 ≤ K) (hg : 0 ≤ g) :
    cost price K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) :=
  estimate good meets verified circle arithmetic accuracy hw hk hg

end
"""
    save(out,label,"Bound",src)



def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('json',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument("--skip-base",action="store_true")
    a=parser.parse_args()
    label=a.json.stem
    assert label.isalnum() and label.isascii()
    n,S,z,p,angle=read_tensor(a.json)
    a.out.mkdir(exist_ok=True,parents=True)
    if not a.skip_base: generate_base(a.out,label,n,S,z,p,angle)
    generate_parts(a.out,label,n,S,z,p,angle)

if __name__=='__main__':
    main()
