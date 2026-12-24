#!/usr/bin/env python3
"""Generate four shared Fourier filters and independent skew packets for mosaic endpoints."""
from pathlib import Path
import json,sys
import stencil
from stencil import pair,packed,pre
from mosaic import S,row_at

FAMILIES={
    'AtlasPlain':('PlainTip','PlainRoot','GlenTip','GlenRoot','OutTip','OutRoot'),
    'AtlasHill':('HillTip','SeaBase'),
    'AtlasSlope':('SeaCrest','SlopeRoot'),
    'AtlasRidge':('Ridge','RidgeRoot')
}


def literal(a):
    return '⟨'+','.join(map(str,a))+'⟩'


def load(name):
    return json.loads((Path(__file__).parent/'mosaic-seeds'/(name+'.json')).read_text())


def build(path,label):
    seeds=[load(key) for key in FAMILIES[label]]
    data=seeds[0].copy()
    for src in seeds:
        assert all(src[k]==data[k] for k in ('width','scale','a','b','z','h','trace'))
    n=data['width']
    w=n-1
    r=len(data['a'])
    assert data['scale']==S
    data['e']=[[0]*(n*n) for _ in range(r)]
    width,t,mass,fees=stencil.emit(path,label,64,data)
    end=f"end FrustratedXXZ.Stencil.{label}\n"
    h=data['h']
    rank=len(h)
    assert rank==12 and all(len(row)==n*n for row in h)
    g=2**max(abs(a) for row in h for a in row).bit_length()
    bits=(2*rank*n**4*g*g).bit_length()
    extra=pre(label,['StencilCharge'])
    extra+=packed('h',sum(h,[]),n)+f"""def h : Stacks := fun j k => hAt (Nat.add (Nat.mul j {n*n}) k)
theorem h_small : bounded {w} {rank} {g} h := by decide +kernel
"""
    (path/(label+'Tails.lean')).write_text(extra+end)
    hh=pair(h,h,w)
    extra=pre(label,[label+'Tails'])+packed('hh',hh,n+w)+f"""
abbrev hh : Samples := hhAt

theorem hh_safe : guard {w} {rank} {bits} {g} hh := by decide +kernel
theorem hh_code : matchAt {w} {rank} {bits} h h hh := by decide +kernel
theorem hh_ok : Matches {w} {rank} {bits} {g} h h hh :=
  ⟨h_small,h_small,hh_safe,hh_code⟩
"""
    (path/(label+'HH.lean')).write_text(extra+end)
    body=pre(label,['StencilBound','MosaicSpace']+[label+key for key in ('AA','BB','BZ','ZZ','AB','EE')])
    body+=f"""
open TorusFee

def basis : Frame := ⟨{w},{r},{width},{t},{S},a,b,e,z,aa,bb,bz,zz,ab,ee⟩

def fee : Fee := {literal(fees)}

def target : Trace := {literal(data['trace'])}

"""
    validation=pre(label,[label+'Basis']+[label+'Bill'+key for key in 'XYZPBH'])+f"""
open TorusFee H64

theorem valid : basis.Checked bank fee := by
  refine ⟨by decide,?_,by decide,aa_ok,bb_ok,bz_ok,zz_ok,ab_ok,ee_ok,?_,?_,?_,?_,?_,?_⟩
  · change 0 ≤ total {w} ab
    rw [mass_eq]
    decide
"""
    for key in 'XYZPBH':
        validation+=f'  · simp only [basis,fee,bill{key}]\n    decide +kernel\n'
    (path/(label+'Valid.lean')).write_text(validation+end)
    addr=','.join(str(row_at(n,i)) for i in range(13))
    mid=(n-5)//2
    body+=f"""
def number : Diamond.Node → Fin (Count {w}) := ![{addr}]

def patch : Mosaic.Grid {w} :=
  ⟨⟨number,by unfold Function.Injective; decide +kernel⟩,({mid},{mid}),by decide +kernel⟩
"""
    (path/(label+'Basis.lean')).write_text(body+end)
    cover=pre(label,[label+'Basis',label+'HH'])+f"""
theorem fits : (basis.remove hh).Covers target := by decide +kernel
"""
    (path/(label+'Cover.lean')).write_text(cover+end)
    print('family',label,'mass',mass,'fee',fees,'trace',data['trace'],flush=True)


if __name__=='__main__':
    path=Path(sys.argv[1])
    path.mkdir()
    for label in sys.argv[2:] or FAMILIES:
        build(path,label)
