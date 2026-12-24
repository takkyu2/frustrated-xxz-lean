#!/usr/bin/env python3
"""Shorten high zero tails in biased triangular Gram factors.

This changes only the literal encoding while running the same full integer
checks in Lean; the largest mosaic block may also use the proved sparse table.
"""
from pathlib import Path
import re

def sparse(s):
    if 'Mosaic.Block.line' not in s:
        return s
    assert 'namespace FrustratedXXZ.StoneRidge\n' in s
    assert 'Mosaic.Block.check f6_0' in s
    return (s.replace("J1J2.StoneRidgeBase","J1J2.StoneRidgeGate")
             .replace("Mosaic.Block.line","Mosaic.Quick.line")
             .replace(" mat grid "," screened grid ")
             .replace("Mosaic.Block.check f6_0",
                "Mosaic.Quick.check (p:=screened) (a:=grid) (q:=6) f6_0 (by rfl)")
             .replace("    sound acts","    screen acts"))

def compact(src):
    s=sparse(src.decode())
    prefix,rows=s.split(" : ℕ) : ℕ :=\n  ",1)
    body,rest=rows.split("\ndef f",1)
    fmt=re.match(r"(\d+_\d+) : Fold.Factor := ⟨⟨(\d+),(\d+),(\d+),",rest)
    assert fmt and "\ndef row"+fmt[1]+" (" in prefix
    w,r=int(fmt[2]),int(fmt[4])
    mask=(1<<(w-1))*((1<<(w*r))-1)//((1<<w)-1)
    def shrink(m):
        a=int(m[0],16)
        assert a.bit_length()<=r*w
        return hex(a^mask)
    rows,n=re.subn(r"0x[0-9a-f]+",shrink,body)
    assert n>0 and r<=n
    # Recover every original numeral, including the bias on unused lanes.
    assert re.sub(r"0x[0-9a-f]+",shrink,rows)==body
    rev="Nat.xor "+hex(mask)+" "+rows
    if len(rev)>=len(body):
        return s.encode()
    return (prefix+" : ℕ) : ℕ :=\n  "+rev+"\ndef f"+rest).encode()

block=re.compile(r"(?:Stone|Oval|Panel)[A-Za-z0-9]+Block\d+_\d+\.lean")

def compress(file,src):
    if block.fullmatch(file.name):
        return compact(src)
    return src

if __name__=="__main__":
    import sys,hashlib
    out=Path(sys.argv[1])
    out.mkdir()
    for arg in sys.argv[2:]:
        file=Path(arg)
        buf=file.read_bytes()
        short=compress(file,buf)
        with (out/file.name).open("xb") as f:f.write(short)
        print(file.name,len(buf),len(short),hashlib.sha256(short).hexdigest())
