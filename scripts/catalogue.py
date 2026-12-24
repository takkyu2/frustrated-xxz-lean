"""Check the canonical Lean interface and select standalone theorem sets.

The repository's Challenge and Solution are the full versions, including the
matrix and joint limits. Both must be byte-for-byte reproducible from the
small core and named sections before any smaller extraction can be made.
"""
from pathlib import Path
import hashlib
import json
import re

from plane_targets import region
from targets import assemble
from spin_targets import include as spin
from scaling_targets import include as scaling


def base(text):
    first = "/-- Piecewise-linear interpolation through the ten explicit easy-plane knots;"
    begin = "/-- Simultaneous Gaussian"
    end = "/-- Both coupling curves G and U are globally continuous across all slope changes, and U is globally concave. -/"
    if any(text.count(tag) != 1 for tag in (first, begin, end)):
        raise ValueError("Expected the complete interface with the G region")
    head = text[:text.index(first)]
    head = re.sub(r"^public import J1J2\.(?!Endpoints\n|Diamond\n)\w+\n", "", head, flags=re.M)
    return head+text[text.index(begin):text.index(end)]+"end J1J2\n"


def select(core, kind, quantitative=False, matrix=False, size=False, sharp=False):
    spec, sol = core
    if kind == "ribbon":
        from ribbon_targets import include
        return include(spec, False), include(sol, True)
    if kind in ("plane", "complete"):
        spec, sol = region(spec, False), region(sol, True)
    if kind in ("local", "transition", "global", "complete"):
        spec, sol = assemble("global" if kind == "complete" else kind, spec, sol,
                             quantitative=quantitative)
    if matrix or kind == "spin":
        spec, sol = spin(spec, False, kind == "spin"), spin(sol, True, kind == "spin")
    if size:
        spec, sol = scaling(spec, False, kind == "spin"), scaling(sol, True, kind == "spin")
    if sharp:
        from sharp_targets import include
        spec, sol = include(spec, False, kind == "spin"), include(sol, True, kind == "spin")
    return spec, sol


def load(root):
    full = tuple((root/file).read_text() for file in ("Challenge.lean", "Solution.lean"))
    core = tuple(map(base, full))
    if select(core, "complete", True, True, True) != full:
        raise ValueError("Full interface differs from the named theorem sections")
    names = ["J1J2."+n for n in re.findall(r"^theorem\s+(\w+)", full[0], re.M)]
    if len(names) != 51 or len(names) != len(set(names)):
        raise ValueError("Invalid public theorem inventory")
    cfg = json.loads((root/"comparator.json").read_text())
    if names != cfg["theorem_names"]:
        raise ValueError("Stale full comparator configuration")
    return core


if __name__ == "__main__":
    import sys
    core = load(Path(sys.argv[1]))
    for a in sys.argv[2:]:
        flags, name = a.split("=", 1)
        kind, *opts = flags.split("+")
        if not set(opts) <= {"quantitative", "matrix", "scaling", "sharp"}:
            raise ValueError(flags)
        pair = select(core, kind, "quantitative" in opts, "matrix" in opts, "scaling" in opts, "sharp" in opts)
        data = dict(line.strip().split()[::-1] for line in
                    (Path(name)/"inventory.sha256").read_text().splitlines())
        for s, filename in zip(pair, ("Challenge.lean", "Solution.lean")):
            digest = hashlib.sha256((s.rstrip()+"\n").encode()).hexdigest()
            if data[filename] != digest or digest != hashlib.sha256((Path(name)/filename).read_bytes()).hexdigest():
                raise ValueError((name, filename, digest, data[filename]))
            print(flags, name, filename, digest)
