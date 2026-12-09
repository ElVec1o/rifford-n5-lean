#!/usr/bin/env python3
"""Shard plan of the N_5 = 2 clean rebuild.

  plan.py matrix MODE            print the job matrices (JSON, one `key=value` line each) for MODE = pilot | full
  plan.py list OUTDIR KIND [MODE] write OUTDIR/KIND.txt: the modules of one shard in dependency order
  plan.py archives KIND          print the statement archives (src-archives/) that the shard needs
  plan.py expected MODE          print every module that must have a ledger line in MODE
  plan.py check [MODE]           partition and layering self-check; needs ALL sources extracted (reads import lines)

KIND: base | whole-<x> | k-<S> | d-<S>-<i> | asm-<S> | final | neg.
Layers (an import of a module must lie in its own shard or in a shard it needs):
  base <- whole-*, k-<S> <- d-<S>-<i> <- asm-<S> <- final, neg.
The module universe comes from SOURCES.sha256 and SOURCES_EXTRA.sha256, not from the disk.
"""
import json, os, re, sys

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
LEAN = os.path.join(REPO, "lean")

STMTS = ["L000", "L001", "L010", "L100", "L110", "L111", "L112", "L122"] + \
        ["Slab%d" % i for i in range(11)] + ["WA", "WE"]
WHOLE = {"small1": ["L000", "L001", "L010", "L100", "L110", "L111", "L112", "L122"],
         "small2": ["Slab0", "Slab1", "Slab2", "Slab3", "Slab4", "Slab5", "Slab6", "Slab8"],
         "S9": ["Slab9"], "S7": ["Slab7"], "pilot": ["L100"]}
FULL_WHOLE = ["small1", "small2", "S9", "S7"]
# big statements: groups of 40 data modules (as the assembly modules A_g), shard = range of groups
BIG = {"Slab10": [(0, 5), (5, 10), (10, 14), (14, 18), (18, 22), (22, 26)],
       "WE": [(0, 3), (3, 6), (6, 9)],
       "WA": [(0, 3), (3, 5), (5, 7)]}
NEG = {"pilot": ["L100"], "full": ["L100", "Slab1", "WA"]}
BASE_RIFFORD = ["Rules", "Check", "CheckSound", "Cluster", "Multi", "ZeroSound", "PhaseSound", "Asm", "Data", "Main"]
PFX = "LRSpectrumFull."
CERT = re.compile(r"^LRSpectrumFull\.RiffordN5\.Cert(\w+?)\.(P|K(\d+)|D(\d+)|A(\d+)|All|Corrupt)$")

def universe():
    mods = []
    for name in ("SOURCES.sha256", "SOURCES_EXTRA.sha256"):
        for line in open(os.path.join(REPO, name)):
            p = line.split(None, 1)[1].strip()
            assert p.endswith(".lean"), p
            mods.append(p[:-5].replace("/", "."))
    assert len(mods) == len(set(mods))
    return mods

def parse(m):
    c = CERT.match(m)
    if not c:
        return None
    return dict(stmt=c[1], kind=c[2], k=c[3], d=c[4], a=c[5])

def members(kind, mods=None):
    mods = mods or universe()
    out = []
    if kind == "base":
        out = [PFX + "CoveringAtInfinity", PFX + "CoveringEffective"] + [PFX + "RiffordN5." + b for b in BASE_RIFFORD]
    elif kind == "final":
        out = [PFX + "RiffordN5.Final"]
    elif kind == "neg" or kind.startswith("neg-"):
        mode = kind[4:] or "full"
        out = [PFX + "RiffordN5.Cert%s.Corrupt" % s for s in NEG[mode]]
    elif kind.startswith("whole-"):
        ss = WHOLE[kind[6:]]
        out = [m for m in mods if (p := parse(m)) and p["stmt"] in ss and p["kind"] != "Corrupt"]
    elif kind.startswith("k-"):
        s = kind[2:]
        out = [m for m in mods if (p := parse(m)) and p["stmt"] == s and (p["kind"] == "P" or p["k"] is not None)]
    elif kind.startswith("d-"):
        s, i = kind[2:].rsplit("-", 1)
        lo, hi = BIG[s][int(i)]
        out = [m for m in mods if (p := parse(m)) and p["stmt"] == s and p["d"] is not None and lo <= int(p["d"]) // 40 < hi]
    elif kind.startswith("asm-"):
        s = kind[4:]
        out = [m for m in mods if (p := parse(m)) and p["stmt"] == s and (p["a"] is not None or p["kind"] == "All")]
    else:
        raise SystemExit("unknown kind " + kind)
    missing = [m for m in out if m not in mods]
    assert not missing, missing[:5]
    return out

def shards(mode):
    """shard name -> list of shard names it needs (transitively listed explicitly)"""
    sh = {"base": []}
    wholes = ["whole-pilot"] if mode == "pilot" else ["whole-" + w for w in FULL_WHOLE]
    for w in wholes:
        sh[w] = ["base"]
    if mode == "full":
        for s, rs in BIG.items():
            sh["k-" + s] = ["base"]
            ds = ["d-%s-%d" % (s, i) for i in range(len(rs))]
            for d in ds:
                sh[d] = ["base", "k-" + s]
            sh["asm-" + s] = ["base", "k-" + s] + ds
        sh["final"] = list(sh)
    sh["neg"] = [k for k in sh if k != "final"]
    return sh

def matrix(mode):
    if mode == "pilot":
        return {"whole": ["pilot"], "k": [], "data": [], "asm": []}
    return {"whole": FULL_WHOLE, "k": list(BIG),
            "data": [{"id": "%s-%d" % (s, i), "stmt": s} for s, rs in BIG.items() for i in range(len(rs))],
            "asm": list(BIG)}

def expected(mode):
    out = []
    for k in shards(mode):
        out += members(k if k != "neg" else "neg-" + mode)
    return out

def imports(m):
    out = []
    with open(os.path.join(LEAN, m.replace(".", "/") + ".lean")) as f:
        for i, line in enumerate(f):         # imports precede all declarations; look at the head of the file only
            if i > 300:
                break
            if line.startswith("import "):
                out.append(line.split()[1])
    return out

def toposort(mods):
    inset, done, order = set(mods), set(), []
    def visit(m):
        if m in done:
            return
        done.add(m)
        for d in imports(m):
            if d in inset:
                visit(d)
        order.append(m)
    for m in mods:
        visit(m)
    return order

def check(mode):
    mods = universe()
    sh = shards(mode)
    owner = {}
    for k in sh:
        for m in members(k if k != "neg" else "neg-" + mode, mods):
            assert m not in owner, "in two shards: %s (%s, %s)" % (m, owner[m], k)
            owner[m] = k
    if mode == "full":
        assert set(owner) == set(mods), "shards do not cover the universe: %s" % sorted(set(mods) - set(owner))[:5]
    for m, k in owner.items():
        allowed = {k} | set(sh[k])
        for d in imports(m):
            if d.startswith("Mathlib") or d in ("Init", "Std", "Lean"):
                continue
            assert d in owner, "%s imports %s which is in no shard of mode %s" % (m, d, mode)
            assert owner[d] in allowed, "%s (%s) imports %s from shard %s which it does not need" % (m, k, d, owner[d])
    for k in sh:
        L = toposort(members(k if k != "neg" else "neg-" + mode, mods))
        assert len(L) == len(set(L))
    print("plan check (%s): %d modules in %d shards, layering holds" % (mode, len(owner), len(sh)))

def archives(kind):
    if kind in ("base", "final", "neg"):
        return []
    if kind.startswith("whole-"):
        return ["Cert" + s for s in WHOLE[kind[6:]]]
    if kind.startswith(("k-", "asm-")):
        return ["Cert" + kind.split("-", 1)[1]]
    if kind.startswith("d-"):
        return ["Cert" + kind[2:].rsplit("-", 1)[0]]
    raise SystemExit("unknown kind " + kind)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "matrix":
        for k, v in matrix(sys.argv[2]).items():
            print("%s=%s" % (k, json.dumps(v)))
    elif cmd == "list":
        outdir, kind = sys.argv[2], sys.argv[3]
        mode = sys.argv[4] if len(sys.argv) > 4 else "full"
        mods = members("neg-" + mode if kind == "neg" else kind)
        os.makedirs(outdir, exist_ok=True)
        with open(os.path.join(outdir, kind + ".txt"), "w") as f:
            f.write("".join(m + "\n" for m in toposort(mods)))
    elif cmd == "archives":
        print("\n".join(archives(sys.argv[2])))
    elif cmd == "expected":
        print("\n".join(expected(sys.argv[2])))
    elif cmd == "check":
        for mode in (sys.argv[2:] or ["pilot", "full"]):
            check(mode)
    else:
        raise SystemExit(__doc__)
