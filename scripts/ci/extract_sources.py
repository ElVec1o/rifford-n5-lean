#!/usr/bin/env python3
"""Extract the statement archives of src-archives/ into lean/ and check every file against SOURCES.sha256.

  extract_sources.py --all [--lean-dir DIR]        extract all 21 archives, verify all 4,387 + 5 files
  extract_sources.py KIND [--lean-dir DIR]         extract the archives the shard KIND needs (see plan.py), verify those
  extract_sources.py --verify-only [--lean-dir DIR] verify what is on disk, extract nothing

The plain files (base modules, Final, CoveringAtInfinity, CoveringEffective, the three Corrupt controls) are part of
the git tree and are always verified. Archive member names are validated before extraction (only .lean files below
LRSpectrumFull/RiffordN5/Cert<S>/ of the archive's own statement). Exit status 1 on any mismatch.
"""
import hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import plan

REPO = plan.REPO

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

def manifest():
    rows = {}
    for name in ("SOURCES.sha256", "SOURCES_EXTRA.sha256"):
        for line in open(os.path.join(REPO, name)):
            h, p = line.split(None, 1)
            rows[p.strip()] = h
    return rows

def pipe(path, tarargs):
    """zstd -dc PATH | tar TARARGS, streamed (the largest statement is more than 1 GB unpacked)"""
    z = subprocess.Popen(["zstd", "-dc", path], stdout=subprocess.PIPE)
    t = subprocess.Popen(["tar"] + tarargs, stdin=z.stdout, stdout=subprocess.PIPE)
    z.stdout.close()
    out = t.communicate()[0].decode()
    if t.returncode != 0 or z.wait() != 0:
        sys.exit("FAIL: could not read " + path)
    return out

def extract(archive, lean):
    path = os.path.join(REPO, "src-archives", archive + ".tar.zst")
    names = [n for n in pipe(path, ["-tf", "-"]).split("\n") if n]
    ok = re.compile(r"^LRSpectrumFull/RiffordN5/%s/[A-Za-z0-9]+\.lean$" % re.escape(archive))
    bad = [n for n in names if not ok.match(n)]
    if bad:
        sys.exit("FAIL: unexpected member names in %s: %s" % (archive, bad[:5]))
    pipe(path, ["-xf", "-", "-C", lean])
    return len(names)

def main():
    a = sys.argv[1:]
    lean = os.path.join(REPO, "lean")
    if "--lean-dir" in a:
        i = a.index("--lean-dir"); lean = os.path.abspath(a[i + 1]); del a[i:i + 2]
    what = a[0] if a else "--all"
    if what == "--verify-only":
        arcs = None
    elif what == "--all":
        arcs = ["Cert" + s for s in plan.STMTS]
    else:
        arcs = plan.archives(what)
    for arc in arcs or []:
        n = extract(arc, lean)
        print("extracted %s: %d files" % (arc, n))
    rows = manifest()
    checked = 0
    for p, h in rows.items():
        m = re.match(r"LRSpectrumFull/RiffordN5/(Cert\w+?)/(?!Corrupt)", p)
        if m and arcs is not None and m[1] not in arcs:      # archive not requested: skip
            continue
        if m and arcs is None and not os.path.exists(os.path.join(lean, p)):
            continue
        f = os.path.join(lean, p)
        if not os.path.isfile(f):
            sys.exit("FAIL: missing " + p)
        if sha(f) != h:
            sys.exit("FAIL: SHA-256 mismatch " + p)
        checked += 1
    # no unexpected files in the statement directories that were extracted
    for arc in arcs or []:
        d = os.path.join(lean, "LRSpectrumFull", "RiffordN5", arc)
        have = {"LRSpectrumFull/RiffordN5/%s/%s" % (arc, x) for x in os.listdir(d)}
        extra = [x for x in have if x not in rows]
        if extra:
            sys.exit("FAIL: files not in the manifest: %s" % sorted(extra)[:5])
    print("OK: %d files match SOURCES.sha256 / SOURCES_EXTRA.sha256" % checked)

main()
