"""End to end for a 7-input monotone value unit with the mirror method:
exact value (refuted k-1 selection + real k-gate circuit), desk skeleton, generated proof with the
skeleton's statement kept verbatim, then tools/pnp.sh check."""
import sys, os, json, subprocess, threading, time
import kerncegar, selection, genkern
REPO = "/home/user/pequalnp-proofs"
TEMPLATE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "V_meta_102313__k11.lean")

def run(cmd, timeout=None):
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"], PNP_MODEL="claude-opus-5-5")
    p = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr

def exact_value(T, k_from=9, k_to=15, log=print, n=7):
    floor_sel = None
    for K in range(k_from, k_to + 1):
        res, info = kerncegar.loop(T, K, n=n, node_limit=20_000_000, log=lambda m: log(f"  [K={K}] {m}"))
        if res == 'refuted':
            floor_sel = info; continue
        if res == 'circuit':
            if floor_sel is None or K == k_from:
                raise SystemExit(f"circuit at K={K} but no refuted selection at K-1; start lower")
            return K, info[0], info[1], floor_sel
        raise SystemExit(f"inconclusive at K={K}: {res}")
    raise SystemExit("no circuit up to k_to")

def finish(unit, T, k, gates, out, floor_sel, log=print, n=7):
    num = unit.split('-')[-1]; mod = f"V_meta_{num}__k{k}"
    path = f"{REPO}/lean/PEqualNP/Outside/{mod}.lean"
    rc, msg = run(["tools/pnp.sh", "value", unit, str(k)]); log("value: " + msg.strip()[-200:])
    skel = open(path).read()
    head, sep, rest = skel.partition(f"theorem PEqualNP.Outside.{mod} :")
    assert sep and rest.rstrip().endswith("sorry")
    stmt = rest.rstrip()[:-len("sorry")].rstrip()
    assert stmt.endswith(":= by"); stmt = stmt[:-len(":= by")].rstrip()
    enc = selection.encode(floor_sel, T)
    src = genkern.generate(open(TEMPLATE).read(), mod, T, k, enc, gates, out, n=n)
    body, sep2, _ = src.partition(f"theorem PEqualNP.Outside.{mod} :")
    assert sep2
    final = (body + f"theorem PEqualNP.Outside.{mod} :" + stmt + " := by\n"
             f"  rw [← PEqualNP.Outside.{mod}.target_eq]\n  exact PEqualNP.Outside.{mod}.valueV\n")
    assert '"' not in final and len(final.encode()) < 512 * 1024
    open(path, "w").write(final)
    log(f"wrote {path}: {len(final)} bytes; checking (several minutes)...")
    t0 = time.time(); rc, msg = run(["tools/pnp.sh", "check", unit], timeout=3000)
    log(f"check exit {rc} after {time.time()-t0:.0f}s: " + msg.strip()[-600:])
    return rc == 0, path

if __name__ == '__main__':
    unit, T = sys.argv[1], int(sys.argv[2])
    def go():
        k, gates, out, sel = exact_value(T)
        print(f"VALUE {unit}: k={k}; circuit {json.dumps(gates)} out {out}", flush=True)
        ok, path = finish(unit, T, k, gates, out, sel, log=lambda m: print(m, flush=True))
        print("RESULT", "CHECKED" if ok else "FAILED", path, flush=True)
    threading.stack_size(1 << 29); th = threading.Thread(target=go); th.start(); th.join()
