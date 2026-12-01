"""End to end for a promise-table value unit ("one active row and one active column"):
read n, m, M from the unit's template, solve with the mirror, write the desk skeleton, generate the proof
with the skeleton's statement kept verbatim, run tools/pnp.sh check."""
import sys, os, re, json, time, subprocess, threading
import promise_mirror, genpromise, selection
REPO = "/home/user/pequalnp-proofs"
TEMPLATE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "V_meta_102313__k11.lean")

def run(cmd, timeout=None):
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"], PNP_MODEL="claude-opus-5-5")
    p = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr

def parse(template):
    mt = re.search(r"Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+) \((\d+) \* i\.val \+ j\.val\)\)", template)
    rb = re.search(r"NestedCover\.ReadsBack (\d+) C", template)
    n, m, M, mm = map(int, mt.groups()); assert mm == m and int(rb.group(1)) == n + m
    return n, m, M

def finish(unit, log=print):
    gap = json.load(open(f"{REPO}/.pnp/{unit}.json"))["gap"]
    n, m, M = parse(gap["template"])
    k, gates, out, sel, T = promise_mirror.solve(n, m, M, k_from=1, k_to=gap.get("value_max", 16), log=lambda s: log("  " + s))
    log(f"value {k}")
    num = unit.split('-')[-1]; mod = f"V_meta_{num}__k{k}"; path = f"{REPO}/lean/PEqualNP/Outside/{mod}.lean"
    rc, msg = run(["tools/pnp.sh", "value", unit, str(k)]); log("value: " + msg.strip()[-160:])
    skel = open(path).read()
    _, sep, rest = skel.partition(f"theorem PEqualNP.Outside.{mod} :")
    assert sep and rest.rstrip().endswith("sorry")
    stmt = rest.rstrip()[:-len("sorry")].rstrip(); assert stmt.endswith(":= by"); stmt = stmt[:-len(":= by")].rstrip()
    import subbounds
    S0, enc = subbounds.search_for(sel, T, [])
    masks = subbounds.line_masks(enc, n, m)
    S, enc = subbounds.search_for(sel, T, masks)
    l2, l3, costs = subbounds.plan_hierarchy(S, n + m, k - 1, log=lambda s: None)
    assert costs['root_refuted'], 'root not refuted with the sub-bounds'
    big = max(v for kk, v in costs.items() if kk != 'root_refuted')
    log(f'hierarchy: {len(l2)} level-2, {len(l3)} level-3 sub-bounds; largest theorem {big} placements')
    src = genpromise.generate(open(TEMPLATE).read(), mod, n, m, M, k, enc, gates, out, cut_masks=masks, entries={2: l2, 3: l3})
    body, sep2, _ = src.partition(f"theorem PEqualNP.Outside.{mod} :"); assert sep2
    full = f"PEqualNP.Outside.{mod}"
    final = body + f"theorem {full} :" + stmt + f" :=\n  ⟨⟨{full}.witness, {full}.upperP⟩, fun C hC _ hr => {full}.lowerP C hC hr⟩\n"
    assert '"' not in final and len(final.encode()) < 512 * 1024
    open(path, "w").write(final); log(f"wrote {path} ({len(final)} bytes); checking...")
    t0 = time.time(); rc, msg = run(["tools/pnp.sh", "check", unit], timeout=3000)
    log(f"check exit {rc} after {time.time()-t0:.0f}s: " + msg.strip()[-500:])
    return rc == 0, k, path

if __name__ == '__main__':
    def go():
        ok, k, path = finish(sys.argv[1], log=lambda s: print(s, flush=True))
        print("RESULT", "CHECKED" if ok else "FAILED", k, path, flush=True)
    threading.stack_size(1 << 29); th = threading.Thread(target=go); th.start(); th.join()
