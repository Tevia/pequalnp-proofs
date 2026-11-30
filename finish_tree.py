"""Turn (unit, n, T, k, circuit) into the checked file: desk skeleton + tree proof, statement verbatim."""
import sys, json, subprocess, os
import tree, gentree, assemble, value
REPO = "/home/user/pequalnp-proofs"

def run(cmd):
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"], PNP_MODEL="claude-opus-5-5")
    p = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)
    return p.returncode, (p.stdout + p.stderr)

def finish(unit, n, T, k, gates, out):
    assert len(gates) == k and all(value.evaluate(n, gates, out, x) == ((T >> x) & 1) for x in range(2 ** n))
    d = tree.derive(n, T, k)
    assert d is not None, "tree cannot certify this floor"
    num = unit.split('-')[-1]; module = f"PEqualNP.Outside.V_meta_{num}__k{k}"
    path = f"{REPO}/lean/PEqualNP/Outside/V_meta_{num}__k{k}.lean"
    rc, msg = run(["tools/pnp.sh", "value", unit, str(k)])
    print("value:", rc, msg.strip()[-300:])
    assert os.path.exists(path), "skeleton not written"
    src, nn, nc, tok = gentree.gen(module, n, T, k, gates, out, d)
    skel = open(path).read()
    if skel.startswith("import Mathlib\n"):          # accepted value proofs import only the unit's imports
        skel = skel[len("import Mathlib\n"):]
    text = assemble.assemble(skel, src, module)
    assert '"' not in text and len(text.encode()) < 512 * 1024
    open(path, "w").write(text)
    print(f"wrote {path}: {len(text)} bytes, {nn} nodes, {nc} certificates ({tok} tokens)")
    rc, msg = run(["tools/pnp.sh", "check", unit])
    print("check:", rc, msg.strip()[-1500:])
    return rc == 0

if __name__ == '__main__':
    unit, n, T = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    c = json.loads(sys.argv[4])
    ok = finish(unit, n, T, c["k"], [tuple(g) for g in c["gates"]], c["out"])
    print("RESULT", "CHECKED" if ok else "FAILED")
