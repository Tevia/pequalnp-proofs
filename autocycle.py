"""Unattended cycle over value units: take one, keep its lease alive, triage time-boxed, prove and check
if the floor and a circuit meet, publish the branch and stop; otherwise release honestly and continue.
Stops after `max_units` units, `max_hours` hours, or the first checked proof."""
import sys, os, re, json, time, subprocess, threading, glob
import triage_promise, finish_promise, finish_kern, publish, onenot
REPO = finish_promise.REPO
SP = "/tmp/claude-0/-home-user-pequalnp-proofs/292e9f33-ebc4-5521-b55f-a750c1526ba9/scratchpad"
OUT = os.path.join(SP, "autocycle.log")

def log(s):
    with open(OUT, "a") as f: f.write(time.strftime("%H:%M:%S ", time.gmtime()) + s + "\n")

def take(another=False):
    rc, out = finish_promise.run(["tools/pnp.sh", "next", "--kind", "value"] + (["--another"] if another else []))
    mt = re.search(r"^UNIT\s+(L-[a-z]+-\d+) - (.*)$", out, re.M)
    lease = re.search(r"^LEASE\s+([0-9a-f-]{36})", out, re.M)
    return (mt.group(1), mt.group(2), lease.group(1)) if mt and lease else (None, out.strip().splitlines()[-1] if out.strip() else "", None)

def cleanup_outside():
    for f in glob.glob(f"{REPO}/lean/PEqualNP/Outside/V_meta_*.lean"):
        if subprocess.run(["git", "ls-files", "--error-unmatch", f], cwd=REPO, capture_output=True).returncode != 0:
            os.remove(f)

def attempt(unit, title):
    gap = json.load(open(f"{REPO}/.pnp/{unit}.json"))["gap"]
    tpl = gap["template"]
    if "Represents" in tpl:
        if "Monotone2" in tpl: return "SKIP restricted form (AND/OR-only)"
        if "notCount" in tpl and "notCount C ≤ 1" not in tpl: return "SKIP restricted form (other NOT cap)"
        try:
            return onenot.main(unit, log=lambda s: log("    " + s))
        except SystemExit as e:
            return f"SKIP {e}"
    mt = re.search(r"HasCircuitSize (\d+) \(fun x : Fin \d+ → Bool => \((\d+) : ℕ\)", tpl)
    if not mt: return "SKIP unknown form"
    n, T = int(mt.group(1)), int(mt.group(2))
    if n > 7: return "SKIP more than 7 inputs"
    try:
        k, gates, out, sel = finish_kern.exact_value(T, k_from=max(1, n), k_to=15, log=lambda s: log("    " + s), n=n)
    except SystemExit as e:
        return f"SKIP {e}"
    ok, path = finish_kern.finish(unit, T, k, gates, out, sel, log=lambda s: log("    " + s), n=n)
    return f"CHECKED {k} {path}" if ok else f"FAILED {k} {path}"

def main(max_units=10, max_hours=3.0):
    t_end = time.time() + max_hours * 3600
    published = []
    for i in range(max_units):
        if time.time() > t_end: log("time limit reached"); break
        unit, title, lease = take(another=bool(published))
        if not unit:
            log(f"no unit: {title[:120]}; waiting 5 min"); time.sleep(300); continue
        log(f"took {unit}: {title[:110]}")
        beat = subprocess.Popen([os.path.join(SP, "beat.sh"), unit], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            res = attempt(unit, title)
        except Exception as e:
            res = f"SKIP error {type(e).__name__}: {str(e)[:200]}"
        log(f"  {unit}: {res}")
        if res.startswith("CHECKED"):
            path = res.split()[-1]; rel = os.path.relpath(path, REPO)
            link = publish.publish(unit, rel, lease)
            log(f"  PUBLISHED {unit}: {link}")
            print("PUBLISHED", unit, link, flush=True)
            published.append(unit)
            if len(published) >= 2:
                log("holding 2 checked proofs (the desk's capacity); stopping until their pull requests are opened")
                break
            continue  # keep beating it; the user opens the pull request, then release as submitted
        open(os.path.join(SP, f"stop-beat-{unit}"), "w").close()
        reason = "other" if res.startswith("SKIP restricted") or res.startswith("SKIP unknown") or res.startswith("SKIP more") else "out_of_time"
        finish_promise.run(["tools/pnp.sh", "release", unit, reason])
        cleanup_outside()
        log(f"  released {unit} ({reason})")
        if reason == "other":
            time.sleep(180)   # be gentle: no rapid take-and-release when the desk serves forms we cannot prove
    print("DONE", "published: " + (", ".join(published) if published else "none"), flush=True)

if __name__ == '__main__':
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main, kwargs=dict(max_units=int(sys.argv[1]) if len(sys.argv) > 1 else 10,
                                                   max_hours=float(sys.argv[2]) if len(sys.argv) > 2 else 3.0))
    th.start(); th.join()
