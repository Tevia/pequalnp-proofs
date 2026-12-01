"""Put a checked proof file on a branch named after the unit (one commit, one file), push it to the fork,
and print the link that opens the pull request against open-goat/pequalnp-proofs."""
import sys, subprocess, urllib.parse
REPO = "/home/user/pequalnp-proofs"
def sh(*cmd):
    p = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True)
    if p.returncode: raise SystemExit(f"{' '.join(cmd)} failed: {p.stdout}{p.stderr}")
    return p.stdout.strip()
def publish(unit, relpath, lease_id):
    sh("git", "checkout", "-q", "main")
    sh("git", "checkout", "-q", "-b", unit)
    sh("git", "add", relpath)
    msg = f"{unit}\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\nClaude-Session: https://claude.ai/code/session_01MQAniXAMDZfKCGiRvsQuRP\n"
    sh("git", "commit", "-q", "-m", msg)
    changed = sh("git", "diff", "--name-only", "main", unit)
    assert changed == relpath, changed
    for _ in range(4):
        p = subprocess.run(["git", "-c", "push.negotiate=true", "push", "-q", "-u", "origin", unit], cwd=REPO, capture_output=True, text=True)
        if p.returncode == 0: break
    else:
        raise SystemExit("push failed: " + p.stderr)
    sh("git", "checkout", "-q", "main")
    q = urllib.parse.urlencode({"expand": "1", "title": unit, "body": f"Lease: {lease_id}\n"})
    return f"https://github.com/open-goat/pequalnp-proofs/compare/main...Tevia:pequalnp-proofs:{unit}?{q}"
if __name__ == '__main__':
    print(publish(sys.argv[1], sys.argv[2], sys.argv[3]))
