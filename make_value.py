"""Full value-unit artifact: run synthesis, build certificate at k-1, write Lean file."""
import sys, time
import enc, cert, genlean, value

def make(module, n, T, lo, hi, out_path, rows=None, log=print):
    res = value.run(n, T, lo, hi, rows=rows, log=log)
    if res is None: raise SystemExit("no circuit within the range")
    k, gates, out, last_unsat = res
    if last_unsat is None or last_unsat[0] != k - 1:
        raise SystemExit(f"lower search must start at most at k-1; k={k}, lo={lo}")
    s, F, proof = last_unsat
    fk, toks = cert.build(F, proof, log=log)
    assert cert.check_tokens(F, fk, toks), "python checker rejected the certificate"
    W = max(max(toks), max(fk)).bit_length()
    words = cert.pack(toks, W); fkw = cert.pack(fk, W)
    assert cert.unpack(words, W) == toks and cert.unpack(fkw, W) == fk
    rows = rows if rows is not None else list(range(2 ** n))
    src = genlean.gen(module, n, T, k, gates, out, rows, s, fkw, W, words)
    open(out_path, 'w').write(src)
    log(f"value k={k}; tokens {len(toks)}, W={W}, words {len(words)}; file {len(src)} bytes -> {out_path}")
    return k

if __name__ == '__main__':
    module, n, T, lo, hi, out_path = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    make(module, n, T, lo, hi, out_path)
