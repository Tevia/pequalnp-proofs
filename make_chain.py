"""Value-unit artifact via restriction chain: exact k by SAT (upper), floor by chain + small SAT."""
import sys
import enc, cert, value, chain, genchain

def make(module, n, T, k_lo, k_hi, out_path, k_known=None, circ=None, log=print):
    if k_known is None:
        res = value.run(n, T, k_lo, k_hi, log=log)
        if res is None: raise SystemExit("no circuit in range")
        k, gates, out, _ = res
    else:
        k = k_known; gates, out = circ
    found = chain.find(n=n, T=T, L=k, depths=(3, 2, 1), log=log)
    if found is None: raise SystemExit("no restriction chain found")
    d, steps, g, F, proof = found
    fk, toks = cert.build(F, proof, log=log)
    assert cert.check_tokens(F, fk, toks)
    W = max(max(toks), max(fk)).bit_length()
    words, fkw = cert.pack(toks, W), cert.pack(fk, W)
    m = n - d
    src = genchain.gen(module, n, T, k, gates, out, steps, g, k - d - 1, list(range(2 ** m)), fkw, W, words)
    open(out_path, 'w').write(src)
    log(f"k={k}, chain depth {d}, base {m} inputs, tokens {len(toks)}, file {len(src)} bytes -> {out_path}")
    return k, src

if __name__ == '__main__':
    make(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6])
