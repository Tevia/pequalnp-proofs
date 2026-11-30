"""Write the final value-unit file into the desk skeleton: chain floor + circuit, statement kept verbatim."""
import sys, json
import enc, cert, chain, genchain, assemble, value

def finish(unit, n, T, k, gates, out, repo="/home/user/pequalnp-proofs", log=print):
    num = unit.split('-')[-1]
    module = f"PEqualNP.Outside.V_meta_{num}__k{k}"
    path = f"{repo}/lean/PEqualNP/Outside/V_meta_{num}__k{k}.lean"
    assert all(value.evaluate(n, gates, out, x) == ((T >> x) & 1) for x in range(2 ** n))
    assert len(gates) == k
    found = chain.find(T, n, k, depths=(3, 2), log=log)
    if found is None: raise SystemExit("no chain for this floor")
    d, steps, g, F, proof = found
    fk, toks = cert.build(F, proof, log=log)
    assert cert.check_tokens(F, fk, toks)
    W = max(max(toks), max(fk)).bit_length()
    words, fkw = cert.pack(toks, W), cert.pack(fk, W)
    gen = genchain.gen(module, n, T, k, gates, out, steps, g, k - d - 1, list(range(2 ** (n - d))), fkw, W, words)
    skel = open(path).read()
    text = assemble.assemble(skel, gen, module)
    assert '"' not in text
    open(path, 'w').write(text)
    log(f"wrote {path}: {len(text)} bytes, chain depth {d}, certificate tokens {len(toks)}")
    return path

if __name__ == '__main__':
    unit, n, T, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    circ = json.loads(sys.argv[5])
    finish(unit, n, T, k, [(o, ins) for o, ins in circ['gates']], circ['out'])
