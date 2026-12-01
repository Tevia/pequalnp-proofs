"""Decode the bigNat_i definitions (nested Nat.lor / Nat.shiftLeft over numerals) of a Lean file."""
import re, sys
TOK = re.compile(r'\(|\)|Nat\.lor|Nat\.shiftLeft|0x[0-9a-fA-F]+|\d+')
def parse_expr(s):
    toks = TOK.findall(s); pos = [0]
    def atom():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            v = expr(); assert toks[pos[0]] == ')'; pos[0] += 1; return v
        if t.startswith('0x'): return int(t, 16)
        if t.isdigit(): return int(t)
        raise ValueError(t)
    def expr():
        t = toks[pos[0]]
        if t == 'Nat.lor': pos[0] += 1; a = atom(); b = atom(); return a | b
        if t == 'Nat.shiftLeft': pos[0] += 1; a = atom(); b = atom(); return a << b
        return atom()
    v = expr(); assert pos[0] == len(toks), (pos[0], len(toks)); return v
def bignats(path):
    out = {}
    for line in open(path):
        m = re.match(r'def bigNat_(\d+) : Nat := (.*)$', line.rstrip())
        if m: out[int(m.group(1))] = parse_expr(m.group(2))
    return out
if __name__ == '__main__':
    B = bignats(sys.argv[1])
    for i in sorted(B): print(i, "bits", B[i].bit_length(), "popcount", bin(B[i]).count('1'))
