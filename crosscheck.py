import sys, ast, enc
out = open(sys.argv[1]).read().strip().splitlines()
cases = [(4, 2, 60096, list(range(16))), (5, 3, 2863311530, [0, 3, 7, 12, 31, 18]), (3, 0, None, list(range(8)))]
for line, (n, s, T, rows) in zip(out, cases):
    lean = ast.literal_eval(line)
    g = enc.rowfun_from_table(T) if T is not None else (lambda r: r & 1 == 1)
    py = enc.enc2(n, s, g, rows)
    print(f"n={n} s={s}: lean {len(lean)} clauses, python {len(py)}; identical: {lean == py}")
    if lean != py:
        for i, (a, b) in enumerate(zip(lean, py)):
            if a != b: print("  first difference at", i, a, b); break
