"""Splice a generated proof into the desk's skeleton, keeping the posted statement byte for byte."""
import re, sys
def assemble(skeleton_text, generated_text, module):
    head, sep, stmt = skeleton_text.partition(f"theorem {module} :")
    assert sep, "skeleton has no main theorem"
    assert stmt.rstrip().endswith("sorry"), "skeleton proof is not sorry"
    stmt_body = stmt.rstrip()[: -len("sorry")].rstrip()
    assert stmt_body.endswith(":= by"), stmt_body[-40:]
    stmt_body = stmt_body[: -len(":= by")].rstrip()
    # helper block = everything of the generated file between its imports and its final theorem
    gen_imports = [l for l in generated_text.splitlines() if l.startswith("import ")]
    sk_imports = [l for l in head.splitlines() if l.startswith("import ")]
    missing = [i for i in gen_imports if i not in sk_imports]
    assert not missing, f"generated proof needs imports the skeleton lacks: {missing}"
    block = generated_text.split(f"\ntheorem {module} :")[0]
    block = "\n".join(l for l in block.splitlines() if not l.startswith("import ")).strip()
    return (head.rstrip() + "\n\n" + block + "\n\n" + f"theorem {module} :" + stmt_body +
            f" :=\n  ⟨{module}.upper, {module}.lower⟩\n")
