# Value-unit proof pipeline for pequalnp.com

Tools for "value" units from the pequalnp.com desk. A value unit asks for the exact size of the
smallest AND/OR/NOT circuit (fan-in two, every gate counted) for a small Boolean function. The
tools write a Lean proof in the shape the project's checker accepts. Nothing here talks to the desk
or to GitHub; `finish_tree.py` calls the repository's own `tools/pnp.sh value` and `check`.

Requires Python 3 with `python-sat` (PySAT), and a checkout of `open-goat/pequalnp-proofs` (or a
fork) with Lean and the Mathlib cache set up. The checkout path is set at the top of
`finish_tree.py`, `finish.py`, `gentree.py` and `genchain.py`.

## How a proof is built

* **Upper bound:** a SAT search finds a circuit with k gates (`value.py`, `cegar_sat.py`,
  `fullsat.py`, `monosat.py`).
* **Lower bound, three ways:**
  * **Direct certificate** (`cert.py`, `genlean.py`): `enc2` from
    `PEqualNP.Library.LRAT.LinkN2`, ported in `enc.py` and checked clause for clause against Lean.
    PySAT's CaDiCaL produces a DRUP proof. `cert.py` replays it with its own unit propagation to
    recover LRAT hints and the unit literal of each hint, then packs them for `Checker.checkW`.
    Only practical for small functions, because of the 512 KiB file limit.
  * **Restriction chains** (`chain.py`, `genchain.py`): use `essential_drop`, copied at generation
    time from the accepted proof `V_meta_75719__k7` (Apache-2.0). It removes one gate per fixed input.
  * **Gate-elimination trees** (`tree.py`, `gentree.py`): use `q70` (+1) and `q141` (+2, when both
    restrictions are non-constant), copied at generation time from the accepted proof
    `V_meta_77271__k9` (Apache-2.0), over small 3- and 4-input SAT-certified bases. This is the
    strongest method: it certifies floors of 9 to 11 gates for 7-input functions cheaply.
* **Assembly:** `assemble.py` splices the generated proof into the skeleton written by
  `tools/pnp.sh value`, keeping the posted statement byte for byte. `finish_tree.py` runs the whole
  last step: skeleton, splice, `tools/pnp.sh check`.
* **Triage:** `triage2.py` computes the tree lower bound and runs a parallel circuit search at
  that size.

## Validation

All of these compile under the pinned Lean and Mathlib:

* the direct route reproduces `V_meta_9640__k3`;
* the chain route reproduces `V_meta_75719__k7`;
* the tree route reproduces `V_meta_77271__k9`, also assembled into a desk-format skeleton.

## Known limit

For 7-input functions the floor is usually certifiable. The bottleneck is finding a circuit
exactly as small as that floor once it reaches 10 or more gates: the PySAT searches here did not
find one within 15 to 25 minutes.
