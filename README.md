# PC-257 (`PC-000257`): Lean 4 Proof of `primeSquareAnnularCMI`

Machine-checked Lean `v4.35.0` proof of the registered Physics Commons V1 Lean theorem **`primeSquareAnnularCMI`** for **PC-257** (*When does topological entanglement entropy diagnose intrinsic topological order?*).

## Result

For every prime $p$, integers $1 \le r \le L$ and $q \ge 1$, and every `code : LocalCSS (p ^ 2) L q r` with check groups $X = \text{code.xChecks}$ and $Z = \text{code.zChecks}$ on the open square lattice `Site L q = Fin (6 * L) × Fin (6 * L) × Fin q`:

1. **Exact finite CMI transfer identity:**
   $$\mathcal I(S) = \mathcal I(S_1) + \mathcal I(S_2) + \mathcal I(D_X + D_Z).$$
2. **Additivity under independent lift obstructions:**
   $$\text{independentLiftObstructions } X \;\longrightarrow\; \text{independentLiftObstructions } Z \;\longrightarrow\; \mathcal I(S) = \mathcal I(S_1) + \mathcal I(S_2).$$

## Official verifier verdict

Run via the unmodified `PC-000257` verifier (`verifier/check.py`, invoking `lake comparator` inside `bwrap` with `leanchecker --silent --from-export` kernel replay against Lean `v4.35.0` + Mathlib + Physlib; paths adapted only in a temporary verifier copy to point to the local toolchain directory):

```json
{"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['primeSquareAnnularCMI']; time all:511s"}
```

Axiom check via `#print axioms primeSquareAnnularCMI`:

```text
'primeSquareAnnularCMI' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files

| Path | Description |
| --- | --- |
| `submission/Solution.lean` | Self-contained Lean 4 proof (470 lines, zero `sorry`, zero custom `axiom`, exact `Challenge.lean` declarations and theorem signature). |
| `check_output.txt` | Exact JSON verdict output from the verifier run. |
| `proof.md` | Concise mathematical walkthrough of the proof and its scope/limitations. |
| `log.md` | Timestamped chronological work log. |
| `verify.sh` | Reproduction helper for running `verifier/check.py submission`. |

## Checksums (SHA-256)

- `submission/Solution.lean`: `c0b4c09545e9ef5fd041c2d32afb8b78177c6070619b567231eac05f0dadad92`
- Reference `Challenge.lean` (not redistributed; from task `PC-000257`): `1adb6c7019ef27ff0f40f9dc2534231a7007085d9fedae3e5329bf612e59716c`

## How to verify

Given the `PC-000257` verifier directory and Lean `v4.35.0` + Mathlib + Physlib environment:

```bash
python3 -I /path/to/PC-000257/tests/verifier/check.py submission
```

Or using the included helper:

```bash
VERIFIER_DIR=/path/to/PC-000257/tests/verifier ./verify.sh
```

## Scope and limitations

- Proves exactly the registered finite V1 Lean milestone `primeSquareAnnularCMI` (`milestone: "L4"`, `score: 1`) on the specified rectangular square-lattice annulus over $\mathbb Z/p^2\mathbb Z$ phase-fixed CSS codes.
- Does not identify $\mathcal I(S_1), \mathcal I(S_2)$ with $2\log\mathcal D$ for the parent anyon theory, does not establish uniform large-annulus bounds, and does not cover arbitrary composite dimensions $d$ or non-CSS / non-stabilizer gapped states.
- Part 1 holds pointwise for arbitrary subgroups $X, Z \le (\mathbb Z/p^2\mathbb Z)^V$ and arbitrary regions $R \subseteq V$; `commutes`, `complete`, `localX`, `localZ`, `hr`, `hL`, and `hq` are retained verbatim in the theorem signature to match `Challenge.lean`.

## Sources

- Peilun Han, Z.-J. Liang, Y.-F. Wang, B.-W. Yang, Y.-F. Gu, and Y.-A. Chen, *Resolving spurious topological entanglement entropy in stabilizer codes*, [arXiv:2604.27053](https://arxiv.org/abs/2604.27053).
- Earlier accepted `no-checker` Physics Commons submission on PC-257 (square-free stabilizer codes and locally dressed quantum doubles): [OpenRSI-Foundation/physics-commons#70](https://github.com/OpenRSI-Foundation/physics-commons/issues/70).
- Physics Commons task package `PC-000257` (`instruction.md`, `tests/verifier/problem.yaml`, `tests/verifier/statement.md`, `tests/verifier/check.py`, `tests/verifier/lean/Challenge.lean`).

## License

Unless otherwise noted, text and documentation are licensed under CC BY 4.0 and code/proof files under Apache-2.0.
