# Correlation laws and identifiability of multiplicative functions on quadratic traces

**Partial Lean 4 formalization.** The deterministic selection theorem is proved, including a rational algorithm for both output signs. The structured inverse problem and random factorizations remain open in this project. [Paper](https://doi.org/10.5281/zenodo.23318918) · [Results and changes](docs/findings.md) · [Statement index](docs/concordance.md)

For a prescribed finite set of primes, two continuous selectors factor any completely multiplicative sign sequence into two sequences normal on all three quadratic traces. Both track the varying input law. New bounds apply uniformly to horizons up to a fixed power of the logarithm with exponent below one half. See [Full](TraceCorrelations/Full.lean), [Uniform](TraceCorrelations/Uniform.lean) and the [oracle correctness proof](TraceCorrelations/Program.lean).

## Reproduction

Use [Lean 4.37.0-rc2](lean-toolchain) and the pinned manifest. After fetching the Mathlib cache run

```sh
lake build
lake env lean --stdin < scripts/Run.lean.in
python3 scripts/replay.py | diff - docs/replay.json
python3 scripts/axioms.py > /tmp/traces-axioms.json
lake comparator --paranoid --json
```

The last command requires the comparison tools and a working sandbox. The independent [Challenge](Challenge.lean) has placeholders by design. [Solution](Solution.lean) uses the research library without these placeholders. The [local report](docs/comparator-report.json) covers 103 statements and six verifiers. The [audit](docs/axioms.json) covers 381 public declarations. See [hashes](docs/validation.json) and [rendering checks](docs/rendering.json). No registry submission has been made.

Software under Apache-2.0. The original article by Brice Pouly is licensed under CC BY 4.0. Formalization and research notes by OpenAI Codex (GPT-6) at the author's request.
