# Source concordance

Brice Pouly, [Correlation laws and identifiability of multiplicative functions on quadratic traces](https://doi.org/10.5281/zenodo.23318918). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 23 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `N4_correlation_laws_publication_en.pdf`


### `N4_correlation_laws_publication/sections/01_introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 3 | 62–66 | `Second-order ambiguity and fourth-order reconstruction` |
| Theorem 1.2 | 4 | 70–80 | `A complete finite window can be ambiguous` |
| Theorem 1.3 | 4 | 90–100 | `Continuous selection of normal factors` |

### `N4_correlation_laws_publication/sections/02_local.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 2.1 | 6 | 6–13 | `A tail bound in the observation variable` |
| Lemma 2.2 | 7 | 30–40 | `Conditional orthogonality of layers` |

### `N4_correlation_laws_publication/sections/03_pairs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 3.1 | 8 | 9–25 | `Local energy factors` |
| Proposition 3.2 | 10 | 85–100 | `Energy ratios for summable sign changes` |
| Proposition 3.3 | 11 | 127–133 | `Finite comparison for the pair at seventeen` |

### `N4_correlation_laws_publication/sections/04_four.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 12 | 16–24 | `The local fourth-order formula` |
| Proposition 4.2 | 13 | 97–108 | `Isolation of the fourth-order signal` |
| Corollary 4.3 | 15 | 151–153 | `No additional quadratic ambiguity at two` |

### `N4_correlation_laws_publication/sections/05_horizon.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 5.1 | 16 | 9–11 | `No triple root collision in a short three-trace window` |
| Proposition 5.2 | 18 | 83–98 | `A conductor-dependent Bernoulli window` |

### `N4_correlation_laws_publication/sections/06_masking.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 6.1 | 20 | 29–39 | `Square-class multiplicities` |
| Theorem 6.2 | 23 | 135–142 | `Almost-sure factorization and fixed progressions` |
| Proposition 6.3 | 23 | 157–159 | `A prescribed increasing horizon in the probabilistic construction` |

### `N4_correlation_laws_publication/sections/07_selection.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 7.1 | 24 | 19–25 | `Uniform normalization` |
| Lemma 7.2 | 25 | 80–87 | `Summable drift` |
| Theorem 7.3 | 26 | 110–120 | `Uniform finite coupling bound` |
| Corollary 7.4 | 27 | 141–149 | `The same selection at all slowly growing horizons` |

### `N4_correlation_laws_publication/sections/08_information.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 8.1 | 28 | 11–13 | `Preservation of product word laws and their subsequential limits` |
| Proposition 8.2 | 30 | 88–98 | `A common normal coset` |
| Corollary 8.3 | 31 | 124–131 | `Uniform normality does not restrict products` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
