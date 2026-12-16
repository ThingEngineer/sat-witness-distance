# Approximating satisfying assignments beyond half

**Private release candidate 1.0.0-rc.2 · 16 December 2026**

Joshua Campbell · Independent Researcher · [ORCID](https://orcid.org/0009-0005-8612-7487)

Can a fast algorithm give **one guess** that agrees with some satisfying assignment on at least half the variables? The guess may break a clause. Every variable counts, including those added by the reduction.

Start with the [three-variable puzzle](examples/class-c/README.md). The only solution is 111. Guessing 110 breaks a rule and still succeeds at approximation.

## What the proof establishes

For satisfiable 3-SAT instances with N variables, the paper characterizes when a polynomial-time algorithm exists.

| Required guarantee | Equivalent condition |
|---|---|
| Deterministic, at most ⌊N/2⌋ errors, or at most ⌊N/2 + N^α⌋ for each fixed 0 < α < 1/2 | P = NP |
| Randomized, at most ⌊N/2⌋ errors with probability at least p on every promised input for fixed 1/2 < p < 1, including the variant promising a unique solution | RP = NP |

Both equalities remain open. The results hold even for a restricted family called **class C**. Each variable appears in three to seven clauses and with both signs. Every clause uses three distinct variables. Signed clauses are distinct, N is odd and the incidence graph stays connected after deleting any one variable while retaining every clause.

Why does that matter? A solver promised accuracy only on this family can fail on dense queries. Splitting a variable into copies changes the score because those copies count. The construction must meet all the restrictions while controlling agreement on the new bits.

[Comparison with Koch, Mizohata and Ren](PRIOR-ART.md) · [Research chronology](PROVENANCE.md)

## Read or verify

- **New to the problem** — [plain-language explanation](paper/plain-language.md), [one-page summary](paper/summary.pdf) and [overview](paper/overview.pdf).
- **Complexity researchers** — [manuscript](paper/main.pdf), [TeX](paper/main.tex) and [theorem correspondence](THEOREM-MAP.md). Review the raw output length, changes of witness and accounting for auxiliary variables.
- **Lean readers** — begin with [StandardTheorems](lean/StandardTheorems.lean). The restricted result is the second conjunct of ‘manuscript’. The shorter ‘sheldonYoung’ theorem covers ordinary inputs. Inspect [ClassQuery](lean/ClassQuery.lean) for the construction.
- **Reproduction** — follow [the instructions](REPRODUCE.md) for Lean 4.0.0. See [recorded checks and limits](verification/RESULTS.md). Earlier macOS and Linux checks ran on one physical host. Independent reproduction and external peer review remain outstanding.

[Proposed authorship](AUTHORS.md) · [Contributions](CONTRIBUTIONS.md) · [Substantial AI involvement](AI-DISCLOSURE.md) · [Corrections](CORRECTIONS.md) · [Changes](CHANGELOG.md)

## Citation and reuse

The software DOI [`10.5281/zenodo.25254400`](https://doi.org/10.5281/zenodo.25254400) is reserved for the planned 1.0.0 release. It will resolve after publication. This candidate is unpublished. The paper will have its own citation.

[Apache-2.0](LICENSES/Apache-2.0.txt) covers the original software and proof sources. [CC BY 4.0](LICENSES/CC-BY-4.0.txt) covers the original paper and documentation. See [license scopes and exclusions](LICENSE.md).
