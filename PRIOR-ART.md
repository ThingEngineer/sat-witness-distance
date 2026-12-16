# The full class C promise and the scope of the formal proofs

[Sheldon and Young, §6](https://doi.org/10.4086/toc.2013.v009a022) ask for a single word within half the variables of some satisfying assignment. Distance includes the auxiliary variables. The following comparison concerns the versions available on 16 December 2026.

| Preprint | Results for ordinary inputs | Scope of the reported Lean proofs |
|---|---|---|
| [Koch](https://doi.org/10.5281/zenodo.24950996), Theorem 1 | Deterministic equivalence with an additive allowance of order √(N log N) above half. | Walsh correlation, score and elimination lemmas. |
| [Mizohata, version 2.0](https://doi.org/10.5281/zenodo.25296885), Theorems 2.2 and 7.2, Corollary 2.3 | Deterministic hardness with κ√(N log₂ N) extra errors for fixed 0 ≤ κ < 1/√96. Randomized hardness at half with any fixed success advantage, even under uniqueness. Theorem 7.2 also treats polynomially small failure at larger radii. | Appendices D and F cover finite reductions and cost bounds. Section F.5 identifies the remaining step of constructing the composed clocked machines and bounding their running time. |
| [Ren](https://doi.org/10.5281/zenodo.25249046), Theorems 1 and 2 | For each fixed γ > 0, a positive coefficient gives √(N log₂ N) scale excess for deterministic and randomized equivalences. The randomized assumption requires failure at most N⁻ᵞ on each satisfiable input. | Section 10 describes the finite search, scoring and sampling checks. The written proofs handle uniform bit costs, complexity consequences and converses. |

At any fixed positive coefficient, these deterministic allowances eventually exceed N^α for every fixed 0 < α < 1/2. At half distance, Mizohata's Theorem 2.2 with c = 0 covers fixed success probability above 1/2 under a uniqueness promise. Ren's small failure assumption is stronger than a fixed success advantage and allows a larger radius.

In class C the number of variables is odd. Signed clauses are distinct, every clause uses three different variables, each variable occurs with both signs in three to seven clauses, and the incidence graph is connected even after deleting any variable and retaining all clause vertices. None of the three statements we located requires this combination. A guarantee on C alone cannot be invoked on an arbitrary instance. Enforcing occurrence bounds by splitting variables changes their weight in the Hamming score.

The [formal endpoint](lean/StandardTheorems.lean) includes the restricted class and the equivalences for clocked machines. See the [theorem map](THEOREM-MAP.md) for definitions and limits. This formalization proves our own results. We make no claim of priority or independent verification of any other preprint.
