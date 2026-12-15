# What changes under the restricted promise?

[Sheldon and Young, §6](https://doi.org/10.4086/toc.2013.v009a022) ask about one guess at half Hamming distance for natural witnesses of 3-SAT. Two December preprints overlap directly with the ordinary cases. This comparison covers the versions identified below as of 15 December 2026.

| Question | [Koch, 7 December](https://doi.org/10.5281/zenodo.24950996) | [Mizohata, 15 December](https://doi.org/10.5281/zenodo.25232506) | Draft 4 |
|---|---|---|---|
| Deterministic hardness on ordinary 3-SAT, excess above half before rounding down | Theorem 1, c√(N ln N) for some c > 0 | Theorem 2.1, 0.01√(N log₂ N) | Theorem 1, zero or N^α for fixed 0 < α < 1/2 |
| Randomized exact half with constant success advantage | No matching theorem identified | Theorem 2.2 at c = 0 and Corollary 2.3, including unique solutions | Theorem 2, including unique solutions |
| Combined restrictions in [class C](README.md) | No matching statement identified | No matching statement identified | Both guarantees |
| Scope of formal verification | Selected Walsh correlation and elimination arguments | Selected checks reported | End-to-end Lean proof of the stated equivalences for the specified clocked machine model |

For each fixed α below one half, N^α divided by √N tends to zero. Both papers therefore report hardness at larger deterministic error allowances on unrestricted inputs. A guarantee on class C alone cannot be used on arbitrary formulas. Whether other approaches can be adapted to the same restrictions is a separate question.

Our Lean development checks our statements. It does not establish either preprint's stronger bounds. For the interpretation of rational cuts, machine conventions and exact witness lengths see [the theorem map](THEOREM-MAP.md). We make no priority claim.
