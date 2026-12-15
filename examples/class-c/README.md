# One wrong bit • a class C example

Read the three variables in order x, y, z. A 1 means true. Write one clause for each sign pattern except three negatives. The seven clauses are joined by AND.

| Signs | Clause | Only assignment it excludes |
|---|---|---|
| +++ | x ∨ y ∨ z | 000 |
| ++− | x ∨ y ∨ ¬z | 001 |
| +−+ | x ∨ ¬y ∨ z | 010 |
| +−− | x ∨ ¬y ∨ ¬z | 011 |
| −++ | ¬x ∨ y ∨ z | 100 |
| −+− | ¬x ∨ y ∨ ¬z | 101 |
| −−+ | ¬x ∨ ¬y ∨ z | 110 |

**Why the promise holds.** The only solution is 111. Three is positive and odd. Each clause uses three distinct variables. No permutation duplicates a signed clause. Each variable has both signs and occurs in exactly seven clauses. Every clause touches every variable. The incidence graph is complete bipartite with parts of sizes 3 and 7. Deleting any variable leaves a connected graph with parts of sizes 2 and 7, with all seven clauses retained.

**Why approximation differs from solving.** A guess of 110 violates the last clause, but agrees with 111 twice. One error is permitted because 2 × 1 ≤ 3. A guess of 100 makes two errors and fails. Exactly four of the eight guesses are close enough. This example illustrates the definitions. It does not prove hardness.

## Check the example

From the repository root, use the authenticated compiler described in [the reproduction guide](../../REPRODUCE.md).

    sh examples/class-c/verify.sh /absolute/path/to/lean

The two small sources use a standalone extract of definitions. The script checks their hashes, compiles them in temporary storage, compares five axiom reports and requires a modified guess to fail. The general proof uses the original modules in [lean](../../lean/ClassQuery.lean). This separate exercise does not enter the 1,863-module proof build.
