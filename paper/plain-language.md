# How much does half an answer tell us?

Imagine five switches. Someone gives you a set of rules for the switches and promises that some setting obeys every rule. They will accept a guess if it agrees with any one working setting on at least three switches. You can fail several rules and still win.

Suppose the only working setting is **11111**. Guessing **11100** wins. Guessing **11000** loses. Of all 32 possible guesses, exactly 16 win. A coin flip for each switch gets you halfway in probability. Could a fast method win reliably on every puzzle, even with thousands of switches?

In 2013, Daniel Sheldon and Neal Young asked this question for a family of logic puzzles called [3-SAT](https://doi.org/10.4086/toc.2013.v009a022). Each rule is a list of at most three conditions, at least one of which must hold. One guess matters. If we could give two guesses, a string and its opposite would always do the job.

## What was already known

[Koch](https://doi.org/10.5281/zenodo.24950996), [Mizohata](https://doi.org/10.5281/zenodo.25296885) and [Ren](https://doi.org/10.5281/zenodo.25249046) allow more errors for methods that must always win on ordinary 3-SAT puzzles. Mizohata also covers methods that beat a coin flip by a fixed margin, even when only one setting works.

All three report computer-checked arguments. Mizohata’s second version includes the finite reductions. Our Lean proof also checks the running time of the combined machines in our model. This paper focuses on computer-checked proofs of the full reductions and puzzles with strict limits on how often each switch appears. In those puzzles, even after deleting any one switch, all the other switches and rules remain connected through shared conditions.

## Turning rough guesses into a full solution

The proposed proof shows how to use a method that always wins to solve the original puzzle efficiently in the mathematical sense of polynomial time.

Start with a numbered list of all possible settings. The list may be enormous, so keep a short recipe for it. Build a new puzzle from that recipe. A winning guess on the new puzzle lets us cross out a repeating pattern of entries in the list. Even if several original settings work, at least one survives. Repeat until we can test every remaining setting ourselves.

The hard part is that the new puzzle needs extra switches to describe how the list changed. A guess could earn credit just by matching those extra switches. The construction counts their contribution, including switches used to look up earlier deletions. That is what makes it safe to shorten the list.

For a method that sometimes fails, the proof first tries to single out one working setting using random extra rules. Then it asks the same puzzle repeatedly using fresh coin flips. An entry that often conflicts with the guesses becomes a candidate for deletion. This may discard the right setting by mistake, but enough repetitions make that unlikely when there is just one working setting. The final setting must pass the original rules, so a wrong guess can never certify an impossible puzzle.

## What follows

An efficient method guaranteed to win would be equivalent to **P = NP**. For a randomized method that beats a coin flip by a fixed margin on every promised input, the corresponding equality is **RP = NP**. Whether these equalities hold remains open. The proof uses very large powers of the input size, so the procedure is unsuitable for solving everyday puzzles.

Lean, a computer proof checker, has checked proofs of the precise mathematical statements. Readers still need to check that the definitions capture the intended question. Joshua Campbell chose and narrowed the research direction, designed the research process, supervised the work, helped revise arguments and directed verification. Generative AI contributed substantially to the mathematical ideas, arguments, formal proofs, tests and writing. The full paper describes those contributions. This explanation accompanies a proposed research result awaiting independent human scrutiny.
