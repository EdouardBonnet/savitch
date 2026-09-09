# Savitch's theorem

Lax submission **lax-307052**. The main statements are Savitch's quadratic
deterministic space simulation and `PSPACE = NPSPACE`, using the machine
classes from lax-434930.

The proof network records checked proofs of path splitting, short paths,
recursive reachability, the configuration count, the correspondence between
runs and configuration paths, and correctness of the configuration search.
The two main theorems have proofs relative to the following open lemmas:

- `SearchMachine.implement`: construct a deterministic machine for the
  recursive configuration search and prove its quadratic space bound.
- `PolyBounds.polynomial_constructible`: construct a machine that
  realizes the positive space bound `p(n) + n + 2`.

These are substantive machine construction obligations. The submission does
not yet give unconditional machine-level proofs of the two main theorems.

`proofs/Lax307052Proofs/StackSearch.lean` supplies an explicit stack evaluator
with proofs of termination, agreement with recursive reachability, and a
bound on the encoded stack throughout execution. It takes adjacency as a
Boolean function. Its operations and adjacency queries still need a verified
implementation on the work tape; these lemmas do not discharge
`SearchMachine.implement`.

The space convention counts the initial work cell and every work position
visited by any branch. Finite configurations retain all cells within the
bound, including blank cells. Their graph is a mathematical representation;
its classical numbering does not itself establish a space-efficient machine
implementation.

Supporting statements are labeled `lemma`; only the named main results are
labeled `theorem`. Proof edges are extracted from the actual Lean assumption
sets. Run `lax build . --replay` to validate the submission.
