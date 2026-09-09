# Savitch's theorem

Lax submission **lax-307052**. The main statements are Savitch's quadratic
deterministic space simulation and `PSPACE = NPSPACE`, using the machine
classes from lax-434930.

All 12 statements have closed proof dependencies within Lax. In particular,
`SearchMachine.implement` and `PolyBounds.polynomial_constructible` have
machine constructions checked by Lean.

The simulation constructs its space bound, checks encoded configuration
edges, and evaluates recursive reachability using parallel stacks. A
verified compiler translates each stack operation to the original work-tape
model. The combined machine halts, preserves acceptance, and uses quadratic
space. The implementation lemma assumes the original machine's space bound;
the statement of Savitch's theorem is unchanged.

The main implementation files in `proofs/Lax307052Proofs/` are:

- `StackMachine.lean` and `StackLanguage.lean`: the stack compiler.
- `GraphQuery.lean` and `EncodedGraph.lean`: configuration queries and their
  correspondence with machine acceptance.
- `SearchExecution.lean` and `ConstructedSearch.lean`: recursive search and
  the assembled deterministic machine.
- `PolynomialConstructor.lean`: a machine realizing `p(n) + n + 2`, with
  its final work position verified by `ParkMachine.lean`.

The space convention counts the initial work cell and every work position
visited by any branch. Finite configurations retain all cells within the
bound, including blank cells. Their graph is a mathematical representation;
the machine implementation uses an explicit binary encoding.

Supporting statements are labeled `lemma`; only the named main results are
labeled `theorem`. Proof edges are extracted from the actual Lean assumption
sets. Run `lax build . --replay` to validate the submission.
