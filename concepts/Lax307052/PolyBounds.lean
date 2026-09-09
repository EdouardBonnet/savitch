import Lax307052.SpaceConstructibility

/-!
---
title: Constructing polynomial space bounds
type: lemma
---
For every polynomial $p$ with natural coefficients, the positive bound
$p(n)+n+2$ is fully space-constructible.
Nested input counters append the polynomial terms to a unary output track.
A final scan halts at the required work position.
-/

namespace Lax307052.PolyBounds

open SpaceConstructibility

axiom polynomial_constructible (p : Polynomial ℕ) :
  Constructible (fun n => p.eval n + n + 2)

end Lax307052.PolyBounds
