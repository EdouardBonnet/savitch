import Lax307052.SpaceConstructibility

/-!
---
title: Constructing polynomial space bounds
type: lemma
---
For every polynomial $p$ with natural coefficients, the positive bound
$p(n)+n+2$ is fully space-constructible.
The machine construction is an open proof obligation.
-/

namespace Lax307052.PolynomialBounds

open SpaceConstructibility

axiom polynomial_constructible (p : Polynomial ℕ) :
  Constructible (fun n => p.eval n + n + 2)

end Lax307052.PolynomialBounds
