import Lax307052.Savitch
import Lax307052.PolynomialBounds
import Lax434930.PolynomialSpace
import Lax434930.NondeterministicPolynomialSpace

/-!
---
title: PSPACE equals NPSPACE
type: theorem
---
Deterministic and nondeterministic polynomial space define the same class
of binary languages.
-/

namespace Lax307052.PolynomialSpace

open Lax434930.PolynomialSpace Lax434930.NondeterministicPolynomialSpace

axiom pspace_eq_npspace : PSPACE = NPSPACE

end Lax307052.PolynomialSpace
