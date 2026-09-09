import Lax307052.SpaceConstructibility

/-!
---
title: Savitch's theorem
type: theorem
---
If $s$ is fully space-constructible and at least logarithmic, every
nondeterministic $s(n)$-space decider has a deterministic decider using
$O(s(n)^2)$ space.
-/

namespace Lax307052.Savitch

open Lax434930.PolynomialTime Lax434930.SpaceBounds SpaceConstructibility

axiom savitch (s : ℕ → ℕ) (hs : Constructible s)
    (hlog : ∀ n, logSpace n ≤ s n) (A : Language) :
  A ∈ NSPACE s → ∃ c : ℕ, 0 < c ∧ A ∈ DSPACE (fun n => c * (s n) ^ 2)

end Lax307052.Savitch
