import Lax307052.ConfigurationGraph
import Lax434930.SpaceBounds

/-!
---
title: Quadratic space for the recursion stack
type: lemma
---
The number of recursion frames is logarithmic in the configuration count.
Multiplying this depth by the space for configurations and counters gives
$O(s^2)$ when $s$ bounds the input logarithm.
-/

namespace Lax307052.SearchBounds

open Lax434930.SpaceMachines Lax434930.SpaceBounds BoundedConfigurations

def stackSpace (M : Machine) (n s : ℕ) : ℕ :=
  (Nat.clog 2 (Fintype.card (Config M n s)) + 1) * (s + logSpace n + 1)

axiom quadratic (M : Machine) :
  ∃ c : ℕ, 0 < c ∧ ∀ n s, logSpace n ≤ s → stackSpace M n s ≤ c * s ^ 2

end Lax307052.SearchBounds
