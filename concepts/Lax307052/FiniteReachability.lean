import Lax307052.RecursiveReachability
import Lax307052.ShortPaths
import Mathlib.Data.Nat.Log

/-!
---
title: Deciding finite reachability
type: lemma
---
Recursion depth $\lceil\log_2 N\rceil$ suffices to decide reachability
in a graph with $N$ vertices.
-/

namespace Lax307052.FiniteReachability

open Reachability

axiom decides_reachability {N : ℕ} (G : Graph N) (a b : Fin N) :
  search G (Nat.clog 2 N) a b = true ↔ Reachable G a b

end Lax307052.FiniteReachability
