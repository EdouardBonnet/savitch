import Lax307052.Reachability

/-!
---
title: Short paths in a finite graph
type: lemma
---
If one vertex reaches another in a graph with $N$ vertices, a walk of
length less than $N$ suffices.
-/

namespace Lax307052.ShortPaths

open Reachability

axiom short_path {N : ℕ} (G : Graph N) (a b : Fin N) :
  Reachable G a b ↔ ∃ k < N, Walk (fun u v => G u v = true) k a b

end Lax307052.ShortPaths
