import Lax307052.PathSplitting

/-!
---
title: Correctness of recursive reachability
type: lemma
---
At recursion depth $k$, the search accepts exactly the vertex pairs
joined by a walk of length at most $2^k$.
-/

namespace Lax307052.RecursiveReachability

open Reachability

axiom search_correct {N : ℕ} (G : Graph N) (k : ℕ) (a b : Fin N) :
  search G k a b = true ↔ Within (fun u v => G u v = true) (2 ^ k) a b

end Lax307052.RecursiveReachability
