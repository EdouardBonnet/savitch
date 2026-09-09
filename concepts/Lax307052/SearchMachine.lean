import Lax307052.ConfigurationGraph
import Lax307052.SpaceConstructibility

/-!
---
title: Space bound for the search machine
type: lemma
---
The deterministic machine constructs the space bound, encodes configurations,
and evaluates recursive reachability using parallel stacks. Its work space
is quadratic in the original machine's space bound.
-/

namespace Lax307052.SearchMachine

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open ConfigurationGraph SpaceConstructibility

axiom implement (M : Machine) (s : ℕ → ℕ) (hs : Constructible s)
    (hlog : ∀ n, logSpace n ≤ s n)
    (hM : ∀ w, M.UsesSpace w (s w.length)) :
  ∃ (c : ℕ) (D : Machine), 0 < c ∧ D.Deterministic ∧
    (∀ w, D.HaltsOn w ∧ (D.Accepts w ↔ SearchAccepts M w (s w.length))) ∧
    ∀ w, D.UsesSpace w (c * (s w.length) ^ 2)

end Lax307052.SearchMachine
