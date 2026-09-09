import Lax307052.ConfigurationGraph
import Lax307052.SpaceConstructibility
import Lax307052.SearchBounds

/-!
---
title: Space bound for the search machine
type: lemma
---
The recursive configuration search can be implemented by a deterministic
machine using space proportional to its recursion-stack bound. Each frame stores a constant
number of configurations and enumeration counters. This machine construction
is an open proof obligation.
-/

namespace Lax307052.SearchMachine

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open ConfigurationGraph SpaceConstructibility

axiom implement (M : Machine) (s : ℕ → ℕ) (hs : Constructible s)
    (hlog : ∀ n, logSpace n ≤ s n) :
  ∃ (c : ℕ) (D : Machine), 0 < c ∧ D.Deterministic ∧
    (∀ w, D.HaltsOn w ∧ (D.Accepts w ↔ SearchAccepts M w (s w.length))) ∧
    ∀ w, D.UsesSpace w (c * SearchBounds.stackSpace M w.length (s w.length))

end Lax307052.SearchMachine
