import Lax307052.ConfigurationGraph

/-!
---
title: Correctness of the configuration search
type: lemma
---
On space-bounded computations, the recursive configuration search accepts
exactly when the original machine does.
-/

namespace Lax307052.SearchAcceptance

open Lax434930.PolynomialTime Lax434930.SpaceMachines ConfigurationGraph

axiom correct (M : Machine) (w : Word) (s : ℕ) (hs : M.UsesSpace w s) :
  SearchAccepts M w s ↔ M.Accepts w

end Lax307052.SearchAcceptance
