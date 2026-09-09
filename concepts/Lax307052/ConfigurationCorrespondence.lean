import Lax307052.ConfigurationGraph

/-!
---
title: Runs and configuration reachability
type: lemma
---
For a machine whose runs stay within the space bound, bounded configuration
reachability agrees with machine acceptance.
-/

namespace Lax307052.ConfigurationCorrespondence

open Lax434930.PolynomialTime Lax434930.SpaceMachines ConfigurationGraph

axiom acceptance (M : Machine) (w : Word) (s : ℕ) (hs : M.UsesSpace w s) :
  AcceptsBounded M w s ↔ M.Accepts w

end Lax307052.ConfigurationCorrespondence
