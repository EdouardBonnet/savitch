import Lax307052.BoundedConfigurations

/-!
---
title: Number of bounded configurations
type: lemma
---
For input length $n$ and work bound $s$, a machine with state set $Q$
and work alphabet $\Gamma$ has $|Q|(n+2)s|\Gamma|^s$ bounded configurations.
-/

namespace Lax307052.ConfigurationCount

open Lax434930.SpaceMachines BoundedConfigurations

axiom count (M : Machine) (n s : ℕ) :
  Fintype.card (Config M n s) =
    Fintype.card M.Q * (n + 2) * s * Fintype.card M.Γ ^ s

end Lax307052.ConfigurationCount
