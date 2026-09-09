import Lax307052.Reachability

/-!
---
title: Splitting a bounded walk
type: lemma
---
A walk of length at most $r+s$ can be split at a vertex into walks of
length at most $r$ and at most $s$.
-/

namespace Lax307052.PathSplitting

open Reachability

axiom split {α : Type} (R : α → α → Prop) (r s : ℕ) (a b : α) :
  Within R (r + s) a b ↔ ∃ m, Within R r a m ∧ Within R s m b

end Lax307052.PathSplitting
