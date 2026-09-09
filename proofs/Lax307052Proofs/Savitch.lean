import Lax307052.Savitch
import Lax307052.Acceptance
import Lax307052.SearchMachine
import Lax307052.PolynomialSpace
import Mathlib.Tactic

namespace Lax307052Proofs

open Lax307052 Lax307052.SpaceConstructibility
open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open Lax434930.PolynomialSpace Lax434930.NondeterministicPolynomialSpace

/--
---
conclusion: Lax307052.Savitch.savitch
assumptions:
  - Lax307052.Acceptance.correct
  - Lax307052.SearchMachine.implement
  - Lax307052.SearchBounds.quadratic
---
Apply the deterministic search machine to a space-bounded nondeterministic decider.
-/
theorem savitch (s : ℕ → ℕ) (hs : Constructible s)
    (hlog : ∀ n, logSpace n ≤ s n) (A : Language) :
    A ∈ NSPACE s → ∃ c : ℕ, 0 < c ∧ A ∈ DSPACE (fun n => c * (s n) ^ 2) := by
  rintro ⟨M, hd, hb⟩
  obtain ⟨c, D, hc, hdet, hD, hspace⟩ := SearchMachine.implement M s hs hlog
  obtain ⟨d, hdpos, hestimate⟩ := SearchBounds.quadratic M
  refine ⟨c * d, Nat.mul_pos hc hdpos, D, hdet, ?_, ?_⟩
  · intro w
    exact ⟨(hD w).1, (hD w).2.trans ((Acceptance.correct M w _ (hb w)).trans (hd w).2)⟩
  · intro w t e hr
    have h₁ := hspace w t e hr
    have h₂ := Nat.mul_le_mul_left c (hestimate w.length (s w.length) (hlog w.length))
    exact h₁.trans_le (by simpa [Nat.mul_assoc] using h₂)

/--
---
conclusion: Lax307052.PolynomialSpace.pspace_eq_npspace
assumptions:
  - Lax307052.PolyBounds.polynomial_constructible
  - Lax307052.Savitch.savitch
---
Enlarge the original polynomial bound to $p(n)+n+2$ and square it.
-/
theorem polynomial_space : PSPACE = NPSPACE := by
  ext A
  constructor
  · rintro ⟨p, M, _, hd, hb⟩
    exact ⟨p, M, hd, hb⟩
  · rintro ⟨p, M, hd, hb⟩
    let s := fun n => p.eval n + n + 2
    have hs : Constructible s := PolyBounds.polynomial_constructible p
    have hlog : ∀ n, logSpace n ≤ s n := by
      intro n
      have := Nat.log_le_self 2 (n + 2)
      dsimp [logSpace, s]
      omega
    have hA : A ∈ NSPACE s := by
      refine ⟨M, hd, ?_⟩
      intro w t c hr
      have := hb w t c hr
      change c.workHead < p.eval w.length at this
      dsimp [s]
      omega
    obtain ⟨c, _, D, hdet, hD, hbound⟩ := Savitch.savitch s hs hlog A hA
    refine ⟨Polynomial.C c * (p + Polynomial.X + Polynomial.C 2) ^ 2, D, hdet, hD, ?_⟩
    intro w
    simpa [s] using hbound w

end Lax307052Proofs
